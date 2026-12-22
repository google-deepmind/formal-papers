module

public import PaperLib.Optimization.Convex.PolyhedralRegression.Basic
public import Mathlib.Analysis.Normed.Lp.WithLp

import PaperLib.Optimization.VariationalAnalysis.NearestPoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Active-Constraint Sparsity and Polyhedral Least-Squares Attainment

Active-constraint Carathéodory sparsity, local uniqueness on active faces, and sparse optimal
solution attainment for finite-dimensional polyhedral regression:

- **Ray-hitting and kernel characterization on interior points**:
  `PaperLib.Matrix.exists_add_smul_mem_binding_of_interior`,
  `PaperLib.Matrix.notMem_ker_iff_exists_add_smul_mem_binding`, and
  `PaperLib.Matrix.notMem_ker_iff_exists_add_smul_mem_binding_of_row_ne_zero` show that moving
  from an interior point of `A.halfspacePolyhedron b` along any direction outside `ker A` reaches
  a nonzero constraint boundary in finite step size.
- **Full-row-rank basis extraction**: `PaperLib.Matrix.exists_fullRowRank_submatrix_span_eq`
  extracts a full-row-rank row submatrix of any real matrix with identical kernel.
- **Active-constraint Carathéodory sparsity and local uniqueness**:
  `PaperLib.Matrix.exists_fullRowRank_binding_of_interior` establishes full-row-rank
  active-constraint sparsity for polyhedral hulls of full-dimensional polyhedra,
  `PaperLib.Matrix.unique_of_polyhedronBindingSet_ker_eq_bot` proves uniqueness on active faces
  with trivial joint kernel, and `PaperLib.Matrix.exists_fullRowRank_binding_polyhedronHull`
  lifts these results to arbitrary nonempty half-space polyhedra via maximal affine subspace
  reduction.
- **Sparse polyhedral least-squares attainment**:
  `PaperLib.Matrix.exists_sparse_polyhedral_least_squares` combines Hilbert-space nearest-point
  projection onto `PaperLib.Matrix.polyhedronHull X A b` with
  `PaperLib.Matrix.exists_fullRowRank_binding_polyhedronHull` to obtain a sparse full-row-rank
  optimal solution.

## Main declarations

- `PaperLib.Matrix.exists_add_smul_mem_binding_of_interior`,
  `PaperLib.Matrix.notMem_ker_iff_exists_add_smul_mem_binding`,
  `PaperLib.Matrix.notMem_ker_iff_exists_add_smul_mem_binding_of_row_ne_zero`.
- `PaperLib.Matrix.exists_fullRowRank_submatrix_span_eq`.
- `PaperLib.Matrix.exists_fullRowRank_binding_of_interior`,
  `PaperLib.Matrix.unique_of_polyhedronBindingSet_ker_eq_bot`,
  `PaperLib.Matrix.exists_fullRowRank_binding_polyhedronHull`.
- `PaperLib.Matrix.exists_sparse_polyhedral_least_squares`.

## References

- Ryan J. Tibshirani and Jonathan Taylor, *The solution path of the generalized lasso*,
  The Annals of Statistics 39 (2011), no. 3, 1335–1371, DOI `10.1214/11-aos878`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- Branko Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003,
  DOI `10.1007/978-1-4613-0019-9`.
* James Yang, Trevor Hastie, *A Fast Coordinate Descent Method for High-Dimensional Non-Negative
  Least Squares using a Unified Sparse Regression Framework*, arXiv:2410.03014 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Ray-hitting and kernel characterization on interior points -/

section RayHitting

private lemma exists_add_smul_mem_binding_pos
    {m p : Type*} [Finite m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {w : p → ℝ}
    (hw : w ∈ A.halfspacePolyhedron b) {v : p → ℝ} (hvpos : ∃ i₀ : m, 0 < (A *ᵥ v) i₀) :
    ∃ t : ℝ, 0 ≤ t ∧ ((∀ i : m, A i ≠ 0 → (A *ᵥ w) i < b i) → 0 < t) ∧
      ∃ i : m, 0 < (A *ᵥ v) i ∧
        w + t • v ∈ A.halfspacePolyhedron b ∧ i ∈ polyhedronBindingSet A b (w + t • v) := by
  classical
  let _ := Fintype.ofFinite m
  let J : Finset m := Finset.univ.filter (fun i : m ↦ 0 < (A *ᵥ v) i)
  have hJ : J.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hvpos
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let r : m → ℝ := fun i ↦ (b i - (A *ᵥ w) i) / (A *ᵥ v) i
  obtain ⟨iStar, hiStarJ, hmin⟩ := J.exists_min_image r hJ
  have hiStar_pos : 0 < (A *ᵥ v) iStar := (Finset.mem_filter.mp hiStarJ).2
  have hiStar_ne : A iStar ≠ 0 := by
    intro h0
    have hdot : (A *ᵥ v) iStar = 0 := by
      simp [mulVec, h0]
    exact hiStar_pos.ne' hdot
  refine ⟨r iStar, ?_, fun hstrict ↦ ?_, iStar, hiStar_pos, fun i ↦ ?_, ?_⟩
  · have hle : (A *ᵥ w) iStar ≤ b iStar := hw iStar
    exact div_nonneg (sub_nonneg.mpr hle) hiStar_pos.le
  · exact div_pos (sub_pos.mpr (hstrict iStar hiStar_ne)) hiStar_pos
  · rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_ge 0 ((A *ᵥ v) i) with hi_pos | hi_nonpos
    · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩
      have hle : r iStar * (A *ᵥ v) i ≤ b i - (A *ᵥ w) i :=
        (le_div_iff₀ hi_pos).mp (hmin i hiJ)
      linarith
    · have ht_nonneg : 0 ≤ r iStar := div_nonneg (sub_nonneg.mpr (hw iStar)) hiStar_pos.le
      have hmul : r iStar * (A *ᵥ v) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hi_nonpos
      have hwi : (A *ᵥ w) i ≤ b i := hw i
      linarith
  · rw [mem_polyhedronBindingSet_iff, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hiStar_pos.ne']
    ring

private lemma exists_add_smul_mem_binding_of_mem
    {m p : Type*} [Finite m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {w : p → ℝ}
    (hw : w ∈ A.halfspacePolyhedron b) {v : p → ℝ} (hv : A *ᵥ v ≠ 0) :
    ∃ t : ℝ, ∃ i : m, (A *ᵥ v) i ≠ 0 ∧
      w + t • v ∈ A.halfspacePolyhedron b ∧ i ∈ polyhedronBindingSet A b (w + t • v) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  rcases lt_or_gt_of_ne hi₀ with hi₀_neg | hi₀_pos
  · have hvneg : ∃ j : m, 0 < (A *ᵥ (-v)) j :=
      ⟨i₀, by simpa [mulVec_neg] using neg_pos.mpr hi₀_neg⟩
    obtain ⟨t, _, _, i, hi_pos, hw', hbind⟩ := exists_add_smul_mem_binding_pos hw hvneg
    have hsmul : w + (-t) • v = w + t • (-v) := by
      rw [neg_smul, smul_neg]
    have hvi : (A *ᵥ v) i ≠ 0 := by
      rw [mulVec_neg, Pi.neg_apply, neg_pos] at hi_pos
      exact hi_pos.ne
    exact ⟨-t, i, hvi, hsmul ▸ hw', hsmul ▸ hbind⟩
  · obtain ⟨t, _, _, i, hi_pos, hw', hbind⟩ :=
      exists_add_smul_mem_binding_pos hw ⟨i₀, hi₀_pos⟩
    exact ⟨t, i, hi_pos.ne', hw', hbind⟩

/-- Moving from an interior point `y` of `A.halfspacePolyhedron b` along any direction `v` with
`A *ᵥ v ≠ 0` hits a nonzero constraint boundary at some nonzero step `t`. -/
theorem exists_add_smul_mem_binding_of_interior
    {m p : Type*} [Finite m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {y : p → ℝ}
    (hy : y ∈ interior (A.halfspacePolyhedron b)) {v : p → ℝ} (hv : A *ᵥ v ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ i : m, A i ≠ 0 ∧
      y + t • v ∈ A.halfspacePolyhedron b ∧ i ∈ polyhedronBindingSet A b (y + t • v) := by
  rw [interior_halfspacePolyhedron_eq A b] at hy
  obtain ⟨hyP, hstrict⟩ := hy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  rcases lt_or_gt_of_ne hi₀ with hi₀_neg | hi₀_pos
  · have hvneg : ∃ j : m, 0 < (A *ᵥ (-v)) j :=
      ⟨i₀, by simpa [mulVec_neg] using neg_pos.mpr hi₀_neg⟩
    obtain ⟨t, _, ht_pos, i, hi_pos, hy', hbind⟩ := exists_add_smul_mem_binding_pos hyP hvneg
    have ht0 : -t ≠ 0 := neg_ne_zero.mpr (ht_pos hstrict).ne'
    have hAi : A i ≠ 0 := by
      intro h0
      have hdot : (A *ᵥ (-v)) i = 0 := by
        simp [mulVec, h0]
      exact hi_pos.ne' hdot
    have hsmul : y + (-t) • v = y + t • (-v) := by
      rw [neg_smul, smul_neg]
    exact ⟨-t, ht0, i, hAi, hsmul ▸ hy', hsmul ▸ hbind⟩
  · obtain ⟨t, _, ht_pos, i, hi_pos, hy', hbind⟩ :=
      exists_add_smul_mem_binding_pos hyP ⟨i₀, hi₀_pos⟩
    have ht0 : t ≠ 0 := (ht_pos hstrict).ne'
    have hAi : A i ≠ 0 := by
      intro h0
      have hdot : (A *ᵥ v) i = 0 := by
        simp [mulVec, h0]
      exact hi_pos.ne' hdot
    exact ⟨t, ht0, i, hAi, hy', hbind⟩

/-- A vector `v` lies outside `LinearMap.ker A.mulVecLin` if and only if moving from an interior
point `y ∈ interior (A.halfspacePolyhedron b)` along `v` reaches a nonzero binding constraint at a
nonzero step `t`. -/
theorem notMem_ker_iff_exists_add_smul_mem_binding
    {m p : Type*} [Finite m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {y : p → ℝ}
    (hy : y ∈ interior (A.halfspacePolyhedron b)) (v : p → ℝ) :
    v ∉ LinearMap.ker A.mulVecLin ↔
      ∃ t : ℝ, t ≠ 0 ∧ ∃ i : m, A i ≠ 0 ∧
        y + t • v ∈ A.halfspacePolyhedron b ∧ i ∈ polyhedronBindingSet A b (y + t • v) := by
  refine ⟨fun hv ↦ exists_add_smul_mem_binding_of_interior hy hv, ?_⟩
  rintro ⟨t, _, i, hiA, _, hbind⟩ hv
  have hAv : A *ᵥ v = 0 := hv
  rw [interior_halfspacePolyhedron_eq A b] at hy
  have hlt : (A *ᵥ y) i < b i := hy.2 i hiA
  rw [mem_polyhedronBindingSet_iff, mulVec_add, mulVec_smul, hAv, smul_zero, add_zero] at hbind
  linarith

/-- When every row of `A` is nonzero, `v ∉ LinearMap.ker A.mulVecLin` if and only if moving from an
interior point `y` along `v` hits a binding constraint at a nonzero step `t`. -/
theorem notMem_ker_iff_exists_add_smul_mem_binding_of_row_ne_zero
    {m p : Type*} [Finite m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    (hA : ∀ i, A i ≠ 0) {y : p → ℝ} (hy : y ∈ interior (A.halfspacePolyhedron b))
    (v : p → ℝ) :
    v ∉ LinearMap.ker A.mulVecLin ↔
      ∃ t : ℝ, t ≠ 0 ∧ ∃ i : m,
        y + t • v ∈ A.halfspacePolyhedron b ∧ i ∈ polyhedronBindingSet A b (y + t • v) := by
  rw [notMem_ker_iff_exists_add_smul_mem_binding hy v]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦
    exists_congr fun i ↦ and_iff_right (hA i)

end RayHitting

/-! ### Full-row-rank submatrix extraction -/

section SubmatrixRank

/-- Every real matrix `M : Matrix r p ℝ` admits a row subset `T : Finset r` whose row submatrix
has full row rank `T.card = M.rank` and the same kernel as `M`. -/
theorem exists_fullRowRank_submatrix_span_eq
    {r p : Type*} [Finite r] [Fintype p] (M : Matrix r p ℝ) :
    ∃ T : Finset r,
      (M.submatrix (Subtype.val : T → r) id).rank = T.card ∧
      T.card = M.rank ∧
      ∀ u : p → ℝ, (∀ i ∈ T, (M *ᵥ u) i = 0) → M *ᵥ u = 0 := by
  classical
  let _ := Fintype.ofFinite r
  let φ : r → ((p → ℝ) →ₗ[ℝ] ℝ) := fun i ↦ LinearMap.proj i ∘ₗ M.mulVecLin
  let S_ind : Finset (Finset r) :=
    Finset.univ.filter (fun T : Finset r ↦ LinearIndependent ℝ (fun i : ↥T ↦ φ i))
  have h0 : (∅ : Finset r) ∈ S_ind :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, linearIndependent_empty_type⟩
  obtain ⟨T, hTS, hTmax⟩ := S_ind.exists_max_image Finset.card ⟨∅, h0⟩
  have hlin : LinearIndependent ℝ (fun i : ↥T ↦ φ i) := (Finset.mem_filter.mp hTS).2
  have hspan : ∀ j : r, φ j ∈ Submodule.span ℝ (Set.range (fun i : ↥T ↦ φ i)) := by
    intro j
    by_cases hj : j ∈ T
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · by_contra hj_span
      have hcard : T.card < (insert j T).card := by
        rw [Finset.card_insert_of_notMem hj]
        exact Nat.lt_succ_self T.card
      have hnot : insert j T ∉ S_ind := fun hmem ↦ (hTmax (insert j T) hmem).not_gt hcard
      have hlin' : LinearIndependent ℝ (fun i : ↥(insert j T) ↦ φ i) := by
        rw [Fintype.linearIndependent_iff]
        intro c hsum
        let e : Option ↥T ≃ ↥(insert j T) :=
          { toFun := fun x ↦ Option.elim x ⟨j, Finset.mem_insert_self j T⟩
              (fun i ↦ ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
            invFun := fun i ↦ if h : i.val = j then none else
              some ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
            left_inv := fun x ↦ by
              rcases x with _ | ⟨i, hi⟩
              · simp
              · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
                simp [hij]
            right_inv := fun ⟨i, hi⟩ ↦ by
              by_cases hij : i = j
              · subst hij
                simp
              · simp [hij] }
        have hsplit : c ⟨j, Finset.mem_insert_self j T⟩ • φ j +
            ∑ i : ↥T, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • φ i = 0 := by
          have h1 : (∑ x : Option ↥T, Option.elim x (c ⟨j, Finset.mem_insert_self j T⟩ • φ j)
              (fun i ↦ c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • φ i)) =
              ∑ i : ↥(insert j T), c i • φ i :=
            Fintype.sum_equiv e _ _ (fun x ↦ by rcases x with _ | ⟨i, hi⟩ <;> rfl)
          rw [← hsum, ← h1, Fintype.sum_option]
          rfl
        have hcj : c ⟨j, Finset.mem_insert_self j T⟩ = 0 := by
          by_contra hne
          have hmem : φ j ∈ Submodule.span ℝ (Set.range (fun i : ↥T ↦ φ i)) := by
            have hinv : c ⟨j, Finset.mem_insert_self j T⟩ • φ j =
                -(∑ i : ↥T, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • φ i) :=
              eq_neg_of_add_eq_zero_left hsplit
            have heq : φ j =
                ∑ i : ↥T, (-(c ⟨j, Finset.mem_insert_self j T⟩)⁻¹ *
                  c ⟨i.val, Finset.mem_insert_of_mem i.property⟩) • φ i := by
              calc
                φ j = (c ⟨j, Finset.mem_insert_self j T⟩)⁻¹ •
                    (c ⟨j, Finset.mem_insert_self j T⟩ • φ j) := by
                  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                _ = (c ⟨j, Finset.mem_insert_self j T⟩)⁻¹ •
                    (-(∑ i : ↥T, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • φ i)) := by
                  rw [hinv]
                _ = ∑ i : ↥T, (-(c ⟨j, Finset.mem_insert_self j T⟩)⁻¹ *
                    c ⟨i.val, Finset.mem_insert_of_mem i.property⟩) • φ i := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [smul_smul, neg_mul]
                  exact (neg_smul _ _).symm
            rw [heq]
            exact Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
          exact hj_span hmem
        have hTsum : (∑ i : ↥T, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • φ i) = 0 := by
          rw [hcj, zero_smul, zero_add] at hsplit
          exact hsplit
        have hcT := Fintype.linearIndependent_iff.mp hlin _ hTsum
        rintro ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · exact hcj
        · exact hcT ⟨i, hiT⟩
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin'⟩)
  have hker_eq : ∀ u : p → ℝ, (∀ i ∈ T, (M *ᵥ u) i = 0) → M *ᵥ u = 0 := by
    intro u hu
    let eval : ((p → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f u
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : Submodule.span ℝ (Set.range (fun i : ↥T ↦ φ i)) ≤ LinearMap.ker eval := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact hu i hi
    ext j
    exact hle (hspan j)
  let M_T := M.submatrix (Subtype.val : T → r) id
  have hker_sub : LinearMap.ker M_T.mulVecLin = LinearMap.ker M.mulVecLin := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    refine ⟨fun hu ↦ hker_eq u fun i hi ↦ congrFun hu ⟨i, hi⟩, fun hu ↦ ?_⟩
    ext ⟨i, _⟩
    exact congrFun hu i
  have hrank_eq : M_T.rank = M.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M_T.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [_root_.Matrix.finrank_range_mulVecLin] at h1 h2
    rw [hker_sub] at h1
    omega
  have hrank_full : M_T.rank = T.card := by
    let R := LinearMap.range M_T.mulVecLin
    have hR_top : R = ⊤ := by
      by_contra hne
      have hlt : Module.finrank ℝ R < Fintype.card T := by
        simpa [Module.finrank_pi] using
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      let B := Module.Basis.ofVectorSpace ℝ R
      let ι := Module.Basis.ofVectorSpaceIndex ℝ R
      have hcard_ι : Fintype.card ι = Module.finrank ℝ R :=
        (Module.finrank_eq_card_basis B).symm
      let evalR : (↥T → ℝ) →ₗ[ℝ] (ι → ℝ) :=
        { toFun := fun c k ↦ ∑ i : ↥T, c i * (B k : ↥T → ℝ) i
          map_add' := fun c₁ c₂ ↦ by
            ext k
            simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a c ↦ by
            ext k
            simp [mul_assoc, Finset.mul_sum] }
      have hle : Module.finrank ℝ (LinearMap.range evalR) ≤ Module.finrank ℝ R := by
        have h := Submodule.finrank_le (LinearMap.range evalR)
        rw [Module.finrank_pi ℝ, hcard_ι] at h
        exact h
      have hrn := LinearMap.finrank_range_add_finrank_ker evalR
      rw [Module.finrank_pi ℝ] at hrn
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker evalR) := by omega
      have hker_ne : LinearMap.ker evalR ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        exact lt_irrefl 0 hker_pos
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hsum : (∑ i : ↥T, c i • φ i) = 0 := by
        rw [LinearMap.ext_iff]
        intro u
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        let y : R := ⟨M_T *ᵥ u, LinearMap.mem_range_self M_T.mulVecLin u⟩
        have hy_eq : (y : ↥T → ℝ) = ∑ k : ι, B.repr y k • (B k : ↥T → ℝ) := by
          have h := congrArg Subtype.val (B.sum_repr y).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at h
          exact h
        have hterm : ∀ i : ↥T, (M *ᵥ u) i.val = ∑ k : ι, B.repr y k * (B k : ↥T → ℝ) i := by
          intro i
          have hi := congrFun hy_eq i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
          exact hi
        calc
          ∑ i : ↥T, c i * (M *ᵥ u) i.val
              = ∑ i : ↥T, c i * ∑ k : ι, B.repr y k * (B k : ↥T → ℝ) i := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
          _ = ∑ k : ι, B.repr y k * ∑ i : ↥T, c i * (B k : ↥T → ℝ) i := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          _ = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hk := congrFun (LinearMap.mem_ker.mp hc_mem) k
            dsimp only [evalR, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk
            rw [hk, mul_zero]
      exact hc_ne (funext (Fintype.linearIndependent_iff.mp hlin c hsum))
    have hrank_coe : M_T.rank = Fintype.card T := by
      rw [← _root_.Matrix.finrank_range_mulVecLin,
        show LinearMap.range M_T.mulVecLin = R from rfl, hR_top, finrank_top,
        Module.finrank_pi ℝ]
    simpa [Fintype.card_coe] using hrank_coe
  exact ⟨T, hrank_full, hrank_full.symm.trans hrank_eq, hker_eq⟩

end SubmatrixRank

/-! ### Active-constraint Carathéodory sparsity and local uniqueness -/

section ActiveConstraintSparsity

/-- Active-constraint Carathéodory sparsity for `polyhedronHull Q A b` when
`A.halfspacePolyhedron b` has nonempty interior and `ker Q ⊓ ker A = ⊥`. -/
theorem exists_fullRowRank_binding_of_interior
    {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hint : (interior (A.halfspacePolyhedron b)).Nonempty)
    (hker : LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥)
    {x : n → ℝ} (hx : x ∈ polyhedronHull Q A b) :
    ∃ (w : p → ℝ) (T : Finset m),
      w ∈ A.halfspacePolyhedron b ∧
      Q *ᵥ w = x ∧
      (T : Set m) ⊆ polyhedronBindingSet A b w ∧
      (A.submatrix (Subtype.val : T → m) id).rank = T.card ∧
      min A.rank (Fintype.card p - Q.rank) ≤ T.card ∧
      (Fintype.card p - Q.rank ≤ A.rank →
        T.card = Fintype.card p - Q.rank ∧
        LinearMap.ker Q.mulVecLin ⊓
          LinearMap.ker (A.submatrix (Subtype.val : T → m) id).mulVecLin = ⊥) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hne : (A.halfspacePolyhedron b).Nonempty := hint.mono interior_subset
  obtain ⟨w₀, hw₀, hQw₀⟩ := (mem_polyhedronHull_iff_of_nonempty hne).mp hx
  have hQle : Q.rank ≤ Fintype.card p := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [_root_.Matrix.finrank_range_mulVecLin, Module.finrank_pi ℝ] at hrn
    omega
  have hstep : ∀ (r : ℕ), r ≤ Fintype.card p - Q.rank →
      ∃ (w : p → ℝ) (T : Finset m),
        w ∈ A.halfspacePolyhedron b ∧
        Q *ᵥ w = x ∧
        (T : Set m) ⊆ polyhedronBindingSet A b w ∧
        (A.submatrix (Subtype.val : T → m) id).rank = T.card ∧
        T.card = r ∧
        Module.finrank ℝ
          ((LinearMap.ker Q.mulVecLin ⊓
            LinearMap.ker (A.submatrix (Subtype.val : T → m) id).mulVecLin :
              Submodule ℝ (p → ℝ))) +
          Q.rank + T.card = Fintype.card p := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨w₀, ∅, hw₀, hQw₀, by simp, ?_, rfl, ?_⟩
      · let A0 := A.submatrix (Subtype.val : (∅ : Finset m) → m) id
        have hrange0 : LinearMap.range A0.mulVecLin = ⊥ := by
          ext y
          simp only [Submodule.mem_bot]
          refine ⟨fun _ ↦ funext fun ⟨_, hi⟩ ↦ absurd hi (Finset.notMem_empty _), ?_⟩
          rintro rfl
          exact zero_mem _
        rw [← _root_.Matrix.finrank_range_mulVecLin,
          show LinearMap.range A0.mulVecLin = ⊥ from hrange0, finrank_bot, Finset.card_empty]
      · let A0 := A.submatrix (Subtype.val : (∅ : Finset m) → m) id
        have hker0 : LinearMap.ker A0.mulVecLin = ⊤ := by
          rw [eq_top_iff]
          intro u _
          rw [LinearMap.mem_ker, mulVecLin_apply]
          ext ⟨_, hi⟩
          exact absurd hi (Finset.notMem_empty _)
        have hinf : LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A0.mulVecLin =
            LinearMap.ker Q.mulVecLin := by
          rw [hker0, inf_top_eq]
        have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
        rw [_root_.Matrix.finrank_range_mulVecLin, Module.finrank_pi ℝ] at hrn
        rw [hinf, Finset.card_empty]
        omega
    | succ r ih =>
      intro hr_le
      obtain ⟨w, T, hw, hQw, hbind, hrank, hcard, hdim⟩ := ih (Nat.le_of_succ_le hr_le)
      let A_T := A.submatrix (Subtype.val : T → m) id
      let K : Submodule ℝ (p → ℝ) := LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A_T.mulVecLin
      have hK_pos : 0 < Module.finrank ℝ K := by
        have hlt : T.card + Q.rank < Fintype.card p := Nat.lt_sub_iff_add_lt.mp (hcard ▸ hr_le)
        have hdimK : Module.finrank ℝ K + Q.rank + T.card = Fintype.card p := hdim
        omega
      have hK_ne : K ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hK_pos
        exact lt_irrefl 0 hK_pos
      obtain ⟨v, hvK, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
      have hvQ : Q *ᵥ v = 0 := LinearMap.mem_ker.mp hvK.1
      have hvT : ∀ j ∈ T, (A *ᵥ v) j = 0 := fun j hj ↦
        congrFun (LinearMap.mem_ker.mp hvK.2) ⟨j, hj⟩
      have hvA : A *ᵥ v ≠ 0 := by
        intro h0
        have hv_inf : v ∈ LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A.mulVecLin :=
          ⟨hvK.1, h0⟩
        rw [hker, Submodule.mem_bot] at hv_inf
        exact hv_ne hv_inf
      obtain ⟨t, i, hAvi, hw', hbi⟩ := exists_add_smul_mem_binding_of_mem hw hvA
      have hiT : i ∉ T := fun hi_mem ↦ hAvi (hvT i hi_mem)
      let T' : Finset m := insert i T
      let A_T' := A.submatrix (Subtype.val : T' → m) id
      have hcard' : T'.card = r + 1 := by
        rw [Finset.card_insert_of_notMem hiT, hcard]
      have hQw' : Q *ᵥ (w + t • v) = x := by
        rw [mulVec_add, mulVec_smul, hQw, hvQ, smul_zero, add_zero]
      have hbind' : (T' : Set m) ⊆ polyhedronBindingSet A b (w + t • v) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · exact hbi
        · rw [mem_polyhedronBindingSet_iff, mulVec_add, mulVec_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hvT j hjT, mul_zero, add_zero]
          exact hbind hjT
      let K' : Submodule ℝ (p → ℝ) := LinearMap.ker Q.mulVecLin ⊓ LinearMap.ker A_T'.mulVecLin
      let φ : K →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ (A *ᵥ u.val) i
          map_add' := fun u₁ u₂ ↦ by simp [mulVec_add]
          map_smul' := fun c u ↦ by simp [mulVec_smul] }
      have hrangeφ : LinearMap.range φ = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨(c / (A *ᵥ v) i) • ⟨v, hvK⟩, ?_⟩
        change (A *ᵥ ((c / (A *ᵥ v) i) • v)) i = c
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hAvi]
      let eK : LinearMap.ker φ ≃ₗ[ℝ] K' :=
        { toFun := fun u ↦ ⟨u.val.val, u.val.property.1, LinearMap.mem_ker.mpr
            (funext fun ⟨j, hj⟩ ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hjT
            · exact LinearMap.mem_ker.mp u.property
            · exact congrFun (LinearMap.mem_ker.mp u.val.property.2) ⟨j, hjT⟩)⟩
          invFun := fun u ↦ ⟨⟨u.val, u.property.1, LinearMap.mem_ker.mpr (funext fun ⟨j, hj⟩ ↦
            congrFun (LinearMap.mem_ker.mp u.property.2) ⟨j, Finset.mem_insert_of_mem hj⟩)⟩,
            congrFun (LinearMap.mem_ker.mp u.property.2) ⟨i, Finset.mem_insert_self i T⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hrnφ := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrangeφ, finrank_top, Module.finrank_self, eK.finrank_eq] at hrnφ
      have hdim' : Module.finrank ℝ K' + Q.rank + T'.card = Fintype.card p := by
        change Module.finrank ℝ K + Q.rank + T.card = Fintype.card p at hdim
        omega
      let ψ : LinearMap.ker A_T.mulVecLin →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ (A *ᵥ u.val) i
          map_add' := fun u₁ u₂ ↦ by simp [mulVec_add]
          map_smul' := fun c u ↦ by simp [mulVec_smul] }
      have hrangeψ : LinearMap.range ψ = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨(c / (A *ᵥ v) i) • ⟨v, hvK.2⟩, ?_⟩
        change (A *ᵥ ((c / (A *ᵥ v) i) • v)) i = c
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hAvi]
      let eA : LinearMap.ker ψ ≃ₗ[ℝ] LinearMap.ker A_T'.mulVecLin :=
        { toFun := fun u ↦ ⟨u.val.val, LinearMap.mem_ker.mpr (funext fun ⟨j, hj⟩ ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hjT
            · exact LinearMap.mem_ker.mp u.property
            · exact congrFun (LinearMap.mem_ker.mp u.val.property) ⟨j, hjT⟩)⟩
          invFun := fun u ↦ ⟨⟨u.val, LinearMap.mem_ker.mpr (funext fun ⟨j, hj⟩ ↦
            congrFun (LinearMap.mem_ker.mp u.property) ⟨j, Finset.mem_insert_of_mem hj⟩)⟩,
            congrFun (LinearMap.mem_ker.mp u.property) ⟨i, Finset.mem_insert_self i T⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hrnψ := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hrangeψ, finrank_top, Module.finrank_self, eA.finrank_eq] at hrnψ
      have hrnAT := LinearMap.finrank_range_add_finrank_ker A_T.mulVecLin
      have hrnAT' := LinearMap.finrank_range_add_finrank_ker A_T'.mulVecLin
      rw [_root_.Matrix.finrank_range_mulVecLin, Module.finrank_pi ℝ] at hrnAT hrnAT'
      have hrank' : A_T'.rank = T'.card := by
        change A_T.rank = T.card at hrank
        omega
      exact ⟨w + t • v, T', hw', hQw', hbind', hrank', hcard', hdim'⟩
  obtain ⟨w, T, hw, hQw, hbind, hrank, hcard, hdim⟩ := hstep (Fintype.card p - Q.rank) le_rfl
  have hker_bot : LinearMap.ker Q.mulVecLin ⊓
      LinearMap.ker (A.submatrix (Subtype.val : T → m) id).mulVecLin = ⊥ := by
    have hfin0 : Module.finrank ℝ ((LinearMap.ker Q.mulVecLin ⊓
        LinearMap.ker (A.submatrix (Subtype.val : T → m) id).mulVecLin :
          Submodule ℝ (p → ℝ))) = 0 := by
      omega
    exact Submodule.finrank_eq_zero.mp hfin0
  refine ⟨w, T, hw, hQw, hbind, hrank, ?_, fun _ ↦ ⟨hcard, hker_bot⟩⟩
  rw [hcard]
  exact min_le_right A.rank (Fintype.card p - Q.rank)

/-- Uniqueness of a feasible vector `w ∈ A.halfspacePolyhedron b` satisfying `Q *ᵥ w = x` and
binding `T` when
`LinearMap.ker (Q * V).mulVecLin ⊓ LinearMap.ker ((A_{-S})_T * V).mulVecLin = ⊥`. -/
theorem unique_of_polyhedronBindingSet_ker_eq_bot
    {m n p d : Type*} [Finite m] [Fintype p] [Fintype d]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0)
    (T : Finset {i // i ∉ polyhedronMaxAffineSet A b})
    (hkerT : LinearMap.ker (Q * V).mulVecLin ⊓
      LinearMap.ker
        (((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id).submatrix
          (Subtype.val : T → {i // i ∉ polyhedronMaxAffineSet A b}) id) * V).mulVecLin = ⊥)
    {x : n → ℝ} {w₁ w₂ : p → ℝ}
    (hw₁ : w₁ ∈ A.halfspacePolyhedron b) (hQw₁ : Q *ᵥ w₁ = x)
    (hT₁ : ∀ i ∈ T, i.val ∈ polyhedronBindingSet A b w₁)
    (hw₂ : w₂ ∈ A.halfspacePolyhedron b) (hQw₂ : Q *ᵥ w₂ = x)
    (hT₂ : ∀ i ∈ T, i.val ∈ polyhedronBindingSet A b w₂) :
    w₁ = w₂ := by
  let S := polyhedronMaxAffineSet A b
  let A_S := A.submatrix (Subtype.val : S → m) id
  have hdiff_ker : w₁ - w₂ ∈ LinearMap.ker A_S.mulVecLin := by
    ext ⟨i, hi⟩
    rw [mulVecLin_apply]
    change (A *ᵥ (w₁ - w₂)) i = 0
    have h1 : (A *ᵥ w₁) i = b i := hi w₁ hw₁
    have h2 : (A *ᵥ w₂) i = b i := hi w₂ hw₂
    rw [mulVec_sub, Pi.sub_apply, h1, h2, sub_self]
  rw [← range_mulVecLin_eq_ker_of_submatrix A b ⟨w₁, hw₁⟩ V hd hVker hVA] at hdiff_ker
  obtain ⟨u, hu⟩ := hdiff_ker
  have hVu : V *ᵥ u = w₁ - w₂ := hu
  have huQ : u ∈ LinearMap.ker (Q * V).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, hVu, mulVec_sub, hQw₁, hQw₂, sub_self]
  have huT : u ∈ LinearMap.ker
      (((A.submatrix (Subtype.val : {i // i ∉ S} → m) id).submatrix
        (Subtype.val : T → {i // i ∉ S}) id) * V).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, hVu]
    ext ⟨i, hi⟩
    change (A *ᵥ (w₁ - w₂)) i.val = 0
    have h1 : (A *ᵥ w₁) i.val = b i.val := hT₁ i hi
    have h2 : (A *ᵥ w₂) i.val = b i.val := hT₂ i hi
    rw [mulVec_sub, Pi.sub_apply, h1, h2, sub_self]
  have hu_bot : u ∈ LinearMap.ker (Q * V).mulVecLin ⊓
      LinearMap.ker
        (((A.submatrix (Subtype.val : {i // i ∉ S} → m) id).submatrix
          (Subtype.val : T → {i // i ∉ S}) id) * V).mulVecLin :=
    ⟨huQ, huT⟩
  rw [hkerT, Submodule.mem_bot] at hu_bot
  rw [hu_bot, mulVec_zero] at hVu
  exact sub_eq_zero.mp hVu.symm

/-- Active-constraint Carathéodory sparsity and local uniqueness in `polyhedronHull Q A b`
for any nonempty half-space polyhedron `A.halfspacePolyhedron b`. -/
theorem exists_fullRowRank_binding_polyhedronHull
    {m n p d : Type*} [Finite m] [Finite n] [Fintype p] [Fintype d]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0)
    (hker : LinearMap.ker (Q * V).mulVecLin ⊓
      LinearMap.ker
        (A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *
          V).mulVecLin = ⊥)
    {x : n → ℝ} (hx : x ∈ polyhedronHull Q A b) :
    ∃ (w : p → ℝ) (T : Finset {i // i ∉ polyhedronMaxAffineSet A b}),
      w ∈ A.halfspacePolyhedron b ∧
      Q *ᵥ w = x ∧
      (∀ i ∈ T, i.val ∈ polyhedronBindingSet A b w) ∧
      ((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id).submatrix
        (Subtype.val : T → {i // i ∉ polyhedronMaxAffineSet A b}) id).rank = T.card ∧
      min (A.rank - (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).rank)
          (polyhedronDim A b - (Q * V).rank) ≤ T.card ∧
      T.card = polyhedronDim A b - (Q * V).rank ∧
      LinearMap.ker (Q * V).mulVecLin ⊓
        LinearMap.ker
          (((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id).submatrix
            (Subtype.val : T → {i // i ∉ polyhedronMaxAffineSet A b}) id) * V).mulVecLin = ⊥ ∧
      ∀ w' ∈ A.halfspacePolyhedron b, Q *ᵥ w' = x →
        (∀ i ∈ T, i.val ∈ polyhedronBindingSet A b w') → w' = w := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let S := polyhedronMaxAffineSet A b
  let A_compl := A.submatrix (Subtype.val : {i // i ∉ S} → m) id
  have ⟨ξ, hξP⟩ := hne
  have hξ : ∀ i ∈ S, (A *ᵥ ξ) i = b i :=
    polyhedronMaxAffineSet_subset_polyhedronBindingSet hξP
  let Q' := Q * V
  let A' := A_compl * V
  let b' := (fun i : {i // i ∉ S} ↦ b i.val) - A_compl *ᵥ ξ
  have hint' : (interior (A'.halfspacePolyhedron b')).Nonempty :=
    interior_reducedPolyhedron_nonempty A b hne ξ hξ V hd hVker hVA
  obtain ⟨w₀, hw₀, hQw₀⟩ := (mem_polyhedronHull_iff_of_nonempty hne).mp hx
  obtain ⟨w₀', hw₀', hw₀_eq⟩ :=
    (halfspacePolyhedron_subspace_bijOn A b hne ξ hξ V hd hVker hVA).surjOn hw₀
  have hx' : x - Q *ᵥ ξ ∈ polyhedronHull Q' A' b' := by
    rw [mem_polyhedronHull_iff_of_nonempty (hint'.mono interior_subset)]
    refine ⟨w₀', hw₀', ?_⟩
    rw [← mulVec_mulVec, ← hQw₀, ← hw₀_eq, mulVec_add]
    abel
  obtain ⟨w', T, hw', hQ'w', hT', hrank', _, hfull'⟩ :=
    exists_fullRowRank_binding_of_interior Q' A' b' hint' hker hx'
  have hsub_le : Fintype.card d - Q'.rank ≤ A'.rank := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker Q'.mulVecLin) (LinearMap.ker A'.mulVecLin)
    rw [hker, finrank_bot, add_zero] at hsup
    have hle_d : Module.finrank ℝ
        ((LinearMap.ker Q'.mulVecLin ⊔ LinearMap.ker A'.mulVecLin : Submodule ℝ (d → ℝ))) ≤
        Fintype.card d := by
      simpa [Module.finrank_pi] using
        Submodule.finrank_le
          ((LinearMap.ker Q'.mulVecLin ⊔ LinearMap.ker A'.mulVecLin : Submodule ℝ (d → ℝ)))
    have hrnQ' := LinearMap.finrank_range_add_finrank_ker Q'.mulVecLin
    have hrnA' := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
    rw [_root_.Matrix.finrank_range_mulVecLin, Module.finrank_pi ℝ] at hrnQ' hrnA'
    omega
  obtain ⟨hcard', hkerT'⟩ := hfull' hsub_le
  let w := ξ + V *ᵥ w'
  have hw : w ∈ A.halfspacePolyhedron b :=
    (halfspacePolyhedron_subspace_bijOn A b hne ξ hξ V hd hVker hVA).mapsTo hw'
  have hQw : Q *ᵥ w = x := by
    dsimp only [w]
    rw [mulVec_add, mulVec_mulVec, show Q * V = Q' from rfl, hQ'w']
    abel
  have hT : ∀ i ∈ T, i.val ∈ polyhedronBindingSet A b w := by
    intro i hi
    exact (mem_polyhedronBindingSet_subspace_iff A b ξ V w' i).mp (hT' hi)
  let A_T := A_compl.submatrix (Subtype.val : T → {i // i ∉ S}) id
  have hA'_sub : A'.submatrix (Subtype.val : T → {i // i ∉ S}) id = A_T * V := by
    ext i j
    rfl
  have hrank : A_T.rank = T.card := by
    have hle1 : A_T.rank ≤ T.card := by
      have h := Submodule.finrank_le (LinearMap.range A_T.mulVecLin)
      rw [_root_.Matrix.finrank_range_mulVecLin, Module.finrank_pi ℝ, Fintype.card_coe] at h
      exact h
    have hle2 : (A_T * V).rank ≤ A_T.rank := _root_.Matrix.rank_mul_le_left A_T V
    rw [hA'_sub] at hrank'
    omega
  have hcard : T.card = polyhedronDim A b - (Q * V).rank := by
    rw [← hd]
    exact hcard'
  have hkerT : LinearMap.ker (Q * V).mulVecLin ⊓ LinearMap.ker (A_T * V).mulVecLin = ⊥ := by
    rw [← hA'_sub]
    exact hkerT'
  have hmin : min (A.rank - (A.submatrix (Subtype.val : S → m) id).rank)
      (polyhedronDim A b - (Q * V).rank) ≤ T.card := by
    rw [hcard]
    exact min_le_right _ _
  refine ⟨w, T, hw, hQw, hT, hrank, hmin, hcard, hkerT, fun w' hw' hQw' hT' ↦ ?_⟩
  exact unique_of_polyhedronBindingSet_ker_eq_bot Q A b V hd hVker hVA T hkerT
    hw' hQw' hT' hw hQw hT

end ActiveConstraintSparsity

/-! ### Sparse polyhedral least-squares attainment -/

section SparseLeastSquares

/-- Sparse polyhedral least-squares attainment: minimizing
`(1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2` over `β ∈ A.halfspacePolyhedron b` admits a
solution `βhat` binding `polyhedronDim A b - (X * V).rank` full-row-rank constraints of `A_{-S}`. -/
theorem exists_sparse_polyhedral_least_squares
    {m n p d : Type*} [Finite m] [Fintype n] [Fintype p] [Fintype d]
    (X : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0)
    (hker : LinearMap.ker (X * V).mulVecLin ⊓
      LinearMap.ker
        (A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *
          V).mulVecLin = ⊥)
    (y : n → ℝ) :
    ∃ (βhat : p → ℝ) (T : Finset {i // i ∉ polyhedronMaxAffineSet A b}),
      βhat ∈ A.halfspacePolyhedron b ∧
      (∀ β ∈ A.halfspacePolyhedron b,
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - X *ᵥ βhat)‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2) ∧
      (∀ i ∈ T, i.val ∈ polyhedronBindingSet A b βhat) ∧
      ((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id).submatrix
        (Subtype.val : T → {i // i ∉ polyhedronMaxAffineSet A b}) id).rank = T.card ∧
      min (A.rank - (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).rank)
          (polyhedronDim A b - (X * V).rank) ≤ T.card ∧
      T.card = polyhedronDim A b - (X * V).rank ∧
      LinearMap.ker (X * V).mulVecLin ⊓
        LinearMap.ker
          (((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id).submatrix
            (Subtype.val : T → {i // i ∉ polyhedronMaxAffineSet A b}) id) * V).mulVecLin = ⊥ := by
  let K : Set (WithLp 2 (n → ℝ)) := {z | z.ofLp ∈ polyhedronHull X A b}
  have hKne : K.Nonempty := by
    have ⟨β₀, hβ₀⟩ := hne
    refine ⟨WithLp.toLp 2 (X *ᵥ β₀), ?_⟩
    rw [Set.mem_ofPred_eq, WithLp.ofLp_toLp, mem_polyhedronHull_iff_of_nonempty hne]
    exact ⟨β₀, hβ₀, rfl⟩
  have hKcl : IsClosed K :=
    (isClosed_polyhedronHull X A b).preimage
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i)
  have hKconv : Convex ℝ K := by
    intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum
    exact convex_polyhedronHull X A b hz₁ hz₂ hc₁ hc₂ hsum
  obtain ⟨zhat, hzhat, _⟩ :=
    VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hKne hKcl hKconv
      (WithLp.toLp 2 y)
  rw [VariationalAnalysis.mem_nearestPts_iff] at hzhat
  obtain ⟨hzhatK, hzhat_min⟩ := hzhat
  obtain ⟨βhat, T, hβhat, hXβhat, hT, hrank, hmin, hcard, hkerT, _⟩ :=
    exists_fullRowRank_binding_polyhedronHull X A b hne V hd hVker hVA hker hzhatK
  refine ⟨βhat, T, hβhat, fun β hβ ↦ ?_, hT, hrank, hmin, hcard, hkerT⟩
  have hmemK : WithLp.toLp 2 (X *ᵥ β) ∈ K := by
    rw [Set.mem_ofPred_eq, WithLp.ofLp_toLp, mem_polyhedronHull_iff_of_nonempty hne]
    exact ⟨β, hβ, rfl⟩
  have hdist := hzhat_min (WithLp.toLp 2 (X *ᵥ β)) hmemK
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have hsub1 : WithLp.toLp 2 y - zhat = WithLp.toLp 2 (y - X *ᵥ βhat) := by
    ext i
    simp [hXβhat]
  have hsub2 : WithLp.toLp 2 y - WithLp.toLp 2 (X *ᵥ β) = WithLp.toLp 2 (y - X *ᵥ β) := by
    ext i
    simp
  rw [hsub1, hsub2] at hdist
  have hsq : ‖WithLp.toLp 2 (y - X *ᵥ βhat)‖ ^ 2 ≤ ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (y - X *ᵥ βhat)),
      norm_nonneg (WithLp.toLp 2 (y - X *ᵥ β))]
  linarith

end SparseLeastSquares

end PaperLib.Matrix
