module

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Neighborhood Lights Out Game: Matrix Equations and Winnability Criteria

This module develops the linear-algebraic theory of the neighborhood lights out game on finite
simple graphs `G : SimpleGraph V` using the closed neighborhood matrix
`neighborhoodMatrix G R = 1 + G.adjMatrix R`:

1. **Order-independence and linear realization**:
   - `PaperLib.SimpleGraph.neighborhoodToggle_eq_add_mulVec_single`: toggling a vertex `v` adds
     the `v`-th column of `neighborhoodMatrix G R` to the labeling.
   - `PaperLib.SimpleGraph.neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec`: the terminal labeling
     after a toggle sequence `vs : List V` depends only on the vertex toggle counts `vs.count v`.
   - `PaperLib.SimpleGraph.toggleListOfVec`,
     `PaperLib.SimpleGraph.neighborhoodPlay_toggleListOfVec`: for `1 ≤ m` (`[NeZero m]`), every
     toggle vector `x : V → ZMod m` is realized by an explicit list of vertex toggles.
2. **Exact characterizations over `ZMod m`**:
   - `PaperLib.SimpleGraph.isNeighborhoodWinnable_zmod_iff`: `lam : V → ZMod m` is
     `(N, m)`-winnable if and only if `neighborhoodMatrix G (ZMod m) *ᵥ x = -lam` has a solution.
   - `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod_iff_surjective`,
     `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod_iff_isUnit_det`,
     `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod_iff_ker_eq_bot`: `G` is
     `(N, m)`-always winnable if and only if multiplication by `neighborhoodMatrix G (ZMod m)` is
     surjective, equivalently injective, equivalently its determinant is a unit in `ZMod m`.
3. **Null-vector obstruction and concrete witnesses**:
   - `PaperLib.SimpleGraph.not_isNeighborhoodWinnable_of_dotProduct_ne_zero`: any vector
     `y : V → R` in the kernel of `neighborhoodMatrix G R` pairs to `0` with every winnable
     labeling.
   - Concrete witnesses on `pathGraph 1` (always winnable for every `m ≥ 1`) and `pathGraph 2`
     (non-winnable for every `m ≥ 2`).

## Main definitions

- `PaperLib.SimpleGraph.toggleListOfVec`

## Main results

- `PaperLib.SimpleGraph.neighborhoodToggle_eq_add_mulVec_single`
- `PaperLib.SimpleGraph.neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec`
- `PaperLib.SimpleGraph.neighborhoodPlay_toggleListOfVec`
- `PaperLib.SimpleGraph.isNeighborhoodWinnable_zmod_iff`
- `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod_iff_surjective`
- `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod_iff_isUnit_det`
- `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod_iff_ker_eq_bot`
- `PaperLib.SimpleGraph.not_isNeighborhoodWinnable_of_dotProduct_ne_zero`
- `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_pathGraph_one`
- `PaperLib.SimpleGraph.not_isNeighborhoodAlwaysWinnable_pathGraph_two`

## References

* K. Sutner, *Linear cellular automata and the garden-of-eden*, Math. Intelligencer **11** (1989),
  49–53, doi:10.1007/BF03023823.
* M. Anderson and T. Feil, *Turning Lights Out with linear algebra*, Math. Mag. **71** (1998),
  300–303, doi:10.1080/0025570X.1998.11996658.
* A. T. Amin, L. H. Clark, and P. J. Slater, *Parity dimension for graphs*, Discrete Math. **187**
  (1998), 1–17, doi:10.1016/S0012-365X(97)00242-2.
* Brittany Doherty, Christian J. Miller, Darren B. Parker, *Some Winnability Results for the
  Neighborhood and Group Labeling Lights Out Games*, arXiv:2405.02202 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Matrix Finset

section MatrixRealization

variable {V R : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Toggling vertex `v` adds the `v`-th column `neighborhoodMatrix G R *ᵥ Pi.single v 1` to the
current vertex labeling. -/
theorem neighborhoodToggle_eq_add_mulVec_single [NonAssocSemiring R]
    (v : V) (lam : V → R) :
    neighborhoodToggle G v lam = lam + neighborhoodMatrix G R *ᵥ Pi.single v (1 : R) := by
  classical
  ext w
  rw [Pi.add_apply, neighborhoodToggle_def]
  have hcol : (neighborhoodMatrix G R *ᵥ Pi.single v (1 : R)) w = neighborhoodMatrix G R w v := by
    simp [Matrix.mulVec_single, Matrix.col_apply]
  rw [hcol, neighborhoodMatrix_apply]
  have hsymm : (w = v ∨ G.Adj w v) ↔ (w = v ∨ G.Adj v w) := by simp [adj_comm]
  by_cases h₁ : w = v ∨ G.Adj v w
  · simp [h₁, hsymm.mpr h₁]
  · simp [h₁, mt hsymm.mp h₁]

/-- Order-independence of the neighborhood lights out game: the terminal labeling after playing
`vs : List V` equals `lam + neighborhoodMatrix G R *ᵥ (fun v ↦ (vs.count v : R))`. -/
theorem neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec [Semiring R]
    (vs : List V) (lam : V → R) :
    neighborhoodPlay G vs lam = lam + neighborhoodMatrix G R *ᵥ (fun v ↦ (vs.count v : R)) := by
  induction vs generalizing lam with
  | nil =>
      rw [neighborhoodPlay_nil]
      have hz : (fun v : V ↦ (([] : List V).count v : R)) = 0 := by ext v; simp
      rw [hz, Matrix.mulVec_zero, add_zero]
  | cons v vs ih =>
      rw [neighborhoodPlay_cons, ih, neighborhoodToggle_eq_add_mulVec_single G, add_assoc,
        ← Matrix.mulVec_add]
      congr 2
      ext u
      simp only [Pi.add_apply, Pi.single_apply, List.count_cons, beq_iff_eq]
      by_cases huv : u = v
      · subst huv; simp [add_comm]
      · simp [huv, Ne.symm huv]

omit [DecidableEq V] in
/-- A list of vertices realizing a toggle count vector `x : V → ZMod m`. -/
@[expose] noncomputable def toggleListOfVec {m : ℕ} (x : V → ZMod m) : List V :=
  Finset.univ.toList.flatMap fun v ↦ List.replicate (x v).val v

omit [DecidableEq V] in
theorem toggleListOfVec_def {m : ℕ} (x : V → ZMod m) :
    toggleListOfVec x = Finset.univ.toList.flatMap fun v ↦ List.replicate (x v).val v :=
  rfl

@[simp]
theorem count_toggleListOfVec {m : ℕ} (x : V → ZMod m) (w : V) :
    (toggleListOfVec x).count w = (x w).val := by
  rw [toggleListOfVec, List.count_flatMap]
  have hnodup : (Finset.univ : Finset V).toList.Nodup := Finset.nodup_toList Finset.univ
  have hmem : w ∈ (Finset.univ : Finset V).toList := Finset.mem_toList.mpr (Finset.mem_univ w)
  have hsum : ∀ l : List V, l.Nodup → w ∈ l →
      (l.map fun v ↦ (List.replicate (x v).val v).count w).sum = (x w).val := by
    intro l hl hwl
    induction l with
    | nil => simp at hwl
    | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.nodup_cons] at hl ⊢
        rcases List.mem_cons.mp hwl with rfl | hwl'
        · have hzero : (l.map fun v ↦ (List.replicate (x v).val v).count w).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro k hk
            rcases List.mem_map.mp hk with ⟨v, hv, rfl⟩
            have hne : v ≠ w := fun h ↦ hl.1 (h ▸ hv)
            simp [List.count_replicate, hne]
          rw [hzero, add_zero]
          simp
        · have hne : a ≠ w := fun h ↦ hl.1 (h ▸ hwl')
          have h0 : (List.replicate (x a).val a).count w = 0 := by
            simp [List.count_replicate, hne]
          rw [h0, zero_add]
          exact ih hl.2 hwl'
  simpa [Function.comp_def] using hsum (Finset.univ : Finset V).toList hnodup hmem

/-- Playing `toggleListOfVec x` shifts the labeling by `neighborhoodMatrix G (ZMod m) *ᵥ x`. -/
theorem neighborhoodPlay_toggleListOfVec {m : ℕ} [NeZero m] (x : V → ZMod m)
    (lam : V → ZMod m) :
    neighborhoodPlay G (toggleListOfVec x) lam = lam + neighborhoodMatrix G (ZMod m) *ᵥ x := by
  rw [neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec G]
  congr 2
  ext v
  simp [count_toggleListOfVec]

end MatrixRealization

section ZModCriteria

variable {V R : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A labeling `lam : V → ZMod m` (`m ≠ 0`) is `(N, m)`-winnable if and only if the linear system
`neighborhoodMatrix G (ZMod m) *ᵥ x = -lam` admits a solution. -/
theorem isNeighborhoodWinnable_zmod_iff {m : ℕ} [NeZero m] (lam : V → ZMod m) :
    IsNeighborhoodWinnable G lam ↔ ∃ x : V → ZMod m, neighborhoodMatrix G (ZMod m) *ᵥ x = -lam := by
  constructor
  · rintro ⟨vs, hvs⟩
    refine ⟨fun v ↦ (vs.count v : ZMod m), ?_⟩
    rw [neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec G] at hvs
    exact eq_neg_of_add_eq_zero_right hvs
  · rintro ⟨x, hx⟩
    refine ⟨toggleListOfVec x, ?_⟩
    rw [neighborhoodPlay_toggleListOfVec G, hx, add_neg_cancel]

/-- A finite graph `G` is `(N, m)`-always winnable (`m ≠ 0`) if and only if multiplication by
`neighborhoodMatrix G (ZMod m)` is surjective. -/
theorem isNeighborhoodAlwaysWinnable_zmod_iff_surjective {m : ℕ} [NeZero m] :
    IsNeighborhoodAlwaysWinnable G (ZMod m) ↔
      Function.Surjective (neighborhoodMatrix G (ZMod m)).mulVecLin := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := (isNeighborhoodWinnable_zmod_iff G (-y)).mp (h (-y))
    exact ⟨x, by simpa [Matrix.mulVecLin_apply] using hx⟩
  · intro h lam
    obtain ⟨x, hx⟩ := h (-lam)
    exact (isNeighborhoodWinnable_zmod_iff G lam).mpr ⟨x, hx⟩

/-- A finite graph `G` is `(N, m)`-always winnable (`m ≠ 0`) if and only if the determinant of
`neighborhoodMatrix G (ZMod m)` is a unit in `ZMod m`. -/
theorem isNeighborhoodAlwaysWinnable_zmod_iff_isUnit_det {m : ℕ} [NeZero m] :
    IsNeighborhoodAlwaysWinnable G (ZMod m) ↔ IsUnit (neighborhoodMatrix G (ZMod m)).det := by
  rw [isNeighborhoodAlwaysWinnable_zmod_iff_surjective G]
  change Function.Surjective (neighborhoodMatrix G (ZMod m)).mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]

/-- A finite graph `G` is `(N, m)`-always winnable (`m ≠ 0`) if and only if
`neighborhoodMatrix G (ZMod m)` has trivial kernel. -/
theorem isNeighborhoodAlwaysWinnable_zmod_iff_ker_eq_bot {m : ℕ} [NeZero m] :
    IsNeighborhoodAlwaysWinnable G (ZMod m) ↔
      ∀ x : V → ZMod m, neighborhoodMatrix G (ZMod m) *ᵥ x = 0 → x = 0 := by
  rw [isNeighborhoodAlwaysWinnable_zmod_iff_surjective G]
  have hbij : Function.Surjective (neighborhoodMatrix G (ZMod m)).mulVecLin ↔
      Function.Injective (neighborhoodMatrix G (ZMod m)).mulVecLin := by
    have hs := Finite.surjective_iff_bijective
      (f := ((neighborhoodMatrix G (ZMod m)).mulVecLin : (V → ZMod m) → (V → ZMod m)))
    have hi := Finite.injective_iff_bijective
      (f := ((neighborhoodMatrix G (ZMod m)).mulVecLin : (V → ZMod m) → (V → ZMod m)))
    exact hs.trans hi.symm
  rw [hbij, injective_iff_map_eq_zero]
  simp

/-- Null-vector obstruction: if `y : V → R` lies in the kernel of `neighborhoodMatrix G R` and
`y ⬝ᵥ lam ≠ 0`, then `lam` is not winnable in the neighborhood lights out game over `R`. -/
theorem not_isNeighborhoodWinnable_of_dotProduct_ne_zero [CommRing R]
    {y lam : V → R} (hy : neighborhoodMatrix G R *ᵥ y = 0) (hdot : y ⬝ᵥ lam ≠ 0) :
    ¬ IsNeighborhoodWinnable G lam := by
  rintro ⟨vs, hvs⟩
  rw [neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec G] at hvs
  apply hdot
  have h1 : y ⬝ᵥ (lam + neighborhoodMatrix G R *ᵥ (fun v ↦ (vs.count v : R))) = 0 := by
    rw [hvs, dotProduct_zero]
  rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, transpose_neighborhoodMatrix G,
    hy, zero_dotProduct, add_zero] at h1
  exact h1

end ZModCriteria

section Witnesses

/-- The `1`-vertex path graph `pathGraph 1` is `(N, m)`-always winnable for every `m ≠ 0`. -/
theorem isNeighborhoodAlwaysWinnable_pathGraph_one (m : ℕ) [NeZero m] :
    IsNeighborhoodAlwaysWinnable (pathGraph 1) (ZMod m) := by
  rw [isNeighborhoodAlwaysWinnable_zmod_iff_ker_eq_bot]
  intro x hx
  ext i
  fin_cases i
  have h0 := congrFun hx 0
  simpa [neighborhoodMatrix_mulVec_apply, Finset.sum_eq_zero_iff] using h0

/-- For every `m ≥ 2`, the `2`-vertex path graph `pathGraph 2` is not `(N, m)`-always winnable. -/
theorem not_isNeighborhoodAlwaysWinnable_pathGraph_two {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsNeighborhoodAlwaysWinnable (pathGraph 2) (ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  let y : Fin 2 → ZMod m := ![1, -1]
  let lam : Fin 2 → ZMod m := ![1, 0]
  have hy : neighborhoodMatrix (pathGraph 2) (ZMod m) *ᵥ y = 0 := by
    ext i
    fin_cases i <;>
      simp [y, neighborhoodMatrix_mulVec_apply, neighborFinset_eq_filter, Finset.sum_filter,
        Fin.sum_univ_two, pathGraph_adj]
  have hdot : y ⬝ᵥ lam ≠ 0 := by
    simp [y, lam, dotProduct, Fin.sum_univ_two, h1ne0]
  intro hall
  exact not_isNeighborhoodWinnable_of_dotProduct_ne_zero (pathGraph 2) hy hdot (hall lam)

end Witnesses

end PaperLib.SimpleGraph
