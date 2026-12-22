module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Closed Radial Cones

This module develops the closed radial cone `VariationalAnalysis.closedRadialCone` in real
topological and seminormed vector spaces:

1. **Definition and cone structure**: `closedRadialCone S x₀` is the closure of
   `{c • (y - x₀) | 0 ≤ c, y ∈ S}`. We establish closedness, empty-set vanishing, set
   monotonicity, positive homogeneity under nonnegative scaling, origin and chord membership,
   translation invariance, continuous linear image inclusions, and invariance under taking the
   closure of `S`.
2. **Sequential characterization**: in any real seminormed space, `w ∈ closedRadialCone S x₀`
   iff there exist strictly positive scalars `l n > 0` and points `y n ∈ S` with
   `l n • (y n - x₀) → w` (with both sides false when `S = ∅`).
3. **Comparison with the positive Bouligand tangent cone**: `posTangentConeAt S x₀` is always
   contained in `closedRadialCone S x₀`, with equality when `S` is convex and `x₀ ∈ S`.
4. **Nontrivial witnesses**: positive and negative witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`,
   including strict inclusions `posTangentConeAt S x₀ ⊂ closedRadialCone S x₀` on nonconvex sets
   and convex agreement on a Euclidean closed unit ball.

## Main declarations

- `VariationalAnalysis.closedRadialCone`, `VariationalAnalysis.closedRadialCone_def`,
  `VariationalAnalysis.mem_closedRadialCone_iff`.
- `VariationalAnalysis.isClosed_closedRadialCone`, `VariationalAnalysis.closedRadialCone_empty`,
  `VariationalAnalysis.nonempty_of_mem_closedRadialCone`,
  `VariationalAnalysis.closedRadialCone_nonempty_iff`,
  `VariationalAnalysis.closedRadialCone_eq_empty_iff`,
  `VariationalAnalysis.closedRadialCone_mono`,
  `VariationalAnalysis.zero_mem_closedRadialCone`,
  `VariationalAnalysis.zero_mem_closedRadialCone_iff`,
  `VariationalAnalysis.sub_mem_closedRadialCone`,
  `VariationalAnalysis.closedRadialCone_translate`,
  `VariationalAnalysis.closedRadialCone_add_left`,
  `VariationalAnalysis.closedRadialCone_subset_of_sub_mem`,
  `VariationalAnalysis.smul_mem_closedRadialCone`,
  `VariationalAnalysis.smul_mem_closedRadialCone_iff`,
  `VariationalAnalysis.closedRadialCone_closure`,
  `VariationalAnalysis.image_closedRadialCone_subset`.
- `VariationalAnalysis.mem_closedRadialCone_iff_exists_seq`.
- `VariationalAnalysis.posTangentConeAt_subset_closedRadialCone`,
  `VariationalAnalysis.closedRadialCone_eq_posTangentConeAt_of_convex`.
- Concrete witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`:
  `VariationalAnalysis.closedRadialCone_Icc_zero_one_zero`,
  `VariationalAnalysis.posTangentConeAt_ssubset_closedRadialCone_pair_zero_one`,
  `VariationalAnalysis.posTangentConeAt_ssubset_closedRadialCone_parabola_zero`,
  `VariationalAnalysis.closedBall_euclidean_witness`.

## References

* Gulcin Dinc Yalcin, Refail Kasimbeyli, *On radially epidifferentiable functions and regularity
  conditions in nonconvex optimization*, arXiv:2209.02118 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

/-! ### Definition and basic cone structure -/

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The closed radial cone to `S : Set E` at `x₀ : E`, defined as the closure of
`{w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)}`. -/
def closedRadialCone (S : Set E) (x₀ : E) : Set E :=
  closure {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)}

/-- Definitional unfolding of `VariationalAnalysis.closedRadialCone`. -/
theorem closedRadialCone_def (S : Set E) (x₀ : E) :
    closedRadialCone S x₀ =
      closure {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.closedRadialCone`. -/
@[simp, grind =]
theorem mem_closedRadialCone_iff {S : Set E} {x₀ w : E} :
    w ∈ closedRadialCone S x₀ ↔
      w ∈ closure {u : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ u = c • (y - x₀)} :=
  Iff.rfl

/-- The closed radial cone `closedRadialCone S x₀` is always closed. -/
theorem isClosed_closedRadialCone (S : Set E) (x₀ : E) :
    IsClosed (closedRadialCone S x₀) :=
  isClosed_closure

/-- The closed radial cone to the empty set is empty. -/
@[simp]
theorem closedRadialCone_empty (x₀ : E) : closedRadialCone (∅ : Set E) x₀ = ∅ := by
  simp [closedRadialCone]

/-- Any member of `closedRadialCone S x₀` witnesses that `S` is nonempty. -/
theorem nonempty_of_mem_closedRadialCone {S : Set E} {x₀ w : E}
    (hw : w ∈ closedRadialCone S x₀) : S.Nonempty := by
  by_contra hS
  rw [not_nonempty_iff_eq_empty] at hS
  simp [hS] at hw

/-- The closed radial cone to `S` at `x₀` is nonempty iff `S` is nonempty. -/
theorem closedRadialCone_nonempty_iff (S : Set E) (x₀ : E) :
    (closedRadialCone S x₀).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    exact nonempty_of_mem_closedRadialCone hw
  · rintro ⟨y, hy⟩
    exact ⟨0, subset_closure ⟨0, y, le_rfl, hy, (zero_smul ℝ (y - x₀)).symm⟩⟩

/-- The closed radial cone to `S` at `x₀` is empty iff `S` is empty. -/
theorem closedRadialCone_eq_empty_iff (S : Set E) (x₀ : E) :
    closedRadialCone S x₀ = ∅ ↔ S = ∅ := by
  simp only [← not_nonempty_iff_eq_empty, closedRadialCone_nonempty_iff]

/-- The closed radial cone is monotone with respect to set inclusion. -/
@[gcongr]
theorem closedRadialCone_mono {S T : Set E} (hST : S ⊆ T) (x₀ : E) :
    closedRadialCone S x₀ ⊆ closedRadialCone T x₀ := by
  refine closure_mono ?_
  rintro _ ⟨c, y, hc, hy, rfl⟩
  exact ⟨c, y, hc, hST hy, rfl⟩

/-- Zero belongs to `closedRadialCone S x₀` whenever `S` is nonempty. -/
theorem zero_mem_closedRadialCone {S : Set E} (hS : S.Nonempty) (x₀ : E) :
    (0 : E) ∈ closedRadialCone S x₀ := by
  rcases hS with ⟨y, hy⟩
  exact subset_closure ⟨0, y, le_rfl, hy, (zero_smul ℝ (y - x₀)).symm⟩

/-- Zero belongs to `closedRadialCone S x₀` iff `S` is nonempty. -/
theorem zero_mem_closedRadialCone_iff {S : Set E} {x₀ : E} :
    (0 : E) ∈ closedRadialCone S x₀ ↔ S.Nonempty :=
  ⟨nonempty_of_mem_closedRadialCone, fun hS ↦ zero_mem_closedRadialCone hS x₀⟩

/-- Every displacement `y - x₀` with `y ∈ S` belongs to `closedRadialCone S x₀`. -/
theorem sub_mem_closedRadialCone {S : Set E} {y : E} (hy : y ∈ S) (x₀ : E) :
    y - x₀ ∈ closedRadialCone S x₀ :=
  subset_closure ⟨1, y, zero_le_one, hy, (one_smul ℝ (y - x₀)).symm⟩

/-- The closed radial cone is invariant under simultaneous translation of the set and base point.
-/
theorem closedRadialCone_translate (S : Set E) (x₀ a : E) :
    closedRadialCone ((· + a) '' S) (x₀ + a) = closedRadialCone S x₀ := by
  have hset :
      {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ (· + a) '' S ∧ w = c • (y - (x₀ + a))} =
        {w : E | ∃ (c : ℝ) (y : E), 0 ≤ c ∧ y ∈ S ∧ w = c • (y - x₀)} := by
    ext w
    constructor
    · rintro ⟨c, _, hc, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨c, y, hc, hy, by rw [add_sub_add_right_eq_sub]⟩
    · rintro ⟨c, y, hc, hy, rfl⟩
      exact ⟨c, y + a, hc, ⟨y, hy, rfl⟩, by rw [add_sub_add_right_eq_sub]⟩
  simp only [closedRadialCone, hset]

/-- Translating `S` by `x₀` shifts its closed radial cone at `0` to `x₀`. -/
theorem closedRadialCone_add_left (S : Set E) (x₀ : E) :
    closedRadialCone ((x₀ + ·) '' S) x₀ = closedRadialCone S 0 := by
  have hfun : (fun y : E ↦ x₀ + y) = (· + x₀) := funext fun y ↦ add_comm x₀ y
  simpa only [hfun, zero_add] using closedRadialCone_translate S 0 x₀

/-- If `C` is a closed positively homogeneous cone containing `y - x₀` for all `y ∈ S`, then
`closedRadialCone S x₀ ⊆ C`. -/
theorem closedRadialCone_subset_of_sub_mem {C : Set E} (hC : IsClosed C)
    (hcone : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : E⦄, v ∈ C → c • v ∈ C)
    {S : Set E} {x₀ : E} (hS : ∀ y ∈ S, y - x₀ ∈ C) :
    closedRadialCone S x₀ ⊆ C := by
  refine closure_minimal ?_ hC
  rintro _ ⟨c, y, hc, hy, rfl⟩
  exact hcone hc (hS y hy)

/-- Every vector in the positive (Bouligand) tangent cone `posTangentConeAt S x₀` lies in
`closedRadialCone S x₀`. -/
theorem posTangentConeAt_subset_closedRadialCone (S : Set E) (x₀ : E) :
    posTangentConeAt S x₀ ⊆ closedRadialCone S x₀ := by
  intro w hw
  rcases exists_fun_of_mem_tangentConeAt hw with ⟨_, l, _, c, d, -, hds, hcd⟩
  refine mem_closure_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
  exact ⟨(c n : ℝ), x₀ + d n, (c n).coe_nonneg, hn, by simp [NNReal.smul_def]⟩

end Basic

/-! ### Topological cone operations and convex comparison -/

section TopologicalOperations

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The closed radial cone is positively homogeneous: scaling any `w ∈ closedRadialCone S x₀` by
`c ≥ 0` preserves membership. (Note that `w ∈ closedRadialCone S x₀` already forces
`S.Nonempty`.) -/
theorem smul_mem_closedRadialCone [ContinuousConstSMul ℝ E] {S : Set E} {x₀ w : E}
    (hw : w ∈ closedRadialCone S x₀) {c : ℝ} (hc : 0 ≤ c) :
    c • w ∈ closedRadialCone S x₀ := by
  refine map_mem_closure (continuous_const_smul c) hw ?_
  rintro _ ⟨a, y, ha, hy, rfl⟩
  exact ⟨c * a, y, mul_nonneg hc ha, hy, (mul_smul c a (y - x₀)).symm⟩

/-- Positive scaling preserves membership in `closedRadialCone S x₀` in both directions. -/
theorem smul_mem_closedRadialCone_iff [ContinuousConstSMul ℝ E] {S : Set E} {x₀ w : E}
    {c : ℝ} (hc : 0 < c) :
    c • w ∈ closedRadialCone S x₀ ↔ w ∈ closedRadialCone S x₀ := by
  refine ⟨fun hcw ↦ ?_, fun hw ↦ smul_mem_closedRadialCone hw hc.le⟩
  have h := smul_mem_closedRadialCone hcw (inv_pos.mpr hc).le
  rwa [inv_smul_smul₀ hc.ne'] at h

/-- Replacing `S` by `closure S` does not change `closedRadialCone S x₀`. -/
@[simp]
theorem closedRadialCone_closure [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    (S : Set E) (x₀ : E) :
    closedRadialCone (closure S) x₀ = closedRadialCone S x₀ := by
  refine Subset.antisymm ?_ (closedRadialCone_mono subset_closure x₀)
  refine closure_minimal ?_ (isClosed_closedRadialCone S x₀)
  rintro _ ⟨c, y, hc, hy, rfl⟩
  let f : E → E := fun z ↦ c • (z + (-x₀))
  have hcont : Continuous f :=
    (continuous_const_smul c).comp (continuous_id.add continuous_const)
  have hmap : f y ∈ closedRadialCone S x₀ :=
    map_mem_closure hcont hy fun z hz ↦ ⟨c, z, hc, hz, by simp [f, sub_eq_add_neg]⟩
  simpa [f, sub_eq_add_neg] using hmap

/-- For a convex set `S` and `x₀ ∈ S`, the closed radial cone coincides with the positive
(Bouligand) tangent cone `posTangentConeAt S x₀`. -/
theorem closedRadialCone_eq_posTangentConeAt_of_convex [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x₀ : E} (hx₀ : x₀ ∈ S) :
    closedRadialCone S x₀ = posTangentConeAt S x₀ := by
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hx₀, closedRadialCone_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, y, hc, hy, hw⟩ ↦ ⟨c, hc, y, hy, hw⟩,
    fun ⟨c, hc, y, hy, hw⟩ ↦ ⟨c, y, hc, hy, hw⟩⟩

/-- A continuous linear map carries `closedRadialCone S x₀` into
`closedRadialCone (L '' S) (L x₀)`. -/
theorem image_closedRadialCone_subset {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : E →L[ℝ] F) (S : Set E) (x₀ : E) :
    L '' closedRadialCone S x₀ ⊆ closedRadialCone (L '' S) (L x₀) := by
  rintro _ ⟨w, hw, rfl⟩
  refine map_mem_closure L.continuous hw ?_
  rintro _ ⟨c, y, hc, hy, rfl⟩
  exact ⟨c, L y, hc, ⟨y, hy, rfl⟩, by simp [L.map_smul, L.map_sub]⟩

end TopologicalOperations

/-! ### Sequential characterization in real seminormed spaces -/

section Sequential

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential characterization of `closedRadialCone S x₀` in a real seminormed space:
`w ∈ closedRadialCone S x₀` iff there exist sequences `l n > 0` and `y n ∈ S` with
`l n • (y n - x₀) → w`. Both sides are `False` when `S = ∅`. -/
theorem mem_closedRadialCone_iff_exists_seq {S : Set E} {x₀ w : E} :
    w ∈ closedRadialCone S x₀ ↔
      ∃ (l : ℕ → ℝ) (y : ℕ → E),
        (∀ n, 0 < l n) ∧ (∀ n, y n ∈ S) ∧
          Tendsto (fun n ↦ l n • (y n - x₀)) atTop (𝓝 w) := by
  constructor
  · intro hw
    rw [mem_closedRadialCone_iff, mem_closure_iff_seq_limit] at hw
    rcases hw with ⟨u, hu_mem, hu_lim⟩
    choose c y hc hy heq using hu_mem
    classical
    let l : ℕ → ℝ := fun n ↦
      if 0 < c n then c n else ((n + 1 : ℝ) * (‖y n - x₀‖ + 1))⁻¹
    have hl_pos : ∀ n, 0 < l n := fun n ↦ by
      dsimp only [l]
      split_ifs with hcn
      · exact hcn
      · have hden : 0 < (n + 1 : ℝ) * (‖y n - x₀‖ + 1) := by positivity
        exact inv_pos.mpr hden
    have hdiff_norm : Tendsto (fun n ↦ ‖l n • (y n - x₀) - u n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      dsimp only [l]
      split_ifs with hcn
      · rw [← heq n, sub_self, norm_zero]
        positivity
      · have hcz : c n = 0 := le_antisymm (le_of_not_gt hcn) (hc n)
        have hu0 : u n = 0 := by rw [heq n, hcz, zero_smul]
        have hl0 : 0 ≤ ((n + 1 : ℝ) * (‖y n - x₀‖ + 1))⁻¹ := by positivity
        rw [hu0, sub_zero, norm_smul, Real.norm_of_nonneg hl0]
        have hden : 0 < (n + 1 : ℝ) * (‖y n - x₀‖ + 1) := by positivity
        rw [inv_mul_le_iff₀ hden]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc
          ‖y n - x₀‖ ≤ ‖y n - x₀‖ + 1 := le_add_of_nonneg_right zero_le_one
          _ = (((n : ℝ) + 1) * (‖y n - x₀‖ + 1)) * (1 / ((n : ℝ) + 1)) := by
              field_simp [hn.ne']
    have hdiff : Tendsto (fun n ↦ l n • (y n - x₀) - u n) atTop (𝓝 (0 : E)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm
    refine ⟨l, y, hl_pos, hy, ?_⟩
    simpa only [sub_add_cancel, zero_add] using hdiff.add hu_lim
  · rintro ⟨l, y, hl, hy, hlim⟩
    exact mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n ↦ ⟨l n, y n, (hl n).le, hy n, rfl⟩)

end Sequential

/-! ### Nontrivial positive, negative, and strict-separation witnesses -/

section Witnesses

/-- Convex 1D witness: `closedRadialCone (Set.Icc (0 : ℝ) 1) 0 = Set.Ici 0`. -/
theorem closedRadialCone_Icc_zero_one_zero :
    closedRadialCone (Set.Icc (0 : ℝ) 1) 0 = Set.Ici 0 := by
  rw [closedRadialCone_eq_posTangentConeAt_of_convex (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one)]
  exact posTangentConeAt_Icc_left zero_lt_one

/-- Positive 1D witness: `1` lies in `closedRadialCone (Set.Icc (0 : ℝ) 1) 0`. -/
theorem one_mem_closedRadialCone_Icc_zero_one_zero :
    (1 : ℝ) ∈ closedRadialCone (Set.Icc (0 : ℝ) 1) 0 := by
  rw [closedRadialCone_Icc_zero_one_zero]
  exact zero_le_one

/-- Negative 1D witness: `-1` does not lie in `closedRadialCone (Set.Icc (0 : ℝ) 1) 0`. -/
theorem neg_one_notMem_closedRadialCone_Icc_zero_one_zero :
    (-1 : ℝ) ∉ closedRadialCone (Set.Icc (0 : ℝ) 1) 0 := by
  rw [closedRadialCone_Icc_zero_one_zero]
  norm_num

/-- Positive 1D nonconvex witness: `1` lies in `closedRadialCone ({0, 1} : Set ℝ) 0`. -/
theorem one_mem_closedRadialCone_pair_zero_one :
    (1 : ℝ) ∈ closedRadialCone ({0, 1} : Set ℝ) 0 := by
  simpa only [sub_zero] using sub_mem_closedRadialCone (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ)) 0

/-- Negative 1D nonconvex witness: `-1` does not lie in `closedRadialCone ({0, 1} : Set ℝ) 0`. -/
theorem neg_one_notMem_closedRadialCone_pair_zero_one :
    (-1 : ℝ) ∉ closedRadialCone ({0, 1} : Set ℝ) 0 := by
  have hsub : closedRadialCone ({0, 1} : Set ℝ) 0 ⊆ Set.Ici 0 :=
    closedRadialCone_subset_of_sub_mem isClosed_Ici
      (fun _ hc _ hv ↦ mul_nonneg hc hv) fun y hy ↦ by
        rcases hy with rfl | rfl <;> norm_num
  intro hmem
  have hle : (0 : ℝ) ≤ -1 := hsub hmem
  norm_num at hle

/-- `1` does not lie in the positive tangent cone to `{0, 1} : Set ℝ` at `0`. -/
theorem one_notMem_posTangentConeAt_pair_zero_one :
    (1 : ℝ) ∉ posTangentConeAt ({0, 1} : Set ℝ) 0 := by
  have hnot : ¬AccPt (0 : ℝ) (𝓟 ({0, 1} : Set ℝ)) := by
    rw [accPt_iff_frequently, not_frequently]
    have hnhds : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    filter_upwards [hnhds] with x hx
    rintro ⟨hne, hxmem⟩
    rcases hxmem with rfl | rfl
    · exact hne rfl
    · norm_num at hx
  intro hmem
  have h0 := tangentConeAt_subset_zero hnot hmem
  norm_num at h0

/-- Strict separation witness in `ℝ`: `posTangentConeAt ({0, 1} : Set ℝ) 0` is a proper subset of
`closedRadialCone ({0, 1} : Set ℝ) 0`. -/
theorem posTangentConeAt_ssubset_closedRadialCone_pair_zero_one :
    posTangentConeAt ({0, 1} : Set ℝ) 0 ⊂ closedRadialCone ({0, 1} : Set ℝ) 0 :=
  ⟨posTangentConeAt_subset_closedRadialCone _ 0, fun hsub ↦
    one_notMem_posTangentConeAt_pair_zero_one (hsub one_mem_closedRadialCone_pair_zero_one)⟩

/-- Positive 2D nonconvex witness on the parabola `{p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2}`
at `0`: the upward vertical vector `(0, 1)` belongs to the closed radial cone (via scaling
`(n + 1, (n + 1)^2)` by `(n + 1)⁻²`). -/
theorem single_one_mem_closedRadialCone_parabola_zero :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      closedRadialCone {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} 0 := by
  rw [mem_closedRadialCone_iff_exists_seq]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨fun n ↦ 1 / ((n : ℝ) + 1) ^ 2,
    fun n ↦ ((n : ℝ) + 1) • e₀ + (((n : ℝ) + 1) ^ 2) • e₁,
    fun n ↦ by positivity, fun n ↦ ?_, ?_⟩
  · simp [e₀, e₁, PiLp.add_apply, PiLp.smul_apply]
  · have hstep : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • e₀ + e₁) atTop (𝓝 e₁) := by
      have h0 :
          Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • e₀) atTop
            (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
        simpa only [zero_smul] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := e₀))
      simpa only [zero_add] using h0.add (tendsto_const_nhds (x := e₁))
    refine hstep.congr fun n ↦ ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [sub_zero, smul_add, smul_smul, smul_smul]
    have h1 : (1 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp [hn]
    have h2 : (1 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ 2 = 1 := by
      field_simp [hn]
    rw [h1, h2, one_smul]

/-- Negative 2D nonconvex witness on the parabola at `0`: `(0, -1)` does not belong to the closed
radial cone. -/
theorem neg_single_one_notMem_closedRadialCone_parabola_zero :
    -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉
      closedRadialCone {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} 0 := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 ≤ w 1}
  have hC : IsClosed C :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
  have hsub : closedRadialCone {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} 0 ⊆ C :=
    closedRadialCone_subset_of_sub_mem hC
      (fun c hc v hv ↦ mul_nonneg hc hv) fun y hy ↦ by
        simp only [C, mem_ofPred_eq, sub_zero]
        rw [hy]
        exact sq_nonneg (y 0)
  intro hmem
  have hle : (0 : ℝ) ≤ (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 := hsub hmem
  simp [PiLp.neg_apply] at hle
  norm_num at hle

/-- `(0, 1)` does not lie in the positive tangent cone to the parabola at `0`. -/
theorem single_one_notMem_posTangentConeAt_parabola_zero :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉
      posTangentConeAt {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} 0 := by
  intro hmem
  rw [mem_posTangentConeAt_iff_exists_seq_pos] at hmem
  rcases hmem with ⟨h, w, hhpos, hh0, hw, hpar⟩
  have heq : ∀ n : ℕ, w n 1 = h n * (w n 0) ^ 2 := fun n ↦ by
    have hpt : (0 + h n • w n) 1 = ((0 + h n • w n) 0) ^ 2 := hpar n
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hpt
    have hmul : h n * w n 1 = h n * (h n * (w n 0) ^ 2) := by
      calc
        h n * w n 1 = (h n * w n 0) ^ 2 := hpt
        _ = h n * (h n * (w n 0) ^ 2) := by ring
    exact mul_left_cancel₀ (hhpos n).ne' hmul
  have hw0 : Tendsto (fun n ↦ w n 0) atTop (𝓝 (0 : ℝ)) := by
    have hlim := ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).tendsto _).comp hw
    simpa [Function.comp_def] using hlim
  have hw1 : Tendsto (fun n ↦ w n 1) atTop (𝓝 (1 : ℝ)) := by
    have hlim := ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).tendsto _).comp hw
    simpa [Function.comp_def] using hlim
  have hrhs : Tendsto (fun n ↦ h n * (w n 0) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using hh0.mul (hw0.pow 2)
  have hrhs' : Tendsto (fun n ↦ w n 1) atTop (𝓝 (0 : ℝ)) := hrhs.congr fun n ↦ (heq n).symm
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hw1 hrhs'
  norm_num at h10

/-- Strict separation witness in `EuclideanSpace ℝ (Fin 2)`: on the parabola
`{p | p 1 = (p 0) ^ 2}`, `posTangentConeAt` is strictly contained in `closedRadialCone` at `0`. -/
theorem posTangentConeAt_ssubset_closedRadialCone_parabola_zero :
    posTangentConeAt {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} 0 ⊂
      closedRadialCone {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} 0 :=
  ⟨posTangentConeAt_subset_closedRadialCone _ 0, fun hsub ↦
    single_one_notMem_posTangentConeAt_parabola_zero
      (hsub single_one_mem_closedRadialCone_parabola_zero)⟩

/-- Convex 2D witness on `EuclideanSpace ℝ (Fin 2)`: on the closed unit ball `Metric.closedBall 0 1`
at `e₀ = EuclideanSpace.single 0 1`, `closedRadialCone` agrees with `posTangentConeAt`, contains
`-e₀`, and excludes `e₀`. -/
theorem closedBall_euclidean_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    closedRadialCone B e₀ = posTangentConeAt B e₀ ∧
      -e₀ ∈ closedRadialCone B e₀ ∧
      e₀ ∉ closedRadialCone B e₀ := by
  intro e₀ B
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have he₀_mem : e₀ ∈ B := by
    simp [B, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := by
    simp [B, Metric.mem_closedBall]
  refine ⟨closedRadialCone_eq_posTangentConeAt_of_convex (convex_closedBall 0 1) he₀_mem,
    ?_, ?_⟩
  · simpa only [zero_sub] using sub_mem_closedRadialCone h0_mem e₀
  · let C : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 ≤ 0}
    have hC : IsClosed C :=
      isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0) continuous_const
    have hsub : closedRadialCone B e₀ ⊆ C :=
      closedRadialCone_subset_of_sub_mem hC
        (fun c hc v hv ↦ mul_nonpos_of_nonneg_of_nonpos hc hv) fun y hy ↦ by
          have hy_norm : ‖y‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
          have hcoord : y 0 ≤ ‖y‖ :=
            (le_abs_self (y 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0)
          have he₀0 : e₀ 0 = 1 := by simp [e₀]
          simp only [C, mem_ofPred_eq, PiLp.sub_apply, he₀0]
          linarith
    intro hmem
    have hle : e₀ 0 ≤ 0 := hsub hmem
    simp [e₀] at hle
    norm_num at hle

end Witnesses

end VariationalAnalysis
