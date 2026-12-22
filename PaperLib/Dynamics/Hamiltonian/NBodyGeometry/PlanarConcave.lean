module

public import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.PlanarConvex
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Planar Concave Four-Body Configurations and Long–Sun Symmetry

Develops concave four-body configurations, the barycentric squared-distance identity, the
central-configuration non-three-collinearity upgrade, and a complete proof of the Long–Sun (2002)
symmetry theorem under standard Lean axioms:

1. **Concave four-body configurations** (`PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`,
   `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`): collision-free $4$-tuples with one
   body in the open simplex interior of the other three affinely independent bodies,
   barycentric-weight characterization, injective-affine and Euclidean invariances, index
   uniqueness, and central-configuration convex-hull upgrade.
2. **Barycentric distance identities** (`PaperLib.Dynamics.NBodyGeometry.barycentric_norm_sub_sq`,
   `PaperLib.Dynamics.NBodyGeometry.barycentric_norm_sub_sq_sub`): squared-distance expansion and
   difference identities in real inner-product spaces.
3. **Long–Sun (2002) symmetry theorem**
   (`PaperLib.Dynamics.NBodyGeometry.longSun_concave_symmetry_at`,
   `PaperLib.Dynamics.NBodyGeometry.longSun_concave_symmetry`,
   `PaperLib.Dynamics.NBodyGeometry.longSun_concave_symmetry_of_mem_convexHull`): for a concave
   four-body central configuration with three equal outer positive masses `β` and an arbitrary
   positive interior mass `α` (specialized to `![β, α, β, β]` at index `1`), either the outer
   triangle is equilateral with the interior body at its centroid, or it is isosceles with
   reflection symmetry.
4. **Witnesses** (`PaperLib.Dynamics.NBodyGeometry.exists_isConcaveFourBodyConfig`,
   `PaperLib.Dynamics.NBodyGeometry.exists_not_isConcaveFourBodyConfig`,
   `PaperLib.Dynamics.NBodyGeometry.exists_isStrictlyConvex_not_isConcaveFourBodyConfig`,
   `PaperLib.Dynamics.NBodyGeometry.exists_equilateral_concave_centralConfig`).

## References

* Chunhua Deng, Shiqing Zhang, *Planar Symmetric Concave Central Configurations in Four-body
  Problem*, arXiv:1207.2372 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.Dynamics.NBodyGeometry

open _root_.Dynamics

open scoped InnerProductSpace

/-! ### Concave four-body configurations -/

section ConcaveFourBody

variable {E : Type*}

/-- A $4$-body configuration `q : Fin 4 → E` is **concave at index `i`** if it is collision-free,
the remaining three vertices `q ∘ i.succAbove` are affinely independent, and `q i` lies in the
open interior of the triangle spanned by those three vertices. -/
def IsConcaveFourBodyAt [AddCommGroup E] [Module ℝ E] (q : Fin 4 → E) (i : Fin 4) : Prop :=
  IsCollisionFree q ∧
    ∃ h : AffineIndependent ℝ (q ∘ i.succAbove),
      q i ∈ (⟨q ∘ i.succAbove, h⟩ : Affine.Triangle ℝ E).interior

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
lemma isConcaveFourBodyAt_def [AddCommGroup E] [Module ℝ E] (q : Fin 4 → E) (i : Fin 4) :
    IsConcaveFourBodyAt q i = (IsCollisionFree q ∧
      ∃ h : AffineIndependent ℝ (q ∘ i.succAbove),
        q i ∈ (⟨q ∘ i.succAbove, h⟩ : Affine.Triangle ℝ E).interior) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
@[grind =]
lemma isConcaveFourBodyAt_iff [AddCommGroup E] [Module ℝ E] {q : Fin 4 → E} {i : Fin 4} :
    IsConcaveFourBodyAt q i ↔ IsCollisionFree q ∧
      ∃ h : AffineIndependent ℝ (q ∘ i.succAbove),
        q i ∈ (⟨q ∘ i.succAbove, h⟩ : Affine.Triangle ℝ E).interior := by rfl

/-- A $4$-body configuration `q : Fin 4 → E` is **concave** if some vertex `q i` lies in the open
interior of the triangle spanned by the other three vertices. -/
def IsConcaveFourBodyConfig [AddCommGroup E] [Module ℝ E] (q : Fin 4 → E) : Prop :=
  ∃ i : Fin 4, IsConcaveFourBodyAt q i

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
lemma isConcaveFourBodyConfig_def [AddCommGroup E] [Module ℝ E] (q : Fin 4 → E) :
    IsConcaveFourBodyConfig q = ∃ i : Fin 4, IsConcaveFourBodyAt q i := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
@[grind =]
lemma isConcaveFourBodyConfig_iff [AddCommGroup E] [Module ℝ E] {q : Fin 4 → E} :
    IsConcaveFourBodyConfig q ↔ ∃ i : Fin 4, IsConcaveFourBodyAt q i := by rfl

section ConcaveBasic

variable [AddCommGroup E] [Module ℝ E]

/-- Every configuration concave at index `i` is collision-free. -/
lemma IsConcaveFourBodyAt.isCollisionFree {q : Fin 4 → E} {i : Fin 4}
    (hq : IsConcaveFourBodyAt q i) : IsCollisionFree q := (isConcaveFourBodyAt_iff.mp hq).1

/-- In a configuration concave at `i`, the opposite three vertices are affinely independent. -/
lemma IsConcaveFourBodyAt.affineIndependent {q : Fin 4 → E} {i : Fin 4}
    (hq : IsConcaveFourBodyAt q i) : AffineIndependent ℝ (q ∘ i.succAbove) :=
  (isConcaveFourBodyAt_iff.mp hq).2.choose

/-- A configuration concave at index `i` is concave. -/
lemma IsConcaveFourBodyAt.isConcaveFourBodyConfig {q : Fin 4 → E} {i : Fin 4}
    (hq : IsConcaveFourBodyAt q i) : IsConcaveFourBodyConfig q :=
  isConcaveFourBodyConfig_iff.mpr ⟨i, hq⟩

/-- Every concave $4$-body configuration is collision-free. -/
lemma IsConcaveFourBodyConfig.isCollisionFree {q : Fin 4 → E}
    (hq : IsConcaveFourBodyConfig q) : IsCollisionFree q :=
  let ⟨_, hi⟩ := isConcaveFourBodyConfig_iff.mp hq; hi.isCollisionFree

private lemma sum_insertNth_eq {M : Type*} [AddCommMonoid M] [Module ℝ M] (i : Fin 4) (c : ℝ)
    (u : Fin 3 → ℝ) (q : Fin 4 → M) :
    ∑ j : Fin 4, (i.insertNth c u : Fin 4 → ℝ) j • q j =
      c • q i + ∑ k : Fin 3, u k • q (i.succAbove k) := by
  rw [Fin.sum_univ_succAbove (fun j ↦ (i.insertNth c u : Fin 4 → ℝ) j • q j) i,
    Fin.insertNth_apply_same]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.insertNth_apply_succAbove]

private lemma sum_insertNth_real (i : Fin 4) (c : ℝ) (u : Fin 3 → ℝ) :
    ∑ j : Fin 4, (i.insertNth c u : Fin 4 → ℝ) j = c + ∑ k : Fin 3, u k := by simp

private lemma fin3_exists_ne (k : Fin 3) : ∃ l : Fin 3, l ≠ k :=
  if h : k = 0 then ⟨1, by simp [h]⟩ else ⟨0, Ne.symm h⟩

private lemma image_sdiff_singleton_eq_range_succAbove {α : Type*} (q : Fin 4 → α) (i : Fin 4) :
    q '' (Set.univ \ {i}) = Set.range (q ∘ i.succAbove) := by
  ext y
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
    Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨j, hj, h⟩ ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq hj; ⟨k, hk ▸ h⟩,
    fun ⟨k, hk⟩ ↦ ⟨i.succAbove k, Fin.succAbove_ne i k, hk⟩⟩

private lemma succAbove_affineCombination_eq {q : Fin 4 → E} {i : Fin 4} {w : Fin 4 → ℝ}
    (hwi : w i = 0) (hwsum : ∑ j, w j = 1) (hweq : ∑ j, w j • q j = q i) :
    ∑ k : Fin 3, (w ∘ i.succAbove) k = 1 ∧
      Finset.univ.affineCombination ℝ (q ∘ i.succAbove) (w ∘ i.succAbove) = q i := by
  have hu_sum : ∑ k : Fin 3, (w ∘ i.succAbove) k = 1 := by
    have h := hwsum; rwa [Fin.sum_univ_succAbove w i, hwi, zero_add] at h
  refine ⟨hu_sum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum]
  have h := hweq; rwa [Fin.sum_univ_succAbove (fun j ↦ w j • q j) i, hwi, zero_smul, zero_add] at h

/-- Barycentric-weight characterization of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`:
`q` is concave at `i` if and only if the remaining three vertices are affinely independent and
`q i` is a strictly positive convex combination of them. -/
theorem isConcaveFourBodyAt_iff_weights {q : Fin 4 → E} {i : Fin 4} :
    IsConcaveFourBodyAt q i ↔
      AffineIndependent ℝ (q ∘ i.succAbove) ∧
        ∃ w : Fin 4 → ℝ, w i = 0 ∧ (∀ j ≠ i, 0 < w j) ∧ ∑ j, w j = 1 ∧
          ∑ j, w j • q j = q i := by
  constructor
  · intro hq
    rcases isConcaveFourBodyAt_iff.mp hq with ⟨_, haff, u0, hu_sum, hu_mem, hu_eq⟩
    let u : Fin 3 → ℝ := u0
    refine ⟨haff, i.insertNth 0 u, Fin.insertNth_apply_same _ _ _, fun j hj ↦ ?_,
      by rw [sum_insertNth_real, zero_add]; exact hu_sum, ?_⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove]; exact (hu_mem k).1
    · rw [sum_insertNth_eq, zero_smul, zero_add]
      simpa [u, Finset.affineCombination_eq_linear_combination _ _ _ hu_sum] using hu_eq
  · rintro ⟨haff, w, hwi, hwpos, hwsum, hweq⟩
    obtain ⟨hu_sum, hu_comb⟩ := succAbove_affineCombination_eq hwi hwsum hweq
    have hu_pos : ∀ k : Fin 3, 0 < (w ∘ i.succAbove) k := fun k ↦ hwpos _ (Fin.succAbove_ne i k)
    have hmem : q i ∈ (⟨q ∘ i.succAbove, haff⟩ : Affine.Triangle ℝ E).interior := by
      rw [← hu_comb, Affine.Simplex.affineCombination_mem_interior_iff hu_sum]
      refine fun k ↦ let ⟨l, hlk⟩ := fin3_exists_ne k; ⟨hu_pos k, ?_⟩
      rw [← hu_sum]
      exact Finset.single_lt_sum hlk (Finset.mem_univ k) (Finset.mem_univ l) (hu_pos l)
        fun t _ _ ↦ (hu_pos t).le
    have hne_i : ∀ k₀ : Fin 3, q i ≠ q (i.succAbove k₀) := fun k₀ heq ↦ by
      have hu_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
        (q ∘ i.succAbove)).mp haff (w ∘ i.succAbove) (Pi.single k₀ 1) hu_sum (by simp) (by
          rw [hu_comb, Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]; simp [heq])
      obtain ⟨k₁, hk₁⟩ := fin3_exists_ne k₀
      have h0 := congrFun hu_eq k₁; rw [Pi.single_eq_of_ne hk₁] at h0
      exact (hu_pos k₁).ne' h0
    refine isConcaveFourBodyAt_iff.mpr ⟨isCollisionFree_iff.mpr fun a b hab heq ↦ ?_, haff, hmem⟩
    rcases eq_or_ne a i with rfl | hai
    · obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hab.symm; exact hne_i k₀ heq
    · rcases eq_or_ne b i with rfl | hbi
      · obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hai; exact hne_i k₀ heq.symm
      · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hai
        obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hbi
        exact hab (congrArg i.succAbove (haff.injective heq))

/-- In a configuration concave at `i`, `q i` lies in the convex hull of the other three bodies. -/
theorem IsConcaveFourBodyAt.mem_convexHull {q : Fin 4 → E} {i : Fin 4}
    (hq : IsConcaveFourBodyAt q i) : q i ∈ convexHull ℝ (q '' (Set.univ \ {i})) := by
  obtain ⟨_, w, hwi, hwpos, hwsum, hweq⟩ := isConcaveFourBodyAt_iff_weights.mp hq
  obtain ⟨hu_sum, hcomb⟩ := succAbove_affineCombination_eq hwi hwsum hweq
  rw [image_sdiff_singleton_eq_range_succAbove, ← hcomb]
  exact affineCombination_mem_convexHull (fun k _ ↦ (hwpos _ (Fin.succAbove_ne i k)).le) hu_sum

/-- A configuration concave at index `i` cannot be strictly convex. -/
theorem IsConcaveFourBodyAt.not_isStrictlyConvexConfig {q : Fin 4 → E} {i : Fin 4}
    (hq : IsConcaveFourBodyAt q i) : ¬ IsStrictlyConvexConfig q :=
  fun hsc ↦ hsc.notMem_convexHull i hq.mem_convexHull

/-- A concave $4$-body configuration cannot be strictly convex. -/
theorem IsConcaveFourBodyConfig.not_isStrictlyConvexConfig {q : Fin 4 → E}
    (hq : IsConcaveFourBodyConfig q) : ¬ IsStrictlyConvexConfig q :=
  let ⟨_, hi⟩ := isConcaveFourBodyConfig_iff.mp hq; hi.not_isStrictlyConvexConfig

/-- Every configuration concave at index `i` is non-collinear. -/
theorem IsConcaveFourBodyAt.not_collinear {q : Fin 4 → E} {i : Fin 4}
    (hq : IsConcaveFourBodyAt q i) : ¬ Collinear ℝ (Set.range q) := fun hcol ↦
  (affineIndependent_iff_not_collinear.mp hq.affineIndependent)
    (hcol.subset (by rintro _ ⟨k, rfl⟩; exact ⟨i.succAbove k, rfl⟩))

/-- Every concave $4$-body configuration is non-collinear. -/
theorem IsConcaveFourBodyConfig.not_collinear {q : Fin 4 → E}
    (hq : IsConcaveFourBodyConfig q) : ¬ Collinear ℝ (Set.range q) :=
  let ⟨_, hi⟩ := isConcaveFourBodyConfig_iff.mp hq; hi.not_collinear

/-- Uniqueness of the interior body index: at most one body can lie strictly inside the triangle of
the remaining three. -/
theorem IsConcaveFourBodyAt.unique_index {q : Fin 4 → E} {i j : Fin 4}
    (hi : IsConcaveFourBodyAt q i) (hj : IsConcaveFourBodyAt q j) : i = j := by
  by_contra hij
  obtain ⟨_, w, _, hwpos, hwsum, hweq⟩ := isConcaveFourBodyAt_iff_weights.mp hi
  obtain ⟨haffj, v, hvj, hvpos, hvsum, hveq⟩ := isConcaveFourBodyAt_iff_weights.mp hj
  obtain ⟨l₀, hl₀⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨hv_sum, hv_comb⟩ := succAbove_affineCombination_eq hvj hvsum hveq
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hv_sum] at hv_comb
  dsimp only [Function.comp_apply] at hv_sum hv_comb
  let u : Fin 3 → ℝ := fun k ↦ w (j.succAbove k) + w j * v (j.succAbove k)
  have hu_sum : ∑ k : Fin 3, u k = 1 := by
    have hw_sum : ∑ k : Fin 3, w (j.succAbove k) = 1 - w j := by
      linarith [Fin.sum_univ_succAbove w j, hwsum]
    dsimp [u]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hv_sum]; ring
  have hw_q : ∑ k : Fin 3, w (j.succAbove k) • q (j.succAbove k) = q i - w j • q j :=
    eq_sub_of_add_eq' ((Fin.sum_univ_succAbove (fun l ↦ w l • q l) j).symm.trans hweq)
  have hu_comb : Finset.univ.affineCombination ℝ (q ∘ j.succAbove) u = q i := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum]
    simp only [u, Function.comp_apply, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, hw_q, hv_comb]; abel
  have hu_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
    (q ∘ j.succAbove)).mp haffj u (Pi.single l₀ 1) hu_sum (by simp) (by
      rw [hu_comb, Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]; simp [hl₀])
  obtain ⟨l₁, hl₁⟩ := fin3_exists_ne l₀
  have h0 : u l₁ = 0 := by simpa [Pi.single_eq_of_ne hl₁] using congrFun hu_eq l₁
  have h1 := hwpos (j.succAbove l₁) (hl₀ ▸ Fin.succAbove_right_injective.ne hl₁)
  have h2 := mul_pos (hwpos j (Ne.symm hij)) (hvpos (j.succAbove l₁) (Fin.succAbove_ne j l₁))
  dsimp [u] at h0; linarith

end ConcaveBasic

section ConcaveInvariances

/-- Injective affine-map invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
theorem isConcaveFourBodyAt_comp_affine_injective {F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : F →ᵃ[ℝ] E) (hf : Function.Injective f) (q : Fin 4 → F) (i : Fin 4) :
    IsConcaveFourBodyAt (f ∘ q) i ↔ IsConcaveFourBodyAt q i := by
  rw [isConcaveFourBodyAt_iff, isConcaveFourBodyAt_iff,
    show IsCollisionFree (f ∘ q) ↔ IsCollisionFree q by
      simp only [isCollisionFree_iff, Function.comp_apply, hf.ne_iff]]
  refine and_congr_right fun _ ↦ ?_
  have haff_iff : AffineIndependent ℝ ((f ∘ q) ∘ i.succAbove) ↔
      AffineIndependent ℝ (q ∘ i.succAbove) := by
    rw [Function.comp_assoc]; exact f.affineIndependent_iff hf
  refine ⟨fun ⟨haff, hmem⟩ ↦ ⟨haff_iff.mp haff, ?_⟩, fun ⟨haff, hmem⟩ ↦ ⟨haff_iff.mpr haff, ?_⟩⟩
  · have hmap := Affine.Simplex.interior_map
      (⟨q ∘ i.succAbove, haff_iff.mp haff⟩ : Affine.Triangle ℝ F) hf
    change q i ∈ (⟨q ∘ i.succAbove, haff_iff.mp haff⟩ : Affine.Triangle ℝ F).interior
    rwa [← hf.mem_set_image, ← hmap]
  · have hmap := Affine.Simplex.interior_map (⟨q ∘ i.succAbove, haff⟩ : Affine.Triangle ℝ F) hf
    change f (q i) ∈ ((⟨q ∘ i.succAbove, haff⟩ : Affine.Triangle ℝ F).map f hf).interior
    rw [hmap]; exact Set.mem_image_of_mem f hmem

/-- Injective affine-map invariance of
`PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
theorem isConcaveFourBodyConfig_comp_affine_injective {F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : F →ᵃ[ℝ] E) (hf : Function.Injective f) (q : Fin 4 → F) :
    IsConcaveFourBodyConfig (f ∘ q) ↔ IsConcaveFourBodyConfig q := by
  simp only [isConcaveFourBodyConfig_iff, isConcaveFourBodyAt_comp_affine_injective f hf q]

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
theorem isConcaveFourBodyAt_add_const_iff [AddCommGroup E] [Module ℝ E]
    (q : Fin 4 → E) (v : E) (i : Fin 4) :
    IsConcaveFourBodyAt (fun j ↦ q j + v) i ↔ IsConcaveFourBodyAt q i := by
  let f := (AffineEquiv.constVAdd ℝ E v).toAffineMap
  rw [show (fun j ↦ q j + v) = f ∘ q from funext fun j ↦ by simp [f, vadd_eq_add, add_comm]]
  exact isConcaveFourBodyAt_comp_affine_injective f (AffineEquiv.injective _) q i

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
theorem isConcaveFourBodyConfig_add_const_iff [AddCommGroup E] [Module ℝ E]
    (q : Fin 4 → E) (v : E) :
    IsConcaveFourBodyConfig (fun j ↦ q j + v) ↔ IsConcaveFourBodyConfig q := by
  simp only [isConcaveFourBodyConfig_iff, isConcaveFourBodyAt_add_const_iff]

/-- Nonzero scalar homothety invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
theorem isConcaveFourBodyAt_smul_iff [AddCommGroup E] [Module ℝ E] {r : ℝ} (hr : r ≠ 0)
    (q : Fin 4 → E) (i : Fin 4) :
    IsConcaveFourBodyAt (r • q) i ↔ IsConcaveFourBodyAt q i :=
  isConcaveFourBodyAt_comp_affine_injective (LinearMap.lsmul ℝ E r).toAffineMap
    (fun _ _ h ↦ by simpa [inv_smul_smul₀ hr] using congrArg (r⁻¹ • ·) h) q i

/-- Nonzero scalar homothety invariance of
`PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
theorem isConcaveFourBodyConfig_smul_iff [AddCommGroup E] [Module ℝ E] {r : ℝ} (hr : r ≠ 0)
    (q : Fin 4 → E) :
    IsConcaveFourBodyConfig (r • q) ↔ IsConcaveFourBodyConfig q := by
  simp only [isConcaveFourBodyConfig_iff, isConcaveFourBodyAt_smul_iff hr]

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
theorem isConcaveFourBodyAt_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) (q : Fin 4 → F) (i : Fin 4) :
    IsConcaveFourBodyAt (ι ∘ q) i ↔ IsConcaveFourBodyAt q i :=
  isConcaveFourBodyAt_comp_affine_injective ι.toLinearMap.toAffineMap ι.injective q i

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
theorem isConcaveFourBodyConfig_comp_linearIsometry_iff {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) (q : Fin 4 → F) :
    IsConcaveFourBodyConfig (ι ∘ q) ↔ IsConcaveFourBodyConfig q := by
  simp only [isConcaveFourBodyConfig_iff, isConcaveFourBodyAt_comp_linearIsometry_iff]

/-- Euclidean similarity invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
theorem IsSimilarConfig.isConcaveFourBodyAt_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q₁ q₂ : Fin 4 → E} (h : IsSimilarConfig q₁ q₂) (i : Fin 4) :
    IsConcaveFourBodyAt q₁ i ↔ IsConcaveFourBodyAt q₂ i := by
  rcases isSimilarConfig_iff.mp h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun j ↦ (k • (L.toLinearIsometry ∘ q₁)) j + v from funext h,
    isConcaveFourBodyAt_add_const_iff, isConcaveFourBodyAt_smul_iff hk.ne',
    isConcaveFourBodyAt_comp_linearIsometry_iff]

/-- Euclidean similarity invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
theorem IsSimilarConfig.isConcaveFourBodyConfig_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q₁ q₂ : Fin 4 → E} (h : IsSimilarConfig q₁ q₂) :
    IsConcaveFourBodyConfig q₁ ↔ IsConcaveFourBodyConfig q₂ := by
  simp only [PaperLib.Dynamics.NBodyGeometry.isConcaveFourBodyConfig_iff, h.isConcaveFourBodyAt_iff]

private noncomputable def permSuccAboveEquiv (σ : Fin 4 ≃ Fin 4) (i : Fin 4) : Fin 3 ≃ Fin 3 :=
  let hne : ∀ k : Fin 3, σ (i.succAbove k) ≠ σ i := fun k ↦ σ.injective.ne (Fin.succAbove_ne i k)
  let f : Fin 3 → Fin 3 := fun k ↦ Classical.choose (Fin.exists_succAbove_eq (hne k))
  have hf : ∀ k : Fin 3, (σ i).succAbove (f k) = σ (i.succAbove k) := fun k ↦
    Classical.choose_spec (Fin.exists_succAbove_eq (hne k))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun k₁ k₂ h ↦
    Fin.succAbove_right_injective (σ.injective (by rw [← hf k₁, ← hf k₂, h])))

/-- Index-permutation equivariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyAt`. -/
theorem isConcaveFourBodyAt_comp_equiv_iff [AddCommGroup E] [Module ℝ E]
    (σ : Fin 4 ≃ Fin 4) (q : Fin 4 → E) (i : Fin 4) :
    IsConcaveFourBodyAt (q ∘ σ) i ↔ IsConcaveFourBodyAt q (σ i) := by
  rw [isConcaveFourBodyAt_iff_weights, isConcaveFourBodyAt_iff_weights]
  let e := permSuccAboveEquiv σ i
  have he : (q ∘ σ) ∘ i.succAbove = (q ∘ (σ i).succAbove) ∘ e := funext fun k ↦
    congrArg q (Classical.choose_spec (Fin.exists_succAbove_eq
      (σ.injective.ne (Fin.succAbove_ne i k)))).symm
  refine and_congr (by rw [he]; exact affineIndependent_equiv e) ⟨?_, ?_⟩
  · rintro ⟨w, hwi, hwpos, hwsum, hweq⟩
    exact ⟨w ∘ σ.symm, by simpa using hwi,
      fun j hj ↦ hwpos (σ.symm j) (fun h ↦ hj (by simp [← h])),
      by simpa [Function.comp_apply] using (Equiv.sum_comp σ.symm w).trans hwsum,
      by simpa [Function.comp_apply] using
        (Equiv.sum_comp σ.symm (fun k ↦ w k • q (σ k))).trans hweq⟩
  · rintro ⟨w, hwi, hwpos, hwsum, hweq⟩
    exact ⟨w ∘ σ, hwi, fun j hj ↦ hwpos (σ j) (σ.injective.ne hj),
      (Equiv.sum_comp σ w).trans hwsum, (Equiv.sum_comp σ (fun k ↦ w k • q k)).trans hweq⟩

/-- Index-permutation invariance of `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`. -/
theorem isConcaveFourBodyConfig_comp_equiv_iff [AddCommGroup E] [Module ℝ E]
    (σ : Fin 4 ≃ Fin 4) (q : Fin 4 → E) :
    IsConcaveFourBodyConfig (q ∘ σ) ↔ IsConcaveFourBodyConfig q := by
  simp only [isConcaveFourBodyConfig_iff, isConcaveFourBodyAt_comp_equiv_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

end ConcaveInvariances

private lemma norm_sub_pos_of_cf {E : Type*} [NormedAddCommGroup E] {q : Fin 4 → E}
    (hcf : IsCollisionFree q) {i j : Fin 4} (hij : i ≠ j) : 0 < ‖q i - q j‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hcf.ne hij))

private lemma norm_sub_eq_of_inv_cube_eq {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (heq : 1 / r₁ ^ 3 = 1 / r₂ ^ 3) : r₁ = r₂ := by
  have hpow : r₁⁻¹ ^ 3 = r₂⁻¹ ^ 3 := by simpa only [one_div, inv_pow] using heq
  exact inv_injective (by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)).ne hpow
    · exact (pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)).ne' hpow)

private lemma norm_sub_lt_of_inv_cube_lt {r₁ r₂ : ℝ} (h2 : 0 < r₂)
    (hlt : 1 / r₂ ^ 3 < 1 / r₁ ^ 3) : r₁ < r₂ := by
  by_contra hle; push Not at hle
  linarith [one_div_le_one_div_of_le (pow_pos h2 3) (pow_le_pow_left₀ h2.le hle 3)]

section CentralConfigUpgrade

/-- In any non-collinear four-body central configuration with strictly positive masses in a real
inner-product space, no three bodies are collinear: every three-element subset is affinely
independent. -/
theorem affineIndependent_of_isCentralConfig_not_collinear [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 4 → ℝ} (hm : ∀ k, 0 < m k) {q : Fin 4 → E}
    (hcc : IsCentralConfig m q) (hnc : ¬ Collinear ℝ (Set.range q)) (j : Fin 4) :
    AffineIndependent ℝ (q ∘ j.succAbove) := by
  by_contra hnot
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd
    (Set.range (q ∘ j.succAbove))).mp (affineIndependent_iff_not_collinear.not_left.mp hnot)
  choose r hr using fun k : Fin 3 ↦ hv (q (j.succAbove k)) ⟨k, rfl⟩
  have ht : ∀ k : Fin 3, q (j.succAbove k) = r k • v + p₀ :=
    fun k ↦ by simpa [vadd_eq_add] using hr k
  have hcf := hcc.isCollisionFree
  have hv_ne : v ≠ 0 := fun hv0 ↦ hcf.ne
    (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (by rw [ht 0, ht 1, hv0, smul_zero, smul_zero])
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  have hnot_mem : ∀ s : ℝ, q j ≠ s • v + p₀ := fun s hs ↦ hnc (by
    rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨p₀, v, ?_⟩; rintro _ ⟨a, rfl⟩
    by_cases haj : a = j
    · subst haj; exact ⟨s, by simpa [vadd_eq_add] using hs⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq haj
      exact ⟨r k, by simpa [vadd_eq_add] using ht k⟩)
  let d : E := q j - p₀; let n : E := d - (⟪d, v⟫_ℝ / ‖v‖ ^ 2) • v
  have hn_ne : n ≠ 0 := fun hn0 ↦ hnot_mem (⟪d, v⟫_ℝ / ‖v‖ ^ 2)
    (by rw [← sub_add_cancel (q j) p₀]; exact congrArg (· + p₀) (sub_eq_zero.mp hn0))
  have hvn : ⟪v, n⟫_ℝ = 0 := by
    rw [real_inner_comm]; dsimp [n]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hv2]; ring
  have hnn : ⟪d, n⟫_ℝ = ‖n‖ ^ 2 := by
    rw [show d = n + (⟪d, v⟫_ℝ / ‖v‖ ^ 2) • v by dsimp [n]; abel, inner_add_left,
      real_inner_smul_left, hvn, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  obtain ⟨lam, hlam⟩ := isCentralConfig_iff.mp hcc
  have hpw := ((isCentralConfigWith_iff_pairwise hM).mp hlam).2
  have hcoeff : ∀ k : Fin 3, 1 / ‖q (j.succAbove k) - q j‖ ^ 3 = lam / totalMass m := fun k ↦ by
    let a := j.succAbove k
    have ha_eq := congrArg (⟪·, n⟫_ℝ) (hpw a)
    rw [sum_inner, inner_zero_left, ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨(Fin.succAbove_ne j k).symm, Finset.mem_univ j⟩),
      real_inner_smul_left] at ha_eq
    have hrest : ∑ l ∈ (Finset.univ.erase a).erase j,
        ⟪(m l * (1 / ‖q a - q l‖ ^ 3 - lam / totalMass m)) • (q l - q a), n⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hl).1
        have hdiff : ⟪q (j.succAbove k') - q a, n⟫_ℝ = 0 := by
          rw [ht k', ht k, add_sub_add_right_eq_sub, ← sub_smul, real_inner_smul_left, hvn,
            mul_zero]
        rw [real_inner_smul_left, hdiff, mul_zero]
    have hqj : ⟪q j - q a, n⟫_ℝ = ‖n‖ ^ 2 := by
      rw [show q j - q a = d - r k • v by dsimp [d]; rw [ht k]; abel, inner_sub_left,
        real_inner_smul_left, hvn, mul_zero, sub_zero, hnn]
    rw [hrest, add_zero, hqj] at ha_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ha_eq).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn_ne)))).resolve_left (hm j).ne')
  have hdist_eq : ∀ k : Fin 3, ‖q (j.succAbove k) - q j‖ = ‖q (j.succAbove 0) - q j‖ := fun k ↦
    norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf (Fin.succAbove_ne j k))
      (norm_sub_pos_of_cf hcf (Fin.succAbove_ne j 0)) ((hcoeff k).trans (hcoeff 0).symm)
  have hquad : ∀ k : Fin 3,
      r k ^ 2 * ‖v‖ ^ 2 - 2 * r k * ⟪d, v⟫_ℝ + ‖d‖ ^ 2 = ‖q (j.succAbove 0) - q j‖ ^ 2 :=
    fun k ↦ by
      have hsq : ‖r k • v - d‖ ^ 2 = ‖q (j.succAbove 0) - q j‖ ^ 2 := by
        rw [← hdist_eq k, ht k, show r k • v + p₀ - q j = r k • v - d by dsimp [d]; abel]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_comm] at hsq; linarith
  have hr_ne : ∀ {k₁ k₂ : Fin 3}, k₁ ≠ k₂ → r k₁ ≠ r k₂ := fun hne hreq ↦
    hcf.ne (Fin.succAbove_right_injective.ne hne) (by rw [ht, ht, hreq])
  have hs1 : (r 1 + r 0) * ‖v‖ ^ 2 - 2 * ⟪d, v⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by linear_combination hquad 1 - hquad 0)).resolve_left
      (sub_ne_zero.mpr (hr_ne (by decide : (1 : Fin 3) ≠ 0)))
  have hs2 : (r 2 + r 0) * ‖v‖ ^ 2 - 2 * ⟪d, v⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by linear_combination hquad 2 - hquad 0)).resolve_left
      (sub_ne_zero.mpr (hr_ne (by decide : (2 : Fin 3) ≠ 0)))
  exact hr_ne (by decide : (1 : Fin 3) ≠ 2)
    (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hv2))

/-- If a body `q i` in a non-collinear positive-mass four-body central configuration lies in the
convex hull of the remaining three bodies, then it lies strictly inside the triangle spanned by
them (`IsConcaveFourBodyAt q i`). -/
theorem isConcaveFourBodyAt_of_isCentralConfig_not_collinear_mem_convexHull
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Fin 4 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 4 → E} (hcc : IsCentralConfig m q) (hnc : ¬ Collinear ℝ (Set.range q))
    {i : Fin 4} (hmem : q i ∈ convexHull ℝ (q '' (Set.univ \ {i}))) :
    IsConcaveFourBodyAt q i := by
  have haff := affineIndependent_of_isCentralConfig_not_collinear hm hcc hnc
  let s : Affine.Triangle ℝ E := ⟨q ∘ i.succAbove, haff i⟩
  rw [image_sdiff_singleton_eq_range_succAbove,
    show Set.range (q ∘ i.succAbove) = Set.range s.points from rfl,
    s.convexHull_eq_closedInterior] at hmem
  rcases hmem with ⟨u0, hu_sum, hu_mem, hu_eq⟩
  let u : Fin 3 → ℝ := u0
  have hu_lin : ∑ l : Fin 3, u l • q (i.succAbove l) = q i := by
    simpa [s, u, Finset.affineCombination_eq_linear_combination _ _ _ hu_sum] using hu_eq
  have hu_pos : ∀ k : Fin 3, 0 < u k := fun k ↦ lt_of_le_of_ne (hu_mem k).1 fun hk0 ↦ by
    let j := i.succAbove k; let c : Fin 4 → ℝ := i.insertNth (-1) u
    have hcj : c j = 0 := by simp [c, j, ← hk0, u]
    have hcs : ∑ l : Fin 3, (c ∘ j.succAbove) l = 0 := by
      have h : ∑ l : Fin 4, (i.insertNth (-1) u : Fin 4 → ℝ) l = 0 := by
        rw [sum_insertNth_real]; linarith [hu_sum]
      rwa [Fin.sum_univ_succAbove c j, hcj, zero_add] at h
    have hcq : ∑ l : Fin 3, (c ∘ j.succAbove) l • (q ∘ j.succAbove) l = 0 := by
      have h : ∑ l : Fin 4, (i.insertNth (-1) u : Fin 4 → ℝ) l • q l = 0 := by
        rw [sum_insertNth_eq, hu_lin, neg_one_smul, neg_add_cancel]
      rwa [Fin.sum_univ_succAbove (fun l ↦ c l • q l) j, hcj, zero_smul, zero_add] at h
    obtain ⟨l₀, hl₀⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm
    have hci := (affineIndependent_iff.mp (haff j)) Finset.univ (c ∘ j.succAbove) hcs hcq l₀
      (Finset.mem_univ l₀)
    have hci' : c i = -1 := Fin.insertNth_apply_same _ _ _
    rw [Function.comp_apply, hl₀, hci'] at hci; norm_num at hci
  refine isConcaveFourBodyAt_iff_weights.mpr ⟨haff i, i.insertNth 0 u,
    Fin.insertNth_apply_same _ _ _, fun j hj ↦ ?_,
    by rw [sum_insertNth_real, zero_add]; exact hu_sum, ?_⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.insertNth_apply_succAbove]; exact hu_pos k
  · rw [sum_insertNth_eq, zero_smul, zero_add, hu_lin]

/-- Convex/concave dichotomy for non-collinear four-body central configurations with positive
masses: every such configuration is either strictly convex or concave. -/
theorem isStrictlyConvexConfig_or_isConcaveFourBodyConfig_of_isCentralConfig
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Fin 4 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 4 → E} (hcc : IsCentralConfig m q) (hnc : ¬ Collinear ℝ (Set.range q)) :
    IsStrictlyConvexConfig q ∨ IsConcaveFourBodyConfig q := by
  by_cases hsc : IsStrictlyConvexConfig q
  · exact Or.inl hsc
  · rw [isStrictlyConvexConfig_iff, not_and_or] at hsc
    rcases hsc with hcf | hnot
    · exact absurd hcc.isCollisionFree hcf
    · push Not at hnot; obtain ⟨i, hi⟩ := hnot
      exact Or.inr (isConcaveFourBodyAt_of_isCentralConfig_not_collinear_mem_convexHull
        hm hcc hnc hi).isConcaveFourBodyConfig

end CentralConfigUpgrade

end ConcaveFourBody

/-! ### Barycentric squared-distance identity -/

section BarycentricDistance

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Barycentric squared-distance identity**: if `p = ∑ j, u j • v j` with `∑ j, u j = 1` in a
real inner-product space, then for every `k : Fin N`,
`‖p - v k‖ ^ 2 = ∑ j, u j * ‖v j - v k‖ ^ 2 - (1 / 2) * ∑ i, ∑ j, u i * u j * ‖v i - v j‖ ^ 2`.
-/
theorem barycentric_norm_sub_sq (u : Fin N → ℝ) (v : Fin N → E) (hu : ∑ j, u j = 1)
    (p : E) (hp : p = ∑ j, u j • v j) (k : Fin N) :
    ‖p - v k‖ ^ 2 = ∑ j, u j * ‖v j - v k‖ ^ 2 -
      (1 / 2 : ℝ) * ∑ i, ∑ j, u i * u j * ‖v i - v j‖ ^ 2 := by
  have hM : totalMass u ≠ 0 := by rw [totalMass_def, hu]; exact one_ne_zero
  have hb : barycenter u v = p := by rw [barycenter_def, totalMass_def, hu, inv_one, one_smul, hp]
  have hlag := totalMass_mul_massNormSq_recenter_eq_half_sum hM v
  rw [totalMass_def, hu, one_mul, hb, massNormSq_eq_sum] at hlag
  have hsum_zero : ∑ j, u j • (v j - p) = 0 := by simpa [hb] using sum_smul_sub_barycenter hM v
  have hexp : ∑ j, u j * ‖v j - v k‖ ^ 2 = ∑ j, u j * ‖v j - p‖ ^ 2 + ‖p - v k‖ ^ 2 := by
    have hpt : ∀ j, u j * ‖v j - v k‖ ^ 2 =
        u j * ‖v j - p‖ ^ 2 + 2 * (u j * ⟪v j - p, p - v k⟫_ℝ) + u j * ‖p - v k‖ ^ 2 :=
      fun j ↦ by rw [show v j - v k = (v j - p) + (p - v k) by abel, norm_add_sq_real]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hu, one_mul]
    have hcross : ∑ j, u j * ⟪v j - p, p - v k⟫_ℝ = 0 := by
      simp_rw [← real_inner_smul_left]; rw [← sum_inner, hsum_zero, inner_zero_left]
    rw [hcross]; ring
  linarith [hlag, hexp]

/-- **Barycentric squared-distance difference identity**: if `p = ∑ j, u j • v j` with
`∑ j, u j = 1`, then
`‖p - v a‖ ^ 2 - ‖p - v b‖ ^ 2 = ∑ j, u j * (‖v j - v a‖ ^ 2 - ‖v j - v b‖ ^ 2)`. -/
theorem barycentric_norm_sub_sq_sub (u : Fin N → ℝ) (v : Fin N → E) (hu : ∑ j, u j = 1)
    (p : E) (hp : p = ∑ j, u j • v j) (a b : Fin N) :
    ‖p - v a‖ ^ 2 - ‖p - v b‖ ^ 2 = ∑ j, u j * (‖v j - v a‖ ^ 2 - ‖v j - v b‖ ^ 2) := by
  have ha := barycentric_norm_sub_sq u v hu p hp a
  have hb := barycentric_norm_sub_sq u v hu p hp b
  simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith

end BarycentricDistance

/-! ### Long–Sun (2002) symmetry theorem for concave four-body central configurations -/

section LongSunSymmetry

private lemma strictConvexOn_rpow_neg {q : ℝ} (hq : 0 < q) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) fun r : ℝ ↦ r ^ (-q) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (ne_of_gt hr)) fun r hr ↦ ?_
  have hr0 : (0 : ℝ) < r := hr
  have hd1 : deriv (fun s : ℝ ↦ s ^ (-q)) =ᶠ[nhds r] fun s : ℝ ↦ (-q) * s ^ (-q - 1) := by
    filter_upwards [Ioi_mem_nhds hr0] with s hs
    exact ((hasDerivAt_id s).rpow_const (Or.inl (ne_of_gt hs))).deriv.trans (by simp)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (-q) * s ^ (-q - 1))
      ((-q) * ((-q - 1) * r ^ (-q - 1 - 1))) r := by
    simpa using ((hasDerivAt_id r).rpow_const (Or.inl hr0.ne')).const_mul (-q)
  change 0 < deriv (deriv (fun s : ℝ ↦ s ^ (-q))) r; rw [hd1.deriv_eq, hd2.deriv]
  linarith [mul_pos (mul_pos hq (by linarith : 0 < q + 1)) (Real.rpow_pos_of_pos hr0 (-q - 1 - 1))]

private lemma strictConvexOn_affine_rpow_neg {L c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ (Set.Iio (L / c)) fun y : ℝ ↦ (L - c * y) ^ (-(2 / 3 : ℝ)) := by
  have hψ := strictConvexOn_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3)
  refine ⟨convex_Iio (L / c), fun y₁ hy₁ y₂ hy₂ hy_ne s t hs ht hst ↦ ?_⟩
  have hu₁ : 0 < L - c * y₁ := by linarith [mul_lt_mul_of_pos_left hy₁ hc, mul_div_cancel₀ L hc.ne']
  have hu₂ : 0 < L - c * y₂ := by linarith [mul_lt_mul_of_pos_left hy₂ hc, mul_div_cancel₀ L hc.ne']
  have hlin : L - c * (s * y₁ + t * y₂) = s * (L - c * y₁) + t * (L - c * y₂) := by
    calc L - c * (s * y₁ + t * y₂) = (s + t) * L - c * (s * y₁ + t * y₂) := by rw [hst, one_mul]
      _ = s * (L - c * y₁) + t * (L - c * y₂) := by ring
  simpa only [smul_eq_mul, hlin] using
    hψ.2 hu₁ hu₂ (fun h ↦ hy_ne (mul_left_cancel₀ hc.ne' (by linarith))) hs ht hst

private lemma rpow_neg_two_thirds_of_inv_cube {r g : ℝ} (hr : 0 < r) (h : 1 / r ^ 3 = g) :
    g ^ (-(2 / 3 : ℝ)) = r ^ 2 := by
  have hg : g = r ^ (-3 : ℝ) := by
    rw [← h, one_div, Real.rpow_neg hr.le, show (r ^ (3 : ℝ)) = r ^ (3 : ℕ) by norm_cast]
  rw [hg, ← Real.rpow_mul hr.le, show (-3 : ℝ) * (-(2 / 3 : ℝ)) = 2 by norm_num]; norm_cast

private lemma sq_rpow_neg_three_halves_eq {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / r ^ 3 := by
  rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le,
    show (2 : ℝ) * (-(3 / 2 : ℝ)) = -3 by norm_num, Real.rpow_neg hr.le,
    show (r ^ (3 : ℝ)) = r ^ (3 : ℕ) by norm_cast, one_div]

private lemma exists_reflection_swap_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v w : E} (huv : u ≠ v) (hnorm : ‖u‖ = ‖v‖)
    (hnorm_w : ‖w - u‖ = ‖w - v‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R w = w ∧ R u = v ∧ R v = u ∧ Function.Involutive R := by
  let d : E := u - v; have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
  let R₀ : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ x - (2 * ⟪x, d⟫_ℝ / ‖d‖ ^ 2) • d
      map_add' := fun x y ↦ by simp only [inner_add_left, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; congr 2; ring }
  have R₀_apply : ∀ x, R₀ x = x - (2 * ⟪x, d⟫_ℝ / ‖d‖ ^ 2) • d := fun _ ↦ rfl
  have hinner : ∀ x, ⟪R₀ x, d⟫_ℝ = -⟪x, d⟫_ℝ := fun x ↦ by
    rw [R₀_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hd0]; ring
  have hR₀_invol : Function.Involutive R₀ := fun x ↦ by
    rw [R₀_apply, hinner, R₀_apply, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hR₀_norm : ∀ x : E, ‖R₀ x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), R₀_apply, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hd0]; ring
  let R : E ≃ₗᵢ[ℝ] E := { LinearEquiv.ofInvolutive R₀ hR₀_invol with norm_map' := hR₀_norm }
  have hud : 2 * ⟪u, d⟫_ℝ = ‖d‖ ^ 2 := by
    have h1 := norm_sub_sq_real u v
    have h2 : ⟪u, d⟫_ℝ = ‖u‖ ^ 2 - ⟪u, v⟫_ℝ := by
      dsimp [d]; rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [congrArg (· ^ 2) hnorm]
  have hRu : R u = v := by
    change R₀ u = v; rw [R₀_apply, hud, div_self (pow_ne_zero 2 hd0), one_smul]; dsimp [d]; abel
  have hwd : ⟪w, d⟫_ℝ = 0 := by
    have hw1 := norm_sub_sq_real w u; have hw2 := norm_sub_sq_real w v
    have hwu : ⟪w, u⟫_ℝ = ⟪w, v⟫_ℝ := by
      linarith [congrArg (· ^ 2) hnorm_w, congrArg (· ^ 2) hnorm]
    dsimp [d]; rw [inner_sub_right, hwu, sub_self]
  exact ⟨R, by change R₀ w = w; rw [R₀_apply, hwd, mul_zero, zero_div, zero_smul, sub_zero],
    hRu, by rw [← hRu]; exact hR₀_invol u, hR₀_invol⟩

private lemma exists_perm_triple_mono (w : Fin 4 → ℝ) :
    ∃ a b c : Fin 4, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ w a ≤ w b ∧ w b ≤ w c := by
  rcases le_total (w 0) (w 2) with h02 | h20 <;> rcases le_total (w 2) (w 3) with h23 | h32 <;>
    rcases le_total (w 0) (w 3) with h03 | h30
  exacts [⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, h02, h23⟩,
    ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, h02, h23⟩,
    ⟨0, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide, h03, h32⟩,
    ⟨3, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide, h30, h02⟩,
    ⟨2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide, h20, h03⟩,
    ⟨2, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide, h23, h30⟩,
    ⟨2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide, h20, h03⟩,
    ⟨3, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide, h32, h20⟩]

private lemma fin_four_erase_eq {x : Fin 4} (a b c : Fin 4) (hax : a ≠ x) (hbx : b ≠ x)
    (hcx : c ≠ x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Finset.univ.erase x = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_erase.mpr ⟨hax, Finset.mem_univ _⟩, Finset.insert_subset_iff.mpr
      ⟨Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hcx, Finset.mem_univ _⟩)⟩⟩) ?_).symm
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma fin_four_triple_sum {M : Type*} [AddCommMonoid M] (f : Fin 4 → M)
    (a b c : Fin 4) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ j ∈ Finset.univ.erase (1 : Fin 4), f j = f a + f b + f c := by
  rw [fin_four_erase_eq a b c ha1 hb1 hc1 hab hac hbc, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_pair hbc]; ac_rfl

private lemma affine_triple_coeff_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {q : Fin 4 → E} (haff : AffineIndependent ℝ (q ∘ (1 : Fin 4).succAbove))
    {c : Fin 4 → ℝ} (hsum : c 0 + c 2 + c 3 = 0)
    (hq : c 0 • q 0 + c 2 • q 2 + c 3 • q 3 = 0) : ∀ j : Fin 4, j ≠ 1 → c j = 0 := by
  have hc_sum : ∑ k : Fin 3, c ((1 : Fin 4).succAbove k) = 0 := by
    rw [Fin.sum_univ_three, show (1 : Fin 4).succAbove 0 = 0 by decide,
      show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide]
    exact hsum
  have hc_q : ∑ k : Fin 3, c ((1 : Fin 4).succAbove k) • q ((1 : Fin 4).succAbove k) = 0 := by
    rw [Fin.sum_univ_three, show (1 : Fin 4).succAbove 0 = 0 by decide,
      show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide]
    exact hq
  intro j hj; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  exact (affineIndependent_iff.mp haff) Finset.univ (c ∘ (1 : Fin 4).succAbove) hc_sum hc_q k
    (Finset.mem_univ k)

private lemma triple_weights_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {w : Fin 4 → ℝ}
    {q : Fin 4 → E} (hw1 : w 1 = 0) (hwsum : ∑ j, w j = 1) (hweq : ∑ j, w j • q j = q 1)
    (a b c : Fin 4) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    w a + w b + w c = 1 ∧ q 1 = w a • q a + w b • q b + w c • q c := by
  have hs := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (1 : Fin 4))
  rw [hw1, zero_add, fin_four_triple_sum w a b c ha1 hb1 hc1 hab hac hbc] at hs
  have hq := Finset.add_sum_erase Finset.univ (fun j ↦ w j • q j) (Finset.mem_univ (1 : Fin 4))
  rw [hw1, zero_smul, zero_add,
    fin_four_triple_sum (fun j ↦ w j • q j) a b c ha1 hb1 hc1 hab hac hbc] at hq
  exact ⟨hs.trans hwsum, (hq.trans hweq).symm⟩

private lemma barycentric_diff_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w₀ w₁ w₂ : ℝ) (q₀ q₁ q₂ p : E) (hw : w₀ + w₁ + w₂ = 1)
    (hp : p = w₀ • q₀ + w₁ • q₁ + w₂ • q₂) :
    ‖p - q₁‖ ^ 2 - ‖p - q₀‖ ^ 2 =
      (w₀ - w₁) * ‖q₀ - q₁‖ ^ 2 + w₂ * (‖q₁ - q₂‖ ^ 2 - ‖q₀ - q₂‖ ^ 2) := by
  let u : Fin 3 → ℝ := fun k ↦ match k with | 0 => w₀ | 1 => w₁ | 2 => w₂
  let v : Fin 3 → E := fun k ↦ match k with | 0 => q₀ | 1 => q₁ | 2 => q₂
  have h := barycentric_norm_sub_sq_sub u v (by rw [Fin.sum_univ_three]; exact hw) p
    (by rw [Fin.sum_univ_three]; exact hp) 1 0
  simp only [Fin.sum_univ_three, u, v, sub_self, norm_zero, norm_sub_rev q₁ q₀,
    norm_sub_rev q₂ q₁, norm_sub_rev q₂ q₀] at h; linarith

private lemma longSun_coeff_formula {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : Fin 4 → ℝ}
    (hm1 : m 1 = α) (hm0 : m 0 = β) (hm2 : m 2 = β) (hm3 : m 3 = β)
    {q : Fin 4 → E} (hcc : IsCentralConfig m q)
    (haff : AffineIndependent ℝ (q ∘ (1 : Fin 4).succAbove))
    {w : Fin 4 → ℝ} (hw1 : w 1 = 0) (hwsum : ∑ j, w j = 1) (hweq : ∑ j, w j • q j = q 1) :
    ∃ L κ : ℝ,
      (∀ j : Fin 4, j ≠ 1 → 1 / ‖q 1 - q j‖ ^ 3 = L + (κ / α) * w j) ∧
      (∀ a b c : Fin 4, a ≠ 1 → b ≠ 1 → c ≠ 1 → a ≠ b → a ≠ c → b ≠ c →
        1 / ‖q a - q b‖ ^ 3 = L - (κ / β) * w a * w b) := by
  have hm_pos : ∀ k : Fin 4, 0 < m k := fun k ↦ match k with
    | 0 => hm0 ▸ hβ | 1 => hm1 ▸ hα | 2 => hm2 ▸ hβ | 3 => hm3 ▸ hβ
  have hm_outer : ∀ j : Fin 4, j ≠ 1 → m j = β := fun j hj ↦ match j with
    | 0 => hm0 | 1 => absurd rfl hj | 2 => hm2 | 3 => hm3
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm_pos
  obtain ⟨lam, hlam⟩ := isCentralConfig_iff.mp hcc
  have hpw := ((isCentralConfigWith_iff_pairwise hM).mp hlam).2
  let L : ℝ := lam / totalMass m; let S : Fin 4 → Fin 4 → ℝ := fun i j ↦ 1 / ‖q i - q j‖ ^ 3 - L
  have hS1_eq : ∑ j ∈ Finset.univ.erase (1 : Fin 4), S 1 j • (q j - q 1) = 0 :=
    (smul_eq_zero.mp (show β • ∑ j ∈ Finset.univ.erase (1 : Fin 4), S 1 j • (q j - q 1) = 0 by
      rw [Finset.smul_sum, ← hpw 1]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [smul_smul, hm_outer j (Finset.ne_of_mem_erase hj)])).resolve_left hβ.ne'
  let C₁ : ℝ := S 1 0 + S 1 2 + S 1 3; let κ : ℝ := α * C₁
  have hS1_formula : ∀ j : Fin 4, j ≠ 1 → 1 / ‖q 1 - q j‖ ^ 3 = L + (κ / α) * w j := by
    have ⟨hw023, hq023⟩ := triple_weights_eq hw1 hwsum hweq 0 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    let d : Fin 4 → ℝ := fun j ↦ S 1 j - C₁ * w j
    have hd_sum : d 0 + d 2 + d 3 = 0 := by dsimp [d, C₁]; linear_combination -C₁ * hw023
    have hd_q : d 0 • q 0 + d 2 • q 2 + d 3 • q 3 = 0 := by
      rw [fin_four_triple_sum (fun j ↦ S 1 j • (q j - q 1)) 0 2 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)] at hS1_eq
      have h1 : d 0 • (q 0 - q 1) + d 2 • (q 2 - q 1) + d 3 • (q 3 - q 1) = 0 := by
        have hw0 : w 0 • (q 0 - q 1) + w 2 • (q 2 - q 1) + w 3 • (q 3 - q 1) = 0 := by
          calc _ = (w 0 • q 0 + w 2 • q 2 + w 3 • q 3) - (w 0 + w 2 + w 3) • q 1 := by module
            _ = 0 := by rw [← hq023, hw023, one_smul, sub_self]
        calc _ = (S 1 0 • (q 0 - q 1) + S 1 2 • (q 2 - q 1) + S 1 3 • (q 3 - q 1)) -
              C₁ • (w 0 • (q 0 - q 1) + w 2 • (q 2 - q 1) + w 3 • (q 3 - q 1)) := by
                dsimp [d]; module
          _ = 0 := by rw [hS1_eq, hw0, smul_zero, sub_self]
      calc d 0 • q 0 + d 2 • q 2 + d 3 • q 3
          = (d 0 • (q 0 - q 1) + d 2 • (q 2 - q 1) + d 3 • (q 3 - q 1)) +
              (d 0 + d 2 + d 3) • q 1 := by module
        _ = 0 := by rw [h1, hd_sum, zero_smul, add_zero]
    intro j hj
    have hdj := sub_eq_zero.mp (affine_triple_coeff_eq_zero haff hd_sum hd_q j hj)
    rw [show κ / α = C₁ by dsimp [κ]; field_simp [hα.ne'], ← hdj]; dsimp [S]; ring
  refine ⟨L, κ, hS1_formula, fun a b c ha1 hb1 hc1 hab hac hbc ↦ ?_⟩
  have ⟨hsum_w, hq1_eq⟩ := triple_weights_eq hw1 hwsum hweq a b c ha1 hb1 hc1 hab hac hbc
  have hdiff1 : q 1 - q a = w b • (q b - q a) + w c • (q c - q a) := by
    calc q 1 - q a = (w a • q a + w b • q b + w c • q c) - (w a + w b + w c) • q a := by
          rw [hq1_eq, hsum_w, one_smul]
      _ = w b • (q b - q a) + w c • (q c - q a) := by module
  have ha_eq := hpw a
  rw [fin_four_erase_eq 1 b c ha1.symm hab.symm hac.symm hb1.symm hc1.symm hbc,
    Finset.sum_insert (by simp [hb1.symm, hc1.symm]), Finset.sum_pair hbc] at ha_eq
  have hSa1 : S a 1 = (κ / α) * w a := by
    dsimp [S]; rw [norm_sub_rev]; linarith [hS1_formula a ha1]
  have hcomb : (κ * w a * w b + β * S a b) • (q b - q a) +
      (κ * w a * w c + β * S a c) • (q c - q a) = 0 := by
    have hka : α * ((κ / α) * w a) = κ * w a := by field_simp [hα.ne']
    rw [hm1, hm_outer b hb1, hm_outer c hc1, show 1 / ‖q a - q 1‖ ^ 3 - L = S a 1 from rfl,
      show 1 / ‖q a - q b‖ ^ 3 - L = S a b from rfl,
      show 1 / ‖q a - q c‖ ^ 3 - L = S a c from rfl, hSa1, hdiff1] at ha_eq
    rw [← ha_eq, ← hka]; module
  let c₁ := κ * w a * w b + β * S a b; let c₂ := κ * w a * w c + β * S a c
  let g : Fin 4 → ℝ := fun j ↦ if j = a then -(c₁ + c₂) else if j = b then c₁ else
    if j = c then c₂ else 0
  have hg_sum : g 0 + g 2 + g 3 = 0 := by
    rw [← fin_four_triple_sum g 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), fin_four_triple_sum g a b c ha1 hb1 hc1 hab hac hbc]
    simp [g, hab.symm, hac.symm, hbc.symm]
  have hg_q : g 0 • q 0 + g 2 • q 2 + g 3 • q 3 = 0 := by
    rw [← fin_four_triple_sum (fun j ↦ g j • q j) 0 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), fin_four_triple_sum (fun j ↦ g j • q j) a b c
      ha1 hb1 hc1 hab hac hbc]
    simp only [g, ↓reduceIte, hab.symm, hac.symm, hbc.symm]; rw [← hcomb]; module
  have hc1_eq : c₁ = 0 := by
    simpa [g, hab.symm] using affine_triple_coeff_eq_zero haff hg_sum hg_q b hb1
  have hSab : S a b = -((κ / β) * w a * w b) := by
    have h' : β * S a b = -(κ * w a * w b) := by dsimp [c₁] at hc1_eq; linarith
    calc S a b = (β * S a b) / β := by field_simp [hβ.ne']
      _ = -((κ / β) * w a * w b) := by rw [h']; ring
  dsimp [S] at hSab; linarith

private lemma longSun_kappa_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : Fin 4 → E} (hcf : IsCollisionFree q) {w : Fin 4 → ℝ} (hw1 : w 1 = 0)
    (hwpos : ∀ j ≠ 1, 0 < w j) (hwsum : ∑ j, w j = 1) (hweq : ∑ j, w j • q j = q 1) {L : ℝ}
    (h1 : ∀ j : Fin 4, j ≠ 1 → 1 / ‖q 1 - q j‖ ^ 3 = L)
    (h2 : ∀ j₁ j₂ : Fin 4, j₁ ≠ 1 → j₂ ≠ 1 → j₁ ≠ j₂ → 1 / ‖q j₁ - q j₂‖ ^ 3 = L) : False := by
  let R : ℝ := ‖q 1 - q 0‖; have hR_pos := norm_sub_pos_of_cf hcf (by decide : (1 : Fin 4) ≠ 0)
  have hR_out : ∀ j₁ j₂ : Fin 4, j₁ ≠ 1 → j₂ ≠ 1 → j₁ ≠ j₂ → ‖q j₁ - q j₂‖ = R :=
    fun j₁ j₂ hj1 hj2 hj12 ↦ norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf hj12) hR_pos
      ((h2 j₁ j₂ hj1 hj2 hj12).trans (h1 0 (by decide)).symm)
  have ⟨hw023, hq023⟩ := triple_weights_eq hw1 hwsum hweq 0 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let u : Fin 3 → ℝ := fun k ↦ match k with | 0 => w 0 | 1 => w 2 | 2 => w 3
  let v : Fin 3 → E := fun k ↦ match k with | 0 => q 0 | 1 => q 2 | 2 => q 3
  have hsq := barycentric_norm_sub_sq u v (by rw [Fin.sum_univ_three]; exact hw023) (q 1)
    (by rw [Fin.sum_univ_three]; exact hq023) 0
  simp only [Fin.sum_univ_three, u, v, sub_self, norm_zero, norm_sub_rev (q 2) (q 0),
    norm_sub_rev (q 3) (q 0), norm_sub_rev (q 3) (q 2),
    hR_out 0 2 (by decide) (by decide) (by decide),
    hR_out 0 3 (by decide) (by decide) (by decide),
    hR_out 2 3 (by decide) (by decide) (by decide)] at hsq
  have hw0 := hwpos 0 (by decide); have hw2 := hwpos 2 (by decide); have hw3 := hwpos 3 (by decide)
  nlinarith [sq_pos_of_pos hR_pos, mul_pos hw0 hw2, mul_pos hw0 hw3, mul_pos hw2 hw3]

private lemma longSun_kappa_pos_absurd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β L κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ_pos : 0 < κ) {q : Fin 4 → E}
    (hcf : IsCollisionFree q) {w : Fin 4 → ℝ} {a b c : Fin 4}
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw_pos_a : 0 < w a) (hw_pos_c : 0 < w c) (hw_ab_lt : w a < w b) (hw_bc_lt : w b < w c)
    (hw_sum : w a + w b + w c = 1) (hq1_abc : q 1 = w a • q a + w b • q b + w c • q c)
    (hS1 : ∀ j : Fin 4, j ≠ 1 → 1 / ‖q 1 - q j‖ ^ 3 = L + (κ / α) * w j)
    (hSout : ∀ x y z : Fin 4, x ≠ 1 → y ≠ 1 → z ≠ 1 → x ≠ y → x ≠ z → y ≠ z →
      1 / ‖q x - q y‖ ^ 3 = L - (κ / β) * w x * w y) : False := by
  let y_ab := w a * w b; let y_ac := w a * w c; let y_bc := w b * w c
  have hy1 : y_ab < y_ac := mul_lt_mul_of_pos_left hw_bc_lt hw_pos_a
  have hy2 : y_ac < y_bc := mul_lt_mul_of_pos_right hw_ab_lt hw_pos_c
  let c_out := κ / β; have hc_out : 0 < c_out := div_pos hκ_pos hβ
  have hy_bc_dom : y_bc < L / c_out := (lt_div_iff₀' hc_out).mpr (by
    have hpos : 0 < L - c_out * y_bc := by
      rw [show c_out * y_bc = (κ / β) * w b * w c by dsimp [c_out, y_bc]; ring,
        ← hSout b c a hb1 hc1 ha1 hbc hab.symm hac.symm]
      exact one_div_pos.mpr (pow_pos (norm_sub_pos_of_cf hcf hbc) 3)
    linarith)
  let φ : ℝ → ℝ := fun y ↦ (L - c_out * y) ^ (-(2 / 3 : ℝ))
  have hφ_eq : ∀ {x y z : Fin 4}, x ≠ 1 → y ≠ 1 → z ≠ 1 → x ≠ y → x ≠ z → y ≠ z →
      φ (w x * w y) = ‖q x - q y‖ ^ 2 := fun hx hy hz hxy hxz hyz ↦
    rpow_neg_two_thirds_of_inv_cube (norm_sub_pos_of_cf hcf hxy)
      ((hSout _ _ _ hx hy hz hxy hxz hyz).trans (by dsimp [c_out]; ring))
  have hslope_φ : (φ y_ac - φ y_ab) / (y_ac - y_ab) < (φ y_bc - φ y_ac) / (y_bc - y_ac) :=
    (strictConvexOn_affine_rpow_neg hc_out).slope_strict_mono_adjacent
      (hy1.trans (hy2.trans hy_bc_dom)) hy_bc_dom hy1 hy2
  rw [hφ_eq ha1 hb1 hc1 hab hac hbc, hφ_eq ha1 hc1 hb1 hac hab hbc.symm,
    hφ_eq hb1 hc1 ha1 hbc hab.symm hac.symm] at hslope_φ
  have hr_ab_lt : ‖q a - q b‖ ^ 2 < ‖q a - q c‖ ^ 2 := (sq_lt_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mpr (norm_sub_lt_of_inv_cube_lt (norm_sub_pos_of_cf hcf hac)
      (by rw [hSout a b c ha1 hb1 hc1 hab hac hbc, hSout a c b ha1 hc1 hb1 hac hab hbc.symm]
          dsimp [y_ab, y_ac, c_out] at hy1 hc_out; nlinarith))
  have hr_ac_lt : ‖q a - q c‖ ^ 2 < ‖q b - q c‖ ^ 2 := (sq_lt_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mpr (norm_sub_lt_of_inv_cube_lt (norm_sub_pos_of_cf hcf hbc)
      (by rw [hSout a c b ha1 hc1 hb1 hac hab hbc.symm,
            hSout b c a hb1 hc1 ha1 hbc hab.symm hac.symm]
          dsimp [y_ac, y_bc, c_out] at hy2 hc_out; nlinarith))
  let mA := (‖q a - q c‖ ^ 2 - ‖q a - q b‖ ^ 2) / (y_ac - y_ab)
  let mB := (‖q b - q c‖ ^ 2 - ‖q a - q c‖ ^ 2) / (y_bc - y_ac)
  let d_a := ‖q 1 - q a‖ ^ 2; let d_b := ‖q 1 - q b‖ ^ 2; let d_c := ‖q 1 - q c‖ ^ 2
  have hd_c_pos : 0 < d_c := sq_pos_of_pos (norm_sub_pos_of_cf hcf hc1.symm)
  have hd_cb : d_c < d_b := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_sub_lt_of_inv_cube_lt (norm_sub_pos_of_cf hcf hb1.symm)
      (by rw [hS1 c hc1, hS1 b hb1]; have : 0 < κ / α := div_pos hκ_pos hα; nlinarith [hw_bc_lt]))
  have hd_ba : d_b < d_a := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_sub_lt_of_inv_cube_lt (norm_sub_pos_of_cf hcf ha1.symm)
      (by rw [hS1 b hb1, hS1 a ha1]; have : 0 < κ / α := div_pos hκ_pos hα; nlinarith [hw_ab_lt]))
  have hbary_ba := barycentric_diff_three (w a) (w b) (w c) (q a) (q b) (q c) (q 1) hw_sum hq1_abc
  have hbary_cb := barycentric_diff_three (w b) (w c) (w a) (q b) (q c) (q a) (q 1)
    (by linarith) (by rw [hq1_abc]; module)
  rw [norm_sub_rev (q c) (q a), norm_sub_rev (q b) (q a)] at hbary_cb
  let s_ab := (d_b - d_a) / (w b - w a); let s_bc := (d_c - d_b) / (w c - w b)
  have hs_ab_neg : s_ab < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hd_ba) (sub_pos.mpr hw_ab_lt)
  have hs_ab_eq : s_ab = -‖q a - q b‖ ^ 2 + w c ^ 2 * mB := by
    have hy2_eq : y_bc - y_ac = w c * (w b - w a) := by dsimp [y_bc, y_ac]; ring
    dsimp [s_ab, d_b, d_a, mB]; rw [hbary_ba, hy2_eq]
    field_simp [hw_pos_c.ne', (sub_pos.mpr hw_ab_lt).ne']; ring
  have hs_bc_eq : s_bc = -‖q b - q c‖ ^ 2 + w a ^ 2 * mA := by
    have hy1_eq : y_ac - y_ab = w a * (w c - w b) := by dsimp [y_ac, y_ab]; ring
    dsimp [s_bc, d_c, d_b, mA]; rw [hbary_cb, hy1_eq]
    field_simp [hw_pos_a.ne', (sub_pos.mpr hw_bc_lt).ne']; ring
  have hs_lt : s_bc < s_ab := by
    have hmA_pos : 0 < mA := div_pos (sub_pos.mpr hr_ab_lt) (sub_pos.mpr hy1)
    have h2 : w a ^ 2 * mA < w c ^ 2 * mB :=
      (mul_lt_mul_of_pos_right (by nlinarith [hw_pos_a, hw_ab_lt, hw_bc_lt]) hmA_pos).trans
        (mul_lt_mul_of_pos_left hslope_φ (sq_pos_of_pos hw_pos_c))
    linarith [hs_ab_eq, hs_bc_eq, hr_ab_lt.trans hr_ac_lt, h2]
  let h : ℝ → ℝ := fun t ↦ t ^ (-(3 / 2 : ℝ))
  have hh_slope := (strictConvexOn_rpow_neg
      (by norm_num : (0 : ℝ) < 3 / 2)).slope_strict_mono_adjacent
    hd_c_pos (hd_c_pos.trans (hd_cb.trans hd_ba)) hd_cb hd_ba
  have hh_eq : ∀ {x : Fin 4}, x ≠ 1 → h (‖q 1 - q x‖ ^ 2) = L + (κ / α) * w x := fun {x} hx ↦ by
    dsimp [h]; rw [sq_rpow_neg_three_halves_eq (norm_sub_pos_of_cf hcf hx.symm), hS1 x hx]
  have hha := hh_eq ha1; have hhb := hh_eq hb1; have hhc := hh_eq hc1
  let σ_cb := (h d_b - h d_c) / (d_b - d_c); let σ_ba := (h d_a - h d_b) / (d_a - d_b)
  have hσ_ba_neg : σ_ba < 0 := div_neg_of_neg_of_pos
    (by rw [hha, hhb]; have : 0 < κ / α := div_pos hκ_pos hα; nlinarith [hw_ab_lt])
    (sub_pos.mpr hd_ba)
  have hK_ab : κ / α = (-σ_ba) * (-s_ab) := by
    dsimp [σ_ba, s_ab]; rw [hha, hhb]
    field_simp [hα.ne', (sub_pos.mpr hd_ba).ne', (sub_pos.mpr hw_ab_lt).ne']; ring
  have hK_bc : κ / α = (-σ_cb) * (-s_bc) := by
    dsimp [σ_cb, s_bc]; rw [hhb, hhc]
    field_simp [hα.ne', (sub_pos.mpr hd_cb).ne', (sub_pos.mpr hw_bc_lt).ne']; ring
  have hcontra : (-σ_ba) * (-s_ab) < (-σ_cb) * (-s_bc) :=
    (mul_lt_mul_of_pos_right (neg_lt_neg hh_slope) (neg_pos.mpr hs_ab_neg)).trans
      (mul_lt_mul_of_pos_left (neg_lt_neg hs_lt)
        ((neg_pos.mpr hσ_ba_neg).trans (neg_lt_neg hh_slope)))
  linarith

/-- **Long–Sun (2002) symmetry theorem** for concave four-body central configurations:
if `q : Fin 4 → E` is a central configuration for positive masses `m 1 = α`, `m 0 = m 2 = m 3 = β`
in any real inner-product space `E`, and `q 1` lies strictly inside the triangle `(q 0, q 2, q 3)`,
then either:
1. `(q 0, q 2, q 3)` is equilateral and `q 1 = (1 / 3 : ℝ) • (q 0 + q 2 + q 3)` is its centroid and
   circumcenter; or
2. `(q 0, q 2, q 3)` is isosceles with `q 1` lying on its open median symmetry axis and fixed by an
   involutive linear-isometry reflection swapping the two equal-distance outer vertices. -/
theorem longSun_concave_symmetry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : Fin 4 → ℝ}
    (hm1 : m 1 = α) (hm0 : m 0 = β) (hm2 : m 2 = β) (hm3 : m 3 = β)
    {q : Fin 4 → E} (hcc : IsCentralConfig m q) (hconc : IsConcaveFourBodyAt q 1) :
    (‖q 0 - q 2‖ = ‖q 0 - q 3‖ ∧ ‖q 0 - q 2‖ = ‖q 2 - q 3‖ ∧
      q 1 = (1 / 3 : ℝ) • (q 0 + q 2 + q 3) ∧
      ‖q 1 - q 0‖ = ‖q 1 - q 2‖ ∧ ‖q 1 - q 0‖ = ‖q 1 - q 3‖) ∨
    (∃ a b c : Fin 4, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ‖q a - q c‖ = ‖q b - q c‖ ∧ ‖q 1 - q a‖ = ‖q 1 - q b‖ ∧
      q 1 ∈ openSegment ℝ (q c) ((1 / 2 : ℝ) • (q a + q b)) ∧
      ∃ R : E ≃ₗᵢ[ℝ] E, R (q 1 - q c) = q 1 - q c ∧
        R (q a - q c) = q b - q c ∧ R (q b - q c) = q a - q c ∧ Function.Involutive R) := by
  have hcf := hconc.isCollisionFree
  obtain ⟨haff, w, hw1, hwpos, hwsum, hweq⟩ := isConcaveFourBodyAt_iff_weights.mp hconc
  obtain ⟨L, κ, hS1, hSout⟩ := longSun_coeff_formula hα hβ hm1 hm0 hm2 hm3 hcc haff hw1 hwsum hweq
  have hκ_ne : κ ≠ 0 := fun hκ0 ↦ longSun_kappa_ne_zero hcf hw1 hwpos hwsum hweq
    (fun j hj ↦ by simpa [hκ0] using hS1 j hj)
    (fun j₁ j₂ hj1 hj2 hj12 ↦ by
      have ⟨k, hk1, hkj1, hkj2⟩ := (by decide : ∀ x y : Fin 4, x ≠ 1 → y ≠ 1 → x ≠ y →
        ∃ k : Fin 4, k ≠ 1 ∧ k ≠ x ∧ k ≠ y) j₁ j₂ hj1 hj2 hj12
      simpa [hκ0] using hSout j₁ j₂ k hj1 hj2 hk1 hj12 hkj1.symm hkj2.symm)
  obtain ⟨a, b, c, ha1, hb1, hc1, hab, hac, hbc, hwab, hwbc⟩ := exists_perm_triple_mono w
  have hw_pos_a := hwpos a ha1; have hw_pos_c := hwpos c hc1
  obtain ⟨hw_sum, hq1_abc⟩ := triple_weights_eq hw1 hwsum hweq a b c ha1 hb1 hc1 hab hac hbc
  by_cases hweq_all : w a = w b ∧ w b = w c
  · left
    have hwa_third : w a = 1 / 3 := by linarith [hweq_all.1, hweq_all.2, hw_sum]
    have hw_all : ∀ j : Fin 4, j ≠ 1 → w j = 1 / 3 := fun j hj ↦ by
      have hjmem : j ∈ ({a, b, c} : Finset (Fin 4)) :=
        (fin_four_erase_eq a b c ha1 hb1 hc1 hab hac hbc) ▸
          Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
      rcases hjmem with rfl | rfl | rfl <;> linarith [hweq_all.1, hweq_all.2]
    have ⟨_, hq023⟩ := triple_weights_eq hw1 hwsum hweq 0 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    refine ⟨norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf (by decide))
        (norm_sub_pos_of_cf hcf (by decide)) (by
          rw [hSout 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hSout 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw_all 2 (by decide), hw_all 3 (by decide)]),
      norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf (by decide))
        (norm_sub_pos_of_cf hcf (by decide)) (by
          rw [hSout 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hSout 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw_all 0 (by decide), hw_all 3 (by decide)]; ring),
      by rw [hq023, hw_all 0 (by decide), hw_all 2 (by decide), hw_all 3 (by decide)]; module,
      norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf (by decide))
        (norm_sub_pos_of_cf hcf (by decide))
        (by rw [hS1 0 (by decide), hS1 2 (by decide), hw_all 0 (by decide), hw_all 2 (by decide)]),
      norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf (by decide))
        (norm_sub_pos_of_cf hcf (by decide))
        (by rw [hS1 0 (by decide), hS1 3 (by decide), hw_all 0 (by decide), hw_all 3 (by decide)])⟩
  · have isos_of_eq : ∀ {x y z : Fin 4}, x ≠ 1 → y ≠ 1 → z ≠ 1 →
        x ≠ y → x ≠ z → y ≠ z → w x = w y →
        (‖q x - q z‖ = ‖q y - q z‖ ∧ ‖q 1 - q x‖ = ‖q 1 - q y‖ ∧
          q 1 ∈ openSegment ℝ (q z) ((1 / 2 : ℝ) • (q x + q y)) ∧
          ∃ R : E ≃ₗᵢ[ℝ] E, R (q 1 - q z) = q 1 - q z ∧
            R (q x - q z) = q y - q z ∧ R (q y - q z) = q x - q z ∧
            Function.Involutive R) := fun {x y z} hx1 hy1 hz1 hxy hxz hyz hwxy ↦ by
      have hxz_eq := norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf hxz)
        (norm_sub_pos_of_cf hcf hyz) (by
          rw [hSout x z y hx1 hz1 hy1 hxz hxy hyz.symm,
            hSout y z x hy1 hz1 hx1 hyz hxy.symm hxz.symm, hwxy])
      have h1xy := norm_sub_eq_of_inv_cube_eq (norm_sub_pos_of_cf hcf hx1.symm)
        (norm_sub_pos_of_cf hcf hy1.symm) (by rw [hS1 x hx1, hS1 y hy1, hwxy])
      obtain ⟨hw_xyz, hq1_xyz⟩ := triple_weights_eq hw1 hwsum hweq x y z hx1 hy1 hz1 hxy hxz hyz
      have hseg : q 1 ∈ openSegment ℝ (q z) ((1 / 2 : ℝ) • (q x + q y)) := by
        rw [openSegment_eq_image]
        refine ⟨2 * w x, ⟨by linarith [hwpos x hx1], by linarith [hwpos z hz1, hw_xyz, hwxy]⟩, ?_⟩
        dsimp only; rw [show 1 - 2 * w x = w z by linarith [hw_xyz, hwxy], hq1_xyz, hwxy]; module
      obtain ⟨R, hRw, hRu, hRv, hRinv⟩ := exists_reflection_swap_of_norm_eq (w := q 1 - q z)
        (fun h ↦ hcf.ne hxy (sub_left_inj.mp h)) hxz_eq
        (by simpa [sub_sub_sub_cancel_right] using h1xy)
      exact ⟨hxz_eq, h1xy, hseg, R, hRw, hRu, hRv, hRinv⟩
    by_cases h1 : w a = w b
    · exact Or.inr ⟨a, b, c, ha1, hb1, hc1, hab, hac, hbc, isos_of_eq ha1 hb1 hc1 hab hac hbc h1⟩
    · by_cases h2 : w b = w c
      · exact Or.inr ⟨b, c, a, hb1, hc1, ha1, hbc, hab.symm, hac.symm,
          isos_of_eq hb1 hc1 ha1 hbc hab.symm hac.symm h2⟩
      · exfalso
        have hw_ab_lt := lt_of_le_of_ne hwab h1; have hw_bc_lt := lt_of_le_of_ne hwbc h2
        rcases lt_or_gt_of_ne hκ_ne with hκ_neg | hκ_pos
        · have hbary := barycentric_diff_three (w a) (w b) (w c) (q a) (q b) (q c) (q 1)
            hw_sum hq1_abc
          have houter : ‖q b - q c‖ < ‖q a - q c‖ := norm_sub_lt_of_inv_cube_lt
            (norm_sub_pos_of_cf hcf hac)
            (by rw [hSout b c a hb1 hc1 ha1 hbc hab.symm hac.symm,
                  hSout a c b ha1 hc1 hb1 hac hab hbc.symm]
                linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hw_ab_lt
                  (neg_pos.mpr (div_neg_of_neg_of_pos hκ_neg hβ))) hw_pos_c])
          have hinner : ‖q 1 - q a‖ < ‖q 1 - q b‖ := norm_sub_lt_of_inv_cube_lt
            (norm_sub_pos_of_cf hcf hb1.symm) (by
              rw [hS1 a ha1, hS1 b hb1]
              have : κ / α < 0 := div_neg_of_neg_of_pos hκ_neg hα; nlinarith [hw_ab_lt])
          have hsq1 := (sq_lt_sq₀ (norm_nonneg (q 1 - q a)) (norm_nonneg (q 1 - q b))).mpr hinner
          have hsq2 := (sq_lt_sq₀ (norm_nonneg (q b - q c)) (norm_nonneg (q a - q c))).mpr houter
          nlinarith [sq_nonneg ‖q a - q b‖]
        · exact longSun_kappa_pos_absurd hα hβ hκ_pos hcf ha1 hb1 hc1 hab hac hbc
            hw_pos_a hw_pos_c hw_ab_lt hw_bc_lt hw_sum hq1_abc hS1 hSout

private lemma eq_dist_of_equilateral {E : Type*} [NormedAddCommGroup E]
    {x : Fin 4 → E} (h02_03 : ‖x 0 - x 2‖ = ‖x 0 - x 3‖)
    (h02_23 : ‖x 0 - x 2‖ = ‖x 2 - x 3‖) {u v : Fin 4}
    (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v) : ‖x u - x v‖ = ‖x 0 - x 2‖ := by
  fin_cases u <;> fin_cases v
  all_goals first | exact absurd rfl hu | exact absurd rfl hv | exact absurd rfl huv | rfl |
    exact h02_03.symm | exact h02_23.symm |
    (rw [norm_sub_rev]; first | rfl | exact h02_03.symm | exact h02_23.symm)

private lemma eq_dist_center_of_equilateral {E : Type*} [NormedAddCommGroup E]
    {x : Fin 4 → E} (h10_12 : ‖x 1 - x 0‖ = ‖x 1 - x 2‖)
    (h10_13 : ‖x 1 - x 0‖ = ‖x 1 - x 3‖) {u : Fin 4} (hu : u ≠ 1) :
    ‖x 1 - x u‖ = ‖x 1 - x 0‖ := by
  fin_cases u; all_goals first | exact absurd rfl hu | rfl | exact h10_12.symm | exact h10_13.symm

/-- Permutation-generalized version of `PaperLib.Dynamics.NBodyGeometry.longSun_concave_symmetry`:
if body
`i : Fin 4` has mass `α`, the remaining three bodies all have mass `β`, `IsCentralConfig m q`,
and `IsConcaveFourBodyAt q i`, then `q` exhibits the equilateral or isosceles reflection symmetry
fixing `q i` and permuting the remaining three bodies. -/
theorem longSun_concave_symmetry_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : Fin 4 → ℝ} {i : Fin 4}
    (hmi : m i = α) (hmj : ∀ j ≠ i, m j = β)
    {q : Fin 4 → E} (hcc : IsCentralConfig m q) (hconc : IsConcaveFourBodyAt q i) :
    (∀ a b c : Fin 4, a ≠ i → b ≠ i → c ≠ i → a ≠ b → a ≠ c → b ≠ c →
      ‖q a - q b‖ = ‖q a - q c‖ ∧ ‖q a - q b‖ = ‖q b - q c‖ ∧
      q i = (1 / 3 : ℝ) • (q a + q b + q c) ∧
      ‖q i - q a‖ = ‖q i - q b‖ ∧ ‖q i - q a‖ = ‖q i - q c‖) ∨
    (∃ a b c : Fin 4, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ‖q a - q c‖ = ‖q b - q c‖ ∧ ‖q i - q a‖ = ‖q i - q b‖ ∧
      q i ∈ openSegment ℝ (q c) ((1 / 2 : ℝ) • (q a + q b)) ∧
      ∃ R : E ≃ₗᵢ[ℝ] E, R (q i - q c) = q i - q c ∧
        R (q a - q c) = q b - q c ∧ R (q b - q c) = q a - q c ∧ Function.Involutive R) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 i; have hσ1 : σ 1 = i := Equiv.swap_apply_left 1 i
  have hm_eq : ∀ j : Fin 4, j ≠ 1 → (m ∘ σ) j = β := fun j hj ↦
    hmj (σ j) (fun h ↦ hj (σ.injective (h.trans hσ1.symm)))
  rcases longSun_concave_symmetry hα hβ (by simpa [σ, hσ1] using hmi)
    (hm_eq 0 (by decide)) (hm_eq 2 (by decide)) (hm_eq 3 (by decide))
    ((isCentralConfig_comp_equiv_iff σ).mpr hcc)
    ((isConcaveFourBodyAt_comp_equiv_iff σ q 1).mpr (hσ1 ▸ hconc)) with
    ⟨h02_03, h02_23, hcent, h10_12, h10_13⟩ |
    ⟨a, b, c, ha1, hb1, hc1, hab, hac, hbc, h1, h2, h3, R, hR⟩
  · left; intro a b c hai hbi hci hab hac hbc
    let a' := σ.symm a; let b' := σ.symm b; let c' := σ.symm c
    have ha'1 : a' ≠ 1 := fun h ↦ hai (by simpa [a', hσ1] using congrArg σ h)
    have hb'1 : b' ≠ 1 := fun h ↦ hbi (by simpa [b', hσ1] using congrArg σ h)
    have hc'1 : c' ≠ 1 := fun h ↦ hci (by simpa [c', hσ1] using congrArg σ h)
    have hsum : q a + q b + q c = (q ∘ σ) 0 + (q ∘ σ) 2 + (q ∘ σ) 3 := by
      have hs := fin_four_triple_sum (q ∘ σ) a' b' c' ha'1 hb'1 hc'1
        (σ.symm.injective.ne hab) (σ.symm.injective.ne hac) (σ.symm.injective.ne hbc)
      have hs0 := fin_four_triple_sum (q ∘ σ) 0 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      dsimp only [Function.comp_apply] at hs hs0
      simp only [Equiv.apply_symm_apply, a', b', c'] at hs
      change q a + q b + q c = q (σ 0) + q (σ 2) + q (σ 3); rw [← hs, hs0]
    refine ⟨?_, ?_, by rw [← hσ1, show q (σ 1) = (q ∘ σ) 1 from rfl, hcent, hsum], ?_, ?_⟩
    · simpa [a', b', c'] using
        (eq_dist_of_equilateral h02_03 h02_23 ha'1 hb'1 (σ.symm.injective.ne hab)).trans
          (eq_dist_of_equilateral h02_03 h02_23 ha'1 hc'1 (σ.symm.injective.ne hac)).symm
    · simpa [a', b', c'] using
        (eq_dist_of_equilateral h02_03 h02_23 ha'1 hb'1 (σ.symm.injective.ne hab)).trans
          (eq_dist_of_equilateral h02_03 h02_23 hb'1 hc'1 (σ.symm.injective.ne hbc)).symm
    · simpa [a', b', hσ1] using (eq_dist_center_of_equilateral h10_12 h10_13 ha'1).trans
        (eq_dist_center_of_equilateral h10_12 h10_13 hb'1).symm
    · simpa [a', c', hσ1] using (eq_dist_center_of_equilateral h10_12 h10_13 ha'1).trans
        (eq_dist_center_of_equilateral h10_12 h10_13 hc'1).symm
  · right
    refine ⟨σ a, σ b, σ c, fun h ↦ ha1 (σ.injective (h.trans hσ1.symm)),
      fun h ↦ hb1 (σ.injective (h.trans hσ1.symm)),
      fun h ↦ hc1 (σ.injective (h.trans hσ1.symm)),
      σ.injective.ne hab, σ.injective.ne hac, σ.injective.ne hbc, h1,
      by simpa [hσ1] using h2, by simpa [hσ1] using h3, R, by simpa [hσ1] using hR⟩

/-- Convex-hull corollary of `PaperLib.Dynamics.NBodyGeometry.longSun_concave_symmetry`: assuming
only
non-collinearity `¬ Collinear ℝ (Set.range q)` and `q 1 ∈ convexHull ℝ {q 0, q 2, q 3}` for a
positive-mass central configuration with `m = ![β, α, β, β]`, `q 1` lies strictly inside the
triangle `(q 0, q 2, q 3)` and satisfies the full Long–Sun symmetry conclusion. -/
theorem longSun_concave_symmetry_of_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : Fin 4 → ℝ}
    (hm1 : m 1 = α) (hm0 : m 0 = β) (hm2 : m 2 = β) (hm3 : m 3 = β)
    {q : Fin 4 → E} (hcc : IsCentralConfig m q) (hnc : ¬ Collinear ℝ (Set.range q))
    (hmem : q 1 ∈ convexHull ℝ ({q 0, q 2, q 3} : Set E)) :
    (‖q 0 - q 2‖ = ‖q 0 - q 3‖ ∧ ‖q 0 - q 2‖ = ‖q 2 - q 3‖ ∧
      q 1 = (1 / 3 : ℝ) • (q 0 + q 2 + q 3) ∧
      ‖q 1 - q 0‖ = ‖q 1 - q 2‖ ∧ ‖q 1 - q 0‖ = ‖q 1 - q 3‖) ∨
    (∃ a b c : Fin 4, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ‖q a - q c‖ = ‖q b - q c‖ ∧ ‖q 1 - q a‖ = ‖q 1 - q b‖ ∧
      q 1 ∈ openSegment ℝ (q c) ((1 / 2 : ℝ) • (q a + q b)) ∧
      ∃ R : E ≃ₗᵢ[ℝ] E, R (q 1 - q c) = q 1 - q c ∧
        R (q a - q c) = q b - q c ∧ R (q b - q c) = q a - q c ∧ Function.Involutive R) := by
  have hm_pos : ∀ k : Fin 4, 0 < m k := fun k ↦ match k with
    | 0 => hm0 ▸ hβ | 1 => hm1 ▸ hα | 2 => hm2 ▸ hβ | 3 => hm3 ▸ hβ
  have himg : q '' (Set.univ \ {(1 : Fin 4)}) = {q 0, q 2, q 3} := by
    ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Set.mem_insert_iff]
    exact ⟨fun ⟨j, hj, h⟩ ↦ by subst h; fin_cases j <;> simp at hj ⊢,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩⟩
  exact longSun_concave_symmetry hα hβ hm1 hm0 hm2 hm3 hcc
    (isConcaveFourBodyAt_of_isCentralConfig_not_collinear_mem_convexHull hm_pos hcc hnc
      (by simpa [himg] using hmem))

end LongSunSymmetry

/-! ### Positive, negative, and equilateral central-configuration witnesses -/

section ConcaveWitnesses

/-- Positive witness for `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`: in any real
vector
space of dimension at least `2`, there exists a concave four-body configuration. -/
theorem exists_isConcaveFourBodyConfig {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ q : Fin 4 → E, IsConcaveFourBodyAt q 1 ∧ IsConcaveFourBodyConfig q := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  let B := Module.finBasis ℝ E; let e₀ : E := B ⟨0, by omega⟩; let e₁ : E := B ⟨1, by omega⟩
  let q : Fin 4 → E := ![0, (1 / 4 : ℝ) • e₀ + (1 / 4 : ℝ) • e₁, e₀, e₁]
  have hli : LinearIndependent ℝ ![e₀, e₁] := by
    let idx : Fin 2 → Fin (Module.finrank ℝ E) := fun k ↦ ⟨k.val, by omega⟩
    have hcomp : B ∘ idx = ![e₀, e₁] := by ext k; fin_cases k <;> rfl
    rw [← hcomp]
    exact B.linearIndependent.comp idx fun a b h ↦ Fin.ext (by simpa [idx] using congrArg Fin.val h)
  have haff : AffineIndependent ℝ (q ∘ (1 : Fin 4).succAbove) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (q ∘ (1 : Fin 4).succAbove) 0]
    let e' : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
      Equiv.ofBijective ![⟨1, by decide⟩, ⟨2, by decide⟩] (by decide)
    have hcomp : (fun x : {x : Fin 3 // x ≠ 0} ↦
        (q ∘ (1 : Fin 4).succAbove) x.val -ᵥ (q ∘ (1 : Fin 4).succAbove) 0) ∘ e' = ![e₀, e₁] := by
      ext k; fin_cases k
      · change q ((1 : Fin 4).succAbove 1) -ᵥ q ((1 : Fin 4).succAbove 0) = e₀
        rw [show (1 : Fin 4).succAbove 1 = 2 by decide]; simp [q, vsub_eq_sub]
      · change q ((1 : Fin 4).succAbove 2) -ᵥ q ((1 : Fin 4).succAbove 0) = e₁
        rw [show (1 : Fin 4).succAbove 2 = 3 by decide]; simp [q, vsub_eq_sub]
    rw [← linearIndependent_equiv e', hcomp]; exact hli
  have hconc : IsConcaveFourBodyAt q 1 := by
    let w : Fin 4 → ℝ := fun j ↦ match j with | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 4 | 3 => 1 / 4
    refine isConcaveFourBodyAt_iff_weights.mpr ⟨haff, w, rfl, fun j hj ↦ ?_,
      by rw [Fin.sum_univ_four]; dsimp [w]; norm_num, ?_⟩
    · fin_cases j <;> first | exact absurd rfl hj | (dsimp [w]; norm_num)
    · rw [Fin.sum_univ_four]; dsimp [w, q]; module
  exact ⟨q, hconc, hconc.isConcaveFourBodyConfig⟩

/-- Negative witness for `PaperLib.Dynamics.NBodyGeometry.IsConcaveFourBodyConfig`: in any
nontrivial real
vector space, there exists a collision-free four-body configuration that is not concave. -/
theorem exists_not_isConcaveFourBodyConfig {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ q : Fin 4 → E, IsCollisionFree q ∧ ¬ IsConcaveFourBodyConfig q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let q : Fin 4 → E := fun i ↦ (i : ℝ) • v
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun a b hab heq ↦
    hab (Fin.ext (Nat.cast_injective (smul_left_injective ℝ hv heq)))
  have hcol : Collinear ℝ (Set.range q) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨0, v, fun _ ⟨i, hi⟩ ↦ ⟨(i : ℝ), by simpa [q, vadd_eq_add] using hi.symm⟩⟩
  exact ⟨q, hcf, fun hconc ↦ hconc.not_collinear hcol⟩

/-- Negative planar witness separating strict convexity from concavity: in
`EuclideanSpace ℝ (Fin 2)` there exists a positive-mass Dziobek central configuration that is
strictly convex and hence not concave. -/
theorem exists_isStrictlyConvex_not_isConcaveFourBodyConfig :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < m i) ∧ IsDziobekCentralConfig m q ∧ IsStrictlyConvexConfig q ∧
      ¬ IsConcaveFourBodyConfig q := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]]
  have hord : IsSequentiallyOrderedConvexQuad q := by
    rw [isSequentiallyOrderedConvexQuad_iff]; refine ⟨?_, ⟨0, ?_, ?_⟩⟩
    · intro hcol
      obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range q)).mp hcol
      choose r hr using fun i : Fin 4 ↦ hv (q i) ⟨i, rfl⟩
      have h02 : (r 0 - r 2) • v = q 0 - q 2 := by
        rw [sub_smul, ← add_sub_add_right_eq_sub _ _ p₀]
        simpa [vadd_eq_add] using congrArg₂ (· - ·) (hr 0).symm (hr 2).symm
      have h13 : (r 1 - r 3) • v = q 1 - q 3 := by
        rw [sub_smul, ← add_sub_add_right_eq_sub _ _ p₀]
        simpa [vadd_eq_add] using congrArg₂ (· - ·) (hr 1).symm (hr 3).symm
      have hv1 : (r 0 - r 2) * v 1 = 0 := by
        simpa [q] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h02
      have hv0 : (r 0 - r 2) * v 0 = 1 + 1 := by
        simpa [q] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h02
      have h13_1 : (r 1 - r 3) * v 1 = 1 + 1 := by
        simpa [q] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h13
      rcases mul_eq_zero.mp hv1 with h | h
      · rw [h, zero_mul] at hv0; norm_num at hv0
      · rw [h, mul_zero] at h13_1; norm_num at h13_1
    · rw [openSegment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext j; fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, q]; norm_num)
    · rw [openSegment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext j; fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, q]; norm_num)
  have hsc := hord.isStrictlyConvexConfig; let m : Fin 4 → ℝ := fun _ ↦ 1
  have hb : barycenter m q = 0 := by
    rw [barycenter_def, Fin.sum_univ_four]; ext j; fin_cases j <;> simp [m, q]
  have hnorm : ∀ i j : Fin 4, i ≠ j →
      ‖q i - q j‖ = if (i.val + j.val) % 2 = 0 then 2 else Real.sqrt 2 := fun i j hij ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by split_ifs <;> positivity), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (simp [q]; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hs2n : Real.sqrt 2 ≠ 0 := by positivity
  have hinv2 : (1 : ℝ) / Real.sqrt 2 ^ 3 = (Real.sqrt 2)⁻¹ / 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]; field_simp [hs2n]
  have hinv3 : ∀ i j : Fin 4, m j / ‖q i - q j‖ ^ 3 =
      if i = j then 0 else if (i.val + j.val) % 2 = 0 then 1 / 8 else (Real.sqrt 2)⁻¹ / 2 := by
    intro i j; by_cases hij : i = j
    · subst hij; simp
    · dsimp [m]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, hnorm i j hij]
      split_ifs <;> [norm_num; exact hinv2]
  have hcc : IsCentralConfig m q := isCentralConfig_iff.mpr ⟨1 / 4 + (Real.sqrt 2)⁻¹,
    isCentralConfigWith_iff.mpr ⟨hsc.isCollisionFree, fun k ↦ by
      rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four, hb, sub_zero]
      simp_rw [hinv3 k]
      fin_cases k <;> (ext j; fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ,
          Nat.reduceMod, Nat.reduceAdd, Nat.mod_self, one_ne_zero, zero_ne_one, one_div,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, q];
         ring))⟩⟩
  exact ⟨m, q, fun _ ↦ zero_lt_one,
    (isDziobekCentralConfig_fin_four_euclideanSpace_iff (by simp [totalMass_def, m])).mpr
      ⟨hcc, hord.not_collinear⟩, hsc, fun hconc ↦ hconc.not_isStrictlyConvexConfig hsc⟩

/-- Equilateral central configuration witness for
`PaperLib.Dynamics.NBodyGeometry.longSun_concave_symmetry`:
for every real inner-product space of dimension at least `2` and all positive masses `α, β > 0`,
placing `q 0, q 2, q 3` at the vertices of a unit equilateral triangle and `q 1` at its centroid
yields a positive-mass concave four-body central configuration for `m = ![β, α, β, β]`. -/
theorem exists_equilateral_concave_centralConfig {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ q : Fin 4 → E,
      (∀ i : Fin 4, 0 < (![β, α, β, β] : Fin 4 → ℝ) i) ∧
      IsCentralConfig ![β, α, β, β] q ∧ IsConcaveFourBodyAt q 1 ∧
      ‖q 0 - q 2‖ = ‖q 0 - q 3‖ ∧ ‖q 0 - q 2‖ = ‖q 2 - q 3‖ ∧
      q 1 = (1 / 3 : ℝ) • (q 0 + q 2 + q 3) := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  let b := stdOrthonormalBasis ℝ E; let e₀ : E := b ⟨0, by omega⟩; let e₁ : E := b ⟨1, by omega⟩
  have he0 : ‖e₀‖ = 1 := b.orthonormal.1 _; have he1 : ‖e₁‖ = 1 := b.orthonormal.1 _
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff])
  have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  let q0 : E := e₀; let q2 : E := -(1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁
  let q3 : E := -(1 / 2 : ℝ) • e₀ - (Real.sqrt 3 / 2) • e₁
  let q : Fin 4 → E := ![q0, 0, q2, q3]; let m : Fin 4 → ℝ := ![β, α, β, β]
  have hsum023 : q0 + q2 + q3 = 0 := by dsimp [q0, q2, q3]; module
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have haff : AffineIndependent ℝ (q ∘ (1 : Fin 4).succAbove) := by
    rw [affineIndependent_iff]; intro s w hwsum hwq k hk
    let c : Fin 3 → ℝ := fun j ↦ if j ∈ s then w j else 0
    have hc_sum : c 0 + c 1 + c 2 = 0 := by
      rw [← Fin.sum_univ_three]; dsimp [c]
      simpa only [Finset.sum_ite_mem, Finset.univ_inter] using hwsum
    have hc_q : c 0 • q0 + c 1 • q2 + c 2 • q3 = 0 := by
      have h : ∑ j : Fin 3, c j • q ((1 : Fin 4).succAbove j) = 0 := by
        dsimp [c]; simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]; exact hwq
      rwa [Fin.sum_univ_three, show (1 : Fin 4).succAbove 0 = 0 by decide,
        show (1 : Fin 4).succAbove 1 = 2 by decide,
        show (1 : Fin 4).succAbove 2 = 3 by decide] at h
    have hexp : (c 0 - (1 / 2 : ℝ) * (c 1 + c 2)) • e₀ +
        (Real.sqrt 3 / 2 * (c 1 - c 2)) • e₁ = 0 := by rw [← hc_q]; dsimp [q0, q2, q3]; module
    have hi0 := congrArg (⟪·, e₀⟫_ℝ) hexp; have hi1 := congrArg (⟪·, e₁⟫_ℝ) hexp
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he00, he10, inner_zero_left,
      mul_one, mul_zero, add_zero] at hi0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he01, he11, inner_zero_left,
      mul_zero, mul_one, zero_add] at hi1
    have hc12 : c 1 = c 2 := by
      have := (mul_eq_zero.mp hi1).resolve_left (div_ne_zero hs3_ne two_ne_zero); linarith
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hck : c k = 0 := by fin_cases k <;> assumption
    simpa [c, hk] using hck
  have hconc : IsConcaveFourBodyAt q 1 := by
    refine isConcaveFourBodyAt_iff_weights.mpr ⟨haff, ![1 / 3, 0, 1 / 3, 1 / 3], rfl,
      fun j hj ↦ ?_, by rw [Fin.sum_univ_four]; norm_num, ?_⟩
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · rw [Fin.sum_univ_four]; dsimp [q]
      calc (1 / 3 : ℝ) • q0 + (0 : ℝ) • (0 : E) + (1 / 3 : ℝ) • q2 + (1 / 3 : ℝ) • q3
          = (1 / 3 : ℝ) • (q0 + q2 + q3) := by module
        _ = 0 := by rw [hsum023, smul_zero]
  have hnorm_eq : ∀ x y r : ℝ, 0 ≤ r → x ^ 2 + y ^ 2 = r ^ 2 → ‖x • e₀ + y • e₁‖ = r :=
    fun x y r hr hxy ↦ (sq_eq_sq₀ (norm_nonneg _) hr).mp (by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, he01,
        mul_zero, mul_zero, mul_zero, add_zero, hxy])
  have hq0_norm : ‖q0‖ = 1 := he0
  have hq2_norm : ‖q2‖ = 1 :=
    hnorm_eq (-(1 / 2)) (Real.sqrt 3 / 2) 1 zero_le_one (by linarith [hs3_sq])
  have hq3_norm : ‖q3‖ = 1 := by
    rw [show q3 = -(1 / 2 : ℝ) • e₀ + (-(Real.sqrt 3 / 2)) • e₁ by dsimp [q3]; module]
    exact hnorm_eq (-(1 / 2)) (-(Real.sqrt 3 / 2)) 1 zero_le_one (by linarith [hs3_sq])
  have h02_norm : ‖q0 - q2‖ = Real.sqrt 3 := by
    rw [show q0 - q2 = (3 / 2 : ℝ) • e₀ + (-(Real.sqrt 3 / 2)) • e₁ by dsimp [q0, q2]; module]
    exact hnorm_eq (3 / 2) (-(Real.sqrt 3 / 2)) (Real.sqrt 3) (by positivity) (by linarith [hs3_sq])
  have h03_norm : ‖q0 - q3‖ = Real.sqrt 3 := by
    rw [show q0 - q3 = (3 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁ by dsimp [q0, q3]; module]
    exact hnorm_eq (3 / 2) (Real.sqrt 3 / 2) (Real.sqrt 3) (by positivity) (by linarith [hs3_sq])
  have h23_norm : ‖q2 - q3‖ = Real.sqrt 3 := by
    rw [show q2 - q3 = (0 : ℝ) • e₀ + (Real.sqrt 3) • e₁ by dsimp [q2, q3]; module]
    exact hnorm_eq 0 (Real.sqrt 3) (Real.sqrt 3) (by positivity) (by linarith [hs3_sq])
  have hb : barycenter m q = 0 := by
    rw [barycenter_def, Fin.sum_univ_four]
    have hsm : m 0 • q 0 + m 1 • q 1 + m 2 • q 2 + m 3 • q 3 = 0 := by
      dsimp [m, q]; calc β • q0 + α • (0 : E) + β • q2 + β • q3 = β • (q0 + q2 + q3) := by module
        _ = 0 := by rw [hsum023, smul_zero]
    rw [hsm, smul_zero]
  let lam : ℝ := α + β / Real.sqrt 3
  have hs3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3_sq]
  have htri : ∀ x y z : E, ‖x‖ = 1 → ‖x - y‖ = Real.sqrt 3 → ‖x - z‖ = Real.sqrt 3 →
      x + y + z = 0 →
      (α / ‖x - 0‖ ^ 3) • (0 - x) + (β / ‖x - y‖ ^ 3) • (y - x) +
        (β / ‖x - z‖ ^ 3) • (z - x) + lam • x = 0 := fun x y z hx hxy hxz hxyz ↦ by
    rw [sub_zero, hx, hxy, hxz]
    have hyz : (y - x) + (z - x) = (-3 : ℝ) • x := by linear_combination (norm := module) hxyz
    calc (α / (1 : ℝ) ^ 3) • (0 - x) + (β / Real.sqrt 3 ^ 3) • (y - x) +
          (β / Real.sqrt 3 ^ 3) • (z - x) + lam • x
        = (-α) • x + (β / (3 * Real.sqrt 3)) • ((y - x) + (z - x)) +
            (α + β / Real.sqrt 3) • x := by rw [hs3_cube]; module
      _ = (β / Real.sqrt 3 - β * 3 / (3 * Real.sqrt 3)) • x := by rw [hyz, smul_smul]; module
      _ = 0 := by rw [show β / Real.sqrt 3 - β * 3 / (3 * Real.sqrt 3) = 0 by
            field_simp [hs3_ne]; ring, zero_smul]
  have hcc : IsCentralConfig m q := isCentralConfig_iff.mpr ⟨lam, isCentralConfigWith_iff.mpr
    ⟨hconc.isCollisionFree, fun k ↦ by
      rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four, hb, sub_zero]
      match k with
      | 0 =>
        dsimp [m, q]
        simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), div_zero, zero_smul, zero_add]
        exact htri q0 q2 q3 hq0_norm h02_norm h03_norm hsum023
      | 1 =>
        dsimp [m, q]
        simp only [zero_sub, norm_neg, hq0_norm, hq2_norm, hq3_norm, one_pow, div_one, sub_self,
          norm_zero, zero_pow (by decide : 3 ≠ 0), div_zero, smul_zero, add_zero, sub_zero]
        linear_combination (norm := module) β • hsum023
      | 2 =>
        dsimp [m, q]
        simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), div_zero, zero_smul, add_zero]
        linear_combination (norm := module) htri q2 q0 q3 hq2_norm
          ((norm_sub_rev q2 q0).trans h02_norm) h23_norm
          (by linear_combination (norm := module) hsum023)
      | 3 =>
        dsimp [m, q]
        simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), div_zero, zero_smul, add_zero]
        linear_combination (norm := module) htri q3 q0 q2 hq3_norm
          ((norm_sub_rev q3 q0).trans h03_norm) ((norm_sub_rev q3 q2).trans h23_norm)
          (by linear_combination (norm := module) hsum023)⟩⟩
  exact ⟨q, fun i ↦ by fin_cases i <;> assumption, hcc, hconc, h02_norm.trans h03_norm.symm,
    h02_norm.trans h23_norm.symm, by dsimp [q]; rw [hsum023, smul_zero]⟩

end ConcaveWitnesses

end PaperLib.Dynamics.NBodyGeometry
