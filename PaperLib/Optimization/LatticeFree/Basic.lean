module

public import PaperLib.Optimization.IntegerProgramming.CutGenerating.Basic
public import PaperLib.Optimization.LatticeFree.Polyhedron

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Lattice-Free Convex Sets, Lovász Characterization, and Lineality Rationality

Foundational theory of $S$-free convex sets and maximal $S$-free convex sets on real topological
vector spaces and finite-dimensional coordinate spaces `Fin n → ℝ`:

1. **Core predicates and invariance**: `IsLatticeFreeOn`,
   `IsMaximalLatticeFreeConvex`, monotonicity/antitonicity, translation invariance, linear
   equivalence invariance, and closedness of maximal $S$-free convex sets in finite-dimensional
   real normed spaces.
2. **Lovász polyhedral facet characterization** ( part 2):
   `isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points`,
   `isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets`, and
   `exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex`.
3. **Lineality rationality and orthogonal slice polytopality** (
   structural part): `recessionCone_eq_linealitySubmodule_of_maximalLatticeFree`,
   `span_int_inter_linealitySubmodule`, `span_rational_inter_linealitySubmodule`,
   `exists_rational_basis_linealitySubmodule`,
   `isBounded_orthogonalSlice_of_maximalLatticeFree`, and
   `isPolytope_orthogonalSlice_of_maximalLatticeFree`.
4. **Bounded lattice perturbation stability**:
   `exists_pos_perturbed_halfspaceInter_inter_affineLattice_subset`.
5. **Nontrivial separation witnesses on `Fin 2 → ℝ`**.

## Main declarations

- `Optimization.LatticeFree.IsLatticeFreeOn`,
  `Optimization.LatticeFree.IsMaximalLatticeFreeConvex`,
  `Optimization.LatticeFree.IsMaximalLatticeFreeConvex.isClosed`
- `Optimization.LatticeFree.isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points`,
  `Optimization.LatticeFree.isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets`,
  `Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex`
- `Optimization.LatticeFree.recessionCone_eq_linealitySubmodule_of_maximalLatticeFree`,
  `Optimization.LatticeFree.span_int_inter_linealitySubmodule`,
  `Optimization.LatticeFree.span_rational_inter_linealitySubmodule`,
  `Optimization.LatticeFree.exists_rational_basis_linealitySubmodule`,
  `Optimization.LatticeFree.isBounded_orthogonalSlice_of_maximalLatticeFree`,
  `Optimization.LatticeFree.isPolytope_orthogonalSlice_of_maximalLatticeFree`
- `Optimization.LatticeFree.exists_pos_perturbed_halfspaceInter_inter_affineLattice_subset`
-/

@[expose] public section

open Set Filter Topology PaperLib.Optimization.CutGenerating
open scoped Pointwise Matrix

namespace Optimization.LatticeFree

/-! ### 1. Core definitions and invariance -/

section LatticeFree

variable {E : Type*} [TopologicalSpace E]

/-- A subset `K` of a topological space is **`S`-free** (lattice-free on `S`) if its topological
interior is disjoint from `S`. -/
def IsLatticeFreeOn (S K : Set E) : Prop :=
  Disjoint (interior K) S

lemma isLatticeFreeOn_def (S K : Set E) :
    IsLatticeFreeOn S K = Disjoint (interior K) S := rfl

@[simp, grind =]
lemma isLatticeFreeOn_iff {S K : Set E} :
    IsLatticeFreeOn S K ↔ Disjoint (interior K) S := Iff.rfl

/-- Any subset of an `S`-free set is `S`-free. -/
theorem IsLatticeFreeOn.mono_set {S K₁ K₂ : Set E} (h : IsLatticeFreeOn S K₂) (hK : K₁ ⊆ K₂) :
    IsLatticeFreeOn S K₁ :=
  h.mono_left (interior_mono hK)

/-- Shrinking the forbidden set `S` preserves `IsLatticeFreeOn`. -/
theorem IsLatticeFreeOn.anti_left {S₁ S₂ K : Set E} (h : IsLatticeFreeOn S₂ K) (hS : S₁ ⊆ S₂) :
    IsLatticeFreeOn S₁ K :=
  h.mono_right hS

end LatticeFree

section LatticeFreeAdd

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]

/-- Translating both `S` and `K` by `v` preserves `IsLatticeFreeOn`. -/
theorem IsLatticeFreeOn.vadd {S K : Set E} (h : IsLatticeFreeOn S K) (v : E) :
    IsLatticeFreeOn (v +ᵥ S) (v +ᵥ K) := by
  have hhomeo : Homeomorph.addLeft v '' interior K = interior (Homeomorph.addLeft v '' K) :=
    (Homeomorph.addLeft v).image_interior K
  change Disjoint (interior (Homeomorph.addLeft v '' K)) (Homeomorph.addLeft v '' S)
  rw [← hhomeo]
  exact Set.disjoint_image_of_injective (Homeomorph.addLeft v).injective h

/-- Translation invariance of `IsLatticeFreeOn` in equivalence form. -/
theorem isLatticeFreeOn_vadd_iff {S K : Set E} (v : E) :
    IsLatticeFreeOn (v +ᵥ S) (v +ᵥ K) ↔ IsLatticeFreeOn S K :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

end LatticeFreeAdd

section Core

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Continuous linear equivalences preserve `IsLatticeFreeOn`. -/
theorem IsLatticeFreeOn.image_continuousLinearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {S K : Set E} (h : IsLatticeFreeOn S K) (e : E ≃L[ℝ] F) :
    IsLatticeFreeOn (e '' S) (e '' K) := by
  have hhomeo : e '' interior K = interior (e '' K) := e.toHomeomorph.image_interior K
  rw [isLatticeFreeOn_iff, ← hhomeo]
  exact Set.disjoint_image_of_injective e.injective h

/-- Equivalence-form invariance of `IsLatticeFreeOn` under continuous linear equivalences. -/
theorem isLatticeFreeOn_image_continuousLinearEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {S K : Set E} (e : E ≃L[ℝ] F) :
    IsLatticeFreeOn (e '' S) (e '' K) ↔ IsLatticeFreeOn S K :=
  ⟨fun h ↦ by
    simpa [Set.image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

/-- A subset `K` is a **maximal `S`-free convex set** if it is convex, `S`-free, and inclusion-wise
maximal among convex `S`-free subsets of `E`. -/
def IsMaximalLatticeFreeConvex (S K : Set E) : Prop :=
  Convex ℝ K ∧ IsLatticeFreeOn S K ∧
    ∀ K' : Set E, Convex ℝ K' → IsLatticeFreeOn S K' → K ⊆ K' → K' = K

lemma isMaximalLatticeFreeConvex_def (S K : Set E) :
    IsMaximalLatticeFreeConvex S K =
      (Convex ℝ K ∧ IsLatticeFreeOn S K ∧
        ∀ K' : Set E, Convex ℝ K' → IsLatticeFreeOn S K' → K ⊆ K' → K' = K) := rfl

@[simp, grind =]
lemma isMaximalLatticeFreeConvex_iff {S K : Set E} :
    IsMaximalLatticeFreeConvex S K ↔
      Convex ℝ K ∧ IsLatticeFreeOn S K ∧
        ∀ K' : Set E, Convex ℝ K' → IsLatticeFreeOn S K' → K ⊆ K' → K' = K := Iff.rfl

/-- Every maximal `S`-free convex set is convex. -/
theorem IsMaximalLatticeFreeConvex.convex {S K : Set E} (h : IsMaximalLatticeFreeConvex S K) :
    Convex ℝ K := h.1

/-- Every maximal `S`-free convex set is `S`-free. -/
theorem IsMaximalLatticeFreeConvex.isLatticeFreeOn {S K : Set E}
    (h : IsMaximalLatticeFreeConvex S K) : IsLatticeFreeOn S K := h.2.1

/-- Any `S`-free convex superset of a maximal `S`-free convex set equals it. -/
theorem IsMaximalLatticeFreeConvex.eq_of_subset {S K K' : Set E}
    (h : IsMaximalLatticeFreeConvex S K) (hconv : Convex ℝ K') (hlf : IsLatticeFreeOn S K')
    (hsub : K ⊆ K') : K' = K :=
  h.2.2 K' hconv hlf hsub

/-- Translating both `S` and `K` by `v` preserves `IsMaximalLatticeFreeConvex`. -/
theorem IsMaximalLatticeFreeConvex.vadd [ContinuousAdd E] {S K : Set E}
    (h : IsMaximalLatticeFreeConvex S K) (v : E) :
    IsMaximalLatticeFreeConvex (v +ᵥ S) (v +ᵥ K) := by
  refine ⟨h.convex.vadd v, h.isLatticeFreeOn.vadd v, fun K' hconv' hlf' hsub' ↦ ?_⟩
  have hsub : K ⊆ (-v) +ᵥ K' := fun x hx ↦ by
    simpa [vadd_vadd] using Set.vadd_mem_vadd_set (a := -v) (hsub' (Set.vadd_mem_vadd_set hx))
  have hlf : IsLatticeFreeOn S ((-v) +ᵥ K') := by simpa [vadd_vadd] using hlf'.vadd (-v)
  simpa [vadd_vadd] using congrArg (v +ᵥ ·) (h.eq_of_subset (hconv'.vadd (-v)) hlf hsub)

/-- Translation invariance of `IsMaximalLatticeFreeConvex` in equivalence form. -/
theorem isMaximalLatticeFreeConvex_vadd_iff [ContinuousAdd E] {S K : Set E} (v : E) :
    IsMaximalLatticeFreeConvex (v +ᵥ S) (v +ᵥ K) ↔ IsMaximalLatticeFreeConvex S K :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Continuous linear equivalences preserve `IsMaximalLatticeFreeConvex`. -/
theorem IsMaximalLatticeFreeConvex.image_continuousLinearEquiv {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] {S K : Set E} (h : IsMaximalLatticeFreeConvex S K)
    (e : E ≃L[ℝ] F) : IsMaximalLatticeFreeConvex (e '' S) (e '' K) := by
  refine ⟨h.convex.linear_image e.toLinearMap, h.isLatticeFreeOn.image_continuousLinearEquiv e,
    fun K' hconv' hlf' hsub' ↦ ?_⟩
  have hsub : K ⊆ e.symm '' K' := fun x hx ↦ ⟨e x, hsub' ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hlf : IsLatticeFreeOn S (e.symm '' K') := by
    rw [show S = e.symm '' (e '' S) by ext x; simp]
    exact hlf'.image_continuousLinearEquiv e.symm
  have heq := h.eq_of_subset (hconv'.linear_image e.symm.toLinearMap) hlf hsub
  calc K' = e '' (e.symm '' K') := by ext y; simp
    _ = e '' K := congrArg (e '' ·) heq

/-- Equivalence-form invariance of `IsMaximalLatticeFreeConvex` under continuous linear
equivalences. -/
theorem isMaximalLatticeFreeConvex_image_continuousLinearEquiv_iff {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] {S K : Set E} (e : E ≃L[ℝ] F) :
    IsMaximalLatticeFreeConvex (e '' S) (e '' K) ↔ IsMaximalLatticeFreeConvex S K :=
  ⟨fun h ↦ by
    simpa [Set.image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

end Core

section NormedCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On finite-dimensional real normed spaces, any linear equivalence preserves `IsLatticeFreeOn`. -/
theorem IsLatticeFreeOn.image_linearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S K : Set E} (h : IsLatticeFreeOn S K) (e : E ≃ₗ[ℝ] F) :
    IsLatticeFreeOn (e '' S) (e '' K) :=
  h.image_continuousLinearEquiv e.toContinuousLinearEquiv

/-- Equivalence-form invariance of `IsLatticeFreeOn` under linear equivalences in finite
dimension. -/
theorem isLatticeFreeOn_image_linearEquiv_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S K : Set E} (e : E ≃ₗ[ℝ] F) :
    IsLatticeFreeOn (e '' S) (e '' K) ↔ IsLatticeFreeOn S K :=
  isLatticeFreeOn_image_continuousLinearEquiv_iff e.toContinuousLinearEquiv

/-- On finite-dimensional real normed spaces, any linear equivalence preserves
`IsMaximalLatticeFreeConvex`. -/
theorem IsMaximalLatticeFreeConvex.image_linearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S K : Set E} (h : IsMaximalLatticeFreeConvex S K) (e : E ≃ₗ[ℝ] F) :
    IsMaximalLatticeFreeConvex (e '' S) (e '' K) :=
  h.image_continuousLinearEquiv e.toContinuousLinearEquiv

/-- Equivalence-form invariance of `IsMaximalLatticeFreeConvex` under linear equivalences in finite
dimension. -/
theorem isMaximalLatticeFreeConvex_image_linearEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S K : Set E} (e : E ≃ₗ[ℝ] F) :
    IsMaximalLatticeFreeConvex (e '' S) (e '' K) ↔ IsMaximalLatticeFreeConvex S K :=
  isMaximalLatticeFreeConvex_image_continuousLinearEquiv_iff e.toContinuousLinearEquiv

/-- Every maximal `S`-free convex set in a finite-dimensional real normed space is closed. -/
theorem IsMaximalLatticeFreeConvex.isClosed {S K : Set E} (h : IsMaximalLatticeFreeConvex S K) :
    IsClosed K := by
  have hint_eq : interior (closure K) = interior K := by
    rcases (interior K).eq_empty_or_nonempty with hemp | hint
    · have hne_top : affineSpan ℝ K ≠ ⊤ := fun htop ↦ by
        obtain ⟨x, hx⟩ := h.convex.interior_nonempty_iff_affineSpan_eq_top.mpr htop
        rw [hemp] at hx; exact hx
      have hcl_sub : closure K ⊆ (affineSpan ℝ K : Set E) :=
        closure_minimal (subset_affineSpan ℝ K) (affineSpan ℝ K).isClosed_of_finiteDimensional
      have hcl_ne_top : affineSpan ℝ (closure K) ≠ ⊤ := fun htop ↦ hne_top <|
        top_unique (htop ▸ affineSpan_le.mpr hcl_sub)
      have hemp' : interior (closure K) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hcl_ne_top (h.convex.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x, hx⟩)
      rw [hemp', hemp]
    · exact h.convex.interior_closure_eq_interior_of_nonempty_interior hint
  have hlf_cl : IsLatticeFreeOn S (closure K) := by
    rw [isLatticeFreeOn_iff, hint_eq]; exact h.isLatticeFreeOn
  rw [← h.eq_of_subset h.convex.closure hlf_cl subset_closure]; exact isClosed_closure

end NormedCore

/-! ### 2. Sufficiency for irredundant half-space polyhedra -/

section HalfspaceSufficiency

private lemma continuous_dotProduct_fin {n : ℕ} (v : Fin n → ℝ) :
    Continuous fun x : Fin n → ℝ ↦ v ⬝ᵥ x := by
  simp only [dotProduct]; fun_prop

/-- **Lovász sufficiency**: if `K = halfspaceInter a c` is a finite irredundant `S`-free
half-space polyhedron and every facet `halfspaceFacet a c i` contains a point of `S` in its
intrinsic interior, then `K` is a maximal `S`-free convex set. -/
theorem isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points
    {m : Type*} [Finite m] {n : ℕ} {S : Set (Fin n → ℝ)}
    {a : m → Fin n → ℝ} {c : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c)
    (hlf : IsLatticeFreeOn S (halfspaceInter a c))
    (hfac : ∀ i : m, (intrinsicInterior ℝ (halfspaceFacet a c i) ∩ S).Nonempty) :
    IsMaximalLatticeFreeConvex S (halfspaceInter a c) := by
  classical
  let _ := Fintype.ofFinite m
  refine ⟨convex_halfspaceInter a c, hlf, fun K' hconv' hlf' hsub' ↦
    Subset.antisymm (fun y hyK' ↦ ?_) hsub'⟩
  by_contra hyK
  rw [mem_halfspaceInter_iff] at hyK; push Not at hyK
  obtain ⟨i, hi_gt⟩ := hyK
  obtain ⟨s, hs_int, hsS⟩ := hfac i
  obtain ⟨hsi, hsj⟩ := (mem_intrinsicInterior_halfspaceFacet_iff hirr i).mp hs_int
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      ∀ j ∈ Finset.univ.erase i, a j ⬝ᵥ (s - ε • (y - s)) < c j :=
    (Filter.eventually_all_finset (Finset.univ.erase i)).mpr fun j hj ↦
      ((continuous_dotProduct_fin (a j)).comp (continuous_const.sub
        (continuous_id.smul continuous_const))).continuousAt.eventually_lt continuousAt_const
        (by simpa using hsj j (Finset.ne_of_mem_erase hj))
  obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hε0 : 0 < ε := mem_Ioi.mp hε_pos
  let x : Fin n → ℝ := s - ε • (y - s)
  have hx_int : x ∈ interior (halfspaceInter a c) := by
    rw [interior_halfspaceInter_eq hirr.2.1]; intro j
    by_cases hji : j = i
    · subst hji
      have hval : a j ⬝ᵥ x = c j - ε * (a j ⬝ᵥ y - c j) := by
        simp [x, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsi]
      rw [hval]; nlinarith
    · exact hε_lt j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have h1ε : 0 < 1 + ε := by linarith
  have hs_combo : (1 / (1 + ε)) • x + (ε / (1 + ε)) • y = s := by
    ext k; simp only [x, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  have hs_int' : s ∈ interior K' := hs_combo ▸
    hconv'.combo_interior_self_mem_interior (interior_mono hsub' hx_int) hyK'
      (div_pos one_pos h1ε) (div_nonneg hε0.le h1ε.le) (by field_simp)
  exact Set.disjoint_left.mp hlf' hs_int' hsS

end HalfspaceSufficiency

/-! ### 3. Diophantine approximation, recession, projection, and bounded polyhedrality -/

section StructureHelpers

/-- Simultaneous Dirichlet approximation via pigeonhole on `[0, 1)^n`. -/
private lemma exists_nat_mul_sub_intCastVec_norm_lt {n : ℕ} (r : Fin n → ℝ) {T ε : ℝ}
    (hε : 0 < ε) :
    ∃ (q : ℕ) (w : Fin n → ℤ), 1 ≤ q ∧ T ≤ (q : ℝ) ∧ ‖(q : ℝ) • r - intCastVec w‖ < ε := by
  let N : ℕ := ⌈ε⁻¹⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_inv : (N : ℝ)⁻¹ < ε := by
    have hlt : ε⁻¹ < (N : ℝ) := by
      have := Nat.le_ceil ε⁻¹; dsimp only [N]; push_cast; linarith
    simpa using (inv_lt_comm₀ hε hN_pos).mp hlt
  let m : ℕ := ⌈max T 0⌉₊ + 1
  have hm_ge : T ≤ (m : ℝ) := by
    have := Nat.le_ceil (max T 0); have := le_max_left T 0; dsimp only [m]; push_cast; linarith
  let f : Fin (N ^ n + 1) → (Fin n → Fin N) := fun k j ↦
    ⟨⌊(N : ℝ) * Int.fract (((k.val * m : ℕ) : ℝ) * r j)⌋₊,
      (Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _))).mpr
        (by nlinarith [Int.fract_lt_one (((k.val * m : ℕ) : ℝ) * r j)])⟩
  have hcard : Fintype.card (Fin n → Fin N) < Fintype.card (Fin (N ^ n + 1)) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨a, b, hab, hfab⟩ : ∃ (a b : Fin (N ^ n + 1)), a.val < b.val ∧ f a = f b :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h ↦ ⟨k₁, k₂, h, heq⟩)
      (fun h ↦ ⟨k₂, k₁, h, heq.symm⟩)
  let q : ℕ := (b.val - a.val) * m
  have hba : 1 ≤ b.val - a.val := Nat.sub_pos_of_lt hab
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
  refine ⟨q, fun j ↦ ⌊((b.val * m : ℕ) : ℝ) * r j⌋ - ⌊((a.val * m : ℕ) : ℝ) * r j⌋, hq1,
    hm_ge.trans (by exact_mod_cast Nat.le_mul_of_pos_left m hba),
    (pi_norm_lt_iff hε).mpr fun j ↦ ?_⟩
  have hq_cast : (q : ℝ) = ((b.val * m : ℕ) : ℝ) - ((a.val * m : ℕ) : ℝ) := by
    have hsub : (b.val - a.val) * m + a.val * m = b.val * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hab.le]
    have hcast : ((q : ℕ) : ℝ) + ((a.val * m : ℕ) : ℝ) = ((b.val * m : ℕ) : ℝ) := by
        exact_mod_cast hsub
    linarith
  have hcoord : ((q : ℝ) • r - intCastVec fun j ↦
      ⌊((b.val * m : ℕ) : ℝ) * r j⌋ - ⌊((a.val * m : ℕ) : ℝ) * r j⌋) j =
      Int.fract (((b.val * m : ℕ) : ℝ) * r j) - Int.fract (((a.val * m : ℕ) : ℝ) * r j) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply, Int.cast_sub, Int.fract,
      hq_cast]; ring
  rw [Real.norm_eq_abs, hcoord]
  set xa := (N : ℝ) * Int.fract (((a.val * m : ℕ) : ℝ) * r j)
  set xb := (N : ℝ) * Int.fract (((b.val * m : ℕ) : ℝ) * r j)
  have hf_eq : ⌊xa⌋₊ = ⌊xb⌋₊ := by simpa [f, xa, xb] using congrArg Fin.val (congrFun hfab j)
  have hdiff_lt : |xb - xa| < 1 := by
    have ha1 := Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg (((a.val * m : ℕ) : ℝ) * r j)))
    have ha2 := Nat.lt_floor_add_one xa
    have hb1 := Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg (((b.val * m : ℕ) : ℝ) * r j)))
    have hb2 := Nat.lt_floor_add_one xb
    rw [hf_eq] at ha1 ha2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul : |xb - xa| = (N : ℝ) * |Int.fract (((b.val * m : ℕ) : ℝ) * r j) -
      Int.fract (((a.val * m : ℕ) : ℝ) * r j)| := by
    rw [show xb - xa = (N : ℝ) * (Int.fract (((b.val * m : ℕ) : ℝ) * r j) -
      Int.fract (((a.val * m : ℕ) : ℝ) * r j)) by dsimp only [xa, xb]; ring,
      abs_mul, abs_of_pos hN_pos]
  have hlt_inv : |Int.fract (((b.val * m : ℕ) : ℝ) * r j) -
      Int.fract (((a.val * m : ℕ) : ℝ) * r j)| < (N : ℝ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hN_pos]; linarith
  exact hlt_inv.trans hN_inv

/-- Any `y` within `L^∞`-distance `δ / (n + 1)` of `z` lies in the convex hull of
`{z, z + δ • e_j, z - δ • e_j}`. -/
private lemma mem_convex_of_cross_polytope {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {z : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hz : z ∈ K)
    (hpos : ∀ j : Fin n, z + δ • Pi.single j (1 : ℝ) ∈ K)
    (hneg : ∀ j : Fin n, z - δ • Pi.single j (1 : ℝ) ∈ K)
    {y : Fin n → ℝ} (hy : ‖y - z‖ < δ / (n + 1 : ℝ)) : y ∈ K := by
  let w : Fin n → ℝ := fun j ↦ |y j - z j| / δ
  let u : Fin n → Fin n → ℝ := fun j ↦
    if z j ≤ y j then z + δ • Pi.single j (1 : ℝ) else z - δ • Pi.single j (1 : ℝ)
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ div_nonneg (abs_nonneg _) hδ.le
  have hu_mem : ∀ j, u j ∈ K := fun j ↦ by dsimp only [u]; split_ifs; exacts [hpos j, hneg j]
  have hsum_le : ∑ j : Fin n, w j ≤ 1 := by
    calc ∑ j : Fin n, w j ≤ ∑ _j : Fin n, ‖y - z‖ / δ :=
          Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - z) j) hδ.le
      _ = (n : ℝ) * (‖y - z‖ / δ) := by simp [nsmul_eq_mul]
      _ ≤ 1 := by
          have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          have h1 : ‖y - z‖ * (n + 1 : ℝ) ≤ δ := ((lt_div_iff₀ hn1).mp hy).le
          rw [mul_div_assoc', div_le_one hδ]; nlinarith [norm_nonneg (y - z)]
  let W : Option (Fin n) → ℝ := Option.elim' (1 - ∑ j, w j) w
  let P : Option (Fin n) → Fin n → ℝ := Option.elim' z u
  have hW_sum : ∑ i : Option (Fin n), W i = 1 := by simp [Fintype.sum_option, W]
  have hrep : ∑ i : Option (Fin n), W i • P i = y := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option, W, P,
      Option.elim'_none, Option.elim'_some]
    have hterm : ∀ j : Fin n, w j * u j k = w j * z k + if k = j then y j - z j else 0 := fun j ↦ by
      dsimp only [u, w]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        split_ifs with hle
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            abs_of_nonneg (sub_nonneg.mpr hle)]
          field_simp
        · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            abs_of_neg (sub_neg.mpr (not_le.mp hle))]
          field_simp; ring
      · split_ifs <;> simp [Pi.single_eq_of_ne hkj]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq]
    simp; ring
  rw [← hrep]
  refine hK.sum_mem (fun i _ ↦ ?_) hW_sum (fun i _ ↦ ?_)
  · cases i with
    | none => exact sub_nonneg.mpr hsum_le
    | some j => exact hw_nn j
  · cases i with
    | none => exact hz
    | some j => exact hu_mem j

/-- For a maximal `ℤ^n`-free convex set `K`, its recession cone equals its lineality space. -/
private lemma recessionCone_eq_linealitySubmodule_of_maximal_zero {n : ℕ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K) :
    (Set.recessionCone ℝ K : Set (Fin n → ℝ)) = linealitySubmodule K := by
  refine Subset.antisymm ?_ (fun _ hv ↦ hv.1)
  intro r hr
  have hr' : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → x + t • r ∈ K := Set.mem_recessionCone.mp hr
  refine mem_linealitySubmodule_iff.mpr ⟨hr, ?_⟩
  let K' : Set (Fin n → ℝ) := {x | ∃ t : ℝ, 0 ≤ t ∧ x + t • r ∈ K}
  have hK_sub : K ⊆ K' := fun x hx ↦ ⟨0, le_rfl, by simpa using hx⟩
  have hK'_conv : Convex ℝ K' := by
    rintro x₁ ⟨t₁, ht₁, hx₁⟩ x₂ ⟨t₂, ht₂, hx₂⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, by positivity, ?_⟩
    rw [show a • x₁ + b • x₂ + (a * t₁ + b * t₂) • r =
      a • (x₁ + t₁ • r) + b • (x₂ + t₂ • r) by simp only [add_smul, smul_add, smul_smul]; abel]
    exact hmax.convex hx₁ hx₂ ha hb hab
  have hK'_lf : IsLatticeFreeOn (affineLattice (0 : Fin n → ℝ)) K' := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    intro z hz_int hz_lat
    obtain ⟨t₀, _, ht₀_mem⟩ := interior_subset hz_int
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hKeq : K = Set.univ := Set.eq_univ_of_forall fun x ↦
        (Subsingleton.elim x (z + t₀ • r)).symm ▸ ht₀_mem
      exact Set.disjoint_left.mp hmax.isLatticeFreeOn (by rw [hKeq, interior_univ]; trivial) hz_lat
    · obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
      let δ : ℝ := ρ / 2
      have hδ_pos : 0 < δ := half_pos hρ_pos
      have hposK' : ∀ j : Fin n, z + δ • Pi.single j (1 : ℝ) ∈ K' := fun j ↦
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hδ_pos.le, Pi.norm_single, norm_one, mul_one]
          exact half_lt_self hρ_pos))
      have hnegK' : ∀ j : Fin n, z - δ • Pi.single j (1 : ℝ) ∈ K' := fun j ↦
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hδ_pos.le, Pi.norm_single, norm_one, mul_one]
          exact half_lt_self hρ_pos))
      choose tpos _ htpos_mem using hposK'
      choose tneg _ htneg_mem using hnegK'
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      let T : ℝ := max t₀ (max (Finset.univ.sup' hne_fin tpos) (Finset.univ.sup' hne_fin tneg))
      have hshift : ∀ t : ℝ, T ≤ t → Metric.ball (z + t • r) (δ / (n + 1 : ℝ)) ⊆ K :=
        fun t ht y hy ↦ mem_convex_of_cross_polytope hmax.convex (z := z + t • r) hδ_pos
          (by rw [show z + t • r = (z + t₀ • r) + (t - t₀) • r by rw [sub_smul]; abel]
              exact hr' _ ht₀_mem _ (sub_nonneg.mpr ((le_max_left _ _).trans ht)))
          (fun j ↦ by
            rw [show (z + t • r) + δ • Pi.single j (1 : ℝ) =
              (z + δ • Pi.single j (1 : ℝ) + tpos j • r) + (t - tpos j) • r by rw [sub_smul]; abel]
            exact hr' _ (htpos_mem j) _ (sub_nonneg.mpr <|
              (Finset.le_sup' tpos (Finset.mem_univ j)).trans <|
              (le_max_left _ _).trans ((le_max_right _ _).trans ht)))
          (fun j ↦ by
            rw [show (z + t • r) - δ • Pi.single j (1 : ℝ) =
              (z - δ • Pi.single j (1 : ℝ) + tneg j • r) + (t - tneg j) • r by rw [sub_smul]; abel]
            exact hr' _ (htneg_mem j) _ (sub_nonneg.mpr <|
              (Finset.le_sup' tneg (Finset.mem_univ j)).trans <|
              (le_max_right _ _).trans ((le_max_right _ _).trans ht)))
          (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have hε_pos : 0 < δ / (n + 1 : ℝ) := div_pos hδ_pos (by positivity)
      obtain ⟨q, w, _, hqT, hnorm⟩ := exists_nat_mul_sub_intCastVec_norm_lt r (T := T) hε_pos
      have hzw_int : z + intCastVec w ∈ interior K :=
        (interior_maximal (hshift (q : ℝ) hqT) Metric.isOpen_ball) (by
          rw [Metric.mem_ball, dist_eq_norm,
            show z + intCastVec w - (z + (q : ℝ) • r) = -((q : ℝ) • r - intCastVec w) by abel,
            norm_neg]
          exact hnorm)
      obtain ⟨uz, rfl⟩ := mem_affineLattice_iff.mp hz_lat
      exact Set.disjoint_left.mp hmax.isLatticeFreeOn hzw_int
        (mem_affineLattice_iff.mpr ⟨uz + w, by simp⟩)
  have hK'_eq : K' = K := hmax.eq_of_subset hK'_conv hK'_lf hK_sub
  rw [Set.mem_recessionCone]; intro x hx t ht
  exact hK'_eq ▸ ⟨t, ht, by simp [smul_neg, add_assoc, hx]⟩

/-- Every nonempty closed convex subset of `Fin n → ℝ` with trivial recession cone is bounded. -/
private lemma isBounded_of_recessionCone_eq_bot {n : ℕ} {P : Set (Fin n → ℝ)}
    (hconv : Convex ℝ P) (hclosed : IsClosed P) (hne : P.Nonempty)
    (hrec : ∀ v ∈ Set.recessionCone ℝ P, v = 0) : Bornology.IsBounded P := by
  by_contra hunb
  obtain ⟨p₀, hp₀⟩ := hne
  have hex : ∀ k : ℕ, ∃ p ∈ P, (k : ℝ) + 1 ≤ ‖p - p₀‖ := fun k ↦ by
    by_contra hle; push Not at hle
    exact hunb (Metric.isBounded_iff_subset_closedBall (c := p₀).mpr
      ⟨(k : ℝ) + 1, fun p hp ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hle p hp).le⟩)
  choose p hpP hpnorm using hex
  let u : ℕ → Fin n → ℝ := fun k ↦ ‖p k - p₀‖⁻¹ • (p k - p₀)
  have huS : ∀ k, u k ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun k ↦ by
    have hpos : 0 < ‖p k - p₀‖ := by linarith [hpnorm k, Nat.cast_nonneg (α := ℝ) k]
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨v, hvS, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq huS
  have hv_ray : ∀ t : ℝ, 0 ≤ t → p₀ + t • v ∈ P := fun t ht ↦ by
    refine hclosed.mem_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.smul hφ_tend))
      ((eventually_ge_atTop ⌈t⌉₊).mono fun k hk ↦ ?_)
    have hk_le : t ≤ (φ k : ℝ) + 1 := by
      have := Nat.le_ceil t
      have h2 : (⌈t⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h3 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      linarith
    have hpos : 0 < ‖p (φ k) - p₀‖ := by linarith [hpnorm (φ k), Nat.cast_nonneg (α := ℝ) (φ k)]
    let α : ℝ := t / ‖p (φ k) - p₀‖
    dsimp only [Function.comp_apply]
    rw [show p₀ + t • u (φ k) = (1 - α) • p₀ + α • p (φ k) by
      dsimp only [u, α]; rw [smul_smul, div_eq_mul_inv, smul_sub, sub_smul, one_smul]; abel]
    have hα_le : α ≤ 1 := (div_le_one hpos).mpr (hk_le.trans (hpnorm (φ k)))
    exact hconv hp₀ (hpP (φ k)) (sub_nonneg.mpr hα_le) (div_nonneg ht hpos.le) (sub_add_cancel 1 α)
  have hv_rec : v ∈ Set.recessionCone ℝ P := by
    change v ∈ (Set.recessionCone ℝ P : Set (Fin n → ℝ))
    rw [hconv.recessionCone_eq_asymptoticCone hclosed ⟨p₀, hp₀⟩, mem_asymptoticCone_iff]
    refine tendsto_id.atTop_smul_const_tendsto_asymptoticNhds v
      |>.asymptoticNhds_vadd_const p₀ |>.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [vadd_eq_add, add_comm] using hv_ray t ht
  have hnorm1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvS
  rw [hrec v hv_rec, norm_zero] at hnorm1; norm_num at hnorm1

/-- If a closed convex set `Q ⊆ Fin n → ℝ` has `Set.recessionCone ℝ Q ⊆ L` (as sets), then
`Q ∩ (dotOrthogonal L)` is bounded whenever it is nonempty. -/
private lemma isBounded_inter_dotOrthogonal {n : ℕ} {Q : Set (Fin n → ℝ)}
    {L : Submodule ℝ (Fin n → ℝ)} (hconv : Convex ℝ Q) (hclosed : IsClosed Q)
    (hne : (Q ∩ (dotOrthogonal L : Set (Fin n → ℝ))).Nonempty)
    (hrec_sub : (Set.recessionCone ℝ Q : Set (Fin n → ℝ)) ⊆ (L : Set (Fin n → ℝ))) :
    Bornology.IsBounded (Q ∩ (dotOrthogonal L : Set (Fin n → ℝ))) := by
  refine isBounded_of_recessionCone_eq_bot (hconv.inter (dotOrthogonal L).convex)
    (hclosed.inter (dotOrthogonal L).isClosed_of_finiteDimensional) hne fun v hv ↦ ?_
  obtain ⟨p₀, hp₀⟩ := hne
  have hvQ : v ∈ (Set.recessionCone ℝ Q : Set (Fin n → ℝ)) := by
    rw [hconv.recessionCone_eq_asymptoticCone hclosed ⟨p₀, hp₀.1⟩, mem_asymptoticCone_iff]
    refine tendsto_id.atTop_smul_const_tendsto_asymptoticNhds v
      |>.asymptoticNhds_vadd_const p₀ |>.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [vadd_eq_add, add_comm] using (Set.mem_recessionCone.mp hv p₀ hp₀ t ht).1
  have hvW : v ∈ dotOrthogonal L := by
    simpa [one_smul] using
      (dotOrthogonal L).sub_mem (Set.mem_recessionCone.mp hv p₀ hp₀ 1 zero_le_one).2 hp₀.2
  exact Submodule.disjoint_def.mp (isCompl_dotOrthogonal L).disjoint v (hrec_sub hvQ) hvW

/-- Orthogonal projection `(Fin n → ℝ) →L[ℝ] dotOrthogonal L` along `L`. -/
private noncomputable def orthProj {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    (Fin n → ℝ) →L[ℝ] dotOrthogonal L :=
  (Submodule.projectionOnto (dotOrthogonal L) L
    (isCompl_dotOrthogonal L).symm).toContinuousLinearMap

private lemma orthProj_apply_mem_dotOrthogonal {n : ℕ} (L : Submodule ℝ (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ dotOrthogonal L) : (orthProj L x : Fin n → ℝ) = x :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left (isCompl_dotOrthogonal L).symm ⟨x, hx⟩)

private lemma orthProj_apply_mem_self {n : ℕ} (L : Submodule ℝ (Fin n → ℝ))
    {l : Fin n → ℝ} (hl : l ∈ L) : orthProj L l = 0 :=
  Submodule.projectionOnto_apply_right (isCompl_dotOrthogonal L).symm ⟨l, hl⟩

private lemma sub_orthProj_mem {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x - (orthProj L x : Fin n → ℝ) ∈ L := by
  obtain ⟨l, hl, p, hp, hlp⟩ := Submodule.mem_sup.mp
    ((isCompl_dotOrthogonal L).codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  have hpx : (orthProj L x : Fin n → ℝ) = p := by
    rw [← hlp, map_add, orthProj_apply_mem_self L hl, zero_add]
    exact orthProj_apply_mem_dotOrthogonal L hp
  rw [hpx, ← hlp, add_sub_cancel_right]; exact hl

private lemma mem_interior_add_lineality {n : ℕ} {K : Set (Fin n → ℝ)} {x l : Fin n → ℝ}
    (hx : x ∈ interior K) (hl : l ∈ linealitySubmodule K) : x + l ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball (x + l) r ⊆ K := fun y hy ↦ by
    have hyl : y - l ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; simpa [sub_sub, add_comm] using hy))
    simpa [one_smul, sub_add_cancel] using
      mem_linealitySubmodule_iff_forall_add_smul.mp hl (y - l) hyl 1
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)

/-- If `K` is maximal `ℤ^n`-free with nonempty interior and `ℝ · v ⊆ cl(lin(K) + ℤ^n)`, then
`v ∈ lin(K)`. -/
private lemma mem_linealitySubmodule_of_real_line_subset_closure {n : ℕ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K)
    (hint : (interior K).Nonempty) {v : Fin n → ℝ}
    (hv : ∀ t : ℝ, t • v ∈ closure ((linealitySubmodule K : Set (Fin n → ℝ)) +
      affineLattice (0 : Fin n → ℝ))) : v ∈ linealitySubmodule K := by
  let V : Set (Fin n → ℝ) := {x | ∃ t : ℝ, x = t • v}
  let K' : Set (Fin n → ℝ) := K + V
  have hV_conv : Convex ℝ V := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b _ _ _
    exact ⟨a * t₁ + b * t₂, by rw [add_smul, smul_smul, smul_smul]⟩
  have hK'_lf : IsLatticeFreeOn (affineLattice (0 : Fin n → ℝ)) K' := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    intro w hw_int hw_lat
    obtain ⟨x₀, hx₀_int⟩ := hint
    have hcont : Continuous fun s : ℝ ↦ w + s • (w - x₀) := by fun_prop
    have htend : Tendsto (fun s : ℝ ↦ w + s • (w - x₀)) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      simpa [zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨s, hs_pos, hs_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hw_int))).exists
    have hs0 : 0 < s := mem_Ioi.mp hs_pos
    obtain ⟨k', hk'K, _, ⟨t', rfl⟩, hkt'⟩ := Set.mem_add.mp hs_mem
    have h1s : 0 < 1 + s := by linarith
    let y : Fin n → ℝ := (1 / (1 + s)) • k' + (s / (1 + s)) • x₀
    let t : ℝ := t' / (1 + s)
    have hy_int : y ∈ interior K := hmax.convex.combo_self_interior_mem_interior hk'K hx₀_int
      (div_nonneg zero_le_one h1s.le) (div_pos hs0 h1s) (by field_simp)
    have hw_eq : w = y + t • v := by
      ext j; have hj := congrFun hkt' j
      simp only [y, t, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj ⊢
      field_simp; linarith
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hv t) ε hε_pos
    obtain ⟨l, hlL, z, hz_lat, rfl⟩ := Set.mem_add.mp hu_mem
    have hwzl_int : w - z - l ∈ interior K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show w - z - l - y = t • v - (l + z) by rw [hw_eq]; abel]
      simpa [dist_eq_norm] using hu_dist)
    have hwz_int : w - z ∈ interior K := by
      simpa [sub_add_cancel] using mem_interior_add_lineality hwzl_int hlL
    obtain ⟨uw, rfl⟩ := mem_affineLattice_iff.mp hw_lat
    obtain ⟨uz, rfl⟩ := mem_affineLattice_iff.mp hz_lat
    exact Set.disjoint_left.mp hmax.isLatticeFreeOn hwz_int
      (mem_affineLattice_iff.mpr ⟨uw - uz, by simp⟩)
  have hK'_eq : K' = K := hmax.eq_of_subset (hmax.convex.add hV_conv) hK'_lf
    fun x hx ↦ ⟨x, hx, 0, ⟨0, by simp⟩, by simp⟩
  exact mem_linealitySubmodule_iff_forall_add_smul.mpr fun x hx t ↦
    hK'_eq ▸ ⟨x, hx, t • v, ⟨t, rfl⟩, rfl⟩

/-- Discreteness of `orthProj (linealitySubmodule K) '' ℤ^n`. -/
private lemma exists_pos_orthProj_norm_ge_of_maximal_zero {n : ℕ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K)
    (hint : (interior K).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Fin n → ℤ,
      orthProj (linealitySubmodule K) (intCastVec z) ≠ 0 →
        δ ≤ ‖orthProj (linealitySubmodule K) (intCastVec z)‖ := by
  set L := linealitySubmodule K
  by_contra hno; push Not at hno
  choose z hz_ne hz_lt using fun k : ℕ ↦ hno ((k : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
  let p : ℕ → Fin n → ℝ := fun k ↦ (orthProj L (intCastVec (z k)) : Fin n → ℝ)
  have hp_pos : ∀ k, 0 < ‖p k‖ := fun k ↦ norm_pos_iff.mpr fun h0 ↦ hz_ne k (Subtype.ext h0)
  have hp_mem : ∀ k, p k ∈ (L : Set (Fin n → ℝ)) + affineLattice (0 : Fin n → ℝ) := fun k ↦
    ⟨-(intCastVec (z k) - p k), L.neg_mem (sub_orthProj_mem L _), intCastVec (z k),
      mem_affineLattice_iff.mpr ⟨z k, by simp⟩, by dsimp only; rw [neg_sub, sub_add_cancel]⟩
  let u : ℕ → Fin n → ℝ := fun k ↦ ‖p k‖⁻¹ • p k
  have huS : ∀ k, u k ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun k ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (hp_pos k).ne']
  obtain ⟨v, hvS, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq huS
  have hvO : v ∈ dotOrthogonal L :=
    (dotOrthogonal L).isClosed_of_finiteDimensional.mem_of_tendsto hφ_tend
      (Eventually.of_forall fun k ↦
        (dotOrthogonal L).smul_mem _ (orthProj L (intCastVec (z (φ k)))).property)
  have hv_line : ∀ t : ℝ, t • v ∈ closure ((L : Set (Fin n → ℝ)) +
      affineLattice (0 : Fin n → ℝ)) := fun t ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    have hp_tend : Tendsto (fun k ↦ ‖p (φ k)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hz_lt (φ k)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop |>.congr
          fun _ ↦ by simp [one_div])
    have hrad : 0 < ε / (2 * (|t| + 1)) := div_pos hε (by positivity)
    obtain ⟨k, hk1, hk2⟩ := ((hp_tend.eventually (gt_mem_nhds (half_pos hε))).and
      (hφ_tend.eventually (Metric.ball_mem_nhds v hrad))).exists
    let q : ℤ := ⌊t / ‖p (φ k)‖⌋
    have hq_mem : (q : ℝ) • p (φ k) ∈ (L : Set (Fin n → ℝ)) + affineLattice (0 : Fin n → ℝ) := by
      obtain ⟨l, hlL, w, hw, hlu⟩ := Set.mem_add.mp (hp_mem (φ k))
      obtain ⟨uz, rfl⟩ := mem_affineLattice_iff.mp hw
      refine ⟨(q : ℝ) • l, L.smul_mem _ hlL, intCastVec (fun j ↦ q * uz j),
        mem_affineLattice_iff.mpr ⟨fun j ↦ q * uz j, by simp⟩, ?_⟩
      rw [← hlu, smul_add]; congr 1; ext j; simp
    refine ⟨(q : ℝ) • p (φ k), hq_mem, ?_⟩
    have hqp : (q : ℝ) • p (φ k) = ((q : ℝ) * ‖p (φ k)‖) • u (φ k) := by
      dsimp only [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hp_pos (φ k)).ne', mul_one]
    have hfl1 : (q : ℝ) * ‖p (φ k)‖ ≤ t :=
      (le_div_iff₀ (hp_pos (φ k))).mp (Int.floor_le (t / ‖p (φ k)‖))
    have hfl2 : t < ((q : ℝ) + 1) * ‖p (φ k)‖ :=
      (div_lt_iff₀ (hp_pos (φ k))).mp (Int.lt_floor_add_one (t / ‖p (φ k)‖))
    have hdiff_s : |t - (q : ℝ) * ‖p (φ k)‖| ≤ ‖p (φ k)‖ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hu1 : ‖u (φ k)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huS (φ k)
    have h1 : ‖(t - (q : ℝ) * ‖p (φ k)‖) • u (φ k)‖ = |t - (q : ℝ) * ‖p (φ k)‖| := by
      rw [norm_smul, Real.norm_eq_abs, hu1, mul_one]
    have h2 : ‖t • (v - u (φ k))‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdu : ‖v - u (φ k)‖ < ε / (2 * (|t| + 1)) := by
        simpa [dist_eq_norm, norm_sub_rev] using hk2
      calc |t| * ‖v - u (φ k)‖ ≤ |t| * (ε / (2 * (|t| + 1))) :=
            mul_le_mul_of_nonneg_left hdu.le (abs_nonneg t)
        _ < (|t| + 1) * (ε / (2 * (|t| + 1))) := mul_lt_mul_of_pos_right (by linarith) hrad
        _ = ε / 2 := by field_simp
    rw [dist_eq_norm, hqp, show t • v - ((q : ℝ) * ‖p (φ k)‖) • u (φ k) =
      (t - (q : ℝ) * ‖p (φ k)‖) • u (φ k) + t • (v - u (φ k)) by rw [sub_smul, smul_sub]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hv0 : v = 0 := Submodule.disjoint_def.mp (isCompl_dotOrthogonal L).disjoint v
    (mem_linealitySubmodule_of_real_line_subset_closure hmax hint hv_line) hvO
  have hnorm1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvS
  rw [hv0, norm_zero] at hnorm1; norm_num at hnorm1

/-- Rationality of `linealitySubmodule K` for `b = 0`. -/
private lemma span_int_inter_linealitySubmodule_zero {n : ℕ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K)
    (hint : (interior K).Nonempty) :
    Submodule.span ℝ ((linealitySubmodule K : Set (Fin n → ℝ)) ∩
      Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ))) = linealitySubmodule K := by
  set L := linealitySubmodule K
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) fun w hwL ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_orthProj_norm_ge_of_maximal_zero hmax hint
  set U := Submodule.span ℝ ((L : Set (Fin n → ℝ)) ∩
    Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ)))
  have hcl : w ∈ closure (U : Set (Fin n → ℝ)) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousAt_iff.mp ((orthProj L).continuous.continuousAt (x := 0)) δ hδ_pos
    obtain ⟨q, z, hq1, _, hnorm⟩ :=
      exists_nat_mul_sub_intCastVec_norm_lt w (T := 0) (lt_min hε hη_pos)
    have hproj_lt : ‖orthProj L (intCastVec z)‖ < δ := by
      have hdist_in : dist (intCastVec z - (q : ℝ) • w) 0 < η := by
        rw [dist_zero_right, norm_sub_rev]; exact hnorm.trans_le (min_le_right _ _)
      have hdist_out := hη hdist_in
      rw [map_zero, dist_zero_right] at hdist_out
      rw [show orthProj L (intCastVec z) = orthProj L (intCastVec z - (q : ℝ) • w) by
        rw [map_sub, orthProj_apply_mem_self L (L.smul_mem _ hwL), sub_zero]]
      exact hdist_out
    have hproj0 : orthProj L (intCastVec z) = 0 :=
      by_contra fun hne ↦ not_lt_of_ge (hδ z hne) hproj_lt
    have hzL : intCastVec z ∈ L := by
      have hsub := sub_orthProj_mem L (intCastVec z)
      rw [hproj0, ZeroMemClass.coe_zero, sub_zero] at hsub
      exact hsub
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    refine ⟨(q : ℝ)⁻¹ • intCastVec z, U.smul_mem _ (Submodule.subset_span ⟨hzL, ⟨z, rfl⟩⟩), ?_⟩
    rw [dist_eq_norm, show w - (q : ℝ)⁻¹ • intCastVec z =
        (q : ℝ)⁻¹ • ((q : ℝ) • w - intCastVec z) by rw [smul_sub, inv_smul_smul₀ hq_pos.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    calc (q : ℝ)⁻¹ * ‖(q : ℝ) • w - intCastVec z‖
        ≤ 1 * ‖(q : ℝ) • w - intCastVec z‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by exact_mod_cast hq1)) (norm_nonneg _)
      _ < min ε η := by simpa using hnorm
      _ ≤ ε := min_le_left _ _
  change w ∈ (U : Set (Fin n → ℝ))
  rw [← U.isClosed_of_finiteDimensional.closure_eq]; exact hcl

/-- A bounded subset of a finite-dimensional real normed space meets any uniformly separated subset
in a finite set. -/
private lemma finite_inter_of_isBounded_of_pairwise_dist_ge {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B Λ : Set W} (hB : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ dist x y) :
    (B ∩ Λ).Finite := by
  obtain ⟨F, hF_cov⟩ := hB.isCompact_closure.elim_finite_subcover
    (fun c : W ↦ Metric.ball c (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ)⟩)
  have hsub : B ∩ Λ ⊆ ⋃ c ∈ F, Metric.ball c (δ / 2) ∩ Λ := fun x ⟨hxB, hxΛ⟩ ↦ by
    obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF_cov (subset_closure hxB))
    exact Set.mem_iUnion₂.mpr ⟨c, hcF, hxc, hxΛ⟩
  refine (F.finite_toSet.biUnion (t := fun c ↦ Metric.ball c (δ / 2) ∩ Λ) fun c _ ↦
    Set.Subsingleton.finite fun x ⟨hxc, hxΛ⟩ y ⟨hyc, hyΛ⟩ ↦
      by_contra fun hxy ↦ not_lt_of_ge (hsep x hxΛ y hyΛ hxy) <|
        (dist_triangle x c y).trans_lt (by
          rw [dist_comm c y]; linarith [Metric.mem_ball.mp hxc, Metric.mem_ball.mp hyc])).subset
    hsub

/-- A finite set disjoint from a closed set has strictly positive minimum distance to it. -/
private lemma exists_pos_dist_ge_of_finite_disjoint_isClosed {W : Type*} [MetricSpace W]
    {B K : Set W} (hB_fin : B.Finite) (hK : IsClosed K) (hdisj : ∀ z ∈ B, z ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ B, ∀ x ∈ K, δ ≤ dist z x := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨1, zero_lt_one, fun _ hz ↦ False.elim hz⟩
  · have hr : ∀ z : B, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, r ≤ dist z.val x := fun z ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z.val (hdisj z.val z.property)
      exact ⟨r, hr, fun x hx ↦ by_contra fun hlt ↦
        hball (by simpa [Metric.mem_ball, dist_comm] using not_le.mp hlt) hx⟩
    choose r hr_pos hr_le using hr
    let _ := hB_fin.fintype
    have hfin_ne : (Finset.univ : Finset B).Nonempty :=
      let ⟨z, hz⟩ := hBne; ⟨⟨z, hz⟩, Finset.mem_univ _⟩
    obtain ⟨z₀, _, hz₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset B) r hfin_ne
    exact ⟨r z₀, hr_pos z₀, fun z hz x hx ↦
      (hz₀_min ⟨z, hz⟩ (Finset.mem_univ _)).trans (hr_le ⟨z, hz⟩ x hx)⟩

/-- Local finiteness of the projected lattice `orthProj (linealitySubmodule K) '' ℤ^n`. -/
private lemma finite_inter_orthProj_affineLattice_zero {n : ℕ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K)
    (hint : (interior K).Nonempty) {B : Set (dotOrthogonal (linealitySubmodule K))}
    (hB : Bornology.IsBounded B) :
    (B ∩ orthProj (linealitySubmodule K) '' affineLattice (0 : Fin n → ℝ)).Finite := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_orthProj_norm_ge_of_maximal_zero hmax hint
  refine finite_inter_of_isBounded_of_pairwise_dist_ge hB hδ_pos fun x hx y hy hxy ↦ ?_
  obtain ⟨_, hx', rfl⟩ := hx
  obtain ⟨z₁, rfl⟩ := mem_affineLattice_iff.mp hx'
  obtain ⟨_, hy', rfl⟩ := hy
  obtain ⟨z₂, rfl⟩ := mem_affineLattice_iff.mp hy'
  have hsub : orthProj (linealitySubmodule K) ((0 : Fin n → ℝ) + intCastVec z₁) -
      orthProj (linealitySubmodule K) ((0 : Fin n → ℝ) + intCastVec z₂) =
      orthProj (linealitySubmodule K) (intCastVec (z₁ - z₂)) := by simp [← map_sub]
  rw [dist_eq_norm, hsub]
  exact hδ (z₁ - z₂) fun h0 ↦ hxy (sub_eq_zero.mp (hsub.trans h0))

/-- **Bounded Lovász polyhedrality**: a compact maximal `Λ`-free convex set with nonempty interior
against a locally finite set `Λ` in a real normed space is a polyhedron. -/
private lemma isConvexPolyhedron_of_compact_maximal_discrete {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Λ P : Set W}
    (hΛ_fin : ∀ B : Set W, Bornology.IsBounded B → (B ∩ Λ).Finite)
    (hP_comp : IsCompact P) (hP_max : IsMaximalLatticeFreeConvex Λ P)
    (hP_int : (interior P).Nonempty) : TauCeti.IsConvexPolyhedron P := by
  classical
  have hF0_fin : (P ∩ Λ).Finite := hΛ_fin P hP_comp.isBounded
  have hsep_y : ∀ y : (P ∩ Λ : Set W),
      ∃ f : StrongDual ℝ W, f ≠ 0 ∧ (∀ x ∈ P, f x ≤ f y.val) := fun y ↦ by
    obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_open_point hP_max.convex.interior isOpen_interior
      (Set.disjoint_right.mp hP_max.isLatticeFreeOn y.property.2)
    obtain ⟨x₀, hx₀⟩ := hP_int
    refine ⟨f, fun h0 ↦ by have := hf_lt x₀ hx₀; simp [h0] at this, fun x hx ↦ ?_⟩
    have hcl : x ∈ closure (interior P) := by
      rw [hP_max.convex.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩]
      exact subset_closure hx
    exact (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
      (fun z hz ↦ (hf_lt z hz).le) hcl
  choose f hf_ne hf_le using hsep_y
  let Q : Set W := ⋂ y : (P ∩ Λ : Set W), (f y).supportingHalfspace (f y y.val)
  have hQ_poly : TauCeti.IsConvexPolyhedron Q := by
    let _ := hF0_fin.fintype
    rw [show Q = {x : W | ∀ y : (P ∩ Λ : Set W),
      ((f y).toContinuousAffineMap - ContinuousAffineMap.const ℝ W (f y y.val)) x ≤ 0} by
      ext x; simp [Q]]
    exact TauCeti.isConvexPolyhedron_setOf_forall _
  have hP_sub_Q : P ⊆ Q := fun x hx ↦ Set.mem_iInter.mpr fun y ↦ hf_le y x hx
  have hF0_not_intQ : ∀ y ∈ P ∩ Λ, y ∉ interior Q := fun y hy hy_intQ ↦ by
    let y' : (P ∩ Λ : Set W) := ⟨y, hy⟩
    have hy_intH : y ∈ interior ((f y').supportingHalfspace (f y' y)) :=
      interior_mono (Set.iInter_subset _ y') hy_intQ
    rw [ContinuousLinearMap.interior_supportingHalfspace (hf_ne y')] at hy_intH
    exact lt_irrefl _ (Set.mem_ofPred_eq.mp hy_intH)
  suffices hQP : Q = P from hQP ▸ hQ_poly
  by_contra hne
  have hQ_not_lf : ¬ IsLatticeFreeOn Λ Q := fun hlfQ ↦
    hne (hP_max.eq_of_subset hQ_poly.convex hlfQ hP_sub_Q)
  rw [isLatticeFreeOn_iff, Set.not_disjoint_iff] at hQ_not_lf
  obtain ⟨w, hw_intQ, hwΛ⟩ := hQ_not_lf
  have hw_notP : w ∉ P := fun hwP ↦ hF0_not_intQ w ⟨hwP, hwΛ⟩ hw_intQ
  obtain ⟨x₀, hx₀_int⟩ := hP_int
  let S_seg : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | x₀ + t • (w - x₀) ∈ P}
  have h0S : (0 : ℝ) ∈ S_seg := ⟨⟨le_rfl, zero_le_one⟩, by simpa using interior_subset hx₀_int⟩
  have hS_bdd : BddAbove S_seg := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S_seg := isClosed_Icc.inter
    (hP_comp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  let tStar : ℝ := sSup S_seg
  have htStar_mem : tStar ∈ S_seg := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 fun h1 ↦
    hw_notP (by simpa [h1] using htStar_mem.2)
  let pw : W := x₀ + tStar • (w - x₀)
  let P' : Set W := convexHull ℝ (P ∪ {w})
  have hP'_bdd : Bornology.IsBounded P' := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : W)).mp
      (hP_comp.isBounded.union (Bornology.isBounded_singleton (x := w)))
    exact Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall 0 R))
  have hP'_sub_Q : P' ⊆ Q := convexHull_min
    (Set.union_subset hP_sub_Q (Set.singleton_subset_iff.mpr (interior_subset hw_intQ)))
    hQ_poly.convex
  let B : Set W := (P' ∩ Λ) \ P
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_dist_ge_of_finite_disjoint_isClosed
    ((hΛ_fin P' hP'_bdd).sdiff) hP_comp.isClosed (fun _ hz ↦ hz.2)
  let t : ℝ := min 1 (tStar + δ / (2 * (‖w - x₀‖ + 1)))
  have ht_gt : tStar < t := lt_min htStar_lt1 (by linarith [div_pos hδ_pos (by positivity :
    (0 : ℝ) < 2 * (‖w - x₀‖ + 1))])
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_nn : 0 ≤ t := htStar_mem.1.1.trans ht_gt.le
  let wt : W := x₀ + t • (w - x₀)
  have hwt_notP : wt ∉ P := fun hwtP ↦
    not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht_nn, ht_le1⟩, hwtP⟩) ht_gt
  have hwt_dist : ‖wt - pw‖ < δ := by
    rw [show wt - pw = (t - tStar) • (w - x₀) by dsimp only [wt, pw]; rw [sub_smul]; abel,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_gt.le)]
    have hts : t - tStar ≤ δ / (2 * (‖w - x₀‖ + 1)) := by
      have := min_le_right (1 : ℝ) (tStar + δ / (2 * (‖w - x₀‖ + 1))); linarith
    calc (t - tStar) * ‖w - x₀‖ ≤ (δ / (2 * (‖w - x₀‖ + 1))) * ‖w - x₀‖ :=
          mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      _ < (δ / (2 * (‖w - x₀‖ + 1))) * (‖w - x₀‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hδ_pos (by positivity))
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ_pos
  let Pt : Set W := convexHull ℝ (P ∪ {wt})
  have hP_sub_Pt : P ⊆ Pt := Set.subset_union_left.trans (subset_convexHull ℝ _)
  have hwt_mem_P' : wt ∈ P' := by
    rw [show wt = (1 - t) • x₀ + t • w by dsimp only [wt]; rw [sub_smul, smul_sub, one_smul]; abel]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl (interior_subset hx₀_int)))
      (subset_convexHull ℝ _ (Or.inr rfl)) (sub_nonneg.mpr ht_le1) ht_nn (sub_add_cancel 1 t)
  have hPt_sub_P' : Pt ⊆ P' := convexHull_min
    (Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
      (Set.singleton_subset_iff.mpr hwt_mem_P')) (convex_convexHull ℝ _)
  have hPt_near : Pt ⊆ P + Metric.closedBall (0 : W) ‖wt - pw‖ := convexHull_min
    (Set.union_subset
      (fun p hp ↦ ⟨p, hp, 0, Metric.mem_closedBall_self (norm_nonneg _), add_zero p⟩)
      (Set.singleton_subset_iff.mpr ⟨pw, htStar_mem.2, wt - pw,
        by simp [Metric.mem_closedBall, dist_zero_right], add_sub_cancel pw wt⟩))
    (hP_max.convex.add (convex_closedBall (0 : W) ‖wt - pw‖))
  have hPt_lf : IsLatticeFreeOn Λ Pt := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    intro z hz_intPt hzΛ
    have hzP' : z ∈ P' := hPt_sub_P' (interior_subset hz_intPt)
    have hzP : z ∈ P := by_contra fun hnotP ↦ by
      obtain ⟨p, hpP, d, hd_ball, rfl⟩ := Set.mem_add.mp (hPt_near (interior_subset hz_intPt))
      have hdist : dist (p + d) p ≤ ‖wt - pw‖ := by
        simpa [dist_eq_norm, Metric.mem_closedBall, dist_zero_right] using hd_ball
      exact not_lt_of_ge (hδ_le (p + d) ⟨⟨hzP', hzΛ⟩, hnotP⟩ p hpP) (hdist.trans_lt hwt_dist)
    exact hF0_not_intQ z ⟨hzP, hzΛ⟩ (interior_mono (hPt_sub_P'.trans hP'_sub_Q) hz_intPt)
  exact hwt_notP ((hP_max.eq_of_subset (convex_convexHull ℝ _) hPt_lf hP_sub_Pt) ▸
    subset_convexHull ℝ _ (Or.inr rfl))

/-- Every maximal `ℤ^n`-free convex set with nonempty interior is a convex polyhedron. -/
private lemma isConvexPolyhedron_of_maximal_zero {n : ℕ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K)
    (hint : (interior K).Nonempty) : TauCeti.IsConvexPolyhedron K := by
  set L := linealitySubmodule K
  let W := dotOrthogonal L
  let π : (Fin n → ℝ) →L[ℝ] W := orthProj L
  let P_W : Set W := ((↑) : W → Fin n → ℝ) ⁻¹' K
  let Λ_W : Set W := π '' affineLattice (0 : Fin n → ℝ)
  have hK_eq_pre : K = π ⁻¹' P_W := by
    ext x; simp only [Set.mem_preimage, P_W]
    have hsub : x - (π x : Fin n → ℝ) ∈ L := sub_orthProj_mem L x
    exact ⟨fun hx ↦ by simpa [one_smul, sub_add_cancel] using
        mem_linealitySubmodule_iff_forall_add_smul.mp (L.neg_mem hsub) x hx 1,
      fun hx ↦ by simpa [one_smul, add_sub_cancel] using
        mem_linealitySubmodule_iff_forall_add_smul.mp hsub (π x : Fin n → ℝ) hx 1⟩
  have hPW_int_iff : ∀ y : W, y ∈ interior P_W ↔ (y : Fin n → ℝ) ∈ interior K := fun y ↦
    ⟨fun hy ↦ interior_maximal (hK_eq_pre ▸ Set.preimage_mono interior_subset)
        (isOpen_interior.preimage π.continuous)
        (by
          have hpy : π (y : Fin n → ℝ) = y :=
              Subtype.ext (orthProj_apply_mem_dotOrthogonal L y.property)
          change π (y : Fin n → ℝ) ∈ interior P_W; rwa [hpy]),
      fun hy ↦ interior_maximal (Set.preimage_mono interior_subset)
        (isOpen_interior.preimage continuous_subtypeVal) hy⟩
  have hPW_int_ne : (interior P_W).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hint
    refine ⟨π x₀, (hPW_int_iff (π x₀)).mpr ?_⟩
    simpa [sub_eq_add_neg, add_assoc] using
      mem_interior_add_lineality hx₀ (L.neg_mem (sub_orthProj_mem L x₀))
  have hPW_max : IsMaximalLatticeFreeConvex Λ_W P_W := by
    refine ⟨hmax.convex.linear_preimage W.subtype, ?_, fun Q hQconv hQlf hsubQ ↦ ?_⟩
    · rw [isLatticeFreeOn_iff, Set.disjoint_left]
      rintro y hy_int ⟨z, hz_lat, rfl⟩
      exact Set.disjoint_left.mp hmax.isLatticeFreeOn
        (interior_maximal (hK_eq_pre ▸ Set.preimage_mono interior_subset)
          (isOpen_interior.preimage π.continuous) hy_int) hz_lat
    · let K' : Set (Fin n → ℝ) := π ⁻¹' Q
      have hK'_lf : IsLatticeFreeOn (affineLattice (0 : Fin n → ℝ)) K' := by
        rw [isLatticeFreeOn_iff, Set.disjoint_left]
        intro z hz_intK' hz_lat
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_intK'
        have hsub_ball : Metric.ball (π z : Fin n → ℝ) r ⊆ K' := fun u hu ↦ by
          have hu' : u + (z - (π z : Fin n → ℝ)) ∈ K' := interior_subset (hball (by
            rw [Metric.mem_ball, dist_eq_norm,
              show u + (z - (π z : Fin n → ℝ)) - z = u - (π z : Fin n → ℝ) by abel]
            simpa [Metric.mem_ball, dist_eq_norm] using hu))
          change π u ∈ Q
          rwa [← show π (u + (z - (π z : Fin n → ℝ))) = π u by
            rw [map_add, orthProj_apply_mem_self L (sub_orthProj_mem L z), add_zero]]
        have hπz_intK' : (π z : Fin n → ℝ) ∈ interior K' :=
          interior_maximal hsub_ball Metric.isOpen_ball (Metric.mem_ball_self hr)
        have hsub_int : ((↑) : W → Fin n → ℝ) ⁻¹' interior K' ⊆ interior Q :=
          interior_maximal (fun y hy ↦ by
            have hpy : π (y : Fin n → ℝ) = y :=
                Subtype.ext (orthProj_apply_mem_dotOrthogonal L y.property)
            simpa [K', hpy] using interior_subset hy)
            (isOpen_interior.preimage continuous_subtypeVal)
        exact Set.disjoint_left.mp hQlf (hsub_int hπz_intK') ⟨z, hz_lat, rfl⟩
      have hK'_eq : K' = K := hmax.eq_of_subset (hQconv.linear_preimage π.toLinearMap) hK'_lf
        (hK_eq_pre ▸ Set.preimage_mono hsubQ)
      ext y
      have hpy : π (y : Fin n → ℝ) = y :=
          Subtype.ext (orthProj_apply_mem_dotOrthogonal L y.property)
      rw [show y ∈ Q ↔ (y : Fin n → ℝ) ∈ K' by simp [K', hpy], hK'_eq]; rfl
  have hP_ne : (K ∩ (W : Set (Fin n → ℝ))).Nonempty :=
    let ⟨y, hy⟩ := hPW_int_ne; ⟨y.val, interior_subset ((hPW_int_iff y).mp hy), y.property⟩
  have hP_bdd : Bornology.IsBounded (K ∩ (W : Set (Fin n → ℝ))) :=
    isBounded_inter_dotOrthogonal hmax.convex hmax.isClosed hP_ne
      (recessionCone_eq_linealitySubmodule_of_maximal_zero hmax).subset
  have hPW_comp : IsCompact P_W := by
    have himg : ((↑) : W → Fin n → ℝ) '' P_W = K ∩ (W : Set (Fin n → ℝ)) := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, P_W, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy, y.property⟩, fun ⟨hxK, hxW⟩ ↦ ⟨⟨x, hxW⟩, hxK, rfl⟩⟩
    exact (Isometry.isClosedEmbedding isometry_subtypeVal).isCompact_iff.mpr <|
      himg ▸ Metric.isCompact_of_isClosed_isBounded
        (hmax.isClosed.inter W.isClosed_of_finiteDimensional) hP_bdd
  have hPW_poly : TauCeti.IsConvexPolyhedron P_W :=
    isConvexPolyhedron_of_compact_maximal_discrete
      (fun _ hB ↦ finite_inter_orthProj_affineLattice_zero hmax hint hB) hPW_comp hPW_max hPW_int_ne
  exact hK_eq_pre ▸ hPW_poly.preimage π.toContinuousAffineMap

/-- For `b = 0`, every facet of a full-dimensional maximal `ℤ^n`-free polyhedron contains an
integer point in its intrinsic interior. -/
private lemma facet_inter_affineLattice_zero_nonempty {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) (halfspaceInter a c))
    (i₀ : Fin m) :
    (intrinsicInterior ℝ (halfspaceFacet a c i₀) ∩ affineLattice (0 : Fin n → ℝ)).Nonempty := by
  by_contra hno
  rw [Set.not_nonempty_iff_eq_empty] at hno
  set K := halfspaceInter a c
  set L := linealitySubmodule K
  let W := dotOrthogonal L
  let π : (Fin n → ℝ) →L[ℝ] W := orthProj L
  have ha_orth : ∀ (j : Fin m) (x : Fin n → ℝ), a j ⬝ᵥ (π x : Fin n → ℝ) = a j ⬝ᵥ x := fun j x ↦ by
    have hl : x - (π x : Fin n → ℝ) ∈ (L : Set (Fin n → ℝ)) := sub_orthProj_mem L x
    rw [linealitySubmodule_halfspaceInter hirr.nonempty] at hl
    have hdot0 := hl j; rw [dotProduct_sub] at hdot0; linarith
  let c₁ : Fin m → ℝ := Function.update c i₀ (c i₀ + 1)
  let P₁ : Set (Fin n → ℝ) := halfspaceInter a c₁ ∩ (W : Set (Fin n → ℝ))
  have hP₁_ne : P₁.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hirr.2.1
    refine ⟨π x₀, mem_halfspaceInter_iff.mpr fun j ↦ ?_, (π x₀).property⟩
    rw [ha_orth j x₀]
    by_cases hj : j = i₀
    · subst hj; simp [c₁]; linarith [hx₀ j]
    · simp [c₁, hj, (hx₀ j).le]
  have hP₁_bdd : Bornology.IsBounded P₁ :=
    isBounded_inter_dotOrthogonal (convex_halfspaceInter a c₁) (isClosed_halfspaceInter a c₁)
      hP₁_ne fun v hv ↦ by
      rw [recessionCone_halfspaceInter (hP₁_ne.mono Set.inter_subset_left)] at hv
      have hvK : v ∈ (Set.recessionCone ℝ K : Set (Fin n → ℝ)) :=
        (recessionCone_halfspaceInter hirr.nonempty).symm ▸ hv
      exact (recessionCone_eq_linealitySubmodule_of_maximal_zero hmax) ▸ hvK
  let B_W : Set W := ((↑) : W → Fin n → ℝ) ⁻¹' P₁
  have hB_W_bdd : Bornology.IsBounded B_W := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hP₁_bdd
    exact Metric.isBounded_iff_subset_closedBall (c := (0 : W)).mpr
      ⟨R, fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy⟩
  let S1' : Set W :=
    {y ∈ B_W ∩ π '' affineLattice (0 : Fin n → ℝ) | ∀ j ≠ i₀, a j ⬝ᵥ (y : Fin n → ℝ) < c j}
  have hS1'_fin : S1'.Finite :=
    (finite_inter_orthProj_affineLattice_zero hmax hirr.interior_nonempty hB_W_bdd).subset
      fun _ hy ↦ hy.1
  have hS1'_gt : ∀ y ∈ S1', c i₀ < a i₀ ⬝ᵥ (y : Fin n → ℝ) :=
    fun y ⟨⟨_, z, hz_lat, hy_eq⟩, hlt⟩ ↦ by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt_i | heq_i
    · refine Set.disjoint_left.mp hmax.isLatticeFreeOn ?_ hz_lat
      rw [interior_halfspaceInter_eq hirr.2.1]; intro j
      rw [← ha_orth j z, hy_eq]; by_cases hj : j = i₀
      · subst hj; exact hlt_i
      · exact hlt j hj
    · have hz_mem : z ∈ intrinsicInterior ℝ (halfspaceFacet a c i₀) ∩
          affineLattice (0 : Fin n → ℝ) :=
        ⟨(mem_intrinsicInterior_halfspaceFacet_iff hirr i₀).mpr
          ⟨by rw [← ha_orth i₀ z, hy_eq]; exact heq_i,
            fun j hj ↦ by rw [← ha_orth j z, hy_eq]; exact hlt j hj⟩, hz_lat⟩
      rw [hno] at hz_mem; exact hz_mem
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ y ∈ S1', ε ≤ a i₀ ⬝ᵥ (y : Fin n → ℝ) - c i₀ := by
    rcases S1'.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, zero_lt_one, le_rfl, fun _ hy ↦ by rw [hSe] at hy; exact False.elim hy⟩
    · let _ := hS1'_fin.fintype
      have hfin_ne : (Finset.univ : Finset S1').Nonempty :=
        let ⟨y, hy⟩ := hSne; ⟨⟨y, hy⟩, Finset.mem_univ _⟩
      obtain ⟨y₀, _, hy₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset S1')
        (fun y : S1' ↦ a i₀ ⬝ᵥ (y.val : Fin n → ℝ) - c i₀) hfin_ne
      exact ⟨min 1 (a i₀ ⬝ᵥ (y₀.val : Fin n → ℝ) - c i₀),
        lt_min zero_lt_one (sub_pos.mpr (hS1'_gt y₀.val y₀.property)), min_le_left _ _, fun y hy ↦
        (min_le_right _ _).trans (hy₀_min ⟨y, hy⟩ (Finset.mem_univ _))⟩
  obtain ⟨ε, hε_pos, hε_le1, hε_le⟩ := hε_ex
  let cε : Fin m → ℝ := Function.update c i₀ (c i₀ + ε)
  have hK_sub_Kε : K ⊆ halfspaceInter a cε := fun x hx ↦ mem_halfspaceInter_iff.mpr fun j ↦ by
    have hxj := mem_halfspaceInter_iff.mp hx j
    by_cases hj : j = i₀
    · subst hj; simp [cε]; linarith
    · simp [cε, hj, hxj]
  have hKε_strict : ∃ x₀, ∀ j, a j ⬝ᵥ x₀ < cε j :=
    let ⟨x₀, hx₀⟩ := hirr.2.1; ⟨x₀, fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [cε]; linarith [hx₀ j]
      · simp [cε, hj, hx₀ j]⟩
  have hKε_lf : IsLatticeFreeOn (affineLattice (0 : Fin n → ℝ)) (halfspaceInter a cε) := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    intro z hz_int hz_lat
    rw [interior_halfspaceInter_eq hKε_strict] at hz_int
    have hπz_S1' : π z ∈ S1' := ⟨⟨⟨mem_halfspaceInter_iff.mpr fun j ↦ by
        rw [ha_orth j z]; have hj := hz_int j
        by_cases hji : j = i₀
        · subst hji; simp only [cε, c₁, Function.update_self] at hj ⊢; linarith
        · simp only [cε, c₁, Function.update_of_ne hji] at hj ⊢; exact hj.le,
        (π z).property⟩, ⟨z, hz_lat, rfl⟩⟩, fun j hji ↦ by
      rw [ha_orth j z]; simpa [cε, hji] using hz_int j⟩
    have hle := hε_le (π z) hπz_S1'; rw [ha_orth i₀ z] at hle
    have hlt : a i₀ ⬝ᵥ z < c i₀ + ε := by simpa [cε] using hz_int i₀
    linarith
  have hKε_eq : halfspaceInter a cε = K :=
    hmax.eq_of_subset (convex_halfspaceInter a cε) hKε_lf hK_sub_Kε
  obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i₀
  have hdot_pos : 0 < a i₀ ⬝ᵥ a i₀ := by
    obtain ⟨k, hk⟩ : ∃ k : Fin n, a i₀ k ≠ 0 :=
      by_contra fun hall ↦ by push Not at hall; exact hirr.1 i₀ (funext hall)
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (a i₀ j))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∀ j ∈ Finset.univ.erase i₀, a j ⬝ᵥ (p + t • a i₀) < c j :=
    (Filter.eventually_all_finset (Finset.univ.erase i₀)).mpr fun j hj ↦
      ((continuous_dotProduct_fin (a j)).comp (continuous_const.add
        (continuous_id.smul continuous_const))).continuousAt.eventually_lt continuousAt_const
        (by simpa using hpj j (Finset.ne_of_mem_erase hj))
  have hev_i₀ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t * (a i₀ ⬝ᵥ a i₀) < ε :=
    ((continuous_id.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually_lt
      continuousAt_const (by simpa using hε_pos)
  obtain ⟨t, ht_pos, ht_lt, ht_i₀⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      ((hev.and hev_i₀).filter_mono nhdsWithin_le_nhds)).exists
  have hpt_K : p + t • a i₀ ∈ K := hKε_eq ▸ mem_halfspaceInter_iff.mpr fun j ↦ by
    by_cases hji : j = i₀
    · subst hji; simp only [cε, Function.update_self, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hpi]; linarith
    · simp only [cε, Function.update_of_ne hji]
      exact (ht_lt j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le
  have hle_i₀ := mem_halfspaceInter_iff.mp hpt_K i₀
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi] at hle_i₀
  nlinarith [mem_Ioi.mp ht_pos]

end StructureHelpers

/-! ### 4. Lovász characterization, lineality rationality, polytopal slice, and perturbation -/

section MainTheorems

private lemma neg_vadd_affineLattice {n : ℕ} (b : Fin n → ℝ) :
    (-b) +ᵥ affineLattice b = affineLattice (0 : Fin n → ℝ) := by
  ext x
  simp only [Set.mem_vadd_set, mem_affineLattice_iff, vadd_eq_add, zero_add]
  exact ⟨fun ⟨_, ⟨z, rfl⟩, h⟩ ↦ ⟨z, by rw [← h]; abel⟩,
    fun ⟨z, hz⟩ ↦ ⟨b + intCastVec z, ⟨z, rfl⟩, by rw [hz]; abel⟩⟩

private lemma linealitySubmodule_vadd {n : ℕ} (v : Fin n → ℝ) (K : Set (Fin n → ℝ)) :
    linealitySubmodule (v +ᵥ K) = linealitySubmodule K := by
  ext x; simp [mem_linealitySubmodule_iff, Set.recessionCone_vadd]

private lemma isIrredundantHalfspaceRep_translate {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {c : Fin m → ℝ} (hirr : IsIrredundantHalfspaceRep a c) (b : Fin n → ℝ) :
    IsIrredundantHalfspaceRep a (fun i ↦ c i + a i ⬝ᵥ b) := by
  refine ⟨hirr.1, ?_, fun i ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hirr.2.1
    exact ⟨b + x₀, fun i ↦ by rw [dotProduct_add]; linarith [hx₀ i]⟩
  · obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
    exact ⟨b + p, by rw [dotProduct_add, hpi]; ring,
      fun j hj ↦ by rw [dotProduct_add]; linarith [hpj j hj]⟩

/-- Every full-dimensional maximal `(b + ℤ^n)`-free convex set admits an irredundant finite
half-space representation whose every facet contains a point of `b + ℤ^n` in its intrinsic
interior. -/
theorem exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (hint : (interior K).Nonempty) :
    ∃ (m : ℕ) (a : Fin m → Fin n → ℝ) (c : Fin m → ℝ),
      IsIrredundantHalfspaceRep a c ∧ K = halfspaceInter a c ∧
        ∀ i : Fin m, (intrinsicInterior ℝ (halfspaceFacet a c i) ∩ affineLattice b).Nonempty := by
  let K₀ : Set (Fin n → ℝ) := (-b) +ᵥ K
  have hmax₀ : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K₀ := by
    rw [← neg_vadd_affineLattice b]; exact hmax.vadd (-b)
  have hint₀ : (interior K₀).Nonempty :=
    let ⟨x, hx⟩ := hint; ⟨-b + x, (Homeomorph.addLeft (-b)).image_interior K ▸ ⟨x, hx, rfl⟩⟩
  obtain ⟨m, a, c₀, hirr₀, hK₀eq⟩ := exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron
    (isConvexPolyhedron_of_maximal_zero hmax₀ hint₀) hint₀
  let c : Fin m → ℝ := fun i ↦ c₀ i + a i ⬝ᵥ b
  have hirr : IsIrredundantHalfspaceRep a c := isIrredundantHalfspaceRep_translate hirr₀ b
  have hKeq : K = halfspaceInter a c := by
    ext x
    have hx_iff : x ∈ K ↔ (-b) + x ∈ K₀ := by
      simp [K₀, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [hx_iff, hK₀eq, mem_halfspaceInter_iff, mem_halfspaceInter_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [c, dotProduct_add, dotProduct_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨m, a, c, hirr, hKeq, fun i ↦ ?_⟩
  obtain ⟨z, hz_int, hz_lat⟩ := facet_inter_affineLattice_zero_nonempty hirr₀ (hK₀eq ▸ hmax₀) i
  obtain ⟨hzi, hzj⟩ := (mem_intrinsicInterior_halfspaceFacet_iff hirr₀ i).mp hz_int
  obtain ⟨uz, rfl⟩ := mem_affineLattice_iff.mp hz_lat
  refine ⟨b + intCastVec uz,
    (mem_intrinsicInterior_halfspaceFacet_iff hirr i).mpr ⟨?_, fun j hj ↦ ?_⟩,
    mem_affineLattice_iff.mpr ⟨uz, rfl⟩⟩
  · simp only [c, dotProduct_add]; simp only [zero_add] at hzi; linarith
  · simp only [c, dotProduct_add]; have := hzj j hj; simp only [zero_add] at this; linarith

/-- **Lovász's polyhedral facet characterization**: a full-dimensional subset `K ⊆ (Fin n → ℝ)`
is a maximal `(b + ℤ^n)`-free convex set if and only if it is a `(b + ℤ^n)`-free convex polyhedron
every facet of which contains a point of `b + ℤ^n` in its intrinsic interior. -/
theorem isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hint : (interior K).Nonempty) :
    IsMaximalLatticeFreeConvex (affineLattice b) K ↔
      TauCeti.IsConvexPolyhedron K ∧ IsLatticeFreeOn (affineLattice b) K ∧
        ∀ F : Set (Fin n → ℝ), Convex.IsFacet K F →
          (intrinsicInterior ℝ F ∩ affineLattice b).Nonempty := by
  constructor
  · intro hmax
    obtain ⟨m, a, c, hirr, rfl, hfac⟩ :=
      exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex hmax hint
    refine ⟨isConvexPolyhedron_halfspaceInter a c, hmax.isLatticeFreeOn, fun F hF ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (isFacet_halfspaceInter_iff hirr).mp hF
    exact hfac i
  · rintro ⟨hpoly, hlf, hfac⟩
    obtain ⟨m, a, c, hirr, rfl⟩ := exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron hpoly hint
    exact isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points hirr hlf fun i ↦
      hfac (halfspaceFacet a c i) (halfspaceFacet_isFacet hirr i)

/-- The lineality space of a full-dimensional maximal `(b + ℤ^n)`-free convex set is spanned over
`ℝ` by its integer vectors. -/
theorem span_int_inter_linealitySubmodule {n : ℕ} {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) (hint : (interior K).Nonempty) :
    Submodule.span ℝ ((linealitySubmodule K : Set (Fin n → ℝ)) ∩
      Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ))) = linealitySubmodule K := by
  let K₀ : Set (Fin n → ℝ) := (-b) +ᵥ K
  have hmax₀ : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) K₀ := by
    rw [← neg_vadd_affineLattice b]; exact hmax.vadd (-b)
  have hint₀ : (interior K₀).Nonempty :=
    let ⟨x, hx⟩ := hint; ⟨-b + x, (Homeomorph.addLeft (-b)).image_interior K ▸ ⟨x, hx, rfl⟩⟩
  simpa [K₀, linealitySubmodule_vadd] using span_int_inter_linealitySubmodule_zero hmax₀ hint₀

/-- The lineality space of a full-dimensional maximal `(b + ℤ^n)`-free convex set is a rational
subspace: it is spanned over `ℝ` by its rational vectors. -/
theorem span_rational_inter_linealitySubmodule {n : ℕ} {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) (hint : (interior K).Nonempty) :
    Submodule.span ℝ ((linealitySubmodule K : Set (Fin n → ℝ)) ∩
      Set.range (fun q : Fin n → ℚ ↦ fun j ↦ (q j : ℝ))) = linealitySubmodule K := by
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) ?_
  calc linealitySubmodule K
      = Submodule.span ℝ ((linealitySubmodule K : Set (Fin n → ℝ)) ∩
          Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ))) :=
        (span_int_inter_linealitySubmodule hmax hint).symm
    _ ≤ Submodule.span ℝ ((linealitySubmodule K : Set (Fin n → ℝ)) ∩
          Set.range (fun q : Fin n → ℚ ↦ fun j ↦ (q j : ℝ))) :=
        Submodule.span_mono (Set.inter_subset_inter_right _ fun _ ⟨z, hz⟩ ↦
          ⟨fun j ↦ (z j : ℚ), hz ▸ funext fun j ↦ by simp⟩)

/-- A full-dimensional maximal `(b + ℤ^n)`-free convex set admits a basis of `linealitySubmodule K`
consisting of `Module.finrank ℝ (linealitySubmodule K)` linearly independent integer (hence
rational) vectors. -/
theorem exists_rational_basis_linealitySubmodule {n : ℕ} {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) (hint : (interior K).Nonempty) :
    ∃ u : Fin (Module.finrank ℝ (linealitySubmodule K)) → Fin n → ℝ,
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = linealitySubmodule K ∧
      ∀ i, u i ∈ Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ)) := by
  classical
  set L := linealitySubmodule K
  let S : Set (Fin n → ℝ) := (L : Set (Fin n → ℝ)) ∩
    Set.range (intCastVec : (Fin n → ℤ) → (Fin n → ℝ))
  obtain ⟨B, hBS, hspanB, hlinB⟩ := exists_linearIndependent ℝ S
  have hspanBL : Submodule.span ℝ B = L :=
    hspanB.trans (span_int_inter_linealitySubmodule hmax hint)
  have hfinB : B.Finite := hlinB.setFinite
  let _ := hfinB.fintype
  let v : B → L := fun x ↦ ⟨x.val, hspanBL ▸ Submodule.subset_span x.property⟩
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hxL⟩ _
    have hx_map : x ∈ (Submodule.span ℝ (Set.range v)).map L.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      have : L.subtype ∘ v = ((↑) : B → Fin n → ℝ) := rfl
      rw [this, Subtype.range_coe]; exact hspanBL.symm ▸ hxL
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx_map
    exact (Subtype.ext hyx : y = ⟨x, hxL⟩) ▸ hy
  have hcardB : Fintype.card B = Module.finrank ℝ L :=
    (Module.finrank_eq_card_basis (Module.Basis.mk (hlinB.of_comp L.subtype) hv_span.ge)).symm
  let e : Fin (Module.finrank ℝ L) ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  let u : Fin (Module.finrank ℝ L) → Fin n → ℝ := fun i ↦ (e i).val
  refine ⟨u, hlinB.comp e e.injective, ?_, fun i ↦ (hBS (e i).property).2⟩
  have hrange : Set.range u = B := by
    ext x; simp only [Set.mem_range, u]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [hrange, hspanBL]

/-- For any maximal `(b + ℤ^n)`-free convex set `K`, its recession cone equals its lineality
space. -/
theorem recessionCone_eq_linealitySubmodule_of_maximalLatticeFree {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) :
    (Set.recessionCone ℝ K : Set (Fin n → ℝ)) = linealitySubmodule K := by
  have hmax₀ : IsMaximalLatticeFreeConvex (affineLattice (0 : Fin n → ℝ)) ((-b) +ᵥ K) := by
    rw [← neg_vadd_affineLattice b]; exact hmax.vadd (-b)
  have h0 := recessionCone_eq_linealitySubmodule_of_maximal_zero hmax₀
  rwa [Set.recessionCone_vadd, linealitySubmodule_vadd] at h0

/-- The orthogonal slice `K ∩ (linealitySubmodule K)⊥` of a full-dimensional maximal
`(b + ℤ^n)`-free convex set is bounded. -/
theorem isBounded_orthogonalSlice_of_maximalLatticeFree {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (hint : (interior K).Nonempty) :
    Bornology.IsBounded (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))) := by
  have hP_ne : (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).Nonempty := by
    obtain ⟨x, hx⟩ := hint
    have hxK : x ∈ K := interior_subset hx
    rw [eq_orthogonalSlice_add_linealitySubmodule K] at hxK
    obtain ⟨p, hp, _, _, _⟩ := Set.mem_add.mp hxK
    exact ⟨p, hp⟩
  exact isBounded_inter_dotOrthogonal hmax.convex hmax.isClosed hP_ne
    (recessionCone_eq_linealitySubmodule_of_maximalLatticeFree hmax).subset

private lemma isConvexPolyhedron_dotOrthogonal {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    TauCeti.IsConvexPolyhedron (dotOrthogonal L : Set (Fin n → ℝ)) := by
  let B := Module.finBasis ℝ L
  let d := Module.finrank ℝ L
  let a : Fin d ⊕ Fin d → Fin n → ℝ :=
    Sum.elim (fun i ↦ (B i : Fin n → ℝ)) (fun i ↦ -(B i : Fin n → ℝ))
  have heq : (dotOrthogonal L : Set (Fin n → ℝ)) = halfspaceInter a 0 := by
    ext x; simp only [SetLike.mem_coe, mem_dotOrthogonal_iff, mem_halfspaceInter_iff,
      Pi.zero_apply, Sum.forall, a, Sum.elim_inl, Sum.elim_inr, neg_dotProduct, neg_nonpos]
    refine ⟨fun hx ↦ ⟨fun i ↦ (hx (B i) (B i).property).le, fun i ↦ (hx (B i) (B i).property).ge⟩,
      fun ⟨hle, hge⟩ v hv ↦ ?_⟩
    have hv_eq : v = ∑ i : Fin d, B.repr ⟨v, hv⟩ i • (B i : Fin n → ℝ) := by
      have h := congrArg Subtype.val (B.sum_repr ⟨v, hv⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [hv_eq, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, le_antisymm (hle i) (hge i), mul_zero]
  rw [heq]; exact isConvexPolyhedron_halfspaceInter a 0

/-- **Orthogonal slice polytopality**: for any full-dimensional maximal `(b + ℤ^n)`-free convex
set `K`, the orthogonal slice `K ∩ (linealitySubmodule K)⊥` is a convex polytope. -/
theorem isPolytope_orthogonalSlice_of_maximalLatticeFree {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (hint : (interior K).Nonempty) :
    Convex.IsPolytope (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))) := by
  set L := linealitySubmodule K
  set W := dotOrthogonal L
  have hP_ne : (K ∩ (W : Set (Fin n → ℝ))).Nonempty := by
    obtain ⟨x, hx⟩ := hint
    have hxK : x ∈ K := interior_subset hx
    rw [eq_orthogonalSlice_add_linealitySubmodule K] at hxK
    obtain ⟨p, hp, _, _, _⟩ := Set.mem_add.mp hxK
    exact ⟨p, hp⟩
  have hP_comp : IsCompact (K ∩ (W : Set (Fin n → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded (hmax.isClosed.inter W.isClosed_of_finiteDimensional)
      (isBounded_orthogonalSlice_of_maximalLatticeFree hmax hint)
  have hP_poly : TauCeti.IsConvexPolyhedron (K ∩ (W : Set (Fin n → ℝ))) :=
    (((isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets hint).mp hmax).1).inter
      (isConvexPolyhedron_dotOrthogonal L)
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hP_ne, hP_comp, hP_poly⟩).2

/-- **Bounded lattice perturbation stability**: if `halfspaceInter a c` is bounded and nonempty with
`[Finite m]`, then for all sufficiently small row-wise perturbations `(a', c')`,
`halfspaceInter a' c'` remains bounded and contains no new points of `affineLattice b`. -/
theorem exists_pos_perturbed_halfspaceInter_inter_affineLattice_subset
    {m : Type*} [Finite m] {n : ℕ} {b : Fin n → ℝ}
    {a : m → Fin n → ℝ} {c : m → ℝ}
    (hbdd : Bornology.IsBounded (halfspaceInter a c))
    (hne : (halfspaceInter a c).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (a' : m → Fin n → ℝ) (c' : m → ℝ),
        (∀ i, ‖a' i - a i‖ ≤ δ) → (∀ i, |c' i - c i| ≤ δ) →
        Bornology.IsBounded (halfspaceInter a' c') ∧
          halfspaceInter a' c' ∩ affineLattice b ⊆ halfspaceInter a c ∩ affineLattice b := by
  set K := halfspaceInter a c
  have hthick_bdd : Bornology.IsBounded (Metric.thickening 1 K) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hbdd
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1 + R)).subset fun x hx ↦ ?_
    obtain ⟨y, hyK, hdist⟩ := Metric.mem_thickening_iff.mp hx
    exact (dist_triangle x y 0).trans (add_le_add hdist.le (hR hyK))
  have hlat_fin : (Metric.thickening 1 K ∩ affineLattice b).Finite :=
    finite_inter_of_isBounded_of_pairwise_dist_ge hthick_bdd zero_lt_one fun x hx y hy hxy ↦ by
      obtain ⟨z₁, rfl⟩ := mem_affineLattice_iff.mp hx
      obtain ⟨z₂, rfl⟩ := mem_affineLattice_iff.mp hy
      obtain ⟨j, hj⟩ : ∃ j : Fin n, z₁ j ≠ z₂ j :=
        by_contra fun hall ↦ by push Not at hall; exact hxy (by rw [funext hall])
      have hge1 : (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
      calc (1 : ℝ) ≤ |(z₁ j : ℝ) - (z₂ j : ℝ)| := hge1
        _ = ‖(b + intCastVec z₁ - (b + intCastVec z₂)) j‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖(b + intCastVec z₁) - (b + intCastVec z₂)‖ := norm_le_pi_norm _ j
        _ = dist (b + intCastVec z₁) (b + intCastVec z₂) := (dist_eq_norm _ _).symm
  let B : Set (Fin n → ℝ) := (Metric.thickening 1 K ∩ affineLattice b) \ K
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_dist_ge_of_finite_disjoint_isClosed hlat_fin.sdiff
    (isClosed_halfspaceInter a c) (fun _ hs ↦ hs.2)
  let ε : ℝ := min 1 r
  have hε_pos : 0 < ε := lt_min zero_lt_one hr_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_perturbed_halfspaceInter_subset hbdd hne hε_pos
  refine ⟨δ, hδ_pos, fun a' c' ha' hc' ↦ ?_⟩
  obtain ⟨hbdd', hsub'⟩ := hδ a' c' ha' hc'
  refine ⟨hbdd', fun s ⟨hsK', hs_lat⟩ ↦ ⟨by_contra fun hs_notK ↦ ?_, hs_lat⟩⟩
  have hs_thick_ε : s ∈ Metric.thickening ε K := hsub' hsK'
  obtain ⟨x, hxK, hdist⟩ := Metric.mem_thickening_iff.mp hs_thick_ε
  have hsB : s ∈ B := ⟨⟨Metric.thickening_mono (min_le_left 1 r) K hs_thick_ε, hs_lat⟩, hs_notK⟩
  exact not_lt_of_ge ((min_le_right 1 r).trans (hr_le s hsB x hxK)) hdist

end MainTheorems

/-! ### 5. Nontrivial separation witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def unitStripRowsFinTwo : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if j = 0 then (if i = 0 then -1 else 1) else 0

private def unitStripRhsFinTwo : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else 1

private lemma unitStrip_irredundant :
    IsIrredundantHalfspaceRep unitStripRowsFinTwo unitStripRhsFinTwo := by
  refine ⟨fun i h0 ↦ ?_, ⟨![1 / 2, 0], fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> (have := congrFun h0 0; norm_num [unitStripRowsFinTwo] at this)
  · fin_cases i <;> norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two]
  · fin_cases i
    · refine ⟨![0, 0], by norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct,
        Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, 0], by norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct,
        Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two]

private lemma unitStrip_isMaximalLatticeFreeConvex :
    IsMaximalLatticeFreeConvex (affineLattice (0 : Fin 2 → ℝ))
      (halfspaceInter unitStripRowsFinTwo unitStripRhsFinTwo) := by
  refine isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points unitStrip_irredundant ?_ ?_
  · rw [isLatticeFreeOn_iff, interior_halfspaceInter_eq unitStrip_irredundant.2.1,
      Set.disjoint_left]
    intro x hx hlat
    obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
    have h0 := hx 0; have h1 := hx 1
    norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two] at h0 h1
    have hgt : (0 : ℤ) < z 0 := by exact_mod_cast h0
    have hlt : z 0 < (1 : ℤ) := by exact_mod_cast h1
    omega
  · intro i; fin_cases i
    · refine ⟨![0, 0], (mem_intrinsicInterior_halfspaceFacet_iff unitStrip_irredundant 0).mpr
        ⟨by norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩, mem_affineLattice_iff.mpr ⟨0, by ext k; fin_cases k <;> simp⟩⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, 0], (mem_intrinsicInterior_halfspaceFacet_iff unitStrip_irredundant 1).mpr
        ⟨by norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two],
          fun j hj ↦ ?_⟩, mem_affineLattice_iff.mpr ⟨![1, 0], by ext k; fin_cases k <;> simp⟩⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two]

/-- Positive witness on `Fin 2 → ℝ`: the vertical unit strip `[0, 1] × ℝ` is `ℤ²`-free. -/
theorem exists_isLatticeFreeOn_fin_two :
    ∃ K : Set (Fin 2 → ℝ), IsLatticeFreeOn (affineLattice (0 : Fin 2 → ℝ)) K :=
  ⟨halfspaceInter unitStripRowsFinTwo unitStripRhsFinTwo,
    unitStrip_isMaximalLatticeFreeConvex.isLatticeFreeOn⟩

/-- Negative witness on `Fin 2 → ℝ`: `Set.univ` contains `0 ∈ ℤ²` in its interior and is not
`ℤ²`-free. -/
theorem exists_not_isLatticeFreeOn_fin_two :
    ∃ K : Set (Fin 2 → ℝ), ¬ IsLatticeFreeOn (affineLattice (0 : Fin 2 → ℝ)) K :=
  ⟨Set.univ, fun h ↦ Set.disjoint_left.mp h (by rw [interior_univ]; trivial)
    (self_mem_affineLattice 0)⟩

/-- Positive witness on `Fin 2 → ℝ`: the vertical unit strip `[0, 1] × ℝ` is a maximal `ℤ²`-free
convex set. -/
theorem exists_isMaximalLatticeFreeConvex_fin_two :
    ∃ K : Set (Fin 2 → ℝ), IsMaximalLatticeFreeConvex (affineLattice (0 : Fin 2 → ℝ)) K :=
  ⟨halfspaceInter unitStripRowsFinTwo unitStripRhsFinTwo, unitStrip_isMaximalLatticeFreeConvex⟩

/-- Negative witness on `Fin 2 → ℝ`: the half-width strip `[0, 1/2] × ℝ` is convex and `ℤ²`-free,
yet fails `IsMaximalLatticeFreeConvex` because it is strictly contained in `[0, 1] × ℝ`. -/
theorem exists_not_isMaximalLatticeFreeConvex_fin_two :
    ∃ K : Set (Fin 2 → ℝ), Convex ℝ K ∧ IsLatticeFreeOn (affineLattice (0 : Fin 2 → ℝ)) K ∧
      ¬ IsMaximalLatticeFreeConvex (affineLattice (0 : Fin 2 → ℝ)) K := by
  let K : Set (Fin 2 → ℝ) := halfspaceInter unitStripRowsFinTwo ![0, 1 / 2]
  have hsub : K ⊆ halfspaceInter unitStripRowsFinTwo unitStripRhsFinTwo := fun x hx ↦
    mem_halfspaceInter_iff.mpr fun i ↦ by
      have hxi := mem_halfspaceInter_iff.mp hx i
      fin_cases i
      · simpa [unitStripRhsFinTwo] using hxi
      · have h1 : unitStripRowsFinTwo 1 ⬝ᵥ x ≤ 1 / 2 := by simpa using hxi
        have h2 : unitStripRhsFinTwo 1 = 1 := by simp [unitStripRhsFinTwo]
        change unitStripRowsFinTwo 1 ⬝ᵥ x ≤ unitStripRhsFinTwo 1; linarith
  refine ⟨K, convex_halfspaceInter _ _,
    unitStrip_isMaximalLatticeFreeConvex.isLatticeFreeOn.mono_set hsub, fun hmax ↦ ?_⟩
  have heq := hmax.eq_of_subset unitStrip_isMaximalLatticeFreeConvex.convex
    unitStrip_isMaximalLatticeFreeConvex.isLatticeFreeOn hsub
  have h1mem : (![1, 0] : Fin 2 → ℝ) ∈ halfspaceInter unitStripRowsFinTwo unitStripRhsFinTwo := by
    rw [mem_halfspaceInter_iff]; intro i
    fin_cases i <;> norm_num [unitStripRowsFinTwo, unitStripRhsFinTwo, dotProduct, Fin.sum_univ_two]
  have h1le := mem_halfspaceInter_iff.mp (heq ▸ h1mem) 1
  norm_num [unitStripRowsFinTwo, dotProduct, Fin.sum_univ_two] at h1le

end Witnesses

end Optimization.LatticeFree
