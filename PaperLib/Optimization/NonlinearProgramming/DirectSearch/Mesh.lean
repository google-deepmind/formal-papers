module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Positive Spanning Sets, Integer-Lattice Meshes, and MADS Mesh-Size Geometry

Foundational convex-cone, integer-lattice, and norm geometry for Mesh Adaptive Direct Search
(MADS) and general direct-search algorithms:

1. **Positive spanning sets and lists**: defined directly via Mathlib's `PointedCone.hull ℝ`,
   with monotonicity, invariance under linear equivalences and invertible matrices, the
   acute-direction property (`0 < ⟪v, d⟫_ℝ`) in real inner product spaces, the sharp cardinality
   lower bound `Module.finrank ℝ E + 1 ≤ D.ncard` whenever `0 < Module.finrank ℝ E`, and concrete
   Euclidean bases `signedBasisSet`/`signedBasisList` (`2n` vectors) and
   `minimalPositiveBasisSet`/`minimalPositiveBasisList` (`n + 1` vectors).
2. **Integer-lattice meshes and supremum norms**: integer vector embedding `intVecCast`,
   generator-transformed meshes `latticeMesh x δ G`, self-membership and shift invariance,
   nested refinement and strict refinement under nonzero integer division, common rational-mesh
   refinement for finite step-size families, the vector supremum norm `supNorm`, and the induced
   matrix $L^\infty$ norm `matrixLinftyNorm` with submultiplicative action bound.
3. **MADS mesh-size law**: the piecewise mesh-size function `madsMeshSize Δ = min Δ (Δ ^ 2)`,
   sign/regime characterizations, monotonicity and strict monotonicity on $[0, \infty)$,
   vanishing ratio `madsMeshSize Δ / Δ → 0` as `Δ → 0⁺`, and power-ladder mesh nesting
   for integer powers of an integer base `k ≥ 1`.

## Main declarations

- `PaperLib.DirectSearch.IsPositiveSpanningSet`, `PaperLib.DirectSearch.IsPositiveSpanningList`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.exists_inner_pos`,
  `PaperLib.DirectSearch.IsPositiveSpanningSet.finrank_add_one_le_ncard`,
  `PaperLib.DirectSearch.signedBasisSet`, `PaperLib.DirectSearch.signedBasisList`,
  `PaperLib.DirectSearch.minimalPositiveBasisSet`,
  `PaperLib.DirectSearch.minimalPositiveBasisList`,
  `PaperLib.DirectSearch.isPositiveSpanningSet_image_toEuclideanLin`.
- `PaperLib.DirectSearch.intVecCast`, `PaperLib.DirectSearch.latticeMesh`,
  `PaperLib.DirectSearch.self_mem_latticeMesh`, `PaperLib.DirectSearch.latticeMesh_eq_of_mem`,
  `PaperLib.DirectSearch.latticeMesh_subset_div_int`,
  `PaperLib.DirectSearch.latticeMesh_ssubset_div_int`,
  `PaperLib.DirectSearch.latticeMesh_div_rat_subset`,
  `PaperLib.DirectSearch.iUnion_latticeMesh_subset_common`.
- `PaperLib.DirectSearch.supNorm`, `PaperLib.DirectSearch.matrixLinftyNorm`,
  `PaperLib.DirectSearch.supNorm_toEuclideanLin_le`.
- `PaperLib.DirectSearch.madsMeshSize`, `PaperLib.DirectSearch.madsMeshSize_mono`,
  `PaperLib.DirectSearch.madsMeshSize_strictMonoOn`,
  `PaperLib.DirectSearch.tendsto_madsMeshSize_div_nhdsGT_zero`,
  `PaperLib.DirectSearch.latticeMesh_madsMeshSize_zpow_subset`.

## References

* Stéphane Alarie, Charles Audet, Paulin Jacquot, Sébastien Le Digabel, *Hierarchically
  constrained blackbox optimization*, arXiv:2111.13953 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.DirectSearch

open Filter
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Positive Spanning Sets and Lists -/

section PositiveSpanning

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A set `D : Set E` positively spans `E` when its pointed conical hull
`PointedCone.hull ℝ D` equals the entire space `⊤`. -/
def IsPositiveSpanningSet (D : Set E) : Prop :=
  PointedCone.hull ℝ D = ⊤

/-- Definitional unfolding of `PaperLib.DirectSearch.IsPositiveSpanningSet`. -/
theorem isPositiveSpanningSet_def (D : Set E) :
    IsPositiveSpanningSet D = (PointedCone.hull ℝ D = ⊤) := by rfl

/-- Equational characterization of `PaperLib.DirectSearch.IsPositiveSpanningSet`. -/
@[grind =]
theorem isPositiveSpanningSet_iff (D : Set E) :
    IsPositiveSpanningSet D ↔ PointedCone.hull ℝ D = ⊤ := Iff.rfl

/-- Characterization of positive spanning sets via membership in `PointedCone.hull ℝ D`. -/
theorem isPositiveSpanningSet_iff_mem_hull (D : Set E) :
    IsPositiveSpanningSet D ↔ ∀ v : E, v ∈ PointedCone.hull ℝ D := by
  rw [isPositiveSpanningSet_iff, Submodule.eq_top_iff']

/-- Every superset of a positive spanning set is a positive spanning set. -/
theorem IsPositiveSpanningSet.mono {D D' : Set E} (hD : IsPositiveSpanningSet D)
    (hsub : D ⊆ D') : IsPositiveSpanningSet D' := by
  rw [isPositiveSpanningSet_iff, eq_top_iff]
  rw [isPositiveSpanningSet_iff] at hD
  exact hD ▸ Submodule.span_mono hsub

/-- Positive spanning sets are preserved by `ℝ`-linear equivalences. -/
theorem IsPositiveSpanningSet.map_linearEquiv {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {D : Set E} (hD : IsPositiveSpanningSet D) (e : E ≃ₗ[ℝ] F) :
    IsPositiveSpanningSet (e '' D) := by
  rw [isPositiveSpanningSet_iff_mem_hull]
  intro y
  have hx : e.symm y ∈ PointedCone.hull ℝ D :=
    (isPositiveSpanningSet_iff_mem_hull D).mp hD (e.symm y)
  have himg : ∀ z : E, z ∈ PointedCone.hull ℝ D → e z ∈ PointedCone.hull ℝ (e '' D) := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ ↦ e z ∈ PointedCone.hull ℝ (e '' D))
      (fun d hd ↦ PointedCone.subset_hull ⟨d, hd, rfl⟩)
      (by rw [map_zero]; exact (PointedCone.hull ℝ (e '' D)).zero_mem)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact (PointedCone.hull ℝ (e '' D)).add_mem ha hb)
      (fun r a _ ha ↦ ?_) hz
    change e ((r : ℝ) • a) ∈ PointedCone.hull ℝ (e '' D)
    rw [map_smul]
    exact (PointedCone.hull ℝ (e '' D)).smul_mem r.val_nonneg ha
  simpa using himg (e.symm y) hx

/-- A list `L : List E` is a positive spanning list when its underlying set `{d | d ∈ L}` is a
positive spanning set of `E`. -/
def IsPositiveSpanningList (L : List E) : Prop :=
  IsPositiveSpanningSet {d : E | d ∈ L}

/-- Definitional unfolding of `PaperLib.DirectSearch.IsPositiveSpanningList`. -/
theorem isPositiveSpanningList_def (L : List E) :
    IsPositiveSpanningList L = IsPositiveSpanningSet {d : E | d ∈ L} := by rfl

/-- Characterization of `PaperLib.DirectSearch.IsPositiveSpanningList` via its underlying set. -/
@[grind =]
theorem isPositiveSpanningList_iff (L : List E) :
    IsPositiveSpanningList L ↔ IsPositiveSpanningSet {d : E | d ∈ L} := Iff.rfl

end Module

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Acute-direction coverage: for any positive spanning set `D` and nonzero `v : E`, some
direction `d ∈ D` makes a strictly positive inner product with `v`. -/
theorem IsPositiveSpanningSet.exists_inner_pos {D : Set E} (hD : IsPositiveSpanningSet D)
    {v : E} (hv : v ≠ 0) : ∃ d ∈ D, 0 < ⟪v, d⟫_ℝ := by
  by_contra h
  push Not at h
  have hnonpos : ∀ w : E, w ∈ PointedCone.hull ℝ D → ⟪v, w⟫_ℝ ≤ 0 := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ ↦ ⟪v, w⟫_ℝ ≤ 0)
      (fun d hd ↦ h d hd) (by simp) ?_ ?_ hw
    · intro a b _ _ ha hb
      rw [inner_add_right]
      exact add_nonpos ha hb
    · intro r a _ ha
      change ⟪v, (r : ℝ) • a⟫_ℝ ≤ 0
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos r.val_nonneg ha
  have hv_mem : v ∈ PointedCone.hull ℝ D := (isPositiveSpanningSet_iff_mem_hull D).mp hD v
  have hvv_le : ⟪v, v⟫_ℝ ≤ 0 := hnonpos v hv_mem
  have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  linarith

end InnerProduct

section CardinalityBound

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Any finite positive spanning set in a real vector space `E` with `0 < Module.finrank ℝ E`
has at least `Module.finrank ℝ E + 1` elements. -/
theorem IsPositiveSpanningSet.finrank_add_one_le_ncard {D : Set E}
    (hdim : 0 < Module.finrank ℝ E) (hfin : D.Finite) (hD : IsPositiveSpanningSet D) :
    Module.finrank ℝ E + 1 ≤ D.ncard := by
  classical
  have hspan : Submodule.span ℝ D = ⊤ :=
    eq_top_iff.mpr fun x _ ↦
      PointedCone.hull_le_span ℝ D ((isPositiveSpanningSet_iff_mem_hull D).mp hD x)
  have hle : Module.finrank ℝ E ≤ D.ncard := by
    calc
      Module.finrank ℝ E = Module.finrank ℝ ↥(⊤ : Submodule ℝ E) :=
        (Submodule.topEquiv (R := ℝ) (M := E)).finrank_eq.symm
      _ = Module.finrank ℝ ↥(Submodule.span ℝ D) :=
        (LinearEquiv.ofEq ⊤ (Submodule.span ℝ D) hspan.symm).finrank_eq
      _ ≤ D.ncard := finrank_span_le_ncard (R := ℝ) D hfin
  by_contra hlt
  push Not at hlt
  have hcard_le : D.ncard ≤ Module.finrank ℝ E := Nat.lt_succ_iff.mp hlt
  let S : Finset E := hfin.toFinset
  have hS_coe : (S : Set E) = D := hfin.coe_toFinset
  have hfcard : Fintype.card S ≤ Module.finrank ℝ E := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card D hfin]
    exact hcard_le
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : S → E)) := by
    rw [Subtype.range_coe_subtype]
    change ⊤ ≤ Submodule.span ℝ (S : Set E)
    rw [hS_coe]
    exact hspan.ge
  have hli : LinearIndependent ℝ ((↑) : S → E) :=
    linearIndependent_of_top_le_span_of_card_le_finrank htop hfcard
  have hne : D.Nonempty := (Set.ncard_pos hfin).mp (lt_of_lt_of_le hdim hle)
  let v : E := - ∑ d : S, (d : E)
  have hv : v ∈ PointedCone.hull ℝ D := (isPositiveSpanningSet_iff_mem_hull D).mp hD v
  obtain ⟨c, hc_supp, hc_nonneg, hcsum⟩ := PointedCone.mem_hull_set.mp hv
  have hsum_eq : ∑ d : S, c d.val • d.val = v := by
    rw [← hcsum, Finsupp.sum]
    have hsub : c.support ⊆ S := fun x hx ↦
      (Set.Finite.mem_toFinset hfin).mpr (hc_supp hx)
    rw [Finset.sum_subset hsub (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx])]
    exact Finset.sum_coe_sort S (fun x ↦ c x • x)
  have hzero : ∑ d : S, (c d.val + 1) • d.val = 0 := by
    simp_rw [add_smul, one_smul, Finset.sum_add_distrib, hsum_eq]
    exact neg_add_cancel _
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun d ↦ c d.val + 1) hzero
  obtain ⟨d₀, hd₀⟩ := hne
  have h0 := hcoeff ⟨d₀, (Set.Finite.mem_toFinset hfin).mpr hd₀⟩
  linarith [hc_nonneg d₀]

/-- `Finset` version of `IsPositiveSpanningSet.finrank_add_one_le_ncard`. -/
theorem IsPositiveSpanningSet.finrank_add_one_le_finset_card {S : Finset E}
    (hdim : 0 < Module.finrank ℝ E) (hS : IsPositiveSpanningSet (S : Set E)) :
    Module.finrank ℝ E + 1 ≤ S.card := by
  simpa [Set.ncard_coe_finset] using
    hS.finrank_add_one_le_ncard hdim S.finite_toSet

/-- `List` length lower bound for positive spanning lists when `0 < Module.finrank ℝ E`. -/
theorem IsPositiveSpanningList.finrank_add_one_le_length {L : List E}
    (hdim : 0 < Module.finrank ℝ E) (hL : IsPositiveSpanningList L) :
    Module.finrank ℝ E + 1 ≤ L.length := by
  classical
  have hset : (L.toFinset : Set E) = {d : E | d ∈ L} := by
    ext d
    simp
  have hS : IsPositiveSpanningSet (L.toFinset : Set E) := by
    rwa [hset]
  exact (hS.finrank_add_one_le_finset_card hdim).trans L.toFinset_card_le

end CardinalityBound

section EuclideanBases

/-- Euclidean specialization of `IsPositiveSpanningSet.finrank_add_one_le_ncard`. -/
theorem IsPositiveSpanningSet.add_one_le_ncard_euclideanSpace {n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hfin : D.Finite) (hD : IsPositiveSpanningSet D) :
    n + 1 ≤ D.ncard := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  simpa [finrank_euclideanSpace_fin] using hD.finrank_add_one_le_ncard hdim hfin

/-- Euclidean `Finset` specialization of `IsPositiveSpanningSet.finrank_add_one_le_ncard`. -/
theorem IsPositiveSpanningSet.add_one_le_finset_card_euclideanSpace {n : ℕ} (hn : 0 < n)
    {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hS : IsPositiveSpanningSet (S : Set (EuclideanSpace ℝ (Fin n)))) :
    n + 1 ≤ S.card := by
  simpa [Set.ncard_coe_finset] using
    hS.add_one_le_ncard_euclideanSpace hn (Finset.finite_toSet S)

/-- Euclidean `List` specialization of `IsPositiveSpanningList.finrank_add_one_le_length`. -/
theorem IsPositiveSpanningList.add_one_le_length_euclideanSpace {n : ℕ} (hn : 0 < n)
    {L : List (EuclideanSpace ℝ (Fin n))} (hL : IsPositiveSpanningList L) :
    n + 1 ≤ L.length := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  simpa [finrank_euclideanSpace_fin] using hL.finrank_add_one_le_length hdim

/-- Standard signed coordinate basis set `{±e_i}` in `EuclideanSpace ℝ (Fin n)`. -/
def signedBasisSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | ∃ i : Fin n, d = EuclideanSpace.single i 1 ∨ d = -EuclideanSpace.single i 1}

/-- Standard signed coordinate basis list `[e₀, …, e_{n-1}, -e₀, …, -e_{n-1}]` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def signedBasisList (n : ℕ) : List (EuclideanSpace ℝ (Fin n)) :=
  (List.finRange n).map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ++
    (List.finRange n).map (fun i ↦ -EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `PaperLib.DirectSearch.signedBasisList`. -/
theorem signedBasisList_def (n : ℕ) :
    signedBasisList n =
      (List.finRange n).map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ++
        (List.finRange n).map (fun i ↦ -EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- The length of `signedBasisList n` equals `2 * n`. -/
theorem length_signedBasisList (n : ℕ) : (signedBasisList n).length = 2 * n := by
  simp [signedBasisList, two_mul]

/-- Membership in `signedBasisList n` coincides with membership in `signedBasisSet n`. -/
theorem mem_signedBasisList_iff {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ signedBasisList n ↔ d ∈ signedBasisSet n := by
  simp only [signedBasisList, signedBasisSet, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

/-- The signed coordinate basis set `signedBasisSet n` positively spans `EuclideanSpace ℝ (Fin n)`
for every `n : ℕ` (including `n = 0`). -/
theorem isPositiveSpanningSet_signedBasisSet (n : ℕ) :
    IsPositiveSpanningSet (signedBasisSet n) := by
  rw [isPositiveSpanningSet_iff_mem_hull]
  intro v
  have hdecomp : v = ∑ i : Fin n,
      (max (v i) 0 • EuclideanSpace.single i (1 : ℝ) +
        max (-v i) 0 • (-EuclideanSpace.single i (1 : ℝ))) := by
    ext j
    have hj : (∑ i : Fin n, (max (v i) 0 * (if j = i then 1 else 0) +
        max (-v i) 0 * -(if j = i then 1 else 0))) =
        max (v j) 0 - max (-v j) 0 := by
      refine (Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)).trans ?_
      simp [sub_eq_add_neg]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.neg_apply, PiLp.single_apply]
    rw [hj]
    linarith [max_zero_sub_max_neg_zero_eq_self (v j)]
  rw [hdecomp]
  refine (PointedCone.hull ℝ (signedBasisSet n)).sum_mem fun i _ ↦ ?_
  refine (PointedCone.hull ℝ (signedBasisSet n)).add_mem ?_ ?_
  · exact (PointedCone.hull ℝ (signedBasisSet n)).smul_mem (le_max_right (v i) 0)
      (PointedCone.subset_hull ⟨i, Or.inl rfl⟩)
  · exact (PointedCone.hull ℝ (signedBasisSet n)).smul_mem (le_max_right (-v i) 0)
      (PointedCone.subset_hull ⟨i, Or.inr rfl⟩)

/-- The signed coordinate basis list `signedBasisList n` is a positive spanning list of
`EuclideanSpace ℝ (Fin n)` for every `n : ℕ` (including `n = 0`). -/
theorem isPositiveSpanningList_signedBasisList (n : ℕ) :
    IsPositiveSpanningList (signedBasisList n) := by
  rw [isPositiveSpanningList_iff]
  have hset : {d : EuclideanSpace ℝ (Fin n) | d ∈ signedBasisList n} = signedBasisSet n := by
    ext d
    exact mem_signedBasisList_iff d
  rw [hset]
  exact isPositiveSpanningSet_signedBasisSet n

/-- Minimal positive basis set `{e_i : i : Fin n} ∪ {-∑ i, e_i}` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minimalPositiveBasisSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  insert (-∑ i : Fin n, EuclideanSpace.single i (1 : ℝ))
    (Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-- Minimal positive basis list `[e₀, …, e_{n-1}, -∑ i, e_i]` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minimalPositiveBasisList (n : ℕ) : List (EuclideanSpace ℝ (Fin n)) :=
  (List.finRange n).map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ++
    [-∑ i : Fin n, EuclideanSpace.single i (1 : ℝ)]

/-- Definitional unfolding of `PaperLib.DirectSearch.minimalPositiveBasisList`. -/
theorem minimalPositiveBasisList_def (n : ℕ) :
    minimalPositiveBasisList n =
      (List.finRange n).map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ++
        [-∑ i : Fin n, EuclideanSpace.single i (1 : ℝ)] := by rfl

/-- Membership in `minimalPositiveBasisList n` coincides with membership in
`minimalPositiveBasisSet n`. -/
theorem mem_minimalPositiveBasisList_iff {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ minimalPositiveBasisList n ↔ d ∈ minimalPositiveBasisSet n := by
  simp only [minimalPositiveBasisList, minimalPositiveBasisSet, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_singleton, Set.mem_insert_iff, Set.mem_range]
  tauto

/-- `minimalPositiveBasisSet n` positively spans `EuclideanSpace ℝ (Fin n)`. -/
theorem isPositiveSpanningSet_minimalPositiveBasisSet (n : ℕ) :
    IsPositiveSpanningSet (minimalPositiveBasisSet n) := by
  rw [isPositiveSpanningSet_iff_mem_hull]
  intro v
  let β : ℝ := ∑ i : Fin n, max (-v i) 0
  have hβ : 0 ≤ β := Finset.sum_nonneg fun i _ ↦ le_max_right (-v i) 0
  have hcoeff : ∀ i : Fin n, 0 ≤ v i + β := fun i ↦ by
    have hi : -v i ≤ β :=
      (le_max_left (-v i) 0).trans (Finset.single_le_sum (fun j _ ↦ le_max_right (-v j) 0)
        (Finset.mem_univ i))
    linarith
  have hdecomp : v = β • (-∑ i : Fin n, EuclideanSpace.single i (1 : ℝ)) +
      ∑ i : Fin n, (v i + β) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    have hsum1 : (∑ i : Fin n, (if j = i then (1 : ℝ) else 0)) = 1 := by
      simp
    have hsum2 : (∑ i : Fin n, (v i + β) * (if j = i then 1 else 0)) = v j + β := by
      refine (Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)).trans ?_
      simp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.single_apply]
    rw [hsum1, hsum2]
    ring
  rw [hdecomp]
  refine (PointedCone.hull ℝ (minimalPositiveBasisSet n)).add_mem ?_ ?_
  · exact (PointedCone.hull ℝ (minimalPositiveBasisSet n)).smul_mem hβ
      (PointedCone.subset_hull (Set.mem_insert _ _))
  · refine (PointedCone.hull ℝ (minimalPositiveBasisSet n)).sum_mem fun i _ ↦ ?_
    exact (PointedCone.hull ℝ (minimalPositiveBasisSet n)).smul_mem (hcoeff i)
      (PointedCone.subset_hull (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- `minimalPositiveBasisList n` is a positive spanning list of `EuclideanSpace ℝ (Fin n)`. -/
theorem isPositiveSpanningList_minimalPositiveBasisList (n : ℕ) :
    IsPositiveSpanningList (minimalPositiveBasisList n) := by
  rw [isPositiveSpanningList_iff]
  have hset :
      {d : EuclideanSpace ℝ (Fin n) | d ∈ minimalPositiveBasisList n} =
        minimalPositiveBasisSet n := by
    ext d
    exact mem_minimalPositiveBasisList_iff d
  rw [hset]
  exact isPositiveSpanningSet_minimalPositiveBasisSet n

/-- The cardinality of `minimalPositiveBasisSet n` equals `n + 1`. -/
theorem ncard_minimalPositiveBasisSet (n : ℕ) : (minimalPositiveBasisSet n).ncard = n + 1 := by
  have hinj : Function.Injective (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
    intro i j hij
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hij
    simp only [PiLp.single_apply] at h
    by_contra hne
    simp [hne] at h
  have hnot :
      (-∑ i : Fin n, EuclideanSpace.single i (1 : ℝ)) ∉
        Set.range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
    rintro ⟨j, hj⟩
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hj
    simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    norm_num at h
  rw [minimalPositiveBasisSet, Set.ncard_insert_of_notMem hnot (Set.finite_range _),
    Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- The length of `minimalPositiveBasisList n` equals `n + 1`. -/
theorem length_minimalPositiveBasisList (n : ℕ) : (minimalPositiveBasisList n).length = n + 1 := by
  simp [minimalPositiveBasisList]

/-- Minimality of `minimalPositiveBasisSet n`: for `0 < n`, no finite positive spanning set of
`EuclideanSpace ℝ (Fin n)` has strictly fewer elements than `minimalPositiveBasisSet n`. -/
theorem ncard_minimalPositiveBasisSet_le {n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hfin : D.Finite) (hD : IsPositiveSpanningSet D) :
    (minimalPositiveBasisSet n).ncard ≤ D.ncard := by
  rw [ncard_minimalPositiveBasisSet n]
  exact hD.add_one_le_ncard_euclideanSpace hn hfin

/-- Invertible matrices (`IsUnit G.det`) preserve positive spanning sets under
`G.toEuclideanLin`. -/
theorem isPositiveSpanningSet_image_toEuclideanLin {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G.det) {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsPositiveSpanningSet D) :
    IsPositiveSpanningSet (G.toEuclideanLin '' D) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { __ := G.toEuclideanLin
      invFun := G⁻¹.toEuclideanLin
      left_inv := fun v ↦ by
        change (G⁻¹.toEuclideanLin ∘ₗ G.toEuclideanLin) v = v
        rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul G hG, Matrix.toLpLin_one,
          LinearMap.id_apply]
      right_inv := fun v ↦ by
        change (G.toEuclideanLin ∘ₗ G⁻¹.toEuclideanLin) v = v
        rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv G hG, Matrix.toLpLin_one,
          LinearMap.id_apply] }
  simpa [e] using hD.map_linearEquiv e

/-- Invertible matrices (`IsUnit G.det`) preserve positive spanning lists under
`List.map G.toEuclideanLin`. -/
theorem isPositiveSpanningList_map_toEuclideanLin {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G.det) {L : List (EuclideanSpace ℝ (Fin n))} (hL : IsPositiveSpanningList L) :
    IsPositiveSpanningList (L.map G.toEuclideanLin) := by
  rw [isPositiveSpanningList_iff] at hL ⊢
  have himg :
      {d : EuclideanSpace ℝ (Fin n) | d ∈ L.map G.toEuclideanLin} =
        G.toEuclideanLin '' {d : EuclideanSpace ℝ (Fin n) | d ∈ L} := by
    ext d
    simp
  rw [himg]
  exact isPositiveSpanningSet_image_toEuclideanLin hG hL

end EuclideanBases

end PositiveSpanning

/-! ### 2. Integer-Lattice Meshes and Supremum Norms -/

section LatticeMesh

/-- Embeds an integer grid vector `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
def intVecCast (n : ℕ) (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

/-- Coordinate evaluation of `PaperLib.DirectSearch.intVecCast`. -/
@[simp]
theorem intVecCast_apply (n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    intVecCast n z i = (z i : ℝ) := by rfl

/-- `intVecCast` maps the zero integer vector to `0`. -/
@[simp]
theorem intVecCast_zero (n : ℕ) : intVecCast n 0 = 0 := by
  ext i
  simp

private lemma intVecCast_add {n : ℕ} (z w : Fin n → ℤ) :
    intVecCast n (z + w) = intVecCast n z + intVecCast n w := by
  ext i
  simp

private lemma intVecCast_sub {n : ℕ} (z w : Fin n → ℤ) :
    intVecCast n (z - w) = intVecCast n z - intVecCast n w := by
  ext i
  simp

private lemma intVecCast_smul_int {n : ℕ} (k : ℤ) (z : Fin n → ℤ) :
    intVecCast n (fun i ↦ k * z i) = (k : ℝ) • intVecCast n z := by
  ext i
  simp

/-- The integer-lattice mesh `M(x, δ, G) = {x + δ • G z | z : Fin n → ℤ}` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def latticeMesh {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ z : Fin n → ℤ, y = x + δ • G.toEuclideanLin (intVecCast n z)}

/-- Definitional unfolding of `PaperLib.DirectSearch.latticeMesh`. -/
theorem latticeMesh_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) :
    latticeMesh x δ G = {y | ∃ z : Fin n → ℤ, y = x + δ • G.toEuclideanLin (intVecCast n z)} :=
  rfl

/-- Membership characterization for `PaperLib.DirectSearch.latticeMesh`. -/
@[grind =]
theorem mem_latticeMesh_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} :
    y ∈ latticeMesh x δ G ↔ ∃ z : Fin n → ℤ, y = x + δ • G.toEuclideanLin (intVecCast n z) :=
  Iff.rfl

/-- Every mesh contains its center point `x`. -/
theorem self_mem_latticeMesh {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) : x ∈ latticeMesh x δ G :=
  ⟨0, by simp⟩

/-- Shift invariance: centering the mesh at any mesh point `y ∈ latticeMesh x δ G` produces the
identical mesh `latticeMesh y δ G = latticeMesh x δ G`. -/
theorem latticeMesh_eq_of_mem {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hy : y ∈ latticeMesh x δ G) :
    latticeMesh y δ G = latticeMesh x δ G := by
  obtain ⟨z₀, rfl⟩ := hy
  ext w
  simp only [mem_latticeMesh_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z₀ + z, ?_⟩
    rw [intVecCast_add, map_add, smul_add, add_assoc]
  · rintro ⟨z, rfl⟩
    refine ⟨z - z₀, ?_⟩
    rw [intVecCast_sub, map_sub, smul_sub]
    abel

/-- Integer refinement: dividing the mesh resolution `δ` by a nonzero integer `k` contains the
original mesh `latticeMesh x δ G`. -/
theorem latticeMesh_subset_div_int {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) {k : ℤ} (hk : k ≠ 0) :
    latticeMesh x δ G ⊆ latticeMesh x (δ / (k : ℝ)) G := by
  rintro y ⟨z, rfl⟩
  refine ⟨fun i ↦ k * z i, ?_⟩
  rw [intVecCast_smul_int, map_smul, smul_smul, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hk)]

/-- Strict integer refinement: when `0 < n`, `G` is invertible (`IsUnit G.det`), `δ ≠ 0`, and
`2 ≤ |k|`, dividing `δ` by `k` strictly enlarges the lattice mesh. -/
theorem latticeMesh_ssubset_div_int {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : δ ≠ 0) {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    {k : ℤ} (hk : 2 ≤ |k|) :
    latticeMesh x δ G ⊂ latticeMesh x (δ / (k : ℝ)) G := by
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
  refine ssubset_iff_subset_ne.mpr ⟨latticeMesh_subset_div_int x δ G hk_ne, ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℤ := fun i ↦ if i = i₀ then 1 else 0
  let w : EuclideanSpace ℝ (Fin n) := x + (δ / (k : ℝ)) • G.toEuclideanLin (intVecCast n e₀)
  have hw_fine : w ∈ latticeMesh x (δ / (k : ℝ)) G := ⟨e₀, rfl⟩
  intro heq
  have hw_coarse : w ∈ latticeMesh x δ G := heq ▸ hw_fine
  obtain ⟨z, hz⟩ := hw_coarse
  have hlin : δ • G.toEuclideanLin (intVecCast n z) =
      (δ / (k : ℝ)) • G.toEuclideanLin (intVecCast n e₀) := add_left_cancel hz.symm
  have hinv : G⁻¹.toEuclideanLin (δ • G.toEuclideanLin (intVecCast n z)) =
      G⁻¹.toEuclideanLin ((δ / (k : ℝ)) • G.toEuclideanLin (intVecCast n e₀)) :=
    congrArg G⁻¹.toEuclideanLin hlin
  simp only [map_smul] at hinv
  have hcancel : ∀ u : EuclideanSpace ℝ (Fin n),
      G⁻¹.toEuclideanLin (G.toEuclideanLin u) = u := fun u ↦ by
    change (G⁻¹.toEuclideanLin ∘ₗ G.toEuclideanLin) u = u
    rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul G hG, Matrix.toLpLin_one,
      LinearMap.id_apply]
  rw [hcancel, hcancel] at hinv
  have hvec : intVecCast n z = (1 / (k : ℝ)) • intVecCast n e₀ := by
    have hinv' := congrArg (δ⁻¹ • ·) hinv
    simpa [smul_smul, hδ, div_eq_mul_inv, mul_left_comm] using hinv'
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) hvec
  simp only [intVecCast_apply, PiLp.smul_apply, smul_eq_mul, e₀, ↓reduceIte, Int.cast_one,
    mul_one] at hcoord
  have hk_real : ((k * z i₀ : ℤ) : ℝ) = (1 : ℤ) := by
    push_cast
    rw [hcoord, mul_one_div_cancel (Int.cast_ne_zero.mpr hk_ne)]
  have hk_int : k * z i₀ = 1 := Int.cast_injective hk_real
  have habs : |k| * |z i₀| = 1 := by
    rw [← abs_mul, hk_int, abs_one]
  have hle : |k| ≤ 1 := by
    have hzi_ne : z i₀ ≠ 0 := fun h ↦ by simp [h] at hk_int
    have hzi_pos : 1 ≤ |z i₀| := Int.one_le_abs hzi_ne
    nlinarith [abs_nonneg k]
  linarith

/-- Rational scaling refinement: for `0 < p` and `0 < q`, both `latticeMesh x δ G` and
`latticeMesh x (δ / ((p : ℝ) / (q : ℝ))) G` are contained in `latticeMesh x (δ / (p : ℝ)) G`. -/
theorem latticeMesh_div_rat_subset {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    latticeMesh x δ G ⊆ latticeMesh x (δ / (p : ℝ)) G ∧
      latticeMesh x (δ / ((p : ℝ) / (q : ℝ))) G ⊆ latticeMesh x (δ / (p : ℝ)) G := by
  refine ⟨latticeMesh_subset_div_int x δ G (Int.natCast_ne_zero.mpr hp.ne'), ?_⟩
  have hsub := latticeMesh_subset_div_int x (δ / ((p : ℝ) / (q : ℝ))) G
    (Int.natCast_ne_zero.mpr hq.ne')
  have heq : (δ / ((p : ℝ) / (q : ℝ))) / ((q : ℤ) : ℝ) = δ / (p : ℝ) := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [Int.cast_natCast]
    field_simp
  rwa [heq] at hsub

/-- Common rational refinement for any finite family of positive rational scalings
`δ_i = ((p i : ℝ) / q i) * δ₀`. -/
theorem iUnion_latticeMesh_subset_common {n : ℕ} {ι : Type*} (s : Finset ι)
    (x : EuclideanSpace ℝ (Fin n)) (δ₀ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (p q : ι → ℕ) (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i) :
    (⋃ i ∈ s, latticeMesh x (((p i : ℝ) / (q i : ℝ)) * δ₀) G) ⊆
      latticeMesh x (δ₀ / ∏ i ∈ s, (q i : ℝ)) G := by
  classical
  intro y hy
  rw [Set.mem_iUnion₂] at hy
  obtain ⟨i, hi, hyi⟩ := hy
  let Qi : ℕ := ∏ j ∈ s.erase i, q j
  have hQi_pos : 0 < Qi := Finset.prod_pos fun j hj ↦ hq j (Finset.mem_of_mem_erase hj)
  have hki_pos : 0 < p i * Qi := mul_pos (hp i hi) hQi_pos
  have hsub := latticeMesh_subset_div_int x (((p i : ℝ) / (q i : ℝ)) * δ₀) G
    (k := ((p i * Qi : ℕ) : ℤ)) (Int.natCast_ne_zero.mpr hki_pos.ne')
  have heq : (((p i : ℝ) / (q i : ℝ)) * δ₀) / (((p i * Qi : ℕ) : ℤ) : ℝ) =
      δ₀ / ∏ j ∈ s, (q j : ℝ) := by
    have hpi0 : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i hi).ne'
    have hqi0 : (q i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i hi).ne'
    have hQi0 : (Qi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQi_pos.ne'
    have hprod_eq : (∏ j ∈ s, (q j : ℝ)) = (q i : ℝ) * (Qi : ℝ) := by
      rw [← Nat.cast_prod, ← Finset.mul_prod_erase s q hi, Nat.cast_mul]
    rw [hprod_eq, Int.cast_natCast, Nat.cast_mul]
    field_simp
  rw [heq] at hsub
  exact hsub hyi

/-- Vector supremum norm `‖v‖_∞ = max_i |v i|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def supNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ := ‖v.ofLp‖

/-- Definitional unfolding of `PaperLib.DirectSearch.supNorm`. -/
theorem supNorm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : supNorm v = ‖v.ofLp‖ := by rfl

/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ supNorm v :=
  norm_nonneg v.ofLp

/-- Every coordinate satisfies `|v i| ≤ supNorm v`. -/
theorem abs_apply_le_supNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ supNorm v :=
  norm_le_pi_norm v.ofLp i

/-- For `0 ≤ r`, `supNorm v ≤ r` holds iff every coordinate satisfies `|v i| ≤ r`. -/
theorem supNorm_le_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    supNorm v ≤ r ↔ ∀ i : Fin n, |v i| ≤ r := by
  simpa [supNorm_def, Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg (x := v.ofLp) hr

/-- The supremum norm of `0` is `0`. -/
@[simp]
theorem supNorm_zero (n : ℕ) : supNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [supNorm_def]

/-- The supremum norm is invariant under negation. -/
@[simp]
theorem supNorm_neg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : supNorm (-v) = supNorm v := by
  simp [supNorm_def]

/-- Homogeneity of `supNorm` under scalar multiplication. -/
theorem supNorm_smul {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    supNorm (c • v) = |c| * supNorm v := by
  simpa [supNorm_def, Real.norm_eq_abs] using norm_smul c v.ofLp

/-- Supremum norm of a standard basis vector `EuclideanSpace.single i a`. -/
theorem supNorm_single {n : ℕ} (i : Fin n) (a : ℝ) :
    supNorm (EuclideanSpace.single i a) = |a| := by
  refine le_antisymm ((supNorm_le_iff (abs_nonneg a)).mpr fun j ↦ ?_) ?_
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simpa using abs_apply_le_supNorm (EuclideanSpace.single i a) i

/-- Induced matrix $L^\infty$ operator norm `max_i ∑ j, |G i j|` on `Matrix (Fin n) (Fin n) ℝ`
(`0` when `n = 0`). -/
noncomputable def matrixLinftyNorm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖G i j‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `PaperLib.DirectSearch.matrixLinftyNorm`. -/
theorem matrixLinftyNorm_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    matrixLinftyNorm G = ((Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖G i j‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- Nonnegativity of `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixLinftyNorm G :=
  NNReal.coe_nonneg _

/-- The identity matrix has `matrixLinftyNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1` for every
`n : ℕ` (`0` for `n = 0`, `1` for `0 < n`). -/
theorem matrixLinftyNorm_one_le (n : ℕ) :
    matrixLinftyNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  rw [matrixLinftyNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ by
    have hsum : (∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊) = 1 := by
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)).trans ?_
      · rw [Matrix.one_apply_ne (Ne.symm hji), nnNorm_zero]
      · rw [Matrix.one_apply_eq, nnNorm_one]
    exact hsum.le

/-- Operator norm bound: `supNorm (G.toEuclideanLin v) ≤ matrixLinftyNorm G * supNorm v`. -/
theorem supNorm_toEuclideanLin_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    supNorm (G.toEuclideanLin v) ≤ matrixLinftyNorm G * supNorm v := by
  refine (supNorm_le_iff (mul_nonneg (matrixLinftyNorm_nonneg G) (supNorm_nonneg v))).mpr ?_
  intro i
  change |∑ j : Fin n, G i j * v j| ≤ matrixLinftyNorm G * supNorm v
  have hrow : (∑ j : Fin n, |G i j|) ≤ matrixLinftyNorm G := by
    rw [matrixLinftyNorm_def]
    have hle : (∑ j : Fin n, ‖G i j‖₊) ≤
        Finset.univ.sup fun r : Fin n ↦ ∑ j : Fin n, ‖G r j‖₊ :=
      Finset.le_sup (f := fun r : Fin n ↦ ∑ j : Fin n, ‖G r j‖₊) (Finset.mem_univ i)
    simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle
  calc
    |∑ j : Fin n, G i j * v j|
        ≤ ∑ j : Fin n, |G i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |G i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin n, |G i j| * supNorm v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_apply_le_supNorm v j)
          (abs_nonneg (G i j))
    _ = (∑ j : Fin n, |G i j|) * supNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixLinftyNorm G * supNorm v :=
        mul_le_mul_of_nonneg_right hrow (supNorm_nonneg v)

/-- Every direction in `signedBasisSet n` has supremum norm at most `1`. -/
theorem supNorm_le_one_of_mem_signedBasisSet {n : ℕ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ signedBasisSet n) : supNorm d ≤ 1 := by
  rcases hd with ⟨i, rfl | rfl⟩
  · rw [supNorm_single, abs_one]
  · rw [supNorm_neg, supNorm_single, abs_one]

/-- Every direction in `minimalPositiveBasisSet n` has supremum norm at most `1`. -/
theorem supNorm_le_one_of_mem_minimalPositiveBasisSet {n : ℕ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ minimalPositiveBasisSet n) : supNorm d ≤ 1 := by
  rcases hd with rfl | ⟨i, rfl⟩
  · rw [supNorm_neg]
    refine (supNorm_le_iff zero_le_one).mpr fun j ↦ ?_
    simp [WithLp.ofLp_sum]
  · rw [supNorm_single, abs_one]

/-- Every direction in `signedBasisSet n` is an integer grid vector `intVecCast n z`. -/
theorem mem_intVecCast_of_mem_signedBasisSet {n : ℕ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ signedBasisSet n) : ∃ z : Fin n → ℤ, d = intVecCast n z := by
  rcases hd with ⟨i, rfl | rfl⟩
  · refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
    ext j; by_cases h : j = i <;> simp [h]
  · refine ⟨fun j ↦ if j = i then -1 else 0, ?_⟩
    ext j; by_cases h : j = i <;> simp [h]

/-- Every direction in `minimalPositiveBasisSet n` is an integer grid vector `intVecCast n z`. -/
theorem mem_intVecCast_of_mem_minimalPositiveBasisSet {n : ℕ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ minimalPositiveBasisSet n) : ∃ z : Fin n → ℤ, d = intVecCast n z := by
  rcases hd with rfl | ⟨i, rfl⟩
  · refine ⟨fun _ ↦ -1, ?_⟩
    ext j
    simp [WithLp.ofLp_sum]
  · refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
    ext j; by_cases h : j = i <;> simp [h]

end LatticeMesh

/-! ### 3. MADS Mesh-Size Law -/

section MadsMeshSize

/-- The MADS mesh-size function `δ(Δ) = min Δ (Δ ^ 2)`. -/
def madsMeshSize (Δ : ℝ) : ℝ := min Δ (Δ ^ 2)

/-- Definitional unfolding of `PaperLib.DirectSearch.madsMeshSize`. -/
theorem madsMeshSize_def (Δ : ℝ) : madsMeshSize Δ = min Δ (Δ ^ 2) := by rfl

/-- `madsMeshSize 0 = 0`. -/
@[simp]
theorem madsMeshSize_zero : madsMeshSize 0 = 0 := by simp [madsMeshSize]

/-- `madsMeshSize 1 = 1`. -/
@[simp]
theorem madsMeshSize_one : madsMeshSize 1 = 1 := by simp [madsMeshSize]

/-- Positivity characterization: `0 < madsMeshSize Δ ↔ 0 < Δ`. -/
theorem madsMeshSize_pos_iff (Δ : ℝ) : 0 < madsMeshSize Δ ↔ 0 < Δ := by
  rw [madsMeshSize_def, lt_min_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, sq_pos_of_pos h⟩⟩

/-- For negative `Δ`, `madsMeshSize Δ = Δ`. -/
theorem madsMeshSize_eq_of_neg {Δ : ℝ} (hΔ : Δ < 0) : madsMeshSize Δ = Δ := by
  rw [madsMeshSize_def, min_eq_left]
  exact hΔ.le.trans (sq_nonneg Δ)

/-- `madsMeshSize` is monotone nondecreasing on `ℝ`. -/
theorem madsMeshSize_mono : Monotone madsMeshSize := by
  intro a b hab
  rw [madsMeshSize_def, madsMeshSize_def]
  by_cases ha : a ≤ 0
  · refine min_le_of_left_le ?_
    exact le_min hab (ha.trans (sq_nonneg b))
  · push Not at ha
    exact min_le_min hab (by nlinarith)

/-- `madsMeshSize` is strictly increasing on `[0, ∞)`. -/
theorem madsMeshSize_strictMonoOn : StrictMonoOn madsMeshSize (Set.Ici 0) := by
  intro a ha b _hb hab
  rw [madsMeshSize_def, madsMeshSize_def, lt_min_iff]
  have ha0 : 0 ≤ a := ha
  exact ⟨(min_le_left a (a ^ 2)).trans_lt hab,
    (min_le_right a (a ^ 2)).trans_lt (by nlinarith)⟩

/-- Everywhere on `ℝ`, `madsMeshSize Δ ≤ Δ`. -/
theorem madsMeshSize_le (Δ : ℝ) : madsMeshSize Δ ≤ Δ :=
  min_le_left Δ (Δ ^ 2)

/-- For `1 ≤ Δ`, `madsMeshSize Δ = Δ`. -/
theorem madsMeshSize_eq_self_of_one_le {Δ : ℝ} (hΔ : 1 ≤ Δ) : madsMeshSize Δ = Δ :=
  min_eq_left (by nlinarith)

/-- For `Δ ∈ (0, 1)`, `madsMeshSize Δ = Δ ^ 2`. -/
theorem madsMeshSize_eq_sq_of_mem_Ioo {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo 0 1) :
    madsMeshSize Δ = Δ ^ 2 :=
  min_eq_right (by nlinarith [hΔ.1, hΔ.2])

/-- For `Δ ∈ (0, 1)`, `madsMeshSize Δ < Δ`. -/
theorem madsMeshSize_lt_of_mem_Ioo {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo 0 1) :
    madsMeshSize Δ < Δ := by
  rw [madsMeshSize_eq_sq_of_mem_Ioo hΔ]
  nlinarith [hΔ.1, hΔ.2]

/-- As `Δ → 0⁺`, the mesh-to-frame ratio `madsMeshSize Δ / Δ` converges to `0`. -/
theorem tendsto_madsMeshSize_div_nhdsGT_zero :
    Tendsto (fun Δ : ℝ ↦ madsMeshSize Δ / Δ) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun Δ : ℝ ↦ madsMeshSize Δ / Δ) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with Δ hΔ
    rw [madsMeshSize_eq_sq_of_mem_Ioo hΔ, sq, mul_div_cancel_right₀ Δ hΔ.1.ne', id_eq]
  exact Tendsto.congr' hev.symm continuousWithinAt_id

/-- Power-ladder nesting: for any integer base `k ≥ 1` and exponents `j₂ ≤ j₁` in `ℤ`,
`latticeMesh x (madsMeshSize (k ^ j₁)) G ⊆ latticeMesh x (madsMeshSize (k ^ j₂)) G`. -/
theorem latticeMesh_madsMeshSize_zpow_subset {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (G : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) {j₁ j₂ : ℤ} (hj : j₂ ≤ j₁) :
    latticeMesh x (madsMeshSize ((k : ℝ) ^ j₁)) G ⊆
      latticeMesh x (madsMeshSize ((k : ℝ) ^ j₂)) G := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hmads_zpow : ∀ j : ℤ, madsMeshSize ((k : ℝ) ^ j) = (k : ℝ) ^ (min j (2 * j)) := by
    intro j
    rw [madsMeshSize_def, ← zpow_natCast ((k : ℝ) ^ j) 2, ← zpow_mul]
    have hpow_mul : j * (2 : ℕ) = 2 * j := mul_comm j 2
    rw [hpow_mul]
    exact (zpow_right_mono₀ hk_real).map_min.symm
  rw [hmads_zpow j₁, hmads_zpow j₂]
  have hmin_le : min j₂ (2 * j₂) ≤ min j₁ (2 * j₁) := le_min
    ((min_le_left _ _).trans hj)
    ((min_le_right _ _).trans (by omega))
  have hdiff_nonneg : 0 ≤ min j₁ (2 * j₁) - min j₂ (2 * j₂) := sub_nonneg.mpr hmin_le
  lift min j₁ (2 * j₁) - min j₂ (2 * j₂) to ℕ using hdiff_nonneg with e he
  have hkpow_ne : ((k ^ e : ℕ) : ℤ) ≠ 0 := by
    have : 0 < k ^ e := pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) e
    exact Int.natCast_ne_zero.mpr this.ne'
  have hsub := latticeMesh_subset_div_int x ((k : ℝ) ^ min j₁ (2 * j₁)) G hkpow_ne
  have heq : (k : ℝ) ^ min j₁ (2 * j₁) / (((k ^ e : ℕ) : ℤ) : ℝ) =
      (k : ℝ) ^ min j₂ (2 * j₂) := by
    have hexp : min j₁ (2 * j₁) = min j₂ (2 * j₂) + (e : ℤ) := by omega
    rw [hexp, zpow_add₀ hk_ne, zpow_natCast]
    push_cast
    exact mul_div_cancel_right₀ _ (pow_ne_zero e hk_ne)
  rwa [heq] at hsub

end MadsMeshSize

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` strict quadratic refinement witness: at center `!₂[0, 1]`
and `Δ = 1 / 2`, `madsMeshSize (1 / 2) = 1 / 4` strictly refines the unit mesh, with `!₂[1 / 4, 1]`
belonging to the refined mesh and lying outside the unit mesh. -/
private theorem fin2_latticeMesh_strict_refinement_witness :
    latticeMesh (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 1 ⊂
      latticeMesh (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) (madsMeshSize (1 / 2)) 1 ∧
      (!₂[1 / 4, 1] : EuclideanSpace ℝ (Fin 2)) ∈
        latticeMesh (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) (madsMeshSize (1 / 2)) 1 ∧
      (!₂[1 / 4, 1] : EuclideanSpace ℝ (Fin 2)) ∉
        latticeMesh (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 1 := by
  have hmads : madsMeshSize (1 / 2 : ℝ) = (1 : ℝ) / ((4 : ℤ) : ℝ) := by
    rw [madsMeshSize_eq_sq_of_mem_Ioo (by norm_num)]
    norm_num
  have hdet : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simp
  have hssub :
      latticeMesh (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 1 ⊂
        latticeMesh (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) (madsMeshSize (1 / 2)) 1 := by
    rw [hmads]
    exact latticeMesh_ssubset_div_int (by norm_num) !₂[0, 1] one_ne_zero hdet (k := 4)
      (by norm_num)
  refine ⟨hssub, ?_, ?_⟩
  · refine ⟨![1, 0], ?_⟩
    have hmads_eq : madsMeshSize (1 / 2 : ℝ) = 1 / 4 := by
      rw [madsMeshSize_eq_sq_of_mem_Ioo (by norm_num)]
      norm_num
    rw [hmads_eq]
    ext i
    fin_cases i <;> simp
  · rintro ⟨z, hz⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    simp only [Matrix.cons_val_zero, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, intVecCast_apply, one_mul, zero_add] at h0
    have hz4 : ((z 0 * 4 : ℤ) : ℝ) = (1 : ℤ) := by
      push_cast
      linarith
    have h4 : z 0 * 4 = 1 := Int.cast_injective hz4
    omega

/-- Sharpness witness for power-ladder nesting across `Δ = 1`: scaling a non-power base `Δ₀ = 3`
by `k = 2` yields `Δ₁ = 3 / 2 > 1` (`δ(3 / 2) = 3 / 2`) and `Δ₂ = 3 / 4 < 1` (`δ(3 / 4) = 9 / 16`),
where `!₂[3 / 2, 0]` lies in `latticeMesh 0 (madsMeshSize (3 / 2)) 1` but not in
`latticeMesh 0 (madsMeshSize (3 / 4)) 1`, so literal mesh nesting fails. -/
private theorem powerLadder_nonNesting_witness :
    (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        latticeMesh 0 (madsMeshSize (3 / 2)) 1 ∧
      (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        latticeMesh 0 (madsMeshSize (3 / 4)) 1 ∧
      ¬ latticeMesh (0 : EuclideanSpace ℝ (Fin 2)) (madsMeshSize (3 / 2)) 1 ⊆
        latticeMesh 0 (madsMeshSize (3 / 4)) 1 := by
  have h1 : madsMeshSize (3 / 2 : ℝ) = 3 / 2 :=
    madsMeshSize_eq_self_of_one_le (by norm_num)
  have h2 : madsMeshSize (3 / 4 : ℝ) = 9 / 16 := by
    rw [madsMeshSize_eq_sq_of_mem_Ioo (by norm_num)]
    norm_num
  have hmem :
      (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        latticeMesh 0 (madsMeshSize (3 / 2)) 1 := by
    refine ⟨![1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [h1]
  have hnmem :
      (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        latticeMesh 0 (madsMeshSize (3 / 4)) 1 := by
    rintro ⟨z, hz⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    simp only [Matrix.cons_val_zero, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul, intVecCast_apply, zero_add, h2] at h0
    have hint_real : ((3 * z 0 : ℤ) : ℝ) = (8 : ℤ) := by
      push_cast
      linarith
    have hint : 3 * z 0 = 8 := Int.cast_injective hint_real
    omega
  exact ⟨hmem, hnmem, fun hsub ↦ hnmem (hsub hmem)⟩

end Witnesses

end PaperLib.DirectSearch
