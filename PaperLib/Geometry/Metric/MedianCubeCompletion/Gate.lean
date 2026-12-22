module

public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Median
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Median Cube Sets, Gate Projections, and Cube-Chain Metric Realization

Foundational combinatorial and metric infrastructure for the piecewise-Euclidean geometric
realization of median-closed hypercube vertex subsets $V \subseteq \{0, 1\}^H$ over an arbitrary
coordinate index type `H : Type u` (living in `Type 0` whenever `H : Type`), proved under
standard Lean axioms:

- **Median cube sets and convex subsets** (`PaperLib.CubicalComplex.flipCoord`,
  `PaperLib.CubicalComplex.diffSet`, `PaperLib.CubicalComplex.activeCoords`,
  `PaperLib.CubicalComplex.IsMedianCubeSet`, `PaperLib.CubicalComplex.IsConvexIn`,
  `PaperLib.CubicalComplex.halfspace`, `PaperLib.CubicalComplex.carrier`,
  `PaperLib.CubicalComplex.hull`): isometric median-closed subsets of $\{0, 1\}^H$, closure under
  halfspaces, hyperplane carriers, and hyperplane convex hulls, and nonemptiness of active
  hyperplane carriers.
- **Combinatorial gate projections** (`PaperLib.CubicalComplex.convexGate`): unique
  Hamming-interval gates onto finite nonempty convex subsets, edge preservation under
  single-coordinate flips, and the constant-or-identity dichotomy on arbitrary subcubes.
- **Piecewise-Euclidean cube realization** (`PaperLib.CubicalComplex.MedianCubeSpace`): points in
  $[0, 1]^H$ with finite fractional support whose Boolean roundings lie in $V$, equipped with
  ambient $L^2$ distance `l2Dist`, common-cube relation `InSameCube`, cube-chain intrinsic metric
  `cubeChainDist`, and `MetricSpace` instance.
- **Gate retractions and isometric inclusions**
  (`PaperLib.CubicalComplex.MedianCubeSpace.gateRetract`,
  `PaperLib.CubicalComplex.MedianCubeSpace.isometry_incl`): $1$-Lipschitz retractions onto finite
  convex subcomplexes and isometric inclusions.

## Main declarations

- `PaperLib.CubicalComplex.flipCoord`, `PaperLib.CubicalComplex.diffSet`,
  `PaperLib.CubicalComplex.activeCoords`: single-coordinate flips, coordinate difference sets, and
  active hyperplanes.
- `PaperLib.CubicalComplex.IsMedianCubeSet`, `PaperLib.CubicalComplex.IsConvexIn`,
  `PaperLib.CubicalComplex.halfspace`, `PaperLib.CubicalComplex.carrier`,
  `PaperLib.CubicalComplex.hull`: median cube sets, Hamming-convex subsets, halfspaces, hyperplane
  carriers, and hyperplane convex hulls.
- `PaperLib.CubicalComplex.convexGate`: unique combinatorial gate projection onto a finite nonempty
  convex subset, with `convexGate_flipCoord_ne`, `convexGate_flipCoord_self`, and
  `convexGate_subcube_dichotomy`.
- `PaperLib.CubicalComplex.MedianCubeSpace`, `PaperLib.CubicalComplex.MedianCubeSpace.l2Dist`,
  `PaperLib.CubicalComplex.MedianCubeSpace.InSameCube`,
  `PaperLib.CubicalComplex.MedianCubeSpace.IsCubeChain`,
  `PaperLib.CubicalComplex.MedianCubeSpace.chainLength`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeChainDist`,
  `PaperLib.CubicalComplex.MedianCubeSpace.instMetricSpace`: piecewise-Euclidean cube realization
  and its cube-chain metric.
- `PaperLib.CubicalComplex.MedianCubeSpace.incl`,
  `PaperLib.CubicalComplex.MedianCubeSpace.gateRetract`,
  `PaperLib.CubicalComplex.MedianCubeSpace.isometry_incl`: $1$-Lipschitz gate retractions and
  isometric subcomplex embeddings.

## References

- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- H.-J. Bandelt and V. Chepoi, *Metric graph theory and geometry: a survey*, Contemp. Math. 453
  (2008), 49–86.
- G. A. Niblo and L. D. Reeves, *The geometry of cube complexes and the complexity of their
  fundamental groups*, Topology 37 (1998), 621–633.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Set

namespace PaperLib.CubicalComplex

/-! ### Coordinate flips, difference sets, and median cube sets -/

section Combinatorics
universe u
variable {H : Type u}

/-- Flipping coordinate `h` of a Boolean vertex `v : H → Bool`. -/
@[expose] noncomputable def flipCoord (v : H → Bool) (h : H) : H → Bool :=
  fun h' ↦ @ite _ (h' = h) (Classical.propDecidable _) (!v h') (v h')

lemma flipCoord_def (v : H → Bool) (h : H) :
    flipCoord v h = fun h' ↦ @ite _ (h' = h) (Classical.propDecidable _) (!v h') (v h') := rfl

@[simp, grind =] theorem flipCoord_self (v : H → Bool) (h : H) :
    flipCoord v h h = !v h := by simp [flipCoord_def]

@[simp, grind =] theorem flipCoord_ne (v : H → Bool) {h h' : H} (hne : h' ≠ h) :
    flipCoord v h h' = v h' := by simp [flipCoord_def, hne]

@[simp] theorem flipCoord_flipCoord (v : H → Bool) (h : H) :
    flipCoord (flipCoord v h) h = v := by
  ext h'; by_cases hh : h' = h
  · subst hh; simp
  · simp [hh]

/-- The set of coordinates where two Boolean vertices `u, v : H → Bool` disagree. -/
@[expose] def diffSet (u v : H → Bool) : Set H := {h : H | u h ≠ v h}

lemma diffSet_def (u v : H → Bool) : diffSet u v = {h : H | u h ≠ v h} := rfl

@[simp, grind =] theorem mem_diffSet_iff {u v : H → Bool} {h : H} :
    h ∈ diffSet u v ↔ u h ≠ v h := Iff.rfl

@[simp] theorem diffSet_self (u : H → Bool) : diffSet u u = ∅ := by ext h; simp

theorem diffSet_comm (u v : H → Bool) : diffSet u v = diffSet v u := by ext h; simp [ne_comm]

theorem diffSet_eq_empty_iff {u v : H → Bool} : diffSet u v = ∅ ↔ u = v := by
  simp [Set.ext_iff, funext_iff]

theorem diffSet_flipCoord_self (u : H → Bool) (h : H) : diffSet u (flipCoord u h) = {h} := by
  ext h'; by_cases hh : h' = h
  · subst hh; simp
  · simp [hh]

theorem diffSet_flipCoord_of_mem {u v : H → Bool} {h : H} (hh : h ∈ diffSet u v) :
    diffSet (flipCoord u h) v = diffSet u v \ {h} := by
  ext h'; by_cases heq : h' = h
  · subst heq
    simp only [mem_diffSet_iff, flipCoord_self, mem_sdiff, mem_singleton_iff, not_true_eq_false,
      and_false, iff_false, not_not]
    rw [mem_diffSet_iff] at hh
    cases hu : u h' <;> cases hv : v h' <;> simp [hu, hv] at hh ⊢
  · simp [heq]

theorem diffSet_subset_union (u v w : H → Bool) : diffSet u w ⊆ diffSet u v ∪ diffSet v w := by
  intro h huw; by_contra hnot
  simp only [mem_union, mem_diffSet_iff, not_or, not_not] at hnot
  exact huw (hnot.1.trans hnot.2)

/-- The set of active coordinates (hyperplanes) separating at least two vertices of `V`. -/
@[expose] def activeCoords (V : Set (H → Bool)) : Set H := {h : H | ∃ u ∈ V, ∃ v ∈ V, u h ≠ v h}

lemma activeCoords_def (V : Set (H → Bool)) :
    activeCoords V = {h : H | ∃ u ∈ V, ∃ v ∈ V, u h ≠ v h} := rfl

@[grind =] theorem mem_activeCoords_iff {V : Set (H → Bool)} {h : H} :
    h ∈ activeCoords V ↔ ∃ u ∈ V, ∃ v ∈ V, u h ≠ v h := Iff.rfl

theorem activeCoords_mono {V W : Set (H → Bool)} (hVW : V ⊆ W) :
    activeCoords V ⊆ activeCoords W := fun _ ⟨u, hu, v, hv, hne⟩ ↦ ⟨u, hVW hu, v, hVW hv, hne⟩

/-- A vertex subset `V ⊆ {false, true} ^ H` is a median cube set if it is closed under the
coordinatewise Boolean median, any two vertices differ on finitely many coordinates, and every pair
of distinct vertices admits a single-coordinate flip moving closer inside `V`. -/
class IsMedianCubeSet (V : Set (H → Bool)) : Prop where
  /-- Closure under coordinatewise Boolean ternary median. -/
  isMedianClosed : Subcube.IsMedianClosed V
  /-- Any two vertices in `V` differ on finitely many coordinates. -/
  finite_diffSet : ∀ ⦃u v : H → Bool⦄, u ∈ V → v ∈ V → (diffSet u v).Finite
  /-- Every pair of distinct vertices admits a Hamming-1 neighbor in `V` reducing the difference. -/
  exists_flip_mem : ∀ ⦃u v : H → Bool⦄, u ∈ V → v ∈ V → u ≠ v →
    ∃ h : H, u h ≠ v h ∧ flipCoord u h ∈ V

/-- Characterization of `PaperLib.CubicalComplex.IsMedianCubeSet`. -/
theorem isMedianCubeSet_iff {V : Set (H → Bool)} :
    IsMedianCubeSet V ↔
      Subcube.IsMedianClosed V ∧
      (∀ ⦃u v : H → Bool⦄, u ∈ V → v ∈ V → (diffSet u v).Finite) ∧
      (∀ ⦃u v : H → Bool⦄, u ∈ V → v ∈ V → u ≠ v →
        ∃ h : H, u h ≠ v h ∧ flipCoord u h ∈ V) :=
  ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Every finite median cube set has finitely many active coordinates. -/
theorem finite_activeCoords_of_finite {V : Set (H → Bool)} [IsMedianCubeSet V]
    (hV : V.Finite) : (activeCoords V).Finite :=
  (hV.biUnion fun _ hu ↦ hV.biUnion fun _ hv ↦ IsMedianCubeSet.finite_diffSet hu hv).subset
    fun _ ⟨_, hu, _, hv, hne⟩ ↦ mem_biUnion hu (mem_biUnion hv hne)

/-- A subset `C ⊆ V` is Hamming-convex in `V` if every vertex of `V` agreeing with `u, v ∈ C` on
all coordinates where `u` and `v` agree also lies in `C`. -/
@[expose] def IsConvexIn (V C : Set (H → Bool)) : Prop :=
  ∀ ⦃u v w : H → Bool⦄, u ∈ C → v ∈ C → w ∈ V → (∀ h, u h = v h → w h = u h) → w ∈ C

lemma isConvexIn_def (V C : Set (H → Bool)) :
    IsConvexIn V C =
      (∀ ⦃u v w : H → Bool⦄, u ∈ C → v ∈ C → w ∈ V → (∀ h, u h = v h → w h = u h) → w ∈ C) := rfl

@[grind =] theorem isConvexIn_iff {V C : Set (H → Bool)} :
    IsConvexIn V C ↔
      ∀ ⦃u v w : H → Bool⦄, u ∈ C → v ∈ C → w ∈ V → (∀ h, u h = v h → w h = u h) → w ∈ C :=
  Iff.rfl

/-- Every Hamming-convex subset of a median cube set is itself a median cube set. -/
theorem IsMedianCubeSet.of_isConvexIn {V C : Set (H → Bool)} [IsMedianCubeSet V]
    (hCV : C ⊆ V) (hconv : IsConvexIn V C) : IsMedianCubeSet C where
  isMedianClosed _ _ _ hu hv hw :=
    hconv hu hv (IsMedianCubeSet.isMedianClosed (hCV hu) (hCV hv) (hCV hw))
      fun _ huv ↦ by simp [huv]
  finite_diffSet _ _ hu hv := IsMedianCubeSet.finite_diffSet (hCV hu) (hCV hv)
  exists_flip_mem _ _ hu hv hne := by
    obtain ⟨h, huhv, hflip⟩ := IsMedianCubeSet.exists_flip_mem (hCV hu) (hCV hv) hne
    refine ⟨h, huhv, hconv hu hv hflip fun h' heq ↦ ?_⟩
    have hne' : h' ≠ h := fun hhh ↦ huhv (hhh ▸ heq)
    simp [hne']

/-- The hyperplane halfspace `{v ∈ V | v h = b}`. -/
@[expose] def halfspace (V : Set (H → Bool)) (h : H) (b : Bool) : Set (H → Bool) :=
  {v ∈ V | v h = b}

lemma halfspace_def (V : Set (H → Bool)) (h : H) (b : Bool) :
    halfspace V h b = {v ∈ V | v h = b} := rfl

@[grind =] theorem mem_halfspace_iff {V : Set (H → Bool)} {h : H} {b : Bool}
    {v : H → Bool} : v ∈ halfspace V h b ↔ v ∈ V ∧ v h = b := Iff.rfl

theorem halfspace_subset (V : Set (H → Bool)) (h : H) (b : Bool) :
    halfspace V h b ⊆ V := fun _ hv ↦ hv.1

theorem isConvexIn_halfspace (V : Set (H → Bool)) (h : H) (b : Bool) :
    IsConvexIn V (halfspace V h b) :=
  fun _ _ _ hu hv hw hbet ↦ ⟨hw, (hbet h (hu.2.trans hv.2.symm)).trans hu.2⟩

theorem IsMedianCubeSet.halfspace {V : Set (H → Bool)} [IsMedianCubeSet V] (h : H) (b : Bool) :
    IsMedianCubeSet (halfspace V h b) :=
  IsMedianCubeSet.of_isConvexIn (halfspace_subset V h b) (isConvexIn_halfspace V h b)

/-- The hyperplane carrier `{v ∈ V | v h = false ∧ flipCoord v h ∈ V}` of edges crossing `h`. -/
@[expose] def carrier (V : Set (H → Bool)) (h : H) : Set (H → Bool) :=
  {v ∈ V | v h = false ∧ flipCoord v h ∈ V}

lemma carrier_def (V : Set (H → Bool)) (h : H) :
    carrier V h = {v ∈ V | v h = false ∧ flipCoord v h ∈ V} := rfl

@[grind =] theorem mem_carrier_iff {V : Set (H → Bool)} {h : H} {v : H → Bool} :
    v ∈ carrier V h ↔ v ∈ V ∧ v h = false ∧ flipCoord v h ∈ V := Iff.rfl

theorem carrier_subset_halfspace (V : Set (H → Bool)) (h : H) :
    carrier V h ⊆ halfspace V h false := fun _ hv ↦ ⟨hv.1, hv.2.1⟩

theorem carrier_subset (V : Set (H → Bool)) (h : H) : carrier V h ⊆ V := fun _ hv ↦ hv.1

/-- The hyperplane carrier is Hamming-convex in `V` whenever `V` is median-closed. -/
theorem isConvexIn_carrier {V : Set (H → Bool)} [IsMedianCubeSet V] (h : H) :
    IsConvexIn V (carrier V h) := by
  intro u v w hu hv hw hbet
  have hwh : w h = false := (hbet h (hu.2.1.trans hv.2.1.symm)).trans hu.2.1
  refine ⟨hw, hwh, ?_⟩
  have hmed : Subcube.median (flipCoord u h) (flipCoord v h) w = flipCoord w h := by
    ext h'
    by_cases hh : h' = h
    · subst hh; simp [hu.2.1, hv.2.1, hwh]
    · simp only [Subcube.median_apply, flipCoord_ne _ hh]
      by_cases huv : u h' = v h'
      · rw [huv, hbet h' huv, huv, Bool.median3_self_left]
      · cases hu' : u h' <;> cases hv' : v h' <;> simp [hu', hv'] at huv ⊢
  rw [← hmed]
  exact IsMedianCubeSet.isMedianClosed hu.2.2 hv.2.2 hw

theorem IsMedianCubeSet.carrier {V : Set (H → Bool)} [IsMedianCubeSet V] (h : H) :
    IsMedianCubeSet (carrier V h) :=
  IsMedianCubeSet.of_isConvexIn (carrier_subset V h) (isConvexIn_carrier h)

/-- Every active hyperplane of a median cube set has a nonempty carrier. -/
theorem nonempty_carrier_of_mem_activeCoords {V : Set (H → Bool)} [IsMedianCubeSet V] {h : H}
    (hh : h ∈ activeCoords V) : (carrier V h).Nonempty := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hne⟩ := hh
  have h01 : ∃ u ∈ V, ∃ v ∈ V, u h = false ∧ v h = true := by
    cases hu : u₀ h <;> cases hv : v₀ h
    · exact (hne (hu.trans hv.symm)).elim
    · exact ⟨u₀, hu₀, v₀, hv₀, hu, hv⟩
    · exact ⟨v₀, hv₀, u₀, hu₀, hv, hu⟩
    · exact (hne (hu.trans hv.symm)).elim
  obtain ⟨u₁, hu₁, v₁, hv₁, hu₁h, hv₁h⟩ := h01
  suffices ∀ n : ℕ, ∀ u ∈ V, ∀ v ∈ V, u h = false → v h = true →
      (diffSet u v).ncard = n → (carrier V h).Nonempty from
    this _ u₁ hu₁ v₁ hv₁ hu₁h hv₁h rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu v hv huh hvh hcard
    have huv : u ≠ v := fun heq ↦ by rw [heq, hvh] at huh; cases huh
    obtain ⟨h', huhv', hflip⟩ := IsMedianCubeSet.exists_flip_mem hu hv huv
    by_cases hh' : h' = h
    · subst hh'; exact ⟨u, hu, huh, hflip⟩
    · have hfin := IsMedianCubeSet.finite_diffSet hu hv
      have hlt : (diffSet (flipCoord u h') v).ncard < n := by
        rw [← hcard, diffSet_flipCoord_of_mem huhv', Set.ncard_sdiff_singleton_of_mem huhv']
        have hpos : 0 < (diffSet u v).ncard := (Set.ncard_pos hfin).2 ⟨h', huhv'⟩
        omega
      exact ih _ hlt (flipCoord u h') hflip v hv
        (by rw [flipCoord_ne _ (Ne.symm hh'), huh]) hvh rfl

/-- The hyperplane convex hull of `F` in `V`: empty if `F` is empty, and otherwise the set of all
vertices in `V` agreeing with every hyperplane constant on `F`. -/
@[expose] def hull (V F : Set (H → Bool)) : Set (H → Bool) :=
  {v ∈ V | F.Nonempty ∧ ∀ h : H, (∀ u ∈ F, ∀ w ∈ F, u h = w h) → ∀ u ∈ F, v h = u h}

lemma hull_def (V F : Set (H → Bool)) :
    hull V F =
      {v ∈ V | F.Nonempty ∧ ∀ h : H, (∀ u ∈ F, ∀ w ∈ F, u h = w h) → ∀ u ∈ F, v h = u h} := rfl

@[grind =] theorem mem_hull_iff {V F : Set (H → Bool)} {v : H → Bool} :
    v ∈ hull V F ↔
      v ∈ V ∧ F.Nonempty ∧ ∀ h : H, (∀ u ∈ F, ∀ w ∈ F, u h = w h) → ∀ u ∈ F, v h = u h := Iff.rfl

theorem hull_subset (V F : Set (H → Bool)) : hull V F ⊆ V := fun _ hv ↦ hv.1

theorem subset_hull {V F : Set (H → Bool)} (hFV : F ⊆ V) : F ⊆ hull V F :=
  fun u hu ↦ ⟨hFV hu, ⟨u, hu⟩, fun _ hconst w hw ↦ hconst u hu w hw⟩

theorem isConvexIn_hull (V F : Set (H → Bool)) : IsConvexIn V (hull V F) := by
  intro u v w hu hv hw hbet
  refine ⟨hw, hu.2.1, fun h hconst x hx ↦ ?_⟩
  rw [hbet h ((hu.2.2 h hconst x hx).trans (hv.2.2 h hconst x hx).symm)]
  exact hu.2.2 h hconst x hx

theorem IsMedianCubeSet.hull {V : Set (H → Bool)} [IsMedianCubeSet V] (F : Set (H → Bool)) :
    IsMedianCubeSet (hull V F) :=
  IsMedianCubeSet.of_isConvexIn (hull_subset V F) (isConvexIn_hull V F)

/-- The hyperplane convex hull of any finite subset of a median cube set is finite. -/
theorem finite_hull {V F : Set (H → Bool)} [IsMedianCubeSet V] (hFV : F ⊆ V) (hF : F.Finite) :
    (hull V F).Finite := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · have hemp : hull V ∅ = ∅ := by ext v; simp [mem_hull_iff]
    rw [hemp]; exact Set.finite_empty
  · let S : Set H := ⋃ u ∈ F, ⋃ v ∈ F, diffSet u v
    have hS : S.Finite :=
      hF.biUnion fun _ hu ↦ hF.biUnion fun _ hv ↦ IsMedianCubeSet.finite_diffSet (hFV hu) (hFV hv)
    have : Finite S := hS.to_subtype
    refine Set.Finite.of_finite_image (f :=
        fun (v : H → Bool) (h : S) ↦ v h.val) (Set.toFinite _) ?_
    intro v₁ hv₁ v₂ hv₂ heq; ext h
    by_cases hh : h ∈ S
    · exact congrFun heq ⟨h, hh⟩
    · have hconst : ∀ u ∈ F, ∀ w ∈ F, u h = w h := fun u hu w hw ↦
        by_contra fun hne ↦ hh (mem_biUnion hu (mem_biUnion hw hne))
      rw [hv₁.2.2 h hconst u₀ hu₀, hv₂.2.2 h hconst u₀ hu₀]

end Combinatorics

/-! ### Combinatorial gates on finite convex subsets -/

section ConvexGate
universe u
variable {H : Type u}

/-- Uniqueness of a Hamming-interval gate in `C`. -/
theorem eq_of_isConvexGate {C : Set (H → Bool)} {v g₁ g₂ : H → Bool}
    (hg₁ : g₁ ∈ C) (h₁ : ∀ u ∈ C, ∀ h : H, v h = u h → g₁ h = v h)
    (hg₂ : g₂ ∈ C) (h₂ : ∀ u ∈ C, ∀ h : H, v h = u h → g₂ h = v h) : g₁ = g₂ := by
  ext h; by_cases hv₂ : v h = g₂ h
  · rw [h₁ g₂ hg₂ h hv₂, hv₂]
  · by_cases hv₁ : v h = g₁ h
    · exact absurd (h₂ g₁ hg₁ h hv₁).symm hv₂
    · cases hv : v h <;> cases ha : g₁ h <;> cases hb : g₂ h <;> simp [hv, ha, hb] at hv₁ hv₂ ⊢

variable {V C : Set (H → Bool)} [IsMedianCubeSet V]
variable (hCV : C ⊆ V) (hC_fin : C.Finite) (hC_ne : C.Nonempty) (hconv : IsConvexIn V C)
include hCV hC_fin hC_ne hconv

/-- Existence of a Hamming-interval gate in any finite nonempty convex subset `C ⊆ V`. -/
theorem exists_convexGate {v : H → Bool} (hv : v ∈ V) :
    ∃ g ∈ C, ∀ u ∈ C, ∀ h : H, v h = u h → g h = v h := by
  classical
  let s : Finset (H → Bool) := hC_fin.toFinset
  have hs_ne : s.Nonempty := let ⟨u₀, hu₀⟩ := hC_ne; ⟨u₀, hC_fin.mem_toFinset.2 hu₀⟩
  obtain ⟨g, hgs, hmin⟩ := s.exists_min_image (fun u ↦ (diffSet v u).ncard) hs_ne
  have hgC : g ∈ C := hC_fin.mem_toFinset.1 hgs
  refine ⟨g, hgC, fun u hu h hvu ↦ ?_⟩
  let m := Subcube.median v g u
  have hmC : m ∈ C :=
    hconv hgC hu (IsMedianCubeSet.isMedianClosed hv (hCV hgC) (hCV hu)) fun _ hgu ↦ by simp [m, hgu]
  have hsub : diffSet v m ⊆ diffSet v g := fun _ hm' hvg ↦ hm' (by simp [m, hvg])
  have heq : diffSet v m = diffSet v g :=
    Set.eq_of_subset_of_ncard_le hsub (hmin m (hC_fin.mem_toFinset.2 hmC))
      (IsMedianCubeSet.finite_diffSet hv (hCV hgC))
  have hnotm : h ∉ diffSet v m := by simp [m, hvu]
  rw [heq, mem_diffSet_iff, not_not] at hnotm; exact hnotm.symm

/-- The unique combinatorial gate projection onto a finite nonempty convex subset `C ⊆ V`,
defaulting to `v` outside `V`. -/
@[expose] noncomputable def convexGate (v : H → Bool) : H → Bool :=
  @dite _ (v ∈ V) (Classical.propDecidable _)
    (fun hv ↦ (exists_convexGate hCV hC_fin hC_ne hconv hv).choose) (fun _ ↦ v)

lemma convexGate_def (v : H → Bool) :
    convexGate hCV hC_fin hC_ne hconv v =
      @dite _ (v ∈ V) (Classical.propDecidable _)
        (fun hv ↦ (exists_convexGate hCV hC_fin hC_ne hconv hv).choose) (fun _ ↦ v) := rfl

theorem convexGate_mem {v : H → Bool} (hv : v ∈ V) :
    convexGate hCV hC_fin hC_ne hconv v ∈ C := by
  rw [convexGate_def, dite_eq_left hv]
  exact (exists_convexGate hCV hC_fin hC_ne hconv hv).choose_spec.1

theorem convexGate_between {v u : H → Bool} (hv : v ∈ V) (hu : u ∈ C) {h : H} (hvu : v h = u h) :
    convexGate hCV hC_fin hC_ne hconv v h = v h := by
  rw [convexGate_def, dite_eq_left hv]
  exact (exists_convexGate hCV hC_fin hC_ne hconv hv).choose_spec.2 u hu h hvu

theorem convexGate_eq_self {v : H → Bool} (hv : v ∈ C) :
    convexGate hCV hC_fin hC_ne hconv v = v :=
  funext fun _ ↦ convexGate_between hCV hC_fin hC_ne hconv (hCV hv) hv rfl

/-- Flipping coordinate `h₀` does not change `convexGate` at any coordinate `h ≠ h₀`. -/
theorem convexGate_flipCoord_ne {u : H → Bool} {h₀ h : H} (hu : u ∈ V) (hu' : flipCoord u h₀ ∈ V)
    (hne : h ≠ h₀) :
    convexGate hCV hC_fin hC_ne hconv u h =
      convexGate hCV hC_fin hC_ne hconv (flipCoord u h₀) h := by
  set a := convexGate hCV hC_fin hC_ne hconv u
  set b := convexGate hCV hC_fin hC_ne hconv (flipCoord u h₀)
  have huv : flipCoord u h₀ h = u h := flipCoord_ne u hne
  by_contra hab
  have ha_or_hb : a h = u h ∨ b h = u h := by
    cases ha' : a h <;> cases hb' : b h <;> cases hu' : u h <;> simp [ha', hb'] at hab ⊢
  rcases ha_or_hb with hau | hbu
  · exact hab (hau.trans (huv.symm.trans (convexGate_between hCV hC_fin hC_ne hconv hu'
      (convexGate_mem hCV hC_fin hC_ne hconv hu) (huv.trans hau.symm)).symm))
  · exact hab ((convexGate_between hCV hC_fin hC_ne hconv hu
      (convexGate_mem hCV hC_fin hC_ne hconv hu') hbu.symm).trans hbu.symm)

/-- Flipping coordinate `h₀` either collapses `h₀` under `convexGate` or acts as the identity on
`h₀`. -/
theorem convexGate_flipCoord_self {u : H → Bool} {h₀ : H} (hu : u ∈ V) (hu' : flipCoord u h₀ ∈ V) :
    convexGate hCV hC_fin hC_ne hconv u h₀ =
        convexGate hCV hC_fin hC_ne hconv (flipCoord u h₀) h₀ ∨
      (convexGate hCV hC_fin hC_ne hconv u h₀ = u h₀ ∧
        convexGate hCV hC_fin hC_ne hconv (flipCoord u h₀) h₀ = flipCoord u h₀ h₀) := by
  set a := convexGate hCV hC_fin hC_ne hconv u
  set b := convexGate hCV hC_fin hC_ne hconv (flipCoord u h₀)
  by_cases hab : a h₀ = b h₀
  · exact Or.inl hab
  · refine Or.inr ⟨by_contra fun hau ↦ ?_, by_contra fun hbv ↦ ?_⟩
    · have hav : flipCoord u h₀ h₀ = a h₀ := by
        rw [flipCoord_self]; cases ha' : a h₀ <;> cases hu' : u h₀ <;> simp [ha', hu'] at hau ⊢
      exact hab (hav.symm.trans (convexGate_between hCV hC_fin hC_ne hconv hu'
        (convexGate_mem hCV hC_fin hC_ne hconv hu) hav).symm)
    · have hbu : u h₀ = b h₀ := by
        rw [flipCoord_self] at hbv
        cases hb' : b h₀ <;> cases hu' : u h₀ <;> simp [hb', hu'] at hbv ⊢
      exact hab ((convexGate_between hCV hC_fin hC_ne hconv hu
        (convexGate_mem hCV hC_fin hC_ne hconv hu') hbu).trans hbu)

private lemma convexGate_eq_of_mem_verts_eq {Q : Subcube H} (hQ : Q.verts ⊆ V) {h : H} :
    ∀ {u v : H → Bool}, u ∈ Q.verts → v ∈ Q.verts → u h = v h →
      convexGate hCV hC_fin hC_ne hconv u h = convexGate hCV hC_fin hC_ne hconv v h := by
  suffices ∀ n : ℕ, ∀ u ∈ Q.verts, ∀ v ∈ Q.verts, u h = v h → (diffSet u v).ncard = n →
      convexGate hCV hC_fin hC_ne hconv u h = convexGate hCV hC_fin hC_ne hconv v h from
    fun {u v} hu hv huv ↦ this _ u hu v hv huv rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu v hv huv hcard
    by_cases heq : u = v
    · subst heq; rfl
    · have hne : (diffSet u v).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, diffSet_eq_empty_iff] at hemp; exact heq hemp
      obtain ⟨h', hh'⟩ := hne
      have hh'ne : h ≠ h' := fun hhh ↦ hh' (hhh ▸ huv)
      have hwQ : flipCoord u h' ∈ Q.verts := fun k b hQk ↦ by
        by_cases hkh : k = h'
        · subst hkh; exact absurd ((hu k b hQk).trans (hv k b hQk).symm) hh'
        · rw [flipCoord_ne _ hkh]; exact hu k b hQk
      have hfin := IsMedianCubeSet.finite_diffSet (hQ hu) (hQ hv)
      have hlt : (diffSet (flipCoord u h') v).ncard < n := by
        rw [← hcard, diffSet_flipCoord_of_mem hh', Set.ncard_sdiff_singleton_of_mem hh']
        have hpos : 0 < (diffSet u v).ncard := (Set.ncard_pos hfin).2 ⟨h', hh'⟩
        omega
      exact (convexGate_flipCoord_ne hCV hC_fin hC_ne hconv (hQ hu) (hQ hwQ) hh'ne).trans
        (ih _ hlt (flipCoord u h') hwQ v hv (by rw [flipCoord_ne _ hh'ne, huv]) rfl)

/-- **Subcube dichotomy for combinatorial gates.** On any subcube `Q` with `Q.verts ⊆ V` and any
coordinate `h`, the `h`-th coordinate of `convexGate` is either constant across `Q.verts` or equals
the identity `v ↦ v h` across `Q.verts`. -/
theorem convexGate_subcube_dichotomy {Q : Subcube H} (hQ : Q.verts ⊆ V) (h : H) :
    (∀ u ∈ Q.verts, ∀ v ∈ Q.verts,
      convexGate hCV hC_fin hC_ne hconv u h = convexGate hCV hC_fin hC_ne hconv v h) ∨
    (∀ u ∈ Q.verts, convexGate hCV hC_fin hC_ne hconv u h = u h) := by
  cases hQh : Q h with
  | some b =>
    exact Or.inl fun u hu v hv ↦ convexGate_eq_of_mem_verts_eq hCV hC_fin hC_ne hconv hQ hu hv
      ((hu h b hQh).trans (hv h b hQh).symm)
  | none =>
    let u₀ := Q.lowerVertex
    have hu₀ : u₀ ∈ Q.verts := Q.lowerVertex_mem_verts
    have hu₀h : u₀ h = false := by simp [u₀, Subcube.lowerVertex_apply, hQh]
    have hu₁ : flipCoord u₀ h ∈ Q.verts := fun k b hQk ↦ by
      by_cases hkh : k = h
      · subst hkh; rw [hQh] at hQk; cases hQk
      · rw [flipCoord_ne _ hkh]; exact hu₀ k b hQk
    have hu₁h : flipCoord u₀ h h = true := by rw [flipCoord_self, hu₀h]; rfl
    rcases convexGate_flipCoord_self hCV hC_fin hC_ne hconv (hQ hu₀) (hQ hu₁) with
      hconst | ⟨hid₀, hid₁⟩
    · refine Or.inl fun u hu v hv ↦ ?_
      have h_eq (w : H → Bool) (hw : w ∈ Q.verts) :
          convexGate hCV hC_fin hC_ne hconv w h = convexGate hCV hC_fin hC_ne hconv u₀ h := by
        cases hwh : w h
        · exact convexGate_eq_of_mem_verts_eq hCV hC_fin hC_ne hconv hQ hw hu₀
            (hwh.trans hu₀h.symm)
        · exact (convexGate_eq_of_mem_verts_eq hCV hC_fin hC_ne hconv hQ hw hu₁
            (hwh.trans hu₁h.symm)).trans hconst.symm
      exact (h_eq u hu).trans (h_eq v hv).symm
    · refine Or.inr fun u hu ↦ ?_
      cases huh : u h
      · exact (convexGate_eq_of_mem_verts_eq hCV hC_fin hC_ne hconv hQ hu hu₀
          (huh.trans hu₀h.symm)).trans (hid₀.trans hu₀h)
      · exact (convexGate_eq_of_mem_verts_eq hCV hC_fin hC_ne hconv hQ hu hu₁
          (huh.trans hu₁h.symm)).trans (hid₁.trans hu₁h)

end ConvexGate

/-! ### Piecewise-Euclidean cube realization `MedianCubeSpace` and cube-chain metric -/

/-- The piecewise-Euclidean geometric realization of a hypercube vertex subset
`V ⊆ {false, true} ^ H`: points `x ∈ [0, 1]^H` with finite fractional support whose Boolean
roundings all belong to `V`. Lives in `Type u` for `H : Type u` (in particular `Type 0` when
`H : Type`). -/
@[ext]
structure MedianCubeSpace.{u} {H : Type u} (V : Set (H → Bool)) where
  /-- Coordinate map into `[0, 1]`. -/
  coord : H → ℝ
  /-- Every coordinate lies in `[0, 1]`. -/
  coord_mem_Icc : ∀ h, coord h ∈ Set.Icc (0 : ℝ) 1
  /-- Only finitely many coordinates are strictly fractional. -/
  finite_fracSupp : {h : H | 0 < coord h ∧ coord h < 1}.Finite
  /-- Every Boolean rounding agreeing with `coord` on integral coordinates lies in `V`. -/
  rounding_mem : ∀ r : H → Bool,
    (∀ h, coord h = 0 → r h = false) → (∀ h, coord h = 1 → r h = true) → r ∈ V

namespace MedianCubeSpace

section Basic
universe u
variable {H : Type u} {V : Set (H → Bool)}

/-- Strictly fractional coordinates of `x : MedianCubeSpace V`. -/
@[expose] def fracSupp (x : MedianCubeSpace V) : Set H := {h : H | 0 < x.coord h ∧ x.coord h < 1}

lemma fracSupp_def (x : MedianCubeSpace V) :
    x.fracSupp = {h : H | 0 < x.coord h ∧ x.coord h < 1} := rfl

@[grind =] theorem mem_fracSupp_iff {x : MedianCubeSpace V} {h : H} :
    h ∈ x.fracSupp ↔ 0 < x.coord h ∧ x.coord h < 1 := Iff.rfl

/-- Coordinatewise floor rounding `x.floor h = true ↔ x.coord h = 1`. -/
@[expose] noncomputable def floor (x : MedianCubeSpace V) : H → Bool :=
  fun h ↦ @decide (x.coord h = 1) (Classical.propDecidable _)

lemma floor_def (x : MedianCubeSpace V) :
    x.floor = fun h ↦ @decide (x.coord h = 1) (Classical.propDecidable _) := rfl

@[simp] theorem floor_eq_true_iff {x : MedianCubeSpace V} {h : H} :
    x.floor h = true ↔ x.coord h = 1 := by simp [floor_def]

@[simp] theorem floor_eq_false_iff {x : MedianCubeSpace V} {h : H} :
    x.floor h = false ↔ x.coord h ≠ 1 := by simp [floor_def]

theorem floor_mem (x : MedianCubeSpace V) : x.floor ∈ V :=
  x.rounding_mem x.floor (fun _ h0 ↦ by simp [h0]) (fun _ h1 ↦ by simp [h1])

/-- Coordinatewise ceiling rounding `x.ceil h = true ↔ 0 < x.coord h`. -/
@[expose] noncomputable def ceil (x : MedianCubeSpace V) : H → Bool :=
  fun h ↦ @decide (0 < x.coord h) (Classical.propDecidable _)

lemma ceil_def (x : MedianCubeSpace V) :
    x.ceil = fun h ↦ @decide (0 < x.coord h) (Classical.propDecidable _) := rfl

@[simp] theorem ceil_eq_true_iff {x : MedianCubeSpace V} {h : H} :
    x.ceil h = true ↔ 0 < x.coord h := by simp [ceil_def]

@[simp] theorem ceil_eq_false_iff {x : MedianCubeSpace V} {h : H} :
    x.ceil h = false ↔ x.coord h = 0 := by
  rw [ceil_def]; simp only [decide_eq_false_iff_not, not_lt]
  exact ⟨fun hle ↦ le_antisymm hle (x.coord_mem_Icc h).1, fun h0 ↦ h0.le⟩

theorem ceil_mem (x : MedianCubeSpace V) : x.ceil ∈ V :=
  x.rounding_mem x.ceil (fun _ h0 ↦ by simp [h0]) (fun _ h1 ↦ by simp [h1])

private lemma coord_eq_ite_of_floor_eq_ceil (x : MedianCubeSpace V) {h : H}
    (heq : x.floor h = x.ceil h) : x.coord h = if x.floor h then 1 else 0 := by
  cases hf : x.floor h
  · simp [ceil_eq_false_iff.1 (heq.symm.trans hf)]
  · simp [floor_eq_true_iff.1 hf]

/-- The canonical minimal subcube of `{false, true} ^ H` containing `x`. -/
@[expose] noncomputable def supportCube (x : MedianCubeSpace V) : Subcube H :=
  ⟨fun h ↦ @ite _ (x.coord h = 0) (Classical.propDecidable _) (some false)
    (@ite _ (x.coord h = 1) (Classical.propDecidable _) (some true) none)⟩

theorem mem_supportCube_verts_iff {x : MedianCubeSpace V} {r : H → Bool} :
    r ∈ x.supportCube.verts ↔
      (∀ h, x.coord h = 0 → r h = false) ∧ (∀ h, x.coord h = 1 → r h = true) := by
  refine ⟨fun hr ↦ ⟨fun h h0 ↦ hr h false (by simp [supportCube, h0]),
    fun h h1 ↦ hr h true (by simp [supportCube, h1])⟩, fun ⟨h0, h1⟩ h b hb ↦ ?_⟩
  rw [supportCube, Subcube.coe_mk] at hb
  split_ifs at hb with hx0 hx1
  · cases hb; exact h0 h hx0
  · cases hb; exact h1 h hx1

theorem supportCube_verts_subset (x : MedianCubeSpace V) : x.supportCube.verts ⊆ V :=
  fun r hr ↦ let ⟨h0, h1⟩ := mem_supportCube_verts_iff.1 hr; x.rounding_mem r h0 h1

theorem floor_mem_supportCube_verts (x : MedianCubeSpace V) : x.floor ∈ x.supportCube.verts :=
  mem_supportCube_verts_iff.2 ⟨fun _ h0 ↦ by simp [h0], fun _ h1 ↦ by simp [h1]⟩

theorem ceil_mem_supportCube_verts (x : MedianCubeSpace V) : x.ceil ∈ x.supportCube.verts :=
  mem_supportCube_verts_iff.2 ⟨fun _ h0 ↦ by simp [h0], fun _ h1 ↦ by simp [h1]⟩

/-- Embed a vertex `v ∈ V` as a `0`-dimensional point of `MedianCubeSpace V`. -/
@[expose] def vertex {v : H → Bool} (hv : v ∈ V) : MedianCubeSpace V where
  coord h := if v h then 1 else 0
  coord_mem_Icc h := by cases v h <;> simp
  finite_fracSupp := by
    have hemp : {h : H | 0 < (if v h then (1 : ℝ) else 0) ∧
        (if v h then (1 : ℝ) else 0) < 1} = ∅ := by
      ext h; cases hvh : v h <;> simp [hvh]
    rw [hemp]; exact Set.finite_empty
  rounding_mem r h0 h1 := by
    have hrv : r = v := funext fun h ↦ by
      cases hvh : v h
      · exact h0 h (by simp [hvh])
      · exact h1 h (by simp [hvh])
    rwa [hrv]

@[simp, grind =] theorem vertex_coord {v : H → Bool} (hv : v ∈ V) (h : H) :
    (vertex hv).coord h = if v h then 1 else 0 := rfl

theorem vertex_injective : Function.Injective (fun v : V ↦ vertex v.property) := by
  intro u v huv; apply Subtype.ext; ext h
  have hc := congrArg (fun x : MedianCubeSpace V ↦ x.coord h) huv
  cases hu : u.val h <;> cases hv : v.val h <;> simp [hu, hv] at hc ⊢

/-- Canonical inclusion `MedianCubeSpace C → MedianCubeSpace V` induced by `C ⊆ V`. -/
@[expose] def incl {C V : Set (H → Bool)} (hCV : C ⊆ V) (x : MedianCubeSpace C) :
    MedianCubeSpace V :=
  ⟨x.coord, x.coord_mem_Icc, x.finite_fracSupp, fun r h0 h1 ↦ hCV (x.rounding_mem r h0 h1)⟩

@[simp, grind =] theorem incl_coord {C V : Set (H → Bool)} (hCV : C ⊆ V)
    (x : MedianCubeSpace C) (h : H) : (incl hCV x).coord h = x.coord h := rfl

theorem incl_injective {C V : Set (H → Bool)} (hCV : C ⊆ V) : Function.Injective (incl hCV) :=
  fun _ _ hxy ↦ MedianCubeSpace.ext (funext fun h ↦ congrArg (fun p : MedianCubeSpace V ↦ p.coord h)
    hxy)

/-- Lift `x : MedianCubeSpace V` to `MedianCubeSpace C` when all its roundings lie in `C`. -/
@[expose] def ofRoundingsMem {C V : Set (H → Bool)} (x : MedianCubeSpace V)
    (hC : ∀ r : H → Bool,
      (∀ h, x.coord h = 0 → r h = false) → (∀ h, x.coord h = 1 → r h = true) → r ∈ C) :
    MedianCubeSpace C :=
  ⟨x.coord, x.coord_mem_Icc, x.finite_fracSupp, hC⟩

@[simp, grind =] theorem ofRoundingsMem_coord {C V : Set (H → Bool)} (x : MedianCubeSpace V)
    (hC : ∀ r : H → Bool,
      (∀ h, x.coord h = 0 → r h = false) → (∀ h, x.coord h = 1 → r h = true) → r ∈ C) (h : H) :
    (ofRoundingsMem x hC).coord h = x.coord h := rfl

/-- Any two points of `MedianCubeSpace V` differ at only finitely many coordinates when `V` has
finite pairwise vertex differences. -/
theorem finite_coordDiff [IsMedianCubeSet V] (x y : MedianCubeSpace V) :
    {h : H | x.coord h ≠ y.coord h}.Finite := by
  refine (((IsMedianCubeSet.finite_diffSet x.floor_mem y.floor_mem).union x.finite_fracSupp).union
    y.finite_fracSupp).subset fun h hne ↦ ?_
  by_contra hnot
  simp only [mem_union, mem_diffSet_iff, mem_ofPred_eq, not_or, not_and_or, not_not, not_lt] at hnot
  rcases hnot with ⟨⟨hfl, hx⟩, hy⟩
  have hx01 : x.coord h = 0 ∨ x.coord h = 1 :=
    hx.imp (fun h0 ↦ le_antisymm h0 (x.coord_mem_Icc h).1)
      (fun h1 ↦ le_antisymm (x.coord_mem_Icc h).2 h1)
  have hy01 : y.coord h = 0 ∨ y.coord h = 1 :=
    hy.imp (fun h0 ↦ le_antisymm h0 (y.coord_mem_Icc h).1)
      (fun h1 ↦ le_antisymm (y.coord_mem_Icc h).2 h1)
  rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
  · exact hne (hx0.trans hy0.symm)
  · rw [floor_eq_false_iff.2 (by linarith), floor_eq_true_iff.2 hy1] at hfl; cases hfl
  · rw [floor_eq_true_iff.2 hx1, floor_eq_false_iff.2 (by linarith)] at hfl; cases hfl
  · exact hne (hx1.trans hy1.symm)

end Basic

/-! ### Ambient Euclidean distance `l2Dist` and cube-chain metric `cubeChainDist` -/

section Metric
universe u
variable {H : Type u} {V : Set (H → Bool)}

/-- Ambient Euclidean $L^2$ distance between two points of `MedianCubeSpace V`. -/
@[expose] noncomputable def l2Dist (x y : MedianCubeSpace V) : ℝ :=
  Real.sqrt (∑ᶠ h : H, (x.coord h - y.coord h) ^ 2)

lemma l2Dist_def (x y : MedianCubeSpace V) :
    l2Dist x y = Real.sqrt (∑ᶠ h : H, (x.coord h - y.coord h) ^ 2) := rfl

theorem l2Dist_nonneg (x y : MedianCubeSpace V) : 0 ≤ l2Dist x y := Real.sqrt_nonneg _

@[simp] theorem l2Dist_self (x : MedianCubeSpace V) : l2Dist x x = 0 := by simp [l2Dist_def]

theorem l2Dist_comm (x y : MedianCubeSpace V) : l2Dist x y = l2Dist y x := by
  simp only [l2Dist_def]; congr 1; exact finsum_congr fun _ ↦ by ring

@[simp] theorem l2Dist_incl {C V : Set (H → Bool)} (hCV : C ⊆ V) (x y : MedianCubeSpace C) :
    l2Dist (incl hCV x) (incl hCV y) = l2Dist x y := rfl

theorem l2Dist_eq_sqrt_sum {x y : MedianCubeSpace V} {s : Finset H}
    (hs : {h : H | x.coord h ≠ y.coord h} ⊆ (s : Set H)) :
    l2Dist x y = Real.sqrt (∑ h ∈ s, (x.coord h - y.coord h) ^ 2) := by
  rw [l2Dist_def, finsum_eq_sum_of_support_subset]
  exact fun h hh ↦ hs fun heq ↦ hh (by simp [heq])

theorem l2Dist_sq_eq_sum {x y : MedianCubeSpace V} {s : Finset H}
    (hs : {h : H | x.coord h ≠ y.coord h} ⊆ (s : Set H)) :
    l2Dist x y ^ 2 = ∑ h ∈ s, (x.coord h - y.coord h) ^ 2 := by
  rw [l2Dist_eq_sqrt_sum hs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem l2Dist_triangle [IsMedianCubeSet V] (x y z : MedianCubeSpace V) :
    l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  classical
  let s : Finset H := (finite_coordDiff x y).toFinset ∪ (finite_coordDiff y z).toFinset
  have hxy : {h : H | x.coord h ≠ y.coord h} ⊆ (s : Set H) := fun _ hh ↦
    Finset.mem_coe.2 (Finset.mem_union_left _ ((finite_coordDiff x y).mem_toFinset.2 hh))
  have hyz : {h : H | y.coord h ≠ z.coord h} ⊆ (s : Set H) := fun _ hh ↦
    Finset.mem_coe.2 (Finset.mem_union_right _ ((finite_coordDiff y z).mem_toFinset.2 hh))
  have hxz : {h : H | x.coord h ≠ z.coord h} ⊆ (s : Set H) := fun h hne ↦ by
    by_cases h1 : x.coord h = y.coord h
    · exact hyz fun h2 ↦ hne (h1.trans h2)
    · exact hxy h1
  let emb (p : MedianCubeSpace V) : EuclideanSpace ℝ s := WithLp.toLp 2 (fun i : s ↦ p.coord i.val)
  have hdist (p q : MedianCubeSpace V) (hpq : {h : H | p.coord h ≠ q.coord h} ⊆ (s : Set H)) :
      dist (emb p) (emb q) = l2Dist p q := by
    rw [EuclideanSpace.dist_eq, l2Dist_eq_sqrt_sum hpq]
    congr 1; rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [emb, Real.dist_eq]
  rw [← hdist x z hxz, ← hdist x y hxy, ← hdist y z hyz]
  exact dist_triangle (emb x) (emb y) (emb z)

theorem l2Dist_eq_zero_iff [IsMedianCubeSet V] {x y : MedianCubeSpace V} :
    l2Dist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ l2Dist_self x⟩
  classical
  let s := (finite_coordDiff x y).toFinset
  have hs : {h : H | x.coord h ≠ y.coord h} ⊆ (s : Set H) := fun _ hh ↦
    Finset.mem_coe.2 ((finite_coordDiff x y).mem_toFinset.2 hh)
  have hsum : ∑ h ∈ s, (x.coord h - y.coord h) ^ 2 = 0 := by
    rw [← l2Dist_sq_eq_sum hs, h0, sq, mul_zero]
  ext h
  by_cases hh : h ∈ s
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum h hh
    linarith [sq_eq_zero_iff.1 hterm]
  · exact by_contra fun hne ↦ hh (Finset.mem_coe.1 (hs hne))

theorem abs_sub_le_l2Dist [IsMedianCubeSet V] (x y : MedianCubeSpace V) (h : H) :
    |x.coord h - y.coord h| ≤ l2Dist x y := by
  classical
  let s := insert h (finite_coordDiff x y).toFinset
  have hs : {k : H | x.coord k ≠ y.coord k} ⊆ (s : Set H) := fun _ hk ↦
    Finset.mem_coe.2 (Finset.mem_insert_of_mem ((finite_coordDiff x y).mem_toFinset.2 hk))
  have hle : (x.coord h - y.coord h) ^ 2 ≤ l2Dist x y ^ 2 := by
    rw [l2Dist_sq_eq_sum hs]
    exact Finset.single_le_sum (f := fun k ↦ (x.coord k - y.coord k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_insert_self h _)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (l2Dist_nonneg x y)]
  exact Real.sqrt_le_sqrt hle

/-- Two points `x, y : MedianCubeSpace V` lie in a common closed cube of `V` iff every Boolean
rounding consistent with both `x` and `y` belongs to `V`. -/
@[expose] def InSameCube (x y : MedianCubeSpace V) : Prop :=
  ∀ r : H → Bool,
    (∀ h, x.coord h = 0 → y.coord h = 0 → r h = false) →
    (∀ h, x.coord h = 1 → y.coord h = 1 → r h = true) → r ∈ V

lemma inSameCube_def (x y : MedianCubeSpace V) :
    InSameCube x y =
      (∀ r : H → Bool,
        (∀ h, x.coord h = 0 → y.coord h = 0 → r h = false) →
        (∀ h, x.coord h = 1 → y.coord h = 1 → r h = true) → r ∈ V) := rfl

theorem inSameCube_refl (x : MedianCubeSpace V) : InSameCube x x :=
  fun r h0 h1 ↦ x.rounding_mem r (fun h hx ↦ h0 h hx hx) (fun h hx ↦ h1 h hx hx)

theorem InSameCube.symm {x y : MedianCubeSpace V} (h : InSameCube x y) : InSameCube y x :=
  fun r h0 h1 ↦ h r (fun k hx hy ↦ h0 k hy hx) (fun k hx hy ↦ h1 k hy hx)

theorem InSameCube.incl {C V : Set (H → Bool)} (hCV : C ⊆ V) {x y : MedianCubeSpace C}
    (h : InSameCube x y) : InSameCube (incl hCV x) (incl hCV y) :=
  fun r h0 h1 ↦ hCV (h r h0 h1)

theorem inSameCube_floor (x : MedianCubeSpace V) : InSameCube x (vertex x.floor_mem) :=
  fun r h0 h1 ↦ x.rounding_mem r (fun h hx0 ↦ h0 h hx0 (by simp [hx0]))
    (fun h hx1 ↦ h1 h hx1 (by simp [hx1]))

theorem inSameCube_vertex_flipCoord {u : H → Bool} {h : H} (hu : u ∈ V)
    (hu' : flipCoord u h ∈ V) : InSameCube (vertex hu) (vertex hu') := by
  intro r h0 h1
  have hr : ∀ k ≠ h, r k = u k := fun k hk ↦ by
    cases huk : u k
    · exact h0 k (by simp [huk]) (by simp [hk, huk])
    · exact h1 k (by simp [huk]) (by simp [hk, huk])
  by_cases hrh : r h = u h
  · have : r = u := funext fun k ↦ by
      by_cases hk : k = h
      · subst hk; exact hrh
      · exact hr k hk
    rwa [this]
  · have : r = flipCoord u h := funext fun k ↦ by
      by_cases hk : k = h
      · subst hk; rw [flipCoord_self]
        cases ha : r k <;> cases hb : u k <;> simp [ha, hb] at hrh ⊢
      · rw [flipCoord_ne _ hk]; exact hr k hk
    rwa [this]

private noncomputable def commonCube (x y : MedianCubeSpace V) : Subcube H :=
  ⟨fun h ↦ @ite _ (x.coord h = 0 ∧ y.coord h = 0) (Classical.propDecidable _) (some false)
    (@ite _ (x.coord h = 1 ∧ y.coord h = 1) (Classical.propDecidable _) (some true) none)⟩

private lemma mem_commonCube_verts_iff {x y : MedianCubeSpace V} {r : H → Bool} :
    r ∈ (commonCube x y).verts ↔
      (∀ h, x.coord h = 0 → y.coord h = 0 → r h = false) ∧
      (∀ h, x.coord h = 1 → y.coord h = 1 → r h = true) := by
  refine ⟨fun hr ↦ ⟨fun h hx hy ↦ hr h false (by simp [commonCube, hx, hy]),
    fun h hx hy ↦ hr h true (by simp [commonCube, hx, hy])⟩, fun ⟨h0, h1⟩ h b hb ↦ ?_⟩
  rw [commonCube, Subcube.coe_mk] at hb
  split_ifs at hb with hxy0 hxy1
  · cases hb; exact h0 h hxy0.1 hxy0.2
  · cases hb; exact h1 h hxy1.1 hxy1.2

private lemma commonCube_verts_subset {x y : MedianCubeSpace V} (h : InSameCube x y) :
    (commonCube x y).verts ⊆ V :=
  fun r hr ↦ let ⟨h0, h1⟩ := mem_commonCube_verts_iff.1 hr; h r h0 h1

/-- Predicate stating that `l` is a list of waypoints forming a finite cube chain from `x` to `y`
in which consecutive points share a closed cube of `V`. -/
@[expose] def IsCubeChain : MedianCubeSpace V → MedianCubeSpace V → List (MedianCubeSpace V) → Prop
  | x, y, [] => InSameCube x y
  | x, y, z :: zs => InSameCube x z ∧ IsCubeChain z y zs

/-- Total piecewise-Euclidean length of a cube chain from `x` to `y` through waypoints `l`. -/
@[expose] noncomputable def chainLength :
    MedianCubeSpace V → MedianCubeSpace V → List (MedianCubeSpace V) → ℝ
  | x, y, [] => l2Dist x y
  | x, y, z :: zs => l2Dist x z + chainLength z y zs

@[simp] lemma chainLength_nil (x y : MedianCubeSpace V) :
    chainLength x y [] = l2Dist x y := rfl

@[simp] lemma chainLength_cons (x y z : MedianCubeSpace V) (zs : List (MedianCubeSpace V)) :
    chainLength x y (z :: zs) = l2Dist x z + chainLength z y zs := rfl

theorem chainLength_nonneg (x y : MedianCubeSpace V) (l : List (MedianCubeSpace V)) :
    0 ≤ chainLength x y l := by
  induction l generalizing x with
  | nil => exact l2Dist_nonneg x y
  | cons z _ ih => exact add_nonneg (l2Dist_nonneg x z) (ih z)

theorem l2Dist_le_chainLength [IsMedianCubeSet V] (x y : MedianCubeSpace V)
    (l : List (MedianCubeSpace V)) : l2Dist x y ≤ chainLength x y l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons z _ ih => exact (l2Dist_triangle x z y).trans (add_le_add le_rfl (ih z))

theorem IsCubeChain.append {x y z : MedianCubeSpace V} {l₁ l₂ : List (MedianCubeSpace V)}
    (h₁ : IsCubeChain x y l₁) (h₂ : IsCubeChain y z l₂) : IsCubeChain x z (l₁ ++ y :: l₂) := by
  induction l₁ generalizing x with
  | nil => exact ⟨h₁, h₂⟩
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

theorem chainLength_append (x y z : MedianCubeSpace V) (l₁ l₂ : List (MedianCubeSpace V)) :
    chainLength x z (l₁ ++ y :: l₂) = chainLength x y l₁ + chainLength y z l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons w _ ih => simp only [List.cons_append, chainLength, ih w]; ring

theorem IsCubeChain.reverse {x y : MedianCubeSpace V} {l : List (MedianCubeSpace V)}
    (h : IsCubeChain x y l) : IsCubeChain y x l.reverse := by
  induction l generalizing x with
  | nil => exact h.symm
  | cons _ _ ih => simpa only [List.reverse_cons] using (ih h.2).append (l₂ := []) h.1.symm

theorem chainLength_reverse (x y : MedianCubeSpace V) (l : List (MedianCubeSpace V)) :
    chainLength y x l.reverse = chainLength x y l := by
  induction l generalizing x with
  | nil => exact l2Dist_comm y x
  | cons z _ ih =>
    rw [List.reverse_cons, chainLength_append, ih z]
    simp only [chainLength, l2Dist_comm z x, add_comm]

theorem IsCubeChain.map_incl {C V : Set (H → Bool)} (hCV : C ⊆ V) {x y : MedianCubeSpace C}
    {l : List (MedianCubeSpace C)} (h : IsCubeChain x y l) :
    IsCubeChain (incl hCV x) (incl hCV y) (l.map (incl hCV)) := by
  induction l generalizing x with
  | nil => exact h.incl hCV
  | cons _ _ ih => exact ⟨h.1.incl hCV, ih h.2⟩

theorem chainLength_map_incl {C V : Set (H → Bool)} (hCV : C ⊆ V) (x y : MedianCubeSpace C)
    (l : List (MedianCubeSpace C)) :
    chainLength (incl hCV x) (incl hCV y) (l.map (incl hCV)) = chainLength x y l := by
  induction l generalizing x with
  | nil => rfl
  | cons z _ ih => simp only [List.map_cons, chainLength, l2Dist_incl, ih z]

private lemma exists_isCubeChain_vertices [IsMedianCubeSet V] :
    ∀ {u v : H → Bool} (hu : u ∈ V) (hv : v ∈ V), ∃ l, IsCubeChain (vertex hu) (vertex hv) l := by
  suffices ∀ n : ℕ, ∀ u v : H → Bool, (hu : u ∈ V) → (hv : v ∈ V) →
      (diffSet u v).ncard = n → ∃ l, IsCubeChain (vertex hu) (vertex hv) l from
    fun {u v} hu hv ↦ this _ u v hu hv rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hu hv hcard
    by_cases huv : u = v
    · subst huv; exact ⟨[], inSameCube_refl _⟩
    · obtain ⟨h, huhv, hflip⟩ := IsMedianCubeSet.exists_flip_mem hu hv huv
      have hmem : h ∈ diffSet u v := huhv
      have hfin := IsMedianCubeSet.finite_diffSet hu hv
      have hlt : (diffSet (flipCoord u h) v).ncard < n := by
        rw [← hcard, diffSet_flipCoord_of_mem hmem, Set.ncard_sdiff_singleton_of_mem hmem]
        have hpos : 0 < (diffSet u v).ncard := (Set.ncard_pos hfin).2 ⟨h, hmem⟩
        omega
      obtain ⟨l, hl⟩ := ih _ hlt (flipCoord u h) v hflip hv rfl
      exact ⟨vertex hflip :: l, inSameCube_vertex_flipCoord hu hflip, hl⟩

/-- Every two points in `MedianCubeSpace V` (with `IsMedianCubeSet V`) are joined by a finite cube
chain. -/
theorem exists_isCubeChain [IsMedianCubeSet V] (x y : MedianCubeSpace V) :
    ∃ l, IsCubeChain x y l := by
  obtain ⟨l, hl⟩ := exists_isCubeChain_vertices x.floor_mem y.floor_mem
  have h1 : IsCubeChain x (vertex y.floor_mem) (vertex x.floor_mem :: l) := ⟨inSameCube_floor x, hl⟩
  exact ⟨(vertex x.floor_mem :: l) ++ [vertex y.floor_mem],
    h1.append (l₂ := []) (inSameCube_floor y).symm⟩

/-- The intrinsic piecewise-Euclidean cube-chain distance on `MedianCubeSpace V`. -/
@[expose] noncomputable def cubeChainDist (x y : MedianCubeSpace V) : ℝ :=
  sInf {d : ℝ | ∃ l, IsCubeChain x y l ∧ chainLength x y l = d}

lemma cubeChainDist_def (x y : MedianCubeSpace V) :
    cubeChainDist x y = sInf {d : ℝ | ∃ l, IsCubeChain x y l ∧ chainLength x y l = d} := rfl

theorem cubeChainDist_le_chainLength {x y : MedianCubeSpace V} {l : List (MedianCubeSpace V)}
    (hl : IsCubeChain x y l) : cubeChainDist x y ≤ chainLength x y l :=
  csInf_le ⟨0, by rintro _ ⟨l', _, rfl⟩; exact chainLength_nonneg x y l'⟩ ⟨l, hl, rfl⟩

theorem le_cubeChainDist [IsMedianCubeSet V] {x y : MedianCubeSpace V} {r : ℝ}
    (hr : ∀ l, IsCubeChain x y l → r ≤ chainLength x y l) : r ≤ cubeChainDist x y :=
  let ⟨l, hl⟩ := exists_isCubeChain x y
  le_csInf ⟨chainLength x y l, l, hl, rfl⟩ fun _ ⟨l', hl', hEq⟩ ↦ hEq ▸ hr l' hl'

/-- The intrinsic piecewise-Euclidean `MetricSpace` structure on `MedianCubeSpace V`. -/
noncomputable instance instMetricSpace [IsMedianCubeSet V] :
    MetricSpace (MedianCubeSpace V) where
  dist := cubeChainDist
  dist_self x := le_antisymm
    ((cubeChainDist_le_chainLength (l := []) (inSameCube_refl x)).trans_eq (l2Dist_self x))
    (le_cubeChainDist fun l _ ↦ chainLength_nonneg x x l)
  dist_comm x y := le_antisymm
    (le_cubeChainDist fun l hl ↦ by
      rw [← chainLength_reverse y x l]; exact cubeChainDist_le_chainLength hl.reverse)
    (le_cubeChainDist fun l hl ↦ by
      rw [← chainLength_reverse x y l]; exact cubeChainDist_le_chainLength hl.reverse)
  dist_triangle x y z := by
    have h1 : ∀ l₁, IsCubeChain x y l₁ →
        cubeChainDist x z - chainLength x y l₁ ≤ cubeChainDist y z := fun l₁ hl₁ ↦
      le_cubeChainDist fun l₂ hl₂ ↦ by
        have h := cubeChainDist_le_chainLength (hl₁.append hl₂)
        rw [chainLength_append] at h; linarith
    linarith [le_cubeChainDist (x := x) (y := y) (r := cubeChainDist x z - cubeChainDist y z)
      fun l₁ hl₁ ↦ by linarith [h1 l₁ hl₁]]
  eq_of_dist_eq_zero {x y} h0 :=
    l2Dist_eq_zero_iff.1 (le_antisymm
      ((le_cubeChainDist fun l _ ↦ l2Dist_le_chainLength x y l).trans h0.le) (l2Dist_nonneg _ _))

theorem dist_eq_cubeChainDist [IsMedianCubeSet V] (x y : MedianCubeSpace V) :
    dist x y = cubeChainDist x y := rfl

theorem dist_le_chainLength [IsMedianCubeSet V] {x y : MedianCubeSpace V}
    {l : List (MedianCubeSpace V)} (hl : IsCubeChain x y l) :
    dist x y ≤ chainLength x y l := cubeChainDist_le_chainLength hl

theorem le_dist_of_forall_chainLength [IsMedianCubeSet V] {x y : MedianCubeSpace V} {r : ℝ}
    (hr : ∀ l, IsCubeChain x y l → r ≤ chainLength x y l) : r ≤ dist x y := le_cubeChainDist hr

theorem l2Dist_le_dist [IsMedianCubeSet V] (x y : MedianCubeSpace V) : l2Dist x y ≤ dist x y :=
  le_dist_of_forall_chainLength fun l _ ↦ l2Dist_le_chainLength x y l

theorem dist_eq_l2Dist_of_inSameCube [IsMedianCubeSet V] {x y : MedianCubeSpace V}
    (h : InSameCube x y) : dist x y = l2Dist x y :=
  le_antisymm (dist_le_chainLength (l := []) h) (l2Dist_le_dist x y)

theorem abs_sub_le_dist [IsMedianCubeSet V] (x y : MedianCubeSpace V) (h : H) :
    |x.coord h - y.coord h| ≤ dist x y := (abs_sub_le_l2Dist x y h).trans (l2Dist_le_dist x y)

theorem dist_incl_le {C V : Set (H → Bool)} [IsMedianCubeSet V] [IsMedianCubeSet C]
    (hCV : C ⊆ V) (x y : MedianCubeSpace C) : dist (incl hCV x) (incl hCV y) ≤ dist x y :=
  le_dist_of_forall_chainLength fun l hl ↦ by
    rw [← chainLength_map_incl hCV x y l]; exact dist_le_chainLength (hl.map_incl hCV)

end Metric

/-! ### Gate retractions onto finite convex subcomplexes and isometric inclusions -/

section GateRetract
universe u
variable {H : Type u} {V C : Set (H → Bool)} [IsMedianCubeSet V]
variable (hCV : C ⊆ V) (hC_fin : C.Finite) (hC_ne : C.Nonempty) (hconv : IsConvexIn V C)
include hCV hC_fin hC_ne hconv

/-- Coordinatewise affine extension of `convexGate` to `MedianCubeSpace V`: keeps coordinate `h`
unchanged where the gate separates `x.floor` and `x.ceil`, and collapses it to the constant gate
value otherwise. -/
@[expose] noncomputable def gateRetract (x : MedianCubeSpace V) : MedianCubeSpace C where
  coord h :=
    if convexGate hCV hC_fin hC_ne hconv x.floor h =
        convexGate hCV hC_fin hC_ne hconv x.ceil h then
      if convexGate hCV hC_fin hC_ne hconv x.floor h then 1 else 0
    else x.coord h
  coord_mem_Icc h := by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact x.coord_mem_Icc h
  finite_fracSupp := by
    refine x.finite_fracSupp.subset fun h hh ↦ ?_
    rw [mem_ofPred_eq] at hh ⊢
    by_cases heq : convexGate hCV hC_fin hC_ne hconv x.floor h =
        convexGate hCV hC_fin hC_ne hconv x.ceil h
    · rw [ite_eq_left heq] at hh
      cases hval : convexGate hCV hC_fin hC_ne hconv x.floor h <;> simp [hval] at hh
    · rwa [ite_eq_right heq] at hh
  rounding_mem r h0 h1 := by
    let r₀ : H → Bool := fun h ↦
      @ite _ (h ∈ x.fracSupp) (Classical.propDecidable _) (r h) (x.floor h)
    have hr₀ : r₀ ∈ x.supportCube.verts :=
      mem_supportCube_verts_iff.2 ⟨fun _ hx0 ↦ by simp [r₀, mem_fracSupp_iff, hx0],
        fun _ hx1 ↦ by simp [r₀, mem_fracSupp_iff, hx1]⟩
    have hr_eq : r = convexGate hCV hC_fin hC_ne hconv r₀ := by
      ext h
      rcases convexGate_subcube_dichotomy hCV hC_fin hC_ne hconv x.supportCube_verts_subset h with
        hconst | hid
      · have heq := hconst _ x.floor_mem_supportCube_verts _ x.ceil_mem_supportCube_verts
        rw [hconst _ hr₀ _ x.floor_mem_supportCube_verts]
        cases hval : convexGate hCV hC_fin hC_ne hconv x.floor h
        · exact h0 h (by rw [ite_eq_left heq, hval]; rfl)
        · exact h1 h (by rw [ite_eq_left heq, hval]; rfl)
      · rw [hid _ hr₀]
        by_cases hfr : h ∈ x.fracSupp
        · dsimp only [r₀]; rw [ite_eq_left hfr]
        · have hfl_eq : x.floor h = x.ceil h := by
            rw [mem_fracSupp_iff, not_and_or, not_lt, not_lt] at hfr
            rcases hfr with hle | hge
            · have hx0 : x.coord h = 0 := le_antisymm hle (x.coord_mem_Icc h).1
              rw [floor_eq_false_iff.2 (by linarith), ceil_eq_false_iff.2 hx0]
            · have hx1 : x.coord h = 1 := le_antisymm (x.coord_mem_Icc h).2 hge
              rw [floor_eq_true_iff.2 hx1, ceil_eq_true_iff.2 (by linarith)]
          have heq : convexGate hCV hC_fin hC_ne hconv x.floor h =
              convexGate hCV hC_fin hC_ne hconv x.ceil h := by
            rw [hid _ x.floor_mem_supportCube_verts, hid _ x.ceil_mem_supportCube_verts, hfl_eq]
          have hπfl := hid _ x.floor_mem_supportCube_verts
          dsimp only [r₀]; rw [ite_eq_right hfr]
          cases hf : x.floor h
          · exact h0 h (by rw [ite_eq_left heq, hπfl, hf]; rfl)
          · exact h1 h (by rw [ite_eq_left heq, hπfl, hf]; rfl)
    rw [hr_eq]
    exact convexGate_mem hCV hC_fin hC_ne hconv (x.supportCube_verts_subset hr₀)

@[simp] theorem gateRetract_incl (x : MedianCubeSpace C) :
    gateRetract hCV hC_fin hC_ne hconv (incl hCV x) = x := by
  ext h
  have hπfl : convexGate hCV hC_fin hC_ne hconv (incl hCV x).floor = x.floor :=
    convexGate_eq_self hCV hC_fin hC_ne hconv x.floor_mem
  have hπce : convexGate hCV hC_fin hC_ne hconv (incl hCV x).ceil = x.ceil :=
    convexGate_eq_self hCV hC_fin hC_ne hconv x.ceil_mem
  change (if convexGate hCV hC_fin hC_ne hconv (incl hCV x).floor h =
      convexGate hCV hC_fin hC_ne hconv (incl hCV x).ceil h then
    if convexGate hCV hC_fin hC_ne hconv (incl hCV x).floor h then 1 else 0 else x.coord h) =
    x.coord h
  rw [hπfl, hπce]
  by_cases heq : x.floor h = x.ceil h
  · rw [ite_eq_left heq]; exact (coord_eq_ite_of_floor_eq_ceil x heq).symm
  · rw [ite_eq_right heq]

private lemma gateRetract_coord_dichotomy {x y : MedianCubeSpace V} (hxy : InSameCube x y) (h : H) :
    (∀ u ∈ (commonCube x y).verts, ∀ v ∈ (commonCube x y).verts,
      convexGate hCV hC_fin hC_ne hconv u h = convexGate hCV hC_fin hC_ne hconv v h) ∧
      (gateRetract hCV hC_fin hC_ne hconv x).coord h =
        (if convexGate hCV hC_fin hC_ne hconv x.floor h then 1 else 0) ∧
      (gateRetract hCV hC_fin hC_ne hconv y).coord h =
        (if convexGate hCV hC_fin hC_ne hconv x.floor h then 1 else 0) ∨
    (∀ u ∈ (commonCube x y).verts, convexGate hCV hC_fin hC_ne hconv u h = u h) ∧
      (gateRetract hCV hC_fin hC_ne hconv x).coord h = x.coord h ∧
      (gateRetract hCV hC_fin hC_ne hconv y).coord h = y.coord h := by
  have hxfl : x.floor ∈ (commonCube x y).verts :=
    mem_commonCube_verts_iff.2 ⟨fun _ hx _ ↦ by simp [hx], fun _ hx _ ↦ by simp [hx]⟩
  have hxce : x.ceil ∈ (commonCube x y).verts :=
    mem_commonCube_verts_iff.2 ⟨fun _ hx _ ↦ by simp [hx], fun _ hx _ ↦ by simp [hx]⟩
  have hyfl : y.floor ∈ (commonCube x y).verts :=
    mem_commonCube_verts_iff.2 ⟨fun _ _ hy ↦ by simp [hy], fun _ _ hy ↦ by simp [hy]⟩
  have hyce : y.ceil ∈ (commonCube x y).verts :=
    mem_commonCube_verts_iff.2 ⟨fun _ _ hy ↦ by simp [hy], fun _ _ hy ↦ by simp [hy]⟩
  rcases convexGate_subcube_dichotomy hCV hC_fin hC_ne hconv (commonCube_verts_subset hxy) h with
    hconst | hid
  · refine Or.inl ⟨hconst, ?_, ?_⟩
    · change (if _ then _ else _) = _
      rw [ite_eq_left (hconst _ hxfl _ hxce)]
    · change (if _ then _ else _) = _
      rw [ite_eq_left (hconst _ hyfl _ hyce), hconst _ hyfl _ hxfl]
  · have h_id (p : MedianCubeSpace V)
        (hfl : convexGate hCV hC_fin hC_ne hconv p.floor h = p.floor h)
        (hce : convexGate hCV hC_fin hC_ne hconv p.ceil h = p.ceil h) :
        (gateRetract hCV hC_fin hC_ne hconv p).coord h = p.coord h := by
      change (if _ then _ else _) = _
      rw [hfl, hce]
      by_cases heq : p.floor h = p.ceil h
      · rw [ite_eq_left heq]; exact (coord_eq_ite_of_floor_eq_ceil p heq).symm
      · rw [ite_eq_right heq]
    exact Or.inr ⟨hid, h_id x (hid _ hxfl) (hid _ hxce), h_id y (hid _ hyfl) (hid _ hyce)⟩

theorem inSameCube_gateRetract {x y : MedianCubeSpace V} (hxy : InSameCube x y) :
    InSameCube (gateRetract hCV hC_fin hC_ne hconv x) (gateRetract hCV hC_fin hC_ne hconv y) := by
  intro r h0 h1
  let r₀ : H → Bool := fun h ↦
    @ite _ (x.coord h = 0 ∧ y.coord h = 0) (Classical.propDecidable _) false
      (@ite _ (x.coord h = 1 ∧ y.coord h = 1) (Classical.propDecidable _) true (r h))
  have hr₀ : r₀ ∈ (commonCube x y).verts :=
    mem_commonCube_verts_iff.2 ⟨fun _ hx hy ↦ by simp [r₀, hx, hy],
      fun _ hx hy ↦ by simp [r₀, hx, hy]⟩
  have hxfl : x.floor ∈ (commonCube x y).verts :=
    mem_commonCube_verts_iff.2 ⟨fun _ hx _ ↦ by simp [hx], fun _ hx _ ↦ by simp [hx]⟩
  have hr_eq : r = convexGate hCV hC_fin hC_ne hconv r₀ := by
    ext h
    rcases gateRetract_coord_dichotomy hCV hC_fin hC_ne hconv hxy h with
      ⟨hconst, hgx, hgy⟩ | ⟨hid, hgx, hgy⟩
    · rw [hconst _ hr₀ _ hxfl]
      cases hval : convexGate hCV hC_fin hC_ne hconv x.floor h
      · exact h0 h (by simp [hgx, hval]) (by simp [hgy, hval])
      · exact h1 h (by simp [hgx, hval]) (by simp [hgy, hval])
    · rw [hid _ hr₀]
      dsimp only [r₀]
      by_cases hxy0 : x.coord h = 0 ∧ y.coord h = 0
      · rw [ite_eq_left hxy0]
        exact h0 h (hgx.trans hxy0.1) (hgy.trans hxy0.2)
      · rw [ite_eq_right hxy0]
        by_cases hxy1 : x.coord h = 1 ∧ y.coord h = 1
        · rw [ite_eq_left hxy1]
          exact h1 h (hgx.trans hxy1.1) (hgy.trans hxy1.2)
        · rw [ite_eq_right hxy1]
  rw [hr_eq]
  exact convexGate_mem hCV hC_fin hC_ne hconv (commonCube_verts_subset hxy hr₀)

theorem l2Dist_gateRetract_le {x y : MedianCubeSpace V} (hxy : InSameCube x y) :
    l2Dist (gateRetract hCV hC_fin hC_ne hconv x) (gateRetract hCV hC_fin hC_ne hconv y) ≤
      l2Dist x y := by
  classical
  have : IsMedianCubeSet C := IsMedianCubeSet.of_isConvexIn hCV hconv
  let gx := gateRetract hCV hC_fin hC_ne hconv x
  let gy := gateRetract hCV hC_fin hC_ne hconv y
  let s : Finset H := (finite_coordDiff x y).toFinset ∪ (finite_coordDiff gx gy).toFinset
  have hxy_s : {h : H | x.coord h ≠ y.coord h} ⊆ (s : Set H) := fun _ hh ↦
    Finset.mem_coe.2 (Finset.mem_union_left _ ((finite_coordDiff x y).mem_toFinset.2 hh))
  have hg_s : {h : H | gx.coord h ≠ gy.coord h} ⊆ (s : Set H) := fun _ hh ↦
    Finset.mem_coe.2 (Finset.mem_union_right _ ((finite_coordDiff gx gy).mem_toFinset.2 hh))
  rw [l2Dist_eq_sqrt_sum hg_s, l2Dist_eq_sqrt_sum hxy_s]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun h _ ↦ ?_)
  rcases gateRetract_coord_dichotomy hCV hC_fin hC_ne hconv hxy h with
    ⟨_, hgx, hgy⟩ | ⟨_, hgx, hgy⟩
  · change (gx.coord h - gy.coord h) ^ 2 ≤ _
    rw [hgx, hgy, sub_self, zero_pow (by norm_num)]; exact sq_nonneg _
  · change (gx.coord h - gy.coord h) ^ 2 ≤ _; rw [hgx, hgy]

/-- The gate retraction onto a finite nonempty convex subcomplex is $1$-Lipschitz for the
cube-chain metric. -/
theorem dist_gateRetract_le (x y : MedianCubeSpace V) :
    have : IsMedianCubeSet C := IsMedianCubeSet.of_isConvexIn hCV hconv
    dist (gateRetract hCV hC_fin hC_ne hconv x) (gateRetract hCV hC_fin hC_ne hconv y) ≤
      dist x y := by
  have : IsMedianCubeSet C := IsMedianCubeSet.of_isConvexIn hCV hconv
  let g := gateRetract hCV hC_fin hC_ne hconv
  have hchain : ∀ {a b : MedianCubeSpace V} {l : List (MedianCubeSpace V)}, IsCubeChain a b l →
      IsCubeChain (g a) (g b) (l.map g) ∧
        chainLength (g a) (g b) (l.map g) ≤ chainLength a b l := by
    intro a b l; induction l generalizing a with
    | nil =>
      exact fun h ↦ ⟨inSameCube_gateRetract hCV hC_fin hC_ne hconv h,
        l2Dist_gateRetract_le hCV hC_fin hC_ne hconv h⟩
    | cons _ _ ih =>
      rintro ⟨h1, h2⟩; obtain ⟨hc, hl⟩ := ih h2
      exact ⟨⟨inSameCube_gateRetract hCV hC_fin hC_ne hconv h1, hc⟩,
        add_le_add (l2Dist_gateRetract_le hCV hC_fin hC_ne hconv h1) hl⟩
  refine le_dist_of_forall_chainLength fun l hl ↦ ?_
  obtain ⟨hgc, hgl⟩ := hchain hl; exact (dist_le_chainLength hgc).trans hgl

/-- The canonical inclusion `incl : MedianCubeSpace C → MedianCubeSpace V` of any finite nonempty
convex subset `C ⊆ V` is an isometry. -/
theorem isometry_incl :
    have : IsMedianCubeSet C := IsMedianCubeSet.of_isConvexIn hCV hconv
    Isometry (incl hCV) := by
  have : IsMedianCubeSet C := IsMedianCubeSet.of_isConvexIn hCV hconv
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm (dist_incl_le hCV x y) ?_
  simpa only [gateRetract_incl] using
    dist_gateRetract_le hCV hC_fin hC_ne hconv (incl hCV x) (incl hCV y)

end GateRetract

end MedianCubeSpace

end PaperLib.CubicalComplex
