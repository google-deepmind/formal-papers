module

public import Mathlib.Topology.Algebra.Module.LocallyConvex

import PaperLib.GroupTheory.Amenable.FixedPoint

/-!
# Right Topological Semigroups, Topological Centres, and Compact Convex Power Hulls

This module develops right topological semigroups, topological centres and relative topological
centres, closures of subsemigroups inside the topological centre, compact convex power hulls in
Hausdorff locally convex real topological vector spaces, Markov–Kakutani idempotent fixed points,
and the pointwise transformation monoid `Function.End X`.

## Main declarations

- `IsRightTopologicalSemigroup`, `isRightTopologicalSemigroup_iff`,
  `IsRightTopologicalSemigroup.of_separatelyContinuousMul`,
  `Subsemigroup.instIsRightTopologicalSemigroup`, `Submonoid.instIsRightTopologicalSemigroup`,
  `Prod.instIsRightTopologicalSemigroup`, `Pi.instIsRightTopologicalSemigroup`:
  semigroups in which right translation `x ↦ x * y` is continuous, with permanence instances.
- `topologicalCentre`, `topologicalCentre_def`, `mem_topologicalCentre_iff`,
  `one_mem_topologicalCentre`, `topologicalCentre_eq_top_of_separatelyContinuousMul`,
  `separatelyContinuousMul_iff_topologicalCentre_eq_top`, `topologicalCentreOn`,
  `topologicalCentreOn_def`, `mem_topologicalCentreOn_iff`, `topologicalCentreOn_subset`,
  `topologicalCentreOn_univ`, `mem_topologicalCentreOn_of_mem_topologicalCentre`,
  `mul_mem_topologicalCentreOn`, `Subsemigroup.mem_topologicalCentre_iff_mem_topologicalCentreOn`:
  the topological centre `Λ(S)` and relative topological centre `Λ_K(S)`.
- `closure_mul_mem_of_subset_topologicalCentreOn`,
  `Subsemigroup.closure_mul_mem_of_subset_topologicalCentre`,
  `Subsemigroup.topologicalClosureOfSubsetTopologicalCentre`,
  `commute_of_mem_closure_of_mem_topologicalCentreOn`, `commute_of_mem_closure_of_commute`:
  closure multiplication and Hausdorff centralizer extension for subsets in the topological centre.
- `exists_fixedPoint_of_continuousOn_affine`, `closedConvexHullPowers`,
  `closedConvexHullPowers_def`, `closedConvexHullPowers_eq_closure_convexHull_pow`,
  `self_mem_closedConvexHullPowers`, `iterate_mul_mem_closedConvexHullPowers`,
  `pow_succ_mem_closedConvexHullPowers`, `pow_mem_closedConvexHullPowers`,
  `nonempty_closedConvexHullPowers`, `convex_closedConvexHullPowers`,
  `closedConvexHullPowers_subset`, `isCompact_closedConvexHullPowers`,
  `convex_topologicalCentreOn_of_affineOn`, `convex_topologicalCentreOn`,
  `mul_mem_closedConvexHullPowers_of_affineOn`, `mul_mem_closedConvexHullPowers`,
  `mul_comm_of_mem_closedConvexHullPowers_of_affineOn`, `mul_comm_of_mem_closedConvexHullPowers`,
  `mul_eq_right_of_mem_closedConvexHullPowers_of_affineOn`,
  `mul_eq_right_of_mem_closedConvexHullPowers_of_mul_eq`,
  `exists_mul_eq_self_mem_closedConvexHullPowers_of_affineOn`,
  `exists_mul_eq_self_mem_closedConvexHullPowers`:
  compact convex power hulls `Σ_t` and Markov–Kakutani idempotent fixed points
  `t * s₀ = s₀ = s₀ * t`.
- `Function.End.instTopologicalSpace`, `Function.End.homeomorphPi`, `Function.End.instT2Space`,
  `Function.End.instNontrivial`, `Function.End.instIsRightTopologicalSemigroup`,
  `Function.End.mem_topologicalCentre_iff`, `isRightTopologicalSemigroup_multiplicative_real`,
  `topologicalCentre_multiplicative_real`, `Function.End.realHeaviside`,
  `Function.End.not_continuous_realHeaviside`,
  `Function.End.realHeaviside_notMem_topologicalCentre`,
  `Function.End.topologicalCentre_real_lt_top`, `Function.End.not_separatelyContinuousMul_real`,
  `Function.End.not_continuousMul_real`,
  `Function.End.not_isRightTopologicalSemigroup_mulOpposite_real`:
  pointwise topology on `Function.End X`, `Λ(X^X) = C(X, X)`, and `[Nontrivial]` witnesses.
-/

public section

open Filter Set Topology

/-! ### Right topological semigroups -/

/-- A semigroup `S` equipped with a topology is a *right topological semigroup* if right
translation `x ↦ x * y` is continuous for every fixed `y : S`. -/
class IsRightTopologicalSemigroup (S : Type*) [Semigroup S] [TopologicalSpace S] : Prop where
  /-- Right multiplication by any fixed element `y : S` is continuous. -/
  continuous_mul_right (y : S) : Continuous (· * y)

/-- Equivalence characterization of `IsRightTopologicalSemigroup`. -/
@[simp, grind =]
theorem isRightTopologicalSemigroup_iff {S : Type*} [Semigroup S] [TopologicalSpace S] :
    IsRightTopologicalSemigroup S ↔ ∀ y : S, Continuous (· * y) :=
  ⟨fun h ↦ h.continuous_mul_right, fun h ↦ ⟨h⟩⟩

/-- Every semigroup with separately continuous multiplication (and in particular every semigroup
with `[ContinuousMul S]`) is a right topological semigroup. -/
instance IsRightTopologicalSemigroup.of_separatelyContinuousMul {S : Type*} [Semigroup S]
    [TopologicalSpace S] [SeparatelyContinuousMul S] : IsRightTopologicalSemigroup S where
  continuous_mul_right := continuous_mul_const

/-- Any subsemigroup of a right topological semigroup inherits the right topological semigroup
property under the subspace topology. -/
instance Subsemigroup.instIsRightTopologicalSemigroup {S : Type*} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] (H : Subsemigroup S) :
    IsRightTopologicalSemigroup H where
  continuous_mul_right y :=
    Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      (IsRightTopologicalSemigroup.continuous_mul_right (y : S)).comp continuous_subtypeVal

/-- Any submonoid of a right topological monoid inherits the right topological semigroup property
under the subspace topology. -/
instance Submonoid.instIsRightTopologicalSemigroup {M : Type*} [Monoid M] [TopologicalSpace M]
    [IsRightTopologicalSemigroup M] (H : Submonoid M) : IsRightTopologicalSemigroup H where
  continuous_mul_right y :=
    Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      (IsRightTopologicalSemigroup.continuous_mul_right (y : M)).comp continuous_subtypeVal

/-- Binary Cartesian product of right topological semigroups. -/
instance Prod.instIsRightTopologicalSemigroup {S T : Type*} [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] [Semigroup T] [TopologicalSpace T]
    [IsRightTopologicalSemigroup T] : IsRightTopologicalSemigroup (S × T) where
  continuous_mul_right y :=
    ((IsRightTopologicalSemigroup.continuous_mul_right y.1).comp continuous_fst).prodMk
      ((IsRightTopologicalSemigroup.continuous_mul_right y.2).comp continuous_snd)

/-- Arbitrary indexed product of right topological semigroups under the product topology. -/
instance Pi.instIsRightTopologicalSemigroup {ι : Type*} {S : ι → Type*} [∀ i, Semigroup (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, IsRightTopologicalSemigroup (S i)] :
    IsRightTopologicalSemigroup (∀ i, S i) where
  continuous_mul_right y :=
    continuous_pi fun i ↦
      (IsRightTopologicalSemigroup.continuous_mul_right (y i)).comp (continuous_apply i)

/-! ### Topological centre and relative topological centre -/

/-- The *topological centre* `Λ(S)` of a semigroup `S` equipped with a topology is the subsemigroup
of elements `x : S` for which left translation `y ↦ x * y` is continuous on `S`. -/
def topologicalCentre (S : Type*) [Semigroup S] [TopologicalSpace S] : Subsemigroup S where
  carrier := {x : S | Continuous (x * ·)}
  mul_mem' {x y} hx hy := by
    change Continuous fun z ↦ x * y * z
    simpa only [Function.comp_def, mul_assoc] using hx.comp hy

/-- Underlying carrier set of `topologicalCentre S`. -/
theorem topologicalCentre_def (S : Type*) [Semigroup S] [TopologicalSpace S] :
    (topologicalCentre S : Set S) = {x : S | Continuous (x * ·)} := by rfl

/-- Membership in `topologicalCentre S` holds if and only if left multiplication `(x * ·)` is
continuous. -/
@[simp, grind =]
theorem mem_topologicalCentre_iff {S : Type*} [Semigroup S] [TopologicalSpace S] {x : S} :
    x ∈ topologicalCentre S ↔ Continuous (x * ·) := Iff.rfl

/-- In any monoid `M` equipped with a topology, `1` belongs to `topologicalCentre M`. -/
theorem one_mem_topologicalCentre {M : Type*} [Monoid M] [TopologicalSpace M] :
    (1 : M) ∈ topologicalCentre M := by
  rw [mem_topologicalCentre_iff]
  simpa only [one_mul] using continuous_id'

/-- Whenever multiplication on `S` is separately continuous, `topologicalCentre S = ⊤`. -/
@[simp]
theorem topologicalCentre_eq_top_of_separatelyContinuousMul {S : Type*} [Semigroup S]
    [TopologicalSpace S] [SeparatelyContinuousMul S] : topologicalCentre S = ⊤ := by
  ext x; simp [continuous_const_mul]

/-- A right topological semigroup `S` has separately continuous multiplication if and only if its
topological centre is the whole semigroup `⊤`. -/
theorem separatelyContinuousMul_iff_topologicalCentre_eq_top {S : Type*} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] :
    SeparatelyContinuousMul S ↔ topologicalCentre S = ⊤ :=
  ⟨fun _ ↦ topologicalCentre_eq_top_of_separatelyContinuousMul, fun h ↦
    { continuous_const_mul := fun {a} ↦ mem_topologicalCentre_iff.1 (h ▸ Subsemigroup.mem_top a)
      continuous_mul_const := fun {a} ↦ IsRightTopologicalSemigroup.continuous_mul_right a }⟩

/-- The *relative topological centre* `Λ_K(S)` of a semigroup `S` on a subset `K ⊆ S`, consisting
of all elements `x ∈ K` whose left translation `y ↦ x * y` is continuous on `K`. -/
def topologicalCentreOn (S : Type*) [Semigroup S] [TopologicalSpace S] (K : Set S) : Set S :=
  {x ∈ K | ContinuousOn (x * ·) K}

/-- Definitional formula for `topologicalCentreOn S K`. -/
theorem topologicalCentreOn_def (S : Type*) [Semigroup S] [TopologicalSpace S] (K : Set S) :
    topologicalCentreOn S K = {x ∈ K | ContinuousOn (x * ·) K} := by rfl

/-- Membership in `topologicalCentreOn S K` holds iff `x ∈ K` and `ContinuousOn (x * ·) K`. -/
@[simp, grind =]
theorem mem_topologicalCentreOn_iff {S : Type*} [Semigroup S] [TopologicalSpace S] {K : Set S}
    {x : S} : x ∈ topologicalCentreOn S K ↔ x ∈ K ∧ ContinuousOn (x * ·) K := Iff.rfl

/-- The relative topological centre `topologicalCentreOn S K` is contained in `K`. -/
theorem topologicalCentreOn_subset {S : Type*} [Semigroup S] [TopologicalSpace S] (K : Set S) :
    topologicalCentreOn S K ⊆ K := fun _ h ↦ h.1

/-- On `Set.univ`, `topologicalCentreOn S Set.univ` coincides with `topologicalCentre S`. -/
@[simp]
theorem topologicalCentreOn_univ (S : Type*) [Semigroup S] [TopologicalSpace S] :
    topologicalCentreOn S Set.univ = (topologicalCentre S : Set S) := by
  ext x; simp [continuousOn_univ]

/-- Any element of `K` belonging to `topologicalCentre S` belongs to `topologicalCentreOn S K`. -/
theorem mem_topologicalCentreOn_of_mem_topologicalCentre {S : Type*} [Semigroup S]
    [TopologicalSpace S] {K : Set S} {x : S} (hxK : x ∈ K) (hx : x ∈ topologicalCentre S) :
    x ∈ topologicalCentreOn S K := ⟨hxK, hx.continuousOn⟩

/-- If `K ⊆ S` is closed under multiplication, then `topologicalCentreOn S K` is closed under
multiplication. -/
theorem mul_mem_topologicalCentreOn {S : Type*} [Semigroup S] [TopologicalSpace S] {K : Set S}
    (hKmul : ∀ u ∈ K, ∀ v ∈ K, u * v ∈ K) {x y : S}
    (hx : x ∈ topologicalCentreOn S K) (hy : y ∈ topologicalCentreOn S K) :
    x * y ∈ topologicalCentreOn S K :=
  ⟨hKmul x hx.1 y hy.1, by
    simpa only [Function.comp_def, mul_assoc] using hx.2.comp hy.2 fun z hz ↦ hKmul y hy.1 z hz⟩

/-- For any subsemigroup `H : Subsemigroup S` equipped with the subspace topology, an element
`x : H` lies in `topologicalCentre H` if and only if `(x : S) ∈ topologicalCentreOn S H`. -/
@[grind =]
theorem Subsemigroup.mem_topologicalCentre_iff_mem_topologicalCentreOn {S : Type*} [Semigroup S]
    [TopologicalSpace S] (H : Subsemigroup S) {x : H} :
    x ∈ topologicalCentre H ↔ (x : S) ∈ topologicalCentreOn S H := by
  rw [mem_topologicalCentre_iff, mem_topologicalCentreOn_iff,
    Topology.IsInducing.subtypeVal.continuous_iff, continuousOn_iff_continuous_domRestrict]
  exact ⟨fun h ↦ ⟨x.property, h⟩, fun h ↦ h.2⟩

/-! ### Closures of subsemigroups inside the topological centre -/

/-- **Closure of a subsemigroup inside the relative topological centre** (localized Schneider–Thom
lemma): if `K ⊆ S` is closed and right-topological (`∀ y ∈ K, ContinuousOn (· * y) K`), and
`T ⊆ topologicalCentreOn S K` is closed under multiplication, then `closure T` is closed under
multiplication. -/
theorem closure_mul_mem_of_subset_topologicalCentreOn {S : Type*} [Semigroup S]
    [TopologicalSpace S] {K T : Set S} (hKclosed : IsClosed K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K) (hTmul : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T)
    (hT : T ⊆ topologicalCentreOn S K) {x y : S} (hx : x ∈ closure T) (hy : y ∈ closure T) :
    x * y ∈ closure T := by
  have hclK : closure T ⊆ K := closure_minimal (hT.trans (topologicalCentreOn_subset K)) hKclosed
  have hleft : ∀ t ∈ T, t * y ∈ closure T := fun t ht ↦
    (MapsTo.closure_of_continuousOn (fun z hz ↦ hTmul t ht z hz) ((hT ht).2.mono hclK)) hy
  have hright : x * y ∈ closure (closure T) :=
    (MapsTo.closure_of_continuousOn (f := (· * y)) hleft ((hKright y (hclK hy)).mono hclK)) hx
  rwa [closure_closure] at hright

/-- **Closure of a subsemigroup inside the topological centre**: in a right topological semigroup
`S`, if a subsemigroup `T : Subsemigroup S` is contained in `topologicalCentre S`, then the
topological closure of `T` is closed under multiplication. -/
theorem Subsemigroup.closure_mul_mem_of_subset_topologicalCentre {S : Type*} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] {T : Subsemigroup S}
    (hT : (T : Set S) ⊆ topologicalCentre S) {x y : S}
    (hx : x ∈ _root_.closure (T : Set S)) (hy : y ∈ _root_.closure (T : Set S)) :
    x * y ∈ _root_.closure (T : Set S) :=
  closure_mul_mem_of_subset_topologicalCentreOn isClosed_univ
    (fun z _ ↦ (IsRightTopologicalSemigroup.continuous_mul_right z).continuousOn)
    (fun _ hu _ hv ↦ T.mul_mem hu hv)
    (by rwa [topologicalCentreOn_univ]) hx hy

/-- Bundled topological closure `Subsemigroup S` of a subsemigroup `T` contained in
`topologicalCentre S` inside a right topological semigroup `S`. -/
def Subsemigroup.topologicalClosureOfSubsetTopologicalCentre {S : Type*} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] (T : Subsemigroup S)
    (hT : (T : Set S) ⊆ topologicalCentre S) : Subsemigroup S where
  carrier := _root_.closure (T : Set S)
  mul_mem' hx hy := T.closure_mul_mem_of_subset_topologicalCentre hT hx hy

@[simp]
theorem Subsemigroup.coe_topologicalClosureOfSubsetTopologicalCentre {S : Type*} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] (T : Subsemigroup S)
    (hT : (T : Set S) ⊆ topologicalCentre S) :
    (T.topologicalClosureOfSubsetTopologicalCentre hT : Set S) = _root_.closure (T : Set S) := by
  rfl

@[simp, grind =]
theorem Subsemigroup.mem_topologicalClosureOfSubsetTopologicalCentre {S : Type*} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] (T : Subsemigroup S)
    (hT : (T : Set S) ⊆ topologicalCentre S) {x : S} :
    x ∈ T.topologicalClosureOfSubsetTopologicalCentre hT ↔ x ∈ _root_.closure (T : Set S) :=
  Iff.rfl

/-- Localized centralizer extension in a Hausdorff space: if `K ⊆ S` is closed and
right-topological, `T ⊆ K`, and `x ∈ topologicalCentreOn S K` commutes with every `z ∈ T`, then `x`
commutes with every `y ∈ closure T`. -/
theorem commute_of_mem_closure_of_mem_topologicalCentreOn {S : Type*} [Semigroup S]
    [TopologicalSpace S] [T2Space S] {K T : Set S} (hKclosed : IsClosed K)
    (hKright : ∀ z ∈ K, ContinuousOn (· * z) K) (hTK : T ⊆ K) {x y : S}
    (hx : x ∈ topologicalCentreOn S K) (hcomm : ∀ z ∈ T, Commute x z) (hy : y ∈ closure T) :
    Commute x y := by
  have hne : (𝓝[T] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have hyK : y ∈ K := closure_minimal hTK hKclosed hy
  have h1 : Tendsto (x * ·) (𝓝[T] y) (𝓝 (x * y)) :=
    (hx.2 y hyK).mono_left (nhdsWithin_mono y hTK)
  have h2 : Tendsto (· * x) (𝓝[T] y) (𝓝 (y * x)) :=
    (hKright x hx.1 y hyK).mono_left (nhdsWithin_mono y hTK)
  exact tendsto_nhds_unique' hne
    (h1.congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ (hcomm z hz).eq)) h2

/-- In a Hausdorff right topological semigroup `S`, any element `x ∈ topologicalCentre S` commuting
with all elements of a subset `T ⊆ S` commutes with all elements of `closure T`. -/
theorem commute_of_mem_closure_of_commute {S : Type*} [Semigroup S] [TopologicalSpace S]
    [IsRightTopologicalSemigroup S] [T2Space S] {T : Set S} {x y : S}
    (hx : x ∈ topologicalCentre S) (hcomm : ∀ z ∈ T, Commute x z) (hy : y ∈ closure T) :
    Commute x y :=
  commute_of_mem_closure_of_mem_topologicalCentreOn isClosed_univ
    (fun z _ ↦ (IsRightTopologicalSemigroup.continuous_mul_right z).continuousOn)
    (subset_univ T) (mem_topologicalCentreOn_of_mem_topologicalCentre (mem_univ x) hx) hcomm hy

/-! ### Markov–Kakutani fixed-point theorem for `ContinuousOn` affine maps -/

/-- **Markov–Kakutani fixed-point theorem for continuous affine self-maps on `K`**: if `K` is a
nonempty compact convex subset of a Hausdorff locally convex real topological vector space `E`, and
`f : E → E` maps `K` into `K`, is continuous on `K`, and preserves convex combinations on `K`, then
`f` has a fixed point in `K`.

Proved by embedding `K` via point evaluation into the product space `A(K) → ℝ` over continuous
affine real-valued functions on `K` and applying `exists_fixedPoint_continuousAffineMap`. -/
theorem exists_fixedPoint_of_continuousOn_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {f : E → E} (hfK : MapsTo f K K)
    (hfcont : ContinuousOn f K)
    (hfaff : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a • f x + b • f y) :
    ∃ x ∈ K, f x = x := by
  let τ : K → K := fun x ↦ ⟨f x.val, hfK x.property⟩
  have hτ_cont : Continuous τ :=
    Topology.IsInducing.subtypeVal.continuous_iff.2
      (continuousOn_iff_continuous_domRestrict.1 hfcont)
  let AffK := {h : C(K, ℝ) // ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    h ⟨a • x.val + b • y.val, hKconv x.property y.property ha hb hab⟩ = a * h x + b * h y}
  let j : K → (AffK → ℝ) := fun x h ↦ h.val x
  have hj_cont : Continuous j := continuous_pi fun h ↦ h.val.continuous
  have hj_inj : Function.Injective j := fun x y hxy ↦ Subtype.ext <|
    SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun ℓ ↦ by
      let hℓ : AffK := ⟨ℓ.restrictContinuousMap K, fun u v a b _ _ _ ↦ by
        simp [ContinuousLinearMap.restrictContinuousMap_apply, map_add, map_smul, smul_eq_mul]⟩
      simpa only [j, hℓ, ContinuousLinearMap.restrictContinuousMap_apply] using congr_fun hxy hℓ
  let M : Set (AffK → ℝ) := range j
  have hM_ne : M.Nonempty := by
    have : Nonempty K := hKne.to_subtype
    exact range_nonempty j
  have hM_comp : IsCompact M :=
    let _ : CompactSpace K := isCompact_iff_compactSpace.1 hKcomp
    isCompact_range hj_cont
  have hM_conv : Convex ℝ M := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    refine ⟨⟨a • x.val + b • y.val, hKconv x.property y.property ha hb hab⟩, ?_⟩
    ext h
    simpa only [j, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.property x y a b ha hb hab
  let τPull : AffK → AffK := fun h ↦
    ⟨h.val.comp ⟨τ, hτ_cont⟩, fun x y a b ha hb hab ↦ by
      have hτ_aff : τ ⟨a • x.val + b • y.val, hKconv x.property y.property ha hb hab⟩ =
          ⟨a • (τ x).val + b • (τ y).val, hKconv (τ x).property (τ y).property ha hb hab⟩ :=
        Subtype.ext (hfaff x.val x.property y.val y.property a b ha hb hab)
      change h.val (τ ⟨a • x.val + b • y.val, hKconv x.property y.property ha hb hab⟩) =
          a * h.val (τ x) + b * h.val (τ y)
      rw [hτ_aff]
      exact h.property (τ x) (τ y) a b ha hb hab⟩
  let Tlin : (AffK → ℝ) →L[ℝ] (AffK → ℝ) :=
    { toFun := fun Φ h ↦ Φ (τPull h)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun h ↦ continuous_apply (τPull h) }
  have hTM : MapsTo Tlin.toContinuousAffineMap M M := by rintro _ ⟨x, rfl⟩; exact ⟨τ x, rfl⟩
  obtain ⟨Φ₀, ⟨x₀, rfl⟩, hfix⟩ :=
    exists_fixedPoint_continuousAffineMap hM_ne hM_comp hM_conv Tlin.toContinuousAffineMap hTM
  exact ⟨x₀.val, x₀.property, congr_arg Subtype.val (hj_inj hfix)⟩

/-! ### Compact convex power hulls and idempotent fixed points -/

private theorem range_iterate_mul_subset {S : Type*} [Mul S] {A : Set S} {t : S} (ht : t ∈ A)
    (hmul : ∀ x ∈ A, t * x ∈ A) : range (fun n : ℕ ↦ (t * ·)^[n] t) ⊆ A := by
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact ht
  | succ n ih =>
    change (t * ·)^[n + 1] t ∈ A
    rw [Function.iterate_succ_apply']
    exact hmul _ ih

section PowerHullBasic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- The *closed convex power hull* `Σ_t = closure (convexHull ℝ {(t * ·)^[n] t | n : ℕ})` of an
element `t` in a real module `E` equipped with a topology and a multiplication. When `E` is a
`Monoid`, `(t * ·)^[n] t = t ^ (n + 1)` (`closedConvexHullPowers_eq_closure_convexHull_pow`). -/
def closedConvexHullPowers [Mul E] (t : E) : Set E :=
  closure (convexHull ℝ (range fun n : ℕ ↦ (t * ·)^[n] t))

/-- Definitional formula for `closedConvexHullPowers t`. -/
theorem closedConvexHullPowers_def [Mul E] (t : E) :
    closedConvexHullPowers t = closure (convexHull ℝ (range fun n : ℕ ↦ (t * ·)^[n] t)) := by rfl

private theorem iterate_mul_eq_pow_succ {M : Type*} [Monoid M] (t : M) :
    ∀ n : ℕ, (t * ·)^[n] t = t ^ (n + 1)
  | 0 => (pow_one t).symm
  | n + 1 => by rw [Function.iterate_succ_apply', iterate_mul_eq_pow_succ t n, ← pow_succ']

/-- In a `Monoid E`, `closedConvexHullPowers t` coincides with
`closure (convexHull ℝ (Set.range fun n : ℕ ↦ t ^ (n + 1)))`. -/
theorem closedConvexHullPowers_eq_closure_convexHull_pow [Monoid E] (t : E) :
    closedConvexHullPowers t = closure (convexHull ℝ (range fun n : ℕ ↦ t ^ (n + 1))) := by
  simp_rw [closedConvexHullPowers_def, iterate_mul_eq_pow_succ]

/-- Every iterated product `(t * ·)^[n] t` belongs to `closedConvexHullPowers t`. -/
theorem iterate_mul_mem_closedConvexHullPowers [Mul E] (t : E) (n : ℕ) :
    (t * ·)^[n] t ∈ closedConvexHullPowers t :=
  subset_closure (subset_convexHull ℝ _ ⟨n, rfl⟩)

/-- The generator `t` itself belongs to `closedConvexHullPowers t`. -/
@[simp]
theorem self_mem_closedConvexHullPowers [Mul E] (t : E) : t ∈ closedConvexHullPowers t :=
  iterate_mul_mem_closedConvexHullPowers t 0

/-- In a `Monoid E`, `t ^ (n + 1) ∈ closedConvexHullPowers t` for every `n : ℕ`. -/
@[simp]
theorem pow_succ_mem_closedConvexHullPowers [Monoid E] (t : E) (n : ℕ) :
    t ^ (n + 1) ∈ closedConvexHullPowers t := by
  rw [← iterate_mul_eq_pow_succ]
  exact iterate_mul_mem_closedConvexHullPowers t n

/-- In a `Monoid E`, `t ^ n ∈ closedConvexHullPowers t` for every positive exponent `1 ≤ n`. -/
theorem pow_mem_closedConvexHullPowers [Monoid E] (t : E) {n : ℕ} (hn : 1 ≤ n) :
    t ^ n ∈ closedConvexHullPowers t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact pow_succ_mem_closedConvexHullPowers t k

/-- `closedConvexHullPowers t` is always nonempty (`t ∈ closedConvexHullPowers t`). -/
theorem nonempty_closedConvexHullPowers [Mul E] (t : E) : (closedConvexHullPowers t).Nonempty :=
  ⟨t, self_mem_closedConvexHullPowers t⟩

/-- In a real topological module with continuous addition and continuous scalar multiplication,
`closedConvexHullPowers t` is convex. -/
theorem convex_closedConvexHullPowers [ContinuousAdd E] [ContinuousConstSMul ℝ E] [Mul E] (t : E) :
    Convex ℝ (closedConvexHullPowers t) := fun _ hx _ hy a b ha hb hab ↦
  map_mem_closure₂ (f := fun x' y' ↦ a • x' + b • y')
    ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)) hx hy
    fun _ hx' _ hy' ↦ (convex_convexHull ℝ _) hx' hy' ha hb hab

/-- If `K ⊆ E` is closed, convex, and closed under multiplication, then `closedConvexHullPowers t`
is contained in `K` whenever `t ∈ K`. -/
theorem closedConvexHullPowers_subset [Mul E] {K : Set E} (hKclosed : IsClosed K)
    (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) {t : E} (htK : t ∈ K) :
    closedConvexHullPowers t ⊆ K :=
  closure_minimal (convexHull_min (range_iterate_mul_subset htK (hKmul t htK)) hKconv) hKclosed

/-- If `K ⊆ E` is compact, convex, and closed under multiplication in a Hausdorff space `E`, then
`closedConvexHullPowers t` is compact for every `t ∈ K`. -/
theorem isCompact_closedConvexHullPowers [T2Space E] [Mul E] {K : Set E} (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) {t : E} (htK : t ∈ K) :
    IsCompact (closedConvexHullPowers t) :=
  hKcomp.of_isClosed_subset isClosed_closure
    (closedConvexHullPowers_subset hKcomp.isClosed hKconv hKmul htK)

end PowerHullBasic

section PowerHullSemigroup

private theorem iterate_mul_mul {S : Type*} [Semigroup S] (t : S) :
    ∀ (m : ℕ) (w : S), (t * ·)^[m] t * w = (t * ·)^[m + 1] w
  | 0, _ => rfl
  | m + 1, w => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_assoc,
      iterate_mul_mul t m w]

private theorem iterate_mul_comm_self {S : Type*} [Semigroup S] (t : S) :
    ∀ n : ℕ, t * (t * ·)^[n] t = (t * ·)^[n] t * t
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', mul_assoc, ← iterate_mul_comm_self t n]

section AddCommMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [Semigroup E] {K : Set E}

/-- If `K ⊆ E` is convex and right multiplication `(· * z)` is affine on `K` for every `z ∈ K`,
then the relative topological centre `topologicalCentreOn E K` is convex. -/
theorem convex_topologicalCentreOn_of_affineOn [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    (hKconv : Convex ℝ K)
    (hright_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • x + b • y) * z = a • (x * z) + b • (y * z)) :
    Convex ℝ (topologicalCentreOn E K) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨hKconv hx.1 hy.1 ha hb hab, ?_⟩
  exact ((hx.2.const_smul a).add (hy.2.const_smul b)).congr fun z hz ↦
    hright_aff z hz x hx.1 y hy.1 a b ha hb hab

/-- When multiplication on `E` distributes over addition on the right and is compatible with real
scalar multiplication in the left factor (`[IsScalarTower ℝ E E]`), `topologicalCentreOn E K` is
convex for every convex `K ⊆ E`. -/
theorem convex_topologicalCentreOn [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    [RightDistribClass E] [IsScalarTower ℝ E E] (hKconv : Convex ℝ K) :
    Convex ℝ (topologicalCentreOn E K) :=
  convex_topologicalCentreOn_of_affineOn hKconv fun _ _ _ _ _ _ _ _ _ _ _ ↦ by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]

/-- **Subsemigroup closure of `closedConvexHullPowers`** (general affine-on-`K` form): if `K ⊆ E`
is closed, convex, right-topological, and closed under an associative multiplication that is affine
in each variable on `K`, then `closedConvexHullPowers t` is closed under multiplication for every
`t ∈ topologicalCentreOn E K`. -/
theorem mul_mem_closedConvexHullPowers_of_affineOn [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K)
    (hleft_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      z * (a • x + b • y) = a • (z * x) + b • (z * y))
    (hright_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • x + b • y) * z = a • (x * z) + b • (y * z))
    {t : E} (ht : t ∈ topologicalCentreOn E K)
    {x y : E} (hx : x ∈ closedConvexHullPowers t) (hy : y ∈ closedConvexHullPowers t) :
    x * y ∈ closedConvexHullPowers t := by
  let P : Set E := range fun n : ℕ ↦ (t * ·)^[n] t
  let C : Set E := convexHull ℝ P
  have hP_tc : P ⊆ topologicalCentreOn E K :=
    range_iterate_mul_subset ht fun _ hw ↦ mul_mem_topologicalCentreOn hKmul ht hw
  have hP_K : P ⊆ K := hP_tc.trans (topologicalCentreOn_subset K)
  have hC_tc : C ⊆ topologicalCentreOn E K :=
    convexHull_min hP_tc (convex_topologicalCentreOn_of_affineOn hKconv hright_aff)
  have hC_K : C ⊆ K := hC_tc.trans (topologicalCentreOn_subset K)
  have hP_mul : ∀ u ∈ P, ∀ v ∈ P, u * v ∈ P := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨m + 1 + n, ?_⟩
    dsimp only
    rw [iterate_mul_mul, ← Function.iterate_add_apply]
  have hPC_mul : ∀ p ∈ P, ∀ v ∈ C, p * v ∈ C := fun p hp v hv ↦ by
    have hsub : C ⊆ {w ∈ K | p * w ∈ C} := convexHull_min
      (fun w hw ↦ ⟨hP_K hw, subset_convexHull ℝ P (hP_mul p hp w hw)⟩)
      (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ⟨hKconv hw₁.1 hw₂.1 ha hb hab, by
        rw [hleft_aff p (hP_K hp) w₁ hw₁.1 w₂ hw₂.1 a b ha hb hab]
        exact (convex_convexHull ℝ P) hw₁.2 hw₂.2 ha hb hab⟩)
    exact (hsub hv).2
  have hC_mul : ∀ u ∈ C, ∀ v ∈ C, u * v ∈ C := fun u hu v hv ↦ by
    have hsub : C ⊆ {w ∈ K | w * v ∈ C} := convexHull_min
      (fun w hw ↦ ⟨hP_K hw, hPC_mul w hw v hv⟩)
      (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ⟨hKconv hw₁.1 hw₂.1 ha hb hab, by
        rw [hright_aff v (hC_K hv) w₁ hw₁.1 w₂ hw₂.1 a b ha hb hab]
        exact (convex_convexHull ℝ P) hw₁.2 hw₂.2 ha hb hab⟩)
    exact (hsub hu).2
  exact closure_mul_mem_of_subset_topologicalCentreOn hKclosed hKright hC_mul hC_tc hx hy

/-- **Subsemigroup closure of `closedConvexHullPowers`** (bilinear form): when multiplication on `E`
is `ℝ`-bilinear (`[LeftDistribClass E] [RightDistribClass E] [IsScalarTower ℝ E E]
[SMulCommClass ℝ E E]`), `closedConvexHullPowers t` is closed under multiplication for every
`t ∈ topologicalCentreOn E K`. -/
theorem mul_mem_closedConvexHullPowers [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    [LeftDistribClass E] [RightDistribClass E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K) {t : E} (ht : t ∈ topologicalCentreOn E K)
    {x y : E} (hx : x ∈ closedConvexHullPowers t) (hy : y ∈ closedConvexHullPowers t) :
    x * y ∈ closedConvexHullPowers t :=
  mul_mem_closedConvexHullPowers_of_affineOn hKclosed hKconv hKmul hKright
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [mul_add, mul_smul_comm, mul_smul_comm])
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [add_mul, smul_mul_assoc, smul_mul_assoc]) ht hx hy

/-- **Commutation with `t` on `closedConvexHullPowers t`** (general affine-on-`K` form): in a
Hausdorff space `E`, for any `t ∈ topologicalCentreOn E K`, we have `t * s = s * t` for every
`s ∈ closedConvexHullPowers t`. -/
theorem mul_comm_of_mem_closedConvexHullPowers_of_affineOn [T2Space E]
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K)
    (hleft_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      z * (a • x + b • y) = a • (z * x) + b • (z * y))
    (hright_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • x + b • y) * z = a • (x * z) + b • (y * z))
    {t : E} (ht : t ∈ topologicalCentreOn E K) {s : E} (hs : s ∈ closedConvexHullPowers t) :
    t * s = s * t := by
  let P : Set E := range fun n : ℕ ↦ (t * ·)^[n] t
  have hP_K : P ⊆ K := range_iterate_mul_subset ht.1 (hKmul t ht.1)
  have hC_comm : convexHull ℝ P ⊆ {u ∈ K | t * u = u * t} := convexHull_min
    (by rintro _ ⟨n, rfl⟩; exact ⟨hP_K ⟨n, rfl⟩, iterate_mul_comm_self t n⟩)
    (fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ⟨hKconv hu₁.1 hu₂.1 ha hb hab, by
      rw [hleft_aff t ht.1 u₁ hu₁.1 u₂ hu₂.1 a b ha hb hab,
        hright_aff t ht.1 u₁ hu₁.1 u₂ hu₂.1 a b ha hb hab, hu₁.2, hu₂.2]⟩)
  exact (commute_of_mem_closure_of_mem_topologicalCentreOn hKclosed hKright
    (convexHull_min hP_K hKconv) ht (fun u hu ↦ (hC_comm hu).2) hs).eq

/-- **Commutation with `t` on `closedConvexHullPowers t`** (bilinear form): in a Hausdorff space
`E` with `ℝ`-bilinear associative multiplication, `t * s = s * t` for every
`t ∈ topologicalCentreOn E K` and `s ∈ closedConvexHullPowers t`. -/
theorem mul_comm_of_mem_closedConvexHullPowers [T2Space E] [LeftDistribClass E]
    [RightDistribClass E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K) {t : E} (ht : t ∈ topologicalCentreOn E K)
    {s : E} (hs : s ∈ closedConvexHullPowers t) :
    t * s = s * t :=
  mul_comm_of_mem_closedConvexHullPowers_of_affineOn hKclosed hKconv hKmul hKright
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [mul_add, mul_smul_comm, mul_smul_comm])
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [add_mul, smul_mul_assoc, smul_mul_assoc]) ht hs

/-- Right-zero absorption on `closedConvexHullPowers t` (general affine-on-`K` form): if `s ∈ K`
satisfies `t * s = s`, then `u * s = s` for every `u ∈ closedConvexHullPowers t`. -/
theorem mul_eq_right_of_mem_closedConvexHullPowers_of_affineOn [T2Space E]
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K)
    (hright_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • x + b • y) * z = a • (x * z) + b • (y * z))
    {t s : E} (htK : t ∈ K) (hsK : s ∈ K) (hts : t * s = s)
    {u : E} (hu : u ∈ closedConvexHullPowers t) :
    u * s = s := by
  let P : Set E := range fun n : ℕ ↦ (t * ·)^[n] t
  have hP_fix : P ⊆ {w ∈ K | w * s = s} :=
    range_iterate_mul_subset ⟨htK, hts⟩ fun w hw ↦
      ⟨hKmul t htK w hw.1, by rw [mul_assoc, hw.2, hts]⟩
  have hC_fix : convexHull ℝ P ⊆ {w ∈ K | w * s = s} := convexHull_min hP_fix
    (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ⟨hKconv hw₁.1 hw₂.1 ha hb hab, by
      rw [hright_aff s hsK w₁ hw₁.1 w₂ hw₂.1 a b ha hb hab, hw₁.2, hw₂.2, ← add_smul, hab,
        one_smul]⟩)
  have hC_K : convexHull ℝ P ⊆ K := fun w hw ↦ (hC_fix hw).1
  have hne : (𝓝[convexHull ℝ P] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have huK : u ∈ K := closure_minimal hC_K hKclosed hu
  have h1 : Tendsto (· * s) (𝓝[convexHull ℝ P] u) (𝓝 (u * s)) :=
    (hKright s hsK u huK).mono_left (nhdsWithin_mono u hC_K)
  exact tendsto_nhds_unique' hne
    (h1.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦ (hC_fix hw).2)) tendsto_const_nhds

/-- Right-zero absorption on `closedConvexHullPowers t` (bilinear form): if `s ∈ K` satisfies
`t * s = s`, then `u * s = s` for every `u ∈ closedConvexHullPowers t`. -/
theorem mul_eq_right_of_mem_closedConvexHullPowers_of_mul_eq [T2Space E] [RightDistribClass E]
    [IsScalarTower ℝ E E] (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hKright : ∀ y ∈ K, ContinuousOn (· * y) K)
    {t s : E} (htK : t ∈ K) (hsK : s ∈ K) (hts : t * s = s)
    {u : E} (hu : u ∈ closedConvexHullPowers t) :
    u * s = s :=
  mul_eq_right_of_mem_closedConvexHullPowers_of_affineOn hKclosed hKconv hKmul hKright
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [add_mul, smul_mul_assoc, smul_mul_assoc]) htK hsK hts hu

end AddCommMonoid

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] [Semigroup E] {K : Set E}

/-- **Existence of a Markov–Kakutani idempotent fixed point in `closedConvexHullPowers t`**
(general affine-on-`K` form): for any compact convex right-topological subsemigroup `K` of a
Hausdorff locally convex real topological vector space `E` with two-sided affine multiplication on
`K`, and any `t ∈ topologicalCentreOn E K`, there exists `s₀ ∈ closedConvexHullPowers t` satisfying
`t * s₀ = s₀` and `s₀ * t = s₀`. -/
theorem exists_mul_eq_self_mem_closedConvexHullPowers_of_affineOn (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K)
    (hKright : ∀ y ∈ K, ContinuousOn (· * y) K)
    (hleft_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      z * (a • x + b • y) = a • (z * x) + b • (z * y))
    (hright_aff : ∀ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • x + b • y) * z = a • (x * z) + b • (y * z))
    {t : E} (ht : t ∈ topologicalCentreOn E K) :
    ∃ s₀ ∈ closedConvexHullPowers t, t * s₀ = s₀ ∧ s₀ * t = s₀ := by
  have hsub : closedConvexHullPowers t ⊆ K :=
    closedConvexHullPowers_subset hKcomp.isClosed hKconv hKmul ht.1
  have hmaps : MapsTo (t * ·) (closedConvexHullPowers t) (closedConvexHullPowers t) := fun x hx ↦
    mul_mem_closedConvexHullPowers_of_affineOn hKcomp.isClosed hKconv hKmul hKright hleft_aff
      hright_aff ht (self_mem_closedConvexHullPowers t) hx
  obtain ⟨s₀, hs₀, hts₀⟩ := exists_fixedPoint_of_continuousOn_affine
    (nonempty_closedConvexHullPowers t) (isCompact_closedConvexHullPowers hKcomp hKconv hKmul ht.1)
    (convex_closedConvexHullPowers t) hmaps (ht.2.mono hsub)
    (fun x hx y hy a b ha hb hab ↦ hleft_aff t ht.1 x (hsub hx) y (hsub hy) a b ha hb hab)
  have hcomm : t * s₀ = s₀ * t :=
    mul_comm_of_mem_closedConvexHullPowers_of_affineOn hKcomp.isClosed hKconv hKmul hKright
      hleft_aff hright_aff ht hs₀
  exact ⟨s₀, hs₀, hts₀, hcomm.symm.trans hts₀⟩

/-- **Existence of a Markov–Kakutani idempotent fixed point in `closedConvexHullPowers t`**
(bilinear form): in a Hausdorff locally convex real topological vector space `E` carrying an
associative `ℝ`-bilinear multiplication preserving a compact convex right-topological subset
`K ⊆ E`, every `t ∈ topologicalCentreOn E K` admits `s₀ ∈ closedConvexHullPowers t` satisfying
`t * s₀ = s₀` and `s₀ * t = s₀`. -/
theorem exists_mul_eq_self_mem_closedConvexHullPowers [LeftDistribClass E] [RightDistribClass E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hKmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hKright : ∀ y ∈ K, ContinuousOn (· * y) K)
    {t : E} (ht : t ∈ topologicalCentreOn E K) :
    ∃ s₀ ∈ closedConvexHullPowers t, t * s₀ = s₀ ∧ s₀ * t = s₀ :=
  exists_mul_eq_self_mem_closedConvexHullPowers_of_affineOn hKcomp hKconv hKmul hKright
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [mul_add, mul_smul_comm, mul_smul_comm])
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [add_mul, smul_mul_assoc, smul_mul_assoc]) ht

end LocallyConvex

end PowerHullSemigroup

/-! ### Transformation monoid `Function.End X` and `[Nontrivial]` separating witnesses -/

/-- Non-vacuity witness: `Multiplicative ℝ` (which is `[Nontrivial]`) with the Euclidean topology
is a right topological semigroup whose topological centre is all of `Multiplicative ℝ`. -/
theorem isRightTopologicalSemigroup_multiplicative_real :
    IsRightTopologicalSemigroup (Multiplicative ℝ) :=
  inferInstance

/-- On the nontrivial topological group `Multiplicative ℝ`, the topological centre equals `⊤`. -/
theorem topologicalCentre_multiplicative_real :
    topologicalCentre (Multiplicative ℝ) = ⊤ :=
  topologicalCentre_eq_top_of_separatelyContinuousMul

namespace Function.End

/-- The product (pointwise convergence) topology on the endomorphism monoid `Function.End X` of a
topological space `X`. -/
instance instTopologicalSpace {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (Function.End X) :=
  Pi.topologicalSpace

/-- Canonical homeomorphism between `Function.End X` with pointwise convergence and `X → X`. -/
def homeomorphPi (X : Type*) [TopologicalSpace X] : Function.End X ≃ₜ (X → X) :=
  Homeomorph.refl (X → X)

@[simp, grind =]
theorem homeomorphPi_apply {X : Type*} [TopologicalSpace X] (f : Function.End X) (x : X) :
    homeomorphPi X f x = f x := by rfl

@[simp, grind =]
theorem homeomorphPi_symm_apply {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) :
    (homeomorphPi X).symm f x = f x := by rfl

/-- `Function.End X` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2Space {X : Type*} [TopologicalSpace X] [T2Space X] : T2Space (Function.End X) :=
  Pi.t2Space

/-- `Function.End X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial {X : Type*} [Nontrivial X] : Nontrivial (Function.End X) :=
  Function.nontrivial

/-- Endowed with composition `f * g = f ∘ g` and the topology of pointwise convergence,
`Function.End X` is a right topological semigroup for every topological space `X`. -/
instance instIsRightTopologicalSemigroup {X : Type*} [TopologicalSpace X] :
    IsRightTopologicalSemigroup (Function.End X) where
  continuous_mul_right g :=
    (homeomorphPi X).isInducing.continuous_iff.2 <|
      continuous_pi fun x ↦ (continuous_apply (g x)).comp (homeomorphPi X).continuous

/-- For any topological space `X`, an endomorphism `f : Function.End X` belongs to the topological
centre `topologicalCentre (Function.End X)` if and only if `f : X → X` is continuous. -/
@[grind =]
theorem mem_topologicalCentre_iff {X : Type*} [TopologicalSpace X] {f : Function.End X} :
    f ∈ topologicalCentre (Function.End X) ↔ Continuous (fun x : X ↦ f x) := by
  rw [_root_.mem_topologicalCentre_iff]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact continuous_def.2 fun _ _ ↦ by convert isOpen_empty; ext x; exact (hX.false x).elim
    · let c : X → Function.End X := fun y ↦ (homeomorphPi X).symm fun _ ↦ y
      have hc : Continuous c :=
        (homeomorphPi X).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
      have hev : Continuous (fun g : Function.End X ↦ g x₀) :=
        (continuous_apply x₀).comp (homeomorphPi X).continuous
      exact hev.comp (hf.comp hc)
  · exact (homeomorphPi X).isInducing.continuous_iff.2 <|
      continuous_pi fun x ↦ hf.comp ((continuous_apply x).comp (homeomorphPi X).continuous)

/-- The Heaviside step endomorphism `x ↦ if 0 ≤ x then 1 else 0` on `ℝ`. -/
noncomputable def realHeaviside : Function.End ℝ := fun x ↦ if 0 ≤ x then 1 else 0

/-- Definitional formula for `Function.End.realHeaviside`. -/
theorem realHeaviside_def :
    (fun x : ℝ ↦ realHeaviside x) = fun x ↦ if 0 ≤ x then 1 else 0 := by rfl

@[simp, grind =]
theorem realHeaviside_apply (x : ℝ) : realHeaviside x = if 0 ≤ x then 1 else 0 := by rfl

/-- `Function.End.realHeaviside` is discontinuous at `0`, hence not continuous on `ℝ`. -/
theorem not_continuous_realHeaviside : ¬ Continuous (fun x : ℝ ↦ realHeaviside x) := by
  intro hcont
  have hopen : IsOpen ((fun x : ℝ ↦ realHeaviside x) ⁻¹' Ioi (1 / 2 : ℝ)) :=
    isOpen_Ioi.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun x : ℝ ↦ realHeaviside x) ⁻¹' Ioi (1 / 2 : ℝ) := by
    simp only [mem_preimage, mem_Ioi, realHeaviside_apply]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hneg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hmem := hball hneg
  simp only [mem_preimage, mem_Ioi, realHeaviside_apply] at hmem
  split_ifs at hmem <;> linarith

/-- Non-tautology witness: on the nontrivial right topological semigroup `Function.End ℝ`, the
Heaviside step endomorphism does not belong to `topologicalCentre (Function.End ℝ)`. -/
theorem realHeaviside_notMem_topologicalCentre :
    realHeaviside ∉ topologicalCentre (Function.End ℝ) :=
  mt mem_topologicalCentre_iff.1 not_continuous_realHeaviside

/-- On `Function.End ℝ`, the topological centre is a proper subsemigroup (`< ⊤`). -/
theorem topologicalCentre_real_lt_top : topologicalCentre (Function.End ℝ) < ⊤ :=
  lt_top_iff_ne_top.2 fun h ↦ realHeaviside_notMem_topologicalCentre (h ▸ Subsemigroup.mem_top _)

/-- Multiplication on `Function.End ℝ` is not separately continuous. -/
theorem not_separatelyContinuousMul_real : ¬ SeparatelyContinuousMul (Function.End ℝ) :=
  mt separatelyContinuousMul_iff_topologicalCentre_eq_top.1 topologicalCentre_real_lt_top.ne

/-- Multiplication on `Function.End ℝ` is not jointly continuous. -/
theorem not_continuousMul_real : ¬ ContinuousMul (Function.End ℝ) := fun h ↦ by
  let _ := h; exact not_separatelyContinuousMul_real inferInstance

/-- Non-tautology witness for `IsRightTopologicalSemigroup`: the opposite monoid
`(Function.End ℝ)ᵐᵒᵖ` with the pointwise convergence topology is a nontrivial Hausdorff monoid
that is *not* a right topological semigroup. -/
theorem not_isRightTopologicalSemigroup_mulOpposite_real :
    ¬ IsRightTopologicalSemigroup (Function.End ℝ)ᵐᵒᵖ := fun h ↦
  realHeaviside_notMem_topologicalCentre <| _root_.mem_topologicalCentre_iff.2 <|
    MulOpposite.continuous_unop.comp
      ((h.continuous_mul_right (MulOpposite.op realHeaviside)).comp MulOpposite.continuous_op)

end Function.End

end
