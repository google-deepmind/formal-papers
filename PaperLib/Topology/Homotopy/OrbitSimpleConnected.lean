module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.ConstMulAction

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-!
# Group-Orbit Open Covers, Affine Braid Groups, and Simple Connectedness

Reusable Seifert--van Kampen criteria for simple connectedness from structured open covers,
free-group and affine-braid-group orbit covers, and Bridgeland stability chambers:

1. **Seifert--van Kampen open-cover criteria**: `simplyConnectedSpace_union_of_isOpen`,
   `simplyConnectedSpace_of_directed_iUnion_isOpen`, `simplyConnectedSpace_of_star_isOpen`, and
   `simplyConnectedSpace_of_attach_disjoint_isOpen`.
2. **Free-group / Bass--Serre orbit covers**: `FreeGroup.syllableLength`, `FreeGroup.lastGen?`,
   `FreeGroup.existsUnique_mul_of_zpow_of_ne_one`, `simplyConnectedSpace_of_freeGroup_orbit_cover`.
3. **Contractible Bridgeland chamber space**: `bridgelandChamberSpace`, `chamberLt`, `chamberGt`,
   `chamberEq`, convexity/contractibility/simple-connectedness, and `bridgelandChamberSwap`.
4. **Affine braid groups $B_{N+1}$ and $B_2 \simeq F_2 \rtimes \mathbb{Z}/2\mathbb{Z}$**:
   `AffineBraidGroup N` ($r^{N+1} = 1$), `affineBraidGroupTwoEquiv`,
   `affineBraidGroupTwo_braid_ne`, `affineBraidGroupTwo_r_ne_one`,
   `simplyConnectedSpace_of_affineBraidGroupTwo_orbit_cover`.
5. **Authentic witnesses**: explicit chamber points, `FreeGroup Unit`-orbit covers of `ℝ` and
   `combPlane`, and the slit-plane disconnected-overlap sharpness counterexample.

## Main declarations

* `simplyConnectedSpace_union_of_isOpen`, `simplyConnectedSpace_of_directed_iUnion_isOpen`,
  `simplyConnectedSpace_iUnion_of_directed_isOpen`, `simplyConnectedSpace_of_star_isOpen`,
  `simplyConnectedSpace_of_attach_disjoint_isOpen`
* `FreeGroup.syllableLength`, `FreeGroup.lastGen?`,
  `FreeGroup.existsUnique_mul_of_zpow_of_ne_one`, `simplyConnectedSpace_of_freeGroup_orbit_cover`
* `bridgelandChamberSpace`, `chamberLt`, `chamberGt`, `chamberEq`, `bridgelandChamberSwap`,
  `bridgelandChamberSpaceSwap`
* `AffineBraidGroup`, `AffineBraidGroup.r`, `AffineBraidGroup.gen`, `AffineBraidGroup.lift`,
  `affineBraidGroupTwoEquiv`, `affineBraidGroupTwoFreeIncl`, `affineBraidGroupTwo_braid_ne`,
  `affineBraidGroupTwo_r_ne_one`, `simplyConnectedSpace_of_affineBraidGroupTwo_orbit_cover`
* `simplyConnectedSpace_real_of_freeGroup_orbit_cover`, `combPlane`,
  `simplyConnectedSpace_combPlane`, `slitRightComplex`, `slitLeftComplex`,
  `not_isPathConnected_slitRight_inter_slitLeft`,
  `not_simplyConnectedSpace_slitRight_union_slitLeft`
-/

@[expose] public section

open Set Topology
open scoped Pointwise unitInterval

/-! ### 1. Seifert--van Kampen Building Blocks for Simple Connectedness -/

private theorem exists_upper_bound_finset {X ι : Type*} [Nonempty ι] {U : ι → Set X}
    (hdir : Directed (· ⊆ ·) U) (F : Finset ι) : ∃ k : ι, ∀ i ∈ F, U i ⊆ U k := by
  classical
  induction F using Finset.induction_on with
  | empty => exact let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun _ h ↦ by cases h⟩
  | @insert a s _ ih =>
    obtain ⟨k₁, hk₁⟩ := ih; obtain ⟨k, hka, hkk₁⟩ := hdir a k₁
    exact ⟨k, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hka)
      (fun his ↦ (hk₁ i his).trans hkk₁)⟩

section SeifertVanKampen

variable {X : Type*} [TopologicalSpace X]

private noncomputable def homeomorphPreimageVal {U S : Set X} (hUS : U ⊆ S) :
    ↥((Subtype.val : S → X) ⁻¹' U) ≃ₜ U :=
  Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange fun x hx ↦ ⟨⟨x, hUS hx⟩, rfl⟩

private theorem isPathConnected_of_sc {U : Set X} (h : SimplyConnectedSpace U) :
    IsPathConnected U :=
  IsSimplyConnected.isPathConnected h

/-- **Binary open-union Seifert--van Kampen criterion for simple connectedness.**
The union of two open simply connected subsets with path-connected intersection is simply
connected. -/
theorem simplyConnectedSpace_union_of_isOpen {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUsc : SimplyConnectedSpace U) (hVsc : SimplyConnectedSpace V)
    (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace ↥(U ∪ V) := by
  let U' : Set ↥(U ∪ V) := Subtype.val ⁻¹' U
  let V' : Set ↥(U ∪ V) := Subtype.val ⁻¹' V
  have _ : SimplyConnectedSpace U' :=
    (homeomorphPreimageVal (subset_union_left (s := U) (t := V))).toHomotopyEquiv
      |>.simplyConnectedSpace
  have _ : SimplyConnectedSpace V' :=
    (homeomorphPreimageVal (subset_union_right (s := U) (t := V))).toHomotopyEquiv
      |>.simplyConnectedSpace
  have hcover : interior U' ∪ interior V' = univ := by
    rw [(hU.preimage continuous_subtypeVal).interior_eq,
      (hV.preimage continuous_subtypeVal).interior_eq]
    exact eq_univ_of_forall fun z ↦ z.property
  exact TauCeti.simplyConnectedSpace_of_interior_union hcover
    (hUV.preimage_coe (inter_subset_left.trans subset_union_left))

/-- **Directed open-union criterion for simple connectedness.**
A topological space covered by a nonempty directed family of open simply connected subsets is
simply connected. -/
theorem simplyConnectedSpace_of_directed_iUnion_isOpen {ι : Type*} [Nonempty ι] {U : ι → Set X}
    (hdir : Directed (· ⊆ ·) U) (hopen : ∀ i, IsOpen (U i))
    (hsc : ∀ i, SimplyConnectedSpace (U i)) (hcover : ⋃ i, U i = univ) :
    SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨?_, fun x γ ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨x₀, _⟩ := (isPathConnected_of_sc (hsc i₀)).nonempty
    refine ⟨⟨x₀⟩, fun x y ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover ▸ mem_univ y)
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ((isPathConnected_of_sc (hsc k)).joinedIn x (hik hi) y (hjk hj)).joined
  · obtain ⟨F, hF⟩ := (isCompact_range γ.continuous).elim_finite_subcover U hopen
      (hcover ▸ subset_univ _)
    obtain ⟨k, hk⟩ := exists_upper_bound_finset hdir F
    have hγk : ∀ t : I, γ t ∈ U k := fun t ↦
      let ⟨i, hiF, hti⟩ := mem_iUnion₂.mp (hF ⟨t, rfl⟩); hk i hiF hti
    let xk : U k := ⟨x, γ.source ▸ hγk 0⟩
    let γk : Path xk xk :=
      { toFun := fun t ↦ ⟨γ t, hγk t⟩, continuous_toFun := γ.continuous.subtype_mk hγk,
        source' := Subtype.ext γ.source, target' := Subtype.ext γ.target }
    obtain ⟨H⟩ := (simply_connected_iff_loops_nullhomotopic.mp (hsc k)).2 xk γk
    exact ⟨(H.map (ContinuousMap.subtypeVal (U k))).cast (by ext; rfl) (by ext; rfl)⟩

/-- Subspace version of `simplyConnectedSpace_of_directed_iUnion_isOpen`: the union of a nonempty
directed family of open simply connected subsets is simply connected. -/
theorem simplyConnectedSpace_iUnion_of_directed_isOpen {ι : Type*} [Nonempty ι] {U : ι → Set X}
    (hdir : Directed (· ⊆ ·) U) (hopen : ∀ i, IsOpen (U i))
    (hsc : ∀ i, SimplyConnectedSpace (U i)) : SimplyConnectedSpace ↥(⋃ i, U i) := by
  let V : ι → Set ↥(⋃ i, U i) := fun i ↦ Subtype.val ⁻¹' U i
  have hVdir : Directed (· ⊆ ·) V := fun i j ↦
    let ⟨k, hik, hjk⟩ := hdir i j; ⟨k, preimage_mono hik, preimage_mono hjk⟩
  have hVsc : ∀ i, SimplyConnectedSpace (V i) := fun i ↦
    have := hsc i; (homeomorphPreimageVal (subset_iUnion U i)).toHomotopyEquiv.simplyConnectedSpace
  exact simplyConnectedSpace_of_directed_iUnion_isOpen hVdir
    (fun i ↦ (hopen i).preimage continuous_subtypeVal) hVsc
    (by ext y; simpa [V] using mem_iUnion.mp y.property)

/-- **Star open-cover Seifert--van Kampen criterion for simple connectedness.**
If a nonempty family of open simply connected subsets shares a common basepoint `x₀` and has
path-connected pairwise intersections (in particular, whenever all triple intersections
`U i ∩ U j ∩ U k` are path-connected), then their union is simply connected. -/
theorem simplyConnectedSpace_of_star_isOpen {ι : Type*} [Nonempty ι] {U : ι → Set X} {x₀ : X}
    (hx₀ : ∀ i, x₀ ∈ U i) (hopen : ∀ i, IsOpen (U i)) (hsc : ∀ i, SimplyConnectedSpace (U i))
    (hinter : ∀ i j, IsPathConnected (U i ∩ U j)) : SimplyConnectedSpace ↥(⋃ i, U i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let y₀ : ↥(⋃ i, U i) := ⟨x₀, mem_iUnion.mpr ⟨i₀, hx₀ i₀⟩⟩
  let V : ι → Set ↥(⋃ i, U i) := fun i ↦ Subtype.val ⁻¹' U i
  have hVopen : ∀ i, IsOpen (V i) := fun i ↦ (hopen i).preimage continuous_subtypeVal
  have hVcover : ∀ y : ↥(⋃ i, U i), ∃ i, V i ∈ 𝓝 y := fun y ↦
    let ⟨i, hi⟩ := mem_iUnion.mp y.property; ⟨i, (hVopen i).mem_nhds hi⟩
  have hy₀ : ∀ i, y₀ ∈ V i := hx₀
  have hVsc : ∀ i, SimplyConnectedSpace (V i) := fun i ↦
    have := hsc i; (homeomorphPreimageVal (subset_iUnion U i)).toHomotopyEquiv.simplyConnectedSpace
  have hVinter : ∀ i j, IsPathConnected (V i ∩ V j) := fun i j ↦
    (hinter i j).preimage_coe (inter_subset_left.trans (subset_iUnion U i))
  have _ : PathConnectedSpace ↥(⋃ i, U i) := ⟨⟨y₀⟩, fun y z ↦ by
    obtain ⟨iy, hiy⟩ := mem_iUnion.mp y.property; obtain ⟨iz, hiz⟩ := mem_iUnion.mp z.property
    exact (((isPathConnected_of_sc (hVsc iy)).joinedIn y hiy y₀ (hy₀ iy)).joined).trans
      (((isPathConnected_of_sc (hVsc iz)).joinedIn y₀ (hy₀ iz) z hiz).joined)⟩
  have hsurj := TauCeti.vanKampenWideLift_surjective hVcover hy₀ hVinter
  have htriv : TauCeti.vanKampenWideLift V y₀ hy₀ = 1 := by
    apply Monoid.CoprodI.ext_hom; intro i; ext g; have := hVsc i; simp [Subsingleton.elim g 1]
  have _ : Subsingleton (FundamentalGroup ↥(⋃ i, U i) y₀) := ⟨fun a b ↦ by
    obtain ⟨a', rfl⟩ := hsurj a; obtain ⟨b', rfl⟩ := hsurj b; simp [htriv]⟩
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup y₀

/-- **Disjoint-exterior attachment criterion for simple connectedness.**
Attaching an arbitrary family of open simply connected subsets `W i` to an open simply connected
base `U`, where each `W i ∩ U` is path-connected and the exteriors `W i \ U` are pairwise
disjoint, produces a simply connected open union `U ∪ ⋃ i, W i`. -/
theorem simplyConnectedSpace_of_attach_disjoint_isOpen {ι : Type*} {U : Set X} {W : ι → Set X}
    (hUopen : IsOpen U) (hUsc : SimplyConnectedSpace U)
    (hWopen : ∀ i, IsOpen (W i)) (hWsc : ∀ i, SimplyConnectedSpace (W i))
    (hinter : ∀ i, IsPathConnected (W i ∩ U))
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i \ U) (W j \ U)) :
    SimplyConnectedSpace ↥(U ∪ ⋃ i, W i) := by
  classical
  let S : Finset ι → Set X := fun F ↦ U ∪ ⋃ i ∈ F, W i
  have hSopen : ∀ F : Finset ι, IsOpen (S F) := fun F ↦
    hUopen.union (isOpen_biUnion fun i _ ↦ hWopen i)
  have hSsc : ∀ F : Finset ι, SimplyConnectedSpace (S F) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => exact (by simp [S] : S ∅ = U) ▸ hUsc
    | @insert a F ha ih =>
      have hSins : S (insert a F) = S F ∪ W a := by
        ext x; simp only [S, Finset.mem_insert, mem_union, mem_iUnion]
        exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨i, hi, hxi⟩ ↦
            hi.elim (fun e ↦ Or.inr (e ▸ hxi)) (fun hiF ↦ Or.inl (Or.inr ⟨i, hiF, hxi⟩)),
          fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ⟨i, hiF, hxi⟩ ↦
            Or.inr ⟨i, Or.inr hiF, hxi⟩) (fun hxa ↦ Or.inr ⟨a, Or.inl rfl, hxa⟩)⟩
      have hSFinter : S F ∩ W a = W a ∩ U := by
        ext x; simp only [S, mem_inter_iff, mem_union, mem_iUnion]
        refine ⟨?_, fun ⟨hxa, hxU⟩ ↦ ⟨Or.inl hxU, hxa⟩⟩
        rintro ⟨hxU | ⟨j, hjF, hxj⟩, hxa⟩
        · exact ⟨hxa, hxU⟩
        · exact if hxU : x ∈ U then ⟨hxa, hxU⟩ else False.elim <|
            (Set.disjoint_left.mp (hdisj j a (fun h ↦ ha (h ▸ hjF))) ⟨hxj, hxU⟩) ⟨hxa, hxU⟩
      exact hSins ▸ simplyConnectedSpace_union_of_isOpen (hSopen F) (hWopen a) ih (hWsc a)
        (hSFinter ▸ hinter a)
  have hSdir : Directed (· ⊆ ·) S := fun F₁ F₂ ↦
    ⟨F₁ ∪ F₂,
      union_subset_union_right U (biUnion_subset_biUnion_left Finset.subset_union_left),
      union_subset_union_right U (biUnion_subset_biUnion_left Finset.subset_union_right)⟩
  have hSunion : ⋃ F : Finset ι, S F = U ∪ ⋃ i, W i := by
    ext x; simp only [S, mem_iUnion, mem_union]
    exact ⟨fun ⟨_, h⟩ ↦ h.imp id fun ⟨i, _, hxi⟩ ↦ ⟨i, hxi⟩,
      fun h ↦ h.elim (fun hxU ↦ ⟨∅, Or.inl hxU⟩)
        (fun ⟨i, hxi⟩ ↦ ⟨{i}, Or.inr ⟨i, Finset.mem_singleton_self i, hxi⟩⟩)⟩
  exact hSunion ▸ simplyConnectedSpace_iUnion_of_directed_isOpen hSdir hSopen hSsc

end SeifertVanKampen

/-! ### 2. Syllable Length in Free Groups and Bass--Serre Orbit Covers -/

namespace FreeGroup

/-- Number of maximal constant runs in a list over a type with decidable equality. -/
def listRunCount {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => (if a = b then 0 else 1) + listRunCount (b :: l)

private theorem listRunCount_eq_zero_iff {α : Type*} [DecidableEq α] (l : List α) :
    listRunCount l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [listRunCount]
  | cons a t =>
    induction t generalizing a with
    | nil => simp [listRunCount]
    | cons b l ih =>
      simp only [listRunCount, Nat.add_eq_zero_iff, reduceCtorEq, iff_false, not_and]
      exact fun _ ↦ (ih b).not.mpr (List.cons_ne_nil b l)

private theorem listRunCount_replicate {α : Type*} [DecidableEq α] (n : ℕ) (a : α) :
    listRunCount (List.replicate n a) = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp [listRunCount]
  | succ n ih =>
    cases n with
    | zero => simp [listRunCount]
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ, listRunCount]
      simp only [↓reduceIte, zero_add]; rw [List.replicate_succ] at ih; exact ih.trans (by simp)

private theorem listRunCount_append_of_getLast?_ne_head? {α : Type*} [DecidableEq α]
    (l₁ l₂ : List α) (h : ∀ a, l₁.getLast? = some a → l₂.head? ≠ some a) :
    listRunCount (l₁ ++ l₂) = listRunCount l₁ + listRunCount l₂ := by
  induction l₁ with
  | nil => simp [listRunCount]
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp [listRunCount]
      | cons c r => simp [listRunCount, show a ≠ c from fun h' ↦ h a rfl (by simp [h'])]
    | cons b t' =>
      change listRunCount (a :: b :: (t' ++ l₂)) = listRunCount (a :: b :: t') + listRunCount l₂
      rw [listRunCount, listRunCount, ← List.cons_append,
        ih fun x hx ↦ h x (by simpa using hx), Nat.add_assoc]

private theorem listRunCount_reverse {α : Type*} [DecidableEq α] (l : List α) :
    listRunCount l.reverse = listRunCount l := by
  have haux : ∀ (r : List α) (x y : α),
      listRunCount (r ++ [x, y]) = listRunCount (r ++ [x]) + if x = y then 0 else 1 := by
    intro r x y; induction r with
    | nil => simp [listRunCount, Nat.add_comm]
    | cons u v ihv =>
      cases v with
      | nil => simp only [List.cons_append, List.nil_append, listRunCount]; omega
      | cons w v' => simp only [List.cons_append, listRunCount] at ihv ⊢; omega
  induction l with
  | nil => simp [listRunCount]
  | cons a t ih =>
    cases t with
    | nil => simp [listRunCount]
    | cons b l' =>
      rw [List.reverse_cons, listRunCount, List.reverse_cons, List.append_assoc,
        List.singleton_append, haux, ← List.reverse_cons, ih]
      by_cases hab : a = b <;> simp [hab, Ne.symm, Nat.add_comm]

section SyllableLength

variable {α : Type*}

/-- The **syllable length** of a reduced word in `FreeGroup α`, equal to the number of maximal
constant-generator runs in `toWord w`. -/
noncomputable def syllableLength (w : FreeGroup α) : ℕ :=
  let _ := Classical.decEq α; listRunCount ((toWord w).map Prod.fst)

/-- The trailing generator letter of a reduced word in `FreeGroup α`, or `none` if `w = 1`. -/
noncomputable def lastGen? (w : FreeGroup α) : Option α :=
  let _ := Classical.decEq α; (toWord w).getLast?.map Prod.fst

theorem syllableLength_eq_listRunCount [DecidableEq α] (w : FreeGroup α) :
    w.syllableLength = listRunCount ((toWord w).map Prod.fst) := by
  simp only [syllableLength]; congr!

theorem lastGen?_eq_getLast? [DecidableEq α] (w : FreeGroup α) :
    w.lastGen? = (toWord w).getLast?.map Prod.fst := by
  simp only [lastGen?]; congr!

@[simp, grind =] theorem syllableLength_one : (1 : FreeGroup α).syllableLength = 0 := by
  classical rw [syllableLength_eq_listRunCount]; simp [listRunCount]

@[simp, grind =] theorem syllableLength_eq_zero_iff {w : FreeGroup α} :
    w.syllableLength = 0 ↔ w = 1 := by
  classical rw [syllableLength_eq_listRunCount, listRunCount_eq_zero_iff, List.map_eq_nil_iff,
    toWord_eq_nil_iff]

@[simp, grind =] theorem syllableLength_of (a : α) : (FreeGroup.of a).syllableLength = 1 := by
  classical rw [syllableLength_eq_listRunCount]; simp [listRunCount]

@[simp, grind =] theorem syllableLength_of_zpow (a : α) (m : ℤ) :
    (FreeGroup.of a ^ m).syllableLength = if m = 0 then 0 else 1 := by
  classical
  rw [syllableLength_eq_listRunCount, toWord_of_zpow, List.map_replicate, listRunCount_replicate]
  by_cases hm : m = 0 <;> simp [hm]

@[simp, grind =] theorem syllableLength_inv (w : FreeGroup α) :
    w⁻¹.syllableLength = w.syllableLength := by
  classical
  rw [syllableLength_eq_listRunCount, syllableLength_eq_listRunCount, toWord_inv]
  rw [show (invRev (toWord w)).map Prod.fst = ((toWord w).map Prod.fst).reverse by
    simp [invRev, List.map_reverse, Function.comp_def], listRunCount_reverse]

@[simp, grind =] theorem lastGen?_one : (1 : FreeGroup α).lastGen? = none := by
  classical rw [lastGen?_eq_getLast?]; simp

@[simp, grind =] theorem lastGen?_of (a : α) : (FreeGroup.of a).lastGen? = some a := by
  classical rw [lastGen?_eq_getLast?]; simp

@[simp, grind =] theorem lastGen?_of_zpow (a : α) (m : ℤ) :
    (FreeGroup.of a ^ m).lastGen? = if m = 0 then none else some a := by
  classical
  rw [lastGen?_eq_getLast?, toWord_of_zpow]
  by_cases hm : m = 0
  · simp [hm]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hm)
    simp [hm, hk, List.getLast?_replicate]

/-- Appending a nonzero power of a generator different from `u.lastGen?` causes no cancellation in
`toWord`. -/
theorem toWord_mul_of_zpow [DecidableEq α] {u : FreeGroup α} {a : α} {m : ℤ}
    (hm : m ≠ 0) (hu : u.lastGen? ≠ some a) :
    toWord (u * FreeGroup.of a ^ m) = toWord u ++ toWord (FreeGroup.of a ^ m) := by
  rw [toWord_mul]
  refine IsReduced.reduce_eq (List.isChain_append.mpr ⟨isReduced_toWord, isReduced_toWord, ?_⟩)
  intro p hp q hq heq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hm)
  rw [Option.mem_def, toWord_of_zpow, hk, List.replicate_succ, List.head?_cons,
    Option.some.injEq] at hq
  subst hq
  exact False.elim (hu (by rw [lastGen?_eq_getLast?, Option.mem_def.mp hp]; simp [heq]))

/-- Appending a nonzero power of a generator different from `u.lastGen?` increases syllable length
by `1`. -/
@[simp, grind =]
theorem syllableLength_mul_of_zpow {u : FreeGroup α} {a : α} {m : ℤ}
    (hm : m ≠ 0) (hu : u.lastGen? ≠ some a) :
    (u * FreeGroup.of a ^ m).syllableLength = u.syllableLength + 1 := by
  classical
  rw [syllableLength_eq_listRunCount, toWord_mul_of_zpow hm hu, List.map_append,
    listRunCount_append_of_getLast?_ne_head?]
  · rw [← syllableLength_eq_listRunCount, ← syllableLength_eq_listRunCount,
      syllableLength_of_zpow]; simp [hm]
  · intro x hx
    rw [List.getLast?_map] at hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hm)
    rw [toWord_of_zpow, List.map_replicate, hk, List.replicate_succ, List.head?_cons]
    intro heq; cases Option.some.inj heq
    exact hu (by rw [lastGen?_eq_getLast?]; exact hx)

/-- Appending a nonzero power of a generator different from `u.lastGen?` sets `lastGen?` to
`some a`. -/
@[simp, grind =]
theorem lastGen?_mul_of_zpow {u : FreeGroup α} {a : α} {m : ℤ}
    (hm : m ≠ 0) (hu : u.lastGen? ≠ some a) :
    (u * FreeGroup.of a ^ m).lastGen? = some a := by
  classical
  rw [lastGen?_eq_getLast?, toWord_mul_of_zpow hm hu, List.getLast?_append_of_ne_nil]
  · rw [← lastGen?_eq_getLast?, lastGen?_of_zpow]; simp [hm]
  · rw [toWord_of_zpow, ne_eq, List.replicate_eq_nil_iff]; exact Int.natAbs_ne_zero.mpr hm

private theorem split_reduced_last_run :
    ∀ L : List (α × Bool), IsReduced L → L ≠ [] →
      ∃ (L' : List (α × Bool)) (a : α) (b : Bool) (n : ℕ),
        0 < n ∧ IsReduced L' ∧ L'.getLast?.map Prod.fst ≠ some a ∧
        L = L' ++ List.replicate n (a, b) := by
  intro L; induction L using List.reverseRecOn with
  | nil => intro _ h; exact absurd rfl h
  | append_singleton L p ih =>
    intro hred _; rcases p with ⟨a, b⟩
    have hLred : IsReduced L := (List.isChain_append.mp hred).1
    by_cases hLnil : L = []
    · subst hLnil; exact ⟨[], a, b, 1, Nat.one_pos, by simp [IsReduced], by simp, rfl⟩
    · obtain ⟨L', a', b', n, hn, hL'red, hL'last, hLeq⟩ := ih hLred hLnil
      have hlast : L.getLast? = some (a', b') := by
        rw [hLeq, List.getLast?_append_of_ne_nil _ (by simp [Nat.ne_of_gt hn]),
          List.getLast?_replicate]; simp [Nat.ne_of_gt hn]
      by_cases ha : a' = a
      · subst ha
        have hbb : b' = b := (List.isChain_append.mp hred).2.2 (a', b') hlast (a', b) rfl rfl
        subst hbb
        exact ⟨L', a', b', n + 1, Nat.succ_pos n, hL'red, hL'last,
          by rw [hLeq, List.append_assoc, List.replicate_succ']⟩
      · exact ⟨L, a, b, 1, Nat.one_pos, hLred, by rw [hlast]; simp [ha], by simp⟩

private theorem replicate_tail_contradiction [DecidableEq α] {u₁ u₂ : FreeGroup α} {a : α}
    {n₁ n₂ : ℕ} {b : Bool} (hlt : n₁ < n₂) (hu₁ : u₁.lastGen? ≠ some a)
    (heq : toWord u₁ ++ List.replicate n₁ (a, b) = toWord u₂ ++ List.replicate n₂ (a, b)) :
    False := by
  have hsub : n₂ = (n₂ - n₁) + n₁ := (Nat.sub_add_cancel hlt.le).symm
  rw [hsub, List.replicate_add, ← List.append_assoc] at heq
  have hu₁eq := List.append_cancel_right heq
  have hdiff : n₂ - n₁ ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  exact hu₁ (by
    rw [lastGen?_eq_getLast?, hu₁eq, List.getLast?_append_of_ne_nil _ (by simp [hdiff]),
      List.getLast?_replicate]; simp [hdiff])

/-- **Unique last-syllable decomposition in a free group.**
Every nontrivial element `w ≠ 1` of `FreeGroup α` factors uniquely as `w = u * of a ^ m` with
`m ≠ 0` and `u.lastGen? ≠ some a`. -/
theorem existsUnique_mul_of_zpow_of_ne_one {w : FreeGroup α} (hw : w ≠ 1) :
    ∃! t : FreeGroup α × α × ℤ,
      t.2.2 ≠ 0 ∧ t.1.lastGen? ≠ some t.2.1 ∧ w = t.1 * FreeGroup.of t.2.1 ^ t.2.2 := by
  classical
  obtain ⟨L', a, b, n, hn, hL'red, hL'last, hweq⟩ :=
    split_reduced_last_run (toWord w) isReduced_toWord (mt toWord_eq_nil_iff.mp hw)
  let u : FreeGroup α := FreeGroup.mk L'
  have huWord : toWord u = L' := by simp [u, IsReduced.reduce_eq hL'red]
  have huLast : u.lastGen? ≠ some a := by rwa [lastGen?_eq_getLast?, huWord]
  let m : ℤ := if b then (n : ℤ) else -(n : ℤ)
  have hm : m ≠ 0 := by cases b <;> simp [m, Nat.ne_of_gt hn]
  have hmWord : toWord (FreeGroup.of a ^ m) = List.replicate n (a, b) := by
    rw [toWord_of_zpow]; cases b
    · change List.replicate (-(n : ℤ)).natAbs (a, decide (0 ≤ (-(n : ℤ)))) = _
      rw [Int.natAbs_neg, Int.natAbs_natCast, decide_eq_false (by omega)]
    · change List.replicate (n : ℤ).natAbs (a, decide (0 ≤ (n : ℤ))) = _
      rw [Int.natAbs_natCast, decide_eq_true (by omega)]
  have hfac : w = u * FreeGroup.of a ^ m :=
    toWord_injective (by rw [toWord_mul_of_zpow hm huLast, huWord, hmWord, hweq])
  refine ⟨(u, a, m), ⟨hm, huLast, hfac⟩, ?_⟩
  rintro ⟨u', a', m'⟩ ⟨hm', hu'Last, hfac'⟩
  have hwordEq : toWord u' ++ toWord (FreeGroup.of a' ^ m') =
      toWord u ++ toWord (FreeGroup.of a ^ m) := by
    rw [← toWord_mul_of_zpow hm' hu'Last, ← toWord_mul_of_zpow hm huLast, ← hfac', ← hfac]
  have haEq : a' = a := by
    have h1 := lastGen?_mul_of_zpow hm' hu'Last
    rw [← hfac', hfac, lastGen?_mul_of_zpow hm huLast] at h1; exact Option.some.inj h1.symm
  subst haEq
  have hpos' : m'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm'
  have hpos : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hsign : decide (0 ≤ m') = decide (0 ≤ m) := by
    have hlast := congrArg List.getLast? hwordEq
    rw [List.getLast?_append_of_ne_nil _ (by rw [toWord_of_zpow]; simp [hpos']),
      List.getLast?_append_of_ne_nil _ (by rw [toWord_of_zpow]; simp [hpos]),
      toWord_of_zpow, toWord_of_zpow, List.getLast?_replicate, List.getLast?_replicate] at hlast
    simp only [hpos', hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlast; exact hlast.2
  rw [toWord_of_zpow, toWord_of_zpow, hsign] at hwordEq
  have hlenEq : m'.natAbs = m.natAbs := by
    by_contra hneLen
    exact (lt_or_gt_of_ne hneLen).elim
      (fun hlt ↦ replicate_tail_contradiction hlt hu'Last hwordEq)
      (fun hgt ↦ replicate_tail_contradiction hgt huLast hwordEq.symm)
  have hmEq : m' = m := by
    have : (0 ≤ m') ↔ (0 ≤ m) := by simpa using hsign
    omega
  subst hmEq
  exact Prod.ext (mul_right_cancel (hfac'.symm.trans hfac)) rfl

end SyllableLength

end FreeGroup

section FreeGroupOrbitCover

private theorem inv_smul_mem_of_mem_smul_set {G X : Type*} [Group G] [MulAction G X]
    {g : G} {S : Set X} {x : X} (hx : x ∈ g • S) : g⁻¹ • x ∈ S := by
  rcases hx with ⟨y, hy, rfl⟩; simpa using hy

/-- **Free-group / Bass--Serre orbit-cover criterion for simple connectedness.**
Suppose `FreeGroup α` acts continuously on a topological space `X`, and `V₀ ⊆ X` is an open simply
connected chart whose translates cover `X`. If for every generator `a : α` there is a
path-connected subset `Core a ⊆ V₀` such that:
1. for every nonzero `m : ℤ`, `((FreeGroup.of a) ^ m • V₀) ∩ V₀ = Core a`, and
2. every nontrivial overlap `(w • V₀ ∩ V₀).Nonempty` occurs only for `w = 1` or a nonzero power
   `w = (FreeGroup.of a) ^ m`,
then `X` is simply connected. -/
theorem simplyConnectedSpace_of_freeGroup_orbit_cover {α X : Type*} [TopologicalSpace X]
    [MulAction (FreeGroup α) X] [ContinuousConstSMul (FreeGroup α) X]
    {V₀ : Set X} (hVopen : IsOpen V₀) (hVsc : SimplyConnectedSpace V₀)
    (hcover : ⋃ w : FreeGroup α, w • V₀ = univ)
    (Core : α → Set X) (hCoreSub : ∀ a, Core a ⊆ V₀) (hCorePC : ∀ a, IsPathConnected (Core a))
    (hCoreInter : ∀ (a : α) (m : ℤ), m ≠ 0 → (FreeGroup.of a ^ m • V₀) ∩ V₀ = Core a)
    (hOverlap : ∀ w : FreeGroup α, (w • V₀ ∩ V₀).Nonempty →
      w = 1 ∨ ∃ (a : α) (m : ℤ), m ≠ 0 ∧ w = FreeGroup.of a ^ m) :
    SimplyConnectedSpace X := by
  classical
  have hCoreInv : ∀ (a : α) (k : ℤ), FreeGroup.of a ^ k • Core a = Core a := fun a k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · calc
        FreeGroup.of a ^ k • Core a
            = FreeGroup.of a ^ k • ((FreeGroup.of a ^ (-k) • V₀) ∩ V₀) := by
                rw [hCoreInter a (-k) (neg_ne_zero.mpr hk)]
        _ = V₀ ∩ (FreeGroup.of a ^ k • V₀) := by
              rw [smul_set_inter, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
        _ = Core a := (inter_comm _ _).trans (hCoreInter a k hk)
  let U : ℕ → Set X := fun n ↦ ⋃ (w : FreeGroup α) (_ : w.syllableLength ≤ n), w • V₀
  have hOpenTr : ∀ w : FreeGroup α, IsOpen (w • V₀) := fun w ↦
    (Homeomorph.smul w).isOpenMap _ hVopen
  have hScTr : ∀ w : FreeGroup α, SimplyConnectedSpace ↥(w • V₀) := fun w ↦
    (isSimplyConnected_smul_set_iff (c := w) (s := V₀)).mpr hVsc
  have hUopen : ∀ n, IsOpen (U n) := fun n ↦ isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦ hOpenTr w
  have hUsc : ∀ n, SimplyConnectedSpace (U n) := fun n ↦ by
    induction n with
    | zero =>
      have hU0 : U 0 = V₀ := by
        ext x; simp only [U, mem_iUnion, Nat.le_zero, FreeGroup.syllableLength_eq_zero_iff]
        exact ⟨fun ⟨w, hw, hx⟩ ↦ by simpa [hw] using hx, fun hx ↦ ⟨1, rfl, by simpa using hx⟩⟩
      exact hU0 ▸ hVsc
    | succ n ih =>
      let Idx := { p : FreeGroup α × α // p.1.syllableLength = n ∧ p.1.lastGen? ≠ some p.2 }
      let Star : Idx → Set X := fun p ↦ ⋃ m : ℤ, (p.val.1 * FreeGroup.of p.val.2 ^ m) • V₀
      have hStarOpen : ∀ p : Idx, IsOpen (Star p) := fun _ ↦ isOpen_iUnion fun _ ↦ hOpenTr _
      have hStarSc : ∀ p : Idx, SimplyConnectedSpace (Star p) := by
        rintro ⟨⟨u, a⟩, _, _⟩
        obtain ⟨c₀, hc₀⟩ := (hCorePC a).nonempty
        refine simplyConnectedSpace_of_star_isOpen (x₀ := u • c₀)
          (fun m ↦ by
            rw [mul_smul]
            exact smul_mem_smul_set ((hCoreInv a m ▸ smul_set_mono (hCoreSub a)) hc₀))
          (fun _ ↦ hOpenTr _) (fun _ ↦ hScTr _) fun m k ↦ ?_
        by_cases hmk : m = k
        · subst hmk; rw [inter_self]; exact isPathConnected_of_sc (hScTr _)
        · have hinter : ((u * FreeGroup.of a ^ m) • V₀) ∩ ((u * FreeGroup.of a ^ k) • V₀) =
              u • Core a := by
            rw [← add_sub_cancel k m, zpow_add, ← mul_assoc, mul_smul _ (FreeGroup.of a ^ (m - k)),
              ← smul_set_inter, hCoreInter a (m - k) (sub_ne_zero.mpr hmk), mul_smul,
              hCoreInv a k]
          exact hinter ▸ (hCorePC a).image (continuous_const_smul u)
      have hStarInter : ∀ p : Idx, Star p ∩ U n = p.val.1 • V₀ := by
        rintro ⟨⟨u, a⟩, huLen, huLast⟩; ext x
        refine ⟨?_, fun hxu ↦ ⟨mem_iUnion.mpr ⟨0, by simpa using hxu⟩,
          mem_iUnion₂.mpr ⟨u, huLen.le, hxu⟩⟩⟩
        rintro ⟨hxStar, hxUn⟩
        obtain ⟨m, hxm⟩ := mem_iUnion.mp hxStar; obtain ⟨v, hvLen, hxv⟩ := mem_iUnion₂.mp hxUn
        by_cases hm : m = 0
        · simpa [hm] using hxm
        · have hne : ((v⁻¹ * (u * FreeGroup.of a ^ m)) • V₀ ∩ V₀).Nonempty :=
            ⟨v⁻¹ • x, by rw [mul_smul]; exact smul_mem_smul_set hxm,
              inv_smul_mem_of_mem_smul_set hxv⟩
          rcases hOverlap _ hne with h1 | ⟨b, k, hk, hbk⟩
          · have hvEq : v = u * FreeGroup.of a ^ m := inv_mul_eq_one.mp h1
            rw [hvEq, FreeGroup.syllableLength_mul_of_zpow hm huLast, huLen] at hvLen; omega
          · have hvEq : v = u * FreeGroup.of a ^ m * FreeGroup.of b ^ (-k) := by
              have hmul := congrArg (fun g ↦ v * g * FreeGroup.of b ^ (-k)) hbk
              simpa [mul_assoc, ← zpow_add] using hmul.symm
            by_cases hba : b = a
            · subst hba
              have hvEq' : v = u * FreeGroup.of b ^ (m - k) := by
                rw [hvEq, mul_assoc, ← zpow_add, sub_eq_add_neg]
              by_cases hmk : m - k = 0
              · exact (by simpa [hmk] using hvEq' : v = u) ▸ hxv
              · rw [hvEq', FreeGroup.syllableLength_mul_of_zpow hmk huLast, huLen] at hvLen; omega
            · have hlast' : (u * FreeGroup.of a ^ m).lastGen? ≠ some b := by
                rw [FreeGroup.lastGen?_mul_of_zpow hm huLast]
                exact fun h ↦ hba (Option.some.inj h).symm
              rw [hvEq, FreeGroup.syllableLength_mul_of_zpow (neg_ne_zero.mpr hk) hlast',
                FreeGroup.syllableLength_mul_of_zpow hm huLast, huLen] at hvLen; omega
      have hStarDisj : ∀ p₁ p₂ : Idx, p₁ ≠ p₂ → Disjoint (Star p₁ \ U n) (Star p₂ \ U n) := by
        rintro ⟨⟨u₁, a₁⟩, hu₁Len, hu₁Last⟩ ⟨⟨u₂, a₂⟩, hu₂Len, hu₂Last⟩ hne
        rw [Set.disjoint_left]; rintro x ⟨hxS₁, hxNot⟩ ⟨hxS₂, _⟩
        obtain ⟨m₁, hxm₁⟩ := mem_iUnion.mp hxS₁; obtain ⟨m₂, hxm₂⟩ := mem_iUnion.mp hxS₂
        have hm₁ : m₁ ≠ 0 := fun h ↦
          hxNot (mem_iUnion₂.mpr ⟨u₁, hu₁Len.le, by simpa [h] using hxm₁⟩)
        have hm₂ : m₂ ≠ 0 := fun h ↦
          hxNot (mem_iUnion₂.mpr ⟨u₂, hu₂Len.le, by simpa [h] using hxm₂⟩)
        have hEqPair : ∀ (k₂ : ℤ), k₂ ≠ 0 →
            u₁ * FreeGroup.of a₁ ^ m₁ = u₂ * FreeGroup.of a₂ ^ k₂ → False := fun k₂ hk₂ heq ↦ by
          have hwne : u₁ * FreeGroup.of a₁ ^ m₁ ≠ 1 := fun h1 ↦ by
            have hlen := congrArg FreeGroup.syllableLength h1
            rw [FreeGroup.syllableLength_mul_of_zpow hm₁ hu₁Last,
              FreeGroup.syllableLength_one] at hlen; omega
          obtain ⟨_, _, htuniq⟩ := FreeGroup.existsUnique_mul_of_zpow_of_ne_one hwne
          have hpair : (u₁, a₁, m₁) = (u₂, a₂, k₂) :=
            (htuniq (u₁, a₁, m₁) ⟨hm₁, hu₁Last, rfl⟩).trans
              (htuniq (u₂, a₂, k₂) ⟨hk₂, hu₂Last, heq⟩).symm
          cases congrArg Prod.fst hpair
          cases congrArg (fun q : FreeGroup α × α × ℤ ↦ q.2.1) hpair; exact hne rfl
        have hneOv : (((u₂ * FreeGroup.of a₂ ^ m₂)⁻¹ * (u₁ * FreeGroup.of a₁ ^ m₁)) • V₀ ∩
            V₀).Nonempty :=
          ⟨(u₂ * FreeGroup.of a₂ ^ m₂)⁻¹ • x,
            by rw [mul_smul]; exact smul_mem_smul_set hxm₁,
            inv_smul_mem_of_mem_smul_set hxm₂⟩
        rcases hOverlap _ hneOv with h1 | ⟨b, k, hk, hbk⟩
        · exact hEqPair m₂ hm₂ (inv_mul_eq_one.mp h1).symm
        · have heq :
              u₁ * FreeGroup.of a₁ ^ m₁ = u₂ * FreeGroup.of a₂ ^ m₂ * FreeGroup.of b ^ k := by
            have hmul := congrArg (fun g ↦ (u₂ * FreeGroup.of a₂ ^ m₂) * g) hbk
            simpa [← mul_assoc] using hmul
          by_cases hba : b = a₂
          · subst hba
            have heq' : u₁ * FreeGroup.of a₁ ^ m₁ = u₂ * FreeGroup.of b ^ (m₂ + k) := by
              rw [heq, mul_assoc, ← zpow_add]
            by_cases hmk : m₂ + k = 0
            · have hlen := congrArg FreeGroup.syllableLength heq'
              rw [hmk, zpow_zero, mul_one, FreeGroup.syllableLength_mul_of_zpow hm₁ hu₁Last,
                hu₁Len, hu₂Len] at hlen; omega
            · exact hEqPair (m₂ + k) hmk heq'
          · have hlast' : (u₂ * FreeGroup.of a₂ ^ m₂).lastGen? ≠ some b := by
              rw [FreeGroup.lastGen?_mul_of_zpow hm₂ hu₂Last]
              exact fun h ↦ hba (Option.some.inj h).symm
            have hlen := congrArg FreeGroup.syllableLength heq
            rw [FreeGroup.syllableLength_mul_of_zpow hm₁ hu₁Last,
              FreeGroup.syllableLength_mul_of_zpow hk hlast',
              FreeGroup.syllableLength_mul_of_zpow hm₂ hu₂Last, hu₁Len, hu₂Len] at hlen; omega
      have hUsucc : U (n + 1) = U n ∪ ⋃ p : Idx, Star p := by
        ext x; constructor
        · intro hx
          obtain ⟨w, hwLen, hxw⟩ := mem_iUnion₂.mp hx
          rcases Nat.le_succ_iff.mp hwLen with hle | heq
          · exact Or.inl (mem_iUnion₂.mpr ⟨w, hle, hxw⟩)
          · have hwne : w ≠ 1 := fun h1 ↦ by
              rw [h1, FreeGroup.syllableLength_one] at heq; omega
            obtain ⟨⟨u, a, m⟩, ⟨hm, huLast, hwfac⟩, _⟩ :=
              FreeGroup.existsUnique_mul_of_zpow_of_ne_one hwne
            have huLen : u.syllableLength = n := by
              have hlen := congrArg FreeGroup.syllableLength hwfac
              rw [heq, FreeGroup.syllableLength_mul_of_zpow hm huLast] at hlen
              exact Nat.succ.inj hlen.symm
            exact Or.inr (mem_iUnion.mpr ⟨⟨(u, a), huLen, huLast⟩,
              mem_iUnion.mpr ⟨m, hwfac ▸ hxw⟩⟩)
        · rintro (hxUn | hxStars)
          · obtain ⟨w, hwLen, hxw⟩ := mem_iUnion₂.mp hxUn
            exact mem_iUnion₂.mpr ⟨w, Nat.le_succ_of_le hwLen, hxw⟩
          · obtain ⟨⟨⟨u, a⟩, huLen, huLast⟩, hxStar⟩ := mem_iUnion.mp hxStars
            obtain ⟨m, hxm⟩ := mem_iUnion.mp hxStar
            refine mem_iUnion₂.mpr ⟨u * FreeGroup.of a ^ m, ?_, hxm⟩
            by_cases hm : m = 0
            · simp [hm, huLen]
            · rw [FreeGroup.syllableLength_mul_of_zpow hm huLast, huLen]
      rw [hUsucc]
      exact simplyConnectedSpace_of_attach_disjoint_isOpen (hUopen n) ih hStarOpen hStarSc
        (fun p ↦ (hStarInter p).symm ▸ isPathConnected_of_sc (hScTr p.val.1)) hStarDisj
  have hUdir : Directed (· ⊆ ·) U := fun n₁ n₂ ↦
    ⟨max n₁ n₂,
      fun _ hx ↦ let ⟨w, hl, hxw⟩ := mem_iUnion₂.mp hx
        mem_iUnion₂.mpr ⟨w, hl.trans (le_max_left n₁ n₂), hxw⟩,
      fun _ hx ↦ let ⟨w, hl, hxw⟩ := mem_iUnion₂.mp hx
        mem_iUnion₂.mpr ⟨w, hl.trans (le_max_right n₁ n₂), hxw⟩⟩
  have hUcover : ⋃ n : ℕ, U n = univ := by
    rw [← hcover]; ext x; simp only [U, mem_iUnion]
    exact ⟨fun ⟨_, w, _, hxw⟩ ↦ ⟨w, hxw⟩, fun ⟨w, hxw⟩ ↦ ⟨w.syllableLength, w, le_rfl, hxw⟩⟩
  exact simplyConnectedSpace_of_directed_iUnion_isOpen hUdir hUopen hUsc hUcover

end FreeGroupOrbitCover

/-! ### 3. Contractible Chamber Space of Bridgeland Stability Conditions -/

section BridgelandChamber

/-- The open Bridgeland chamber parameter space
`{(m₀, m₁, φ₀, φ₁) ∈ ℝ⁴ | m₀ > 0, m₁ > 0, φ₁ - 1 < φ₀ < φ₁ + 1}` modeling `Stab(|ω_{ℙ¹}|)`. -/
def bridgelandChamberSpace : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ x.2.2.2 - 1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 + 1}

theorem bridgelandChamberSpace_def : bridgelandChamberSpace =
    {x : ℝ × ℝ × ℝ × ℝ | 0 < x.1 ∧ 0 < x.2.1 ∧ x.2.2.2 - 1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 + 1} := rfl

@[simp, grind =] theorem mem_bridgelandChamberSpace {x : ℝ × ℝ × ℝ × ℝ} :
    x ∈ bridgelandChamberSpace ↔
      0 < x.1 ∧ 0 < x.2.1 ∧ x.2.2.2 - 1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 + 1 := Iff.rfl

/-- The open half-chamber `{φ₀ < φ₁}` inside `bridgelandChamberSpace`. -/
def chamberLt : Set (ℝ × ℝ × ℝ × ℝ) := {x | x ∈ bridgelandChamberSpace ∧ x.2.2.1 < x.2.2.2}
theorem chamberLt_def :
    chamberLt = {x : ℝ × ℝ × ℝ × ℝ | x ∈ bridgelandChamberSpace ∧ x.2.2.1 < x.2.2.2} := rfl
@[simp, grind =] theorem mem_chamberLt {x : ℝ × ℝ × ℝ × ℝ} :
    x ∈ chamberLt ↔ x ∈ bridgelandChamberSpace ∧ x.2.2.1 < x.2.2.2 := Iff.rfl

/-- The open half-chamber `{φ₁ < φ₀}` inside `bridgelandChamberSpace`. -/
def chamberGt : Set (ℝ × ℝ × ℝ × ℝ) := {x | x ∈ bridgelandChamberSpace ∧ x.2.2.2 < x.2.2.1}
theorem chamberGt_def :
    chamberGt = {x : ℝ × ℝ × ℝ × ℝ | x ∈ bridgelandChamberSpace ∧ x.2.2.2 < x.2.2.1} := rfl
@[simp, grind =] theorem mem_chamberGt {x : ℝ × ℝ × ℝ × ℝ} :
    x ∈ chamberGt ↔ x ∈ bridgelandChamberSpace ∧ x.2.2.2 < x.2.2.1 := Iff.rfl

/-- The wall `{φ₀ = φ₁}` separating `chamberLt` and `chamberGt` inside `bridgelandChamberSpace`. -/
def chamberEq : Set (ℝ × ℝ × ℝ × ℝ) := {x | x ∈ bridgelandChamberSpace ∧ x.2.2.1 = x.2.2.2}
theorem chamberEq_def :
    chamberEq = {x : ℝ × ℝ × ℝ × ℝ | x ∈ bridgelandChamberSpace ∧ x.2.2.1 = x.2.2.2} := rfl
@[simp, grind =] theorem mem_chamberEq {x : ℝ × ℝ × ℝ × ℝ} :
    x ∈ chamberEq ↔ x ∈ bridgelandChamberSpace ∧ x.2.2.1 = x.2.2.2 := Iff.rfl

private theorem convex_strict_combo {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  by_cases ha0 : a = 0
  · subst ha0; simpa [show b = 1 by linarith] using hy
  · linarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx, mul_nonneg hb hy.le]

/-- `bridgelandChamberSpace` is convex in `ℝ⁴`. -/
theorem convex_bridgelandChamberSpace : Convex ℝ bridgelandChamberSpace := by
  intro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
  refine ⟨convex_strict_combo ha hb hab hx1 hy1, convex_strict_combo ha hb hab hx2 hy2, ?_, ?_⟩
  · have h := convex_strict_combo ha hb hab (sub_pos.mpr hx3) (sub_pos.mpr hy3)
    change (a * x.2.2.2 + b * y.2.2.2) - 1 < a * x.2.2.1 + b * y.2.2.1; nlinarith
  · have h := convex_strict_combo ha hb hab (sub_pos.mpr hx4) (sub_pos.mpr hy4)
    change a * x.2.2.1 + b * y.2.2.1 < (a * x.2.2.2 + b * y.2.2.2) + 1; nlinarith

/-- `chamberLt` is convex in `ℝ⁴`. -/
theorem convex_chamberLt : Convex ℝ chamberLt := fun x hx y hy a b ha hb hab ↦
  ⟨convex_bridgelandChamberSpace hx.1 hy.1 ha hb hab, by
    have h := convex_strict_combo ha hb hab (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    change a * x.2.2.1 + b * y.2.2.1 < a * x.2.2.2 + b * y.2.2.2; nlinarith⟩

/-- `chamberGt` is convex in `ℝ⁴`. -/
theorem convex_chamberGt : Convex ℝ chamberGt := fun x hx y hy a b ha hb hab ↦
  ⟨convex_bridgelandChamberSpace hx.1 hy.1 ha hb hab, by
    have h := convex_strict_combo ha hb hab (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    change a * x.2.2.2 + b * y.2.2.2 < a * x.2.2.1 + b * y.2.2.1; nlinarith⟩

/-- `chamberEq` is convex in `ℝ⁴`. -/
theorem convex_chamberEq : Convex ℝ chamberEq := fun x hx y hy a b ha hb hab ↦
  ⟨convex_bridgelandChamberSpace hx.1 hy.1 ha hb hab, by
    change a * x.2.2.1 + b * y.2.2.1 = a * x.2.2.2 + b * y.2.2.2; rw [hx.2, hy.2]⟩

/-- `bridgelandChamberSpace` is open in `ℝ⁴`. -/
theorem isOpen_bridgelandChamberSpace : IsOpen bridgelandChamberSpace :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter <|
      (isOpen_lt ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter <|
        isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_snd))
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).add continuous_const)

/-- `chamberLt` is open in `ℝ⁴`. -/
theorem isOpen_chamberLt : IsOpen chamberLt :=
  isOpen_bridgelandChamberSpace.inter <|
    isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_snd))
      (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- `chamberGt` is open in `ℝ⁴`. -/
theorem isOpen_chamberGt : IsOpen chamberGt :=
  isOpen_bridgelandChamberSpace.inter <|
    isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_snd))
      (continuous_fst.comp (continuous_snd.comp continuous_snd))

/-- Explicit witness point in `chamberLt`. -/
theorem mem_chamberLt_witness : ((1 : ℝ), (1 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ chamberLt := by
  simp only [mem_chamberLt, mem_bridgelandChamberSpace]; norm_num
/-- Explicit witness point in `chamberGt`. -/
theorem mem_chamberGt_witness : ((1 : ℝ), (1 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ chamberGt := by
  simp only [mem_chamberGt, mem_bridgelandChamberSpace]; norm_num
/-- Explicit witness point in `chamberEq`. -/
theorem mem_chamberEq_witness : ((1 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ chamberEq := by
  simp only [mem_chamberEq, mem_bridgelandChamberSpace]; norm_num
/-- Explicit witness point outside `bridgelandChamberSpace`. -/
theorem not_mem_bridgelandChamberSpace_witness :
    ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ bridgelandChamberSpace := by
  simp [mem_bridgelandChamberSpace]

theorem nonempty_bridgelandChamberSpace : bridgelandChamberSpace.Nonempty :=
  ⟨_, mem_chamberEq_witness.1⟩
theorem nonempty_chamberLt : chamberLt.Nonempty := ⟨_, mem_chamberLt_witness⟩
theorem nonempty_chamberGt : chamberGt.Nonempty := ⟨_, mem_chamberGt_witness⟩
theorem nonempty_chamberEq : chamberEq.Nonempty := ⟨_, mem_chamberEq_witness⟩

/-- `bridgelandChamberSpace` is contractible. -/
instance contractibleSpace_bridgelandChamberSpace : ContractibleSpace bridgelandChamberSpace :=
  convex_bridgelandChamberSpace.contractibleSpace nonempty_bridgelandChamberSpace
/-- `chamberLt` is contractible. -/
instance contractibleSpace_chamberLt : ContractibleSpace chamberLt :=
  convex_chamberLt.contractibleSpace nonempty_chamberLt
/-- `chamberGt` is contractible. -/
instance contractibleSpace_chamberGt : ContractibleSpace chamberGt :=
  convex_chamberGt.contractibleSpace nonempty_chamberGt
/-- `chamberEq` is contractible. -/
instance contractibleSpace_chamberEq : ContractibleSpace chamberEq :=
  convex_chamberEq.contractibleSpace nonempty_chamberEq

/-- `bridgelandChamberSpace` is simply connected. -/
theorem simplyConnectedSpace_bridgelandChamberSpace :
    SimplyConnectedSpace bridgelandChamberSpace := inferInstance
/-- `chamberLt` is simply connected. -/
theorem simplyConnectedSpace_chamberLt : SimplyConnectedSpace chamberLt := inferInstance
/-- `chamberGt` is simply connected. -/
theorem simplyConnectedSpace_chamberGt : SimplyConnectedSpace chamberGt := inferInstance
/-- `chamberEq` is simply connected. -/
theorem simplyConnectedSpace_chamberEq : SimplyConnectedSpace chamberEq := inferInstance

/-- `bridgelandChamberSpace` is path-connected. -/
theorem isPathConnected_bridgelandChamberSpace : IsPathConnected bridgelandChamberSpace :=
  convex_bridgelandChamberSpace.isPathConnected nonempty_bridgelandChamberSpace
/-- `chamberLt` is path-connected. -/
theorem isPathConnected_chamberLt : IsPathConnected chamberLt :=
  convex_chamberLt.isPathConnected nonempty_chamberLt
/-- `chamberGt` is path-connected. -/
theorem isPathConnected_chamberGt : IsPathConnected chamberGt :=
  convex_chamberGt.isPathConnected nonempty_chamberGt
/-- `chamberEq` is path-connected. -/
theorem isPathConnected_chamberEq : IsPathConnected chamberEq :=
  convex_chamberEq.isPathConnected nonempty_chamberEq

/-- `chamberLt`, `chamberEq`, and `chamberGt` partition `bridgelandChamberSpace`. -/
theorem chamberLt_union_chamberEq_union_chamberGt :
    chamberLt ∪ chamberEq ∪ chamberGt = bridgelandChamberSpace := by
  ext x; simp only [mem_union, mem_chamberLt, mem_chamberEq, mem_chamberGt]
  refine ⟨fun h ↦ by rcases h with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
  exact (lt_trichotomy x.2.2.1 x.2.2.2).elim (fun h ↦ Or.inl (Or.inl ⟨hx, h⟩))
    (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr ⟨hx, h⟩)) (fun h ↦ Or.inr ⟨hx, h⟩))

theorem disjoint_chamberLt_chamberGt : Disjoint chamberLt chamberGt :=
  Set.disjoint_left.mpr fun _ hlt hgt ↦ lt_asymm hlt.2 hgt.2
theorem disjoint_chamberLt_chamberEq : Disjoint chamberLt chamberEq :=
  Set.disjoint_left.mpr fun _ hlt heq ↦ (ne_of_lt hlt.2) heq.2
theorem disjoint_chamberEq_chamberGt : Disjoint chamberEq chamberGt :=
  Set.disjoint_left.mpr fun _ heq hgt ↦ (ne_of_lt hgt.2) heq.2.symm

/-- The involutive coordinate swap `(m₀, m₁, φ₀, φ₁) ↦ (m₁, m₀, φ₁, φ₀)` on `ℝ⁴`. -/
def bridgelandChamberSwap : (ℝ × ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ × ℝ) where
  toFun x := (x.2.1, x.1, x.2.2.2, x.2.2.1)
  invFun x := (x.2.1, x.1, x.2.2.2, x.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] theorem bridgelandChamberSwap_apply (x : ℝ × ℝ × ℝ × ℝ) :
    bridgelandChamberSwap x = (x.2.1, x.1, x.2.2.2, x.2.2.1) := rfl
@[simp, grind =] theorem bridgelandChamberSwap_symm :
    bridgelandChamberSwap.symm = bridgelandChamberSwap := rfl
theorem bridgelandChamberSwap_involutive : Function.Involutive bridgelandChamberSwap := fun _ ↦ rfl

theorem bridgelandChamberSwap_mem_chamberSpace_iff {x : ℝ × ℝ × ℝ × ℝ} :
    bridgelandChamberSwap x ∈ bridgelandChamberSpace ↔ x ∈ bridgelandChamberSpace := by
  simp only [bridgelandChamberSwap_apply, mem_bridgelandChamberSpace]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, by linarith, by linarith⟩

@[simp, grind =] theorem bridgelandChamberSwap_image_chamberSpace :
    bridgelandChamberSwap '' bridgelandChamberSpace = bridgelandChamberSpace := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ bridgelandChamberSwap_mem_chamberSpace_iff.mpr hy,
    fun hx ↦ ⟨bridgelandChamberSwap x, bridgelandChamberSwap_mem_chamberSpace_iff.mpr hx, rfl⟩⟩

@[simp, grind =] theorem bridgelandChamberSwap_image_chamberLt :
    bridgelandChamberSwap '' chamberLt = chamberGt := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ ⟨bridgelandChamberSwap_mem_chamberSpace_iff.mpr hy.1, hy.2⟩,
    fun hx ↦ ⟨bridgelandChamberSwap x,
      ⟨bridgelandChamberSwap_mem_chamberSpace_iff.mpr hx.1, hx.2⟩, rfl⟩⟩

@[simp, grind =] theorem bridgelandChamberSwap_image_chamberGt :
    bridgelandChamberSwap '' chamberGt = chamberLt := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ ⟨bridgelandChamberSwap_mem_chamberSpace_iff.mpr hy.1, hy.2⟩,
    fun hx ↦ ⟨bridgelandChamberSwap x,
      ⟨bridgelandChamberSwap_mem_chamberSpace_iff.mpr hx.1, hx.2⟩, rfl⟩⟩

@[simp, grind =] theorem bridgelandChamberSwap_image_chamberEq :
    bridgelandChamberSwap '' chamberEq = chamberEq := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦
      h ▸ ⟨bridgelandChamberSwap_mem_chamberSpace_iff.mpr hy.1, hy.2.symm⟩,
    fun hx ↦ ⟨bridgelandChamberSwap x,
      ⟨bridgelandChamberSwap_mem_chamberSpace_iff.mpr hx.1, hx.2.symm⟩, rfl⟩⟩

/-- Restriction of `bridgelandChamberSwap` to an involutive homeomorphism of
`bridgelandChamberSpace`. -/
def bridgelandChamberSpaceSwap : bridgelandChamberSpace ≃ₜ bridgelandChamberSpace where
  toFun x := ⟨bridgelandChamberSwap x.val,
    bridgelandChamberSwap_mem_chamberSpace_iff.mpr x.property⟩
  invFun x := ⟨bridgelandChamberSwap x.val,
    bridgelandChamberSwap_mem_chamberSpace_iff.mpr x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (bridgelandChamberSwap.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (bridgelandChamberSwap.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =] theorem bridgelandChamberSpaceSwap_val (x : bridgelandChamberSpace) :
    (bridgelandChamberSpaceSwap x).val = bridgelandChamberSwap x.val := rfl
@[simp, grind =] theorem bridgelandChamberSpaceSwap_symm :
    bridgelandChamberSpaceSwap.symm = bridgelandChamberSpaceSwap := rfl

end BridgelandChamber

/-! ### 4. Affine Braid Groups $B_{N+1}$ and $B_2 \simeq F_2 \rtimes \mathbb{Z}/2\mathbb{Z}$ -/

/-- Defining relations for the extended affine braid group $B_{N+1}$ on `Option (ZMod (N + 1))`. -/
def AffineBraidGroup.relSet (N : ℕ) : Set (FreeGroup (Option (ZMod (N + 1)))) :=
  {w |
    (∃ i : ZMod (N + 1), w = FreeGroup.of none * FreeGroup.of (some i) *
      (FreeGroup.of none)⁻¹ * (FreeGroup.of (some (i + 1)))⁻¹) ∨
    w = FreeGroup.of none ^ (N + 1) ∨
    (2 ≤ N ∧ ∃ i : ZMod (N + 1), w = FreeGroup.of (some i) * FreeGroup.of (some (i + 1)) *
      FreeGroup.of (some i) * (FreeGroup.of (some (i + 1)) * FreeGroup.of (some i) *
      FreeGroup.of (some (i + 1)))⁻¹) ∨
    (2 ≤ N ∧ ∃ i j : ZMod (N + 1), j - i ≠ 0 ∧ j - i ≠ 1 ∧ j - i ≠ -1 ∧
      w = FreeGroup.of (some i) * FreeGroup.of (some j) *
        (FreeGroup.of (some j) * FreeGroup.of (some i))⁻¹)}

/-- The extended affine braid group $B_{N+1}$ with cyclic order relation $r^{N+1} = 1$. -/
abbrev AffineBraidGroup (N : ℕ) : Type := PresentedGroup (AffineBraidGroup.relSet N)

namespace AffineBraidGroup

/-- The cyclic shift generator $r \in B_{N+1}$. -/
def r (N : ℕ) : AffineBraidGroup N := PresentedGroup.of (rels := relSet N) none

/-- The $i$-th affine braid generator $\tau_i \in B_{N+1}$ ($i \in \mathbb{Z}/(N+1)\mathbb{Z}$). -/
def gen (N : ℕ) (i : ZMod (N + 1)) : AffineBraidGroup N :=
  PresentedGroup.of (rels := relSet N) (some i)

/-- Cyclic conjugation relation $r \tau_i r^{-1} = \tau_{i+1}$ in $B_{N+1}$. -/
@[simp, grind =] theorem r_mul_gen_mul_r_inv (N : ℕ) (i : ZMod (N + 1)) :
    r N * gen N i * (r N)⁻¹ = gen N (i + 1) := by
  simpa only [r, gen, PresentedGroup.of, map_mul, map_inv] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relSet N) (Or.inl ⟨i, rfl⟩)

/-- Cyclic order relation $r^{N+1} = 1$ in $B_{N+1}$. -/
@[simp, grind =] theorem r_pow_succ (N : ℕ) : r N ^ (N + 1) = 1 := by
  simpa only [r, PresentedGroup.of, map_pow] using
    PresentedGroup.one_of_mem (rels := relSet N) (Or.inr (Or.inl rfl))

/-- Braid relation $\tau_i \tau_{i+1} \tau_i = \tau_{i+1} \tau_i \tau_{i+1}$ in $B_{N+1}$ for
$N \ge 2$. -/
theorem braid_rel {N : ℕ} (hN : 2 ≤ N) (i : ZMod (N + 1)) :
    gen N i * gen N (i + 1) * gen N i = gen N (i + 1) * gen N i * gen N (i + 1) := by
  simpa only [gen, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relSet N)
      (Or.inr (Or.inr (Or.inl ⟨hN, i, rfl⟩)))

/-- Far commutation relation $\tau_i \tau_j = \tau_j \tau_i$ in $B_{N+1}$ for $N \ge 2$ and
$j - i \notin \{0, 1, -1\}$. -/
theorem comm_rel {N : ℕ} (hN : 2 ≤ N) {i j : ZMod (N + 1)}
    (h0 : j - i ≠ 0) (h1 : j - i ≠ 1) (hm1 : j - i ≠ -1) :
    gen N i * gen N j = gen N j * gen N i := by
  simpa only [gen, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relSet N)
      (Or.inr (Or.inr (Or.inr ⟨hN, i, j, h0, h1, hm1, rfl⟩)))

/-- Universal property of `AffineBraidGroup N`: any element `r₀ : G` and family
`t : ZMod (N + 1) → G` obeying the defining relations induce a homomorphism
`AffineBraidGroup N →* G`. -/
def lift {N : ℕ} {G : Type*} [Group G] (r₀ : G) (t : ZMod (N + 1) → G)
    (hrot : ∀ i, r₀ * t i * r₀⁻¹ = t (i + 1)) (hpow : r₀ ^ (N + 1) = 1)
    (hbraid : 2 ≤ N → ∀ i, t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
    (hcomm : 2 ≤ N → ∀ i j, j - i ≠ 0 → j - i ≠ 1 → j - i ≠ -1 → t i * t j = t j * t i) :
    AffineBraidGroup N →* G :=
  PresentedGroup.toGroup (f := Option.elim' r₀ t) fun w hw ↦ by
    rcases hw with ⟨i, rfl⟩ | rfl | ⟨hN, i, rfl⟩ | ⟨hN, i, j, h0, h1, hm1, rfl⟩
    · simp [hrot i]
    · simp [hpow]
    · simp [hbraid hN i]
    · simp [hcomm hN i j h0 h1 hm1]

@[simp, grind =] theorem lift_r {N : ℕ} {G : Type*} [Group G] (r₀ : G) (t : ZMod (N + 1) → G)
    (hrot : ∀ i, r₀ * t i * r₀⁻¹ = t (i + 1)) (hpow : r₀ ^ (N + 1) = 1)
    (hbraid : 2 ≤ N → ∀ i, t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
    (hcomm : 2 ≤ N → ∀ i j, j - i ≠ 0 → j - i ≠ 1 → j - i ≠ -1 → t i * t j = t j * t i) :
    lift r₀ t hrot hpow hbraid hcomm (r N) = r₀ := PresentedGroup.toGroup.of _

@[simp, grind =] theorem lift_gen {N : ℕ} {G : Type*} [Group G] (r₀ : G) (t : ZMod (N + 1) → G)
    (hrot : ∀ i, r₀ * t i * r₀⁻¹ = t (i + 1)) (hpow : r₀ ^ (N + 1) = 1)
    (hbraid : 2 ≤ N → ∀ i, t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
    (hcomm : 2 ≤ N → ∀ i j, j - i ≠ 0 → j - i ≠ 1 → j - i ≠ -1 → t i * t j = t j * t i)
    (i : ZMod (N + 1)) : lift r₀ t hrot hpow hbraid hcomm (gen N i) = t i :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `AffineBraidGroup N` coincide if they agree on `r N` and `gen N i`. -/
@[ext] theorem hom_ext {N : ℕ} {G : Type*} [Group G] {φ ψ : AffineBraidGroup N →* G}
    (hr : φ (r N) = ψ (r N)) (hgen : ∀ i, φ (gen N i) = ψ (gen N i)) : φ = ψ :=
  PresentedGroup.ext fun o ↦ by cases o with | none => exact hr | some i => exact hgen i

end AffineBraidGroup

section AffineBraidGroupTwo

/-- The involutive automorphism of `FreeGroup Bool` swapping the two free generators. -/
def FreeGroup.boolSwapAut : MulAut (FreeGroup Bool) :=
  FreeGroup.freeGroupCongr
    { toFun := (!·), invFun := (!·), left_inv := Bool.not_not, right_inv := Bool.not_not }

@[simp, grind =]
theorem FreeGroup.boolSwapAut_of (b : Bool) :
    FreeGroup.boolSwapAut (FreeGroup.of b) = FreeGroup.of (!b) := rfl

@[simp, grind =]
theorem FreeGroup.boolSwapAut_symm : FreeGroup.boolSwapAut.symm = FreeGroup.boolSwapAut := rfl

@[simp, grind =]
theorem FreeGroup.boolSwapAut_mul_self : FreeGroup.boolSwapAut * FreeGroup.boolSwapAut = 1 := by
  apply MulEquiv.ext
  have hhom : FreeGroup.boolSwapAut.toMonoidHom.comp FreeGroup.boolSwapAut.toMonoidHom =
      MonoidHom.id (FreeGroup Bool) := by apply FreeGroup.ext_hom; intro b; simp
  exact fun w ↦ DFunLike.congr_fun hhom w

private theorem zmodTwo_dichotomy (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private theorem ofAdd_one_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]; rfl

/-- Action of `Multiplicative (ZMod 2)` on `FreeGroup Bool` by swapping the two free generators. -/
def affineBraidSwapAct : Multiplicative (ZMod 2) →* MulAut (FreeGroup Bool) where
  toFun z := if z = 1 then 1 else FreeGroup.boolSwapAut
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
    rcases zmodTwo_dichotomy x with rfl | rfl <;> rcases zmodTwo_dichotomy y with rfl | rfl <;>
      simp [ofAdd_one_mul_self]

@[simp, grind =]
theorem affineBraidSwapAct_apply (z : Multiplicative (ZMod 2)) :
    affineBraidSwapAct z = if z = 1 then 1 else FreeGroup.boolSwapAut := rfl

/-- Homomorphism `Multiplicative (ZMod 2) →* AffineBraidGroup 1` sending the nontrivial element to
`AffineBraidGroup.r 1`. -/
def AffineBraidGroup.zmodTwoHom : Multiplicative (ZMod 2) →* AffineBraidGroup 1 where
  toFun z := if z = 1 then 1 else AffineBraidGroup.r 1
  map_one' := rfl
  map_mul' a b := by
    have hr2 : AffineBraidGroup.r 1 * AffineBraidGroup.r 1 = 1 := by
      simpa [pow_two] using AffineBraidGroup.r_pow_succ 1
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
    rcases zmodTwo_dichotomy x with rfl | rfl <;> rcases zmodTwo_dichotomy y with rfl | rfl <;>
      simp [ofAdd_one_mul_self, hr2]

@[simp, grind =]
theorem AffineBraidGroup.zmodTwoHom_apply (z : Multiplicative (ZMod 2)) :
    AffineBraidGroup.zmodTwoHom z = if z = 1 then 1 else AffineBraidGroup.r 1 := rfl

/-- Forward homomorphism `AffineBraidGroup 1 →* FreeGroup Bool ⋊ Multiplicative (ZMod 2)`. -/
noncomputable def affineBraidGroupTwoToSemidirect :
    AffineBraidGroup 1 →* FreeGroup Bool ⋊[affineBraidSwapAct] Multiplicative (ZMod 2) :=
  AffineBraidGroup.lift
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)))
    (fun i ↦ SemidirectProduct.inl (FreeGroup.of (if i = 0 then false else true)))
    (fun i ↦ by
      have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) :=
        inv_eq_of_mul_eq_one_right ofAdd_one_mul_self
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases zmodTwo_dichotomy i with rfl | rfl
      · have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
        ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, h01, h10, hinv,
          ofAdd_one_mul_self]
      · have h11z : (1 : ZMod 2) + 1 = 0 := rfl
        ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, h11z, h10, hinv,
          ofAdd_one_mul_self])
    (by
      ext <;> simp [pow_two, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        ofAdd_one_mul_self])
    (fun h ↦ by omega) (fun h ↦ by omega)

/-- Semidirect conjugation compatibility for `semidirectToAffineBraidGroupTwo`. -/
theorem semidirectToAffineBraidGroupTwo_compat (g : Multiplicative (ZMod 2)) :
    (FreeGroup.lift fun b : Bool ↦
        if b then AffineBraidGroup.gen 1 1 else AffineBraidGroup.gen 1 0).comp
      (affineBraidSwapAct g).toMonoidHom =
      (MulAut.conj (AffineBraidGroup.zmodTwoHom g)).toMonoidHom.comp
        (FreeGroup.lift fun b : Bool ↦
          if b then AffineBraidGroup.gen 1 1 else AffineBraidGroup.gen 1 0) := by
  apply FreeGroup.ext_hom; intro b
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have h11z : (1 : ZMod 2) + 1 = 0 := rfl
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
  rcases zmodTwo_dichotomy x with rfl | rfl
  · simp
  · cases b <;> simp [h11z]

/-- Inverse homomorphism `FreeGroup Bool ⋊ Multiplicative (ZMod 2) →* AffineBraidGroup 1`. -/
noncomputable def semidirectToAffineBraidGroupTwo :
    FreeGroup Bool ⋊[affineBraidSwapAct] Multiplicative (ZMod 2) →* AffineBraidGroup 1 :=
  SemidirectProduct.lift
    (FreeGroup.lift fun b ↦ if b then AffineBraidGroup.gen 1 1 else AffineBraidGroup.gen 1 0)
    AffineBraidGroup.zmodTwoHom semidirectToAffineBraidGroupTwo_compat

/-- **Explicit structural isomorphism $B_2 \simeq F_2 \rtimes \mathbb{Z}/2\mathbb{Z}$.**
The affine braid group `AffineBraidGroup 1` is isomorphic to the semidirect product of the rank-2
free group `FreeGroup Bool` by `Multiplicative (ZMod 2)` acting by swapping the two generators. -/
noncomputable def affineBraidGroupTwoEquiv :
    AffineBraidGroup 1 ≃* FreeGroup Bool ⋊[affineBraidSwapAct] Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv affineBraidGroupTwoToSemidirect semidirectToAffineBraidGroupTwo
    (by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      apply AffineBraidGroup.hom_ext
      · simp [affineBraidGroupTwoToSemidirect, semidirectToAffineBraidGroupTwo]
      · intro i; rcases zmodTwo_dichotomy i with rfl | rfl <;>
          simp [affineBraidGroupTwoToSemidirect, semidirectToAffineBraidGroupTwo, h10])
    (by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      apply SemidirectProduct.hom_ext
      · apply FreeGroup.ext_hom; intro b; cases b <;>
          simp [affineBraidGroupTwoToSemidirect, semidirectToAffineBraidGroupTwo, h10]
      · apply MonoidHom.ext; intro z; obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective z
        rcases zmodTwo_dichotomy x with rfl | rfl <;>
          simp [affineBraidGroupTwoToSemidirect, semidirectToAffineBraidGroupTwo])

@[simp, grind =] theorem affineBraidGroupTwoEquiv_r :
    affineBraidGroupTwoEquiv (AffineBraidGroup.r 1) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) := by
  simp [affineBraidGroupTwoEquiv, affineBraidGroupTwoToSemidirect]
@[simp, grind =] theorem affineBraidGroupTwoEquiv_gen_zero :
    affineBraidGroupTwoEquiv (AffineBraidGroup.gen 1 0) =
      SemidirectProduct.inl (FreeGroup.of false) := by
  simp [affineBraidGroupTwoEquiv, affineBraidGroupTwoToSemidirect]
@[simp, grind =] theorem affineBraidGroupTwoEquiv_gen_one :
    affineBraidGroupTwoEquiv (AffineBraidGroup.gen 1 1) =
      SemidirectProduct.inl (FreeGroup.of true) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [affineBraidGroupTwoEquiv, affineBraidGroupTwoToSemidirect, h10]
@[simp, grind =] theorem affineBraidGroupTwoEquiv_symm_inl_of (b : Bool) :
    affineBraidGroupTwoEquiv.symm (SemidirectProduct.inl (FreeGroup.of b)) =
      if b then AffineBraidGroup.gen 1 1 else AffineBraidGroup.gen 1 0 := by
  simp [affineBraidGroupTwoEquiv, semidirectToAffineBraidGroupTwo]
@[simp, grind =] theorem affineBraidGroupTwoEquiv_symm_inr_one :
    affineBraidGroupTwoEquiv.symm (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))) =
      AffineBraidGroup.r 1 := by
  simp [affineBraidGroupTwoEquiv, semidirectToAffineBraidGroupTwo]

/-- The canonical index-2 free-group embedding `FreeGroup Bool →* AffineBraidGroup 1` sending
`FreeGroup.of false ↦ gen 1 0` and `FreeGroup.of true ↦ gen 1 1`. -/
noncomputable def affineBraidGroupTwoFreeIncl : FreeGroup Bool →* AffineBraidGroup 1 :=
  affineBraidGroupTwoEquiv.symm.toMonoidHom.comp SemidirectProduct.inl

@[simp, grind =] theorem affineBraidGroupTwoFreeIncl_of (b : Bool) :
    affineBraidGroupTwoFreeIncl (FreeGroup.of b) =
      if b then AffineBraidGroup.gen 1 1 else AffineBraidGroup.gen 1 0 := by
  simp [affineBraidGroupTwoFreeIncl]
theorem affineBraidGroupTwoFreeIncl_injective : Function.Injective affineBraidGroupTwoFreeIncl :=
  affineBraidGroupTwoEquiv.symm.injective.comp SemidirectProduct.inl_injective

/-- In $B_2 = \mathrm{AffineBraidGroup}\;1$, the braid relation $\tau_0 \tau_1 \tau_0 =
\tau_1 \tau_0 \tau_1$ does **not** hold (since $\langle \tau_0, \tau_1 \rangle \simeq F_2$). -/
theorem affineBraidGroupTwo_braid_ne :
    AffineBraidGroup.gen 1 0 * AffineBraidGroup.gen 1 1 * AffineBraidGroup.gen 1 0 ≠
      AffineBraidGroup.gen 1 1 * AffineBraidGroup.gen 1 0 * AffineBraidGroup.gen 1 1 := by
  intro h
  have hincl : affineBraidGroupTwoFreeIncl
      (FreeGroup.of false * FreeGroup.of true * FreeGroup.of false) =
      affineBraidGroupTwoFreeIncl
      (FreeGroup.of true * FreeGroup.of false * FreeGroup.of true) := by simpa [map_mul] using h
  have hword := congrArg FreeGroup.toWord (affineBraidGroupTwoFreeIncl_injective hincl)
  have hl : FreeGroup.toWord (FreeGroup.of false * FreeGroup.of true * FreeGroup.of false) =
      [(false, true), (true, true), (false, true)] := by decide
  have hr : FreeGroup.toWord (FreeGroup.of true * FreeGroup.of false * FreeGroup.of true) =
      [(true, true), (false, true), (true, true)] := by decide
  rw [hl, hr] at hword; simp at hword

/-- The cyclic shift $r \in B_2$ is nontrivial ($r \ne 1$). -/
theorem affineBraidGroupTwo_r_ne_one : AffineBraidGroup.r 1 ≠ 1 := by
  intro h
  have hmap := congrArg (fun g ↦ Multiplicative.toAdd (affineBraidGroupTwoEquiv g).right) h
  simp at hmap

/-- The cyclic shift $r \in B_2$ satisfies $r^2 = 1$. -/
theorem affineBraidGroupTwo_r_sq : AffineBraidGroup.r 1 ^ 2 = 1 := AffineBraidGroup.r_pow_succ 1

/-- `AffineBraidGroup 1` is nontrivial. -/
instance instNontrivialAffineBraidGroupOne : Nontrivial (AffineBraidGroup 1) :=
  ⟨⟨AffineBraidGroup.r 1, 1, affineBraidGroupTwo_r_ne_one⟩⟩

/-- Every element of `AffineBraidGroup 1` factors as `affineBraidGroupTwoFreeIncl w` or
`affineBraidGroupTwoFreeIncl w * AffineBraidGroup.r 1`. -/
theorem affineBraidGroupTwo_eq_free_or_free_mul_r (g : AffineBraidGroup 1) :
    ∃ w : FreeGroup Bool,
      g = affineBraidGroupTwoFreeIncl w ∨
      g = affineBraidGroupTwoFreeIncl w * AffineBraidGroup.r 1 := by
  refine ⟨(affineBraidGroupTwoEquiv g).left, ?_⟩
  have hinl : affineBraidGroupTwoEquiv
      (affineBraidGroupTwoFreeIncl (affineBraidGroupTwoEquiv g).left) =
      SemidirectProduct.inl (affineBraidGroupTwoEquiv g).left :=
    MulEquiv.apply_symm_apply affineBraidGroupTwoEquiv _
  obtain ⟨x, hx⟩ := Multiplicative.ofAdd.surjective (affineBraidGroupTwoEquiv g).right
  rcases zmodTwo_dichotomy x with rfl | rfl
  · left; apply affineBraidGroupTwoEquiv.injective; rw [hinl]
    exact SemidirectProduct.ext rfl hx.symm
  · right; apply affineBraidGroupTwoEquiv.injective
    rw [map_mul, hinl, affineBraidGroupTwoEquiv_r]
    exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
      (by simpa [SemidirectProduct.mul_right] using hx.symm)

/-- If `AffineBraidGroup.r 1` preserves `V₀`, then the `AffineBraidGroup 1`-orbit union of `V₀`
coincides with the `FreeGroup Bool`-orbit union along `affineBraidGroupTwoFreeIncl`. -/
theorem affineBraidGroupTwo_iUnion_smul_eq {X : Type*} [MulAction (AffineBraidGroup 1) X]
    {V₀ : Set X} (hr : AffineBraidGroup.r 1 • V₀ = V₀) :
    (⋃ g : AffineBraidGroup 1, g • V₀) =
      ⋃ w : FreeGroup Bool, affineBraidGroupTwoFreeIncl w • V₀ := by
  ext x; simp only [mem_iUnion]
  refine ⟨?_, fun ⟨w, hwx⟩ ↦ ⟨affineBraidGroupTwoFreeIncl w, hwx⟩⟩
  rintro ⟨g, hgx⟩; obtain ⟨w, rfl | rfl⟩ := affineBraidGroupTwo_eq_free_or_free_mul_r g
  · exact ⟨w, hgx⟩
  · exact ⟨w, by rwa [mul_smul, hr] at hgx⟩

/-- **Affine braid group $B_2$ orbit-cover criterion for simple connectedness.**
For a continuous action of `AffineBraidGroup 1` on `X` whose cyclic shift `r 1` preserves an open
simply connected fundamental chart `V₀` whose orbit covers `X`, if the powers of the two braid
generators meet `V₀` in path-connected cores `Core i ⊆ V₀` and all other `FreeGroup Bool`-translates
are disjoint from `V₀`, then `X` is simply connected. -/
theorem simplyConnectedSpace_of_affineBraidGroupTwo_orbit_cover {X : Type*} [TopologicalSpace X]
    [MulAction (AffineBraidGroup 1) X] [ContinuousConstSMul (AffineBraidGroup 1) X]
    {V₀ : Set X} (hVopen : IsOpen V₀) (hVsc : SimplyConnectedSpace V₀)
    (hcover : ⋃ g : AffineBraidGroup 1, g • V₀ = univ) (hr : AffineBraidGroup.r 1 • V₀ = V₀)
    (Core : ZMod 2 → Set X) (hCoreSub : ∀ i, Core i ⊆ V₀) (hCorePC : ∀ i, IsPathConnected (Core i))
    (hCoreInter : ∀ (i : ZMod 2) (m : ℤ), m ≠ 0 →
      (AffineBraidGroup.gen 1 i ^ m • V₀) ∩ V₀ = Core i)
    (hOverlap : ∀ w : FreeGroup Bool, (affineBraidGroupTwoFreeIncl w • V₀ ∩ V₀).Nonempty →
      w = 1 ∨ ∃ (b : Bool) (m : ℤ), m ≠ 0 ∧ w = FreeGroup.of b ^ m) :
    SimplyConnectedSpace X := by
  let _ : MulAction (FreeGroup Bool) X := MulAction.compHom X affineBraidGroupTwoFreeIncl
  have _ : ContinuousConstSMul (FreeGroup Bool) X :=
    ⟨fun w ↦ continuous_const_smul (affineBraidGroupTwoFreeIncl w)⟩
  have hcoverF : ⋃ w : FreeGroup Bool, w • V₀ = univ := by
    change ⋃ w : FreeGroup Bool, affineBraidGroupTwoFreeIncl w • V₀ = univ
    rw [← affineBraidGroupTwo_iUnion_smul_eq hr, hcover]
  let CoreB : Bool → Set X := fun b ↦ if b then Core 1 else Core 0
  refine simplyConnectedSpace_of_freeGroup_orbit_cover hVopen hVsc hcoverF CoreB
    (fun b ↦ by cases b <;> exact hCoreSub _) (fun b ↦ by cases b <;> exact hCorePC _) ?_ hOverlap
  intro b m hm
  change (affineBraidGroupTwoFreeIncl (FreeGroup.of b ^ m) • V₀) ∩ V₀ = CoreB b
  rw [map_zpow, affineBraidGroupTwoFreeIncl_of]
  cases b <;> simpa [CoreB] using hCoreInter _ m hm

end AffineBraidGroupTwo

/-! ### 5. Authentic Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

private theorem equivInt_unit_one : FreeGroup.equivIntOfUnique (1 : FreeGroup Unit) = 0 :=
  FreeGroup.equivIntOfUnique.apply_symm_apply (0 : ℤ)

private theorem equivInt_unit_mul (w₁ w₂ : FreeGroup Unit) :
    FreeGroup.equivIntOfUnique (w₁ * w₂) =
      FreeGroup.equivIntOfUnique w₁ + FreeGroup.equivIntOfUnique w₂ := by
  change Multiplicative.toAdd (FreeGroup.mulEquivIntOfUnique (α := Unit) (w₁ * w₂)) =
    Multiplicative.toAdd (FreeGroup.mulEquivIntOfUnique (α := Unit) w₁) +
    Multiplicative.toAdd (FreeGroup.mulEquivIntOfUnique (α := Unit) w₂)
  rw [map_mul, toAdd_mul]

/-- Authentic witness on `ℝ` covered by `FreeGroup Unit`-translates (`FreeGroup Unit ≃ ℤ`) of
`(-1, 1)`, i.e. intervals `(n - 1, n + 1)`, proving `SimplyConnectedSpace ℝ` via
`simplyConnectedSpace_of_directed_iUnion_isOpen`. -/
theorem simplyConnectedSpace_real_of_freeGroup_orbit_cover : SimplyConnectedSpace ℝ := by
  let U : ℕ → Set ℝ := fun k ↦
    ⋃ (w : FreeGroup Unit) (_ : (FreeGroup.equivIntOfUnique w).natAbs ≤ k),
      Ioo ((FreeGroup.equivIntOfUnique w : ℝ) - 1) ((FreeGroup.equivIntOfUnique w : ℝ) + 1)
  have hUeq : ∀ k : ℕ, U k = Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1) := fun k ↦ by
    ext x; simp only [U, mem_iUnion, mem_Ioo]; constructor
    · rintro ⟨w, hw, hx1, hx2⟩
      have h1 : -(k : ℤ) ≤ FreeGroup.equivIntOfUnique w ∧
          FreeGroup.equivIntOfUnique w ≤ (k : ℤ) := by omega
      have hr1 : -(k : ℝ) ≤ (FreeGroup.equivIntOfUnique w : ℝ) := by exact_mod_cast h1.1
      have hr2 : (FreeGroup.equivIntOfUnique w : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1.2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      let pick : ℤ := if x < -(k : ℝ) then -(k : ℤ) else if (k : ℝ) < x then (k : ℤ) else ⌊x⌋
      refine ⟨FreeGroup.equivIntOfUnique.symm pick, ?_, ?_⟩ <;>
        rw [FreeGroup.equivIntOfUnique.apply_symm_apply]
      · by_cases h1 : x < -(k : ℝ)
        · simp [pick, h1]
        · by_cases h2 : (k : ℝ) < x
          · simp [pick, h1, h2]
          · simp only [pick, h1, h2, ↓reduceIte]
            have hle : -(k : ℤ) ≤ ⌊x⌋ := by
              by_contra hlt'
              have : (⌊x⌋ : ℝ) + 1 ≤ -(k : ℝ) := by
                exact_mod_cast Int.add_one_le_of_lt (not_le.mp hlt')
              linarith [Int.lt_floor_add_one x]
            have hge : ⌊x⌋ ≤ (k : ℤ) := by
              exact_mod_cast (show (⌊x⌋ : ℝ) ≤ (k : ℝ) by linarith [Int.floor_le x])
            omega
      · by_cases h1 : x < -(k : ℝ)
        · simp only [pick, h1, ↓reduceIte]; push_cast; exact ⟨by linarith, by linarith⟩
        · by_cases h2 : (k : ℝ) < x
          · simp only [pick, h1, h2, ↓reduceIte]; push_cast; exact ⟨by linarith, by linarith⟩
          · simp only [pick, h1, h2, ↓reduceIte]
            exact ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩
  have hdir : Directed (· ⊆ ·) U := fun k₁ k₂ ↦ ⟨max k₁ k₂,
    fun _ hx ↦ let ⟨w, hl, hxw⟩ := mem_iUnion₂.mp hx
      mem_iUnion₂.mpr ⟨w, hl.trans (le_max_left k₁ k₂), hxw⟩,
    fun _ hx ↦ let ⟨w, hl, hxw⟩ := mem_iUnion₂.mp hx
      mem_iUnion₂.mpr ⟨w, hl.trans (le_max_right k₁ k₂), hxw⟩⟩
  have hsc : ∀ k, SimplyConnectedSpace (U k) := fun k ↦ by
    rw [hUeq k]
    have _ : ContractibleSpace ↥(Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1)) :=
      (convex_Ioo _ _).contractibleSpace ⟨0, by linarith [Nat.cast_nonneg (α := ℝ) k],
        by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    infer_instance
  have hcover : ⋃ k : ℕ, U k = univ := by
    ext x; simp only [U, mem_iUnion, mem_Ioo, mem_univ, iff_true]
    refine ⟨⌊x⌋.natAbs, FreeGroup.equivIntOfUnique.symm ⌊x⌋, ?_, ?_⟩ <;>
      rw [FreeGroup.equivIntOfUnique.apply_symm_apply]
    exact ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩
  exact simplyConnectedSpace_of_directed_iUnion_isOpen hdir (fun k ↦ hUeq k ▸ isOpen_Ioo) hsc hcover

/-- The open comb plane `ℝ² \ (ℤ × (-∞, 0])`: the Euclidean plane with downward vertical rays at
every integer abscissa removed. -/
def combPlane : Set (ℝ × ℝ) := {p | 0 < p.2 ∨ ∀ k : ℤ, p.1 ≠ (k : ℝ)}
@[simp, grind =] theorem mem_combPlane {p : ℝ × ℝ} :
    p ∈ combPlane ↔ 0 < p.2 ∨ ∀ k : ℤ, p.1 ≠ (k : ℝ) := Iff.rfl
/-- `combPlane` is nontrivial. -/
instance instNontrivialCombPlane : Nontrivial combPlane where
  exists_pair_ne := ⟨⟨(0, 1), Or.inl one_pos⟩, ⟨(1, 1), Or.inl one_pos⟩,
    fun h ↦ zero_ne_one (congrArg (fun p : combPlane ↦ p.val.1) h)⟩

@[instance_reducible]
private noncomputable def combPlaneAction : MulAction (FreeGroup Unit) combPlane where
  smul w p := ⟨(p.val.1 + (FreeGroup.equivIntOfUnique w : ℝ), p.val.2),
    p.property.imp id fun hx k hEq ↦ hx (k - FreeGroup.equivIntOfUnique w) (by push_cast; linarith)⟩
  one_smul p := Subtype.ext <| Prod.ext
    (by change p.val.1 + (FreeGroup.equivIntOfUnique (1 : FreeGroup Unit) : ℝ) = p.val.1
        rw [equivInt_unit_one]; simp) rfl
  mul_smul w₁ w₂ p := Subtype.ext <| Prod.ext
    (by change p.val.1 + (FreeGroup.equivIntOfUnique (w₁ * w₂) : ℝ) =
          p.val.1 + (FreeGroup.equivIntOfUnique w₂ : ℝ) + (FreeGroup.equivIntOfUnique w₁ : ℝ)
        rw [equivInt_unit_mul, Int.cast_add]; ring) rfl

/-- Authentic direct witness for `simplyConnectedSpace_of_freeGroup_orbit_cover`: the comb plane
`ℝ² \ (ℤ × (-∞, 0])` is simply connected via its `FreeGroup Unit`-orbit cover by translated
T-shaped charts `{y > 0} ∪ {0 < x < 1}` intersecting along `{y > 0}` for every nonzero power. -/
theorem simplyConnectedSpace_combPlane : SimplyConnectedSpace combPlane := by
  let _ : MulAction (FreeGroup Unit) combPlane := combPlaneAction
  have _ : ContinuousConstSMul (FreeGroup Unit) combPlane :=
    ⟨fun w ↦ Continuous.subtype_mk (((continuous_fst.comp continuous_subtypeVal).add
      continuous_const).prodMk (continuous_snd.comp continuous_subtypeVal)) _⟩
  let U₁ : Set combPlane := {p | 0 < p.val.2}
  let U₂ : Set combPlane := {p | 0 < p.val.1 ∧ p.val.1 < 1}
  have hU₁open : IsOpen U₁ :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)
  have hU₂open : IsOpen U₂ := (isOpen_lt continuous_const
    (continuous_fst.comp continuous_subtypeVal)).inter
    (isOpen_lt (continuous_fst.comp continuous_subtypeVal) continuous_const)
  have hU₁conv : Convex ℝ {p : ℝ × ℝ | 0 < p.2} := fun _ hx _ hy _ _ ha hb hab ↦
    convex_strict_combo ha hb hab hx hy
  have hU₂conv : Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} := fun x hx y hy a b ha hb hab ↦
    ⟨convex_strict_combo ha hb hab hx.1 hy.1, by
      have h := convex_strict_combo ha hb hab (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
      change a * x.1 + b * y.1 < 1; nlinarith⟩
  have hU₁sc : SimplyConnectedSpace U₁ := by
    have _ : ContractibleSpace ↥({p : ℝ × ℝ | 0 < p.2}) :=
      hU₁conv.contractibleSpace ⟨(0, 1), by norm_num⟩
    have hsub₁ : {p : ℝ × ℝ | 0 < p.2} ⊆ combPlane := fun _ hp ↦ Or.inl hp
    exact (homeomorphPreimageVal hsub₁).toHomotopyEquiv.simplyConnectedSpace
  have hU₂sc : SimplyConnectedSpace U₂ := by
    have _ : ContractibleSpace ↥({p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1}) :=
      hU₂conv.contractibleSpace ⟨(1 / 2, 0), by norm_num⟩
    have hsub₂ : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ⊆ combPlane := fun p hp ↦ Or.inr fun k hpk ↦ by
      have : (0 : ℤ) < k := Int.cast_pos.mp (hpk ▸ hp.1)
      have : k < 1 := by exact_mod_cast (hpk ▸ hp.2 : (k : ℝ) < 1)
      omega
    exact (homeomorphPreimageVal hsub₂).toHomotopyEquiv.simplyConnectedSpace
  have hV₀sc : SimplyConnectedSpace ↥(U₁ ∪ U₂) :=
    simplyConnectedSpace_union_of_isOpen hU₁open hU₂open hU₁sc hU₂sc <|
      ((hU₁conv.inter hU₂conv).isPathConnected ⟨(1 / 2, 1), by norm_num⟩).preimage_coe
        fun _ hp ↦ Or.inl hp.1
  have hsmul_fst : ∀ (m : ℤ) (q : combPlane),
      ((FreeGroup.of () ^ m • q : combPlane)).val.1 = q.val.1 + (m : ℝ) := fun m q ↦ by
    change q.val.1 + (FreeGroup.equivIntOfUnique (FreeGroup.of () ^ m) : ℝ) = q.val.1 + (m : ℝ)
    rw [show FreeGroup.equivIntOfUnique (FreeGroup.of () ^ m) = m from
      FreeGroup.equivIntOfUnique.apply_symm_apply m]
  have hcover : ⋃ w : FreeGroup Unit, w • (U₁ ∪ U₂) = univ := by
    ext p; simp only [mem_iUnion, mem_univ, iff_true]
    rcases p.property with hy | hx
    · exact ⟨1, p, Or.inl hy, one_smul _ _⟩
    · let n : ℤ := ⌊p.val.1⌋
      refine ⟨FreeGroup.of () ^ n, ⟨(p.val.1 - (n : ℝ), p.val.2),
        Or.inr fun k hEq ↦ hx (k + n) (by push_cast; linarith)⟩,
        Or.inr ⟨sub_pos.mpr (lt_of_le_of_ne (Int.floor_le p.val.1) (Ne.symm (hx n))),
          by linarith [Int.lt_floor_add_one p.val.1]⟩,
        Subtype.ext (Prod.ext (by rw [hsmul_fst]; ring) rfl)⟩
  have hCoreInter : ∀ (_ : Unit) (m : ℤ), m ≠ 0 →
      (FreeGroup.of () ^ m • (U₁ ∪ U₂)) ∩ (U₁ ∪ U₂) = U₁ := fun _ m hm ↦ by
    ext p; refine ⟨?_, fun hpY ↦ ⟨⟨⟨(p.val.1 - (m : ℝ), p.val.2), Or.inl hpY⟩, Or.inl hpY,
      Subtype.ext (Prod.ext (by rw [hsmul_fst]; ring) rfl)⟩, Or.inl hpY⟩⟩
    rintro ⟨⟨q, hq, hqp⟩, hpY | ⟨hp0, hp1⟩⟩
    · exact hpY
    · rcases hq with hqY | ⟨hq0, hq1⟩
      · have hyEq : ((FreeGroup.of () ^ m • q : combPlane)).val.2 = p.val.2 :=
          congrArg (fun r : combPlane ↦ r.val.2) hqp
        change 0 < p.val.2; rw [← hyEq]; exact hqY
      · exfalso
        have hxEq : q.val.1 + (m : ℝ) = p.val.1 := by rw [← hqp]; exact (hsmul_fst m q).symm
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · linarith [show (m : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt]
        · linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hgt]
  have hOverlap : ∀ w : FreeGroup Unit, (w • (U₁ ∪ U₂) ∩ (U₁ ∪ U₂)).Nonempty →
      w = 1 ∨ ∃ (a : Unit) (m : ℤ), m ≠ 0 ∧ w = FreeGroup.of a ^ m := fun w _ ↦ by
    let m : ℤ := FreeGroup.equivIntOfUnique w
    have hwm : w = FreeGroup.of () ^ m := (FreeGroup.equivIntOfUnique.symm_apply_apply w).symm
    exact if hm : m = 0 then Or.inl (by simp [hwm, hm]) else Or.inr ⟨(), m, hm, hwm⟩
  exact simplyConnectedSpace_of_freeGroup_orbit_cover (hU₁open.union hU₂open) hV₀sc hcover
    (fun _ ↦ U₁) (fun _ ↦ subset_union_left) (fun _ ↦ isPathConnected_of_sc hU₁sc)
    hCoreInter hOverlap

/-- The complex plane slit along the non-positive real ray: `{z : ℂ | 0 < z.re ∨ z.im ≠ 0}`. -/
def slitRightComplex : Set ℂ := {z | 0 < z.re ∨ z.im ≠ 0}
/-- The complex plane slit along the non-negative real ray: `{z : ℂ | z.re < 0 ∨ z.im ≠ 0}`. -/
def slitLeftComplex : Set ℂ := {z | z.re < 0 ∨ z.im ≠ 0}

@[simp, grind =] theorem mem_slitRightComplex {z : ℂ} :
    z ∈ slitRightComplex ↔ 0 < z.re ∨ z.im ≠ 0 := Iff.rfl
@[simp, grind =] theorem mem_slitLeftComplex {z : ℂ} :
    z ∈ slitLeftComplex ↔ z.re < 0 ∨ z.im ≠ 0 := Iff.rfl

theorem isOpen_slitRightComplex : IsOpen slitRightComplex :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)
theorem isOpen_slitLeftComplex : IsOpen slitLeftComplex :=
  (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- `slitRightComplex` is simply connected (star-convex at `1`). -/
theorem simplyConnectedSpace_slitRightComplex : SimplyConnectedSpace slitRightComplex := by
  have hstar : StarConvex ℝ (1 : ℂ) slitRightComplex := fun z hz a b ha hb hab ↦ by
    rcases hz with hre | him
    · left; rw [show (a • (1 : ℂ) + b • z).re = a * 1 + b * z.re by simp [Complex.real_smul]]
      exact convex_strict_combo ha hb hab one_pos hre
    · by_cases hb0 : b = 0
      · subst hb0; left; simp [show a = 1 by linarith]
      · right; rw [show (a • (1 : ℂ) + b • z).im = b * z.im by simp [Complex.real_smul]]
        exact mul_ne_zero hb0 him
  have _ : ContractibleSpace slitRightComplex := hstar.contractibleSpace ⟨1, Or.inl one_pos⟩
  infer_instance

/-- `slitLeftComplex` is simply connected (star-convex at `-1`). -/
theorem simplyConnectedSpace_slitLeftComplex : SimplyConnectedSpace slitLeftComplex := by
  have hstar : StarConvex ℝ (-1 : ℂ) slitLeftComplex := fun z hz a b ha hb hab ↦ by
    rcases hz with hre | him
    · left
      rw [show (a • (-1 : ℂ) + b • z).re = -(a * 1 + b * (-z.re)) by simp [Complex.real_smul]; ring]
      linarith [convex_strict_combo ha hb hab one_pos (neg_pos.mpr hre)]
    · by_cases hb0 : b = 0
      · subst hb0; left; simp [show a = 1 by linarith]
      · right; rw [show (a • (-1 : ℂ) + b • z).im = b * z.im by simp [Complex.real_smul]]
        exact mul_ne_zero hb0 him
  have _ : ContractibleSpace slitLeftComplex := hstar.contractibleSpace ⟨-1, Or.inl (by norm_num)⟩
  infer_instance

/-- Sharpness witness: `slitRightComplex ∩ slitLeftComplex = {z | z.im ≠ 0}` is not
path-connected. -/
theorem not_isPathConnected_slitRight_inter_slitLeft :
    ¬ IsPathConnected (slitRightComplex ∩ slitLeftComplex) := by
  intro hpc
  obtain ⟨γ, hγ⟩ := hpc.joinedIn (-Complex.I) ⟨Or.inr (by simp), Or.inr (by simp)⟩
    Complex.I ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩
  let f : ℝ → ℝ := fun t ↦ (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)).im
  have hfcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (Complex.continuous_im.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have h0mem : (0 : ℝ) ∈ Icc (f 0) (f 1) := by
    rw [show f 0 = -1 by simp [f, Set.projIcc_left], show f 1 = 1 by simp [f, Set.projIcc_right]]
    norm_num
  obtain ⟨t, _, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hfcont h0mem
  rcases hγ (Set.projIcc (0 : ℝ) 1 zero_le_one t) with ⟨hrePos | himNe, hreNeg | himNe'⟩
  · exact lt_asymm hrePos hreNeg
  · exact himNe' hft
  · exact himNe hft
  · exact himNe hft

/-- Sharpness witness: `slitRightComplex ∪ slitLeftComplex = ℂ \ {0}` is **not** simply connected
even though both summands are open and simply connected. -/
theorem not_simplyConnectedSpace_slitRight_union_slitLeft :
    ¬ SimplyConnectedSpace ↥(slitRightComplex ∪ slitLeftComplex) := by
  have hunion : slitRightComplex ∪ slitLeftComplex = (univ : Set ℂ) \ {0} := by
    ext z; simp only [mem_union, mem_slitRightComplex, mem_slitLeftComplex, mem_sdiff, mem_univ,
      mem_singleton_iff, true_and]
    refine ⟨by rintro ((h | h) | (h | h)) rfl <;> simp at h, fun hz ↦ ?_⟩
    by_cases him : z.im = 0
    · exact (lt_or_gt_of_ne fun hr ↦ hz (Complex.ext hr him)).elim
        (Or.inr ∘ Or.inl) (Or.inl ∘ Or.inl)
    · exact Or.inl (Or.inr him)
  exact hunion ▸ (starConvex_univ (0 : ℂ)).not_simplyConnectedSpace_diff_singleton one_pos
    (subset_univ _)

end Witnesses
