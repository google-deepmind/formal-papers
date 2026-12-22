module

public import PaperLib.Topology.Hyperspace.NonemptyCloseds

/-!
# Hit-and-Miss Hypertopologies on Nonempty Closed and Compact Subsets

This module equips `TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) and
`TopologicalSpace.NonemptyCompacts X` ($\mathcal{K}(X)$) with the lower Vietoris, upper Vietoris,
Vietoris, upper Fell, and Fell hypertopologies, induced closed-closure maps
`TopologicalSpace.NonemptyCloseds.map`, hit and miss families `hit` and `miss`, Fell basic
neighborhood extraction, continuity criteria, and $T_0$/$T_1$ separation theorems.

## Main declarations

- `TopologicalSpace.NonemptyCloseds.pair`, `TopologicalSpace.NonemptyCloseds.insert`,
  `TopologicalSpace.NonemptyCloseds.map`, `TopologicalSpace.NonemptyCompacts.toNonemptyCloseds`:
  $T_1$ pair/insert constructors, the induced map $\widetilde{f}(A) = \overline{f(A)}$, and the
  canonical inclusion from `NonemptyCompacts X` into `NonemptyCloseds X`.
- `TopologicalSpace.NonemptyCloseds.hit`, `TopologicalSpace.NonemptyCloseds.miss`: hit sets
  $Q^- = \{A \mid (A \cap Q).\mathrm{Nonempty}\}$ and miss sets
  $Q^+ = \{A \mid A \subseteq Q\}$ with Boolean duality and preimage laws.
- `TopologicalSpace.NonemptyCloseds.lowerVietoris`,
  `TopologicalSpace.NonemptyCloseds.upperVietoris`,
  `TopologicalSpace.NonemptyCloseds.vietoris`, `TopologicalSpace.NonemptyCloseds.upperFell`,
  `TopologicalSpace.NonemptyCloseds.fell`,
  `TopologicalSpace.NonemptyCloseds.exists_fellBasic_subset_of_isOpen`,
  `TopologicalSpace.NonemptyCloseds.t0Space_lowerVietoris`,
  `TopologicalSpace.NonemptyCloseds.t0Space_upperFell`,
  `TopologicalSpace.NonemptyCloseds.t0Space_upperVietoris`,
  `TopologicalSpace.NonemptyCloseds.t1Space_vietoris`,
  `TopologicalSpace.NonemptyCloseds.t1Space_fell`,
  `TopologicalSpace.NonemptyCompacts.lowerVietoris`,
  `TopologicalSpace.NonemptyCompacts.upperVietoris`,
  `TopologicalSpace.NonemptyCompacts.upperFell`, `TopologicalSpace.NonemptyCompacts.fell`:
  explicit non-instance hypertopologies, Fell basic neighborhoods, continuity criteria, and
  $T_0$/$T_1$ separation theorems.
- `TopologicalSpace.NonemptyCloseds.nontrivial_real`,
  `TopologicalSpace.NonemptyCloseds.unitInterval_hit_and_miss_real`: concrete nontriviality and
  evaluation witnesses on `ℝ`.

## References

* Victor Donjuán, Natalia Jonard-Pérez, Ananda López-Poo, *Some notes on induced functions and
  group actions on hyperspaces*, arXiv:2104.12904 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

/-! ### Part 1: Constructors and Induced Maps on `NonemptyCloseds` -/

namespace TopologicalSpace

namespace NonemptyCloseds

section Carrier
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[simp, grind =] theorem mem_toCloseds {x : X} {A : NonemptyCloseds X} :
    x ∈ A.toCloseds ↔ x ∈ A := Iff.rfl

@[simp, grind =] theorem toCloseds_inj {A B : NonemptyCloseds X} :
    A.toCloseds = B.toCloseds ↔ A = B := toCloseds_injective.eq_iff

@[simp, grind =] theorem singleton_inj [T1Space X] {x y : X} :
    singleton x = singleton y ↔ x = y := singleton_injective.eq_iff

/-- Closed pair `{x, y}` in `NonemptyCloseds X` when `X` is $T_1$. -/
@[expose]
def pair [T1Space X] (x y : X) : NonemptyCloseds X :=
  ⟨⟨{x, y}, isClosed_singleton.union isClosed_singleton⟩, Set.insert_nonempty x {y}⟩

/-- Definitional unfolding of `NonemptyCloseds.pair`. -/
theorem pair_def [T1Space X] (x y : X) :
    pair x y = ⟨⟨{x, y}, isClosed_singleton.union isClosed_singleton⟩, Set.insert_nonempty x {y}⟩ :=
  rfl

@[simp, grind =] theorem coe_pair [T1Space X] (x y : X) :
    ((pair x y : NonemptyCloseds X) : Set X) = {x, y} := rfl

@[simp, grind =] theorem mem_pair [T1Space X] {z x y : X} :
    z ∈ pair x y ↔ z = x ∨ z = y := Iff.rfl

/-- Inserting a point into a nonempty closed set in a $T_1$ space. -/
@[expose]
def insert [T1Space X] (x : X) (A : NonemptyCloseds X) : NonemptyCloseds X :=
  ⟨⟨Set.insert x A, isClosed_singleton.union A.isClosed⟩, Set.insert_nonempty x A⟩

/-- Definitional unfolding of `NonemptyCloseds.insert`. -/
theorem insert_def [T1Space X] (x : X) (A : NonemptyCloseds X) :
    insert x A = ⟨⟨Set.insert x A, isClosed_singleton.union A.isClosed⟩, Set.insert_nonempty x A⟩ :=
  rfl

@[simp, grind =] theorem coe_insert [T1Space X] (x : X) (A : NonemptyCloseds X) :
    ((insert x A : NonemptyCloseds X) : Set X) = Set.insert x A := rfl

@[simp, grind =] theorem mem_insert [T1Space X] {y x : X} {A : NonemptyCloseds X} :
    y ∈ insert x A ↔ y = x ∨ y ∈ A := Iff.rfl

/-- `NonemptyCloseds.pair x y` equals `singleton x ⊔ singleton y`. -/
theorem pair_eq_sup [T1Space X] (x y : X) : pair x y = singleton x ⊔ singleton y := by
  ext z; rfl

/-- When `X` is $T_1$ and nontrivial, `NonemptyCloseds X` is nontrivial. -/
instance instNontrivial [T1Space X] [Nontrivial X] : Nontrivial (NonemptyCloseds X) :=
  singleton_injective.nontrivial

/-- Induced map $\widetilde{f} : \mathrm{CL}(X) \to \mathrm{CL}(Y)$ sending $A$ to
$\overline{f(A)}$. -/
@[expose]
def map (f : X → Y) (A : NonemptyCloseds X) : NonemptyCloseds Y :=
  ⟨⟨closure (f '' A), isClosed_closure⟩, (A.nonempty.image f).mono subset_closure⟩

/-- Definitional unfolding of `NonemptyCloseds.map`. -/
theorem map_def (f : X → Y) (A : NonemptyCloseds X) :
    map f A = ⟨⟨closure (f '' A), isClosed_closure⟩, (A.nonempty.image f).mono subset_closure⟩ :=
  rfl

@[simp, grind =] theorem coe_map (f : X → Y) (A : NonemptyCloseds X) :
    ((map f A : NonemptyCloseds Y) : Set Y) = closure (f '' A) := rfl

@[simp, grind =] theorem map_singleton [T1Space X] [T1Space Y] (f : X → Y) (x : X) :
    map f (singleton x) = singleton (f x) := by ext y; simp

/-- When `f` is a closed map, `NonemptyCloseds.map f A` has carrier `f '' A`. -/
theorem map_eq_image {f : X → Y} (hf : IsClosedMap f) (A : NonemptyCloseds X) :
    ((map f A : NonemptyCloseds Y) : Set Y) = f '' A := by
  rw [coe_map, (hf (A : Set X) A.isClosed).closure_eq]

@[simp, grind =] theorem map_const [T1Space Y] (y : Y) (A : NonemptyCloseds X) :
    map (Function.const X y) A = singleton y := by
  ext z
  have himg : Function.const X y '' (A : Set X) = {y} := A.nonempty.image_const y
  rw [coe_map, himg, isClosed_singleton.closure_eq, coe_singleton]

@[simp, grind =] theorem map_id (A : NonemptyCloseds X) : map id A = A := by
  ext x; simp [A.isClosed.closure_eq]

/-- Functoriality of `NonemptyCloseds.map` when the outer map `g` is continuous. -/
theorem map_comp {g : Y → Z} (hg : Continuous g) (f : X → Y) (A : NonemptyCloseds X) :
    map (g ∘ f) A = map g (map f A) := by
  apply NonemptyCloseds.ext
  simp only [coe_map, Set.image_comp]
  exact Set.Subset.antisymm
    (closure_mono (Set.image_mono subset_closure))
    (closure_minimal (image_closure_subset_closure_image hg) isClosed_closure)

end Carrier

end NonemptyCloseds

namespace NonemptyCompacts

section ToNonemptyCloseds
variable {X : Type*} [TopologicalSpace X]

/-- Canonical injection from `NonemptyCompacts X` into `NonemptyCloseds X` when `X` is Hausdorff. -/
@[expose]
def toNonemptyCloseds [T2Space X] (K : NonemptyCompacts X) : NonemptyCloseds X :=
  NonemptyCloseds.ofNonemptyCompacts K

/-- Definitional unfolding of `NonemptyCompacts.toNonemptyCloseds`. -/
theorem toNonemptyCloseds_def [T2Space X] (K : NonemptyCompacts X) :
    K.toNonemptyCloseds = ⟨K.toCloseds, K.nonempty⟩ := rfl

/-- `NonemptyCompacts.toNonemptyCloseds` agrees with `NonemptyCloseds.ofNonemptyCompacts`. -/
theorem toNonemptyCloseds_eq_ofNonemptyCompacts [T2Space X] (K : NonemptyCompacts X) :
    K.toNonemptyCloseds = NonemptyCloseds.ofNonemptyCompacts K := rfl

@[simp, grind =] theorem coe_toNonemptyCloseds [T2Space X] (K : NonemptyCompacts X) :
    (K.toNonemptyCloseds : Set X) = K := rfl

@[simp, grind =] theorem mem_toNonemptyCloseds [T2Space X] {x : X} {K : NonemptyCompacts X} :
    x ∈ K.toNonemptyCloseds ↔ x ∈ K := Iff.rfl

/-- `NonemptyCompacts.toNonemptyCloseds` is injective. -/
theorem toNonemptyCloseds_injective [T2Space X] :
    Function.Injective (toNonemptyCloseds (X := X)) :=
  fun _ _ h ↦ NonemptyCompacts.ext (congrArg (SetLike.coe : NonemptyCloseds X → Set X) h)

@[simp, grind =] theorem toNonemptyCloseds_inj [T2Space X] {K L : NonemptyCompacts X} :
    K.toNonemptyCloseds = L.toNonemptyCloseds ↔ K = L := toNonemptyCloseds_injective.eq_iff

@[simp, grind =] theorem toNonemptyCloseds_singleton [T2Space X] (x : X) :
    ({x} : NonemptyCompacts X).toNonemptyCloseds = NonemptyCloseds.singleton x := rfl

end ToNonemptyCloseds

end NonemptyCompacts

/-! ### Part 2: Hit and Miss Sets and Hypertopologies -/

namespace NonemptyCloseds

section HitAndMiss
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The hit set $Q^- = \{A \in \mathrm{CL}(X) \mid (A \cap Q).\mathrm{Nonempty}\}$. -/
@[expose]
def hit (Q : Set X) : Set (NonemptyCloseds X) := lower Q

/-- Definitional unfolding of `NonemptyCloseds.hit`. -/
theorem hit_def (Q : Set X) : hit Q = {A : NonemptyCloseds X | ((A : Set X) ∩ Q).Nonempty} := rfl

/-- `NonemptyCloseds.hit Q` coincides with `NonemptyCloseds.lower Q`. -/
theorem hit_eq_lower (Q : Set X) : hit Q = lower Q := rfl

@[simp, grind =] theorem mem_hit {Q : Set X} {A : NonemptyCloseds X} :
    A ∈ hit Q ↔ ((A : Set X) ∩ Q).Nonempty := Iff.rfl

/-- The miss set $Q^+ = \{A \in \mathrm{CL}(X) \mid A \subseteq Q\}$. -/
@[expose]
def miss (Q : Set X) : Set (NonemptyCloseds X) := upper Q

/-- Definitional unfolding of `NonemptyCloseds.miss`. -/
theorem miss_def (Q : Set X) : miss Q = {A : NonemptyCloseds X | (A : Set X) ⊆ Q} := rfl

/-- `NonemptyCloseds.miss Q` coincides with `NonemptyCloseds.upper Q`. -/
theorem miss_eq_upper (Q : Set X) : miss Q = upper Q := rfl

@[simp, grind =] theorem mem_miss {Q : Set X} {A : NonemptyCloseds X} :
    A ∈ miss Q ↔ (A : Set X) ⊆ Q := Iff.rfl

@[simp, grind =] theorem miss_inter (Q₁ Q₂ : Set X) : miss (Q₁ ∩ Q₂) = miss Q₁ ∩ miss Q₂ := by
  ext A; simp [Set.subset_inter_iff]

/-- `miss` turns indexed intersections into indexed intersections. -/
theorem miss_iInter {ι : Sort*} (Q : ι → Set X) : miss (⋂ i, Q i) = ⋂ i, miss (Q i) := by
  ext A; simp [Set.subset_iInter_iff]

@[simp, grind =] theorem hit_union (Q₁ Q₂ : Set X) : hit (Q₁ ∪ Q₂) = hit Q₁ ∪ hit Q₂ := by
  ext A; simp [Set.inter_union_distrib_left, Set.union_nonempty]

/-- `hit` turns indexed unions into indexed unions. -/
theorem hit_iUnion {ι : Sort*} (Q : ι → Set X) : hit (⋃ i, Q i) = ⋃ i, hit (Q i) := by
  ext A; simp only [mem_hit, Set.mem_iUnion]
  exact ⟨fun ⟨x, hxA, hxU⟩ ↦ let ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU; ⟨i, x, hxA, hxi⟩,
    fun ⟨i, x, hxA, hxi⟩ ↦ ⟨x, hxA, Set.mem_iUnion.mpr ⟨i, hxi⟩⟩⟩

@[simp, grind =] theorem compl_miss (Q : Set X) : (miss Q)ᶜ = hit Qᶜ := by
  ext A; simp [Set.not_subset, Set.Nonempty]

@[simp, grind =] theorem compl_hit (Q : Set X) : (hit Q)ᶜ = miss Qᶜ := by
  ext A; simp [Set.Nonempty, Set.subset_def]

@[simp, grind =] theorem miss_univ : miss (Set.univ : Set X) = Set.univ := by ext A; simp

@[simp, grind =] theorem hit_empty : hit (∅ : Set X) = ∅ := by ext A; simp

@[simp, grind =] theorem hit_univ : hit (Set.univ : Set X) = Set.univ := by
  ext A; simpa using A.nonempty

@[simp, grind =] theorem miss_empty : miss (∅ : Set X) = ∅ := by
  ext A
  simp only [mem_miss, Set.subset_empty_iff, Set.mem_empty_iff_false, iff_false]
  exact A.nonempty.ne_empty

/-- Monotonicity of `NonemptyCloseds.miss`. -/
theorem miss_mono {Q₁ Q₂ : Set X} (h : Q₁ ⊆ Q₂) : miss Q₁ ⊆ miss Q₂ := fun _ hA ↦ hA.trans h

/-- Monotonicity of `NonemptyCloseds.hit`. -/
theorem hit_mono {Q₁ Q₂ : Set X} (h : Q₁ ⊆ Q₂) : hit Q₁ ⊆ hit Q₂ :=
  fun _ ⟨x, hxA, hxQ⟩ ↦ ⟨x, hxA, h hxQ⟩

@[simp, grind =] theorem preimage_singleton_hit [T1Space X] (Q : Set X) :
    (singleton : X → NonemptyCloseds X) ⁻¹' hit Q = Q := by ext x; simp

@[simp, grind =] theorem preimage_singleton_miss [T1Space X] (Q : Set X) :
    (singleton : X → NonemptyCloseds X) ⁻¹' miss Q = Q := by ext x; simp

@[simp, grind =]
theorem preimage_map_hit {f : X → Y} (_ : Continuous f) {U : Set Y} (hU : IsOpen U) :
    map f ⁻¹' hit U = hit (f ⁻¹' U) := by
  ext A; simp only [Set.mem_preimage, mem_hit, coe_map]
  constructor
  · rintro ⟨y, hy_cl, hyU⟩
    obtain ⟨z, hzU, x, hxA, rfl⟩ := mem_closure_iff.mp hy_cl U hU hyU
    exact ⟨x, hxA, hzU⟩
  · rintro ⟨x, hxA, hxU⟩
    exact ⟨f x, subset_closure (Set.mem_image_of_mem f hxA), hxU⟩

@[simp, grind =]
theorem preimage_map_miss_of_isClosedMap {f : X → Y} (hf : IsClosedMap f) (Q : Set Y) :
    map f ⁻¹' miss Q = miss (f ⁻¹' Q) := by
  ext A; simp only [Set.mem_preimage, mem_miss, map_eq_image hf, Set.image_subset_iff]

end HitAndMiss

section Hypertopologies
variable (X : Type*) [TopologicalSpace X]

/-- The **lower Vietoris topology** $\tau_{V^-}$ on `NonemptyCloseds X`, generated by hit sets
$U^-$ for open $U \subseteq X$. -/
@[expose, instance_reducible]
def lowerVietoris : TopologicalSpace (NonemptyCloseds X) :=
  .generateFrom (hit '' {U : Set X | IsOpen U})

/-- The **upper Vietoris topology** $\tau_{V^+}$ on `NonemptyCloseds X`, generated by miss sets
$U^+$ for open $U \subseteq X$. -/
@[expose, instance_reducible]
def upperVietoris : TopologicalSpace (NonemptyCloseds X) :=
  .generateFrom (miss '' {U : Set X | IsOpen U})

/-- The **Vietoris topology** $\tau_V$ on `NonemptyCloseds X`, the join of `lowerVietoris X` and
`upperVietoris X`. -/
@[expose, instance_reducible]
def vietoris : TopologicalSpace (NonemptyCloseds X) :=
  lowerVietoris X ⊓ upperVietoris X

/-- The **upper Fell topology** $\tau_{F^+}$ on `NonemptyCloseds X`, generated by complements of
compact miss sets $(X \setminus K)^+$ for compact $K \subseteq X$. -/
@[expose, instance_reducible]
def upperFell : TopologicalSpace (NonemptyCloseds X) :=
  .generateFrom ((fun K ↦ miss Kᶜ) '' {K : Set X | IsCompact K})

/-- The **Fell topology** $\tau_F$ on `NonemptyCloseds X`, the join of `lowerVietoris X` and
`upperFell X`. -/
@[expose, instance_reducible]
def fell : TopologicalSpace (NonemptyCloseds X) :=
  lowerVietoris X ⊓ upperFell X

/-- Definitional unfolding of `NonemptyCloseds.lowerVietoris`. -/
theorem lowerVietoris_def :
    lowerVietoris X = .generateFrom (hit '' {U : Set X | IsOpen U}) := rfl

/-- Definitional unfolding of `NonemptyCloseds.upperVietoris`. -/
theorem upperVietoris_def :
    upperVietoris X = .generateFrom (miss '' {U : Set X | IsOpen U}) := rfl

/-- Definitional unfolding of `NonemptyCloseds.vietoris`. -/
theorem vietoris_def :
    vietoris X = lowerVietoris X ⊓ upperVietoris X := rfl

/-- Definitional unfolding of `NonemptyCloseds.upperFell`. -/
theorem upperFell_def :
    upperFell X = .generateFrom ((fun K ↦ miss Kᶜ) '' {K : Set X | IsCompact K}) := rfl

/-- Definitional unfolding of `NonemptyCloseds.fell`. -/
theorem fell_def :
    fell X = lowerVietoris X ⊓ upperFell X := rfl

variable {X}

/-- Generator formula for `NonemptyCloseds.vietoris`. -/
theorem vietoris_eq_generateFrom :
    vietoris X =
      .generateFrom ((hit '' {U : Set X | IsOpen U}) ∪ (miss '' {U : Set X | IsOpen U})) := by
  rw [vietoris, lowerVietoris, upperVietoris, generateFrom_union]

/-- On `NonemptyCloseds X`, the Vietoris topology coincides with the topology induced by
`SetLike.coe : NonemptyCloseds X → Set X` from Mathlib's `TopologicalSpace.vietoris X`. -/
theorem vietoris_eq_induced_set :
    vietoris X = (TopologicalSpace.vietoris X).induced ((↑) : NonemptyCloseds X → Set X) := by
  rw [vietoris_eq_generateFrom, TopologicalSpace.vietoris, induced_generateFrom_eq,
    Set.image_union, Set.image_image, Set.image_image, Set.union_comm]
  rfl

/-- `NonemptyCloseds.vietoris X` is finer than `NonemptyCloseds.lowerVietoris X`. -/
theorem vietoris_le_lowerVietoris : vietoris X ≤ lowerVietoris X := inf_le_left

/-- `NonemptyCloseds.vietoris X` is finer than `NonemptyCloseds.upperVietoris X`. -/
theorem vietoris_le_upperVietoris : vietoris X ≤ upperVietoris X := inf_le_right

/-- Generator formula for `NonemptyCloseds.fell`. -/
theorem fell_eq_generateFrom :
    fell X = .generateFrom ((hit '' {U : Set X | IsOpen U}) ∪
      ((fun K ↦ miss Kᶜ) '' {K : Set X | IsCompact K})) := by
  rw [fell, lowerVietoris, upperFell, generateFrom_union]

/-- On `NonemptyCloseds X`, the Fell topology coincides with the topology induced from
`ChabautyCloseds X` along `toChabautyCloseds`. -/
theorem fell_eq_induced_toChabautyCloseds :
    fell X = (inferInstance : TopologicalSpace (ChabautyCloseds X)).induced toChabautyCloseds := by
  rw [fell_eq_generateFrom, ChabautyCloseds.topologicalSpace_eq_generateFrom,
    ChabautyCloseds.chabautySubbasis_def, induced_generateFrom_eq, Set.image_union]
  congr 1
  ext T
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩)
    · refine Or.inr ⟨ChabautyCloseds.chabautyHit U, ⟨U, hU, rfl⟩, ?_⟩
      ext A; rfl
    · refine Or.inl ⟨ChabautyCloseds.chabautyMiss K, ⟨K, hK, rfl⟩, ?_⟩
      ext A; simp [Set.subset_compl_iff_disjoint_right]
  · rintro (⟨S, ⟨K, hK, rfl⟩, rfl⟩ | ⟨S, ⟨U, hU, rfl⟩, rfl⟩)
    · refine Or.inr ⟨K, hK, ?_⟩
      ext A; simp [Set.subset_compl_iff_disjoint_right]
    · refine Or.inl ⟨U, hU, ?_⟩
      ext A; rfl

/-- The Fell subspace topology on `FellSubspace Δ` coincides with the subspace topology induced
from `NonemptyCloseds.fell X` along `FellSubspace.val`. -/
theorem FellSubspace.topologicalSpace_eq_induced_val {Δ : Set (NonemptyCloseds X)} :
    (inferInstance : TopologicalSpace (FellSubspace Δ)) = (fell X).induced FellSubspace.val := by
  rw [fell_eq_induced_toChabautyCloseds, induced_compose]
  rfl

/-- `NonemptyCloseds.fell X` is finer than `NonemptyCloseds.lowerVietoris X`. -/
theorem fell_le_lowerVietoris : fell X ≤ lowerVietoris X := inf_le_left

/-- `NonemptyCloseds.fell X` is finer than `NonemptyCloseds.upperFell X`. -/
theorem fell_le_upperFell : fell X ≤ upperFell X := inf_le_right

/-- On a Hausdorff space, the Vietoris topology is finer than the Fell topology. -/
theorem vietoris_le_fell [T2Space X] : vietoris X ≤ fell X := by
  refine inf_le_inf_left (lowerVietoris X) ?_
  rw [upperFell, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨K, hK, rfl⟩
  exact isOpen_generateFrom_of_mem ⟨Kᶜ, hK.isClosed.isOpen_compl, rfl⟩

/-- On a Hausdorff space, `upperVietoris X` is finer than `upperFell X`. -/
theorem upperVietoris_le_upperFell [T2Space X] : upperVietoris X ≤ upperFell X := by
  rw [upperFell, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨K, hK, rfl⟩
  exact isOpen_generateFrom_of_mem ⟨Kᶜ, hK.isClosed.isOpen_compl, rfl⟩

/-- Hit sets `hit U` are open in `lowerVietoris X` for open `U`. -/
theorem isOpen_lowerVietoris_hit {U : Set X} (hU : IsOpen U) :
    IsOpen[lowerVietoris X] (hit U) := isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩

/-- Miss sets `miss U` are open in `upperVietoris X` for open `U`. -/
theorem isOpen_upperVietoris_miss {U : Set X} (hU : IsOpen U) :
    IsOpen[upperVietoris X] (miss U) := isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩

/-- Compact-complement miss sets `miss Kᶜ` are open in `upperFell X` for compact `K`. -/
theorem isOpen_upperFell_miss_compl {K : Set X} (hK : IsCompact K) :
    IsOpen[upperFell X] (miss Kᶜ) := isOpen_generateFrom_of_mem ⟨K, hK, rfl⟩

/-- Hit sets `hit U` are open in `fell X` for open `U`. -/
theorem isOpen_fell_hit {U : Set X} (hU : IsOpen U) : IsOpen[fell X] (hit U) :=
  fell_le_lowerVietoris _ (isOpen_lowerVietoris_hit hU)

/-- Compact-complement miss sets `miss Kᶜ` are open in `fell X` for compact `K`. -/
theorem isOpen_fell_miss_compl {K : Set X} (hK : IsCompact K) : IsOpen[fell X] (miss Kᶜ) :=
  fell_le_upperFell _ (isOpen_upperFell_miss_compl hK)

private lemma sInter_finite_fellSubbasis {f : Set (Set (NonemptyCloseds X))} (hf : f.Finite)
    (hsub : f ⊆ (hit '' {U : Set X | IsOpen U}) ∪
      ((fun K ↦ miss Kᶜ) '' {K : Set X | IsCompact K})) :
    ∃ (K : Set X) (n : ℕ) (V : Fin n → Set X),
      IsCompact K ∧ (∀ i, IsOpen (V i)) ∧ ⋂₀ f = miss Kᶜ ∩ ⋂ i, hit (V i) := by
  induction f, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅, 0, Fin.elim0, isCompact_empty, fun i ↦ i.elim0, by simp⟩
  | @insert S f _ _ ih =>
    obtain ⟨K, n, V, hK, hV, hEq⟩ := ih (subset_trans (Set.subset_insert S f) hsub)
    rcases hsub (Set.mem_insert S f) with ⟨U₀, hU₀, rfl⟩ | ⟨K₀, hK₀, rfl⟩
    · refine ⟨K, n + 1, Fin.cons U₀ V, hK, Fin.cons hU₀ hV, ?_⟩
      rw [Set.sInter_insert, hEq]; ext A; simp [Fin.forall_fin_succ, and_left_comm]
    · refine ⟨K₀ ∪ K, n, V, hK₀.union hK, hV, ?_⟩
      rw [Set.sInter_insert, hEq]; ext A
      simp only [Set.mem_inter_iff, mem_miss, Set.subset_compl_iff_disjoint_right,
        Set.disjoint_union_right]
      tauto

/-- **Fell basic neighborhood theorem**: every open neighborhood `O` of `A` in
`NonemptyCloseds.fell` contains a basic Fell set `(miss Kᶜ) ∩ ⋂ i, hit (V i)` around `A`, with
`K` compact and each `V i` open. -/
theorem exists_fellBasic_subset_of_isOpen {O : Set (NonemptyCloseds X)}
    (hO : IsOpen[fell X] O) {A : NonemptyCloseds X} (hAO : A ∈ O) :
    ∃ (K : Set X) (n : ℕ) (V : Fin n → Set X),
      IsCompact K ∧ (∀ i, IsOpen (V i)) ∧
        A ∈ miss Kᶜ ∩ ⋂ i, hit (V i) ∧ miss Kᶜ ∩ ⋂ i, hit (V i) ⊆ O := by
  have hsub := @isTopologicalBasis_of_subbasis _ (fell X) _ fell_eq_generateFrom
  obtain ⟨B, ⟨f, ⟨hffin, hfsub⟩, rfl⟩, hAB, hBO⟩ :=
    @IsTopologicalBasis.exists_subset_of_mem_open _ (fell X) _ hsub A O hAO hO
  obtain ⟨K, n, V, hK, hV, hEq⟩ := sInter_finite_fellSubbasis hffin hfsub
  exact ⟨K, n, V, hK, hV, hEq ▸ hAB, hEq ▸ hBO⟩

/-- Continuity criterion into `NonemptyCloseds.lowerVietoris`. -/
theorem continuous_lowerVietoris_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCloseds X} :
    Continuous[‹TopologicalSpace Z›, lowerVietoris X] φ ↔
      ∀ U : Set X, IsOpen U → IsOpen (φ ⁻¹' hit U) := by
  rw [lowerVietoris, continuous_generateFrom_iff]
  exact ⟨fun h U hU ↦ h _ ⟨U, hU, rfl⟩, by rintro h _ ⟨U, hU, rfl⟩; exact h U hU⟩

/-- Continuity criterion into `NonemptyCloseds.upperVietoris`. -/
theorem continuous_upperVietoris_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCloseds X} :
    Continuous[‹TopologicalSpace Z›, upperVietoris X] φ ↔
      ∀ U : Set X, IsOpen U → IsOpen (φ ⁻¹' miss U) := by
  rw [upperVietoris, continuous_generateFrom_iff]
  exact ⟨fun h U hU ↦ h _ ⟨U, hU, rfl⟩, by rintro h _ ⟨U, hU, rfl⟩; exact h U hU⟩

/-- Continuity criterion into `NonemptyCloseds.vietoris`. -/
theorem continuous_vietoris_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCloseds X} :
    Continuous[‹TopologicalSpace Z›, vietoris X] φ ↔
      Continuous[‹TopologicalSpace Z›, lowerVietoris X] φ ∧
        Continuous[‹TopologicalSpace Z›, upperVietoris X] φ := by
  rw [vietoris, continuous_iff_coinduced_le, le_inf_iff, continuous_iff_coinduced_le,
    continuous_iff_coinduced_le]

/-- Continuity criterion into `NonemptyCloseds.upperFell`. -/
theorem continuous_upperFell_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCloseds X} :
    Continuous[‹TopologicalSpace Z›, upperFell X] φ ↔
      ∀ K : Set X, IsCompact K → IsOpen (φ ⁻¹' miss Kᶜ) := by
  rw [upperFell, continuous_generateFrom_iff]
  exact ⟨fun h K hK ↦ h _ ⟨K, hK, rfl⟩, by rintro h _ ⟨K, hK, rfl⟩; exact h K hK⟩

/-- Continuity criterion into `NonemptyCloseds.fell`. -/
theorem continuous_fell_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCloseds X} :
    Continuous[‹TopologicalSpace Z›, fell X] φ ↔
      Continuous[‹TopologicalSpace Z›, lowerVietoris X] φ ∧
        Continuous[‹TopologicalSpace Z›, upperFell X] φ := by
  rw [fell, continuous_iff_coinduced_le, le_inf_iff, continuous_iff_coinduced_le,
    continuous_iff_coinduced_le]

/-- Unconditionally, `NonemptyCloseds.lowerVietoris X` is a $T_0$ space. -/
theorem t0Space_lowerVietoris : @T0Space (NonemptyCloseds X) (lowerVietoris X) := by
  let _ := lowerVietoris X
  refine ⟨fun A B hAB ↦ ?_⟩
  have hsub : ∀ C D : NonemptyCloseds X, Inseparable C D → (C : Set X) ⊆ D := fun C D hCD x hxC ↦
    by_contra fun hxD ↦
      have hmemD := (hCD.mem_open_iff (isOpen_lowerVietoris_hit D.isClosed.isOpen_compl)).mp
        ⟨x, hxC, hxD⟩
      hmemD.choose_spec.2 hmemD.choose_spec.1
  exact NonemptyCloseds.ext (Set.Subset.antisymm (hsub A B hAB) (hsub B A hAB.symm))

/-- Unconditionally, `NonemptyCloseds.upperFell X` is a $T_0$ space. -/
theorem t0Space_upperFell : @T0Space (NonemptyCloseds X) (upperFell X) := by
  let _ := upperFell X
  refine ⟨fun A B hAB ↦ ?_⟩
  have hsub : ∀ C D : NonemptyCloseds X, Inseparable C D → (C : Set X) ⊆ D := fun C D hCD x hxC ↦
    by_contra fun hxD ↦
      ((hCD.mem_open_iff (s := miss ({x} : Set X)ᶜ)
          (isOpen_upperFell_miss_compl isCompact_singleton)).mpr
        (fun _ hyD hxy ↦ hxD (Set.mem_singleton_iff.mp hxy ▸ hyD))) hxC rfl
  exact NonemptyCloseds.ext (Set.Subset.antisymm (hsub A B hAB) (hsub B A hAB.symm))

/-- When `X` is $T_1$, `NonemptyCloseds.upperVietoris X` is a $T_0$ space. -/
theorem t0Space_upperVietoris [T1Space X] : @T0Space (NonemptyCloseds X) (upperVietoris X) := by
  let _ := upperVietoris X
  refine ⟨fun A B hAB ↦ ?_⟩
  have hsub : ∀ C D : NonemptyCloseds X, Inseparable C D → (C : Set X) ⊆ D := fun C D hCD x hxC ↦
    by_contra fun hxD ↦
      ((hCD.mem_open_iff (s := miss ({x} : Set X)ᶜ)
          (isOpen_upperVietoris_miss isClosed_singleton.isOpen_compl)).mpr
        (fun _ hyD hxy ↦ hxD (Set.mem_singleton_iff.mp hxy ▸ hyD))) hxC rfl
  exact NonemptyCloseds.ext (Set.Subset.antisymm (hsub A B hAB) (hsub B A hAB.symm))

/-- When `X` is $T_1$, `NonemptyCloseds.vietoris X` is a $T_1$ space. -/
theorem t1Space_vietoris [T1Space X] : @T1Space (NonemptyCloseds X) (vietoris X) := by
  let _ := vietoris X
  rw [t1Space_iff_exists_open]
  intro A B hne
  by_cases hsub : (A : Set X) ⊆ B
  · obtain ⟨x, hxB, hxA⟩ := Set.not_subset_iff_exists_mem_notMem.mp
      fun hBA ↦ hne (NonemptyCloseds.ext (Set.Subset.antisymm hsub hBA))
    exact ⟨miss ({x} : Set X)ᶜ, vietoris_le_upperVietoris _
      (isOpen_upperVietoris_miss isClosed_singleton.isOpen_compl),
      fun _ hyA hxy ↦ hxA (Set.mem_singleton_iff.mp hxy ▸ (hyA : _ ∈ (A : Set X))),
      fun hB ↦ hB hxB rfl⟩
  · obtain ⟨x, hxA, hxB⟩ := Set.not_subset_iff_exists_mem_notMem.mp hsub
    exact ⟨hit (B : Set X)ᶜ, vietoris_le_lowerVietoris _
      (isOpen_lowerVietoris_hit B.isClosed.isOpen_compl), ⟨x, hxA, hxB⟩,
      fun ⟨_, hyB, hyB'⟩ ↦ hyB' hyB⟩

/-- For any topological space `X`, `NonemptyCloseds.fell X` is a $T_1$ space. -/
theorem t1Space_fell : @T1Space (NonemptyCloseds X) (fell X) := by
  let _ := fell X
  rw [t1Space_iff_exists_open]
  intro A B hne
  by_cases hsub : (A : Set X) ⊆ B
  · obtain ⟨x, hxB, hxA⟩ := Set.not_subset_iff_exists_mem_notMem.mp
      fun hBA ↦ hne (NonemptyCloseds.ext (Set.Subset.antisymm hsub hBA))
    exact ⟨miss ({x} : Set X)ᶜ, isOpen_fell_miss_compl isCompact_singleton,
      fun _ hyA hxy ↦ hxA (Set.mem_singleton_iff.mp hxy ▸ (hyA : _ ∈ (A : Set X))),
      fun hB ↦ hB hxB rfl⟩
  · obtain ⟨x, hxA, hxB⟩ := Set.not_subset_iff_exists_mem_notMem.mp hsub
    exact ⟨hit (B : Set X)ᶜ, isOpen_fell_hit B.isClosed.isOpen_compl, ⟨x, hxA, hxB⟩,
      fun ⟨_, hyB, hyB'⟩ ↦ hyB' hyB⟩

end Hypertopologies
end NonemptyCloseds

namespace NonemptyCompacts
section Hypertopologies
variable (X : Type*) [TopologicalSpace X]

/-- The **lower Vietoris topology** on `NonemptyCompacts X`, induced from `Set X`. -/
@[expose, instance_reducible] def lowerVietoris : TopologicalSpace (NonemptyCompacts X) :=
  .induced ((↑) : NonemptyCompacts X → Set X)
    (.generateFrom ((fun V ↦ {s : Set X | (s ∩ V).Nonempty}) '' {V : Set X | IsOpen V}))

/-- The **upper Vietoris topology** on `NonemptyCompacts X`, induced from `Set X`. -/
@[expose, instance_reducible] def upperVietoris : TopologicalSpace (NonemptyCompacts X) :=
  .induced ((↑) : NonemptyCompacts X → Set X)
    (.generateFrom (Set.powerset '' {U : Set X | IsOpen U}))

/-- The **upper Fell topology** on `NonemptyCompacts X`, induced from `Set X`. -/
@[expose, instance_reducible] def upperFell : TopologicalSpace (NonemptyCompacts X) :=
  .induced ((↑) : NonemptyCompacts X → Set X)
    (.generateFrom ((fun K ↦ Set.powerset Kᶜ) '' {K : Set X | IsCompact K}))

/-- The **Fell topology** on `NonemptyCompacts X`, the join of `lowerVietoris X` and
`upperFell X`. -/
@[expose, instance_reducible] def fell : TopologicalSpace (NonemptyCompacts X) :=
  lowerVietoris X ⊓ upperFell X

/-- Definitional unfolding of `NonemptyCompacts.lowerVietoris`. -/
theorem lowerVietoris_def :
    lowerVietoris X = .induced ((↑) : NonemptyCompacts X → Set X)
      (.generateFrom ((fun V ↦ {s : Set X | (s ∩ V).Nonempty}) '' {V : Set X | IsOpen V})) := rfl

/-- Definitional unfolding of `NonemptyCompacts.upperVietoris`. -/
theorem upperVietoris_def :
    upperVietoris X = .induced ((↑) : NonemptyCompacts X → Set X)
      (.generateFrom (Set.powerset '' {U : Set X | IsOpen U})) := rfl

/-- Definitional unfolding of `NonemptyCompacts.upperFell`. -/
theorem upperFell_def :
    upperFell X = .induced ((↑) : NonemptyCompacts X → Set X)
      (.generateFrom ((fun K ↦ Set.powerset Kᶜ) '' {K : Set X | IsCompact K})) := rfl

/-- Definitional unfolding of `NonemptyCompacts.fell`. -/
theorem fell_def :
    fell X = lowerVietoris X ⊓ upperFell X := rfl

variable {X}

/-- `NonemptyCompacts.lowerVietoris X ⊓ NonemptyCompacts.upperVietoris X` equals Mathlib's
Vietoris topology `NonemptyCompacts.topology`. -/
theorem lowerVietoris_inf_upperVietoris_eq_topology :
    lowerVietoris X ⊓ upperVietoris X = NonemptyCompacts.topology := by
  rw [lowerVietoris, upperVietoris, ← induced_inf, ← generateFrom_union, Set.union_comm,
    NonemptyCompacts.topology, TopologicalSpace.vietoris]

/-- Over a Hausdorff space, `NonemptyCompacts.lowerVietoris X` equals the subspace topology
induced from `NonemptyCloseds.lowerVietoris X` along `toNonemptyCloseds`. -/
theorem lowerVietoris_eq_induced_toNonemptyCloseds [T2Space X] :
    lowerVietoris X = (NonemptyCloseds.lowerVietoris X).induced toNonemptyCloseds := by
  rw [lowerVietoris, NonemptyCloseds.lowerVietoris, induced_generateFrom_eq,
    induced_generateFrom_eq, Set.image_image, Set.image_image]
  rfl

/-- Over a Hausdorff space, `NonemptyCompacts.upperVietoris X` equals the subspace topology
induced from `NonemptyCloseds.upperVietoris X` along `toNonemptyCloseds`. -/
theorem upperVietoris_eq_induced_toNonemptyCloseds [T2Space X] :
    upperVietoris X = (NonemptyCloseds.upperVietoris X).induced toNonemptyCloseds := by
  rw [upperVietoris, NonemptyCloseds.upperVietoris, induced_generateFrom_eq,
    induced_generateFrom_eq, Set.image_image, Set.image_image]
  rfl

/-- Over a Hausdorff space, `NonemptyCompacts.topology` equals the subspace topology induced
from `NonemptyCloseds.vietoris X` along `toNonemptyCloseds`. -/
theorem topology_eq_induced_toNonemptyCloseds [T2Space X] :
    NonemptyCompacts.topology = (NonemptyCloseds.vietoris X).induced toNonemptyCloseds := by
  rw [← lowerVietoris_inf_upperVietoris_eq_topology, NonemptyCloseds.vietoris, induced_inf,
    lowerVietoris_eq_induced_toNonemptyCloseds, upperVietoris_eq_induced_toNonemptyCloseds]

/-- Over a Hausdorff space, `NonemptyCompacts.upperFell X` equals the subspace topology induced
from `NonemptyCloseds.upperFell X` along `toNonemptyCloseds`. -/
theorem upperFell_eq_induced_toNonemptyCloseds [T2Space X] :
    upperFell X = (NonemptyCloseds.upperFell X).induced toNonemptyCloseds := by
  rw [upperFell, NonemptyCloseds.upperFell, induced_generateFrom_eq, induced_generateFrom_eq,
    Set.image_image, Set.image_image]
  rfl

/-- Over a Hausdorff space, `NonemptyCompacts.fell X` equals the subspace topology induced from
`NonemptyCloseds.fell X` along `toNonemptyCloseds`. -/
theorem fell_eq_induced_toNonemptyCloseds [T2Space X] :
    fell X = (NonemptyCloseds.fell X).induced toNonemptyCloseds := by
  rw [fell, NonemptyCloseds.fell, induced_inf, lowerVietoris_eq_induced_toNonemptyCloseds,
    upperFell_eq_induced_toNonemptyCloseds]

/-- Over a Hausdorff space, `NonemptyCompacts.topology` is finer than `NonemptyCompacts.fell X`. -/
theorem topology_le_fell [T2Space X] : NonemptyCompacts.topology ≤ fell X := by
  rw [topology_eq_induced_toNonemptyCloseds, fell_eq_induced_toNonemptyCloseds]
  exact induced_mono NonemptyCloseds.vietoris_le_fell

/-- Continuity criterion into `NonemptyCompacts.lowerVietoris`. -/
theorem continuous_lowerVietoris_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCompacts X} :
    Continuous[‹TopologicalSpace Z›, lowerVietoris X] φ ↔
      ∀ V : Set X, IsOpen V → IsOpen {z | ((φ z : Set X) ∩ V).Nonempty} := by
  rw [lowerVietoris, continuous_induced_rng, continuous_generateFrom_iff]
  exact ⟨fun h V hV ↦ h _ ⟨V, hV, rfl⟩, by rintro h _ ⟨V, hV, rfl⟩; exact h V hV⟩

/-- Continuity criterion into `NonemptyCompacts.upperVietoris`. -/
theorem continuous_upperVietoris_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCompacts X} :
    Continuous[‹TopologicalSpace Z›, upperVietoris X] φ ↔
      ∀ U : Set X, IsOpen U → IsOpen {z | (φ z : Set X) ⊆ U} := by
  rw [upperVietoris, continuous_induced_rng, continuous_generateFrom_iff]
  exact ⟨fun h U hU ↦ h _ ⟨U, hU, rfl⟩, by rintro h _ ⟨U, hU, rfl⟩; exact h U hU⟩

/-- Continuity criterion into `NonemptyCompacts.topology` via split Vietoris continuity. -/
theorem continuous_vietoris_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → NonemptyCompacts X} :
    Continuous φ ↔
      Continuous[‹TopologicalSpace Z›, lowerVietoris X] φ ∧
        Continuous[‹TopologicalSpace Z›, upperVietoris X] φ := by
  rw [← lowerVietoris_inf_upperVietoris_eq_topology, continuous_iff_coinduced_le, le_inf_iff,
    continuous_iff_coinduced_le, continuous_iff_coinduced_le]

end Hypertopologies

end NonemptyCompacts

end TopologicalSpace

/-! ### Part 3: Concrete Benchmark Witnesses on ℝ -/

namespace TopologicalSpace.NonemptyCloseds

/-- Non-vacuity witness on `ℝ`: `NonemptyCloseds ℝ` is nontrivial (`{0} ≠ {1}`). -/
theorem nontrivial_real : Nontrivial (NonemptyCloseds ℝ) := inferInstance

/-- Sample hit/miss witness on `ℝ`: the closed unit interval `[0, 1]` hits `(-1, 1/2)` and misses
`(-1, 2)`. -/
theorem unitInterval_hit_and_miss_real :
    let I : NonemptyCloseds ℝ := ⟨⟨Set.Icc 0 1, isClosed_Icc⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    I ∈ hit (Set.Ioo (-1 : ℝ) (1 / 2)) ∧ I ∈ miss (Set.Ioo (-1 : ℝ) 2) := by
  refine ⟨⟨0, left_mem_Icc.mpr zero_le_one, by norm_num, by norm_num⟩, ?_⟩
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end TopologicalSpace.NonemptyCloseds
