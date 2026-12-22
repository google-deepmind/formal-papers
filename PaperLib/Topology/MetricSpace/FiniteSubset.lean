module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Finite Subset Spaces, Lipschitz Retractions, and Absolute Lipschitz Retracts

For a pseudometric space $(X, d)$ and $n \in \mathbb{N}$, the $n$-th *finite subset space*
$X(n) = \{A \subseteq X : 1 \le |A| \le n\}$ (`Metric.FiniteSubset X n`) carries the Hausdorff
pseudometric (a metric when $X$ is a metric space). A *finite-subset retraction*
$R : X(n) \to X(k)$ fixes every subset of cardinality at most $k$, and the *Lipschitz clustering
constant* $\Lambda_{n,k}(X) \in [0, \infty]$ (`Metric.lipschitzClusteringConst X n k`) is the
infimum of Lipschitz constants of such retractions.

## Main declarations

- `Metric.FiniteSubset`, `FiniteSubset.toSet`, `FiniteSubset.card`, `FiniteSubset.ofSingleton`,
  `FiniteSubset.ofPair`, `FiniteSubset.castLE`, `FiniteSubset.map`:
  nonempty finite subsets of cardinality at most $n$ and functorial operations.
- `FiniteSubset.instPseudoMetricSpace`, `FiniteSubset.instMetricSpace`, `FiniteSubset.dist_def`,
  `FiniteSubset.dist_le_iff`, `FiniteSubset.isometry_ofSingleton`, `FiniteSubset.isometry_castLE`,
  `FiniteSubset.lipschitzWith_map`, `FiniteSubset.isometry_map`:
  Hausdorff metric structure, finite attainment characterization, and Lipschitz functoriality.
- `Metric.IsFiniteSubsetRetraction`, `Metric.isFiniteSubsetRetraction_iff_castLE`,
  `Metric.lipschitzClusteringConst`, `Metric.lipschitzClusteringConst_le_of_exists`,
  `Metric.lipschitzClusteringConst_mono_left`, `Metric.one_le_lipschitzClusteringConst`,
  `Metric.lipschitzClusteringConst_self`:
  finite-subset retractions and Lipschitz clustering constants $\Lambda_{n,k}(X)$.
- `Metric.IsFiniteSubsetRetraction.comp_lipschitz`,
  `Metric.lipschitzClusteringConst_le_of_lipschitzSection`,
  `Metric.lipschitzClusteringConst_le_of_isometricRetract`:
  retraction transfer along Lipschitz sections and isometric retracts.
- `Metric.IsAbsoluteLipschitzRetract`, `Metric.isAbsoluteLipschitzRetract_one_lp_infty`,
  `Metric.isAbsoluteLipschitzRetract_one_real`, `Metric.kuratowskiLpInftyEmbedding`,
  `Metric.isometry_kuratowskiLpInftyEmbedding`,
  `Metric.IsAbsoluteLipschitzRetract.lipschitzClusteringConst_le_lp_infty`:
  absolute $C$-Lipschitz retracts and the unrestricted Kuratowski embedding into $\ell^\infty(X)$.
- `Metric.exists_common_image_of_hausdorffDist_le`, `Metric.FiniteSubset.exists_common_image`,
  `Metric.exists_common_image_maps_of_hausdorffDist_le`,
  `Metric.FiniteSubset.exists_common_image_maps`:
  common-domain surjections and common-image maps realizing the Hausdorff distance.
- `Metric.midrangeRetractionReal`, `Metric.lipschitzClusteringConst_real_one`,
  `Metric.lipschitzClusteringConst_real_two_one`,
  `Metric.not_isFiniteSubsetRetraction_const_real`, `Metric.not_isAbsoluteLipschitzRetract_int`:
  positive and negative nontrivial witnesses on $\mathbb{R}$ and $\mathbb{Z}$.

## References

* Earnest Akofor, *On Quasiconvexity of Precompact-Subset Spaces*, arXiv:2308.07725 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Metric

/-! ### Finite Subset Carrier and Operations -/

/-- The space of nonempty finite subsets of `X` of cardinality at most `n`. -/
@[ext]
structure FiniteSubset (X : Type*) (n : ℕ) where
  /-- The underlying finite set of points. -/
  val : Finset X
  /-- Nonemptiness of the finite subset. -/
  nonempty : val.Nonempty
  /-- Cardinality upper bound `|A| ≤ n`. -/
  card_le : val.card ≤ n

namespace FiniteSubset
section Basic
variable {X Y Z : Type*} {k m n : ℕ}

/-- The underlying set of points of a `FiniteSubset`. -/
def toSet (A : FiniteSubset X n) : Set X := (A.val : Set X)

/-- Definitional unfolding of `FiniteSubset.toSet`. -/
theorem toSet_def (A : FiniteSubset X n) : A.toSet = (A.val : Set X) := rfl

@[simp, grind =] theorem mem_toSet {A : FiniteSubset X n} {x : X} : x ∈ A.toSet ↔ x ∈ A.val :=
  Iff.rfl

/-- The underlying set of a `FiniteSubset` is nonempty. -/
theorem toSet_nonempty (A : FiniteSubset X n) : A.toSet.Nonempty := A.nonempty

/-- The underlying set of a `FiniteSubset` is finite. -/
theorem toSet_finite (A : FiniteSubset X n) : A.toSet.Finite := A.val.finite_toSet

/-- `FiniteSubset.toSet` is injective. -/
theorem toSet_injective : Function.Injective (toSet (X := X) (n := n)) := fun _ _ h ↦
  FiniteSubset.ext (Finset.coe_inj.mp h)

/-- The cardinality of a `FiniteSubset`. -/
def card (A : FiniteSubset X n) : ℕ := A.val.card

/-- Definitional unfolding of `FiniteSubset.card`. -/
theorem card_def (A : FiniteSubset X n) : A.card = A.val.card := rfl

/-- Every `FiniteSubset` has positive cardinality. -/
theorem card_pos (A : FiniteSubset X n) : 0 < A.card := A.nonempty.card_pos

/-- Every `FiniteSubset` has cardinality at least `1`. -/
theorem one_le_card (A : FiniteSubset X n) : 1 ≤ A.card := A.card_pos

/-- Every `FiniteSubset X n` has cardinality at most `n`. -/
theorem card_le_bound (A : FiniteSubset X n) : A.card ≤ n := A.card_le

/-- There are no nonempty finite subsets of cardinality at most `0`. -/
instance instIsEmptyZero : IsEmpty (FiniteSubset X 0) :=
  ⟨fun A ↦ by linarith [A.one_le_card, A.card_le_bound]⟩

/-- If `X` is empty, then `FiniteSubset X n` is empty for every `n`. -/
theorem isEmpty_of_isEmpty [IsEmpty X] : IsEmpty (FiniteSubset X n) :=
  ⟨fun A ↦ IsEmpty.false A.nonempty.choose⟩

/-- Embed a single point `x : X` as the singleton `{x}` in `FiniteSubset X n` (for `1 ≤ n`). -/
def ofSingleton (hn : 1 ≤ n) (x : X) : FiniteSubset X n where
  val := {x}
  nonempty := Finset.singleton_nonempty x
  card_le := by simpa using hn

@[simp, grind =] theorem ofSingleton_val (hn : 1 ≤ n) (x : X) : (ofSingleton hn x).val = {x} := rfl

@[simp, grind =] theorem ofSingleton_toSet (hn : 1 ≤ n) (x : X) :
    (ofSingleton hn x).toSet = {x} := by simp [toSet]

@[simp, grind =] theorem ofSingleton_card (hn : 1 ≤ n) (x : X) :
    (ofSingleton hn x).card = 1 := by simp [card]

/-- `ofSingleton hn` is injective. -/
theorem ofSingleton_injective (hn : 1 ≤ n) : Function.Injective (ofSingleton (X := X) hn) :=
  fun _ _ h ↦ Finset.singleton_injective (congrArg (fun A : FiniteSubset X n ↦ A.val) h)

/-- If `X` is nonempty and `1 ≤ n`, then `FiniteSubset X n` is nonempty. -/
theorem nonempty_of_one_le [Nonempty X] (hn : 1 ≤ n) : Nonempty (FiniteSubset X n) :=
  ⟨ofSingleton hn (Classical.arbitrary X)⟩

/-- Construct the unordered pair `{x, y}` in `FiniteSubset X n` (for `2 ≤ n`). -/
noncomputable def ofPair (hn : 2 ≤ n) (x y : X) : FiniteSubset X n := by
  classical exact ⟨{x, y}, Finset.insert_nonempty x {y}, le_trans Finset.card_le_two hn⟩

@[simp, grind =] theorem mem_ofPair (hn : 2 ≤ n) (x y z : X) :
    z ∈ (ofPair hn x y).val ↔ z = x ∨ z = y := by classical simp [ofPair]

@[simp, grind =] theorem toSet_ofPair (hn : 2 ≤ n) (x y : X) :
    (ofPair hn x y).toSet = {x, y} := by ext z; simp

/-- Under any `[DecidableEq X]`, the underlying `Finset` of `ofPair hn x y` is `{x, y}`. -/
theorem ofPair_val [DecidableEq X] (hn : 2 ≤ n) (x y : X) : (ofPair hn x y).val = {x, y} := by
  ext z; simp

/-- `ofPair` is symmetric in its two points. -/
theorem ofPair_comm (hn : 2 ≤ n) (x y : X) : ofPair hn x y = ofPair hn y x := by
  ext z; simp [or_comm]

@[simp] theorem ofPair_self (hn : 2 ≤ n) (x : X) :
    ofPair hn x x = ofSingleton (le_trans (by decide : 1 ≤ 2) hn) x := by ext z; simp

/-- Canonical inclusion `FiniteSubset X k → FiniteSubset X n` for `k ≤ n`. -/
def castLE (h : k ≤ n) (A : FiniteSubset X k) : FiniteSubset X n where
  val := A.val
  nonempty := A.nonempty
  card_le := A.card_le.trans h

/-- Definitional unfolding of `FiniteSubset.castLE`. -/
theorem castLE_def (h : k ≤ n) (A : FiniteSubset X k) :
    A.castLE h = ⟨A.val, A.nonempty, A.card_le.trans h⟩ := rfl

@[simp, grind =] theorem castLE_val (h : k ≤ n) (A : FiniteSubset X k) :
    (A.castLE h).val = A.val := rfl

@[simp, grind =] theorem castLE_toSet (h : k ≤ n) (A : FiniteSubset X k) :
    (A.castLE h).toSet = A.toSet := rfl

@[simp, grind =] theorem castLE_card (h : k ≤ n) (A : FiniteSubset X k) :
    (A.castLE h).card = A.card := rfl

@[simp, grind =] theorem castLE_rfl (A : FiniteSubset X n) : A.castLE le_rfl = A := rfl

@[simp, grind =] theorem castLE_castLE (h₁ : k ≤ m) (h₂ : m ≤ n) (A : FiniteSubset X k) :
    (A.castLE h₁).castLE h₂ = A.castLE (h₁.trans h₂) := rfl

/-- `castLE h` is injective. -/
theorem castLE_injective (h : k ≤ n) : Function.Injective (castLE (X := X) h) :=
  fun _ _ hab ↦ FiniteSubset.ext (congrArg (fun A : FiniteSubset X n ↦ A.val) hab)

@[simp] theorem castLE_ofSingleton (hk : 1 ≤ k) (hkn : k ≤ n) (x : X) :
    (ofSingleton hk x).castLE hkn = ofSingleton (hk.trans hkn) x := rfl

@[simp] theorem castLE_ofPair (hk : 2 ≤ k) (hkn : k ≤ n) (x y : X) :
    (ofPair hk x y).castLE hkn = ofPair (hk.trans hkn) x y := by ext z; simp

/-- Pushforward of a `FiniteSubset` along a map `f : X → Y`. -/
noncomputable def map (f : X → Y) (A : FiniteSubset X n) : FiniteSubset Y n := by
  classical exact ⟨A.val.image f, A.nonempty.image f, le_trans Finset.card_image_le A.card_le⟩

@[simp, grind =] theorem mem_map (f : X → Y) (A : FiniteSubset X n) (y : Y) :
    y ∈ (A.map f).val ↔ ∃ x ∈ A.val, f x = y := by classical simp [map]

@[simp, grind =] theorem toSet_map (f : X → Y) (A : FiniteSubset X n) :
    (A.map f).toSet = f '' A.toSet := by ext y; simp

/-- Under any `[DecidableEq Y]`, the underlying `Finset` of `A.map f` is `A.val.image f`. -/
theorem map_val [DecidableEq Y] (f : X → Y) (A : FiniteSubset X n) :
    (A.map f).val = A.val.image f := by ext y; simp

/-- Pushing forward a finite subset does not increase its cardinality. -/
theorem card_map_le (f : X → Y) (A : FiniteSubset X n) : (A.map f).val.card ≤ A.val.card := by
  classical simpa [map_val] using Finset.card_image_le (s := A.val) (f := f)

@[simp, grind =] theorem map_id (A : FiniteSubset X n) : A.map id = A := by ext x; simp

/-- Functoriality of `FiniteSubset.map` with respect to function composition. -/
theorem map_comp (g : Y → Z) (f : X → Y) (A : FiniteSubset X n) :
    (A.map f).map g = A.map (g ∘ f) := by
  ext z; simp only [mem_map, Function.comp_apply]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hx'⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hx'⟩⟩

@[simp] theorem map_ofSingleton (f : X → Y) (hn : 1 ≤ n) (x : X) :
    (ofSingleton hn x).map f = ofSingleton hn (f x) := by ext y; simp [eq_comm]

@[simp] theorem map_ofPair (f : X → Y) (hn : 2 ≤ n) (x y : X) :
    (ofPair hn x y).map f = ofPair hn (f x) (f y) := by
  ext z; simp only [mem_map, mem_ofPair]
  exact ⟨fun ⟨_, hw, hz⟩ ↦ hw.elim (fun h ↦ Or.inl (h ▸ hz.symm)) (fun h ↦ Or.inr (h ▸ hz.symm)),
    fun hz ↦ hz.elim (fun h ↦ ⟨x, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨y, Or.inr rfl, h.symm⟩)⟩

@[simp] theorem map_castLE (f : X → Y) (h : k ≤ n) (A : FiniteSubset X k) :
    (A.castLE h).map f = (A.map f).castLE h := by ext y; simp
end Basic

/-! ### Hausdorff Metric Structure -/

section Topological
variable {X : Type*} [TopologicalSpace X] {n : ℕ}
/-- Every `FiniteSubset` has compact underlying set. -/
theorem toSet_isCompact (A : FiniteSubset X n) : IsCompact A.toSet := A.toSet_finite.isCompact

/-- In a $T_1$ space, every `FiniteSubset` has closed underlying set. -/
theorem toSet_isClosed [T1Space X] (A : FiniteSubset X n) : IsClosed A.toSet :=
  A.toSet_finite.isClosed
end Topological

section PseudoMetric
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {k n : ℕ}

/-- Every `FiniteSubset` is bounded. -/
theorem toSet_isBounded (A : FiniteSubset X n) : Bornology.IsBounded A.toSet :=
  A.toSet_finite.isBounded

/-- Any two elements of `FiniteSubset X n` have finite Hausdorff edistance. -/
theorem hausdorffEDist_ne_top (A B : FiniteSubset X n) :
    Metric.hausdorffEDist (A.val : Set X) (B.val : Set X) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    A.toSet_nonempty B.toSet_nonempty A.toSet_isBounded B.toSet_isBounded

/-- The Hausdorff pseudometric on `FiniteSubset X n`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (FiniteSubset X n) where
  dist A B := Metric.hausdorffDist (A.val : Set X) (B.val : Set X)
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle A B _ := Metric.hausdorffDist_triangle (hausdorffEDist_ne_top A B)

/-- Definitional unfolding of distance on `FiniteSubset X n` as Hausdorff distance. -/
theorem dist_def (A B : FiniteSubset X n) :
    dist A B = Metric.hausdorffDist (A.val : Set X) (B.val : Set X) := rfl

/-- The extended distance on `FiniteSubset X n` equals `Metric.hausdorffEDist`. -/
theorem edist_eq_hausdorffEDist (A B : FiniteSubset X n) :
    edist A B = Metric.hausdorffEDist (A.val : Set X) (B.val : Set X) := by
  rw [edist_dist, dist_def, Metric.hausdorffDist, ENNReal.ofReal_toReal (hausdorffEDist_ne_top A B)]

/-- Every point `a ∈ A.val` has a closest point `b ∈ B.val` at distance at most `dist A B`. -/
theorem exists_mem_dist_le (A B : FiniteSubset X n) {a : X} (ha : a ∈ A.val) :
    ∃ b ∈ B.val, dist a b ≤ dist A B := by
  obtain ⟨b, hb, hinf⟩ := B.toSet_isCompact.exists_infDist_eq_dist B.toSet_nonempty a
  exact ⟨b, hb, hinf ▸ Metric.infDist_le_hausdorffDist_of_mem ha (hausdorffEDist_ne_top A B)⟩

/-- Every point `b ∈ B.val` has a point `a ∈ A.val` at distance at most `dist A B`. -/
theorem exists_mem_dist_le' (A B : FiniteSubset X n) {b : X} (hb : b ∈ B.val) :
    ∃ a ∈ A.val, dist a b ≤ dist A B := by
  obtain ⟨a, ha, hab⟩ := exists_mem_dist_le B A hb
  exact ⟨a, ha, by rwa [dist_comm, dist_comm B A] at hab⟩

/-- Characterization of `dist A B ≤ r` (for `0 ≤ r`) by pointwise nearest-neighbor bounds. -/
theorem dist_le_iff {A B : FiniteSubset X n} {r : ℝ} (hr : 0 ≤ r) :
    dist A B ≤ r ↔
      (∀ a ∈ A.val, ∃ b ∈ B.val, dist a b ≤ r) ∧ (∀ b ∈ B.val, ∃ a ∈ A.val, dist a b ≤ r) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦
    Metric.hausdorffDist_le_of_mem_dist hr h₁ fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := exists_mem_dist_le A B ha; exact ⟨b, hb, hab.trans h⟩
  · obtain ⟨a, ha, hab⟩ := exists_mem_dist_le' A B hb; exact ⟨a, ha, hab.trans h⟩
  · obtain ⟨a, ha, hab⟩ := h₂ b hb; exact ⟨a, ha, by rwa [dist_comm]⟩

@[simp, grind =] theorem dist_ofSingleton (hn : 1 ≤ n) (x y : X) :
    dist (ofSingleton hn x) (ofSingleton hn y) = dist x y := by simp [dist_def]

/-- Embedding points as singletons is an isometry `X → FiniteSubset X n`. -/
theorem isometry_ofSingleton (hn : 1 ≤ n) : Isometry (ofSingleton (X := X) hn) :=
  Isometry.of_dist_eq fun x y ↦ dist_ofSingleton hn x y

@[simp, grind =] theorem dist_castLE (h : k ≤ n) (A B : FiniteSubset X k) :
    dist (A.castLE h) (B.castLE h) = dist A B := rfl

/-- The canonical inclusion `castLE h : FiniteSubset X k → FiniteSubset X n` is an isometry. -/
theorem isometry_castLE (h : k ≤ n) : Isometry (castLE (X := X) h) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- If `f : X → Y` is `K`-Lipschitz, then `FiniteSubset.map f` is `K`-Lipschitz. -/
theorem lipschitzWith_map {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    LipschitzWith K (FiniteSubset.map (n := n) f) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [dist_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_map f A y).mp hy
    obtain ⟨b, hb, hab⟩ := exists_mem_dist_le A B ha
    exact ⟨f b, (mem_map f B (f b)).mpr ⟨b, hb, rfl⟩,
      (hf.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left hab K.coe_nonneg)⟩
  · obtain ⟨b, hb, rfl⟩ := (mem_map f B y).mp hy
    obtain ⟨a, ha, hab⟩ := exists_mem_dist_le' A B hb
    exact ⟨f a, (mem_map f A (f a)).mpr ⟨a, ha, rfl⟩,
      (hf.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left hab K.coe_nonneg)⟩

/-- If `f : X → Y` is an isometry, then `FiniteSubset.map f` is an isometry. -/
theorem isometry_map {f : X → Y} (hf : Isometry f) : Isometry (FiniteSubset.map (n := n) f) := by
  refine Isometry.of_dist_eq fun A B ↦ ?_
  change Metric.hausdorffDist (A.map f).toSet (B.map f).toSet = Metric.hausdorffDist A.toSet B.toSet
  rw [toSet_map, toSet_map]; exact Metric.hausdorffDist_image hf

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- On a metric space `X`, the Hausdorff distance makes `FiniteSubset X n` a metric space. -/
noncomputable instance instMetricSpace : MetricSpace (FiniteSubset X n) where
  __ := instPseudoMetricSpace
  eq_of_dist_eq_zero {A B} h := FiniteSubset.ext <| Finset.coe_inj.mp <|
    (A.toSet_isClosed.hausdorffDist_zero_iff_eq B.toSet_isClosed
      (hausdorffEDist_ne_top A B)).mp h

end Metric

end FiniteSubset

/-! ### Finite-Subset Retractions and Lipschitz Clustering Constants -/

section Retractions

/-- A map `R : FiniteSubset X n → FiniteSubset X k` is a *finite-subset retraction* if it fixes
every finite subset of cardinality at most `k`. -/
def IsFiniteSubsetRetraction {X : Type*} {n k : ℕ}
    (R : FiniteSubset X n → FiniteSubset X k) : Prop :=
  ∀ A : FiniteSubset X n, A.val.card ≤ k → (R A).val = A.val

/-- Definitional unfolding of `IsFiniteSubsetRetraction`. -/
theorem isFiniteSubsetRetraction_def {X : Type*} {n k : ℕ}
    (R : FiniteSubset X n → FiniteSubset X k) :
    IsFiniteSubsetRetraction R ↔ ∀ A : FiniteSubset X n, A.val.card ≤ k → (R A).val = A.val :=
  Iff.rfl

/-- For `k ≤ n`, `R : FiniteSubset X n → FiniteSubset X k` is a finite-subset retraction iff
`R (A.castLE hkn) = A` for all `A : FiniteSubset X k`. -/
theorem isFiniteSubsetRetraction_iff_castLE {X : Type*} {n k : ℕ} (hkn : k ≤ n)
    (R : FiniteSubset X n → FiniteSubset X k) :
    IsFiniteSubsetRetraction R ↔ ∀ A : FiniteSubset X k, R (A.castLE hkn) = A := by
  refine ⟨fun hR A ↦ FiniteSubset.ext (hR (A.castLE hkn) A.card_le), fun hR A hA ↦ ?_⟩
  have hEq : A = (⟨A.val, A.nonempty, hA⟩ : FiniteSubset X k).castLE hkn := rfl
  rw [hEq, hR]; rfl

namespace IsFiniteSubsetRetraction

/-- The identity map on `FiniteSubset X n` is a finite-subset retraction. -/
theorem id (X : Type*) (n : ℕ) :
    IsFiniteSubsetRetraction (fun A : FiniteSubset X n ↦ A) := fun _ _ ↦ rfl

/-- The inclusion `castLE hnk` (for `n ≤ k`) is a finite-subset retraction. -/
theorem castLE {X : Type*} {n k : ℕ} (hnk : n ≤ k) :
    IsFiniteSubsetRetraction (FiniteSubset.castLE (X := X) hnk) := fun _ _ ↦ rfl

/-- Restricting a finite-subset retraction along `castLE hmn` yields a finite-subset retraction. -/
theorem comp_castLE {X : Type*} {m n k : ℕ} (hmn : m ≤ n)
    {R : FiniteSubset X n → FiniteSubset X k} (hR : IsFiniteSubsetRetraction R) :
    IsFiniteSubsetRetraction (fun A : FiniteSubset X m ↦ R (A.castLE hmn)) :=
  fun A hA ↦ hR (A.castLE hmn) hA

/-- Conjugating a finite-subset retraction by a section-retraction pair `(g, f)` with
`∀ x, f (g x) = x` produces a finite-subset retraction. -/
theorem comp_map {X Z : Type*} {n k : ℕ} {g : X → Z} {f : Z → X} (hfg : ∀ x, f (g x) = x)
    {R : FiniteSubset Z n → FiniteSubset Z k} (hR : IsFiniteSubsetRetraction R) :
    IsFiniteSubsetRetraction (fun A : FiniteSubset X n ↦ (R (A.map g)).map f) := by
  intro A hA
  have hfix : (R (A.map g)).val = (A.map g).val :=
    hR (A.map g) ((FiniteSubset.card_map_le g A).trans hA)
  ext x; simp only [FiniteSubset.mem_map, hfix]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ (hfg a).symm ▸ ha, fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, hfg x⟩⟩

/-- Conjugating an `L`-Lipschitz finite-subset retraction on `Z` by an `L₁`-Lipschitz section
`g : X → Z` and an `L₂`-Lipschitz retraction `f : Z → X` (`∀ x, f (g x) = x`) yields an
`(L₂ * L * L₁)`-Lipschitz finite-subset retraction on `X`. -/
theorem comp_lipschitz {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] {n k : ℕ}
    {g : X → Z} {f : Z → X} {L L₁ L₂ : ℝ≥0}
    (hg : LipschitzWith L₁ g) (hf : LipschitzWith L₂ f) (hfg : ∀ x, f (g x) = x)
    {R : FiniteSubset Z n → FiniteSubset Z k} (hR : IsFiniteSubsetRetraction R)
    (hLip : LipschitzWith L R) :
    IsFiniteSubsetRetraction (fun A : FiniteSubset X n ↦ (R (A.map g)).map f) ∧
      LipschitzWith (L₂ * L * L₁) (fun A : FiniteSubset X n ↦ (R (A.map g)).map f) :=
  ⟨hR.comp_map hfg,
    ((FiniteSubset.lipschitzWith_map hf).comp hLip).comp (FiniteSubset.lipschitzWith_map hg)⟩

end IsFiniteSubsetRetraction

/-- The *Lipschitz clustering constant* $\Lambda_{n,k}(X) \in [0, \infty]$, defined as the infimum
of Lipschitz constants over all Lipschitz finite-subset retractions
`FiniteSubset X n → FiniteSubset X k` (with value `⊤` when no such retraction exists). -/
noncomputable def lipschitzClusteringConst (X : Type*) [PseudoMetricSpace X] (n k : ℕ) : ℝ≥0∞ :=
  ⨅ (R : FiniteSubset X n → FiniteSubset X k) (_ : IsFiniteSubsetRetraction R)
    (K : ℝ≥0) (_ : LipschitzWith K R), (K : ℝ≥0∞)

/-- Definitional unfolding of `lipschitzClusteringConst`. -/
theorem lipschitzClusteringConst_def (X : Type*) [PseudoMetricSpace X] (n k : ℕ) :
    lipschitzClusteringConst X n k =
      ⨅ (R : FiniteSubset X n → FiniteSubset X k) (_ : IsFiniteSubsetRetraction R)
        (K : ℝ≥0) (_ : LipschitzWith K R), (K : ℝ≥0∞) := rfl

section ClusteringConstAPI
variable {X : Type*} [PseudoMetricSpace X]

/-- Lower-bound characterization of `lipschitzClusteringConst`. -/
theorem le_lipschitzClusteringConst_iff {n k : ℕ} {c : ℝ≥0∞} :
    c ≤ lipschitzClusteringConst X n k ↔
      ∀ (R : FiniteSubset X n → FiniteSubset X k), IsFiniteSubsetRetraction R →
        ∀ (K : ℝ≥0), LipschitzWith K R → c ≤ (K : ℝ≥0∞) := by
  simp only [lipschitzClusteringConst, le_iInf_iff]

/-- Any `K`-Lipschitz finite-subset retraction witnesses `lipschitzClusteringConst X n k ≤ K`. -/
theorem lipschitzClusteringConst_le_of_lipschitzWith {n k : ℕ}
    {R : FiniteSubset X n → FiniteSubset X k} (hR : IsFiniteSubsetRetraction R)
    {K : ℝ≥0} (hLip : LipschitzWith K R) : lipschitzClusteringConst X n k ≤ K :=
  iInf₂_le_of_le R hR (iInf₂_le K hLip)

/-- Existence of a `K`-Lipschitz finite-subset retraction implies
`lipschitzClusteringConst X n k ≤ K`. -/
theorem lipschitzClusteringConst_le_of_exists {n k : ℕ} {K : ℝ≥0}
    (h : ∃ R : FiniteSubset X n → FiniteSubset X k,
      IsFiniteSubsetRetraction R ∧ LipschitzWith K R) :
    lipschitzClusteringConst X n k ≤ K := by
  obtain ⟨R, hR, hLip⟩ := h; exact lipschitzClusteringConst_le_of_lipschitzWith hR hLip

/-- On an empty space, `lipschitzClusteringConst X n k = 0`. -/
theorem lipschitzClusteringConst_of_isEmpty [IsEmpty X] (n k : ℕ) :
    lipschitzClusteringConst X n k = 0 := by
  have hE : IsEmpty (FiniteSubset X n) := FiniteSubset.isEmpty_of_isEmpty
  exact le_antisymm (lipschitzClusteringConst_le_of_lipschitzWith
    (R := fun A ↦ hE.elim A) (fun A ↦ hE.elim A)
    (K := 0) (LipschitzWith.of_dist_le_mul fun A ↦ hE.elim A)) zero_le

/-- Whenever `n ≤ k`, `lipschitzClusteringConst X n k ≤ 1` (witnessed by `castLE`). -/
theorem lipschitzClusteringConst_le_one_of_le {n k : ℕ} (hnk : n ≤ k) :
    lipschitzClusteringConst X n k ≤ 1 := by
  simpa using lipschitzClusteringConst_le_of_lipschitzWith
    (IsFiniteSubsetRetraction.castLE (X := X) hnk)
    (FiniteSubset.isometry_castLE (X := X) hnk).lipschitzWith

/-- `lipschitzClusteringConst X n n ≤ 1` unconditionally. -/
theorem lipschitzClusteringConst_self_le_one (n : ℕ) : lipschitzClusteringConst X n n ≤ 1 :=
  lipschitzClusteringConst_le_one_of_le le_rfl

/-- `lipschitzClusteringConst X n k` is monotone in `n`. -/
theorem lipschitzClusteringConst_mono_left {m n k : ℕ} (hmn : m ≤ n) :
    lipschitzClusteringConst X m k ≤ lipschitzClusteringConst X n k := by
  refine le_iInf fun R ↦ le_iInf fun hR ↦ le_iInf fun K ↦ le_iInf fun hLip ↦ ?_
  have hcomp : LipschitzWith K (R ∘ FiniteSubset.castLE hmn) := by
    simpa only [mul_one] using hLip.comp (FiniteSubset.isometry_castLE (X := X) hmn).lipschitzWith
  exact lipschitzClusteringConst_le_of_lipschitzWith (hR.comp_castLE hmn) hcomp

/-- Whenever `1 ≤ k ≤ n` and `X` has two points at positive distance,
`1 ≤ lipschitzClusteringConst X n k`. -/
theorem one_le_lipschitzClusteringConst {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hsep : ∃ x y : X, dist x y ≠ 0) : 1 ≤ lipschitzClusteringConst X n k := by
  rw [le_lipschitzClusteringConst_iff]
  intro R hR K hLip
  obtain ⟨x, y, hxy⟩ := hsep
  have hpos : 0 < dist x y := dist_nonneg.lt_of_ne' hxy
  let A := FiniteSubset.ofSingleton (hk.trans hkn) x
  let B := FiniteSubset.ofSingleton (hk.trans hkn) y
  have hRA : (R A).val = {x} := hR A (by simpa [A] using hk)
  have hRB : (R B).val = {y} := hR B (by simpa [B] using hk)
  have hdistR : dist (R A) (R B) = dist x y := by rw [FiniteSubset.dist_def, hRA, hRB]; simp
  have hbound : (1 : ℝ) * dist x y ≤ (K : ℝ) * dist x y := by
    have h := hLip.dist_le_mul A B
    rw [hdistR, FiniteSubset.dist_ofSingleton] at h; simpa only [one_mul] using h
  exact_mod_cast le_of_mul_le_mul_right hbound hpos

/-- For `1 ≤ n` and a space with two points at positive distance,
`lipschitzClusteringConst X n n = 1`. -/
theorem lipschitzClusteringConst_self {n : ℕ} (hn : 1 ≤ n) (hsep : ∃ x y : X, dist x y ≠ 0) :
    lipschitzClusteringConst X n n = 1 :=
  le_antisymm (lipschitzClusteringConst_self_le_one n)
    (one_le_lipschitzClusteringConst hn le_rfl hsep)

end ClusteringConstAPI

/-! ### Retraction Transfer -/

section RetractionTransfer

private theorem lipschitzClusteringConst_eq_zero_of_dist_eq_zero {X : Type*} [PseudoMetricSpace X]
    {n k : ℕ} (hk : 1 ≤ k) (hzero : ∀ x y : X, dist x y = 0) :
    lipschitzClusteringConst X n k = 0 := by
  classical
  let R : FiniteSubset X n → FiniteSubset X k := fun A ↦
    if h : A.val.card ≤ k then ⟨A.val, A.nonempty, h⟩
    else FiniteSubset.ofSingleton hk A.nonempty.choose
  have hR : IsFiniteSubsetRetraction R := fun A hA ↦ by simp [R, hA]
  have hLip : LipschitzWith 0 R := by
    refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
    rw [NNReal.coe_zero, zero_mul, FiniteSubset.dist_le_iff le_rfl]
    exact ⟨fun _ _ ↦ ⟨(R B).nonempty.choose, (R B).nonempty.choose_spec, (hzero _ _).le⟩,
      fun _ _ ↦ ⟨(R A).nonempty.choose, (R A).nonempty.choose_spec, (hzero _ _).le⟩⟩
  exact le_antisymm (by simpa using lipschitzClusteringConst_le_of_lipschitzWith hR hLip) zero_le

/-- Transfer of Lipschitz clustering constants along a Lipschitz section-retraction pair:
if `g : X → Z` is `L₁`-Lipschitz, `f : Z → X` is `L₂`-Lipschitz, and `∀ x, f (g x) = x`, then
`lipschitzClusteringConst X n k ≤ L₂ * L₁ * lipschitzClusteringConst Z n k` for `1 ≤ k`. -/
theorem lipschitzClusteringConst_le_of_lipschitzSection {X Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Z] {n k : ℕ} (hk : 1 ≤ k)
    {g : X → Z} {f : Z → X} {L₁ L₂ : ℝ≥0}
    (hg : LipschitzWith L₁ g) (hf : LipschitzWith L₂ f) (hfg : ∀ x, f (g x) = x) :
    lipschitzClusteringConst X n k ≤
      (L₂ : ℝ≥0∞) * (L₁ : ℝ≥0∞) * lipschitzClusteringConst Z n k := by
  by_cases h0 : L₂ = 0 ∨ L₁ = 0
  · have hzero : ∀ x y : X, dist x y = 0 := fun x y ↦ by
      have h1 : dist x y ≤ (L₂ : ℝ) * ((L₁ : ℝ) * dist x y) := by
        calc dist x y = dist (f (g x)) (f (g y)) := by rw [hfg, hfg]
          _ ≤ (L₂ : ℝ) * dist (g x) (g y) := hf.dist_le_mul (g x) (g y)
          _ ≤ (L₂ : ℝ) * ((L₁ : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left (hg.dist_le_mul x y) L₂.coe_nonneg
      rcases h0 with rfl | rfl <;> exact le_antisymm (by simpa using h1) dist_nonneg
    rw [lipschitzClusteringConst_eq_zero_of_dist_eq_zero hk hzero]; exact zero_le
  · push Not at h0
    have hc0 : (L₂ : ℝ≥0∞) * (L₁ : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h0.1) (by exact_mod_cast h0.2)
    have hctop : (L₂ : ℝ≥0∞) * (L₁ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    rw [lipschitzClusteringConst_def Z, ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun R ↦ ?_; rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun hR ↦ ?_; rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun L ↦ ?_; rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun hLip ↦ ?_
    obtain ⟨hR', hLip'⟩ := hR.comp_lipschitz hg hf hfg hLip
    calc lipschitzClusteringConst X n k
        ≤ ((L₂ * L * L₁ : ℝ≥0) : ℝ≥0∞) := lipschitzClusteringConst_le_of_lipschitzWith hR' hLip'
      _ = (L₂ : ℝ≥0∞) * (L₁ : ℝ≥0∞) * (L : ℝ≥0∞) := by push_cast; ring

/-- Specialization of retraction transfer to an isometric embedding `g : X → Z` with an
`L`-Lipschitz retraction `f : Z → X`:
`lipschitzClusteringConst X n k ≤ L * lipschitzClusteringConst Z n k` for `1 ≤ k`. -/
theorem lipschitzClusteringConst_le_of_isometricRetract {X Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Z] {n k : ℕ} (hk : 1 ≤ k)
    {g : X → Z} {f : Z → X} {L : ℝ≥0}
    (hg : Isometry g) (hf : LipschitzWith L f) (hfg : ∀ x, f (g x) = x) :
    lipschitzClusteringConst X n k ≤ (L : ℝ≥0∞) * lipschitzClusteringConst Z n k := by
  simpa only [ENNReal.coe_one, mul_one] using
    lipschitzClusteringConst_le_of_lipschitzSection hk hg.lipschitzWith hf hfg

end RetractionTransfer
end Retractions

/-! ### Absolute Lipschitz Retracts and Kuratowski `ℓ^∞` Embedding -/

section AbsoluteLipschitzRetract
universe u

/-- A metric space `X` is an *absolute `C`-Lipschitz retract* if every isometric embedding of `X`
into a metric space `Y` (in the same universe) admits a `C`-Lipschitz retraction `r : Y → X`. -/
def IsAbsoluteLipschitzRetract (X : Type u) [MetricSpace X] (C : ℝ≥0) : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (ι : X → Y), Isometry ι →
    ∃ r : Y → X, LipschitzWith C r ∧ ∀ x, r (ι x) = x

/-- Definitional unfolding of `IsAbsoluteLipschitzRetract`. -/
theorem isAbsoluteLipschitzRetract_def (X : Type u) [MetricSpace X] (C : ℝ≥0) :
    IsAbsoluteLipschitzRetract X C ↔
      ∀ (Y : Type u) [MetricSpace Y] (ι : X → Y), Isometry ι →
        ∃ r : Y → X, LipschitzWith C r ∧ ∀ x, r (ι x) = x := Iff.rfl

/-- `IsAbsoluteLipschitzRetract` is monotone in the Lipschitz constant `C`. -/
theorem IsAbsoluteLipschitzRetract.mono {X : Type u} [MetricSpace X] {C₁ C₂ : ℝ≥0}
    (h : IsAbsoluteLipschitzRetract X C₁) (hC : C₁ ≤ C₂) :
    IsAbsoluteLipschitzRetract X C₂ := fun Y _ ι hι ↦ by
  obtain ⟨r, hrLip, hr⟩ := h Y ι hι; exact ⟨r, hrLip.weaken hC, hr⟩

private theorem lipschitzOnWith_one_invFun_range {X Y : Type*} [MetricSpace X] [Nonempty X]
    [MetricSpace Y] {ι : X → Y} (hι : Isometry ι) :
    LipschitzOnWith 1 (Function.invFun ι) (Set.range ι) := by
  have hleft : ∀ x, Function.invFun ι (ι x) = x := Function.leftInverse_invFun hι.injective
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  simp only [hleft, ENNReal.coe_one, one_mul, hι.edist_eq, le_rfl]

/-- For every index type `Γ`, the Banach space `ℓ^∞(Γ, ℝ)` (`lp (fun _ : Γ ↦ ℝ) ⊤`) is an
absolute `1`-Lipschitz retract. -/
theorem isAbsoluteLipschitzRetract_one_lp_infty (Γ : Type u) :
    IsAbsoluteLipschitzRetract (lp (fun _ : Γ ↦ ℝ) ⊤) 1 := fun _ _ _ hι ↦ by
  obtain ⟨r, hrLip, hreq⟩ := LipschitzOnWith.extend_lp_infty (lipschitzOnWith_one_invFun_range hι)
  exact ⟨r, hrLip, fun x ↦ by
    rw [← hreq (Set.mem_range_self x), Function.leftInverse_invFun hι.injective]⟩

/-- The real line `ℝ` is an absolute `1`-Lipschitz retract. -/
theorem isAbsoluteLipschitzRetract_one_real : IsAbsoluteLipschitzRetract ℝ 1 := fun _ _ _ hι ↦ by
  obtain ⟨r, hrLip, hreq⟩ := LipschitzOnWith.extend_real (lipschitzOnWith_one_invFun_range hι)
  exact ⟨r, hrLip, fun x ↦ by
    rw [← hreq (Set.mem_range_self x), Function.leftInverse_invFun hι.injective]⟩

/-- The Kuratowski embedding of a (not necessarily separable) pseudometric space `X` with basepoint
`x₀ : X` into `ℓ^∞(X, ℝ)`, sending `x` to `z ↦ dist x z - dist x₀ z`. -/
noncomputable def kuratowskiLpInftyEmbedding (X : Type u) [PseudoMetricSpace X] (x₀ : X) (x : X) :
    lp (fun _ : X ↦ ℝ) ⊤ :=
  ⟨fun z ↦ dist x z - dist x₀ z, memℓp_infty ⟨dist x x₀, by
    rintro _ ⟨z, rfl⟩; simpa [Real.norm_eq_abs] using abs_dist_sub_le x x₀ z⟩⟩

@[simp, grind =] theorem kuratowskiLpInftyEmbedding_apply (X : Type u) [PseudoMetricSpace X]
    (x₀ x z : X) : kuratowskiLpInftyEmbedding X x₀ x z = dist x z - dist x₀ z := rfl

@[simp] theorem kuratowskiLpInftyEmbedding_basepoint (X : Type u) [PseudoMetricSpace X] (x₀ : X) :
    kuratowskiLpInftyEmbedding X x₀ x₀ = 0 := by ext z; simp

/-- The Kuratowski map `x ↦ (z ↦ dist x z - dist x₀ z)` is an isometry `X → ℓ^∞(X, ℝ)`. -/
theorem isometry_kuratowskiLpInftyEmbedding (X : Type u) [PseudoMetricSpace X] (x₀ : X) :
    Isometry (kuratowskiLpInftyEmbedding X x₀) := by
  refine Isometry.of_dist_eq fun a b ↦ le_antisymm ?_ ?_
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le dist_nonneg fun z ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, kuratowskiLpInftyEmbedding_apply,
      sub_sub_sub_cancel_right, Real.norm_eq_abs]
    exact abs_dist_sub_le a b z
  · rw [dist_eq_norm]
    have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (kuratowskiLpInftyEmbedding X x₀ a - kuratowskiLpInftyEmbedding X x₀ b) b
    simpa only [FunLike.coe_sub, Pi.sub_apply, kuratowskiLpInftyEmbedding_apply,
      sub_sub_sub_cancel_right, dist_self, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg] using hle

/-- Every absolute `C`-Lipschitz retract `X` satisfies
`lipschitzClusteringConst X n k ≤ C * lipschitzClusteringConst (lp (fun _ : X ↦ ℝ) ⊤) n k`
for all `1 ≤ k`. -/
theorem IsAbsoluteLipschitzRetract.lipschitzClusteringConst_le_lp_infty
    {X : Type u} [MetricSpace X] {C : ℝ≥0} (hX : IsAbsoluteLipschitzRetract X C)
    {n k : ℕ} (hk : 1 ≤ k) :
    lipschitzClusteringConst X n k ≤
      (C : ℝ≥0∞) * lipschitzClusteringConst (lp (fun _ : X ↦ ℝ) ⊤) n k := by
  rcases isEmpty_or_nonempty X with hE | hne
  · rw [lipschitzClusteringConst_of_isEmpty]; exact zero_le
  · obtain ⟨x₀⟩ := hne
    obtain ⟨r, hrLip, hr⟩ := hX (lp (fun _ : X ↦ ℝ) ⊤)
      (kuratowskiLpInftyEmbedding X x₀) (isometry_kuratowskiLpInftyEmbedding X x₀)
    exact lipschitzClusteringConst_le_of_isometricRetract hk
      (isometry_kuratowskiLpInftyEmbedding X x₀) hrLip hr

end AbsoluteLipschitzRetract

/-! ### Common-Image Lemmas -/

section CommonImage

variable {X : Type*} [PseudoMetricSpace X]

private theorem exists_mem_dist_le_hausdorffDist_finset {A B : Finset X}
    (hA : A.Nonempty) (hB : B.Nonempty) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, dist a b ≤ Metric.hausdorffDist (A : Set X) (B : Set X) := by
  have hfin : Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      hA hB A.finite_toSet.isBounded B.finite_toSet.isBounded
  obtain ⟨b, hb, hinf⟩ := B.finite_toSet.isCompact.exists_infDist_eq_dist hB a
  exact ⟨b, hb, hinf ▸ Metric.infDist_le_hausdorffDist_of_mem ha hfin⟩

/-- Common-domain surjection lemma: for nonempty `A B : Finset X` and `m : ℕ` with
`A.card + B.card ≤ m`, there exist `f g : Fin m → X` surjecting onto `A` and `B` respectively such
that `dist (f i) (g i) ≤ Metric.hausdorffDist (A : Set X) (B : Set X)` for all `i : Fin m`. -/
theorem exists_common_image_of_hausdorffDist_le [DecidableEq X] {A B : Finset X}
    (hA : A.Nonempty) (hB : B.Nonempty) {m : ℕ} (hm : A.card + B.card ≤ m) :
    ∃ f g : Fin m → X, Finset.image f Finset.univ = A ∧ Finset.image g Finset.univ = B ∧
      ∀ i : Fin m, dist (f i) (g i) ≤ Metric.hausdorffDist (A : Set X) (B : Set X) := by
  have hAB : ∀ a : A, ∃ b ∈ B, dist a.val b ≤ Metric.hausdorffDist (A : Set X) (B : Set X) :=
    fun a ↦ exists_mem_dist_le_hausdorffDist_finset hA hB a.property
  have hBA : ∀ b : B, ∃ a ∈ A, dist a b.val ≤ Metric.hausdorffDist (A : Set X) (B : Set X) :=
    fun b ↦ by
      obtain ⟨a, ha, hab⟩ := exists_mem_dist_le_hausdorffDist_finset hB hA b.property
      exact ⟨a, ha, by rwa [dist_comm, Metric.hausdorffDist_comm] at hab⟩
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let a₀ : A := ⟨hA.choose, hA.choose_spec⟩
  let f : Fin m → X := fun i ↦
    if h1 : i.val < A.card then (eA ⟨i.val, h1⟩).val
    else if h2 : i.val - A.card < B.card then (hBA (eB ⟨i.val - A.card, h2⟩)).choose else a₀.val
  let g : Fin m → X := fun i ↦
    if h1 : i.val < A.card then (hAB (eA ⟨i.val, h1⟩)).choose
    else if h2 : i.val - A.card < B.card then (eB ⟨i.val - A.card, h2⟩).val else (hAB a₀).choose
  refine ⟨f, g, ?_, ?_, fun i ↦ ?_⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with h1 h2
      · exact (eA ⟨i.val, h1⟩).property
      · exact (hBA (eB ⟨i.val - A.card, h2⟩)).choose_spec.1
      · exact a₀.property
    · let j : Fin A.card := eA.symm ⟨x, hx⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.le_add_right _ _) hm)⟩, ?_⟩
      simp [f, j, j.isLt]
  · ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨i, rfl⟩; dsimp only [g]; split_ifs with h1 h2
      · exact (hAB (eA ⟨i.val, h1⟩)).choose_spec.1
      · exact (eB ⟨i.val - A.card, h2⟩).property
      · exact (hAB a₀).choose_spec.1
    · let j : Fin B.card := eB.symm ⟨y, hy⟩
      have hnot : ¬ A.card + j.val < A.card := by omega
      exact ⟨⟨A.card + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hm⟩,
        by simp [g, hnot, j, j.isLt]⟩
  · dsimp only [f, g]; split_ifs with h1 h2
    · exact (hAB (eA ⟨i.val, h1⟩)).choose_spec.2
    · exact (hBA (eB ⟨i.val - A.card, h2⟩)).choose_spec.2
    · exact (hAB a₀).choose_spec.2

/-- `FiniteSubset` wrapper for `exists_common_image_of_hausdorffDist_le`. -/
theorem FiniteSubset.exists_common_image [DecidableEq X] {n m : ℕ}
    (A B : FiniteSubset X n) (hm : A.val.card + B.val.card ≤ m) :
    ∃ f g : Fin m → X, Finset.image f Finset.univ = A.val ∧ Finset.image g Finset.univ = B.val ∧
      ∀ i : Fin m, dist (f i) (g i) ≤ dist A B :=
  exists_common_image_of_hausdorffDist_le A.nonempty B.nonempty hm

/-- Common-image maps lemma: for nonempty `A B : Finset X` and `r : ℝ` with
`Metric.hausdorffDist (A : Set X) (B : Set X) ≤ r`, there exist `f g : X → X` such that
`A.image f = B.image g`, `A.image f ⊆ A ∪ B`, `dist (f a) a ≤ r` for all `a ∈ A`, and
`dist (g b) b ≤ r` for all `b ∈ B`. -/
theorem exists_common_image_maps_of_hausdorffDist_le [DecidableEq X] {A B : Finset X}
    (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ}
    (hd : Metric.hausdorffDist (A : Set X) (B : Set X) ≤ r) :
    ∃ f g : X → X, A.image f = B.image g ∧ A.image f ⊆ A ∪ B ∧
      (∀ a ∈ A, dist (f a) a ≤ r) ∧ (∀ b ∈ B, dist (g b) b ≤ r) := by
  classical
  have hr : 0 ≤ r := Metric.hausdorffDist_nonneg.trans hd
  let valid : Finset (X × X) → Prop := fun R ↦
    (∀ p ∈ R, p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.1 p.2 ≤ r) ∧
    (∀ a ∈ A, ∃ b, (a, b) ∈ R) ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ R)
  let R₀ : Finset (X × X) := (A ×ˢ B).filter fun p ↦ dist p.1 p.2 ≤ r
  have hR₀ : valid R₀ := by
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [R₀, Finset.mem_filter, Finset.mem_product] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_dist_le_hausdorffDist_finset hA hB ha
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab.trans hd⟩⟩
    · obtain ⟨a, ha, hab⟩ := exists_mem_dist_le_hausdorffDist_finset hB hA hb
      rw [dist_comm, Metric.hausdorffDist_comm] at hab
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab.trans hd⟩⟩
  let fam : Finset (Finset (X × X)) := (A ×ˢ B).powerset.filter valid
  have hfam : fam.Nonempty := ⟨R₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hR₀⟩⟩
  obtain ⟨R, hRmem, hRmin⟩ := fam.exists_min_image Finset.card hfam
  obtain ⟨hRsub, hRrel, hRleft, hRright⟩ := Finset.mem_filter.mp hRmem
  have hno_both : ∀ a b, (a, b) ∈ R →
      ¬ ((∃ b', b' ≠ b ∧ (a, b') ∈ R) ∧ (∃ a', a' ≠ a ∧ (a', b) ∈ R)) := by
    rintro a b hab ⟨⟨b', hb', hab'⟩, ⟨a', ha', ha'b⟩⟩
    have hval : valid (R.erase (a, b)) := by
      refine ⟨fun p hp ↦ hRrel p (Finset.mem_of_mem_erase hp), fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · by_cases hxa : x = a
        · subst hxa; exact ⟨b', Finset.mem_erase.mpr ⟨by simp [hb'], hab'⟩⟩
        · obtain ⟨y, hxy⟩ := hRleft x hx; exact ⟨y, Finset.mem_erase.mpr ⟨by simp [hxa], hxy⟩⟩
      · by_cases hyb : y = b
        · subst hyb; exact ⟨a', Finset.mem_erase.mpr ⟨by simp [ha'], ha'b⟩⟩
        · obtain ⟨x, hxy⟩ := hRright y hy; exact ⟨x, Finset.mem_erase.mpr ⟨by simp [hyb], hxy⟩⟩
    have hcard := hRmin (R.erase (a, b)) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hRsub)),
        hval⟩)
    have hlt := Finset.card_erase_lt_of_mem hab
    omega
  let c : X × X → X := fun p ↦ if ∃ b', b' ≠ p.2 ∧ (p.1, b') ∈ R then p.1 else p.2
  have hc_left : ∀ a b b', (a, b) ∈ R → (a, b') ∈ R → c (a, b) = c (a, b') := by
    intro a b b' hab hab'; by_cases hbb' : b = b'
    · subst hbb'; rfl
    · have h1 : ∃ y, y ≠ b ∧ (a, y) ∈ R := ⟨b', Ne.symm hbb', hab'⟩
      have h2 : ∃ y, y ≠ b' ∧ (a, y) ∈ R := ⟨b, hbb', hab⟩
      simp [c, h1, h2]
  have hc_right : ∀ a a' b, (a, b) ∈ R → (a', b) ∈ R → c (a, b) = c (a', b) := by
    intro a a' b hab ha'b; by_cases haa' : a = a'
    · subst haa'; rfl
    · have h1 : ¬ ∃ y, y ≠ b ∧ (a, y) ∈ R := fun h ↦ hno_both a b hab ⟨h, a', Ne.symm haa', ha'b⟩
      have h2 : ¬ ∃ y, y ≠ b ∧ (a', y) ∈ R := fun h ↦ hno_both a' b ha'b ⟨h, a, haa', hab⟩
      simp [c, h1, h2]
  let f : X → X := fun a ↦ if ha : a ∈ A then c (a, (hRleft a ha).choose) else a
  let g : X → X := fun b ↦ if hb : b ∈ B then c ((hRright b hb).choose, b) else b
  have hf_eq : ∀ a b, (a, b) ∈ R → f a = c (a, b) := fun a b hab ↦ by
    have ha : a ∈ A := (hRrel (a, b) hab).1
    simp only [f, ha, ↓reduceDIte]; exact hc_left a _ b (hRleft a ha).choose_spec hab
  have hg_eq : ∀ a b, (a, b) ∈ R → g b = c (a, b) := fun a b hab ↦ by
    have hb : b ∈ B := (hRrel (a, b) hab).2.1
    simp only [g, hb, ↓reduceDIte]; exact hc_right _ a b (hRright b hb).choose_spec hab
  refine ⟨f, g, ?_, ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · ext z; simp only [Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩; obtain ⟨b, hab⟩ := hRleft a ha
      exact ⟨b, (hRrel (a, b) hab).2.1, (hg_eq a b hab).trans (hf_eq a b hab).symm⟩
    · rintro ⟨b, hb, rfl⟩; obtain ⟨a, hab⟩ := hRright b hb
      exact ⟨a, (hRrel (a, b) hab).1, (hf_eq a b hab).trans (hg_eq a b hab).symm⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    obtain ⟨b, hab⟩ := hRleft a ha
    rw [hf_eq a b hab]; dsimp only [c]
    split_ifs
    · exact Finset.mem_union_left B ha
    · exact Finset.mem_union_right A (hRrel (a, b) hab).2.1
  · obtain ⟨b, hab⟩ := hRleft a ha; rw [hf_eq a b hab]; dsimp only [c]
    split_ifs
    · simpa only [dist_self] using hr
    · rw [dist_comm]; exact (hRrel (a, b) hab).2.2
  · obtain ⟨a, hab⟩ := hRright b hb; rw [hg_eq a b hab]; dsimp only [c]
    split_ifs
    · exact (hRrel (a, b) hab).2.2
    · simpa only [dist_self] using hr

/-- `FiniteSubset` wrapper for `exists_common_image_maps_of_hausdorffDist_le`. -/
theorem FiniteSubset.exists_common_image_maps [DecidableEq X] {n : ℕ} (A B : FiniteSubset X n) :
    ∃ f g : X → X, A.val.image f = B.val.image g ∧ A.val.image f ⊆ A.val ∪ B.val ∧
      (∀ a ∈ A.val, dist (f a) a ≤ dist A B) ∧ (∀ b ∈ B.val, dist (g b) b ≤ dist A B) :=
  exists_common_image_maps_of_hausdorffDist_le A.nonempty B.nonempty le_rfl

end CommonImage

/-! ### Positive and Negative Nontrivial Witnesses -/

section Witnesses

/-- The midrange retraction on `ℝ`, sending a nonempty finite set `A` of cardinality at most `n`
to the singleton `{(min A + max A) / 2}`. For `n = 2`, this is the midpoint retraction. -/
noncomputable def midrangeRetractionReal (n : ℕ) (A : FiniteSubset ℝ n) : FiniteSubset ℝ 1 :=
  FiniteSubset.ofSingleton le_rfl ((A.val.min' A.nonempty + A.val.max' A.nonempty) / 2)

/-- Definitional unfolding of `midrangeRetractionReal`. -/
theorem midrangeRetractionReal_def (n : ℕ) (A : FiniteSubset ℝ n) :
    midrangeRetractionReal n A =
      FiniteSubset.ofSingleton le_rfl ((A.val.min' A.nonempty + A.val.max' A.nonempty) / 2) := rfl

/-- On a 2-point set `{x, y} ⊆ ℝ`, `midrangeRetractionReal 2` is the midpoint `{(x + y) / 2}`. -/
theorem midrangeRetractionReal_ofPair (x y : ℝ) :
    midrangeRetractionReal 2 (FiniteSubset.ofPair le_rfl x y) =
      FiniteSubset.ofSingleton le_rfl ((x + y) / 2) := by
  let P := FiniteSubset.ofPair (le_refl 2) x y
  have hmin : P.val.min' P.nonempty = min x y :=
    le_antisymm (le_min (Finset.min'_le _ _ (by simp [P])) (Finset.min'_le _ _ (by simp [P])))
      (Finset.le_min' _ _ _ fun z hz ↦ ((FiniteSubset.mem_ofPair le_rfl x y z).mp hz).elim
        (fun h ↦ h ▸ min_le_left _ _) (fun h ↦ h ▸ min_le_right _ _))
  have hmax : P.val.max' P.nonempty = max x y :=
    le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ((FiniteSubset.mem_ofPair le_rfl x y z).mp hz).elim
        (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ h ▸ le_max_right _ _))
      (max_le (Finset.le_max' _ _ (by simp [P])) (Finset.le_max' _ _ (by simp [P])))
  change midrangeRetractionReal 2 P = _; rw [midrangeRetractionReal_def, hmin, hmax, min_add_max]

/-- `midrangeRetractionReal n` is a finite-subset retraction
`FiniteSubset ℝ n → FiniteSubset ℝ 1`. -/
theorem isFiniteSubsetRetraction_midrangeRetractionReal (n : ℕ) :
    IsFiniteSubsetRetraction (midrangeRetractionReal n) := by
  intro A hA
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm hA A.one_le_card)
  have hmin : A.val.min' A.nonempty = x := le_antisymm
    (Finset.min'_le _ _ (by rw [hx]; exact Finset.mem_singleton_self x))
    (Finset.le_min' _ _ _ fun z hz ↦ by rw [hx, Finset.mem_singleton] at hz; exact hz.ge)
  have hmax : A.val.max' A.nonempty = x := le_antisymm
    (Finset.max'_le _ _ _ fun z hz ↦ by rw [hx, Finset.mem_singleton] at hz; exact hz.le)
    (Finset.le_max' _ _ (by rw [hx]; exact Finset.mem_singleton_self x))
  rw [midrangeRetractionReal_def, FiniteSubset.ofSingleton_val, hmin, hmax, hx]; congr 1; ring

/-- `midrangeRetractionReal n` is `1`-Lipschitz. -/
theorem lipschitzWith_one_midrangeRetractionReal (n : ℕ) :
    LipschitzWith 1 (midrangeRetractionReal n) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, midrangeRetractionReal_def, midrangeRetractionReal_def,
    FiniteSubset.dist_ofSingleton, Real.dist_eq]
  set a₁ := A.val.min' A.nonempty; set a₂ := A.val.max' A.nonempty
  set b₁ := B.val.min' B.nonempty; set b₂ := B.val.max' B.nonempty
  have hmin_le : |a₁ - b₁| ≤ dist A B := by
    obtain ⟨a, ha, hab⟩ := FiniteSubset.exists_mem_dist_le' A B (B.val.min'_mem B.nonempty)
    obtain ⟨b, hb, hba⟩ := FiniteSubset.exists_mem_dist_le A B (A.val.min'_mem A.nonempty)
    rw [Real.dist_eq, abs_le] at hab hba
    exact abs_le.mpr ⟨by linarith [show b₁ ≤ b from Finset.min'_le B.val b hb, hba.1],
      by linarith [show a₁ ≤ a from Finset.min'_le A.val a ha, hab.2]⟩
  have hmax_le : |a₂ - b₂| ≤ dist A B := by
    obtain ⟨a, ha, hab⟩ := FiniteSubset.exists_mem_dist_le' A B (B.val.max'_mem B.nonempty)
    obtain ⟨b, hb, hba⟩ := FiniteSubset.exists_mem_dist_le A B (A.val.max'_mem A.nonempty)
    rw [Real.dist_eq, abs_le] at hab hba
    exact abs_le.mpr ⟨by linarith [show a ≤ a₂ from Finset.le_max' A.val a ha, hab.1],
      by linarith [show b ≤ b₂ from Finset.le_max' B.val b hb, hba.2]⟩
  rw [show (a₁ + a₂) / 2 - (b₁ + b₂) / 2 = (a₁ - b₁ + (a₂ - b₂)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (a₁ - b₁) (a₂ - b₂)]

/-- Positive nontrivial witness: for every `n ≥ 1`, `lipschitzClusteringConst ℝ n 1 = 1`. -/
theorem lipschitzClusteringConst_real_one {n : ℕ} (hn : 1 ≤ n) :
    lipschitzClusteringConst ℝ n 1 = 1 := by
  have hle : lipschitzClusteringConst ℝ n 1 ≤ 1 := by
    simpa using lipschitzClusteringConst_le_of_lipschitzWith
      (isFiniteSubsetRetraction_midrangeRetractionReal n)
      (lipschitzWith_one_midrangeRetractionReal n)
  exact le_antisymm hle (one_le_lipschitzClusteringConst le_rfl hn ⟨0, 1, by simp⟩)

/-- Explicit midpoint witness on `ℝ`: `lipschitzClusteringConst ℝ 2 1 = 1`. -/
theorem lipschitzClusteringConst_real_two_one : lipschitzClusteringConst ℝ 2 1 = 1 :=
  lipschitzClusteringConst_real_one (by decide)

/-- Negative nontrivial witness: a constant map on `FiniteSubset ℝ n` into `FiniteSubset ℝ k`
fails `IsFiniteSubsetRetraction` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem not_isFiniteSubsetRetraction_const_real {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (c : ℝ) :
    ¬ IsFiniteSubsetRetraction (fun _ : FiniteSubset ℝ n ↦ FiniteSubset.ofSingleton hk c) := by
  intro hR
  have h := hR (FiniteSubset.ofSingleton hn (c + 1)) (by simpa using hk)
  have hmem : c + 1 ∈ ({c} : Finset ℝ) := by
    rw [FiniteSubset.ofSingleton_val, FiniteSubset.ofSingleton_val] at h
    rw [h]; exact Finset.mem_singleton_self _
  linarith [Finset.mem_singleton.mp hmem]

/-- Negative nontrivial witness: `ℤ` is not an absolute `C`-Lipschitz retract for any `C : ℝ≥0`,
since composing a retraction from `ℓ^∞(ℤ, ℝ)` with a line segment gives a continuous map
`ℝ → ℤ` taking both values `0` and `1`. -/
theorem not_isAbsoluteLipschitzRetract_int (C : ℝ≥0) : ¬ IsAbsoluteLipschitzRetract ℤ C := by
  intro hALR
  obtain ⟨r, hrLip, hr⟩ := hALR (lp (fun _ : ℤ ↦ ℝ) ⊤)
    (kuratowskiLpInftyEmbedding ℤ 0) (isometry_kuratowskiLpInftyEmbedding ℤ 0)
  let γ : ℝ → ℤ := fun t ↦ r (t • kuratowskiLpInftyEmbedding ℤ 0 1)
  have hcont : Continuous γ := hrLip.continuous.comp (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = 0 := by simpa [γ, zero_smul, kuratowskiLpInftyEmbedding_basepoint] using hr 0
  have hγ1 : γ 1 = 1 := by simpa [γ, one_smul] using hr 1
  have hclopen : IsClopen (γ ⁻¹' {(0 : ℤ)}) := (isClopen_discrete _).preimage hcont
  have huniv := hclopen.eq_univ ⟨(0 : ℝ), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hγ0)⟩
  have h1 : (1 : ℝ) ∈ γ ⁻¹' {(0 : ℤ)} := by rw [huniv]; trivial
  exact one_ne_zero (hγ1.symm.trans (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h1)))

end Witnesses
end Metric
