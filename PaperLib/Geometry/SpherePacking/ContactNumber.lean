module

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sphere Packings, Contact Graphs, and Maximal Contact Numbers

Metric, combinatorial, and Euclidean theory of equal-radius sphere packings, kissing
configurations, contact graphs, tangential contact points, and maximal contact numbers.

## Main declarations

- `IsSpherePacking`, `IsKissingConfiguration`, `sphereContactGraph`,
  `sphereContactGraph_half_le_unitDistGraph`, `contactNeighbors`, `contactDegree`, `contactPairs`,
  `contactNumber`, `two_mul_contactNumber_eq_sum_contactDegree`,
  `contactNumber_le_of_forall_contactDegree_le`
- `contactPointSet`, `inter_closedBall_eq_singleton_of_dist_eq_two_mul`,
  `IsSpherePacking.inter_closedBall_subsingleton`,
  `IsSpherePacking.contactPairsEquivContactPointSet`,
  `IsSpherePacking.ncard_contactPointSet_eq_contactNumber`
- `subsetMaxContactNumber`, `euclideanMaxContactNumber`,
  `subsetMaxContactNumber_univ_eq_euclideanMaxContactNumber`,
  `euclideanMaxContactNumber_le_euclideanMaxUnitDistances`,
  `euclideanMaxContactNumber_eq_choose_two`, `euclideanMaxContactNumber_add_two_le`,
  `euclideanMaxContactNumber_five_three`, `euclideanMaxContactNumber_six_three`
-/

@[expose] public section

namespace EuclideanGeometry

open scoped Pointwise

/-! ### Sphere packings and kissing configurations -/

section PackingAndKissing

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']

/-- `S` is a radius-`r` sphere packing if `0 < r` and distinct points have distance `≥ 2 * r`. -/
def IsSpherePacking (r : ℝ) (S : Set E) : Prop :=
  0 < r ∧ S.Pairwise fun x y ↦ 2 * r ≤ dist x y

theorem isSpherePacking_def (r : ℝ) (S : Set E) :
    IsSpherePacking r S = (0 < r ∧ S.Pairwise fun x y ↦ 2 * r ≤ dist x y) := rfl

@[simp, grind =]
theorem isSpherePacking_iff {r : ℝ} {S : Set E} :
    IsSpherePacking r S ↔ 0 < r ∧ S.Pairwise fun x y ↦ 2 * r ≤ dist x y := Iff.rfl

theorem IsSpherePacking.pos {r : ℝ} {S : Set E} (h : IsSpherePacking r S) : 0 < r := h.1

theorem IsSpherePacking.dist_le {r : ℝ} {S : Set E} (h : IsSpherePacking r S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : 2 * r ≤ dist x y := h.2 hx hy hxy

theorem IsSpherePacking.mono {r : ℝ} {S T : Set E} (h : IsSpherePacking r S) (hTS : T ⊆ S) :
    IsSpherePacking r T := ⟨h.1, h.2.mono hTS⟩

theorem isSpherePacking_empty_iff {r : ℝ} : IsSpherePacking r (∅ : Set E) ↔ 0 < r := by simp

theorem isSpherePacking_singleton_iff {r : ℝ} {x : E} :
    IsSpherePacking r ({x} : Set E) ↔ 0 < r := by simp

/-- Metric isometries preserve sphere packings of radius `r`. -/
theorem IsSpherePacking.image_isometry {r : ℝ} {S : Set E} (h : IsSpherePacking r S)
    {f : E → E'} (hf : Isometry f) : IsSpherePacking r (f '' S) :=
  ⟨h.1, fun _ ⟨_, hx, hx'⟩ _ ⟨_, hy, hy'⟩ hne ↦ hx' ▸ hy' ▸ by
    dsimp only; rw [hf.dist_eq]; exact h.2 hx hy fun hxy ↦ hne (hx' ▸ hy' ▸ congrArg f hxy)⟩

/-- Linear isometric equivalences preserve sphere packings of radius `r`. -/
theorem IsSpherePacking.image_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    {r : ℝ} {S : Set F} (h : IsSpherePacking r S) (e : F ≃ₗᵢ[ℝ] F') :
    IsSpherePacking r (e '' S) := h.image_isometry e.isometry

/-- Positive dilation by `c > 0` scales a sphere packing of radius `r` to radius `c * r`. -/
theorem IsSpherePacking.image_smul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {r c : ℝ} (hc : 0 < c) {S : Set F} (h : IsSpherePacking r S) :
    IsSpherePacking (c * r) (c • S) := by
  refine ⟨mul_pos hc h.1, fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ hne ↦ ?_⟩
  subst hx'; subst hy'; rw [dist_smul₀, Real.norm_of_nonneg hc.le]
  have hle := h.2 hx hy fun hxy ↦ hne (congrArg (c • ·) hxy); nlinarith

/-- Positive witness on `ℝ`: `{0, 2}` is a sphere packing of radius `1`. -/
theorem exists_isSpherePacking_real :
    ∃ (r : ℝ) (S : Set ℝ), S.Nontrivial ∧ IsSpherePacking r S :=
  ⟨1, {0, 2}, ⟨0, by simp, 2, by simp, by norm_num⟩, by norm_num, by
    rintro x (rfl | rfl) y (rfl | rfl) h <;> first | exact absurd rfl h | norm_num [Real.dist_eq]⟩

/-- Negative witness on `ℝ`: `{0, 1}` is not a sphere packing of radius `1`. -/
theorem exists_not_isSpherePacking_real :
    ∃ (r : ℝ) (S : Set ℝ), 0 < r ∧ S.Nontrivial ∧ ¬ IsSpherePacking r S :=
  ⟨1, {0, 1}, by norm_num, ⟨0, by simp, 1, by simp, by norm_num⟩, fun h ↦ by
    have hle := h.dist_le (x := (0 : ℝ)) (y := (1 : ℝ)) (by simp) (by simp) (by norm_num)
    norm_num [Real.dist_eq] at hle⟩

/-- A radius-`r` kissing configuration around `x`: a packing at distance `2 * r` from `x`. -/
def IsKissingConfiguration (r : ℝ) (x : E) (S : Set E) : Prop :=
  IsSpherePacking r S ∧ ∀ y ∈ S, dist x y = 2 * r

theorem isKissingConfiguration_def (r : ℝ) (x : E) (S : Set E) :
    IsKissingConfiguration r x S = (IsSpherePacking r S ∧ ∀ y ∈ S, dist x y = 2 * r) := rfl

@[simp, grind =]
theorem isKissingConfiguration_iff {r : ℝ} {x : E} {S : Set E} :
    IsKissingConfiguration r x S ↔ IsSpherePacking r S ∧ ∀ y ∈ S, dist x y = 2 * r := Iff.rfl

theorem IsKissingConfiguration.isSpherePacking {r : ℝ} {x : E} {S : Set E}
    (h : IsKissingConfiguration r x S) : IsSpherePacking r S := h.1

theorem IsKissingConfiguration.dist_eq {r : ℝ} {x : E} {S : Set E}
    (h : IsKissingConfiguration r x S) {y : E} (hy : y ∈ S) : dist x y = 2 * r := h.2 y hy

/-- Inserting the central sphere `x` into a kissing configuration `S` yields a sphere packing. -/
theorem IsKissingConfiguration.insert_isSpherePacking {r : ℝ} {x : E} {S : Set E}
    (h : IsKissingConfiguration r x S) : IsSpherePacking r (insert x S) :=
  ⟨h.1.1, h.1.2.insert fun y hy _ ↦ ⟨(h.2 y hy).ge, by rw [dist_comm, h.2 y hy]⟩⟩

/-- Positive witness on `ℝ`: `{-2, 2}` is a kissing configuration of radius `1` around `0`. -/
theorem exists_isKissingConfiguration_real :
    ∃ (r : ℝ) (x : ℝ) (S : Set ℝ), S.Nontrivial ∧ IsKissingConfiguration r x S :=
  ⟨1, 0, {-2, 2}, ⟨-2, by simp, 2, by simp, by norm_num⟩, ⟨by norm_num, by
    rintro a (rfl | rfl) b (rfl | rfl) h <;> first | exact absurd rfl h | norm_num [Real.dist_eq]⟩,
    by rintro y (rfl | rfl) <;> norm_num [Real.dist_eq]⟩

/-- Negative witness on `ℝ`: `{0, 2}` is a sphere packing but not a kissing configuration at `0`. -/
theorem exists_not_isKissingConfiguration_real :
    ∃ (r : ℝ) (x : ℝ) (S : Set ℝ),
      S.Nontrivial ∧ IsSpherePacking r S ∧ ¬ IsKissingConfiguration r x S :=
  ⟨1, 0, {0, 2}, ⟨0, by simp, 2, by simp, by norm_num⟩, ⟨by norm_num, by
    rintro a (rfl | rfl) b (rfl | rfl) h <;> first | exact absurd rfl h | norm_num [Real.dist_eq]⟩,
    fun h ↦ by have h0 := h.dist_eq (y := (0 : ℝ)) (by simp); norm_num [Real.dist_eq] at h0⟩

end PackingAndKissing

/-! ### Contact graphs, neighbors, degrees, pairs, and contact numbers -/

section ContactGraphAndCounts

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']

/-- The sphere contact graph of radius `r` on `S`: distinct centers in `S` at distance `2 * r`. -/
def sphereContactGraph (r : ℝ) (S : Set E) : SimpleGraph E where
  Adj x y := x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ dist x y = 2 * r
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm, h.2.2.2]⟩
  loopless.irrefl _ h := h.2.2.1 rfl

theorem sphereContactGraph_def (r : ℝ) (S : Set E) :
    sphereContactGraph r S =
      SimpleGraph.mk (fun x y ↦ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ dist x y = 2 * r)
        ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm, h.2.2.2]⟩⟩
        ⟨fun _ h ↦ h.2.2.1 rfl⟩ := rfl

@[simp, grind =]
theorem sphereContactGraph_adj {r : ℝ} {S : Set E} {x y : E} :
    (sphereContactGraph r S).Adj x y ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ dist x y = 2 * r := Iff.rfl

/-- At radius `1 / 2`, `sphereContactGraph (1 / 2) S` is a subgraph of `unitDistGraph M`. -/
theorem sphereContactGraph_half_le_unitDistGraph {M : Type*} [MetricSpace M] (S : Set M) :
    sphereContactGraph (1 / 2) S ≤ SimpleGraph.unitDistGraph M := fun _ _ h ↦ by
  rw [SimpleGraph.unitDistGraph_adj]; have hd := h.2.2.2; norm_num at hd; exact hd

/-- The radius-`r` contact neighbors of `x` within `S`. -/
def contactNeighbors (r : ℝ) (S : Set E) (x : E) : Set E :=
  { y ∈ S | y ≠ x ∧ dist x y = 2 * r }

theorem contactNeighbors_def (r : ℝ) (S : Set E) (x : E) :
    contactNeighbors r S x = { y ∈ S | y ≠ x ∧ dist x y = 2 * r } := rfl

@[simp, grind =]
theorem mem_contactNeighbors_iff {r : ℝ} {S : Set E} {x y : E} :
    y ∈ contactNeighbors r S x ↔ y ∈ S ∧ y ≠ x ∧ dist x y = 2 * r := Iff.rfl

@[simp, grind =]
theorem contactNeighbors_empty (r : ℝ) (x : E) : contactNeighbors r (∅ : Set E) x = ∅ := by
  ext y; simp

theorem contactNeighbors_subset (r : ℝ) (S : Set E) (x : E) :
    contactNeighbors r S x ⊆ S := fun _ hy ↦ hy.1

theorem contactNeighbors_mono {r : ℝ} {S T : Set E} (hTS : T ⊆ S) (x : E) :
    contactNeighbors r T x ⊆ contactNeighbors r S x := fun _ hy ↦ ⟨hTS hy.1, hy.2⟩

private theorem contactNeighbors_image_of_inj {f : E → E'} (hinj : Function.Injective f)
    (hdist : ∀ a b, dist (f a) (f b) = dist a b) (r : ℝ) (S : Set E) (x : E) :
    contactNeighbors r (f '' S) (f x) = f '' contactNeighbors r S x :=
  Set.ext fun _ ↦
    ⟨fun ⟨⟨y, hy, hy'⟩, hne, hd⟩ ↦ hy' ▸ ⟨y, ⟨hy, fun h ↦ hne (hy' ▸ congrArg f h),
        by rwa [← hdist, hy']⟩, rfl⟩,
      fun ⟨y, ⟨hy, hne, hd⟩, hy'⟩ ↦ hy' ▸ ⟨⟨y, hy, rfl⟩, hinj.ne hne, by rw [hdist, hd]⟩⟩

/-- Metric isometries commute with contact neighborhoods. -/
theorem contactNeighbors_image_isometry {M : Type*} [MetricSpace M] {f : M → E'}
    (hf : Isometry f) (r : ℝ) (S : Set M) (x : M) :
    contactNeighbors r (f '' S) (f x) = f '' contactNeighbors r S x :=
  contactNeighbors_image_of_inj hf.injective hf.dist_eq r S x

/-- Linear isometric equivalences commute with contact neighborhoods. -/
theorem contactNeighbors_image_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') (r : ℝ) (S : Set F) (x : F) :
    contactNeighbors r (e '' S) (e x) = e '' contactNeighbors r S x :=
  contactNeighbors_image_of_inj e.injective e.dist_map r S x

/-- The contact degree of `x` in `S` at radius `r`: `(contactNeighbors r S x).ncard`. -/
noncomputable def contactDegree (r : ℝ) (S : Set E) (x : E) : ℕ := (contactNeighbors r S x).ncard

theorem contactDegree_def (r : ℝ) (S : Set E) (x : E) :
    contactDegree r S x = (contactNeighbors r S x).ncard := rfl

@[simp, grind =]
theorem contactDegree_empty (r : ℝ) (x : E) : contactDegree r (∅ : Set E) x = 0 := by
  simp [contactDegree]

theorem contactDegree_mono {r : ℝ} {S T : Set E} (hS : S.Finite) (hTS : T ⊆ S) (x : E) :
    contactDegree r T x ≤ contactDegree r S x :=
  Set.ncard_le_ncard (contactNeighbors_mono hTS x) (hS.subset (contactNeighbors_subset r S x))

/-- Metric isometries preserve contact degrees. -/
theorem contactDegree_image_isometry {M : Type*} [MetricSpace M] {f : M → E'}
    (hf : Isometry f) (r : ℝ) (S : Set M) (x : M) :
    contactDegree r (f '' S) (f x) = contactDegree r S x := by
  simp [contactDegree, contactNeighbors_image_isometry hf,
    Set.ncard_image_of_injective _ hf.injective]

/-- Linear isometric equivalences preserve contact degrees. -/
theorem contactDegree_image_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') (r : ℝ) (S : Set F) (x : F) :
    contactDegree r (e '' S) (e x) = contactDegree r S x := by
  simp [contactDegree, contactNeighbors_image_linearIsometryEquiv e,
    Set.ncard_image_of_injective _ e.injective]

/-- The set of unordered contact pairs of radius `r` in `S`. -/
def contactPairs (r : ℝ) (S : Set E) : Set (Sym2 E) :=
  { e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = 2 * r ∧ e = s(x, y) }

theorem contactPairs_def (r : ℝ) (S : Set E) :
    contactPairs r S = { e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = 2 * r ∧ e = s(x, y) } := rfl

@[simp, grind =]
theorem mem_contactPairs_iff {r : ℝ} {S : Set E} {e : Sym2 E} :
    e ∈ contactPairs r S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = 2 * r ∧ e = s(x, y) := Iff.rfl

@[simp, grind =]
theorem contactPairs_empty (r : ℝ) : contactPairs r (∅ : Set E) = ∅ := by ext e; simp

@[simp, grind =]
theorem contactPairs_singleton (r : ℝ) (x : E) : contactPairs r ({x} : Set E) = ∅ := by ext e; simp

theorem contactPairs_mono {r : ℝ} {S T : Set E} (hTS : T ⊆ S) :
    contactPairs r T ⊆ contactPairs r S :=
  fun _ ⟨x, hx, y, hy, hne, hd, he⟩ ↦ ⟨x, hTS hx, y, hTS hy, hne, hd, he⟩

/-- A finite set of centers determines finitely many contact pairs. -/
theorem finite_contactPairs {r : ℝ} {S : Set E} (hS : S.Finite) : (contactPairs r S).Finite :=
  ((hS.prod hS).image fun p : E × E ↦ s(p.1, p.2)).subset
    fun _ ⟨x, hx, y, hy, _, _, he⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, he.symm⟩

private theorem contactPairs_image_of_injOn {f : E → E'} {r r' : ℝ} {S : Set E}
    (hinj : Set.InjOn f S) (hdist : ∀ a b, dist (f a) (f b) = 2 * r' ↔ dist a b = 2 * r) :
    contactPairs r' (f '' S) = Sym2.map f '' contactPairs r S := Set.ext fun _ ↦
  ⟨fun ⟨_, ⟨x, hx, hx'⟩, _, ⟨y, hy, hy'⟩, hne, hd, he⟩ ↦
      ⟨s(x, y), ⟨x, hx, y, hy, fun h ↦ hne (hx' ▸ hy' ▸ congrArg f h),
        (hdist x y).mp (hx' ▸ hy' ▸ hd), rfl⟩, by simp [hx', hy', he]⟩,
    fun ⟨_, ⟨x, hx, y, hy, hne, hd, he⟩, hm⟩ ↦
      ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun h ↦ hne (hinj hx hy h), (hdist x y).mpr hd,
        hm ▸ he ▸ rfl⟩⟩

/-- Metric isometries push forward contact pairs via `Sym2.map`. -/
theorem contactPairs_image_isometry {M : Type*} [MetricSpace M] {f : M → E'}
    (hf : Isometry f) (r : ℝ) (S : Set M) :
    contactPairs r (f '' S) = Sym2.map f '' contactPairs r S :=
  contactPairs_image_of_injOn hf.injective.injOn fun a b ↦ by rw [hf.dist_eq]

private theorem edgeSet_sphereContactGraph (r : ℝ) (S : Set E) :
    (sphereContactGraph r S).edgeSet = contactPairs r S := by
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, sphereContactGraph_adj, mem_contactPairs_iff]
    refine ⟨fun h ↦ ⟨x, h.1, y, h.2.1, h.2.2.1, h.2.2.2, rfl⟩, fun ⟨_, ha, _, hb, hne, hd, h⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hne, hd⟩
    · exact ⟨hb, ha, hne.symm, by rw [dist_comm, hd]⟩

/-- The contact number of `S` at radius `r`: `(contactPairs r S).ncard`. -/
noncomputable def contactNumber (r : ℝ) (S : Set E) : ℕ := (contactPairs r S).ncard

theorem contactNumber_def :
    (contactNumber : ℝ → Set E → ℕ) = fun r S ↦ (contactPairs r S).ncard := rfl

theorem contactNumber_apply (r : ℝ) (S : Set E) : contactNumber r S = (contactPairs r S).ncard :=
  rfl

@[simp, grind =]
theorem contactNumber_empty (r : ℝ) : contactNumber r (∅ : Set E) = 0 := by simp [contactNumber]

@[simp, grind =]
theorem contactNumber_singleton (r : ℝ) (x : E) : contactNumber r ({x} : Set E) = 0 := by
  simp [contactNumber]

theorem contactNumber_mono {r : ℝ} {S T : Set E} (hS : S.Finite) (hTS : T ⊆ S) :
    contactNumber r T ≤ contactNumber r S :=
  Set.ncard_le_ncard (contactPairs_mono hTS) (finite_contactPairs hS)

private theorem contactNumber_eq_card_induce_edgeFinset (r : ℝ) (S : Finset E)
    [DecidableRel ((sphereContactGraph r (S : Set E)).induce (S : Set E)).Adj] :
    contactNumber r (S : Set E) =
      ((sphereContactGraph r (S : Set E)).induce (S : Set E)).edgeFinset.card := by
  let H : SimpleGraph S := (sphereContactGraph r (S : Set E)).induce (S : Set E)
  rw [contactNumber, ← edgeSet_sphereContactGraph, Set.ncard_def, ← H.card_edgeSet,
    ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective
    (fun e : H.edgeSet ↦ ⟨Sym2.map Subtype.val e.val, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y => exact he⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)),
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ x y => exact ⟨⟨s(⟨x, he.1⟩, ⟨y, he.2.1⟩), he⟩, rfl⟩⟩)).symm

/-- Any finite center set `S` has at most `S.ncard.choose 2` contact pairs. -/
theorem contactNumber_le_choose_two {r : ℝ} {S : Set E} (hS : S.Finite) :
    contactNumber r S ≤ S.ncard.choose 2 := by
  classical
  let F : Finset E := hS.toFinset; have hF : (F : Set E) = S := hS.coe_toFinset
  rw [show S.ncard = F.card by rw [← hF, Set.ncard_coe_finset], ← hF,
    contactNumber_eq_card_induce_edgeFinset r F]
  simpa [Fintype.card_coe] using
    ((sphereContactGraph r (F : Set E)).induce (F : Set E)).card_edgeFinset_le_card_choose_two

/-- Handshaking identity: `2 * contactNumber r S = ∑ x ∈ S, contactDegree r S x`. -/
theorem two_mul_contactNumber_eq_sum_contactDegree (r : ℝ) (S : Finset E) :
    2 * contactNumber r (S : Set E) = ∑ x ∈ S, contactDegree r (S : Set E) x := by
  classical
  let H : SimpleGraph S := (sphereContactGraph r (S : Set E)).induce (S : Set E)
  rw [contactNumber_eq_card_induce_edgeFinset r S, ← H.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [contactDegree, ← H.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  exact Set.ncard_congr (fun y _ ↦ (y : E)) (fun ⟨_, hy⟩ hxy ↦ ⟨hy, hxy.2.2.1.symm, hxy.2.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y ⟨hy, hne, hd⟩ ↦ ⟨⟨y, hy⟩, ⟨x.property, hy, hne.symm, hd⟩, rfl⟩)

/-- Degree bound: if `contactDegree r S x ≤ k` on finite `S`, then `2 * c ≤ k * |S|`. -/
theorem contactNumber_le_of_forall_contactDegree_le {r : ℝ} {S : Set E} {k : ℕ}
    (hS : S.Finite) (hdeg : ∀ x ∈ S, contactDegree r S x ≤ k) :
    2 * contactNumber r S ≤ k * S.ncard := by
  let F : Finset E := hS.toFinset; have hF : (F : Set E) = S := hS.coe_toFinset
  rw [show S.ncard = F.card by rw [← hF, Set.ncard_coe_finset], ← hF,
    two_mul_contactNumber_eq_sum_contactDegree r F]
  exact (Finset.sum_le_sum fun x hx ↦ hF.symm ▸ hdeg x (hF ▸ hx)).trans (by simp [Nat.mul_comm])

/-- Metric isometries preserve contact numbers. -/
theorem contactNumber_image_isometry {M : Type*} [MetricSpace M] {f : M → E'}
    (hf : Isometry f) (r : ℝ) (S : Set M) :
    contactNumber r (f '' S) = contactNumber r S := by
  simp [contactNumber, contactPairs_image_isometry hf,
    Set.ncard_image_of_injective _ (Sym2.map.injective hf.injective)]

/-- Linear isometric equivalences preserve contact numbers. -/
theorem contactNumber_image_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') (r : ℝ) (S : Set F) :
    contactNumber r (e '' S) = contactNumber r S := by
  simp [contactNumber, contactPairs_image_of_injOn e.injective.injOn (fun a b ↦ by rw [e.dist_map]),
    Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Positive dilation by `c > 0` preserves contact numbers when the radius scales by `c`. -/
theorem contactNumber_image_smul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (r : ℝ) (S : Set F) :
    contactNumber (c * r) (c • S) = contactNumber r S := by
  have hinj : Function.Injective (fun x : F ↦ c • x) := smul_right_injective F hc.ne'
  have hdist : ∀ a b : F, dist (c • a) (c • b) = 2 * (c * r) ↔ dist a b = 2 * r := fun a b ↦ by
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]; constructor <;> intro h <;> nlinarith
  rw [contactNumber, ← Set.image_smul, contactPairs_image_of_injOn hinj.injOn hdist,
    Set.ncard_image_of_injective _ (Sym2.map.injective hinj), contactNumber]

end ContactGraphAndCounts

/-! ### Tangential closed-ball contact geometry -/

section TangentialContact

/-- Tangential contact points of radius-`r` closed balls centered at distinct points of `S`. -/
def contactPointSet {E : Type*} [PseudoMetricSpace E] (r : ℝ) (S : Set E) : Set E :=
  { z | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ z ∈ Metric.closedBall x r ∩ Metric.closedBall y r }

theorem contactPointSet_def {E : Type*} [PseudoMetricSpace E] (r : ℝ) (S : Set E) :
    contactPointSet r S =
      { z | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ z ∈ Metric.closedBall x r ∩ Metric.closedBall y r } := rfl

@[simp, grind =]
theorem mem_contactPointSet_iff {E : Type*} [PseudoMetricSpace E] {r : ℝ} {S : Set E} {z : E} :
    z ∈ contactPointSet r S ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ z ∈ Metric.closedBall x r ∩ Metric.closedBall y r := Iff.rfl

private theorem dist_eq_two_mul_of_mem_inter_closedBall {E : Type*} [PseudoMetricSpace E]
    {r : ℝ} {S : Set E} (hS : IsSpherePacking r S) {x y z : E}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hz : z ∈ Metric.closedBall x r ∩ Metric.closedBall y r) : dist x y = 2 * r :=
  le_antisymm (by
    linarith [dist_triangle x z y, dist_comm x z, Metric.mem_closedBall.mp hz.1,
      Metric.mem_closedBall.mp hz.2]) (hS.dist_le hx hy hxy)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Two radius-`r` closed balls at distance `2 * r` intersect precisely at the midpoint. -/
theorem inter_closedBall_eq_singleton_of_dist_eq_two_mul {r : ℝ} {x y : E}
    (hxy : dist x y = 2 * r) :
    Metric.closedBall x r ∩ Metric.closedBall y r = {midpoint ℝ x y} := by
  have hr : 0 ≤ r := by linarith [dist_nonneg (x := x) (y := y)]
  ext z; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_singleton_iff]
  refine ⟨fun ⟨hzx, hzy⟩ ↦ ?_, fun h ↦ h ▸ ⟨by rw [dist_midpoint_left, hxy]; norm_num; linarith,
    by rw [dist_midpoint_right, hxy]; norm_num; linarith⟩⟩
  rw [dist_eq_norm] at hzx hzy
  have hpara := parallelogram_law_with_norm (𝕜 := ℝ) (z - x) (z - y)
  rw [show ‖(z - x) - (z - y)‖ = 2 * r by
    rw [show (z - x) - (z - y) = y - x by abel, ← dist_eq_norm, dist_comm, hxy]] at hpara
  have hsum0 : (z - x) + (z - y) = 0 := norm_eq_zero.mp (by
    nlinarith [mul_le_mul hzx hzx (norm_nonneg _) hr, mul_le_mul hzy hzy (norm_nonneg _) hr,
      norm_nonneg ((z - x) + (z - y))])
  rw [midpoint_eq_smul_add, invOf_eq_inv,
    ← show (2 : ℝ) • z = x + y by rw [two_smul]; exact sub_eq_zero.mp (by rw [← hsum0]; abel),
    inv_smul_smul₀ (by norm_num)]

/-- Distinct closed balls in a sphere packing meet in at most one point. -/
theorem IsSpherePacking.inter_closedBall_subsingleton {r : ℝ} {S : Set E}
    (hS : IsSpherePacking r S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    (Metric.closedBall x r ∩ Metric.closedBall y r).Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
  have heq := inter_closedBall_eq_singleton_of_dist_eq_two_mul
    (dist_eq_two_mul_of_mem_inter_closedBall hS hx hy hxy hz₁)
  exact (by simpa [heq] using hz₁ : z₁ = midpoint ℝ x y).trans
    (by simpa [heq] using hz₂ : z₂ = midpoint ℝ x y).symm

/-- Canonical bijection `contactPairs r S ≃ contactPointSet r S` sending `s(x, y)` to midpoint. -/
noncomputable def IsSpherePacking.contactPairsEquivContactPointSet {r : ℝ} {S : Set E}
    (hS : IsSpherePacking r S) : contactPairs r S ≃ contactPointSet r S :=
  Equiv.ofBijective
    (fun e ↦ ⟨Sym2.lift ⟨fun x y : E ↦ midpoint ℝ x y, fun x y ↦ midpoint_comm x y⟩ e.val, by
      rcases e with ⟨_, x, hx, y, hy, hne, hd, rfl⟩
      exact ⟨x, hx, y, hy, hne, by
        rw [Sym2.lift_mk, inter_closedBall_eq_singleton_of_dist_eq_two_mul hd]; rfl⟩⟩)
    ⟨by
      rintro ⟨_, x₁, hx₁, y₁, hy₁, _, hd₁, rfl⟩ ⟨_, x₂, hx₂, y₂, hy₂, hne₂, hd₂, rfl⟩ hmid
      have hz : midpoint ℝ x₁ y₁ = midpoint ℝ x₂ y₂ := congrArg Subtype.val hmid
      have hmem₁ : midpoint ℝ x₁ y₁ ∈ Metric.closedBall x₁ r :=
        (show midpoint ℝ x₁ y₁ ∈ Metric.closedBall x₁ r ∩ Metric.closedBall y₁ r by
          rw [inter_closedBall_eq_singleton_of_dist_eq_two_mul hd₁]; rfl).1
      have hmem₂ : midpoint ℝ x₁ y₁ ∈ Metric.closedBall x₂ r ∩ Metric.closedBall y₂ r := by
        rw [hz, inter_closedBall_eq_singleton_of_dist_eq_two_mul hd₂]; rfl
      have hmem_pair : ∀ w ∈ S, midpoint ℝ x₁ y₁ ∈ Metric.closedBall w r → w = x₁ ∨ w = y₁ := by
        intro w hw hmw; by_cases hwx : w = x₁
        · exact Or.inl hwx
        · right
          have hdw := dist_eq_two_mul_of_mem_inter_closedBall hS hx₁ hw (Ne.symm hwx) ⟨hmem₁, hmw⟩
          have heq : midpoint ℝ x₁ y₁ = midpoint ℝ x₁ w := by
            rw [← Set.mem_singleton_iff, ← inter_closedBall_eq_singleton_of_dist_eq_two_mul hdw]
            exact ⟨hmem₁, hmw⟩
          rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv] at heq
          exact (add_left_cancel (smul_right_injective E (by norm_num : (2 : ℝ)⁻¹ ≠ 0) heq)).symm
      apply Subtype.ext
      rcases hmem_pair x₂ hx₂ hmem₂.1 with rfl | rfl <;>
        rcases hmem_pair y₂ hy₂ hmem₂.2 with rfl | rfl <;>
        first | exact absurd rfl hne₂ | rfl | exact Sym2.eq_swap,
    fun ⟨z, x, hx, y, hy, hne, hz⟩ ↦ by
      have hd := dist_eq_two_mul_of_mem_inter_closedBall hS hx hy hne hz
      have hz_eq : z = midpoint ℝ x y := by
        rwa [inter_closedBall_eq_singleton_of_dist_eq_two_mul hd] at hz
      exact ⟨⟨s(x, y), x, hx, y, hy, hne, hd, rfl⟩, Subtype.ext hz_eq.symm⟩⟩

@[simp, grind =]
theorem IsSpherePacking.contactPairsEquivContactPointSet_apply {r : ℝ} {S : Set E}
    (hS : IsSpherePacking r S) {x y : E} (h : s(x, y) ∈ contactPairs r S) :
    ((hS.contactPairsEquivContactPointSet ⟨s(x, y), h⟩ : E)) = midpoint ℝ x y := rfl

/-- The number of tangential contact points of a sphere packing equals its contact number. -/
theorem IsSpherePacking.ncard_contactPointSet_eq_contactNumber {r : ℝ} {S : Set E}
    (hS : IsSpherePacking r S) : (contactPointSet r S).ncard = contactNumber r S := by
  rw [Set.ncard_def, contactNumber, Set.ncard_def]
  exact Nat.card_congr hS.contactPairsEquivContactPointSet.symm
end TangentialContact

/-! ### Maximal contact numbers on subsets -/

section MaximalContactNumbers
variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']
/-- Maximal contact number over `n`-point sphere packings of radius `r` in `G` (`0` if none). -/
noncomputable def subsetMaxContactNumber (G : Set E) (r : ℝ) (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ S : Set E, S ⊆ G ∧ S.Finite ∧ S.ncard = n ∧
    IsSpherePacking r S ∧ contactNumber r S = m }

theorem subsetMaxContactNumber_def (G : Set E) (r : ℝ) (n : ℕ) :
    subsetMaxContactNumber G r n =
      sSup { m : ℕ | ∃ S : Set E, S ⊆ G ∧ S.Finite ∧ S.ncard = n ∧
        IsSpherePacking r S ∧ contactNumber r S = m } := rfl

private theorem bddAbove_subsetContactNumbers (G : Set E) (r : ℝ) (n : ℕ) :
    BddAbove { m : ℕ | ∃ S : Set E, S ⊆ G ∧ S.Finite ∧ S.ncard = n ∧
      IsSpherePacking r S ∧ contactNumber r S = m } :=
  ⟨n.choose 2, fun _ ⟨_, _, hfin, hcard, _, hm⟩ ↦ hm ▸ hcard ▸ contactNumber_le_choose_two hfin⟩

/-- Every `n`-point packing of radius `r` in `G` has contact number `≤ subsetMaxContactNumber`. -/
theorem contactNumber_le_subsetMaxContactNumber {G S : Set E} {r : ℝ} {n : ℕ}
    (hSG : S ⊆ G) (hfin : S.Finite) (hcard : S.ncard = n) (hpack : IsSpherePacking r S) :
    contactNumber r S ≤ subsetMaxContactNumber G r n :=
  le_csSup (bddAbove_subsetContactNumbers G r n) ⟨S, hSG, hfin, hcard, hpack, rfl⟩

/-- Unconditional upper-bound principle for `subsetMaxContactNumber G r n`. -/
theorem subsetMaxContactNumber_le_of_forall {G : Set E} {r : ℝ} {n k : ℕ}
    (h : ∀ S : Set E, S ⊆ G → S.Finite → S.ncard = n → IsSpherePacking r S →
      contactNumber r S ≤ k) : subsetMaxContactNumber G r n ≤ k :=
  csSup_le' fun _ ⟨S, hSG, hfin, hcard, hpack, hm⟩ ↦ hm ▸ h S hSG hfin hcard hpack

/-- Universal binomial upper bound `subsetMaxContactNumber G r n ≤ n.choose 2`. -/
theorem subsetMaxContactNumber_le_choose_two (G : Set E) (r : ℝ) (n : ℕ) :
    subsetMaxContactNumber G r n ≤ n.choose 2 :=
  subsetMaxContactNumber_le_of_forall fun _ _ hfin hcard _ ↦
    hcard ▸ contactNumber_le_choose_two hfin

@[simp, grind =]
theorem subsetMaxContactNumber_zero (G : Set E) (r : ℝ) : subsetMaxContactNumber G r 0 = 0 :=
  Nat.eq_zero_of_le_zero (subsetMaxContactNumber_le_choose_two G r 0)

@[simp, grind =]
theorem subsetMaxContactNumber_one (G : Set E) (r : ℝ) : subsetMaxContactNumber G r 1 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using subsetMaxContactNumber_le_choose_two G r 1)

theorem subsetMaxContactNumber_mono {G₁ G₂ : Set E} (h : G₁ ⊆ G₂) (r : ℝ) (n : ℕ) :
    subsetMaxContactNumber G₁ r n ≤ subsetMaxContactNumber G₂ r n :=
  subsetMaxContactNumber_le_of_forall fun _ hSG hfin hcard hpack ↦
    contactNumber_le_subsetMaxContactNumber (hSG.trans h) hfin hcard hpack

private theorem injOn_of_isometry_of_isSpherePacking {f : E → E'} (hf : Isometry f)
    {r : ℝ} {S : Set E} (hpack : IsSpherePacking r S) : Set.InjOn f S := fun x hx y hy hxy ↦ by
  by_contra hne
  have hpos : 0 < dist (f x) (f y) := by
    rw [hf.dist_eq]; linarith [hpack.pos, hpack.dist_le hx hy hne]
  rw [hxy, dist_self] at hpos; exact lt_irrefl 0 hpos

private theorem contactNumber_image_isometry_of_isSpherePacking {f : E → E'} (hf : Isometry f)
    {r : ℝ} {S : Set E} (hfin : S.Finite) (hpack : IsSpherePacking r S) :
    contactNumber r (f '' S) = contactNumber r S := by
  have hinj := injOn_of_isometry_of_isSpherePacking hf hpack
  have hmap_inj : Set.InjOn (Sym2.map f) (contactPairs r S) := by
    rintro _ ⟨x₁, hx₁, y₁, hy₁, _, _, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, _, _, rfl⟩ h
    rcases Sym2.eq_iff.mp (show s(f x₁, f y₁) = s(f x₂, f y₂) from h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hinj hx₁ hx₂ h1, hinj hy₁ hy₂ h2]
    · rw [hinj hx₁ hy₂ h1, hinj hy₁ hx₂ h2, Sym2.eq_swap]
  rw [contactNumber, contactPairs_image_of_injOn hinj (fun a b ↦ by rw [hf.dist_eq]),
    (Set.ncard_image_iff (finite_contactPairs hfin)).mpr hmap_inj, contactNumber]

/-- Metric isometries preserve `subsetMaxContactNumber`. -/
theorem subsetMaxContactNumber_image_isometry {f : E → E'} (hf : Isometry f)
    (G : Set E) (r : ℝ) (n : ℕ) :
    subsetMaxContactNumber (f '' G) r n = subsetMaxContactNumber G r n := by
  refine le_antisymm (subsetMaxContactNumber_le_of_forall fun T hTG hTfin hTcard hTpack ↦ ?_)
    (subsetMaxContactNumber_le_of_forall fun S hSG hSfin hScard hSpack ↦ ?_)
  · choose g hgG hgf using fun t : T ↦ hTG t.property
    let S : Set E := Set.range g
    have himg : f '' S = T := Set.ext fun y ↦
      ⟨fun ⟨_, ⟨t, ht⟩, hy⟩ ↦ hy ▸ ht ▸ hgf t ▸ t.property, fun hy ↦ ⟨g ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩,
          hgf _⟩⟩
    have hSfin : S.Finite := @Set.finite_range _ _ g hTfin.to_subtype
    have hSpack : IsSpherePacking r S :=
      ⟨hTpack.pos, fun _ ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ hne ↦ ht₁ ▸ ht₂ ▸ by
        dsimp only; rw [← hf.dist_eq, hgf t₁, hgf t₂]
        exact hTpack.dist_le t₁.property t₂.property fun h ↦ hne (ht₁ ▸ ht₂ ▸ congrArg g
            (Subtype.ext h))⟩
    rw [← himg, contactNumber_image_isometry_of_isSpherePacking hf hSfin hSpack]
    exact contactNumber_le_subsetMaxContactNumber (fun _ ⟨t, ht⟩ ↦ ht ▸ hgG t) hSfin
      (by rw [← hTcard, ← himg,
        (Set.ncard_image_iff hSfin).mpr (injOn_of_isometry_of_isSpherePacking hf hSpack)]) hSpack
  · rw [← contactNumber_image_isometry_of_isSpherePacking hf hSfin hSpack]
    exact contactNumber_le_subsetMaxContactNumber (Set.image_mono hSG) (hSfin.image f)
      (by rw [(Set.ncard_image_iff hSfin).mpr (injOn_of_isometry_of_isSpherePacking hf hSpack),
        hScard]) (hSpack.image_isometry hf)

/-- Linear isometric equivalences preserve `subsetMaxContactNumber`. -/
theorem subsetMaxContactNumber_image_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') (G : Set F) (r : ℝ) (n : ℕ) :
    subsetMaxContactNumber (e '' G) r n = subsetMaxContactNumber G r n :=
  subsetMaxContactNumber_image_isometry e.isometry G r n

/-- Positive dilation by `c > 0` preserves `subsetMaxContactNumber` when radius scales by `c`. -/
theorem subsetMaxContactNumber_image_smul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (G : Set F) (r : ℝ) (n : ℕ) :
    subsetMaxContactNumber (c • G) (c * r) n = subsetMaxContactNumber G r n := by
  have hle : ∀ (c' : ℝ), 0 < c' → ∀ (G' : Set F) (r' : ℝ),
      subsetMaxContactNumber G' r' n ≤ subsetMaxContactNumber (c' • G') (c' * r') n :=
    fun c' hc' G' r' ↦ subsetMaxContactNumber_le_of_forall fun S hSG hSfin hScard hSpack ↦ by
      rw [← contactNumber_image_smul hc' r' S]
      exact contactNumber_le_subsetMaxContactNumber (Set.smul_set_mono hSG)
        (hSfin.image (c' • ·)) (by rw [← Set.image_smul, Set.ncard_image_of_injective S
          (smul_right_injective F hc'.ne'), hScard]) (hSpack.image_smul hc')
  refine le_antisymm ?_ (hle c hc G r)
  have hback := hle c⁻¹ (inv_pos.mpr hc) (c • G) (c * r)
  rwa [show c⁻¹ • (c • G) = G by ext x; simp [hc.ne'],
    show c⁻¹ * (c * r) = r by field_simp [hc.ne']] at hback

end MaximalContactNumbers

/-! ### Euclidean maximal contact numbers and exact formulas -/

section EuclideanContactNumbers

/-- The maximal contact number `c(n, d)` of `n` unit-radius spheres in `ℝ^d`. -/
noncomputable def euclideanMaxContactNumber (n d : ℕ) : ℕ :=
  subsetMaxContactNumber (Set.univ : Set (EuclideanSpace ℝ (Fin d))) 1 n

theorem euclideanMaxContactNumber_def (n d : ℕ) :
    euclideanMaxContactNumber n d =
      subsetMaxContactNumber (Set.univ : Set (EuclideanSpace ℝ (Fin d))) 1 n := rfl

/-- Radius invariance: for any `r > 0`, `subsetMaxContactNumber Set.univ r n = c(n, d)`. -/
theorem subsetMaxContactNumber_univ_eq_euclideanMaxContactNumber {r : ℝ} (hr : 0 < r) (n d : ℕ) :
    subsetMaxContactNumber (Set.univ : Set (EuclideanSpace ℝ (Fin d))) r n =
      euclideanMaxContactNumber n d := by
  have huniv : r • (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by
    ext x; simp only [Set.mem_smul_set, Set.mem_univ, true_and, iff_true]
    exact ⟨r⁻¹ • x, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
  simpa [huniv, euclideanMaxContactNumber] using
    subsetMaxContactNumber_image_smul hr (Set.univ : Set (EuclideanSpace ℝ (Fin d))) 1 n

/-- For any `r > 0` and `G ⊆ ℝ^d`, `subsetMaxContactNumber G r n ≤ c(n, d)`. -/
theorem subsetMaxContactNumber_le_euclideanMaxContactNumber {d : ℕ} {r : ℝ} (hr : 0 < r)
    (G : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    subsetMaxContactNumber G r n ≤ euclideanMaxContactNumber n d := by
  rw [← subsetMaxContactNumber_univ_eq_euclideanMaxContactNumber hr n d]
  exact subsetMaxContactNumber_mono (Set.subset_univ G) r n

@[simp, grind =]
theorem euclideanMaxContactNumber_zero (d : ℕ) : euclideanMaxContactNumber 0 d = 0 :=
  subsetMaxContactNumber_zero _ 1

@[simp, grind =]
theorem euclideanMaxContactNumber_one (d : ℕ) : euclideanMaxContactNumber 1 d = 0 :=
  subsetMaxContactNumber_one _ 1

/-- Universal binomial upper bound `euclideanMaxContactNumber n d ≤ n.choose 2`. -/
theorem euclideanMaxContactNumber_le_choose_two (n d : ℕ) :
    euclideanMaxContactNumber n d ≤ n.choose 2 := subsetMaxContactNumber_le_choose_two _ 1 n

/-- Bridge to extremal unit-distance counts: `c(n, d) ≤ u_d(n)`. -/
theorem euclideanMaxContactNumber_le_euclideanMaxUnitDistances (n d : ℕ) :
    euclideanMaxContactNumber n d ≤ SimpleGraph.euclideanMaxUnitDistances d n := by
  rw [← subsetMaxContactNumber_univ_eq_euclideanMaxContactNumber (by norm_num : (0 : ℝ) < 1 / 2)]
  refine subsetMaxContactNumber_le_of_forall fun S _ hSfin hScard _ ↦ ?_
  classical
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hSfin.toFinset
  have hF : (F : Set (EuclideanSpace ℝ (Fin d))) = S := hSfin.coe_toFinset
  refine (show contactNumber (1 / 2) S ≤ SimpleGraph.unitDistCount F by
    rw [← hF, contactNumber_eq_card_induce_edgeFinset (1 / 2) F,
      SimpleGraph.unitDistCount_eq_card_edgeFinset F]
    refine Finset.card_le_card fun e he ↦ ?_
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he ⊢
      exact sphereContactGraph_half_le_unitDistGraph (F : Set _) he).trans
      (SimpleGraph.unitDistCount_le_maxUnitDistances_of_card_eq
        (by rw [← Set.ncard_coe_finset, hF, hScard]))

private theorem exists_fin_contactGraph {E : Type*} [PseudoMetricSpace E] {r : ℝ} {n : ℕ}
    {S : Set E} (hSfin : S.Finite) (hScard : S.ncard = n) :
    ∃ (p : Fin n → E) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      Function.Injective p ∧ G.edgeFinset.card = contactNumber r S ∧
      ∀ i j, G.Adj i j → dist (p i) (p j) = 2 * r := by
  classical
  let F : Finset E := hSfin.toFinset; have hF : (F : Set E) = S := hSfin.coe_toFinset
  let σ : Fin n ≃ F := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe F).trans (by rw [← Set.ncard_coe_finset, hF, hScard]))).symm
  let H : SimpleGraph F := (sphereContactGraph r (F : Set E)).induce (F : Set E)
  let G : SimpleGraph (Fin n) := H.comap σ
  refine ⟨fun i ↦ (σ i : E), G, inferInstance, Subtype.val_injective.comp σ.injective, ?_,
    fun i j hij ↦ by simpa [G, H] using hij.2.2.2⟩
  rw [← hF, contactNumber_eq_card_induce_edgeFinset r F, ← G.card_edgeSet, ← H.card_edgeSet]
  have he : G ≃g H := ⟨σ, Iff.rfl⟩; exact Fintype.card_congr he.mapEdgeSet

private theorem le_euclideanMaxContactNumber_of_fin {n d : ℕ} {r : ℝ} (hr : 0 < r)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hpack : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j))
    (hadj : ∀ i j, adj i j → i ≠ j ∧ dist (p i) (p j) = 2 * r) :
    (∑ i : Fin n, (Finset.univ.filter (adj i)).card) / 2 ≤ euclideanMaxContactNumber n d := by
  classical
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    by_contra hne; have h := hpack i j hne; rw [hij, dist_self] at h; linarith
  let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range p
  have hSfin : S.Finite := Set.finite_range p
  have hSpack : IsSpherePacking r S :=
    ⟨hr, fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ hne ↦ hi ▸ hj ▸ hpack i j fun h ↦ hne (hi ▸ hj ▸ congrArg p h)⟩
  have hsum : ∑ i : Fin n, (Finset.univ.filter (adj i)).card ≤ 2 * contactNumber r S := by
    have hF_eq : ((Finset.univ.image p : Finset _) : Set _) = S := by simp [S, Finset.coe_image]
    rw [← hF_eq, two_mul_contactNumber_eq_sum_contactDegree r (Finset.univ.image p),
      Finset.sum_image (fun _ _ _ _ h ↦ hp_inj h)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hF_eq, ← Finset.card_image_of_injective _ hp_inj, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx ↦ ?_) (hSfin.subset (contactNeighbors_subset r S (p i)))
    rw [Finset.mem_coe, Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
    have h' := hadj i j (Finset.mem_filter.mp hj).2; exact ⟨⟨j, rfl⟩, hp_inj.ne h'.1.symm, h'.2⟩
  rw [← subsetMaxContactNumber_univ_eq_euclideanMaxContactNumber hr n d]
  exact (Nat.div_le_of_le_mul hsum).trans (contactNumber_le_subsetMaxContactNumber
    (Set.subset_univ S) hSfin (by rw [Set.ncard_range_of_injective hp_inj, Nat.card_fin]) hSpack)

/-- For `n ≤ d + 1`, `n` unit-radius spheres in `ℝ^d` achieve `n.choose 2` contacts (simplex). -/
theorem euclideanMaxContactNumber_eq_choose_two {n d : ℕ} (hn : n ≤ d + 1) :
    euclideanMaxContactNumber n d = n.choose 2 := by
  refine le_antisymm (euclideanMaxContactNumber_le_choose_two n d) ?_
  let b : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin (d + 1)) := ∑ i, b i
  have hv_apply : ∀ j : Fin (d + 1), v j = 1 := fun j ↦ by simp [v, b]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x 0) h; simp [hv_apply] at h0
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ {v}
  have hfinH : Module.finrank ℝ Lᗮ = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum; omega
  let e : Lᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ Lᗮ).reindex (finCongr hfinH)).repr
  let q : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i ↦ Real.sqrt 2 • b i - (Real.sqrt 2 / (d + 1 : ℝ)) • v
  have hq_mem : ∀ i : Fin (d + 1), q i ∈ Lᗮ := fun i ↦ by
    rw [Submodule.mem_orthogonal]; rintro _ hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
    have hv_s : @inner ℝ _ _ v (b i) = 1 := by
      rw [EuclideanSpace.inner_single_right]; simp [hv_apply]
    have hv_v : @inner ℝ _ _ v v = (d + 1 : ℝ) := by rw [PiLp.inner_apply]; simp [hv_apply]
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_smul_right, hv_s, hv_v]
    simp only [RCLike.conj_to_real]; field_simp [show (d + 1 : ℝ) ≠ 0 by positivity]; ring
  have hq_dist : ∀ i j : Fin (d + 1), i ≠ j → dist (q i) (q j) = 2 := fun i j hij ↦ by
    rw [dist_eq_norm, show q i - q j = Real.sqrt 2 • (b i - b j) by
      simp [q, smul_sub, sub_sub_sub_cancel_right], norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hsq := norm_sub_sq_real (b i) (b j)
    rw [show ‖b i‖ = 1 by simp [b], show ‖b j‖ = 1 by simp [b],
      show @inner ℝ _ _ (b i) (b j) = 0 by simp [b, EuclideanSpace.inner_single_right, hij.symm]]
      at hsq
    have hnorm : ‖b i - b j‖ = Real.sqrt 2 := by
      nlinarith [norm_nonneg (b i - b j), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg 2]
    rw [hnorm, Real.mul_self_sqrt (by norm_num)]
  let f : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ e ⟨q (Fin.castLE hn i), hq_mem _⟩
  have hf_dist : ∀ i j : Fin n, i ≠ j → dist (f i) (f j) = 2 := fun i j hij ↦
    (e.dist_map _ _).trans (hq_dist _ _ fun h ↦ hij (Fin.castLE_injective hn h))
  have hsum : (∑ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ i ≠ j).card) / 2 = n.choose 2 := by
    simp_rw [show ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i
      from fun i ↦ by ext j; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.choose_two_right]
  exact hsum ▸ le_euclideanMaxContactNumber_of_fin (by norm_num : (0 : ℝ) < 1) f (· ≠ ·)
    (fun i j hij ↦ by rw [hf_dist i j hij]; norm_num)
    (fun i j hij ↦ ⟨hij, by rw [hf_dist i j hij]; norm_num⟩)

/-- For `d ≥ 1`, `euclideanMaxContactNumber 2 d = 1`. -/
theorem euclideanMaxContactNumber_two {d : ℕ} (hd : 1 ≤ d) : euclideanMaxContactNumber 2 d = 1 :=
  (euclideanMaxContactNumber_eq_choose_two (by omega)).trans (by decide)

/-- For `d ≥ 2`, `euclideanMaxContactNumber 3 d = 3`. -/
theorem euclideanMaxContactNumber_three {d : ℕ} (hd : 2 ≤ d) : euclideanMaxContactNumber 3 d = 3 :=
  (euclideanMaxContactNumber_eq_choose_two (by omega)).trans (by decide)

/-- For `d ≥ 3`, `euclideanMaxContactNumber 4 d = 6`. -/
theorem euclideanMaxContactNumber_four {d : ℕ} (hd : 3 ≤ d) : euclideanMaxContactNumber 4 d = 6 :=
  (euclideanMaxContactNumber_eq_choose_two (by omega)).trans (by decide)

private theorem not_forall_dist_eq_add_two {d : ℕ} {c : ℝ} (hc : 0 < c)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d))
    (hp : ∀ i j : Fin (d + 2), i ≠ j → dist (p i) (p j) = c) : False := by
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ p i.succ - p 0
  have hw_norm : ∀ i : Fin (d + 1), ‖w i‖ = c := fun i ↦ by
    simpa [w, dist_eq_norm] using hp i.succ 0 (Fin.succ_ne_zero i)
  have hw_inner : ∀ i j : Fin (d + 1),
      @inner ℝ _ _ (w i) (w j) = c ^ 2 / 2 + if i = j then c ^ 2 / 2 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_sq, hw_norm i]; simp
    · simp only [hij, ↓reduceIte, add_zero]
      have hdiff : ‖w i - w j‖ = c := by
        rw [show w i - w j = p i.succ - p j.succ by simp [w], ← dist_eq_norm]
        exact hp i.succ j.succ fun h ↦ hij (Fin.succ_injective _ h)
      have hexp := norm_sub_sq_real (w i) (w j); rw [hdiff, hw_norm i, hw_norm j] at hexp; linarith
  have hlin : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun a ha ↦ by
    have hzero : @inner ℝ _ _ (∑ i, a i • w i) (∑ j, a j • w j) = 0 := by rw [ha, inner_zero_left]
    rw [sum_inner, show ∑ i : Fin (d + 1), @inner ℝ _ _ (a i • w i) (∑ j, a j • w j) =
        (c ^ 2 / 2) * (∑ i, a i) ^ 2 + (c ^ 2 / 2) * ∑ i, (a i) ^ 2 by
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hw_inner,
        mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [pow_two (∑ i, a i), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]; ring] at hzero
    have hsq0 : ∑ i : Fin (d + 1), (a i) ^ 2 = 0 := by
      nlinarith [show (0 : ℝ) < c ^ 2 / 2 by positivity,
        Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (a i), sq_nonneg (∑ i, a i)]
    exact fun i ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp
      hsq0 i (Finset.mem_univ i))
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle; omega

/-- No-`K_{d+2}` theorem: `euclideanMaxContactNumber (d + 2) d ≤ (d + 2).choose 2 - 1`. -/
theorem euclideanMaxContactNumber_add_two_le (d : ℕ) :
    euclideanMaxContactNumber (d + 2) d ≤ (d + 2).choose 2 - 1 := by
  refine subsetMaxContactNumber_le_of_forall fun S _ hSfin hScard _ ↦ ?_
  have hle : contactNumber 1 S ≤ (d + 2).choose 2 := hScard ▸ contactNumber_le_choose_two hSfin
  suffices hne : contactNumber 1 S ≠ (d + 2).choose 2 by omega
  intro heq
  obtain ⟨p, G, _, _, hGcard, hGdist⟩ := exists_fin_contactGraph (r := 1) hSfin hScard
  classical
  have hGtop : G.edgeFinset = (⊤ : SimpleGraph (Fin (d + 2))).edgeFinset :=
    Finset.eq_of_subset_of_card_le (fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ x y => exact G.ne_of_adj he)
      (by rw [hGcard, heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  refine not_forall_dist_eq_add_two (by norm_num : (0 : ℝ) < 2) p fun i j hij ↦ ?_
  have hmem : s(i, j) ∈ G.edgeFinset := by rw [hGtop, SimpleGraph.mem_edgeFinset]; exact hij
  simpa using hGdist i j (SimpleGraph.mem_edgeFinset.mp hmem)

private noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

private theorem dist_vec3_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [vec3, Real.norm_eq_abs, sq_abs]

private theorem dist_eq_of_sq {E : Type*} [PseudoMetricSpace E] {x y : E} {c : ℝ}
    (hc : 0 ≤ c) (h : dist x y ^ 2 = c ^ 2) : dist x y = c := by
  nlinarith [dist_nonneg (x := x) (y := y)]

private theorem le_dist_of_sq {E : Type*} [PseudoMetricSpace E] {x y : E} {c : ℝ}
    (h : c ^ 2 ≤ dist x y ^ 2) : c ≤ dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]

/-- Exact 3D contact number for `n = 5`: `euclideanMaxContactNumber 5 3 = 9` (bipyramid). -/
theorem euclideanMaxContactNumber_five_three : euclideanMaxContactNumber 5 3 = 9 := by
  refine le_antisymm ((euclideanMaxContactNumber_add_two_le 3).trans (by decide)) ?_
  let r : ℝ := 3 * Real.sqrt 2; have hr : 0 < r := by positivity
  have h2r_sq : (2 * r) ^ 2 = 72 := by
    simp only [r]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let p : Fin 5 → EuclideanSpace ℝ (Fin 3)
    | 0 => vec3 3 3 3 | 1 => vec3 3 (-3) (-3) | 2 => vec3 (-3) 3 (-3)
    | 3 => vec3 (-3) (-3) 3 | 4 => vec3 5 5 (-5)
  let adj : Fin 5 → Fin 5 → Prop := fun i j ↦ i ≠ j ∧ ¬ (3 ≤ i.val ∧ 3 ≤ j.val)
  exact (show (∑ i : Fin 5, (Finset.univ.filter (adj i)).card) / 2 = 9 by decide) ▸
    le_euclideanMaxContactNumber_of_fin hr p adj
      (fun i j hij ↦ le_dist_of_sq (by
        rw [h2r_sq]; fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | norm_num [p, dist_vec3_sq]))
      (fun i j h ↦ ⟨h.1, dist_eq_of_sq (by linarith) (by
        rw [h2r_sq]; fin_cases i <;> fin_cases j <;>
          first | exact absurd h (by decide) | norm_num [p, dist_vec3_sq])⟩)

private theorem orthogonal_four_impossible (w : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hne : ∀ i, w i ≠ 0) (horth : ∀ i j, i ≠ j → @inner ℝ _ _ (w i) (w j) = 0) : False := by
  have hlin : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have h0 : @inner ℝ _ _ (w i) (∑ j, a j • w j) = 0 := by rw [ha, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [inner_smul_right, horth i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_right fun h ↦ hne i (inner_self_eq_zero.mp h)
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle; omega

private theorem fin6_graph_thirteen_edges_structure (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] (hcard : 13 ≤ G.edgeFinset.card) :
    (∃ v : Fin 6, ∀ i j : Fin 6, i ≠ j → i ≠ v → j ≠ v → G.Adj i j) ∨
    (∃ a b c d e f : Fin 6, a ≠ b ∧ c ≠ d ∧ e ≠ f ∧
      (∀ x ∈ ({a, b, c, d} : Finset (Fin 6)), G.Adj x e ∧ G.Adj x f) ∧ G.Adj e f ∧
      (∀ x ∈ ({a, b} : Finset (Fin 6)), ∀ y ∈ ({c, d} : Finset (Fin 6)), G.Adj x y)) := by
  classical
  let Ec : Finset (Sym2 (Fin 6)) := Gᶜ.edgeFinset
  have hEc_le : Ec.card ≤ 2 := by
    have hsum : G.edgeFinset.card + Ec.card = 15 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rw [SimpleGraph.mem_edgeFinset] at h1 h2
        induction e using Sym2.ind with | _ x y => exact h2.2 h1),
        show G.edgeFinset ∪ Ec = (⊤ : SimpleGraph (Fin 6)).edgeFinset by
          ext e; simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, Ec]
          induction e using Sym2.ind with | _ x y =>
            simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
            exact ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun h ↦ by by_cases G.Adj x y <;> simp_all⟩,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
    omega
  have hnot_Ec : ∀ i j : Fin 6, i ≠ j → s(i, j) ∉ Ec → G.Adj i j := fun i j hij hnot ↦ by
    by_contra hna; exact hnot (SimpleGraph.mem_edgeFinset.mpr ⟨hij, hna⟩)
  by_cases hcov : ∃ v : Fin 6, ∀ e ∈ Ec, v ∈ e
  · rcases hcov with ⟨v, hv⟩
    exact Or.inl ⟨v, fun i j hij hi hj ↦ hnot_Ec i j hij fun hmem ↦ by
      rcases Sym2.mem_iff.mp (hv _ hmem) with rfl | rfl <;> [exact hi rfl; exact hj rfl]⟩
  · right
    have hEc2 : Ec.card = 2 := by
      by_contra hne2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show Ec.card ≤ 1 by omega) with h0 | h1
      · exact hcov ⟨0, fun _ he ↦ absurd he (by simp [Finset.card_eq_zero.mp h0])⟩
      · rcases Finset.card_eq_one.mp h1 with ⟨e₁, he₁⟩
        induction e₁ using Sym2.ind with | _ a b =>
          exact hcov ⟨a, fun e he ↦ by rw [he₁, Finset.mem_singleton] at he; simp [he]⟩
    rcases Finset.card_eq_two.mp hEc2 with ⟨e₁, e₂, _, hEc⟩
    have he₁_mem : e₁ ∈ Ec := hEc ▸ Finset.mem_insert_self e₁ {e₂}
    have he₂_mem : e₂ ∈ Ec := hEc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
        have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he₁_mem).1
        have hcd : c ≠ d := (SimpleGraph.mem_edgeFinset.mp he₂_mem).1
        have hnot_in : ∀ u, u ∈ s(a, b) → u ∉ s(c, d) := fun u hu1 hu2 ↦ hcov ⟨u, fun e he ↦ by
          rw [hEc, Finset.mem_insert, Finset.mem_singleton] at he
          exact he.elim (· ▸ hu1) (· ▸ hu2)⟩
        have ha := hnot_in a (Sym2.mem_mk_left a b); have hb := hnot_in b (Sym2.mem_mk_right a b)
        simp only [Sym2.mem_iff, not_or] at ha hb
        let Q : Finset (Fin 6) := {a, b, c, d}
        have hRcard : (Finset.univ \ Q).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Q), Finset.card_univ,
            Fintype.card_fin, show Q.card = 4 by
              simp [Q, Finset.card_insert_of_notMem, hab, ha.1, ha.2, hb.1, hb.2, hcd]]
        rcases Finset.card_eq_two.mp hRcard with ⟨e, f, hef, hR⟩
        have heQ : e ∉ Q := (Finset.mem_sdiff.mp (hR ▸ Finset.mem_insert_self e {f})).2
        have hfQ : f ∉ Q :=
          (Finset.mem_sdiff.mp (hR ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f))).2
        have hadj : ∀ u v : Fin 6, u ≠ v → (u ∉ s(a, b) ∨ v ∉ s(a, b)) →
            (u ∉ s(c, d) ∨ v ∉ s(c, d)) → G.Adj u v := fun u v huv h1 h2 ↦
          hnot_Ec u v huv (by
            rw [hEc, Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
            · exact h1.elim (· (h ▸ Sym2.mem_mk_left u v)) (· (h ▸ Sym2.mem_mk_right u v))
            · exact h2.elim (· (h ▸ Sym2.mem_mk_left u v)) (· (h ▸ Sym2.mem_mk_right u v)))
        have hnotQ : ∀ w ∉ Q, w ∉ s(a, b) ∧ w ∉ s(c, d) := fun w hw ↦
          ⟨fun hm ↦ hw (by rcases Sym2.mem_iff.mp hm with rfl | rfl <;> simp [Q]),
           fun hm ↦ hw (by rcases Sym2.mem_iff.mp hm with rfl | rfl <;> simp [Q])⟩
        refine ⟨a, b, c, d, e, f, hab, hcd, hef,
          fun x hx ↦ ⟨hadj x e (fun h ↦ heQ (h ▸ hx)) (.inr (hnotQ e heQ).1) (.inr (hnotQ e heQ).2),
            hadj x f (fun h ↦ hfQ (h ▸ hx)) (.inr (hnotQ f hfQ).1) (.inr (hnotQ f hfQ).2)⟩,
          hadj e f hef (.inr (hnotQ f hfQ).1) (.inr (hnotQ f hfQ).2), fun x hx y hy ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        exact hadj x y (by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all)
          (.inr (by rcases hy with rfl | rfl <;> simp_all [Sym2.mem_iff, eq_comm]))
          (.inl (by rcases hx with rfl | rfl <;> simp_all [Sym2.mem_iff]))

/-- Exact 3D contact number for `n = 6`: `euclideanMaxContactNumber 6 3 = 12` (octahedron). -/
theorem euclideanMaxContactNumber_six_three : euclideanMaxContactNumber 6 3 = 12 := by
  refine le_antisymm (subsetMaxContactNumber_le_of_forall fun S _ hSfin hScard _ ↦ ?_) ?_
  · by_contra hgt
    obtain ⟨p, G, _, hp_inj, hGcard, hGdist⟩ := exists_fin_contactGraph (r := 1) hSfin hScard
    have hG_dist i j (h : G.Adj i j) : dist (p i) (p j) = 2 := by simpa using hGdist i j h
    rcases fin6_graph_thirteen_edges_structure G (by omega) with
      ⟨v, hv⟩ | ⟨a, b, c, d, e, f, hab, hcd, _, hquad, hef_adj, hcross⟩
    · exact not_forall_dist_eq_add_two (by norm_num : (0 : ℝ) < 2)
        (fun i : Fin 5 ↦ p (v.succAbove i)) fun i j hij ↦
        hG_dist _ _ (hv _ _ (Fin.succAbove_right_injective.ne hij)
          (Fin.succAbove_ne v i) (Fin.succAbove_ne v j))
    · let m := midpoint ℝ (p e) (p f); let u := (2 : ℝ)⁻¹ • (p f - p e)
      have hpf : p f - m = u := by simp only [m, u, midpoint_eq_smul_add, invOf_eq_inv]; module
      have hpe : p e - m = -u := by simp only [m, u, midpoint_eq_smul_add, invOf_eq_inv]; module
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm,
          hG_dist e f hef_adj]; norm_num
      have hperp : ∀ x ∈ ({a, b, c, d} : Finset (Fin 6)),
          (@inner ℝ _ _ (p x - m) u = 0 ∧ @inner ℝ _ _ u (p x - m) = 0) ∧ ‖p x - m‖ ^ 2 = 3 := by
        intro x hx
        have hxe : ‖(p x - m) + u‖ = 2 := by
          rw [show (p x - m) + u = p x - p e by rw [← neg_neg u, ← hpe]; abel, ← dist_eq_norm]
          exact hG_dist x e (hquad x hx).1
        have hxf : ‖(p x - m) - u‖ = 2 := by
          rw [show (p x - m) - u = p x - p f by rw [← hpf]; abel, ← dist_eq_norm]
          exact hG_dist x f (hquad x hx).2
        have hadd := norm_add_sq_real (p x - m) u; have hsub := norm_sub_sq_real (p x - m) u
        rw [hxe, hu_norm] at hadd; rw [hxf, hu_norm] at hsub
        have h0 : @inner ℝ _ _ (p x - m) u = 0 := by linarith
        exact ⟨⟨h0, (real_inner_comm _ _).trans h0⟩, by linarith⟩
      have hinner : ∀ x ∈ ({a, b} : Finset (Fin 6)), ∀ y ∈ ({c, d} : Finset (Fin 6)),
          @inner ℝ _ _ (p x - m) (p y - m) = 1 ∧ @inner ℝ _ _ (p y - m) (p x - m) = 1 := by
        intro x hx y hy
        have hx' := hperp x (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
        have hy' := hperp y (by simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        have hxy : ‖(p x - m) - (p y - m)‖ = 2 := by
          rw [show (p x - m) - (p y - m) = p x - p y by abel, ← dist_eq_norm]
          exact hG_dist x y (hcross x hx y hy)
        have hexp := norm_sub_sq_real (p x - m) (p y - m); rw [hxy, hx'.2, hy'.2] at hexp
        have h1 : @inner ℝ _ _ (p x - m) (p y - m) = 1 := by linarith
        exact ⟨h1, (real_inner_comm _ _).trans h1⟩
      let a' := p a - m; let b' := p b - m; let c' := p c - m; let d' := p d - m
      have ha' := (hperp a (by simp)).1; have hb' := (hperp b (by simp)).1
      have hc' := (hperp c (by simp)).1; have hd' := (hperp d (by simp)).1
      have hac := hinner a (by simp) c (by simp); have had := hinner a (by simp) d (by simp)
      have hbc := hinner b (by simp) c (by simp); have hbd := hinner b (by simp) d (by simp)
      have hc_s := (real_inner_self_eq_norm_sq c').trans (hperp c (by simp)).2
      have hd_s := (real_inner_self_eq_norm_sq d').trans (hperp d (by simp)).2
      let w : Fin 4 → EuclideanSpace ℝ (Fin 3)
        | 0 => u | 1 => a' - b' | 2 => c' - d' | 3 => c' + d'
      refine orthogonal_four_impossible w ?_ ?_
      · intro i; fin_cases i <;> intro h <;> dsimp only [Fin.isValue, Fin.zero_eta,
          Fin.mk_one, w] at h
        · rw [h, norm_zero] at hu_norm; norm_num at hu_norm
        · exact hab (hp_inj (sub_eq_zero.mp (by rw [show p a - p b = a' - b' by simp [a', b'], h])))
        · exact hcd (hp_inj (sub_eq_zero.mp (by rw [show p c - p d = c' - d' by simp [c', d'], h])))
        · have h0 : @inner ℝ _ _ a' (c' + d') = 0 := by rw [h, inner_zero_right]
          rw [inner_add_right] at h0; linarith [hac.1, had.1]
      · intro i j hij; have hdc := real_inner_comm c' d'
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        all_goals
          dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, w]
          simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
          linarith [ha'.1, ha'.2, hb'.1, hb'.2, hc'.1, hc'.2, hd'.1, hd'.2,
            hac.1, hac.2, had.1, had.2, hbc.1, hbc.2, hbd.1, hbd.2, hc_s, hd_s, hdc]
  · let r : ℝ := Real.sqrt 2 / 2; have hr : 0 < r := by positivity
    have h2r_sq : (2 * r) ^ 2 = 2 := by
      simp only [r]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    let p : Fin 6 → EuclideanSpace ℝ (Fin 3)
      | 0 => vec3 1 0 0 | 1 => vec3 (-1) 0 0 | 2 => vec3 0 1 0
      | 3 => vec3 0 (-1) 0 | 4 => vec3 0 0 1 | 5 => vec3 0 0 (-1)
    let adj : Fin 6 → Fin 6 → Prop := fun i j ↦ i.val / 2 ≠ j.val / 2
    exact (show (∑ i : Fin 6, (Finset.univ.filter (adj i)).card) / 2 = 12 by decide) ▸
      le_euclideanMaxContactNumber_of_fin hr p adj
        (fun i j hij ↦ le_dist_of_sq (by
          rw [h2r_sq]; fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hij | norm_num [p, dist_vec3_sq]))
        (fun i j h ↦ ⟨fun heq ↦ h (congrArg (fun k : Fin 6 ↦ k.val / 2) heq),
          dist_eq_of_sq (by linarith) (by
            rw [h2r_sq]; fin_cases i <;> fin_cases j <;>
              first | exact absurd h (by decide) | norm_num [p, dist_vec3_sq])⟩)
end EuclideanContactNumbers
end EuclideanGeometry
