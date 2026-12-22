module

public import PaperLib.Combinatorics.Polymatroid.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polymatroid Geometry, Connectedness, and Simplification

Geometric element predicates and relations (`IsLoop`, `IsPoint`, `IsLine`, `IsPlane`, `Parallel`,
`Collinear`, `Coplanar`, `Skew`, `LiesOn`), the closure operator `closure`, connectedness
`Connected` and finite indexed direct sums `biUnionSum`, and simple polymatroids `Simple` with the
canonical simplification `simplify` ($S(\rho)$).

## Main declarations

- `Polymatroid.IsLoop`, `Polymatroid.IsPoint`, `Polymatroid.IsLine`, `Polymatroid.IsPlane`,
  `Polymatroid.Parallel`, `Polymatroid.Collinear`, `Polymatroid.Coplanar`, `Polymatroid.Skew`,
  `Polymatroid.LiesOn`: geometric element predicates, relations, and isomorphism invariance.
- `Polymatroid.closure`, `Polymatroid.closure_mono`, `Polymatroid.rk_closure`,
  `Polymatroid.closure_closure`, `Polymatroid.Iso.closure_image`: the polymatroid closure
  operator and its equivariance.
- `Polymatroid.Connected`, `Polymatroid.connected_iff_forall_r_lt_rk_add_rk_compl`,
  `Polymatroid.disjointSumIsoSum`, `Polymatroid.connected_iff_not_exists_sum`,
  `Polymatroid.biUnionSum`: connectedness, rank-splitting characterization, and finite indexed
  direct sums.
- `Polymatroid.Simple`, `Polymatroid.simplify`, `Polymatroid.simplify_simple`,
  `Polymatroid.simplify_r`, `Polymatroid.simplify_eq_self_iff`, `Polymatroid.Iso.simplify`,
  `Polymatroid.Iso.simplify_isIso`: simple polymatroids and canonical simplification.
-/

open Set Function Set.Notation

namespace Polymatroid

@[expose] public section

/-! ### 1. Geometric Element Predicates and Relations -/

section Geometry
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β} {X : Set α} {e f g : α}

/-- An element `e` is a loop of `P` if `e ∈ P.E` and `P.rk {e} = 0`. -/
def IsLoop (P : Polymatroid α) (e : α) : Prop := e ∈ P.E ∧ P.rk {e} = 0

lemma isLoop_def (P : Polymatroid α) (e : α) : P.IsLoop e ↔ e ∈ P.E ∧ P.rk {e} = 0 := Iff.rfl

lemma IsLoop.mem_ground (h : P.IsLoop e) : e ∈ P.E := h.1

lemma IsLoop.rk_eq (h : P.IsLoop e) : P.rk {e} = 0 := h.2

/-- An element `e` is a point of `P` if `e ∈ P.E` and `P.rk {e} = 1`. -/
def IsPoint (P : Polymatroid α) (e : α) : Prop := e ∈ P.E ∧ P.rk {e} = 1

lemma isPoint_def (P : Polymatroid α) (e : α) : P.IsPoint e ↔ e ∈ P.E ∧ P.rk {e} = 1 := Iff.rfl

lemma IsPoint.mem_ground (h : P.IsPoint e) : e ∈ P.E := h.1

lemma IsPoint.rk_eq (h : P.IsPoint e) : P.rk {e} = 1 := h.2

/-- An element `e` is a line of `P` if `e ∈ P.E` and `P.rk {e} = 2`. -/
def IsLine (P : Polymatroid α) (e : α) : Prop := e ∈ P.E ∧ P.rk {e} = 2

lemma isLine_def (P : Polymatroid α) (e : α) : P.IsLine e ↔ e ∈ P.E ∧ P.rk {e} = 2 := Iff.rfl

lemma IsLine.mem_ground (h : P.IsLine e) : e ∈ P.E := h.1

lemma IsLine.rk_eq (h : P.IsLine e) : P.rk {e} = 2 := h.2

/-- An element `e` is a plane of `P` if `e ∈ P.E` and `P.rk {e} = 3`. -/
def IsPlane (P : Polymatroid α) (e : α) : Prop := e ∈ P.E ∧ P.rk {e} = 3

lemma isPlane_def (P : Polymatroid α) (e : α) : P.IsPlane e ↔ e ∈ P.E ∧ P.rk {e} = 3 := Iff.rfl

lemma IsPlane.mem_ground (h : P.IsPlane e) : e ∈ P.E := h.1

lemma IsPlane.rk_eq (h : P.IsPlane e) : P.rk {e} = 3 := h.2

/-- Ground elements `e, f` are parallel in `P` if `0 < P.rk {e} = P.rk {f} = P.rk {e, f}`. -/
def Parallel (P : Polymatroid α) (e f : α) : Prop :=
  e ∈ P.E ∧ f ∈ P.E ∧ 0 < P.rk {e} ∧ P.rk {e} = P.rk {f} ∧ P.rk {e} = P.rk {e, f}

lemma parallel_def (P : Polymatroid α) (e f : α) :
    P.Parallel e f ↔
      e ∈ P.E ∧ f ∈ P.E ∧ 0 < P.rk {e} ∧ P.rk {e} = P.rk {f} ∧ P.rk {e} = P.rk {e, f} := Iff.rfl

lemma Parallel.mem_ground_left (h : P.Parallel e f) : e ∈ P.E := h.1

lemma Parallel.mem_ground_right (h : P.Parallel e f) : f ∈ P.E := h.2.1

lemma Parallel.rk_pos_left (h : P.Parallel e f) : 0 < P.rk {e} := h.2.2.1

lemma Parallel.rk_eq (h : P.Parallel e f) : P.rk {e} = P.rk {f} := h.2.2.2.1

lemma Parallel.rk_pair_eq (h : P.Parallel e f) : P.rk {e} = P.rk {e, f} := h.2.2.2.2

lemma Parallel.rk_pos_right (h : P.Parallel e f) : 0 < P.rk {f} := h.rk_eq ▸ h.rk_pos_left

/-- Symmetry of `Polymatroid.Parallel`. -/
lemma Parallel.symm (h : P.Parallel e f) : P.Parallel f e :=
  ⟨h.2.1, h.1, h.rk_pos_right, h.rk_eq.symm, by rw [pair_comm, ← h.rk_eq, h.rk_pair_eq]⟩

/-- Commutativity of `Polymatroid.Parallel`. -/
lemma parallel_comm (P : Polymatroid α) (e f : α) : P.Parallel e f ↔ P.Parallel f e :=
  ⟨Parallel.symm, Parallel.symm⟩

/-- An element `e` is parallel to itself iff `e ∈ P.E` and `0 < P.rk {e}`. -/
@[simp] lemma parallel_self_iff (P : Polymatroid α) (e : α) :
    P.Parallel e e ↔ e ∈ P.E ∧ 0 < P.rk {e} := by
  simp only [parallel_def, pair_eq_singleton]; tauto

/-- Transitivity of `Polymatroid.Parallel`. -/
theorem Parallel.trans (h₁ : P.Parallel e f) (h₂ : P.Parallel f g) : P.Parallel e g := by
  refine ⟨h₁.1, h₂.2.1, h₁.rk_pos_left, h₁.rk_eq.trans h₂.rk_eq, ?_⟩
  have hsub := P.rk_submod {e, f} {f, g}
  have hinter : P.rk {f} ≤ P.rk ({e, f} ∩ {f, g}) := P.rk_mono (by intro x hx; simp_all)
  have hunion : P.rk {e, g} ≤ P.rk ({e, f} ∪ {f, g}) := P.rk_mono <| by
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff, mem_union] at hx ⊢; tauto
  have hle : P.rk {e} ≤ P.rk {e, g} := P.rk_mono (singleton_subset_iff.mpr (mem_insert e {g}))
  have := h₁.rk_eq; have := h₁.rk_pair_eq; have := h₂.rk_pair_eq
  omega

/-- A subset `X ⊆ P.E` is collinear in `P` if `P.rk X = 2`. -/
def Collinear (P : Polymatroid α) (X : Set α) : Prop := X ⊆ P.E ∧ P.rk X = 2

lemma collinear_def (P : Polymatroid α) (X : Set α) :
    P.Collinear X ↔ X ⊆ P.E ∧ P.rk X = 2 := Iff.rfl

lemma Collinear.subset_ground (h : P.Collinear X) : X ⊆ P.E := h.1

lemma Collinear.rk_eq (h : P.Collinear X) : P.rk X = 2 := h.2

/-- A subset `X ⊆ P.E` is coplanar in `P` if `P.rk X = 3`. -/
def Coplanar (P : Polymatroid α) (X : Set α) : Prop := X ⊆ P.E ∧ P.rk X = 3

lemma coplanar_def (P : Polymatroid α) (X : Set α) :
    P.Coplanar X ↔ X ⊆ P.E ∧ P.rk X = 3 := Iff.rfl

lemma Coplanar.subset_ground (h : P.Coplanar X) : X ⊆ P.E := h.1

lemma Coplanar.rk_eq (h : P.Coplanar X) : P.rk X = 3 := h.2

/-- Ground elements `e, f` are skew in `P` if `0 < P.rk {e}`, `0 < P.rk {f}`, and
`P.rk {e} + P.rk {f} = P.rk {e, f}`. -/
def Skew (P : Polymatroid α) (e f : α) : Prop :=
  e ∈ P.E ∧ f ∈ P.E ∧ 0 < P.rk {e} ∧ 0 < P.rk {f} ∧ P.rk {e} + P.rk {f} = P.rk {e, f}

lemma skew_def (P : Polymatroid α) (e f : α) :
    P.Skew e f ↔
      e ∈ P.E ∧ f ∈ P.E ∧ 0 < P.rk {e} ∧ 0 < P.rk {f} ∧ P.rk {e} + P.rk {f} = P.rk {e, f} :=
  Iff.rfl

lemma Skew.mem_ground_left (h : P.Skew e f) : e ∈ P.E := h.1

lemma Skew.mem_ground_right (h : P.Skew e f) : f ∈ P.E := h.2.1

lemma Skew.rk_pos_left (h : P.Skew e f) : 0 < P.rk {e} := h.2.2.1

lemma Skew.rk_pos_right (h : P.Skew e f) : 0 < P.rk {f} := h.2.2.2.1

lemma Skew.rk_add_eq (h : P.Skew e f) : P.rk {e} + P.rk {f} = P.rk {e, f} := h.2.2.2.2

/-- Symmetry of `Polymatroid.Skew`. -/
lemma Skew.symm (h : P.Skew e f) : P.Skew f e :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by rw [add_comm, pair_comm, h.2.2.2.2]⟩

/-- Commutativity of `Polymatroid.Skew`. -/
lemma skew_comm (P : Polymatroid α) (e f : α) : P.Skew e f ↔ P.Skew f e := ⟨Skew.symm, Skew.symm⟩

/-- Skew elements are distinct. -/
lemma Skew.ne (h : P.Skew e f) : e ≠ f := by
  rintro rfl; have := h.rk_pos_left; have := h.rk_add_eq; rw [pair_eq_singleton] at this; omega

/-- Skew elements cannot be parallel. -/
lemma Skew.not_parallel (h : P.Skew e f) : ¬ P.Parallel e f := fun hpar ↦ by
  have := h.rk_pos_right; have := h.rk_add_eq; have := hpar.rk_pair_eq; omega

/-- Ground element `e` lies on `f` in `P` if `0 < P.rk {e} < P.rk {f}` and
`P.rk {f} = P.rk {e, f}`. -/
def LiesOn (P : Polymatroid α) (e f : α) : Prop :=
  e ∈ P.E ∧ f ∈ P.E ∧ 0 < P.rk {e} ∧ P.rk {e} < P.rk {f} ∧ P.rk {f} = P.rk {e, f}

lemma liesOn_def (P : Polymatroid α) (e f : α) :
    P.LiesOn e f ↔
      e ∈ P.E ∧ f ∈ P.E ∧ 0 < P.rk {e} ∧ P.rk {e} < P.rk {f} ∧ P.rk {f} = P.rk {e, f} := Iff.rfl

lemma LiesOn.mem_ground_left (h : P.LiesOn e f) : e ∈ P.E := h.1

lemma LiesOn.mem_ground_right (h : P.LiesOn e f) : f ∈ P.E := h.2.1

lemma LiesOn.rk_pos_left (h : P.LiesOn e f) : 0 < P.rk {e} := h.2.2.1

lemma LiesOn.rk_lt (h : P.LiesOn e f) : P.rk {e} < P.rk {f} := h.2.2.2.1

lemma LiesOn.rk_pair_eq (h : P.LiesOn e f) : P.rk {f} = P.rk {e, f} := h.2.2.2.2

/-- If `e` lies on `f`, then `e ≠ f`. -/
lemma LiesOn.ne (h : P.LiesOn e f) : e ≠ f := by rintro rfl; exact lt_irrefl _ h.rk_lt

/-- Asymmetry of `Polymatroid.LiesOn`. -/
lemma LiesOn.asymm (h : P.LiesOn e f) : ¬ P.LiesOn f e := fun h' ↦ lt_asymm h.rk_lt h'.rk_lt

/-- Transitivity of `Polymatroid.LiesOn`. -/
theorem LiesOn.trans (h₁ : P.LiesOn e f) (h₂ : P.LiesOn f g) : P.LiesOn e g := by
  refine ⟨h₁.1, h₂.2.1, h₁.rk_pos_left, h₁.rk_lt.trans h₂.rk_lt, ?_⟩
  have hsub := P.rk_submod {e, f} {f, g}
  have hinter : P.rk {f} ≤ P.rk ({e, f} ∩ {f, g}) := P.rk_mono (by intro x hx; simp_all)
  have hunion : P.rk {e, g} ≤ P.rk ({e, f} ∪ {f, g}) := P.rk_mono <| by
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff, mem_union] at hx ⊢; tauto
  have hle : P.rk {g} ≤ P.rk {e, g} := P.rk_mono (by intro x hx; simp_all)
  have := h₁.rk_pair_eq; have := h₂.rk_pair_eq
  omega

/-- An isomorphism preserves the rank of every ground singleton. -/
lemma Iso.rk_singleton (iso : P.Iso Q) {x : α} (hx : x ∈ P.E) :
    Q.rk {(iso.toEquiv ⟨x, hx⟩ : β)} = P.rk {x} := by
  rw [← iso.image_singleton hx, iso.rk_image]

/-- An isomorphism preserves the rank of every unordered ground pair. -/
lemma Iso.rk_pair (iso : P.Iso Q) {x y : α} (hx : x ∈ P.E) (hy : y ∈ P.E) :
    Q.rk {(iso.toEquiv ⟨x, hx⟩ : β), (iso.toEquiv ⟨y, hy⟩ : β)} = P.rk {x, y} := by
  have himg : iso.image {x, y} = {(iso.toEquiv ⟨x, hx⟩ : β), (iso.toEquiv ⟨y, hy⟩ : β)} := by
    rw [show ({x, y} : Set α) = {x} ∪ {y} from rfl, iso.image_union,
      iso.image_singleton hx, iso.image_singleton hy]; rfl
  rw [← himg, iso.rk_image]

lemma Iso.isLoop_iff (iso : P.Iso Q) {x : α} (hx : x ∈ P.E) :
    P.IsLoop x ↔ Q.IsLoop (iso.toEquiv ⟨x, hx⟩) := by
  simp only [isLoop_def, hx, (iso.toEquiv ⟨x, hx⟩).property, iso.rk_singleton hx, true_and]

lemma Iso.isPoint_iff (iso : P.Iso Q) {x : α} (hx : x ∈ P.E) :
    P.IsPoint x ↔ Q.IsPoint (iso.toEquiv ⟨x, hx⟩) := by
  simp only [isPoint_def, hx, (iso.toEquiv ⟨x, hx⟩).property, iso.rk_singleton hx, true_and]

lemma Iso.isLine_iff (iso : P.Iso Q) {x : α} (hx : x ∈ P.E) :
    P.IsLine x ↔ Q.IsLine (iso.toEquiv ⟨x, hx⟩) := by
  simp only [isLine_def, hx, (iso.toEquiv ⟨x, hx⟩).property, iso.rk_singleton hx, true_and]

lemma Iso.isPlane_iff (iso : P.Iso Q) {x : α} (hx : x ∈ P.E) :
    P.IsPlane x ↔ Q.IsPlane (iso.toEquiv ⟨x, hx⟩) := by
  simp only [isPlane_def, hx, (iso.toEquiv ⟨x, hx⟩).property, iso.rk_singleton hx, true_and]

lemma Iso.parallel_iff (iso : P.Iso Q) {x y : α} (hx : x ∈ P.E) (hy : y ∈ P.E) :
    P.Parallel x y ↔ Q.Parallel (iso.toEquiv ⟨x, hx⟩) (iso.toEquiv ⟨y, hy⟩) := by
  simp only [parallel_def, hx, hy, (iso.toEquiv ⟨x, hx⟩).property, (iso.toEquiv ⟨y, hy⟩).property,
    iso.rk_singleton hx, iso.rk_singleton hy, iso.rk_pair hx hy, true_and]

lemma Iso.collinear_iff (iso : P.Iso Q) {X : Set α} (hX : X ⊆ P.E) :
    P.Collinear X ↔ Q.Collinear (iso.image X) := by
  simp only [collinear_def, hX, iso.image_subset_ground X, iso.rk_image X, true_and]

lemma Iso.coplanar_iff (iso : P.Iso Q) {X : Set α} (hX : X ⊆ P.E) :
    P.Coplanar X ↔ Q.Coplanar (iso.image X) := by
  simp only [coplanar_def, hX, iso.image_subset_ground X, iso.rk_image X, true_and]

lemma Iso.skew_iff (iso : P.Iso Q) {x y : α} (hx : x ∈ P.E) (hy : y ∈ P.E) :
    P.Skew x y ↔ Q.Skew (iso.toEquiv ⟨x, hx⟩) (iso.toEquiv ⟨y, hy⟩) := by
  simp only [skew_def, hx, hy, (iso.toEquiv ⟨x, hx⟩).property, (iso.toEquiv ⟨y, hy⟩).property,
    iso.rk_singleton hx, iso.rk_singleton hy, iso.rk_pair hx hy, true_and]

lemma Iso.liesOn_iff (iso : P.Iso Q) {x y : α} (hx : x ∈ P.E) (hy : y ∈ P.E) :
    P.LiesOn x y ↔ Q.LiesOn (iso.toEquiv ⟨x, hx⟩) (iso.toEquiv ⟨y, hy⟩) := by
  simp only [liesOn_def, hx, hy, (iso.toEquiv ⟨x, hx⟩).property, (iso.toEquiv ⟨y, hy⟩).property,
    iso.rk_singleton hx, iso.rk_singleton hy, iso.rk_pair hx hy, true_and]

end Geometry

/-! ### 2. Closure Operator -/

section Closure
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β} {X Y : Set α} {e f : α}

/-- The closure of `X : Set α` in `P`: ground elements whose insertion does not increase rank. -/
def closure (P : Polymatroid α) (X : Set α) : Set α :=
  {e ∈ P.E | P.rk (insert e X) = P.rk X}

lemma closure_def (P : Polymatroid α) (X : Set α) :
    P.closure X = {e ∈ P.E | P.rk (insert e X) = P.rk X} := rfl

@[simp] lemma mem_closure_iff (P : Polymatroid α) (X : Set α) (e : α) :
    e ∈ P.closure X ↔ e ∈ P.E ∧ P.rk (insert e X) = P.rk X := Iff.rfl

lemma closure_subset_ground (P : Polymatroid α) (X : Set α) : P.closure X ⊆ P.E := fun _ h ↦ h.1

lemma subset_closure_of_subset (P : Polymatroid α) (hX : X ⊆ P.E) : X ⊆ P.closure X :=
  fun e he ↦ ⟨hX he, by rw [insert_eq_of_mem he]⟩

@[simp] lemma closure_ground (P : Polymatroid α) : P.closure P.E = P.E :=
  Subset.antisymm (P.closure_subset_ground P.E) (P.subset_closure_of_subset Subset.rfl)

private lemma insert_inter_ground_eq (E X : Set α) (e : α) :
    insert e (X ∩ E) ∩ E = insert e X ∩ E := by
  ext x; simp only [mem_inter_iff, mem_insert_iff]; constructor
  · rintro ⟨rfl | ⟨hx, _⟩, hxE⟩ <;> [exact ⟨Or.inl rfl, hxE⟩; exact ⟨Or.inr hx, hxE⟩]
  · rintro ⟨rfl | hx, hxE⟩ <;> [exact ⟨Or.inl rfl, hxE⟩; exact ⟨Or.inr ⟨hx, hxE⟩, hxE⟩]

/-- Closure depends only on the intersection with `P.E`. -/
@[simp] lemma closure_inter_ground (P : Polymatroid α) (X : Set α) :
    P.closure (X ∩ P.E) = P.closure X := by
  ext e; simp only [mem_closure_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← P.rk_inter_ground (insert e (X ∩ P.E)), insert_inter_ground_eq,
    P.rk_inter_ground, P.rk_inter_ground]

/-- Monotonicity of the polymatroid closure operator. -/
theorem closure_mono (P : Polymatroid α) : Monotone P.closure := fun X Y hXY e ⟨heE, he⟩ ↦ by
  refine ⟨heE, le_antisymm ?_ (P.rk_mono (subset_insert e Y))⟩
  have hsub := P.rk_submod (insert e X) Y
  have hinter : P.rk X ≤ P.rk (insert e X ∩ Y) :=
    P.rk_mono (subset_inter (subset_insert e X) hXY)
  have hunion : insert e X ∪ Y = insert e Y := by rw [insert_union, union_eq_right.mpr hXY]
  rw [hunion, he] at hsub; omega

/-- Taking closure preserves the rank of every set `X : Set α`. -/
@[simp] theorem rk_closure (P : Polymatroid α) (X : Set α) : P.rk (P.closure X) = P.rk X := by
  have hge : P.rk X ≤ P.rk (P.closure X) := by
    rw [← P.rk_inter_ground X, ← P.closure_inter_ground X]
    exact P.rk_mono (P.subset_closure_of_subset inter_subset_right)
  have haux : ∀ S : Set α, S.Finite → S ⊆ P.closure X → P.rk (S ∪ X) = P.rk X := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => intro _; simp
    | @insert a s _ _ ih =>
      intro has
      have ha : a ∈ P.closure (s ∪ X) :=
        P.closure_mono subset_union_right (has (mem_insert a s))
      rw [insert_union, ha.2, ih (fun _ hx ↦ has (mem_insert_of_mem a hx))]
  exact le_antisymm ((P.rk_mono subset_union_left).trans_eq <|
    haux (P.closure X) (P.finite_ground.subset (P.closure_subset_ground X)) Subset.rfl) hge

/-- Idempotence of the polymatroid closure operator. -/
@[simp] theorem closure_closure (P : Polymatroid α) (X : Set α) :
    P.closure (P.closure X) = P.closure X := by
  refine Subset.antisymm (fun e ⟨heE, he⟩ ↦ ⟨heE, le_antisymm ?_ (P.rk_mono (subset_insert e X))⟩)
    (P.subset_closure_of_subset (P.closure_subset_ground X))
  rw [P.rk_closure X] at he
  have h1 : P.rk (insert e X) = P.rk (insert e (X ∩ P.E)) := by
    rw [← P.rk_inter_ground (insert e X), ← insert_inter_ground_eq, P.rk_inter_ground]
  have h2 : insert e (X ∩ P.E) ⊆ insert e (P.closure X) :=
    Set.insert_subset_insert
      (P.closure_inter_ground X ▸ P.subset_closure_of_subset inter_subset_right)
  exact (h1 ▸ P.rk_mono h2).trans_eq he

lemma IsLoop.mem_closure (h : P.IsLoop e) (X : Set α) : e ∈ P.closure X :=
  ⟨h.1, le_antisymm ((singleton_union ▸ P.rk_union_le_add {e} X).trans (by rw [h.2, zero_add]))
    (P.rk_mono (subset_insert e X))⟩

lemma Parallel.mem_closure_singleton (h : P.Parallel e f) : f ∈ P.closure {e} :=
  ⟨h.2.1, by rw [pair_comm, ← h.rk_pair_eq]⟩

lemma LiesOn.mem_closure_singleton (h : P.LiesOn e f) : e ∈ P.closure {f} :=
  ⟨h.1, by rw [← h.rk_pair_eq]⟩

/-- Isomorphism equivariance of the closure operator. -/
theorem Iso.closure_image (iso : P.Iso Q) (X : Set α) :
    Q.closure (iso.image X) = iso.image (P.closure X) := by
  ext y; constructor
  · rintro ⟨hyE, hyrk⟩
    let x : P.E := iso.toEquiv.symm ⟨y, hyE⟩
    have hxy : (iso.toEquiv x : β) = y := by simp [x]
    have hins : iso.image (insert x.val X) = insert y (iso.image X) := by
      rw [← singleton_union, iso.image_union, iso.image_singleton x.property, hxy, singleton_union]
    exact ⟨iso.toEquiv x, ⟨x, ⟨x.property, by rw [← iso.rk_image, hins, hyrk, iso.rk_image]⟩,
        rfl⟩, hxy⟩
  · rintro ⟨_, ⟨⟨x, hxE⟩, hxcl, rfl⟩, rfl⟩
    refine ⟨(iso.toEquiv ⟨x, hxE⟩).property, ?_⟩
    have hins : iso.image (insert x X) = insert (iso.toEquiv ⟨x, hxE⟩ : β) (iso.image X) := by
      rw [← singleton_union, iso.image_union, iso.image_singleton hxE, singleton_union]
    rw [← hins, iso.rk_image, iso.rk_image, hxcl.2]

end Closure

/-! ### 3. Connectedness and Finite Indexed Direct Sums -/

section Connected
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- A polymatroid `P` is connected if it is not isomorphic to an internal direct sum of two
nonempty polymatroids on `α`. -/
def Connected (P : Polymatroid α) : Prop :=
  ∀ (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E),
    P₁.E.Nonempty → P₂.E.Nonempty → ¬ P.IsIso (P₁.disjointSum P₂ h)

lemma connected_def (P : Polymatroid α) :
    P.Connected ↔ ∀ (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E),
      P₁.E.Nonempty → P₂.E.Nonempty → ¬ P.IsIso (P₁.disjointSum P₂ h) := Iff.rfl

private lemma rk_eq_add_of_rk_compl_eq {P : Polymatroid α} {X A : Set α}
    (hX : X ⊆ P.E) (hA : A ⊆ P.E) (hsplit : P.rk X + P.rk (P.E \ X) = P.r) :
    P.rk A = P.rk (A ∩ X) + P.rk (A \ X) := by
  have hle : P.rk A ≤ P.rk (A ∩ X) + P.rk (A \ X) :=
    calc P.rk A = P.rk (A ∩ X ∪ A \ X) := by rw [inter_union_sdiff]
      _ ≤ P.rk (A ∩ X) + P.rk (A \ X) := P.rk_union_le_add _ _
  have hsub1 := P.rk_submod (A ∪ X) (P.E \ X)
  have h1 : (A ∪ X) ∩ (P.E \ X) = A \ X := by
    ext x; simp only [mem_inter_iff, mem_union, mem_sdiff]
    exact ⟨fun ⟨hx, _, hnx⟩ ↦ ⟨hx.resolve_right hnx, hnx⟩,
      fun ⟨hxA, hnx⟩ ↦ ⟨Or.inl hxA, hA hxA, hnx⟩⟩
  have h2 : (A ∪ X) ∪ (P.E \ X) = P.E := by
    ext x; simp only [mem_union, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hxA ↦ hA hxA) (fun hxX ↦ hX hxX)) And.left,
      fun hxE ↦ (em (x ∈ X)).elim (fun hxX ↦ Or.inl (Or.inr hxX)) (fun hnx ↦ Or.inr ⟨hxE, hnx⟩)⟩
  rw [h1, h2, rk_ground] at hsub1
  have hsub2 := P.rk_submod A X
  omega

/-- A polymatroid `P` is connected iff every proper nonempty subset `X ⊂ P.E` satisfies
`P.r < P.rk X + P.rk (P.E \ X)`. -/
theorem connected_iff_forall_r_lt_rk_add_rk_compl (P : Polymatroid α) :
    P.Connected ↔ ∀ X ⊆ P.E, X.Nonempty → X ≠ P.E → P.r < P.rk X + P.rk (P.E \ X) := by
  constructor
  · intro hconn X hXE hXne hXtop
    have hge : P.r ≤ P.rk X + P.rk (P.E \ X) :=
      calc P.r = P.rk (X ∪ P.E \ X) := by rw [union_sdiff_cancel hXE, rk_ground]
        _ ≤ P.rk X + P.rk (P.E \ X) := P.rk_union_le_add _ _
    by_contra hlt
    have hsplit : P.rk X + P.rk (P.E \ X) = P.r := by omega
    let P₁ := P.restrict X; let P₂ := P.restrict (P.E \ X)
    have hE₁ : P₁.E = X := inter_eq_right.mpr hXE
    have hE₂ : P₂.E = P.E \ X := inter_eq_right.mpr sdiff_subset
    have hdisj : Disjoint P₁.E P₂.E := by rw [hE₁, hE₂]; exact disjoint_sdiff_self_right
    have hP₂ne : P₂.E.Nonempty := by
      rw [hE₂]; by_contra hempty
      exact hXtop (Subset.antisymm hXE fun e heE ↦ by
        by_contra hneX; exact hempty ⟨e, heE, hneX⟩)
    have heq : P = P₁.disjointSum P₂ hdisj := by
      refine ext (by rw [disjointSum_ground, hE₁, hE₂, union_sdiff_cancel hXE]) fun A hA ↦ ?_
      rw [disjointSum_rk, restrict_rk, restrict_rk, inter_eq_right.mpr hXE,
        inter_eq_right.mpr sdiff_subset, show A ∩ (P.E \ X) = A \ X by
          ext x; exact ⟨fun ⟨hxA, _, hnx⟩ ↦ ⟨hxA, hnx⟩, fun ⟨hxA, hnx⟩ ↦ ⟨hxA, hA hxA, hnx⟩⟩]
      exact rk_eq_add_of_rk_compl_eq hXE hA hsplit
    exact hconn P₁ P₂ hdisj (hE₁ ▸ hXne) hP₂ne (heq ▸ isIso_refl P)
  · intro hcut P₁ P₂ hdisj ⟨a, ha⟩ ⟨b, hb⟩ ⟨iso⟩
    let X : Set α := iso.symm.image P₁.E
    have hXE : X ⊆ P.E := iso.symm.image_subset_ground P₁.E
    have hXne : X.Nonempty := ⟨(iso.symm.toEquiv ⟨a, Or.inl ha⟩ : α),
      ⟨iso.symm.toEquiv ⟨a, Or.inl ha⟩, ⟨⟨a, Or.inl ha⟩, ha, rfl⟩, rfl⟩⟩
    have hcompl : P.E \ X = iso.symm.image P₂.E := by
      rw [← iso.symm.image_ground, ← iso.symm.image_sdiff, disjointSum_ground,
        union_sdiff_left, hdisj.symm.sdiff_eq_left]
    have hXtop : X ≠ P.E := fun heq ↦ by
      have hne : (iso.symm.image P₂.E).Nonempty := ⟨(iso.symm.toEquiv ⟨b, Or.inr hb⟩ : α),
        ⟨iso.symm.toEquiv ⟨b, Or.inr hb⟩, ⟨⟨b, Or.inr hb⟩, hb, rfl⟩, rfl⟩⟩
      rw [← hcompl, heq, Set.sdiff_self] at hne; exact not_nonempty_empty hne
    have hlt := hcut X hXE hXne hXtop
    have hr : P.r = P₁.r + P₂.r := by rw [iso.r_eq, disjointSum_r]
    have hr1 : P.rk X = P₁.r := by
      rw [iso.symm.rk_image, disjointSum_rk, rk_ground, P₂.rk_eq_zero_of_disjoint hdisj, add_zero]
    have hr2 : P.rk (P.E \ X) = P₂.r := by
      rw [hcompl, iso.symm.rk_image, disjointSum_rk, P₁.rk_eq_zero_of_disjoint hdisj.symm,
        rk_ground, zero_add]
    omega

/-- An internal direct sum `P₁.disjointSum P₂ h` of nonempty polymatroids is disconnected. -/
theorem disjointSum_not_connected (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E)
    (h₁ : P₁.E.Nonempty) (h₂ : P₂.E.Nonempty) : ¬ (P₁.disjointSum P₂ h).Connected :=
  fun hconn ↦ hconn P₁ P₂ h h₁ h₂ (isIso_refl _)

/-- An external direct sum `P₁.sum P₂` of nonempty polymatroids is disconnected. -/
theorem sum_not_connected (P₁ : Polymatroid α) (P₂ : Polymatroid β)
    (h₁ : P₁.E.Nonempty) (h₂ : P₂.E.Nonempty) : ¬ (P₁.sum P₂).Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]; push Not
  refine ⟨Sum.inl '' P₁.E, subset_union_left, h₁.image Sum.inl, fun heq ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h₂
    have hmem : (Sum.inr b : α ⊕ β) ∈ Sum.inl '' P₁.E := heq ▸ Or.inr ⟨b, hb, rfl⟩
    simp at hmem
  · have hcompl : (P₁.sum P₂).E \ (Sum.inl '' P₁.E) = Sum.inr '' P₂.E := by ext (a | b) <;> simp
    have h1 : Sum.inl ⁻¹' (Sum.inl '' P₁.E : Set (α ⊕ β)) = P₁.E := by ext a; simp
    have h2 : Sum.inr ⁻¹' (Sum.inl '' P₁.E : Set (α ⊕ β)) = ∅ := by ext b; simp
    have h3 : Sum.inl ⁻¹' (Sum.inr '' P₂.E : Set (α ⊕ β)) = ∅ := by ext a; simp
    have h4 : Sum.inr ⁻¹' (Sum.inr '' P₂.E : Set (α ⊕ β)) = P₂.E := by ext b; simp
    rw [hcompl, sum_rk, sum_rk, sum_r, h1, h2, h3, h4, rk_ground, rk_empty, rk_empty, rk_ground,
      add_zero, zero_add]

/-- Canonical isomorphism between an internal direct sum `P₁.disjointSum P₂ h` and the external
direct sum `P₁.sum P₂`. -/
noncomputable def disjointSumIsoSum (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) :
    (P₁.disjointSum P₂ h).Iso (P₁.sum P₂) := by
  classical
  let toF : (P₁.disjointSum P₂ h).E → (P₁.sum P₂).E := fun ⟨x, hx⟩ ↦
    if hx₁ : x ∈ P₁.E then ⟨Sum.inl x, Or.inl ⟨x, hx₁, rfl⟩⟩
    else ⟨Sum.inr x, Or.inr ⟨x, hx.resolve_left hx₁, rfl⟩⟩
  let invF : (P₁.sum P₂).E → (P₁.disjointSum P₂ h).E := fun ⟨z, hz⟩ ↦
    match z, hz with
    | Sum.inl a, hz => ⟨a, Or.inl (by simpa using hz)⟩
    | Sum.inr b, hz => ⟨b, Or.inr (by simpa using hz)⟩
  let f : (P₁.disjointSum P₂ h).E ≃ (P₁.sum P₂).E :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨x, hx⟩ ↦ by
        by_cases hx₁ : x ∈ P₁.E <;> simp only [toF, invF, hx₁, ↓reduceDIte]
      right_inv := fun ⟨z, hz⟩ ↦ by
        cases z with
        | inl a =>
          have ha : a ∈ P₁.E := by simpa using hz
          simp only [toF, invF, ha, ↓reduceDIte]
        | inr b =>
          have hb : b ∈ P₂.E := by simpa using hz
          have hnb : b ∉ P₁.E := disjoint_right.mp h hb
          simp only [toF, invF, hnb, ↓reduceDIte] }
  refine ⟨f, fun X _ ↦ ?_⟩
  rw [sum_rk, disjointSum_rk]
  have h1 : Sum.inl ⁻¹' ((↑) '' (f '' ((P₁.disjointSum P₂ h).E ↓∩ X)) : Set (α ⊕ α)) =
      X ∩ P₁.E := by
    ext a; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, hxX, rfl⟩, hval⟩
      change (toF ⟨x, hx⟩ : α ⊕ α) = Sum.inl a at hval
      by_cases hx₁ : x ∈ P₁.E
      · simp only [toF, hx₁, ↓reduceDIte] at hval; cases hval; exact ⟨hxX, hx₁⟩
      · simp only [toF, hx₁, ↓reduceDIte] at hval; cases hval
    · rintro ⟨haX, ha₁⟩
      refine ⟨⟨Sum.inl a, Or.inl ⟨a, ha₁, rfl⟩⟩, ⟨⟨a, Or.inl ha₁⟩, haX, ?_⟩, rfl⟩
      exact Subtype.ext (by simp only [f, Equiv.coe_fn_mk, toF, ha₁, ↓reduceDIte])
  have h2 : Sum.inr ⁻¹' ((↑) '' (f '' ((P₁.disjointSum P₂ h).E ↓∩ X)) : Set (α ⊕ α)) =
      X ∩ P₂.E := by
    ext b; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, hxX, rfl⟩, hval⟩
      change (toF ⟨x, hx⟩ : α ⊕ α) = Sum.inr b at hval
      by_cases hx₁ : x ∈ P₁.E
      · simp only [toF, hx₁, ↓reduceDIte] at hval; cases hval
      · simp only [toF, hx₁, ↓reduceDIte] at hval; cases hval; exact ⟨hxX, hx.resolve_left hx₁⟩
    · rintro ⟨hbX, hb₂⟩
      have hnb₁ : b ∉ P₁.E := disjoint_right.mp h hb₂
      refine ⟨⟨Sum.inr b, Or.inr ⟨b, hb₂, rfl⟩⟩, ⟨⟨b, Or.inr hb₂⟩, hbX, ?_⟩, rfl⟩
      exact Subtype.ext (by simp only [f, Equiv.coe_fn_mk, toF, hnb₁, ↓reduceDIte])
  rw [h1, h2, P₁.rk_inter_ground, P₂.rk_inter_ground]

private lemma Iso.connected_mp (e : P.Iso Q) (hP : P.Connected) : Q.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl] at hP ⊢
  intro Y hYE ⟨y, hy⟩ hYtop
  let X : Set α := e.symm.image Y
  have hXE : X ⊆ P.E := e.symm.image_subset_ground Y
  have hXne : X.Nonempty := ⟨(e.symm.toEquiv ⟨y, hYE hy⟩ : α),
    ⟨e.symm.toEquiv ⟨y, hYE hy⟩, ⟨⟨y, hYE hy⟩, hy, rfl⟩, rfl⟩⟩
  have hXtop : X ≠ P.E := fun heq ↦ by
    apply hYtop
    rw [← e.image_symm_image hYE]; change e.image X = Q.E; rw [heq, e.image_ground]
  have hcompl : e.symm.image (Q.E \ Y) = P.E \ X := by
    rw [e.symm.image_sdiff, e.symm.image_ground]
  rw [← e.r_eq, ← e.symm.rk_image Y, ← e.symm.rk_image (Q.E \ Y), hcompl]
  exact hP X hXE hXne hXtop

/-- Isomorphism invariance of connectedness across arbitrary ambient types. -/
theorem Iso.connected_iff (iso : P.Iso Q) : P.Connected ↔ Q.Connected :=
  ⟨iso.connected_mp, iso.symm.connected_mp⟩

/-- `IsIso` invariance of connectedness. -/
lemma IsIso.connected_iff (h : P.IsIso Q) : P.Connected ↔ Q.Connected :=
  let ⟨iso⟩ := h; iso.connected_iff

/-- Connectedness is equivalent to not being isomorphic to any external direct sum `P₁.sum P₂` of
two nonempty polymatroids on `α`. -/
theorem connected_iff_not_exists_sum.{u} {α : Type u} (P : Polymatroid α) :
    P.Connected ↔ ∀ (P₁ P₂ : Polymatroid α),
      P₁.E.Nonempty → P₂.E.Nonempty → ¬ P.IsIso (P₁.sum P₂) :=
  ⟨fun hP P₁ P₂ h₁ h₂ hiso ↦ sum_not_connected P₁ P₂ h₁ h₂ (hiso.connected_iff.mp hP),
    fun hsum P₁ P₂ hdisj h₁ h₂ hiso ↦
      hsum P₁ P₂ h₁ h₂ (hiso.trans ⟨disjointSumIsoSum P₁ P₂ hdisj⟩)⟩

/-- Every polymatroid with at most one ground element is connected. -/
theorem connected_of_ncard_le_one (h : P.E.ncard ≤ 1) : P.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro X hXE ⟨x, hx⟩ hXtop
  have ⟨y, hyE, hny⟩ : ∃ y ∈ P.E, y ∉ X := by
    by_contra hall; push Not at hall; exact hXtop (Subset.antisymm hXE hall)
  have hxy : x ≠ y := fun heq ↦ hny (heq ▸ hx)
  have htwo : 2 ≤ P.E.ncard :=
    ncard_pair hxy ▸ ncard_le_ncard (pair_subset (hXE hx) hyE) P.finite_ground
  omega

/-- A connected polymatroid on at least two ground elements has no loops. -/
lemma Connected.not_isLoop_of_two_le_ncard (hP : P.Connected) (hcard : 2 ≤ P.E.ncard) (e : α) :
    ¬ P.IsLoop e := fun hloop ↦ by
  have hne : ({e} : Set α) ≠ P.E := fun heq ↦ by
    have := congr_arg Set.ncard heq; rw [ncard_singleton] at this; omega
  have hlt := (connected_iff_forall_r_lt_rk_add_rk_compl P).mp hP {e}
    (singleton_subset_iff.mpr hloop.1) (singleton_nonempty e) hne
  have hle : P.rk (P.E \ {e}) ≤ P.r := P.rk_le_r _
  rw [hloop.2, zero_add] at hlt; omega

/-- In a connected polymatroid with at least two ground elements, total rank is strictly less than
the sum of singleton ranks. -/
theorem Connected.r_lt_sum_singleton (hP : P.Connected) (hcard : 2 ≤ P.E.ncard) :
    P.r < ∑ e ∈ P.finite_ground.toFinset, P.rk {e} := by
  classical
  obtain ⟨e, heE⟩ : P.E.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hneE : ({e} : Set α) ≠ P.E := fun heq ↦ by
    have := congr_arg Set.ncard heq; rw [ncard_singleton] at this; omega
  have hlt := (connected_iff_forall_r_lt_rk_add_rk_compl P).mp hP {e}
    (singleton_subset_iff.mpr heE) (singleton_nonempty e) hneE
  have hfin : (P.E \ {e}).Finite := P.finite_ground.subset sdiff_subset
  have hsum : P.rk (P.E \ {e}) ≤ ∑ x ∈ hfin.toFinset, P.rk {x} := P.rk_le_sum_singleton hfin
  have hto : P.finite_ground.toFinset = insert e hfin.toFinset := by
    ext x; simp only [Finite.mem_toFinset, Finset.mem_insert, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hxE ↦ (em (x = e)).elim Or.inl fun hne ↦ Or.inr ⟨hxE, hne⟩,
      fun h ↦ h.elim (fun hxe ↦ hxe ▸ heE) And.left⟩
  rw [hto, Finset.sum_insert (by simp)]
  omega

/-- Finite indexed internal direct sum of a pairwise-disjoint family of polymatroids. -/
def biUnionSum {ι : Type*} (s : Finset ι) (f : ι → Polymatroid α)
    (h : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ (f i).E)) : Polymatroid α where
  E := ⋃ i ∈ s, (f i).E
  rk := fun X ↦ ∑ i ∈ s, (f i).rk X
  finite_ground := s.finite_toSet.biUnion fun i _ ↦ (f i).finite_ground
  rk_empty := by simp
  rk_inter_ground := fun X ↦ Finset.sum_congr rfl fun i hi ↦ by
    have hEq : (⋃ j ∈ s, (f j).E) ∩ (f i).E = (f i).E := by
      ext x; simp only [mem_inter_iff, mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨j, hj, hxj⟩, hxi⟩ ↦
        (h.eq hj hi (not_disjoint_iff.mpr ⟨x, hxj, hxi⟩)) ▸ hxj,
        fun hx ↦ ⟨⟨i, hi, hx⟩, hx⟩⟩
    rw [← (f i).rk_inter_ground (X ∩ ⋃ j ∈ s, (f j).E), inter_assoc, hEq, (f i).rk_inter_ground]
  rk_mono' := fun _ _ hXY _ ↦ Finset.sum_le_sum fun i _ ↦ (f i).rk_mono hXY
  rk_submod' := fun X Y _ _ ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (f i).rk_submod X Y

section BiUnionSumAPI
variable {ι : Type*} {s : Finset ι} {f : ι → Polymatroid α} {k : ℕ}

@[simp] lemma biUnionSum_ground (h : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ (f i).E)) :
    (biUnionSum s f h).E = ⋃ i ∈ s, (f i).E := rfl

@[simp] lemma biUnionSum_rk (h : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ (f i).E)) (X : Set α) :
    (biUnionSum s f h).rk X = ∑ i ∈ s, (f i).rk X := rfl

@[simp] lemma biUnionSum_r (h : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ (f i).E)) :
    (biUnionSum s f h).r = ∑ i ∈ s, (f i).r := by
  rw [r_def, biUnionSum_ground, biUnionSum_rk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsub : (f i).E ⊆ ⋃ j ∈ s, (f j).E := fun x hx ↦ mem_iUnion₂.mpr ⟨i, hi, hx⟩
  rw [← (f i).rk_inter_ground, inter_eq_right.mpr hsub, rk_ground]

@[simp] lemma biUnionSum_empty (f : ι → Polymatroid α)
    (h : Set.PairwiseDisjoint ((∅ : Finset ι) : Set ι) (fun i ↦ (f i).E)) :
    biUnionSum (∅ : Finset ι) f h = emptyOn α :=
  ext (by simp) fun _ _ ↦ by simp

/-- Inserting a fresh index into `biUnionSum` agrees with `disjointSum`. -/
lemma biUnionSum_insert [DecidableEq ι] {i : ι} (hi : i ∉ s) (f : ι → Polymatroid α)
    (h : Set.PairwiseDisjoint ((insert i s : Finset ι) : Set ι) (fun j ↦ (f j).E)) :
    biUnionSum (insert i s) f h =
      (f i).disjointSum (biUnionSum s f (h.subset (by simp)))
        (by
          rw [biUnionSum_ground]
          exact disjoint_iUnion₂_right.mpr fun j hj ↦
            h (by simp) (by simp [hj]) fun heq ↦ hi (heq ▸ hj)) := by
  refine ext ?_ fun X _ ↦ by
    rw [biUnionSum_rk, disjointSum_rk, biUnionSum_rk, Finset.sum_insert hi]
  ext x; simp [Finset.mem_insert]

/-- A finite indexed direct sum of `k`-polymatroids is a `k`-polymatroid. -/
lemma biUnionSum_isKPolymatroid (h : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ (f i).E))
    (hf : ∀ i ∈ s, (f i).IsKPolymatroid k) : (biUnionSum s f h).IsKPolymatroid k := by
  intro e he; rw [biUnionSum_ground] at he; simp only [mem_iUnion, exists_prop] at he
  obtain ⟨i, hi, hei⟩ := he
  rw [biUnionSum_rk, Finset.sum_eq_single i]
  · exact hf i hi e hei
  · intro j hj hji
    exact (f j).rk_singleton_eq_zero_of_notMem (disjoint_left.mp (h hi hj hji.symm) hei)
  · intro hni; exact (hni hi).elim

end BiUnionSumAPI
end Connected

/-! ### 4. Simplification and Simple Polymatroids -/

section SimplePred
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β} {e f : α}

/-- A polymatroid `P` is simple if it has no loops and no distinct parallel points. -/
def Simple (P : Polymatroid α) : Prop :=
  (∀ e, ¬ P.IsLoop e) ∧ (∀ e f, P.IsPoint e → P.IsPoint f → P.Parallel e f → e = f)

lemma simple_def (P : Polymatroid α) :
    P.Simple ↔
      (∀ e, ¬ P.IsLoop e) ∧ (∀ e f, P.IsPoint e → P.IsPoint f → P.Parallel e f → e = f) := Iff.rfl

lemma Simple.not_isLoop (hP : P.Simple) (e : α) : ¬ P.IsLoop e := hP.1 e

lemma Simple.eq_of_parallel_points (hP : P.Simple) (he : P.IsPoint e) (hf : P.IsPoint f)
    (hpar : P.Parallel e f) : e = f := hP.2 e f he hf hpar

/-- Distinct points in a simple polymatroid have pair rank `2`. -/
theorem Simple.rk_pair_of_isPoint (hP : P.Simple) (hne : e ≠ f) (he : P.IsPoint e)
    (hf : P.IsPoint f) : P.rk {e, f} = 2 := by
  have hle : P.rk {e, f} ≤ 2 := by
    have := P.rk_union_le_add {e} {f}; rw [he.2, hf.2] at this; exact this
  have hge : 1 ≤ P.rk {e, f} := he.2 ▸ P.rk_mono (singleton_subset_iff.mpr (mem_insert e {f}))
  have hre := he.2; have hrf := hf.2
  have hne1 : P.rk {e, f} ≠ 1 := fun h1 ↦
    hne <| hP.eq_of_parallel_points he hf ⟨he.1, hf.1, by omega, by omega, by omega⟩
  omega

/-- Restrictions of simple polymatroids are simple. -/
theorem Simple.restrict (hP : P.Simple) (R : Set α) : (P.restrict R).Simple := by
  refine ⟨fun e ⟨he, hrk⟩ ↦ ?_, fun e f ⟨he, hre⟩ ⟨hf, hrf⟩ hpar ↦ ?_⟩
  · rw [restrict_rk_of_subset P (singleton_subset_iff.mpr he)] at hrk
    exact hP.not_isLoop e ⟨he.1, hrk⟩
  · rw [restrict_rk_of_subset P (singleton_subset_iff.mpr he)] at hre
    rw [restrict_rk_of_subset P (singleton_subset_iff.mpr hf)] at hrf
    have href := hpar.rk_pair_eq
    rw [restrict_rk_of_subset P (singleton_subset_iff.mpr he),
      restrict_rk_of_subset P (pair_subset he hf)] at href
    exact hP.eq_of_parallel_points ⟨he.1, hre⟩ ⟨hf.1, hrf⟩
      ⟨he.1, hf.1, by omega, by omega, by omega⟩

/-- Deletions of simple polymatroids are simple. -/
theorem Simple.delete (hP : P.Simple) (D : Set α) : (P.delete D).Simple := by
  have heq : P.delete D = P.restrict (P.E \ D) :=
    ext (by simp) fun _ _ ↦ by rw [delete_rk, restrict_rk, inter_eq_right.mpr sdiff_subset]
  exact heq ▸ hP.restrict (P.E \ D)

private lemma Iso.simple_mp (e : P.Iso Q) (hP : P.Simple) : Q.Simple := by
  refine ⟨fun y hy ↦ hP.not_isLoop _ ((e.symm.isLoop_iff hy.1).mp hy),
    fun y₁ y₂ hy₁ hy₂ hpar ↦ ?_⟩
  have heq := hP.eq_of_parallel_points ((e.symm.isPoint_iff hy₁.1).mp hy₁)
    ((e.symm.isPoint_iff hy₂.1).mp hy₂) ((e.symm.parallel_iff hy₁.1 hy₂.1).mp hpar)
  exact congr_arg Subtype.val (e.symm.toEquiv.injective (Subtype.ext heq))

/-- Isomorphism invariance of `Simple`. -/
theorem Iso.simple_iff (iso : P.Iso Q) : P.Simple ↔ Q.Simple :=
  ⟨iso.simple_mp, iso.symm.simple_mp⟩

lemma IsIso.simple_iff (h : P.IsIso Q) : P.Simple ↔ Q.Simple := let ⟨iso⟩ := h; iso.simple_iff

end SimplePred

end

public section

section Simplify
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β} {k : ℕ}

private def pointClass (P : Polymatroid α) (e : α) : Set α := {x | P.Parallel e x}

private lemma pointClass_nonempty {P : Polymatroid α} {e : α} (he : P.IsPoint e) :
    (pointClass P e).Nonempty := by
  have := he.2; exact ⟨e, (parallel_self_iff P e).mpr ⟨he.1, by omega⟩⟩

private lemma pointClass_eq_of_parallel {P : Polymatroid α} {e f : α} (h : P.Parallel e f) :
    pointClass P e = pointClass P f :=
  Set.ext fun _ ↦ ⟨fun hxe ↦ h.symm.trans hxe, fun hxf ↦ h.trans hxf⟩

private lemma some_eq_of_eq {S T : Set α} (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    hS.some = hT.some := by subst h; rfl

private noncomputable def pointRep (P : Polymatroid α) (e : α) (he : P.IsPoint e) : α :=
  (pointClass_nonempty he).some

private lemma pointRep_parallel {P : Polymatroid α} {e : α} (he : P.IsPoint e) :
    P.Parallel e (pointRep P e he) := (pointClass_nonempty he).some_mem

private lemma pointRep_isPoint {P : Polymatroid α} {e : α} (he : P.IsPoint e) :
    P.IsPoint (pointRep P e he) :=
  have h := pointRep_parallel he; ⟨h.2.1, by have := h.rk_eq; have := he.2; omega⟩

private lemma pointRep_eq_of_parallel {P : Polymatroid α} {e f : α}
    (he : P.IsPoint e) (hf : P.IsPoint f) (h : P.Parallel e f) :
    pointRep P e he = pointRep P f hf :=
  some_eq_of_eq (pointClass_eq_of_parallel h) (pointClass_nonempty he) (pointClass_nonempty hf)

private lemma pointRep_pointRep {P : Polymatroid α} {e : α} (he : P.IsPoint e) :
    pointRep P (pointRep P e he) (pointRep_isPoint he) = pointRep P e he :=
  (pointRep_eq_of_parallel he (pointRep_isPoint he) (pointRep_parallel he)).symm

private noncomputable def simplifySet (P : Polymatroid α) : Set α :=
  {e ∈ P.E | 2 ≤ P.rk {e}} ∪ {e | ∃ he : P.IsPoint e, e = pointRep P e he}

private lemma simplifySet_subset_ground (P : Polymatroid α) : simplifySet P ⊆ P.E := by
  rintro e (⟨heE, _⟩ | ⟨he, _⟩) <;> [exact heE; exact he.1]

/-- The canonical simplification `P.simplify` ($S(\rho)$): the restriction of `P` keeping all
elements of rank at least `2`, removing all loops, and keeping one chosen representative from each
parallel class of points. -/
noncomputable def simplify (P : Polymatroid α) : Polymatroid α := P.restrict (simplifySet P)

/-- The simplification `P.simplify` is a minor of `P`. -/
lemma simplify_isMinor (P : Polymatroid α) : P.simplify.IsMinor P :=
  P.restrict_isMinor (simplifySet P)

/-- The ground set of `P.simplify` is contained in `P.E`. -/
lemma simplify_subset_ground (P : Polymatroid α) : P.simplify.E ⊆ P.E := inter_subset_left

private lemma simplify_ground_eq (P : Polymatroid α) : P.simplify.E = simplifySet P :=
  inter_eq_right.mpr (simplifySet_subset_ground P)

/-- Rank on subsets of `P.simplify.E` agrees with rank in `P`. -/
lemma simplify_rk_of_subset (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.simplify.E) :
    P.simplify.rk X = P.rk X := P.restrict_rk_of_subset hX

/-- Simplification equals restriction to its own ground set. -/
lemma simplify_eq_restrict (P : Polymatroid α) : P.simplify = P.restrict P.simplify.E :=
  ext (by simp [simplify_subset_ground]) fun _ hX ↦
    (P.simplify_rk_of_subset hX).trans (P.restrict_rk_of_subset
      (subset_inter (hX.trans P.simplify_subset_ground) hX)).symm

/-- Every ground element of rank at least `2` survives in `P.simplify.E`. -/
lemma mem_simplify_of_two_le_rk {P : Polymatroid α} {e : α}
    (he : e ∈ P.E) (hrk : 2 ≤ P.rk {e}) : e ∈ P.simplify.E := by
  rw [simplify_ground_eq]; exact Or.inl ⟨he, hrk⟩

private lemma pointRep_mem_simplify {P : Polymatroid α} {e : α} (he : P.IsPoint e) :
    pointRep P e he ∈ P.simplify.E := by
  rw [simplify_ground_eq]; exact Or.inr ⟨pointRep_isPoint he, (pointRep_pointRep he).symm⟩

/-- Every point of `P` is parallel to some element of `P.simplify.E`. -/
lemma exists_mem_simplify_parallel_of_isPoint {P : Polymatroid α} {e : α} (he : P.IsPoint e) :
    ∃ f ∈ P.simplify.E, P.Parallel e f :=
  ⟨pointRep P e he, pointRep_mem_simplify he, pointRep_parallel he⟩

/-- Every simplification `P.simplify` is simple. -/
theorem simplify_simple (P : Polymatroid α) : P.simplify.Simple := by
  refine ⟨fun e ⟨he, hrk⟩ ↦ ?_, fun e f ⟨he, hre⟩ ⟨hf, hrf⟩ hpar ↦ ?_⟩
  · rw [simplify_rk_of_subset P (singleton_subset_iff.mpr he)] at hrk
    rw [simplify_ground_eq] at he
    rcases he with ⟨_, hge⟩ | ⟨hp, _⟩ <;> [omega; (have := hp.2; omega)]
  · rw [simplify_rk_of_subset P (singleton_subset_iff.mpr he)] at hre
    rw [simplify_rk_of_subset P (singleton_subset_iff.mpr hf)] at hrf
    have href := hpar.rk_pair_eq
    rw [simplify_rk_of_subset P (singleton_subset_iff.mpr he),
      simplify_rk_of_subset P (pair_subset he hf)] at href
    have hparP : P.Parallel e f :=
      ⟨P.simplify_subset_ground he, P.simplify_subset_ground hf, by omega, by omega, by omega⟩
    rw [simplify_ground_eq] at he hf
    rcases he with ⟨_, hge⟩ | ⟨hpe, he_eq⟩; · omega
    rcases hf with ⟨_, hge⟩ | ⟨hpf, hf_eq⟩; · omega
    rw [he_eq, hf_eq]; exact pointRep_eq_of_parallel hpe hpf hparP

/-- Simplification preserves total rank: `P.simplify.r = P.r`. -/
@[simp] theorem simplify_r (P : Polymatroid α) : P.simplify.r = P.r := by
  have hcl : P.closure P.simplify.E = P.E := by
    refine Subset.antisymm (P.closure_subset_ground _) fun e heE ↦ ?_
    by_cases h0 : P.rk {e} = 0
    · exact IsLoop.mem_closure ⟨heE, h0⟩ P.simplify.E
    · by_cases h1 : P.rk {e} = 1
      · have hp : P.IsPoint e := ⟨heE, h1⟩
        exact P.closure_mono (singleton_subset_iff.mpr (pointRep_mem_simplify hp))
          (pointRep_parallel hp).symm.mem_closure_singleton
      · exact P.subset_closure_of_subset P.simplify_subset_ground
          (mem_simplify_of_two_le_rk heE (by omega))
  rw [r_def, simplify_rk_of_subset P Subset.rfl, ← P.rk_closure P.simplify.E, hcl, rk_ground]

/-- A polymatroid equals its simplification iff it is simple. -/
theorem simplify_eq_self_iff (P : Polymatroid α) : P.simplify = P ↔ P.Simple := by
  refine ⟨fun h ↦ h ▸ P.simplify_simple, fun hP ↦ ?_⟩
  have hE : P.simplify.E = P.E := by
    refine Subset.antisymm P.simplify_subset_ground fun e heE ↦ ?_
    have h0 : P.rk {e} ≠ 0 := fun hrk ↦ hP.not_isLoop e ⟨heE, hrk⟩
    by_cases h1 : P.rk {e} = 1
    · have hp : P.IsPoint e := ⟨heE, h1⟩
      exact (hP.eq_of_parallel_points hp (pointRep_isPoint hp) (pointRep_parallel hp)) ▸
        pointRep_mem_simplify hp
    · exact mem_simplify_of_two_le_rk heE (by omega)
  exact ext hE fun X hX ↦ P.simplify_rk_of_subset hX

@[simp] lemma simplify_simplify (P : Polymatroid α) : P.simplify.simplify = P.simplify :=
  (simplify_eq_self_iff P.simplify).mpr P.simplify_simple

/-- Simplification preserves being a `k`-polymatroid. -/
lemma simplify_isKPolymatroid (hP : P.IsKPolymatroid k) : P.simplify.IsKPolymatroid k :=
  hP.restrict (simplifySet P)

private lemma simplify_rk_pos {P : Polymatroid α} {x : P.simplify.E} : 0 < P.rk {x.val} := by
  by_contra h0
  exact P.simplify_simple.not_isLoop x.val
    ⟨x.property, by rw [P.simplify_rk_of_subset (singleton_subset_iff.mpr x.property)]; omega⟩

private noncomputable def simplifyMapElem (iso : P.Iso Q) (x : P.simplify.E) : Q.simplify.E := by
  classical
  let hxE : x.val ∈ P.E := P.simplify_subset_ground x.property
  let y : β := (iso.toEquiv ⟨x.val, hxE⟩ : β)
  let hyE : y ∈ Q.E := (iso.toEquiv ⟨x.val, hxE⟩).property
  exact if hy : Q.IsPoint y then ⟨pointRep Q y hy, pointRep_mem_simplify hy⟩
  else ⟨y, mem_simplify_of_two_le_rk hyE (by
    have hpos : 0 < P.rk {x.val} := simplify_rk_pos
    have hrk : Q.rk {y} = P.rk {x.val} := iso.rk_singleton hxE
    have h1 : Q.rk {y} ≠ 1 := fun h1 ↦ hy ⟨hyE, h1⟩
    omega)⟩

private lemma simplifyMapElem_parallel (iso : P.Iso Q) (x : P.simplify.E) :
    Q.Parallel (iso.toEquiv ⟨x.val, P.simplify_subset_ground x.property⟩ : β)
        (simplifyMapElem iso x).val := by
  classical
  let hxE : x.val ∈ P.E := P.simplify_subset_ground x.property
  let y : β := (iso.toEquiv ⟨x.val, hxE⟩ : β)
  have hyE : y ∈ Q.E := (iso.toEquiv ⟨x.val, hxE⟩).property
  change Q.Parallel y (if hy : Q.IsPoint y then
    (⟨pointRep Q y hy, pointRep_mem_simplify hy⟩ : Q.simplify.E) else _).val
  split_ifs with hy
  · exact pointRep_parallel hy
  · have hpos : 0 < P.rk {x.val} := simplify_rk_pos
    have hrk : Q.rk {y} = P.rk {x.val} := iso.rk_singleton hxE
    exact (parallel_self_iff Q y).mpr ⟨hyE, by omega⟩

private lemma simplifyMapElem_symm_apply (iso : P.Iso Q) (x : P.simplify.E) :
    simplifyMapElem iso.symm (simplifyMapElem iso x) = x := by
  classical
  let hxE : x.val ∈ P.E := P.simplify_subset_ground x.property
  let y : β := (iso.toEquiv ⟨x.val, hxE⟩ : β)
  have hyE : y ∈ Q.E := (iso.toEquiv ⟨x.val, hxE⟩).property
  by_cases hx : P.IsPoint x.val
  · have hpar1 := (iso.symm.parallel_iff hyE
      (Q.simplify_subset_ground (simplifyMapElem iso x).property)).mp
          (simplifyMapElem_parallel iso x)
    have hsym : (iso.symm.toEquiv ⟨y, hyE⟩ : α) = x.val := by
      change (iso.toEquiv.symm (iso.toEquiv ⟨x.val, hxE⟩) : α) = x.val; simp
    rw [hsym] at hpar1
    have hpar := hpar1.trans (simplifyMapElem_parallel iso.symm (simplifyMapElem iso x))
    have hx' := (simplifyMapElem iso.symm (simplifyMapElem iso x)).property
    have hparS : P.simplify.Parallel x.val (simplifyMapElem iso.symm
        (simplifyMapElem iso x)).val := by
      refine ⟨x.property, hx', ?_, ?_, ?_⟩ <;>
        rw [P.simplify_rk_of_subset (singleton_subset_iff.mpr x.property)]
      · exact hpar.rk_pos_left
      · rw [P.simplify_rk_of_subset (singleton_subset_iff.mpr hx')]; exact hpar.rk_eq
      · rw [P.simplify_rk_of_subset (pair_subset x.property hx')]; exact hpar.rk_pair_eq
    refine Subtype.ext (P.simplify_simple.eq_of_parallel_points
      ⟨hx', by
        rw [P.simplify_rk_of_subset (singleton_subset_iff.mpr hx'), ← hpar.rk_eq]; exact hx.2⟩
      ⟨x.property, by rw [P.simplify_rk_of_subset
          (singleton_subset_iff.mpr x.property)]; exact hx.2⟩
      hparS.symm)
  · have hny : ¬ Q.IsPoint y := fun hy ↦ hx ((iso.isPoint_iff hxE).mpr hy)
    have hval1 : (simplifyMapElem iso x).val = y := by
      change (if hy : Q.IsPoint y then
        (⟨pointRep Q y hy, pointRep_mem_simplify hy⟩ : Q.simplify.E) else _).val = y
      simp only [hny, ↓reduceDIte]; rfl
    have hsym : (iso.symm.toEquiv ⟨(simplifyMapElem iso x).val,
        Q.simplify_subset_ground (simplifyMapElem iso x).property⟩ : α) = x.val := by
      have hsub : (⟨(simplifyMapElem iso x).val,
          Q.simplify_subset_ground (simplifyMapElem iso x).property⟩ : Q.E) =
          iso.toEquiv ⟨x.val, hxE⟩ := Subtype.ext hval1
      change (iso.toEquiv.symm _ : α) = x.val; rw [hsub, Equiv.symm_apply_apply]
    apply Subtype.ext
    change (if hx' : P.IsPoint _ then
      (⟨pointRep P _ hx', pointRep_mem_simplify hx'⟩ : P.simplify.E) else _).val = x.val
    split_ifs with hx'
    · rw [hsym] at hx'; exact (hx hx').elim
    · exact hsym

/-- Induced isomorphism between the simplifications of isomorphic polymatroids. -/
noncomputable def Iso.simplify (iso : P.Iso Q) : P.simplify.Iso Q.simplify where
  toEquiv :=
    { toFun := simplifyMapElem iso
      invFun := simplifyMapElem iso.symm
      left_inv := simplifyMapElem_symm_apply iso
      right_inv := fun y ↦ by
        have h := simplifyMapElem_symm_apply iso.symm y; simpa [Iso.symm_symm] using h }
  rk_image' := fun X hX ↦ by
    let Y : Set β := (↑) '' (simplifyMapElem iso '' (P.simplify.E ↓∩ X))
    have hYE : Y ⊆ Q.simplify.E := by rintro _ ⟨⟨_, hy⟩, _, rfl⟩; exact hy
    change Q.simplify.rk Y = P.simplify.rk X
    rw [Q.simplify_rk_of_subset hYE, P.simplify_rk_of_subset hX, ← iso.rk_image X]
    have hYsub : Y ⊆ Q.closure (iso.image X) := by
      rintro _ ⟨_, ⟨⟨a, haS⟩, haX, rfl⟩, rfl⟩
      have haE : a ∈ P.E := P.simplify_subset_ground haS
      have hmem : (iso.toEquiv ⟨a, haE⟩ : β) ∈ iso.image X :=
        ⟨iso.toEquiv ⟨a, haE⟩, ⟨⟨a, haE⟩, haX, rfl⟩, rfl⟩
      exact Q.closure_mono (singleton_subset_iff.mpr hmem)
        (simplifyMapElem_parallel iso ⟨a, haS⟩).mem_closure_singleton
    have hImgsub : iso.image X ⊆ Q.closure Y := by
      rintro _ ⟨_, ⟨⟨a, haE⟩, haX, rfl⟩, rfl⟩
      have haS : a ∈ P.simplify.E := hX haX
      have hmem : (simplifyMapElem iso ⟨a, haS⟩).val ∈ Y :=
        ⟨simplifyMapElem iso ⟨a, haS⟩, ⟨⟨a, haS⟩, haX, rfl⟩, rfl⟩
      exact Q.closure_mono (singleton_subset_iff.mpr hmem)
        (simplifyMapElem_parallel iso ⟨a, haS⟩).symm.mem_closure_singleton
    exact le_antisymm ((Q.rk_mono hYsub).trans_eq (Q.rk_closure _))
      ((Q.rk_mono hImgsub).trans_eq (Q.rk_closure Y))

/-- Isomorphic polymatroids have isomorphic simplifications. -/
theorem Iso.simplify_isIso (h : P.IsIso Q) : P.simplify.IsIso Q.simplify :=
  let ⟨iso⟩ := h; ⟨iso.simplify⟩

end Simplify

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private lemma uniformOn_pair_rks {α : Type*} {a b : α} (hab : a ≠ b) (r : ℕ) :
    let hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
    let P := uniformOn {a, b} hfin 1 r
    a ∈ P.E ∧ b ∈ P.E ∧ P.rk {a} = min 1 r ∧ P.rk {b} = min 1 r ∧ P.rk {a, b} = min 2 r := by
  intro hfin P
  have ha : a ∈ P.E := mem_insert a {b}
  have hb : b ∈ P.E := mem_insert_of_mem a (mem_singleton b)
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · rw [uniformOn_rk_of_subset hfin 1 r (singleton_subset_iff.mpr ha), ncard_singleton, mul_one]
  · rw [uniformOn_rk_of_subset hfin 1 r (singleton_subset_iff.mpr hb), ncard_singleton, mul_one]
  · rw [uniformOn_rk_of_subset hfin 1 r Subset.rfl, ncard_pair hab, one_mul]

/-- Non-vacuity witness for `Parallel` (distinct parallel elements) on any nontrivial carrier. -/
theorem exists_parallel (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e f : α), e ≠ f ∧ P.Parallel e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨ha, hb, hra, hrb, hrab⟩ := uniformOn_pair_rks hab 1
  exact ⟨uniformOn {a, b} ((finite_singleton b).insert a) 1 1, a, b, hab,
    ha, hb, by omega, by omega, by omega⟩

/-- Non-tautology witness for `Parallel` on distinct ground elements of a nontrivial carrier. -/
theorem exists_not_parallel (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e f : α), e ∈ P.E ∧ f ∈ P.E ∧ e ≠ f ∧ ¬ P.Parallel e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨ha, hb, hra, _, hrab⟩ := uniformOn_pair_rks hab 2
  exact ⟨uniformOn {a, b} ((finite_singleton b).insert a) 1 2, a, b, ha, hb, hab,
    fun h ↦ by have := h.rk_pair_eq; omega⟩

/-- Non-vacuity witness for `Skew` on any nontrivial carrier. -/
theorem exists_skew (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e f : α), P.Skew e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨ha, hb, hra, hrb, hrab⟩ := uniformOn_pair_rks hab 2
  exact ⟨uniformOn {a, b} ((finite_singleton b).insert a) 1 2, a, b,
    ha, hb, by omega, by omega, by omega⟩

/-- Non-tautology witness for `Skew` on distinct ground elements of a nontrivial carrier. -/
theorem exists_not_skew (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e f : α), e ∈ P.E ∧ f ∈ P.E ∧ e ≠ f ∧ ¬ P.Skew e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨ha, hb, hra, hrb, hrab⟩ := uniformOn_pair_rks hab 1
  exact ⟨uniformOn {a, b} ((finite_singleton b).insert a) 1 1, a, b, ha, hb, hab,
    fun h ↦ by have := h.rk_add_eq; omega⟩

/-- Non-vacuity witness for `LiesOn` (a point lying on a line) on any nontrivial carrier. -/
theorem exists_liesOn (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e f : α), P.LiesOn e f := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let ρ : Set α → ℕ := fun X ↦ if b ∈ X then 2 else if a ∈ X then 1 else 0
  let P : Polymatroid α := ofSetRank {a, b} ((finite_singleton b).insert a) ρ (by simp [ρ])
    (fun X Y hXY _ ↦ by
      simp only [ρ]
      by_cases hbX : b ∈ X
      · simp [hbX, hXY hbX]
      · by_cases haX : a ∈ X
        · by_cases hbY : b ∈ Y <;> simp [hbX, haX, hbY, hXY haX]
        · simp [hbX, haX])
    (fun X Y _ _ ↦ by
      simp only [ρ]
      by_cases hbX : b ∈ X <;> by_cases haX : a ∈ X <;>
        by_cases hbY : b ∈ Y <;> by_cases haY : a ∈ Y <;> simp [hbX, haX, hbY, haY])
  have hba : b ∉ ({a} : Set α) := fun h ↦ hab (mem_singleton_iff.mp h).symm
  have hra : P.rk {a} = 1 := by simp [P, ρ, hba]
  have hrb : P.rk {b} = 2 := by simp [P, ρ]
  have hrab : P.rk {a, b} = 2 := by simp [P, ρ]
  exact ⟨P, a, b, mem_insert a {b}, mem_insert_of_mem a (mem_singleton b),
    by omega, by omega, by omega⟩

/-- Non-tautology witness for `LiesOn` on distinct ground elements of a nontrivial carrier. -/
theorem exists_not_liesOn (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e f : α), e ∈ P.E ∧ f ∈ P.E ∧ e ≠ f ∧ ¬ P.LiesOn e f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨ha, hb, hra, hrb, _⟩ := uniformOn_pair_rks hab 2
  exact ⟨uniformOn {a, b} ((finite_singleton b).insert a) 1 2, a, b, ha, hb, hab,
    fun h ↦ by have := h.rk_lt; omega⟩

/-- Non-vacuity witness for `Connected` with at least two ground elements. -/
theorem exists_connected (α : Type*) [Nontrivial α] :
    ∃ P : Polymatroid α, 2 ≤ P.E.ncard ∧ P.Connected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let P := uniformOn {a, b} hfin 1 1
  refine ⟨P, by simp [P, ncard_pair hab], ?_⟩
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro X hXE hXne hXtop
  have hcompl_ne : (P.E \ X).Nonempty := by
    by_contra hempty; exact hXtop (Subset.antisymm hXE fun e heE ↦ by
      by_contra hneX; exact hempty ⟨e, heE, hneX⟩)
  have hXpos : 1 ≤ X.ncard :=
    Nat.pos_of_ne_zero (ncard_ne_zero_of_mem hXne.some_mem (hfin.subset hXE))
  have hCpos : 1 ≤ (P.E \ X).ncard :=
    Nat.pos_of_ne_zero (ncard_ne_zero_of_mem hcompl_ne.some_mem (hfin.subset sdiff_subset))
  rw [uniformOn_ground] at hCpos
  rw [uniformOn_r, uniformOn_rk_of_subset hfin 1 1 hXE, uniformOn_ground,
    uniformOn_rk_of_subset hfin 1 1 sdiff_subset, ncard_pair hab]
  omega

/-- Non-tautology witness for `Connected` on any nontrivial carrier. -/
theorem exists_not_connected (α : Type*) [Nontrivial α] :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ ¬ P.Connected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hdisj : Disjoint (singleton a 1).E (singleton b 1).E := disjoint_singleton.mpr hab
  exact ⟨(singleton a 1).disjointSum (singleton b 1) hdisj, ⟨a, Or.inl (mem_singleton a)⟩,
    disjointSum_not_connected _ _ hdisj ⟨a, mem_singleton a⟩ ⟨b, mem_singleton b⟩⟩

/-- Non-vacuity witness for `Simple` with at least two ground elements. -/
theorem exists_simple (α : Type*) [Nontrivial α] :
    ∃ P : Polymatroid α, 2 ≤ P.E.ncard ∧ P.Simple := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let P := uniformOn {a, b} hfin 1 2
  refine ⟨P, by simp [P, ncard_pair hab], fun e ⟨he, hrk⟩ ↦ ?_, fun e f he hf hpar ↦ ?_⟩
  · rw [uniformOn_rk_of_subset hfin 1 2 (singleton_subset_iff.mpr he), ncard_singleton] at hrk
    omega
  · by_contra hne
    have hpair := hpar.rk_pair_eq
    rw [uniformOn_rk_of_subset hfin 1 2 (singleton_subset_iff.mpr he.1),
      uniformOn_rk_of_subset hfin 1 2 (pair_subset he.1 hf.1),
      ncard_singleton, ncard_pair hne] at hpair; omega

/-- Non-tautology witness for `Simple` on any nontrivial carrier. -/
theorem exists_not_simple (α : Type*) [Nontrivial α] :
    ∃ P : Polymatroid α, 2 ≤ P.E.ncard ∧ ¬ P.Simple := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨ha, hb, hra, hrb, hrab⟩ := uniformOn_pair_rks hab 1
  exact ⟨uniformOn {a, b} ((finite_singleton b).insert a) 1 1, by simp [ncard_pair hab],
    fun hS ↦ hab <| hS.eq_of_parallel_points ⟨ha, by omega⟩ ⟨hb, by omega⟩
      ⟨ha, hb, by omega, by omega, by omega⟩⟩

end Witnesses

end

end Polymatroid
