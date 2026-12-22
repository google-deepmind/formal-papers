module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Submodular Set Functions, Polymatroids, and Tight-Set Uncrossing

This module develops the combinatorial optimization foundations of submodular set functions,
polymatroid rank functions, matroid finite-subset rank functions, extended polymatroids,
polymatroids, base polyhedra, and tight-set uncrossing on finite ground sets:

* **Discrete marginal returns and diminishing returns**: `marginalReturn`, linearity, prefix
  telescoping (`sum_marginalReturn`), and `isSubmodular_iff_marginalReturn_antitone` over any
  partially ordered abelian group.
* **Contraction and polymatroid rank functions**: `contractSetFn`, `IsPolymatroidFn`, closure
  rules, disjoint subadditivity `submodular_union_le_add_of_disjoint`, singleton bound
  `submodular_le_sum_singleton`, and subadditivity `IsPolymatroidFn.union_le_add`.
* **Matroid finite-subset rank bridge**: for any `M : Matroid E` (requiring neither `[Finite E]`
  nor `[RankFinite M]`), `Matroid.finsetRk M S = (M.eRk (S : Set E)).toNat` coerces back to
  `M.eRk (S : Set E)` in `ℕ∞`, attains its maximum on independent subsets, characterizes finite
  independent sets, bases (`Matroid.IsBasis'`), and global bases (`Matroid.IsBase`), and yields
  polymatroid rank functions in `ℕ` and in any ordered semiring `K`.
* **Polyhedra, tight-set uncrossing, and separation witnesses**: `extendedPolymatroid`,
  `polymatroid`, `basePolyhedron`, convexity, monotone nonnegativity, tight-set uncrossing and
  modularity (`IsTightSet.uncross`, `IsTightSet.map_union_add_map_inter`), and explicit `Fin 2`
  separation witnesses across all three polyhedra.

## Main declarations

* `marginalReturn`, `sum_marginalReturn`, `isSubmodular_iff_marginalReturn_antitone`,
  `TauCeti.IsSubmodular.marginalReturn_le_of_subset`: marginal returns, prefix telescoping, and
  diminishing returns characterization.
* `contractSetFn`, `IsPolymatroidFn`, `submodular_union_le_add_of_disjoint`,
  `submodular_le_sum_singleton`, `IsPolymatroidFn.union_le_add`: set-function contraction,
  polymatroid rank functions, and subadditivity.
* `Matroid.finsetRk`, `Matroid.coe_finsetRk`, `Matroid.exists_indep_card_eq_finsetRk`,
  `Matroid.isGreatest_card_indep_finsetRk`, `Matroid.isBasis'_coe_finset_iff`,
  `Matroid.isBase_coe_finset_iff`, `Matroid.isPolymatroidFn_finsetRk`,
  `Matroid.isPolymatroidFn_cast_finsetRk`: finite-subset rank bridge from `Matroid E` to
  polymatroid rank functions.
* `extendedPolymatroid`, `polymatroid`, `basePolyhedron`, `convex_extendedPolymatroid`,
  `convex_polymatroid`, `convex_basePolyhedron`: polymatroid polyhedra and their convexity.
* `IsTightSet`, `IsTightSet.map_union_add_map_inter`, `IsTightSet.uncross`, `IsTightSet.union`,
  `IsTightSet.inter`, `isSublattice_setOf_isTightSet`: tight sets, modular equality, and uncrossing.
-/

@[expose] public section

/-! ### Discrete marginal returns and prefix telescoping -/

section MarginalReturnSub
variable {E K : Type*} [DecidableEq E] [Sub K]

/-- The discrete marginal return `f (insert e S) - f S` of adjoining an element `e` to a finite
subset `S`. -/
def marginalReturn (f : Finset E → K) (e : E) (S : Finset E) : K := f (insert e S) - f S

/-- Definitional formula for `marginalReturn`. -/
theorem marginalReturn_def (f : Finset E → K) (e : E) (S : Finset E) :
    marginalReturn f e S = f (insert e S) - f S := rfl

/-- At the empty set, the marginal return of `e` is `f {e} - f ∅`. -/
theorem marginalReturn_empty (f : Finset E → K) (e : E) : marginalReturn f e ∅ = f {e} - f ∅ := rfl
end MarginalReturnSub

section MarginalReturnGroup
variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- When `f ∅ = 0`, the marginal return of `e` at `∅` equals the singleton value `f {e}`. -/
theorem marginalReturn_empty_of_map_empty {f : Finset E → K} (hf : f ∅ = 0) (e : E) :
    marginalReturn f e ∅ = f {e} := by rw [marginalReturn_empty, hf, sub_zero]

/-- If `e ∈ S`, then the marginal return of adjoining `e` to `S` is `0`. -/
@[simp, grind =] theorem marginalReturn_of_mem (f : Finset E → K) {e : E} {S : Finset E}
    (he : e ∈ S) : marginalReturn f e S = 0 := by
  rw [marginalReturn_def, Finset.insert_eq_of_mem he, sub_self]

/-- Adding the marginal return of `e` at `S` to `f S` recovers `f (insert e S)`. -/
theorem add_marginalReturn (f : Finset E → K) (e : E) (S : Finset E) :
    f S + marginalReturn f e S = f (insert e S) := add_sub_cancel _ _

/-- Adding `f S` on the right of `marginalReturn f e S` recovers `f (insert e S)`. -/
theorem marginalReturn_add_self (f : Finset E → K) (e : E) (S : Finset E) :
    marginalReturn f e S + f S = f (insert e S) := sub_add_cancel _ _

/-- Marginal returns distribute over pointwise addition of set functions. -/
@[simp] theorem marginalReturn_add (f g : Finset E → K) (e : E) (S : Finset E) :
    marginalReturn (fun T ↦ f T + g T) e S = marginalReturn f e S + marginalReturn g e S :=
  add_sub_add_comm _ _ _ _

/-- Marginal returns commute with pointwise negation of a set function. -/
@[simp] theorem marginalReturn_neg (f : Finset E → K) (e : E) (S : Finset E) :
    marginalReturn (fun T ↦ -f T) e S = -marginalReturn f e S := by
  rw [marginalReturn_def, marginalReturn_def]; abel

/-- Marginal returns distribute over pointwise subtraction of set functions. -/
@[simp] theorem marginalReturn_sub (f g : Finset E → K) (e : E) (S : Finset E) :
    marginalReturn (fun T ↦ f T - g T) e S = marginalReturn f e S - marginalReturn g e S :=
  sub_sub_sub_comm _ _ _ _

/-- Marginal returns commute with pointwise scalar multiplication of a set function. -/
@[simp] theorem marginalReturn_smul {R : Type*} [DistribSMul R K] (c : R) (f : Finset E → K)
    (e : E) (S : Finset E) :
    marginalReturn (fun T ↦ c • f T) e S = c • marginalReturn f e S :=
  (smul_sub c (f (insert e S)) (f S)).symm

/-- Every constant set function has identically zero marginal returns. -/
@[simp] theorem marginalReturn_const (c : K) (e : E) (S : Finset E) :
    marginalReturn (fun _ : Finset E ↦ c) e S = 0 := sub_self c

/-- For an additive modular set function `T ↦ ∑ x ∈ T, w x`, the marginal return of `e ∉ S` is
`w e`. -/
@[simp] theorem marginalReturn_finsetSum_of_notMem (w : E → K) {e : E} {S : Finset E}
    (he : e ∉ S) : marginalReturn (fun T ↦ ∑ x ∈ T, w x) e S = w e := by
  rw [marginalReturn_def, Finset.sum_insert he, add_sub_cancel_right]

/-- Prefix telescoping of marginal returns along the first `k` terms of `σ : ℕ → E` starting from
an arbitrary initial finite set `S`. -/
theorem sum_marginalReturn_range_union (f : Finset E → K) (σ : ℕ → E) (S : Finset E) (k : ℕ) :
    ∑ i ∈ Finset.range k, marginalReturn f (σ i) (S ∪ (Finset.range i).image σ) =
      f (S ∪ (Finset.range k).image σ) - f S := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : insert (σ k) (S ∪ (Finset.range k).image σ) =
        S ∪ (Finset.range (k + 1)).image σ := by
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    rw [Finset.sum_range_succ, ih, marginalReturn_def, hstep, add_comm, sub_add_sub_cancel]

/-- Prefix telescoping of marginal returns along `Finset.range k` starting from `∅`. -/
theorem sum_marginalReturn_range (f : Finset E → K) (σ : ℕ → E) (k : ℕ) :
    ∑ i ∈ Finset.range k, marginalReturn f (σ i) ((Finset.range i).image σ) =
      f ((Finset.range k).image σ) - f ∅ := by simpa using sum_marginalReturn_range_union f σ ∅ k

private lemma image_Iio_fin_eq_image_range {n : ℕ} (σ : Fin n → E) (e₀ : E) (i : Fin n) :
    (Finset.Iio i).image σ =
      (Finset.range i.val).image (fun m ↦ if hm : m < n then σ ⟨m, hm⟩ else e₀) := by
  rw [← Nat.Iio_eq_range, ← Fin.finsetImage_val_Iio, Finset.image_image]
  exact Finset.image_congr fun j _ ↦ by simp

/-- Prefix telescoping of marginal returns over `Finset.Iio i` for a tuple `σ : Fin n → E`. -/
theorem sum_marginalReturn_Iio {n : ℕ} (f : Finset E → K) (σ : Fin n → E) (i : Fin n) :
    ∑ j ∈ Finset.Iio i, marginalReturn f (σ j) ((Finset.Iio j).image σ) =
      f ((Finset.Iio i).image σ) - f ∅ := by
  let σ' : ℕ → E := fun m ↦ if hm : m < n then σ ⟨m, hm⟩ else σ i
  have hbij : ∑ j ∈ Finset.Iio i, marginalReturn f (σ j) ((Finset.Iio j).image σ) =
      ∑ m ∈ Finset.range i.val, marginalReturn f (σ' m) ((Finset.range m).image σ') := by
    rw [← Nat.Iio_eq_range, ← Fin.finsetImage_val_Iio,
      Finset.sum_image Fin.val_injective.injOn]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [σ', j.isLt, image_Iio_fin_eq_image_range σ (σ i) j]
  rw [hbij, sum_marginalReturn_range, image_Iio_fin_eq_image_range σ (σ i) i]

/-- Prefix telescoping of marginal returns over `Finset.Iic i` for a tuple `σ : Fin n → E`. -/
theorem sum_marginalReturn_Iic {n : ℕ} (f : Finset E → K) (σ : Fin n → E) (i : Fin n) :
    ∑ j ∈ Finset.Iic i, marginalReturn f (σ j) ((Finset.Iio j).image σ) =
      f ((Finset.Iic i).image σ) - f ∅ := by
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons, Finset.cons_eq_insert,
    sum_marginalReturn_Iio, Finset.image_insert, marginalReturn_def, sub_add_sub_cancel]

/-- Prefix telescoping of marginal returns across all indices of `σ : Fin n → E`. -/
theorem sum_marginalReturn {n : ℕ} (f : Finset E → K) (σ : Fin n → E) :
    ∑ i : Fin n, marginalReturn f (σ i) ((Finset.Iio i).image σ) =
      f (Finset.univ.image σ) - f ∅ := by
  cases n with
  | zero => simp
  | succ m => rw [← Finset.Iic_top, sum_marginalReturn_Iic]

/-- Prefix telescoping of marginal returns along an equivalence `σ : Fin n ≃ E` on `[Fintype E]`. -/
theorem sum_marginalReturn_equiv [Fintype E] {n : ℕ} (f : Finset E → K) (σ : Fin n ≃ E) :
    ∑ i : Fin n, marginalReturn f (σ i) ((Finset.Iio i).image σ) = f Finset.univ - f ∅ := by
  rw [sum_marginalReturn, Finset.image_univ_of_surjective σ.surjective]
end MarginalReturnGroup

section MarginalReturnOrder
variable {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]

/-- Every monotone set function has nonnegative marginal returns everywhere. -/
theorem Monotone.marginalReturn_nonneg {f : Finset E → K} (hf : Monotone f) (e : E)
    (S : Finset E) : 0 ≤ marginalReturn f e S :=
  sub_nonneg.mpr (hf (Finset.subset_insert e S))

/-- A set function into an ordered abelian group is monotone if and only if all of its marginal
returns at non-member elements are nonnegative. -/
theorem monotone_iff_marginalReturn_nonneg {f : Finset E → K} :
    Monotone f ↔ ∀ (S : Finset E) (e : E), e ∉ S → 0 ≤ marginalReturn f e S := by
  refine ⟨fun hf S e _ ↦ hf.marginalReturn_nonneg e S, fun h S T hST ↦ ?_⟩
  have hdiff : ∀ D : Finset E, Disjoint S D → f S ≤ f (S ∪ D) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D' heD ih =>
      intro hdisj; rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert]
      exact (ih hdisj.2).trans (sub_nonneg.mp (h (S ∪ D') e (by simp [hdisj.1, heD])))
  simpa only [Finset.union_sdiff_of_subset hST] using hdiff (T \ S) Finset.disjoint_sdiff
end MarginalReturnOrder

/-! ### Diminishing marginal returns characterization of submodularity -/

namespace TauCeti.IsSubmodular

/-- **Diminishing marginal returns**: for a submodular function `f : Finset E → K`, `S ⊆ T`, and
`e ∉ T`, adding `e` to `T` yields at most the marginal return of adding `e` to `S`. -/
theorem marginalReturn_le_of_subset {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f) {S T : Finset E}
    (hST : S ⊆ T) {e : E} (he : e ∉ T) :
    marginalReturn f e T ≤ marginalReturn f e S := by
  have hsub := hf.apply (insert e S) T
  rw [Finset.insert_union, Finset.union_eq_right.mpr hST, Finset.insert_inter_of_notMem he,
    Finset.inter_eq_left.mpr hST] at hsub
  calc
    marginalReturn f e T = (f (insert e T) + f S) - (f T + f S) := by rw [marginalReturn_def]; abel
    _ ≤ (f (insert e S) + f T) - (f T + f S) := sub_le_sub_right hsub _
    _ = marginalReturn f e S := by rw [marginalReturn_def]; abel

/-- Nonnegative scalar multiplication preserves submodularity on any lattice. -/
theorem smul {K L R : Type*} [Lattice L] [Zero R] [Preorder R] [AddCommMonoid K] [Preorder K]
    [DistribSMul R K] [PosSMulMono R K] {f : L → K} (hf : TauCeti.IsSubmodular f) {c : R}
    (hc : 0 ≤ c) : TauCeti.IsSubmodular (fun a ↦ c • f a) := by
  rw [TauCeti.isSubmodular_def]; intro a b; rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf.apply a b) hc

end TauCeti.IsSubmodular

/-- **Diminishing Marginal Returns Characterization**: over any partially ordered abelian group,
a set function `f : Finset E → K` is submodular if and only if its marginal returns are antitone
with respect to set inclusion outside the larger set (`S ⊆ T` and `e ∉ T`). -/
theorem isSubmodular_iff_marginalReturn_antitone {E K : Type*} [DecidableEq E] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {f : Finset E → K} :
    TauCeti.IsSubmodular f ↔
      ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
        marginalReturn f e T ≤ marginalReturn f e S := by
  refine ⟨fun hf S T hST e he ↦ hf.marginalReturn_le_of_subset hST he, fun h ↦ ?_⟩
  rw [TauCeti.isSubmodular_def]; intro A B
  have haux : ∀ D : Finset E, Disjoint A D →
      f (A ∪ D) - f A ≤ f ((A ∩ B) ∪ D) - f (A ∩ B) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D' heD ih =>
      intro hdisj; rw [Finset.disjoint_insert_right] at hdisj
      have hsub : (A ∩ B) ∪ D' ⊆ A ∪ D' :=
        Finset.union_subset_union Finset.inter_subset_left (Finset.Subset.refl D')
      have heAD : e ∉ A ∪ D' := by simp [hdisj.1, heD]
      have hsum := add_le_add (h hsub heAD) (ih hdisj.2)
      simpa only [marginalReturn_def, sub_add_sub_cancel, Finset.union_insert] using hsum
  have hBA := haux (B \ A) Finset.disjoint_sdiff
  have h2 : (A ∩ B) ∪ (B \ A) = B := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [Finset.union_sdiff_self_eq_union, h2] at hBA
  calc
    f (A ⊔ B) + f (A ⊓ B) = (f (A ⊔ B) - f A) + (f A + f (A ⊓ B)) := by abel
    _ ≤ (f B - f (A ⊓ B)) + (f A + f (A ⊓ B)) := add_le_add hBA le_rfl
    _ = f A + f B := by abel

/-! ### Contraction of set functions and polymatroid rank functions -/

section Contraction
variable {E K : Type*} [DecidableEq E]

/-- Contraction `(f / T)(S) = f (S ∪ T) - f T` of a set function `f` by a finite set `T`. -/
def contractSetFn [Sub K] (f : Finset E → K) (T S : Finset E) : K := f (S ∪ T) - f T

/-- Definitional formula for `contractSetFn`. -/
theorem contractSetFn_def [Sub K] (f : Finset E → K) (T S : Finset E) :
    contractSetFn f T S = f (S ∪ T) - f T := rfl

/-- Contracting `f` by the empty set shifts values by `- f ∅`. -/
@[simp, grind =] theorem contractSetFn_empty_left [Sub K] (f : Finset E → K) (S : Finset E) :
    contractSetFn f ∅ S = f S - f ∅ := by rw [contractSetFn_def, Finset.union_empty]

/-- Any contracted set function `contractSetFn f T` vanishes on the empty set. -/
@[simp, grind =] theorem contractSetFn_empty_right [AddCommGroup K] (f : Finset E → K)
    (T : Finset E) : contractSetFn f T ∅ = 0 := by
  rw [contractSetFn_def, Finset.empty_union, sub_self]

/-- Evaluating `contractSetFn f T` at `T` itself yields `0`. -/
@[simp, grind =] theorem contractSetFn_self [AddCommGroup K] (f : Finset E → K) (T : Finset E) :
    contractSetFn f T T = 0 := by rw [contractSetFn_def, Finset.union_self, sub_self]

/-- Contracting by `T` vanishes on every subset `S ⊆ T`. -/
theorem contractSetFn_of_subset [AddCommGroup K] (f : Finset E → K) {T S : Finset E}
    (hST : S ⊆ T) : contractSetFn f T S = 0 := by
  rw [contractSetFn_def, Finset.union_eq_right.mpr hST, sub_self]

/-- The marginal return of `contractSetFn f T` at `S` equals the marginal return of `f` at
`S ∪ T`. -/
@[simp, grind =] theorem marginalReturn_contractSetFn [AddCommGroup K] (f : Finset E → K)
    (T : Finset E) (e : E) (S : Finset E) :
    marginalReturn (contractSetFn f T) e S = marginalReturn f e (S ∪ T) := by
  simp only [marginalReturn_def, contractSetFn_def, Finset.insert_union, sub_sub_sub_cancel_right]

/-- Successive contractions by `T` and then `U` agree with contraction by `U ∪ T`. -/
@[simp, grind =] theorem contractSetFn_contractSetFn [AddCommGroup K] (f : Finset E → K)
    (T U S : Finset E) :
    contractSetFn (contractSetFn f T) U S = contractSetFn f (U ∪ T) S := by
  simp only [contractSetFn_def, Finset.union_assoc, sub_sub_sub_cancel_right]

/-- Contraction preserves monotonicity of a set function. -/
theorem Monotone.contractSetFn [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : Monotone f) (T : Finset E) : Monotone (_root_.contractSetFn f T) :=
  fun _ _ hAB ↦ sub_le_sub_right (hf (Finset.union_subset_union_left hAB)) (f T)

/-- Contraction preserves submodularity of a set function. -/
theorem TauCeti.IsSubmodular.contractSetFn [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (T : Finset E) :
    TauCeti.IsSubmodular (_root_.contractSetFn f T) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  have h := sub_le_sub_right (hf.apply (A ∪ T) (B ∪ T)) (f T + f T)
  rw [← Finset.union_union_distrib_right A B T, ← Finset.inter_union_distrib_right A B T] at h
  calc
    _root_.contractSetFn f T (A ⊔ B) + _root_.contractSetFn f T (A ⊓ B) =
        (f ((A ⊔ B) ∪ T) + f ((A ⊓ B) ∪ T)) - (f T + f T) := by
      rw [contractSetFn_def, contractSetFn_def]; abel
    _ ≤ (f (A ∪ T) + f (B ∪ T)) - (f T + f T) := h
    _ = _root_.contractSetFn f T A + _root_.contractSetFn f T B := by
      rw [contractSetFn_def, contractSetFn_def]; abel
end Contraction

section PolymatroidFn
variable {E K : Type*} [DecidableEq E]

/-- A set function `f : Finset E → K` is a *polymatroid rank function* (normalized monotone
submodular function) if `f ∅ = 0`, `f` is monotone, and `f` is submodular. -/
def IsPolymatroidFn [Zero K] [Add K] [Preorder K] (f : Finset E → K) : Prop :=
  f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f

/-- Definitional equality for `IsPolymatroidFn`. -/
theorem isPolymatroidFn_def [Zero K] [Add K] [Preorder K] (f : Finset E → K) :
    IsPolymatroidFn f = (f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f) := rfl

/-- Characterization of `IsPolymatroidFn` as normalization, monotonicity, and submodularity. -/
@[simp, grind =] theorem isPolymatroidFn_iff [Zero K] [Add K] [Preorder K] {f : Finset E → K} :
    IsPolymatroidFn f ↔ f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f := Iff.rfl

/-- Summing nonnegative element weights over finite subsets defines a polymatroid rank function. -/
theorem isPolymatroidFn_finsetSum [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {w : E → K} (hw : ∀ e, 0 ≤ w e) : IsPolymatroidFn (fun S : Finset E ↦ ∑ e ∈ S, w e) :=
  ⟨Finset.sum_empty, fun _ _ hST ↦ Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ ↦ hw e,
    TauCeti.isSubmodular_finsetSum w⟩

/-- Any submodular set function with `f ∅ = 0` is subadditive across disjoint finite subsets
(without assuming monotonicity). -/
theorem submodular_union_le_add_of_disjoint [AddCommMonoid K] [Preorder K]
    {f : Finset E → K} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {S T : Finset E}
    (hST : Disjoint S T) : f (S ∪ T) ≤ f S + f T := by
  have hsub := hf.apply S T
  rwa [Finset.disjoint_iff_inter_eq_empty.mp hST, h0, add_zero] at hsub

/-- Any submodular set function with `f ∅ = 0` is bounded above by the sum of its singleton
values. -/
theorem submodular_le_sum_singleton [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (S : Finset E) :
    f S ≤ ∑ e ∈ S, f {e} := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert e S' he ih =>
    rw [Finset.sum_insert he, ← Finset.singleton_union]
    exact (submodular_union_le_add_of_disjoint h0 hf (Finset.disjoint_singleton_left.mpr he)).trans
      (add_le_add le_rfl ih)

namespace IsPolymatroidFn

/-- A polymatroid rank function vanishes on the empty set. -/
theorem map_empty [Zero K] [Add K] [Preorder K] {f : Finset E → K} (hf : IsPolymatroidFn f) :
    f ∅ = 0 := hf.1

/-- A polymatroid rank function is monotone with respect to subset inclusion. -/
theorem monotone [Zero K] [Add K] [Preorder K] {f : Finset E → K} (hf : IsPolymatroidFn f) :
    Monotone f := hf.2.1

/-- A polymatroid rank function is submodular. -/
theorem submodular [Zero K] [Add K] [Preorder K] {f : Finset E → K} (hf : IsPolymatroidFn f) :
    TauCeti.IsSubmodular f := hf.2.2

/-- Every polymatroid rank function takes nonnegative values on all finite subsets. -/
theorem nonneg [Zero K] [Add K] [Preorder K] {f : Finset E → K} (hf : IsPolymatroidFn f)
    (S : Finset E) : 0 ≤ f S := hf.map_empty ▸ hf.monotone (Finset.empty_subset S)

/-- Pointwise sums of polymatroid rank functions are polymatroid rank functions. -/
theorem add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] {f g : Finset E → K}
    (hf : IsPolymatroidFn f) (hg : IsPolymatroidFn g) : IsPolymatroidFn (fun S ↦ f S + g S) :=
  ⟨by simp [hf.map_empty, hg.map_empty], hf.monotone.add hg.monotone,
    hf.submodular.add hg.submodular⟩

/-- Nonnegative scalar multiples of polymatroid rank functions are polymatroid rank functions. -/
theorem smul {R : Type*} [Zero R] [Preorder R] [AddCommMonoid K] [Preorder K] [DistribSMul R K]
    [PosSMulMono R K] {f : Finset E → K} (hf : IsPolymatroidFn f) {c : R} (hc : 0 ≤ c) :
    IsPolymatroidFn (fun S ↦ c • f S) :=
  ⟨by simp [hf.map_empty], fun _ _ hAB ↦ smul_le_smul_of_nonneg_left (hf.monotone hAB) hc,
    hf.submodular.smul hc⟩

/-- Contracting a polymatroid rank function by any finite set `T` yields a polymatroid rank
function. -/
theorem contractSetFn [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K}
    (hf : IsPolymatroidFn f) (T : Finset E) : IsPolymatroidFn (_root_.contractSetFn f T) :=
  ⟨contractSetFn_empty_right f T, hf.monotone.contractSetFn T, hf.submodular.contractSetFn T⟩

/-- Every polymatroid rank function is bounded above by the sum of its singleton values. -/
theorem le_sum_singleton [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : IsPolymatroidFn f) (S : Finset E) : f S ≤ ∑ e ∈ S, f {e} :=
  submodular_le_sum_singleton hf.map_empty hf.submodular S

/-- Every polymatroid rank function is subadditive: `f (S ∪ T) ≤ f S + f T`. -/
theorem union_le_add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K}
    (hf : IsPolymatroidFn f) (S T : Finset E) : f (S ∪ T) ≤ f S + f T :=
  (add_zero (f (S ∪ T))).symm.trans_le
    ((add_le_add le_rfl (hf.nonneg (S ∩ T))).trans (hf.submodular.apply S T))

/-- Every polymatroid rank function into an ordered abelian group has nonnegative marginal
returns. -/
theorem marginalReturn_nonneg [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : IsPolymatroidFn f) (e : E) (S : Finset E) :
    0 ≤ marginalReturn f e S := hf.monotone.marginalReturn_nonneg e S

/-- For a polymatroid rank function, marginal returns are antitone for *all* elements `e`. -/
theorem marginalReturn_le_of_subset [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : IsPolymatroidFn f) {S T : Finset E} (hST : S ⊆ T) (e : E) :
    marginalReturn f e T ≤ marginalReturn f e S := by
  by_cases he : e ∈ T
  · exact (marginalReturn_of_mem f he).trans_le (hf.marginalReturn_nonneg e S)
  · exact hf.submodular.marginalReturn_le_of_subset hST he

end IsPolymatroidFn
end PolymatroidFn

/-! ### Matroid finite-subset rank bridge -/

namespace Matroid
variable {E K : Type*}

/-- The natural-number-valued rank `(M.eRk (S : Set E)).toNat` of a finite subset `S : Finset E` in
an arbitrary matroid `M : Matroid E` (requiring neither `[Finite E]` nor `[RankFinite M]`). -/
noncomputable def finsetRk (M : Matroid E) (S : Finset E) : ℕ := M.rk (S : Set E)

/-- Definitional formula for `Matroid.finsetRk`. -/
theorem finsetRk_def (M : Matroid E) (S : Finset E) :
    M.finsetRk S = (M.eRk (S : Set E)).toNat := rfl

/-- Because `(S : Set E)` is finite, its `ℕ∞`-valued matroid rank is never `⊤`. -/
theorem eRk_coe_finset_ne_top (M : Matroid E) (S : Finset E) : M.eRk (S : Set E) ≠ ⊤ :=
  (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne

/-- Coercing `M.finsetRk S` to `ℕ∞` recovers the extended matroid rank `M.eRk (S : Set E)`. -/
@[simp, norm_cast, grind =] theorem coe_finsetRk (M : Matroid E) (S : Finset E) :
    (M.finsetRk S : ℕ∞) = M.eRk (S : Set E) :=
  cast_rk_eq (M.isRkFinite_of_finite S.finite_toSet)

/-- The finite-subset rank of the empty set is `0`. -/
@[simp, grind =] theorem finsetRk_empty (M : Matroid E) : M.finsetRk ∅ = 0 := by
  simp [finsetRk]

/-- The finite-subset rank of `S` is at most `S.card`. -/
theorem finsetRk_le_card (M : Matroid E) (S : Finset E) : M.finsetRk S ≤ S.card :=
  (rk_le_ncard S.finite_toSet).trans_eq (Set.ncard_coe_finset S)

/-- Every singleton finite subset `{e}` has matroid rank at most `1`. -/
@[simp] theorem finsetRk_singleton_le (M : Matroid E) (e : E) : M.finsetRk {e} ≤ 1 := by
  simpa using M.finsetRk_le_card {e}

/-- `Matroid.finsetRk` is monotone with respect to subset inclusion. -/
theorem finsetRk_mono (M : Matroid E) : Monotone M.finsetRk := fun _ T hST ↦
  rk_mono_of_isRkFinite (M.isRkFinite_of_finite T.finite_toSet) (Finset.coe_subset.mpr hST)

/-- Submodular inequality for `Matroid.finsetRk` on finite subsets. -/
theorem finsetRk_submod [DecidableEq E] (M : Matroid E) (S T : Finset E) :
    M.finsetRk (S ∪ T) + M.finsetRk (S ∩ T) ≤ M.finsetRk S + M.finsetRk T := by
  simpa only [finsetRk, Finset.coe_union, Finset.coe_inter, add_comm] using
    rk_inter_add_rk_union_le (M.isRkFinite_of_finite S.finite_toSet)
      (M.isRkFinite_of_finite T.finite_toSet)

/-- Subadditivity of `Matroid.finsetRk` across finite unions. -/
theorem finsetRk_union_le [DecidableEq E] (M : Matroid E) (S T : Finset E) :
    M.finsetRk (S ∪ T) ≤ M.finsetRk S + M.finsetRk T :=
  le_self_add.trans (M.finsetRk_submod S T)

/-- A finite subset `S : Finset E` is independent in `M` if and only if `M.finsetRk S = S.card`. -/
theorem indep_coe_finset_iff_finsetRk_eq_card (M : Matroid E) (S : Finset E) :
    M.Indep (S : Set E) ↔ M.finsetRk S = S.card := by
  rw [indep_iff_eRk_eq_encard_of_finite S.finite_toSet, ← M.coe_finsetRk,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]

/-- If `(S : Set E)` is independent in `M`, its finite-subset rank equals `S.card`. -/
theorem Indep.finsetRk_eq_card {M : Matroid E} {S : Finset E} (hS : M.Indep (S : Set E)) :
    M.finsetRk S = S.card :=
  hS.rk_eq_ncard.trans (Set.ncard_coe_finset S)

/-- Any independent finite subset `I ⊆ S` has cardinality at most `M.finsetRk S`. -/
theorem Indep.card_le_finsetRk_of_subset {M : Matroid E} {I S : Finset E}
    (hI : M.Indep (I : Set E)) (hIS : I ⊆ S) : I.card ≤ M.finsetRk S :=
  hI.finsetRk_eq_card.symm.trans_le (M.finsetRk_mono hIS)

/-- `B : Finset E` is a maximal independent subset (`Matroid.IsBasis'`) of `U : Finset E` in `M` if
and only if `B ⊆ U`, `M.Indep B`, and `B.card = M.finsetRk U`. -/
theorem isBasis'_coe_finset_iff (M : Matroid E) {B U : Finset E} :
    M.IsBasis' (B : Set E) (U : Set E) ↔ B ⊆ U ∧ M.Indep (B : Set E) ∧ B.card = M.finsetRk U := by
  rw [isBasis'_iff_indep_encard_eq_of_finite B.finite_toSet, Finset.coe_subset,
    ← M.coe_finsetRk U, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]

/-- When `(U : Set E) ⊆ M.E`, `B : Finset E` is an `M`-basis of `U` if and only if `B ⊆ U`,
`M.Indep B`, and `B.card = M.finsetRk U`. -/
theorem isBasis_coe_finset_iff (M : Matroid E) {B U : Finset E} (hU : (U : Set E) ⊆ M.E) :
    M.IsBasis (B : Set E) (U : Set E) ↔ B ⊆ U ∧ M.Indep (B : Set E) ∧ B.card = M.finsetRk U := by
  rw [← isBasis'_iff_isBasis hU, isBasis'_coe_finset_iff]

/-- Every finite `Matroid.IsBasis'` of `U : Finset E` has cardinality `M.finsetRk U`. -/
theorem IsBasis'.finsetRk_eq_card {M : Matroid E} {B U : Finset E}
    (hB : M.IsBasis' (B : Set E) (U : Set E)) : M.finsetRk U = B.card :=
  hB.rk_eq_ncard.trans (Set.ncard_coe_finset B)

/-- Every finite subset `S : Finset E` contains an independent subset `I ⊆ S` attaining
`I.card = M.finsetRk S`. -/
theorem exists_indep_card_eq_finsetRk (M : Matroid E) (S : Finset E) :
    ∃ I ⊆ S, M.Indep (I : Set E) ∧ I.card = M.finsetRk S := by
  obtain ⟨B, hB⟩ := M.exists_isBasis' (S : Set E)
  have hfin : B.Finite := S.finite_toSet.subset hB.subset
  exact ⟨hfin.toFinset, M.isBasis'_coe_finset_iff.mp (by rwa [hfin.coe_toFinset])⟩

/-- `M.finsetRk S` is the greatest cardinality among all independent subsets `I ⊆ S`. -/
theorem isGreatest_card_indep_finsetRk (M : Matroid E) (S : Finset E) :
    IsGreatest {k : ℕ | ∃ I ⊆ S, M.Indep (I : Set E) ∧ I.card = k} (M.finsetRk S) :=
  ⟨M.exists_indep_card_eq_finsetRk S,
    fun _ ⟨_, hIS, hI, hk⟩ ↦ hk ▸ hI.card_le_finsetRk_of_subset hIS⟩

/-- A subset `B : Set E` is a basis (`IsBasis'`) of `Set.univ` in `M` iff it is a base of `M`. -/
@[simp] theorem isBasis'_univ_iff_isBase (M : Matroid E) {B : Set E} :
    M.IsBasis' B Set.univ ↔ M.IsBase B := by
  simp [isBasis'_iff_isBasis_inter_ground, isBasis_ground_iff]

/-- On `[Fintype E]`, `B : Finset E` is a base of `M` if and only if `M.Indep B` and
`B.card = M.finsetRk Finset.univ`. -/
theorem isBase_coe_finset_iff [Fintype E] (M : Matroid E) {B : Finset E} :
    M.IsBase (B : Set E) ↔ M.Indep (B : Set E) ∧ B.card = M.finsetRk Finset.univ := by
  rw [← M.isBasis'_univ_iff_isBase, ← Finset.coe_univ, M.isBasis'_coe_finset_iff]; simp

/-- Every base `B : Finset E` of `M` on `[Fintype E]` has cardinality `M.finsetRk Finset.univ`. -/
theorem IsBase.card_eq_finsetRk_univ [Fintype E] {M : Matroid E} {B : Finset E}
    (hB : M.IsBase (B : Set E)) : B.card = M.finsetRk Finset.univ :=
  (M.isBase_coe_finset_iff.mp hB).2

/-- Inserting a single element increases `Matroid.finsetRk` by at most `1`. -/
theorem finsetRk_insert_le [DecidableEq E] (M : Matroid E) (e : E) (S : Finset E) :
    M.finsetRk (insert e S) ≤ M.finsetRk S + 1 := by
  simpa only [finsetRk, Finset.coe_insert] using
    rk_insert_le (M.isRkFinite_of_finite S.finite_toSet) e

/-- If `S ⊆ T` and adjoining any single element of `T \ S` does not increase `M.finsetRk S`, then
`M.finsetRk S = M.finsetRk T`. -/
theorem finsetRk_eq_of_forall_insert_le [DecidableEq E] {M : Matroid E} {S T : Finset E}
    (hST : S ⊆ T) (h : ∀ e ∈ T \ S, M.finsetRk (insert e S) ≤ M.finsetRk S) :
    M.finsetRk S = M.finsetRk T := by
  rw [← Nat.cast_inj (R := ℕ∞), M.coe_finsetRk, M.coe_finsetRk]
  refine eRk_eq_of_eRk_insert_le_forall (Finset.coe_subset.mpr hST) fun e he ↦ ?_
  simpa using (Nat.cast_le (α := ℕ∞)).mpr (h e (by simpa using he))

/-- `Matroid.finsetRk` is submodular on `Finset E`. -/
theorem isSubmodular_finsetRk [DecidableEq E] (M : Matroid E) :
    TauCeti.IsSubmodular M.finsetRk :=
  M.isSubmodular_finset_rk

/-- `Matroid.finsetRk` is a `ℕ`-valued polymatroid rank function for every matroid `M`. -/
theorem isPolymatroidFn_finsetRk [DecidableEq E] (M : Matroid E) : IsPolymatroidFn M.finsetRk :=
  ⟨M.finsetRk_empty, M.finsetRk_mono, M.isSubmodular_finsetRk⟩

/-- Casting `Matroid.finsetRk` into any ordered semiring `K` yields a submodular function. -/
theorem isSubmodular_cast_finsetRk [DecidableEq E] [Semiring K] [PartialOrder K]
    [IsOrderedRing K] (M : Matroid E) : TauCeti.IsSubmodular (fun S ↦ (M.finsetRk S : K)) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ by
    simpa only [Nat.cast_add] using Nat.mono_cast (α := K) (M.finsetRk_submod S T)

/-- Casting `Matroid.finsetRk` into any ordered semiring `K` yields a polymatroid rank function. -/
theorem isPolymatroidFn_cast_finsetRk [DecidableEq E] [Semiring K] [PartialOrder K]
    [IsOrderedRing K] (M : Matroid E) : IsPolymatroidFn (fun S ↦ (M.finsetRk S : K)) :=
  ⟨by simp, fun _ _ hST ↦ Nat.mono_cast (α := K) (M.finsetRk_mono hST),
    M.isSubmodular_cast_finsetRk⟩
end Matroid

/-! ### Extended polymatroids, polymatroids, base polyhedra, and tight-set uncrossing -/

section PolyhedraDefs
variable {E K : Type*} [AddCommMonoid K] [LE K]

/-- The *extended polymatroid* `EP(f) = {x : E → K | ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S}`
associated with a set function `f : Finset E → K`. -/
def extendedPolymatroid (f : Finset E → K) : Set (E → K) :=
  {x | ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S}

/-- Definitional equality for `extendedPolymatroid`. -/
theorem extendedPolymatroid_def (f : Finset E → K) :
    extendedPolymatroid f = {x | ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S} := rfl

/-- Membership characterization for `extendedPolymatroid f`. -/
@[simp, grind =] theorem mem_extendedPolymatroid_iff {f : Finset E → K} {x : E → K} :
    x ∈ extendedPolymatroid f ↔ ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S := Iff.rfl

/-- Every coordinate `x e` of a point `x ∈ extendedPolymatroid f` is bounded above by `f {e}`. -/
theorem apply_le_singleton_of_mem_extendedPolymatroid {f : Finset E → K} {x : E → K}
    (hx : x ∈ extendedPolymatroid f) (e : E) : x e ≤ f {e} := by simpa using hx {e}

/-- The zero vector belongs to `extendedPolymatroid f` if and only if `f` is nonnegative. -/
theorem zero_mem_extendedPolymatroid_iff {f : Finset E → K} :
    0 ∈ extendedPolymatroid f ↔ ∀ S : Finset E, 0 ≤ f S := by simp

/-- The *polymatroid* `P(f) = {x : E → K | (∀ e, 0 ≤ x e) ∧ x ∈ extendedPolymatroid f}` associated
with a set function `f : Finset E → K`. -/
def polymatroid (f : Finset E → K) : Set (E → K) :=
  {x | (∀ e, 0 ≤ x e) ∧ x ∈ extendedPolymatroid f}

/-- Definitional equality for `polymatroid`. -/
theorem polymatroid_def (f : Finset E → K) :
    polymatroid f = {x | (∀ e, 0 ≤ x e) ∧ x ∈ extendedPolymatroid f} := rfl

/-- Membership characterization for `polymatroid f`. -/
@[simp, grind =] theorem mem_polymatroid_iff {f : Finset E → K} {x : E → K} :
    x ∈ polymatroid f ↔ (∀ e, 0 ≤ x e) ∧ x ∈ extendedPolymatroid f := Iff.rfl

/-- Every point of `polymatroid f` belongs to `extendedPolymatroid f`. -/
theorem polymatroid_subset_extendedPolymatroid (f : Finset E → K) :
    polymatroid f ⊆ extendedPolymatroid f := fun _ hx ↦ hx.2

/-- The *base polyhedron* `B(f) = {x ∈ extendedPolymatroid f | ∑ e : E, x e = f Finset.univ}`
associated with a set function `f` on a finite ground set `E`. -/
def basePolyhedron [Fintype E] (f : Finset E → K) : Set (E → K) :=
  {x | x ∈ extendedPolymatroid f ∧ ∑ e : E, x e = f Finset.univ}

/-- Definitional equality for `basePolyhedron`. -/
theorem basePolyhedron_def [Fintype E] (f : Finset E → K) :
    basePolyhedron f = {x | x ∈ extendedPolymatroid f ∧ ∑ e : E, x e = f Finset.univ} := rfl

/-- Membership characterization for `basePolyhedron f`. -/
@[simp, grind =] theorem mem_basePolyhedron_iff [Fintype E] {f : Finset E → K} {x : E → K} :
    x ∈ basePolyhedron f ↔ x ∈ extendedPolymatroid f ∧ ∑ e : E, x e = f Finset.univ := Iff.rfl

/-- Every point of `basePolyhedron f` belongs to `extendedPolymatroid f`. -/
theorem basePolyhedron_subset_extendedPolymatroid [Fintype E] (f : Finset E → K) :
    basePolyhedron f ⊆ extendedPolymatroid f := fun _ hx ↦ hx.1
end PolyhedraDefs

section PolyhedraOrder
variable {E K : Type*} [AddCommMonoid K] [Preorder K]

/-- Extended polymatroids are downward-closed under coordinatewise inequality `x ≤ y`. -/
theorem mem_extendedPolymatroid_of_le [IsOrderedAddMonoid K] {f : Finset E → K} {x y : E → K}
    (hy : y ∈ extendedPolymatroid f) (hxy : x ≤ y) : x ∈ extendedPolymatroid f :=
  fun S ↦ (Finset.sum_le_sum fun e _ ↦ hxy e).trans (hy S)

/-- The zero vector belongs to `polymatroid f` if and only if `f` is everywhere nonnegative. -/
theorem zero_mem_polymatroid_iff {f : Finset E → K} :
    0 ∈ polymatroid f ↔ ∀ S : Finset E, 0 ≤ f S := by simp

/-- For every polymatroid rank function `f`, the zero vector belongs to `polymatroid f`. -/
theorem IsPolymatroidFn.zero_mem_polymatroid [DecidableEq E] {f : Finset E → K}
    (hf : IsPolymatroidFn f) : 0 ∈ polymatroid f := zero_mem_polymatroid_iff.mpr hf.nonneg

/-- Every polymatroid rank function has a nonempty polymatroid. -/
theorem IsPolymatroidFn.polymatroid_nonempty [DecidableEq E] {f : Finset E → K}
    (hf : IsPolymatroidFn f) : (polymatroid f).Nonempty := ⟨0, hf.zero_mem_polymatroid⟩

/-- When `f` is monotone, every vector in `basePolyhedron f` is automatically coordinatewise
nonnegative and hence belongs to `polymatroid f`. -/
theorem basePolyhedron_subset_polymatroid_of_monotone [Fintype E] [IsOrderedCancelAddMonoid K]
    {f : Finset E → K} (hf : Monotone f) : basePolyhedron f ⊆ polymatroid f := by
  classical
  rintro x ⟨hx, htot⟩; refine ⟨fun e ↦ le_of_add_le_add_left (a := f (Finset.univ.erase e)) ?_, hx⟩
  calc
    f (Finset.univ.erase e) + 0 = f (Finset.univ.erase e) := add_zero _
    _ ≤ f Finset.univ := hf (Finset.subset_univ _)
    _ = ∑ y ∈ Finset.univ.erase e, x y + x e := by
      rw [add_comm, Finset.add_sum_erase Finset.univ x (Finset.mem_univ e), htot]
    _ ≤ f (Finset.univ.erase e) + x e := add_le_add (hx _) le_rfl

/-- For every polymatroid rank function on `[Fintype E]`, `basePolyhedron f ⊆ polymatroid f`. -/
theorem IsPolymatroidFn.basePolyhedron_subset_polymatroid [Fintype E] [DecidableEq E]
    [IsOrderedCancelAddMonoid K] {f : Finset E → K} (hf : IsPolymatroidFn f) :
    basePolyhedron f ⊆ polymatroid f :=
  basePolyhedron_subset_polymatroid_of_monotone hf.monotone
end PolyhedraOrder

section PolyhedraConvex
variable {E R K : Type*} [Semiring R] [PartialOrder R] [AddCommMonoid K] [PartialOrder K]
  [IsOrderedAddMonoid K] [Module R K] [PosSMulMono R K]

/-- `extendedPolymatroid f` is convex over any ordered module. -/
theorem convex_extendedPolymatroid (f : Finset E → K) : Convex R (extendedPolymatroid f) := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab S
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact (add_le_add (smul_le_smul_of_nonneg_left (hx S) ha)
    (smul_le_smul_of_nonneg_left (hy S) hb)).trans_eq (by rw [← add_smul, hab, one_smul])

/-- `polymatroid f` is convex over any ordered module. -/
theorem convex_polymatroid (f : Finset E → K) : Convex R (polymatroid f) := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab
  exact ⟨fun e ↦ add_nonneg (smul_nonneg ha (hx.1 e)) (smul_nonneg hb (hy.1 e)),
    convex_iff_add_mem.mp (convex_extendedPolymatroid f) hx.2 hy.2 ha hb hab⟩

/-- `basePolyhedron f` is convex over any ordered module. -/
theorem convex_basePolyhedron [Fintype E] (f : Finset E → K) : Convex R (basePolyhedron f) := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab
  refine ⟨convex_iff_add_mem.mp (convex_extendedPolymatroid f) hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hx.2, hy.2,
    ← add_smul, hab, one_smul]
end PolyhedraConvex

section TightSets
variable {E K : Type*} [AddCommMonoid K]

/-- A finite subset `S : Finset E` is *tight* (`f`-saturated) for a vector `x : E → K` if
`∑ e ∈ S, x e = f S`. -/
def IsTightSet (f : Finset E → K) (x : E → K) (S : Finset E) : Prop := ∑ e ∈ S, x e = f S

/-- Definitional equality for `IsTightSet`. -/
theorem isTightSet_def (f : Finset E → K) (x : E → K) (S : Finset E) :
    IsTightSet f x S = (∑ e ∈ S, x e = f S) := rfl

/-- Characterization of tightness of `S` for `x` with respect to `f`. -/
@[simp, grind =] theorem isTightSet_iff {f : Finset E → K} {x : E → K} {S : Finset E} :
    IsTightSet f x S ↔ ∑ e ∈ S, x e = f S := Iff.rfl

/-- The empty set is tight for `x` if and only if `f ∅ = 0`. -/
theorem isTightSet_empty_iff {f : Finset E → K} {x : E → K} :
    IsTightSet f x ∅ ↔ f ∅ = 0 := by simp [eq_comm]

/-- Whenever `f ∅ = 0`, the empty set is tight for every vector `x`. -/
theorem isTightSet_empty_of_map_empty {f : Finset E → K} (hf : f ∅ = 0) (x : E → K) :
    IsTightSet f x ∅ := isTightSet_empty_iff.mpr hf

/-- For any vector `x ∈ basePolyhedron f`, the ground set `Finset.univ` is tight. -/
theorem isTightSet_univ_of_mem_basePolyhedron [Fintype E] [LE K] {f : Finset E → K} {x : E → K}
    (hx : x ∈ basePolyhedron f) : IsTightSet f x Finset.univ := hx.2
end TightSets

section Uncrossing
variable {E K : Type*} [DecidableEq E] [AddCommMonoid K] [PartialOrder K]
  [IsOrderedCancelAddMonoid K]

namespace IsTightSet

/-- For a submodular set function `f` and `x ∈ extendedPolymatroid f`, any two `x`-tight sets `S`
and `T` satisfy the modular equality `f (S ∪ T) + f (S ∩ T) = f S + f T`. -/
theorem map_union_add_map_inter {f : Finset E → K} {x : E → K} {S T : Finset E}
    (hf : TauCeti.IsSubmodular f) (hx : x ∈ extendedPolymatroid f) (hS : IsTightSet f x S)
    (hT : IsTightSet f x T) : f (S ∪ T) + f (S ∩ T) = f S + f T := by
  refine le_antisymm (hf.apply S T) ?_
  rw [← isTightSet_iff.mp hS, ← isTightSet_iff.mp hT, ← Finset.sum_union_inter]
  exact add_le_add (hx (S ∪ T)) (hx (S ∩ T))

/-- **Uncrossing of Tight Sets**: if `f` is submodular and `x ∈ extendedPolymatroid f`, then for
any two tight sets `S` and `T`, both `S ∪ T` and `S ∩ T` are tight for `x`. -/
theorem uncross {f : Finset E → K} {x : E → K} {S T : Finset E} (hf : TauCeti.IsSubmodular f)
    (hx : x ∈ extendedPolymatroid f) (hS : IsTightSet f x S) (hT : IsTightSet f x T) :
    IsTightSet f x (S ∪ T) ∧ IsTightSet f x (S ∩ T) := by
  have heq : (∑ e ∈ S ∪ T, x e) + ∑ e ∈ S ∩ T, x e = f (S ∪ T) + f (S ∩ T) := by
    rw [Finset.sum_union_inter, isTightSet_iff.mp hS, isTightSet_iff.mp hT,
      (hS.map_union_add_map_inter hf hx hT).symm]
  rw [isTightSet_iff, isTightSet_iff]
  exact ⟨le_antisymm (hx (S ∪ T))
      (le_of_add_le_add_right ((add_le_add le_rfl (hx (S ∩ T))).trans_eq heq.symm)),
    le_antisymm (hx (S ∩ T))
      (le_of_add_le_add_left ((add_le_add (hx (S ∪ T)) le_rfl).trans_eq heq.symm))⟩

/-- Tight sets for `x ∈ extendedPolymatroid f` under a submodular function `f` are closed under
binary union. -/
theorem union {f : Finset E → K} {x : E → K} {S T : Finset E} (hf : TauCeti.IsSubmodular f)
    (hx : x ∈ extendedPolymatroid f) (hS : IsTightSet f x S) (hT : IsTightSet f x T) :
    IsTightSet f x (S ∪ T) := (hS.uncross hf hx hT).1

/-- Tight sets for `x ∈ extendedPolymatroid f` under a submodular function `f` are closed under
binary intersection. -/
theorem inter {f : Finset E → K} {x : E → K} {S T : Finset E} (hf : TauCeti.IsSubmodular f)
    (hx : x ∈ extendedPolymatroid f) (hS : IsTightSet f x S) (hT : IsTightSet f x T) :
    IsTightSet f x (S ∩ T) := (hS.uncross hf hx hT).2

end IsTightSet

/-- For a submodular set function `f` and a feasible vector `x ∈ extendedPolymatroid f`, the family
of tight subsets forms a sublattice of `Finset E`. -/
theorem isSublattice_setOf_isTightSet {f : Finset E → K} {x : E → K} (hf : TauCeti.IsSubmodular f)
    (hx : x ∈ extendedPolymatroid f) : IsSublattice {S : Finset E | IsTightSet f x S} :=
  ⟨fun _ hS _ hT ↦ hS.union hf hx hT, fun _ hS _ hT ↦ hS.inter hf hx hT⟩

/-- When `f ∅ = 0`, `f` is submodular, and `x ∈ extendedPolymatroid f`, any finite indexed union of
tight sets is tight. -/
theorem isTightSet_biUnion {ι : Type*} {f : Finset E → K} {x : E → K} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (hx : x ∈ extendedPolymatroid f) (I : Finset ι)
    (S : ι → Finset E) (hS : ∀ i ∈ I, IsTightSet f x (S i)) :
    IsTightSet f x (I.biUnion S) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isTightSet_empty_of_map_empty h0 x
  | @insert i I' _ ih =>
    rw [Finset.biUnion_insert]
    exact (hS i (Finset.mem_insert_self i I')).union hf hx
      (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
end Uncrossing

/-! ### Non-vacuity and nontrivial separation witnesses on `Fin 2` -/

section Witnesses

/-- Rank-one uniform cap function `S ↦ min (S.card : ℤ) 1` on `Finset (Fin 2)`. -/
def uniformCapOneFinTwo (S : Finset (Fin 2)) : ℤ := min (S.card : ℤ) 1

/-- Pointwise evaluation of `uniformCapOneFinTwo`. -/
@[simp, grind =] theorem uniformCapOneFinTwo_apply (S : Finset (Fin 2)) :
    uniformCapOneFinTwo S = min (S.card : ℤ) 1 := rfl

/-- `uniformCapOneFinTwo` is an integer-valued polymatroid rank function on `Fin 2`. -/
theorem isPolymatroidFn_uniformCapOneFinTwo : IsPolymatroidFn uniformCapOneFinTwo :=
  ⟨by decide, fun _ _ hST ↦ min_le_min_right 1 (Nat.cast_le.mpr (Finset.card_le_card hST)),
    by rw [TauCeti.isSubmodular_def]; decide⟩

/-- Standard first coordinate vector `(1, 0)` on `Fin 2 → ℤ`. -/
def unitFirstVecFinTwo : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0

/-- Definitional formula for `unitFirstVecFinTwo`. -/
theorem unitFirstVecFinTwo_def :
    unitFirstVecFinTwo = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := rfl

/-- Pointwise evaluation of `unitFirstVecFinTwo`. -/
@[simp, grind =] theorem unitFirstVecFinTwo_apply (i : Fin 2) :
    unitFirstVecFinTwo i = if i = 0 then 1 else 0 := rfl

/-- `unitFirstVecFinTwo` `(1, 0)` lies in `basePolyhedron uniformCapOneFinTwo`. -/
theorem unitFirstVecFinTwo_mem_basePolyhedron :
    unitFirstVecFinTwo ∈ basePolyhedron uniformCapOneFinTwo := by
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]; decide

/-- `(1, 0)` lies in `polymatroid uniformCapOneFinTwo ∩ basePolyhedron uniformCapOneFinTwo`. -/
theorem unitFirstVecFinTwo_mem_polymatroid_inter_basePolyhedron :
    unitFirstVecFinTwo ∈ polymatroid uniformCapOneFinTwo ∩ basePolyhedron uniformCapOneFinTwo :=
  ⟨isPolymatroidFn_uniformCapOneFinTwo.basePolyhedron_subset_polymatroid
      unitFirstVecFinTwo_mem_basePolyhedron,
    unitFirstVecFinTwo_mem_basePolyhedron⟩

/-- `(0, 0)` lies in `polymatroid uniformCapOneFinTwo` but not in
`basePolyhedron uniformCapOneFinTwo`. -/
theorem zero_mem_polymatroid_notMem_basePolyhedron_uniformCapOneFinTwo :
    (0 : Fin 2 → ℤ) ∈ polymatroid uniformCapOneFinTwo ∧
      (0 : Fin 2 → ℤ) ∉ basePolyhedron uniformCapOneFinTwo :=
  ⟨isPolymatroidFn_uniformCapOneFinTwo.zero_mem_polymatroid, by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]; decide⟩

/-- `(1, -1)` lies in `extendedPolymatroid uniformCapOneFinTwo` but belongs to neither
`polymatroid uniformCapOneFinTwo` nor `basePolyhedron uniformCapOneFinTwo`. -/
theorem vecOneNegOne_mem_extendedPolymatroid_uniformCapOneFinTwo :
    (![1, -1] : Fin 2 → ℤ) ∈ extendedPolymatroid uniformCapOneFinTwo ∧
      (![1, -1] : Fin 2 → ℤ) ∉ polymatroid uniformCapOneFinTwo ∧
      (![1, -1] : Fin 2 → ℤ) ∉ basePolyhedron uniformCapOneFinTwo := by
  simp only [mem_polymatroid_iff, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]; decide

/-- `(1, 1)` does not belong to `extendedPolymatroid uniformCapOneFinTwo`. -/
theorem vecOneOne_notMem_extendedPolymatroid_uniformCapOneFinTwo :
    (![1, 1] : Fin 2 → ℤ) ∉ extendedPolymatroid uniformCapOneFinTwo := by
  rw [mem_extendedPolymatroid_iff]; decide

/-- Singleton `{0}` is tight for `unitFirstVecFinTwo` with respect to `uniformCapOneFinTwo`. -/
theorem isTightSet_singleton_zero_uniformCapOneFinTwo :
    IsTightSet uniformCapOneFinTwo unitFirstVecFinTwo {0} := by rw [isTightSet_iff]; decide

/-- Singleton `{1}` is not tight for `unitFirstVecFinTwo` with respect to `uniformCapOneFinTwo`. -/
theorem not_isTightSet_singleton_one_uniformCapOneFinTwo :
    ¬ IsTightSet uniformCapOneFinTwo unitFirstVecFinTwo {1} := by rw [isTightSet_iff]; decide

/-- Positive non-vacuity witness: there exists an integer-valued polymatroid rank function on
`Fin 2` whose base polyhedron is nonempty. -/
theorem exists_isPolymatroidFn_basePolyhedron_nonempty_fin_two :
    ∃ f : Finset (Fin 2) → ℤ, IsPolymatroidFn f ∧ (basePolyhedron f).Nonempty :=
  ⟨uniformCapOneFinTwo, isPolymatroidFn_uniformCapOneFinTwo,
    ⟨unitFirstVecFinTwo, unitFirstVecFinTwo_mem_basePolyhedron⟩⟩

/-- Symmetric two-element cut function `S ↦ if S.card = 1 then 1 else 0` on `Finset (Fin 2)`. -/
def cutFnFinTwo (S : Finset (Fin 2)) : ℤ := if S.card = 1 then 1 else 0

/-- Pointwise evaluation of `cutFnFinTwo`. -/
@[simp, grind =] theorem cutFnFinTwo_apply (S : Finset (Fin 2)) :
    cutFnFinTwo S = if S.card = 1 then 1 else 0 := rfl

/-- `cutFnFinTwo` vanishes on the empty set. -/
theorem cutFnFinTwo_empty : cutFnFinTwo ∅ = 0 := rfl

/-- `cutFnFinTwo` is submodular on `Finset (Fin 2)`. -/
theorem isSubmodular_cutFnFinTwo : TauCeti.IsSubmodular cutFnFinTwo := by
  rw [TauCeti.isSubmodular_def]; decide

/-- `cutFnFinTwo` is not monotone (`cutFnFinTwo {0} = 1 > 0 = cutFnFinTwo {0, 1}`). -/
theorem not_monotone_cutFnFinTwo : ¬ Monotone cutFnFinTwo :=
  fun h ↦ absurd (h (Finset.subset_univ ({0} : Finset (Fin 2)))) (by decide)

/-- For the non-monotone submodular function `cutFnFinTwo`, `(1, -1)` lies in
`basePolyhedron cutFnFinTwo` yet outside `polymatroid cutFnFinTwo`. -/
theorem vecOneNegOne_mem_basePolyhedron_notMem_polymatroid_cutFnFinTwo :
    (![1, -1] : Fin 2 → ℤ) ∈ basePolyhedron cutFnFinTwo ∧
      (![1, -1] : Fin 2 → ℤ) ∉ polymatroid cutFnFinTwo := by
  simp only [mem_basePolyhedron_iff, mem_polymatroid_iff, mem_extendedPolymatroid_iff]; decide

/-- Quadratic cardinality function `S ↦ (S.card : ℤ) ^ 2` on `Finset (Fin 2)`. -/
def cardSqFinTwo (S : Finset (Fin 2)) : ℤ := (S.card : ℤ) ^ 2

/-- Pointwise evaluation of `cardSqFinTwo`. -/
@[simp, grind =] theorem cardSqFinTwo_apply (S : Finset (Fin 2)) :
    cardSqFinTwo S = (S.card : ℤ) ^ 2 := rfl

/-- `cardSqFinTwo` vanishes on the empty set. -/
theorem cardSqFinTwo_empty : cardSqFinTwo ∅ = 0 := by simp

/-- `cardSqFinTwo` is monotone with respect to subset inclusion. -/
theorem monotone_cardSqFinTwo : Monotone cardSqFinTwo := fun S _ hST ↦
  pow_le_pow_left₀ (Nat.cast_nonneg S.card) (Nat.cast_le.mpr (Finset.card_le_card hST)) 2

/-- `cardSqFinTwo` violates submodularity at `{0}` and `{1}`. -/
theorem not_isSubmodular_cardSqFinTwo : ¬ TauCeti.IsSubmodular cardSqFinTwo :=
  fun hf ↦ absurd (hf.apply ({0} : Finset (Fin 2)) {1}) (by decide)

/-- `cardSqFinTwo` is not a polymatroid rank function. -/
theorem not_isPolymatroidFn_cardSqFinTwo : ¬ IsPolymatroidFn cardSqFinTwo :=
  fun hf ↦ not_isSubmodular_cardSqFinTwo hf.submodular

/-- Separation witness: there exists an integer-valued set function on `Fin 2` with `f ∅ = 0` that
is monotone yet not submodular. -/
theorem exists_monotone_not_isSubmodular_fin_two :
    ∃ f : Finset (Fin 2) → ℤ, f ∅ = 0 ∧ Monotone f ∧ ¬ TauCeti.IsSubmodular f :=
  ⟨cardSqFinTwo, cardSqFinTwo_empty, monotone_cardSqFinTwo, not_isSubmodular_cardSqFinTwo⟩

end Witnesses

end
