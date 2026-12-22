module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import TauCeti.GroupTheory.Coxeter.Geometric.Sign

import Mathlib.Data.Fintype.Order

/-!
# Contragredient Tits Chambers and Weak-Order Chamber Intervals

Let `cs : CoxeterSystem M W` be a Coxeter system with simple reflections indexed by `B`, acting on
`B →₀ ℝ` through `cs.geometricRepresentation`. Working in the algebraic dual
`Module.Dual ℝ (B →₀ ℝ)` under the contragredient action `cs.dualRepresentation`, this module
establishes the bijection between positive geometric roots and reflections, its restriction to a
bijection between geometric root inversions and left reflection inversions, finite chamber covering
when `W` and `B` are finite, and half-space convexity of weak-order chamber intervals.

## Main declarations

* `CoxeterSystem.posGeometricRoots` and `CoxeterSystem.negGeometricRoots`: positive and negative
  geometric roots in `B →₀ ℝ`.
* `CoxeterSystem.dualRepresentation`: the contragredient representation of `W` on
  `Module.Dual ℝ (B →₀ ℝ)`.
* `CoxeterSystem.rootInversions`: the set of positive geometric roots sent to negative roots by
  `w⁻¹`.
* `CoxeterSystem.fundamentalChamber`, `CoxeterSystem.openFundamentalChamber`,
  `CoxeterSystem.chamber`, and `CoxeterSystem.openChamber`: the closed and open fundamental
  chambers and Coxeter chambers in `Module.Dual ℝ (B →₀ ℝ)`.
* `CoxeterSystem.rootSubspace`: the coordinate subspace of `B →₀ ℝ` spanned by simple roots in `J`,
  preserved by `cs.parabolic J`.
* `CoxeterSystem.reflectionOfPosRoot` and `CoxeterSystem.rootInversionsEquivLeftInversions`:
  canonical bijections `cs.posGeometricRoots ≃ {t : W // cs.IsReflection t}` and
  `cs.rootInversions w ≃ cs.leftInversions w`.
* `CoxeterSystem.iUnion_chamber_eq_univ`: when `W` and `B` are finite, the closed Coxeter chambers
  cover `Module.Dual ℝ (B →₀ ℝ)`.
* `CoxeterSystem.biUnion_chamber_rightWeakIcc`: half-space intersection formula for the union of
  closed chambers over any right weak order interval `[a, b]_R` in a finite Coxeter system.
-/

public section

namespace CoxeterSystem

/-! ### Parabolic root subspaces -/

section RootSubspace

/-- The coordinate subspace of `B →₀ ℝ` spanned by the simple roots `{Finsupp.single i 1 | i ∈ J}`
indexed by `J : Set B`. -/
noncomputable def rootSubspace {B : Type*} (J : Set B) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ ((fun i : B ↦ Finsupp.single i (1 : ℝ)) '' J)

/-- Definitional unfolding of `CoxeterSystem.rootSubspace`. -/
theorem rootSubspace_def {B : Type*} (J : Set B) :
    CoxeterSystem.rootSubspace J =
      Submodule.span ℝ ((fun i : B ↦ Finsupp.single i (1 : ℝ)) '' J) := (rfl)

/-- A simple root `Finsupp.single i 1` with `i ∈ J` lies in `CoxeterSystem.rootSubspace J`. -/
theorem single_mem_rootSubspace {B : Type*} {J : Set B} {i : B} (hi : i ∈ J) :
    Finsupp.single i (1 : ℝ) ∈ CoxeterSystem.rootSubspace J :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Characterization of `CoxeterSystem.rootSubspace J`: a finitely supported vector lies in the
span of the simple roots indexed by `J` if and only if its support is contained in `J`. -/
theorem mem_rootSubspace_iff {B : Type*} {J : Set B} {v : B →₀ ℝ} :
    v ∈ CoxeterSystem.rootSubspace J ↔ ∀ i : B, i ∈ v.support → i ∈ J := by
  let S : Submodule ℝ (B →₀ ℝ) :=
    { carrier := {w : B →₀ ℝ | ∀ i : B, i ∈ w.support → i ∈ J}
      add_mem' := fun {x y} hx hy i hi ↦ by
        classical
        rcases Finset.mem_union.mp (Finsupp.support_add hi) with hxi | hyi
        · exact hx i hxi
        · exact hy i hyi
      zero_mem' := fun i hi ↦ by simp at hi
      smul_mem' := fun c {x} hx i hi ↦ hx i (Finsupp.support_smul hi) }
  have hle : CoxeterSystem.rootSubspace J ≤ S := by
    rw [rootSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩ i hi
    have hij : i = j := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hi (Finsupp.single_eq_of_ne hne)
    exact hij ▸ hj
  refine ⟨fun hv ↦ hle hv, fun hv ↦ ?_⟩
  have hsum : v.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = v := by
    simp
  rw [← hsum, Finsupp.sum]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ (v i) (single_mem_rootSubspace (hv i hi))

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The standard parabolic subgroup `cs.parabolic J` preserves `CoxeterSystem.rootSubspace J`
under the standard geometric representation. -/
theorem geometricRepresentation_mem_rootSubspace {J : Set B} {w : W} (hw : w ∈ cs.parabolic J)
    {v : B →₀ ℝ} (hv : v ∈ CoxeterSystem.rootSubspace J) :
    cs.geometricRepresentation w v ∈ CoxeterSystem.rootSubspace J := by
  obtain ⟨ω, hωJ, hprod⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  rw [← hprod]
  clear hprod hw
  induction ω with
  | nil => simpa using hv
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
      M.geometricReflection_apply]
    exact Submodule.sub_mem _ (ih (fun j hj ↦ hωJ j (List.mem_cons_of_mem i hj)))
      (Submodule.smul_mem _ _ (single_mem_rootSubspace (hωJ i List.mem_cons_self)))

end RootSubspace

/-! ### Positive and negative geometric roots -/

section Roots

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The positive geometric roots of `cs`: geometric roots `β` satisfying `0 < β` in the pointwise
order on `B →₀ ℝ`. -/
def posGeometricRoots : Set (B →₀ ℝ) := {β ∈ cs.geometricRoots | 0 < β}

/-- The negative geometric roots of `cs`: geometric roots `β` satisfying `β < 0` in the pointwise
order on `B →₀ ℝ`. -/
def negGeometricRoots : Set (B →₀ ℝ) := {β ∈ cs.geometricRoots | β < 0}

/-- Definitional unfolding of `CoxeterSystem.posGeometricRoots`. -/
theorem posGeometricRoots_def : cs.posGeometricRoots = {β ∈ cs.geometricRoots | 0 < β} := (rfl)

/-- Definitional unfolding of `CoxeterSystem.negGeometricRoots`. -/
theorem negGeometricRoots_def : cs.negGeometricRoots = {β ∈ cs.geometricRoots | β < 0} := (rfl)

/-- Membership characterization of `cs.posGeometricRoots`. -/
@[simp, grind =]
theorem mem_posGeometricRoots {β : B →₀ ℝ} :
    β ∈ cs.posGeometricRoots ↔ β ∈ cs.geometricRoots ∧ 0 < β := Iff.rfl

/-- Membership characterization of `cs.negGeometricRoots`. -/
@[simp, grind =]
theorem mem_negGeometricRoots {β : B →₀ ℝ} :
    β ∈ cs.negGeometricRoots ↔ β ∈ cs.geometricRoots ∧ β < 0 := Iff.rfl

/-- Every positive geometric root is a geometric root. -/
theorem posGeometricRoots_subset_geometricRoots : cs.posGeometricRoots ⊆ cs.geometricRoots :=
  fun _ h ↦ h.1

/-- Every negative geometric root is a geometric root. -/
theorem negGeometricRoots_subset_geometricRoots : cs.negGeometricRoots ⊆ cs.geometricRoots :=
  fun _ h ↦ h.1

/-- Every simple root `Finsupp.single i 1` is a positive geometric root. -/
theorem single_mem_posGeometricRoots (i : B) :
    Finsupp.single i 1 ∈ cs.posGeometricRoots :=
  ⟨cs.single_mem_geometricRoots i,
    lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one)
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm⟩

/-- Negation carries positive geometric roots to negative geometric roots and vice versa. -/
theorem neg_mem_negGeometricRoots_iff {β : B →₀ ℝ} :
    -β ∈ cs.negGeometricRoots ↔ β ∈ cs.posGeometricRoots := by
  simp

/-- Negation carries negative geometric roots to positive geometric roots and vice versa. -/
theorem neg_mem_posGeometricRoots_iff {β : B →₀ ℝ} :
    -β ∈ cs.posGeometricRoots ↔ β ∈ cs.negGeometricRoots := by
  simp

/-- Positive and negative geometric roots are disjoint. -/
theorem disjoint_posGeometricRoots_negGeometricRoots :
    Disjoint cs.posGeometricRoots cs.negGeometricRoots :=
  Set.disjoint_left.mpr fun _ hpos hneg ↦ lt_asymm hpos.2 hneg.2

/-- The geometric root system decomposes into positive and negative roots. -/
theorem geometricRoots_eq_pos_union_neg :
    cs.geometricRoots = cs.posGeometricRoots ∪ cs.negGeometricRoots := by
  ext β
  simp only [Set.mem_union, mem_posGeometricRoots, mem_negGeometricRoots]
  exact ⟨fun h ↦ (cs.pos_or_neg_of_mem_geometricRoots h).imp (fun hp ↦ ⟨h, hp⟩) (fun hn ↦ ⟨h, hn⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- A geometric root is either positive or negative, and not both: within `cs.geometricRoots`,
not being negative is equivalent to being positive. -/
theorem mem_posGeometricRoots_iff_not_mem_negGeometricRoots {β : B →₀ ℝ}
    (hβ : β ∈ cs.geometricRoots) :
    β ∈ cs.posGeometricRoots ↔ β ∉ cs.negGeometricRoots := by
  refine ⟨fun hp hn ↦ lt_asymm hp.2 hn.2, fun hnot ↦ ⟨hβ, ?_⟩⟩
  exact (cs.pos_or_neg_of_mem_geometricRoots hβ).resolve_right fun hn ↦ hnot ⟨hβ, hn⟩

/-- Sign criterion in root-set form: `ρ(w) αᵢ` is a positive root iff `i` is not a right descent
of `w`. -/
theorem geometricRepresentation_single_mem_posGeometricRoots_iff (w : W) (i : B) :
    cs.geometricRepresentation w (Finsupp.single i 1) ∈ cs.posGeometricRoots ↔
      ¬ cs.IsRightDescent w i := by
  rw [mem_posGeometricRoots, cs.geometricRepresentation_apply_mem_geometricRoots_iff,
    and_iff_right (cs.single_mem_geometricRoots i), cs.geometricRepresentation_single_pos_iff]

/-- Sign criterion in root-set form: `ρ(w) αᵢ` is a negative root iff `i` is a right descent
of `w`. -/
theorem geometricRepresentation_single_mem_negGeometricRoots_iff (w : W) (i : B) :
    cs.geometricRepresentation w (Finsupp.single i 1) ∈ cs.negGeometricRoots ↔
      cs.IsRightDescent w i := by
  rw [mem_negGeometricRoots, cs.geometricRepresentation_apply_mem_geometricRoots_iff,
    and_iff_right (cs.single_mem_geometricRoots i), cs.geometricRepresentation_single_neg_iff]

/-- The simple reflection `M.geometricReflection i` restricts to a bijection on
`cs.posGeometricRoots \ {Finsupp.single i 1}`. -/
theorem bijOn_simple_posGeometricRoots_sdiff (i : B) :
    Set.BijOn (M.geometricReflection i)
      (cs.posGeometricRoots \ {Finsupp.single i 1})
      (cs.posGeometricRoots \ {Finsupp.single i 1}) := by
  have hset : cs.posGeometricRoots \ {Finsupp.single i 1} =
      {v | v ∈ cs.geometricRoots ∧ 0 < v ∧ v ≠ Finsupp.single i 1} := by
    ext v
    simp only [Set.mem_sdiff, mem_posGeometricRoots, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      and_assoc]
  rw [hset]
  exact cs.bijOn_geometricReflection_geometricRoots i

end Roots

/-! ### Contragredient representation, root inversions, and Tits chambers -/

section Chambers

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The contragredient representation of `W` on the algebraic dual `Module.Dual ℝ (B →₀ ℝ)` of the
standard geometric representation, given by `(w · φ)(x) = φ(w⁻¹ x)`. -/
noncomputable def dualRepresentation : Representation ℝ W (Module.Dual ℝ (B →₀ ℝ)) :=
  cs.geometricRepresentation.dual

/-- Definitional unfolding of `CoxeterSystem.dualRepresentation`. -/
theorem dualRepresentation_def :
    cs.dualRepresentation = cs.geometricRepresentation.dual := (rfl)

/-- Evaluation of the contragredient action `cs.dualRepresentation w φ` on a vector `x`. -/
@[simp, grind =]
theorem dualRepresentation_apply (w : W) (φ : Module.Dual ℝ (B →₀ ℝ)) (x : B →₀ ℝ) :
    cs.dualRepresentation w φ x = φ (cs.geometricRepresentation w⁻¹ x) := (rfl)

/-- The geometric root inversion set of `w`: positive roots `β ∈ cs.posGeometricRoots` sent to
negative roots by `w⁻¹`. -/
def rootInversions (w : W) : Set (B →₀ ℝ) :=
  {β ∈ cs.posGeometricRoots | cs.geometricRepresentation w⁻¹ β ∈ cs.negGeometricRoots}

/-- Definitional unfolding of `CoxeterSystem.rootInversions`. -/
theorem rootInversions_def (w : W) :
    cs.rootInversions w =
      {β ∈ cs.posGeometricRoots | cs.geometricRepresentation w⁻¹ β ∈ cs.negGeometricRoots} := (rfl)

/-- Membership characterization of `cs.rootInversions w`. -/
@[simp, grind =]
theorem mem_rootInversions {w : W} {β : B →₀ ℝ} :
    β ∈ cs.rootInversions w ↔
      β ∈ cs.posGeometricRoots ∧ cs.geometricRepresentation w⁻¹ β ∈ cs.negGeometricRoots :=
  Iff.rfl

/-- Every root inversion of `w` is a positive geometric root. -/
theorem rootInversions_subset_posGeometricRoots (w : W) :
    cs.rootInversions w ⊆ cs.posGeometricRoots :=
  fun _ h ↦ h.1

/-- The identity element `1` has no geometric root inversions. -/
@[simp]
theorem rootInversions_one : cs.rootInversions 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hpos, hneg⟩ ↦ by
    rw [inv_one, map_one, one_apply_eq_self] at hneg
    exact lt_asymm hpos.2 hneg.2

/-- For any `g : W` and `i : B`, the root `g(αᵢ)` does not lie in `cs.rootInversions g` since
`g⁻¹(g(αᵢ)) = αᵢ` is positive. -/
theorem geometricRepresentation_single_notMem_rootInversions (g : W) (i : B) :
    cs.geometricRepresentation g (Finsupp.single i 1) ∉ cs.rootInversions g := by
  rintro ⟨-, hneg⟩
  rw [Representation.inv_self_apply] at hneg
  exact lt_asymm (cs.single_mem_posGeometricRoots i).2 hneg.2

/-- Right-multiplying `g` by a simple reflection `cs.simple i` that is not a right descent of `g`
adjoins the positive root `g(αᵢ)` to `cs.rootInversions g`. -/
theorem rootInversions_mul_simple_of_not_isRightDescent {g : W} {i : B}
    (h : ¬ cs.IsRightDescent g i) :
    cs.rootInversions (g * cs.simple i) =
      insert (cs.geometricRepresentation g (Finsupp.single i 1)) (cs.rootInversions g) := by
  set β₀ := cs.geometricRepresentation g (Finsupp.single i 1)
  have hβ₀_pos : β₀ ∈ cs.posGeometricRoots :=
    (cs.geometricRepresentation_single_mem_posGeometricRoots_iff g i).mpr h
  have hinv_act (β : B →₀ ℝ) :
      cs.geometricRepresentation (g * cs.simple i)⁻¹ β =
        M.geometricReflection i (cs.geometricRepresentation g⁻¹ β) := by
    rw [mul_inv_rev, cs.inv_simple, map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple]
  ext β
  simp only [mem_rootInversions, Set.mem_insert_iff]
  by_cases hβ : β = β₀
  · subst hβ
    simp only [true_or, iff_true, hβ₀_pos, true_and, hinv_act, β₀, Representation.inv_self_apply,
      M.geometricReflection_apply_single_self, neg_mem_negGeometricRoots_iff]
    exact cs.single_mem_posGeometricRoots i
  · simp only [hβ, false_or]
    refine and_congr_right fun hpos ↦ ?_
    set γ := cs.geometricRepresentation g⁻¹ β
    have hγ_root : γ ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff g⁻¹).mpr hpos.1
    have hγ_ne_pos : γ ≠ Finsupp.single i 1 := fun heq ↦ hβ <| by
      simpa [γ, β₀] using congrArg (cs.geometricRepresentation g) heq
    have hγ_ne_neg : γ ≠ -Finsupp.single i 1 := fun heq ↦ by
      have hneg0 : β = -β₀ := by
        simpa [γ, β₀, map_neg] using congrArg (cs.geometricRepresentation g) heq
      have : β ∈ cs.negGeometricRoots := hneg0 ▸ cs.neg_mem_negGeometricRoots_iff.mpr hβ₀_pos
      exact lt_asymm hpos.2 this.2
    rw [hinv_act]
    refine ⟨fun hneg ↦ ?_, fun hneg ↦ ?_⟩
    · by_contra hnot
      have hγ_pos : γ ∈ cs.posGeometricRoots :=
        (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hγ_root).mpr hnot
      have hrefl_pos := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hγ_pos, hγ_ne_pos⟩
      exact lt_asymm hrefl_pos.1.2 hneg.2
    · have hmγ_pos : -γ ∈ cs.posGeometricRoots := cs.neg_mem_posGeometricRoots_iff.mpr hneg
      have hmγ_ne : -γ ≠ Finsupp.single i 1 := fun heq ↦ hγ_ne_neg (neg_eq_iff_eq_neg.mp heq)
      have hrefl := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hmγ_pos, hmγ_ne⟩
      rw [map_neg] at hrefl
      exact cs.neg_mem_posGeometricRoots_iff.mp hrefl.1

/-- The closed fundamental chamber in `Module.Dual ℝ (B →₀ ℝ)`, consisting of linear functionals
nonnegative on every simple root. -/
def fundamentalChamber (_ : CoxeterSystem M W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  {φ | ∀ i : B, 0 ≤ φ (Finsupp.single i 1)}

/-- The open fundamental chamber in `Module.Dual ℝ (B →₀ ℝ)`, consisting of linear functionals
strictly positive on every simple root. -/
def openFundamentalChamber (_ : CoxeterSystem M W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  {φ | ∀ i : B, 0 < φ (Finsupp.single i 1)}

/-- The closed Coxeter chamber `w D` in `Module.Dual ℝ (B →₀ ℝ)`. -/
noncomputable def chamber (w : W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  cs.dualRepresentation w '' cs.fundamentalChamber

/-- The open Coxeter chamber `w D°` in `Module.Dual ℝ (B →₀ ℝ)`. -/
noncomputable def openChamber (w : W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  cs.dualRepresentation w '' cs.openFundamentalChamber

/-- Definitional unfolding of `CoxeterSystem.fundamentalChamber`. -/
theorem fundamentalChamber_def :
    cs.fundamentalChamber = {φ | ∀ i : B, 0 ≤ φ (Finsupp.single i 1)} := (rfl)

/-- Definitional unfolding of `CoxeterSystem.openFundamentalChamber`. -/
theorem openFundamentalChamber_def :
    cs.openFundamentalChamber = {φ | ∀ i : B, 0 < φ (Finsupp.single i 1)} := (rfl)

/-- Definitional unfolding of `CoxeterSystem.chamber`. -/
theorem chamber_def (w : W) :
    cs.chamber w = cs.dualRepresentation w '' cs.fundamentalChamber := (rfl)

/-- Definitional unfolding of `CoxeterSystem.openChamber`. -/
theorem openChamber_def (w : W) :
    cs.openChamber w = cs.dualRepresentation w '' cs.openFundamentalChamber := (rfl)

/-- Membership characterization of the closed fundamental chamber `cs.fundamentalChamber`. -/
@[simp, grind =]
theorem mem_fundamentalChamber {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.fundamentalChamber ↔ ∀ i : B, 0 ≤ φ (Finsupp.single i 1) := Iff.rfl

/-- Membership characterization of the open fundamental chamber `cs.openFundamentalChamber`. -/
@[simp, grind =]
theorem mem_openFundamentalChamber {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.openFundamentalChamber ↔ ∀ i : B, 0 < φ (Finsupp.single i 1) := Iff.rfl

/-- The open fundamental chamber is contained in the closed fundamental chamber. -/
theorem openFundamentalChamber_subset_fundamentalChamber :
    cs.openFundamentalChamber ⊆ cs.fundamentalChamber :=
  fun _ h i ↦ (h i).le

/-- The open fundamental chamber is nonempty, witnessed by the functional sending every simple
root to `1`. -/
theorem openFundamentalChamber_nonempty : cs.openFundamentalChamber.Nonempty :=
  ⟨Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ)), fun i ↦ by simp⟩

/-- The closed Coxeter chamber of `1` is the fundamental chamber `cs.fundamentalChamber`. -/
@[simp]
theorem chamber_one : cs.chamber 1 = cs.fundamentalChamber := by
  simp [chamber_def]

/-- The open Coxeter chamber of `1` is the open fundamental chamber `cs.openFundamentalChamber`. -/
@[simp]
theorem openChamber_one : cs.openChamber 1 = cs.openFundamentalChamber := by
  simp [openChamber_def]

/-- The open chamber `cs.openChamber w` is contained in the closed chamber `cs.chamber w`. -/
theorem openChamber_subset_chamber (w : W) : cs.openChamber w ⊆ cs.chamber w :=
  Set.image_mono cs.openFundamentalChamber_subset_fundamentalChamber

/-- Membership characterization of the closed Coxeter chamber `cs.chamber w` via nonnegativity on
`w`-translated simple roots. -/
@[simp, grind =]
theorem mem_chamber_iff {w : W} {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.chamber w ↔ ∀ i : B, 0 ≤ φ (cs.geometricRepresentation w (Finsupp.single i 1)) := by
  refine ⟨?_, fun h ↦ ⟨cs.dualRepresentation w⁻¹ φ, fun i ↦ by simpa using h i, ?_⟩⟩
  · rintro ⟨ψ, hψ, rfl⟩ i
    simpa using hψ i
  · ext x; simp

/-- Membership characterization of the open Coxeter chamber `cs.openChamber w` via positivity on
`w`-translated simple roots. -/
@[simp, grind =]
theorem mem_openChamber_iff {w : W} {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.openChamber w ↔ ∀ i : B, 0 < φ (cs.geometricRepresentation w (Finsupp.single i 1)) := by
  refine ⟨?_, fun h ↦ ⟨cs.dualRepresentation w⁻¹ φ, fun i ↦ by simpa using h i, ?_⟩⟩
  · rintro ⟨ψ, hψ, rfl⟩ i
    simpa using hψ i
  · ext x; simp

/-- Equivariance of closed Coxeter chambers under the contragredient action. -/
theorem chamber_mul (u v : W) :
    cs.chamber (u * v) = cs.dualRepresentation u '' cs.chamber v := by
  rw [chamber_def, chamber_def, ← Set.image_comp]
  congr 1; ext φ x
  simp [map_mul]

/-- Equivariance of open Coxeter chambers under the contragredient action. -/
theorem openChamber_mul (u v : W) :
    cs.openChamber (u * v) = cs.dualRepresentation u '' cs.openChamber v := by
  rw [openChamber_def, openChamber_def, ← Set.image_comp]
  congr 1; ext φ x
  simp [map_mul]

/-- Every functional in the closed fundamental chamber is nonnegative on every positive vector in
`B →₀ ℝ`. -/
theorem apply_nonneg_of_mem_fundamentalChamber_of_pos {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.fundamentalChamber) {v : B →₀ ℝ} (hv : 0 < v) : 0 ≤ φ v := by
  have hsum : v.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = v := by
    simp
  rw [← hsum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  change 0 ≤ φ (v i • Finsupp.single i 1)
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hv.le i) (hφ i)

/-- Every functional in the open fundamental chamber is strictly positive on every positive vector
in `B →₀ ℝ`. -/
theorem apply_pos_of_mem_openFundamentalChamber_of_pos {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.openFundamentalChamber) {v : B →₀ ℝ} (hv : 0 < v) : 0 < φ v := by
  have hsum : v.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = v := by
    simp
  have hne : v ≠ 0 := hv.ne'
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv.le i₀) (Finsupp.mem_support_iff.mp hi₀).symm
  rw [← hsum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · change 0 ≤ φ (v i • Finsupp.single i 1)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hv.le i) (hφ i).le
  · change 0 < φ (v i₀ • Finsupp.single i₀ 1)
    rw [map_smul, smul_eq_mul]
    exact mul_pos hvi₀ (hφ i₀)

/-- A functional in `cs.chamber u` is nonpositive on every root inversion of `u`. -/
theorem apply_le_zero_of_mem_chamber_of_mem_rootInversions {u : W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.chamber u) {β : B →₀ ℝ} (hβ : β ∈ cs.rootInversions u) : φ β ≤ 0 := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [dualRepresentation_apply]
  have hpos : 0 < -cs.geometricRepresentation u⁻¹ β := neg_pos.mpr hβ.2.2
  have hnn := cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hψ hpos
  rwa [map_neg, Left.nonneg_neg_iff] at hnn

/-- A functional in `cs.chamber u` is nonnegative on every positive geometric root outside
`cs.rootInversions u`. -/
theorem apply_nonneg_of_mem_chamber_of_notMem_rootInversions {u : W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.chamber u) {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (hnot : β ∉ cs.rootInversions u) : 0 ≤ φ β := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [dualRepresentation_apply]
  have hroot : cs.geometricRepresentation u⁻¹ β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff u⁻¹).mpr hβ.1
  have hnot_neg : cs.geometricRepresentation u⁻¹ β ∉ cs.negGeometricRoots :=
    fun hn ↦ hnot ⟨hβ, hn⟩
  have hpos := (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr hnot_neg
  exact cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hψ hpos.2

/-- A functional in `cs.openChamber u` is strictly negative on every root inversion of `u`. -/
theorem apply_lt_zero_of_mem_openChamber_of_mem_rootInversions {u : W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.openChamber u) {β : B →₀ ℝ} (hβ : β ∈ cs.rootInversions u) : φ β < 0 := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [dualRepresentation_apply]
  have hpos : 0 < -cs.geometricRepresentation u⁻¹ β := neg_pos.mpr hβ.2.2
  have hp := cs.apply_pos_of_mem_openFundamentalChamber_of_pos hψ hpos
  rwa [map_neg, Left.neg_pos_iff] at hp

/-- A functional in `cs.openChamber u` is strictly positive on every positive geometric root
outside `cs.rootInversions u`. -/
theorem apply_pos_of_mem_openChamber_of_notMem_rootInversions {u : W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.openChamber u) {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (hnot : β ∉ cs.rootInversions u) : 0 < φ β := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [dualRepresentation_apply]
  have hroot : cs.geometricRepresentation u⁻¹ β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff u⁻¹).mpr hβ.1
  have hnot_neg : cs.geometricRepresentation u⁻¹ β ∉ cs.negGeometricRoots :=
    fun hn ↦ hnot ⟨hβ, hn⟩
  have hpos := (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr hnot_neg
  exact cs.apply_pos_of_mem_openFundamentalChamber_of_pos hψ hpos.2

end Chambers

/-! ### Root-inversion bijection and finite chamber covering -/

section RootInversionBijection

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Under the standard geometric representation, the conjugate reflection `u * cs.simple i * u⁻¹`
acts as the `M.geometricForm`-orthogonal reflection across the root `u(αᵢ)`. -/
theorem geometricRepresentation_conj_simple_apply (u : W) (i : B) (x : B →₀ ℝ) :
    cs.geometricRepresentation (u * cs.simple i * u⁻¹) x =
      x - (2 * M.geometricForm (cs.geometricRepresentation u (Finsupp.single i 1)) x) •
        cs.geometricRepresentation u (Finsupp.single i 1) := by
  have hform : M.geometricForm (Finsupp.single i 1) (cs.geometricRepresentation u⁻¹ x) =
      M.geometricForm (cs.geometricRepresentation u (Finsupp.single i 1)) x := by
    have h := (cs.geometricForm_geometricRepresentation u (Finsupp.single i 1)
      (cs.geometricRepresentation u⁻¹ x)).symm
    rwa [Representation.self_inv_apply] at h
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, cs.geometricRepresentation_simple,
    M.geometricReflection_apply, map_sub, map_smul, Representation.self_inv_apply, hform]

private lemma conj_simple_eq_of_geometricRepresentation_eq {u u' : W} {i i' : B}
    (h : cs.geometricRepresentation u (Finsupp.single i 1) =
      cs.geometricRepresentation u' (Finsupp.single i' 1)) :
    u * cs.simple i * u⁻¹ = u' * cs.simple i' * u'⁻¹ := by
  apply cs.geometricRepresentation_injective
  refine LinearMap.ext fun x ↦ ?_
  rw [cs.geometricRepresentation_conj_simple_apply,
    cs.geometricRepresentation_conj_simple_apply, h]

private noncomputable def reflectionOfPosRootFun (β : cs.posGeometricRoots) :
    {t : W // cs.IsReflection t} :=
  let hmem := cs.mem_geometricRoots.mp β.property.1
  let u := Classical.choose hmem
  let i := Classical.choose (Classical.choose_spec hmem)
  ⟨u * cs.simple i * u⁻¹, ⟨u, i, rfl⟩⟩

private lemma reflectionOfPosRootFun_eq {β : cs.posGeometricRoots} {u : W} {i : B}
    (hβ : cs.geometricRepresentation u (Finsupp.single i 1) = β.val) :
    (reflectionOfPosRootFun cs β : W) = u * cs.simple i * u⁻¹ := by
  have hmem := cs.mem_geometricRoots.mp β.property.1
  have hspec : cs.geometricRepresentation (Classical.choose hmem)
      (Finsupp.single (Classical.choose (Classical.choose_spec hmem)) 1) = β.val :=
    Classical.choose_spec (Classical.choose_spec hmem)
  exact conj_simple_eq_of_geometricRepresentation_eq cs (hspec.trans hβ.symm)

private lemma geometricRepresentation_reflectionOfPosRootFun_apply
    (β : cs.posGeometricRoots) (x : B →₀ ℝ) :
    cs.geometricRepresentation (reflectionOfPosRootFun cs β : W) x =
      x - (2 * M.geometricForm β.val x) • β.val := by
  obtain ⟨u, i, hui⟩ := cs.mem_geometricRoots.mp β.property.1
  rw [reflectionOfPosRootFun_eq cs hui, cs.geometricRepresentation_conj_simple_apply, hui]

private lemma reflectionOfPosRootFun_bijective :
    Function.Bijective (reflectionOfPosRootFun cs) := by
  refine ⟨fun β β' h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hval : (reflectionOfPosRootFun cs β : W) = (reflectionOfPosRootFun cs β' : W) :=
      congrArg Subtype.val h
    have heval := congrArg (fun g : W ↦ cs.geometricRepresentation g β.val) hval
    rw [geometricRepresentation_reflectionOfPosRootFun_apply,
      geometricRepresentation_reflectionOfPosRootFun_apply] at heval
    have hnorm : M.geometricForm β.val β.val = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots β.property.1
    have hnorm' : M.geometricForm β'.val β'.val = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots β'.property.1
    set c := M.geometricForm β'.val β.val
    have hlin : β.val = c • β'.val := by
      rw [hnorm, mul_one] at heval
      apply eq_of_sub_eq_zero
      have htwo : (2 : ℝ) • (β.val - c • β'.val) = 0 := by
        linear_combination (norm := module) -heval
      exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
    have hcsq : c * c = 1 := by
      have h1 := hnorm
      rw [hlin, map_smul, map_smul, LinearMap.smul_apply, hnorm', smul_eq_mul, smul_eq_mul,
        mul_one] at h1
      exact h1
    rcases mul_self_eq_one_iff.mp hcsq with hc | hc
    · rw [hc, one_smul] at hlin
      exact Subtype.ext hlin
    · rw [hc, neg_one_smul] at hlin
      exfalso
      have hneg : β.val < 0 := hlin ▸ neg_lt_zero.mpr β'.property.2
      exact lt_asymm β.property.2 hneg
  · obtain ⟨u, i, rfl⟩ := ht
    have hu_root : cs.geometricRepresentation u (Finsupp.single i 1) ∈ cs.geometricRoots :=
      cs.mem_geometricRoots.mpr ⟨u, i, rfl⟩
    rcases cs.pos_or_neg_of_mem_geometricRoots hu_root with hpos | hneg
    · refine ⟨⟨cs.geometricRepresentation u (Finsupp.single i 1), hu_root, hpos⟩, ?_⟩
      exact Subtype.ext (reflectionOfPosRootFun_eq cs rfl)
    · have hroot' :
          cs.geometricRepresentation (u * cs.simple i) (Finsupp.single i 1) ∈ cs.geometricRoots :=
        cs.mem_geometricRoots.mpr ⟨u * cs.simple i, i, rfl⟩
      have hpos' : 0 < cs.geometricRepresentation (u * cs.simple i) (Finsupp.single i 1) := by
        rw [cs.geometricRepresentation_mul_simple_single]
        exact neg_pos.mpr hneg
      refine ⟨⟨cs.geometricRepresentation (u * cs.simple i) (Finsupp.single i 1),
        hroot', hpos'⟩, Subtype.ext ?_⟩
      rw [reflectionOfPosRootFun_eq cs rfl]
      simp [mul_assoc]

/-- Canonical bijection between the positive geometric roots `cs.posGeometricRoots` and the
reflections `{t : W // cs.IsReflection t}`, sending `u(αᵢ) ∈ cs.posGeometricRoots` to
`u * cs.simple i * u⁻¹`. -/
noncomputable def reflectionOfPosRoot : cs.posGeometricRoots ≃ {t : W // cs.IsReflection t} :=
  Equiv.ofBijective (reflectionOfPosRootFun cs) (reflectionOfPosRootFun_bijective cs)

/-- Characterization of `cs.reflectionOfPosRoot` on any orbit expression `β = u(αᵢ)`. -/
theorem reflectionOfPosRoot_coe_of_eq {β : cs.posGeometricRoots} {u : W} {i : B}
    (hβ : cs.geometricRepresentation u (Finsupp.single i 1) = β.val) :
    (cs.reflectionOfPosRoot β : W) = u * cs.simple i * u⁻¹ :=
  reflectionOfPosRootFun_eq cs hβ

/-- The reflection corresponding to the simple root `Finsupp.single i 1` is `cs.simple i`. -/
@[simp]
theorem reflectionOfPosRoot_single (i : B) :
    (cs.reflectionOfPosRoot ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ : W) =
      cs.simple i := by
  simpa using cs.reflectionOfPosRoot_coe_of_eq (u := 1) (i := i) (by simp)

/-- Every reflection `cs.reflectionOfPosRoot β` acts geometrically as the orthogonal reflection
across the positive root `β`. -/
theorem geometricRepresentation_reflectionOfPosRoot_apply
    (β : cs.posGeometricRoots) (x : B →₀ ℝ) :
    cs.geometricRepresentation (cs.reflectionOfPosRoot β : W) x =
      x - (2 * M.geometricForm β.val x) • β.val :=
  geometricRepresentation_reflectionOfPosRootFun_apply cs β x

private lemma leftInversions_mul_simple_of_not_isRightDescent {g : W} {i : B}
    (h : ¬ cs.IsRightDescent g i) :
    cs.leftInversions (g * cs.simple i) =
      insert (g * cs.simple i * g⁻¹) (cs.leftInversions g) := by
  have hle : cs.RightWeakLE g (g * cs.simple i) := by
    rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple]
    exact (cs.not_isRightDescent_iff.mp h).symm
  rw [cs.leftInversions_eq_union_of_rightWeakLE hle, inv_mul_cancel_left, cs.leftInversions_simple,
    Set.image_singleton, Set.union_comm, Set.singleton_union]

/-- Under `cs.reflectionOfPosRoot`, a positive geometric root `β` corresponds to a left reflection
inversion of `w` if and only if `β` lies in `cs.rootInversions w`. -/
theorem mem_leftInversions_reflectionOfPosRoot_iff (w : W) (β : cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot β : W) ∈ cs.leftInversions w ↔ β.val ∈ cs.rootInversions w := by
  induction hn : cs.length w generalizing w with
  | zero =>
    rw [cs.length_eq_zero_iff.mp hn]
    simp
  | succ n ih =>
    have hw1 : w ≠ 1 := mt cs.length_eq_zero_iff.mpr (by omega)
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
    set g := w * cs.simple i
    have hgw : w = g * cs.simple i := by simp [g]
    have hnot : ¬ cs.IsRightDescent g i :=
      cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    have hglen : cs.length g = n := by
      have hlen := cs.isRightDescent_iff.mp hi
      change cs.length g + 1 = cs.length w at hlen
      omega
    set β₀ : cs.posGeometricRoots :=
      ⟨cs.geometricRepresentation g (Finsupp.single i 1),
        (cs.geometricRepresentation_single_mem_posGeometricRoots_iff g i).mpr hnot⟩
    have htau0 : (cs.reflectionOfPosRoot β₀ : W) = g * cs.simple i * g⁻¹ :=
      cs.reflectionOfPosRoot_coe_of_eq rfl
    rw [hgw, leftInversions_mul_simple_of_not_isRightDescent cs hnot,
      cs.rootInversions_mul_simple_of_not_isRightDescent hnot, ← htau0,
      Set.mem_insert_iff, Set.mem_insert_iff]
    have heq_iff : (cs.reflectionOfPosRoot β : W) = (cs.reflectionOfPosRoot β₀ : W) ↔
        β.val = β₀.val :=
      ⟨fun h ↦ congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext h)),
       fun h ↦ congrArg Subtype.val (congrArg cs.reflectionOfPosRoot (Subtype.ext h))⟩
    exact or_congr heq_iff (ih g hglen)

/-- Canonical bijection between the geometric root inversions `cs.rootInversions w` and the left
reflection inversions `cs.leftInversions w`, obtained by restricting `cs.reflectionOfPosRoot`. -/
noncomputable def rootInversionsEquivLeftInversions (w : W) :
    cs.rootInversions w ≃ cs.leftInversions w where
  toFun β :=
    ⟨(cs.reflectionOfPosRoot ⟨β.val, cs.rootInversions_subset_posGeometricRoots w β.property⟩ : W),
      (cs.mem_leftInversions_reflectionOfPosRoot_iff w
        ⟨β.val, cs.rootInversions_subset_posGeometricRoots w β.property⟩).mpr β.property⟩
  invFun t :=
    let β := cs.reflectionOfPosRoot.symm ⟨t.val, cs.isReflection_of_mem_leftInversions t.property⟩
    ⟨β.val, (cs.mem_leftInversions_reflectionOfPosRoot_iff w β).mp (by simp [β])⟩
  left_inv β := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val (cs.reflectionOfPosRoot.symm_apply_apply
      ⟨β.val, cs.rootInversions_subset_posGeometricRoots w β.property⟩)
  right_inv t := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply
      ⟨t.val, cs.isReflection_of_mem_leftInversions t.property⟩)

/-- Coercion of `cs.rootInversionsEquivLeftInversions w β` to `W` agrees with
`cs.reflectionOfPosRoot`. -/
@[simp]
theorem rootInversionsEquivLeftInversions_apply_coe (w : W) (β : cs.rootInversions w) :
    (cs.rootInversionsEquivLeftInversions w β : W) =
      (cs.reflectionOfPosRoot ⟨β.val, cs.rootInversions_subset_posGeometricRoots w β.property⟩ :
          W) := (rfl)

/-- Coercion of `(cs.rootInversionsEquivLeftInversions w).symm t` to `B →₀ ℝ` agrees with
`cs.reflectionOfPosRoot.symm`. -/
@[simp]
theorem rootInversionsEquivLeftInversions_symm_apply_coe (w : W) (t : cs.leftInversions w) :
    ((cs.rootInversionsEquivLeftInversions w).symm t : B →₀ ℝ) =
      (cs.reflectionOfPosRoot.symm ⟨t.val, cs.isReflection_of_mem_leftInversions t.property⟩ :
        cs.posGeometricRoots).val := (rfl)

/-- Image form of the root-inversion bijection: `cs.leftInversions w` is the image of
`cs.rootInversions w` under `cs.reflectionOfPosRoot`. -/
theorem image_reflectionOfPosRoot_rootInversions (w : W) :
    (fun β : cs.posGeometricRoots ↦ (cs.reflectionOfPosRoot β : W)) ''
      {β : cs.posGeometricRoots | β.val ∈ cs.rootInversions w} = cs.leftInversions w := by
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨β, hβ, rfl⟩
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff w β).mpr hβ
  · let β := cs.reflectionOfPosRoot.symm ⟨t, cs.isReflection_of_mem_leftInversions ht⟩
    have hβ : (cs.reflectionOfPosRoot β : W) = t := by simp [β]
    exact ⟨β, (cs.mem_leftInversions_reflectionOfPosRoot_iff w β).mp (hβ.symm ▸ ht), hβ⟩

/-- Every element of a Coxeter group has finitely many geometric root inversions. -/
theorem finite_rootInversions (w : W) : (cs.rootInversions w).Finite := by
  have hfinL : Finite (cs.leftInversions w) := (cs.finite_leftInversions w).to_subtype
  have : Finite (cs.rootInversions w) :=
    Finite.of_equiv (cs.leftInversions w) (cs.rootInversionsEquivLeftInversions w).symm
  exact Set.toFinite (cs.rootInversions w)

/-- The number of geometric root inversions of `w` equals its Coxeter length `cs.length w`. -/
@[simp]
theorem ncard_rootInversions (w : W) : (cs.rootInversions w).ncard = cs.length w := by
  rw [← cs.ncard_leftInversions w]
  exact Set.ncard_congr (fun β hβ ↦ (cs.rootInversionsEquivLeftInversions w ⟨β, hβ⟩).val)
    (fun β hβ ↦ (cs.rootInversionsEquivLeftInversions w ⟨β, hβ⟩).property)
    (fun β₁ β₂ h₁ h₂ heq ↦ congrArg Subtype.val
      ((cs.rootInversionsEquivLeftInversions w).injective (Subtype.ext heq)))
    (fun t ht ↦ ⟨((cs.rootInversionsEquivLeftInversions w).symm ⟨t, ht⟩).val,
      ((cs.rootInversionsEquivLeftInversions w).symm ⟨t, ht⟩).property,
      congrArg Subtype.val ((cs.rootInversionsEquivLeftInversions w).apply_symm_apply ⟨t, ht⟩)⟩)

/-- Characterization of the right weak order by inclusion of geometric root inversion sets. -/
theorem rightWeakLE_iff_rootInversions_subset {u w : W} :
    cs.RightWeakLE u w ↔ cs.rootInversions u ⊆ cs.rootInversions w := by
  rw [cs.rightWeakLE_iff_leftInversions_subset]
  refine ⟨fun hsub β hβ ↦ ?_, fun hsub t ht ↦ ?_⟩
  · let β' : cs.posGeometricRoots := ⟨β, cs.rootInversions_subset_posGeometricRoots u hβ⟩
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff w β').mp
      (hsub ((cs.mem_leftInversions_reflectionOfPosRoot_iff u β').mpr hβ))
  · let β' : cs.posGeometricRoots :=
      cs.reflectionOfPosRoot.symm ⟨t, cs.isReflection_of_mem_leftInversions ht⟩
    have hβ' : (cs.reflectionOfPosRoot β' : W) = t := by simp [β']
    rw [← hβ'] at ht ⊢
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff w β').mpr
      (hsub ((cs.mem_leftInversions_reflectionOfPosRoot_iff u β').mp ht))

/-- An element of a Coxeter group is uniquely determined by its set of geometric root inversions. -/
theorem rootInversions_injective : Function.Injective cs.rootInversions := fun _ _ h ↦
  (cs.rightWeakLE_iff_rootInversions_subset.mpr h.le).antisymm
    (cs.rightWeakLE_iff_rootInversions_subset.mpr h.ge)

/-- When `W` and `B` are finite, the set of geometric roots `cs.geometricRoots` is finite. -/
theorem finite_geometricRoots [Finite W] [Finite B] : cs.geometricRoots.Finite := by
  have hsurj : cs.geometricRoots =
      Set.range (fun p : W × B ↦ cs.geometricRepresentation p.1 (Finsupp.single p.2 1)) := by
    ext v; simp [cs.mem_geometricRoots, Prod.exists]
  rw [hsurj]
  exact Set.finite_range _

/-- When `W` and `B` are finite, the set of positive geometric roots `cs.posGeometricRoots` is
finite. -/
theorem finite_posGeometricRoots [Finite W] [Finite B] : cs.posGeometricRoots.Finite :=
  cs.finite_geometricRoots.subset cs.posGeometricRoots_subset_geometricRoots

/-- Finite chamber covering: when `W` and `B` are finite, the closed Coxeter chambers `cs.chamber w`
cover the entire dual space `Module.Dual ℝ (B →₀ ℝ)`. -/
theorem iUnion_chamber_eq_univ [Finite W] [Finite B] :
    (⋃ w : W, cs.chamber w) = Set.univ := by
  classical
  have hfin : cs.posGeometricRoots.Finite := cs.finite_posGeometricRoots
  let P : Finset (B →₀ ℝ) := hfin.toFinset
  let sumPos : B →₀ ℝ := ∑ β ∈ P, β
  have hrefl_sum (i : B) :
      M.geometricReflection i sumPos = sumPos - (2 : ℝ) • Finsupp.single i 1 := by
    have hiP : Finsupp.single i 1 ∈ P := hfin.mem_toFinset.mpr (cs.single_mem_posGeometricRoots i)
    have hsplit : sumPos = Finsupp.single i 1 + ∑ β ∈ P.erase (Finsupp.single i 1), β :=
      (Finset.add_sum_erase P id hiP).symm
    have hbij : ∑ β ∈ P.erase (Finsupp.single i 1), M.geometricReflection i β =
        ∑ β ∈ P.erase (Finsupp.single i 1), β := by
      refine Finset.sum_bij (fun β _ ↦ M.geometricReflection i β) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro β hβ
        obtain ⟨hne, hβP⟩ := Finset.mem_erase.mp hβ
        have hmem := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo
          ⟨hfin.mem_toFinset.mp hβP, hne⟩
        exact Finset.mem_erase.mpr ⟨hmem.2, hfin.mem_toFinset.mpr hmem.1⟩
      · intro β₁ h₁ β₂ h₂ heq
        have hinv (v : B →₀ ℝ) : M.geometricReflection i (M.geometricReflection i v) = v :=
          LinearMap.congr_fun (M.geometricReflection_mul_self i) v
        rw [← hinv β₁, heq, hinv β₂]
      · intro γ hγ
        obtain ⟨hne, hγP⟩ := Finset.mem_erase.mp hγ
        have hmem := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo
          ⟨hfin.mem_toFinset.mp hγP, hne⟩
        refine ⟨M.geometricReflection i γ,
          Finset.mem_erase.mpr ⟨hmem.2, hfin.mem_toFinset.mpr hmem.1⟩, ?_⟩
        exact LinearMap.congr_fun (M.geometricReflection_mul_self i) γ
    calc
      M.geometricReflection i sumPos
          = M.geometricReflection i (Finsupp.single i 1) +
              ∑ β ∈ P.erase (Finsupp.single i 1), M.geometricReflection i β := by
            conv_lhs => rw [hsplit]
            rw [map_add, map_sum]
      _ = -Finsupp.single i 1 + ∑ β ∈ P.erase (Finsupp.single i 1), β := by
            rw [M.geometricReflection_apply_single_self, hbij]
      _ = -Finsupp.single i 1 + (sumPos - Finsupp.single i 1) := by
            have hsub : ∑ β ∈ P.erase (Finsupp.single i 1), β = sumPos - Finsupp.single i 1 :=
              eq_sub_of_add_eq' hsplit.symm
            rw [hsub]
      _ = sumPos - (2 : ℝ) • Finsupp.single i 1 := by module
  ext φ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := Finite.exists_max (fun w : W ↦ φ (cs.geometricRepresentation w sumPos))
  refine ⟨u, cs.mem_chamber_iff.mpr fun i ↦ ?_⟩
  have hcmp : φ (cs.geometricRepresentation (u * cs.simple i) sumPos) ≤
      φ (cs.geometricRepresentation u sumPos) := hu (u * cs.simple i)
  have hcalc : φ (cs.geometricRepresentation (u * cs.simple i) sumPos) =
      φ (cs.geometricRepresentation u sumPos) -
        2 * φ (cs.geometricRepresentation u (Finsupp.single i 1)) := by
    rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple, hrefl_sum,
      map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
  linarith

end RootInversionBijection

/-! ### Half-space convexity of weak-order chamber intervals -/

section ChamberIntervals

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Half-space convexity of weak-order chamber intervals: in a finite Coxeter system with `B`
finite, for any `a, b : W` satisfying `cs.RightWeakLE a b`, the union of the closed chambers
`cs.chamber u` over `{u : W | cs.RightWeakLE a u ∧ cs.RightWeakLE u b}`
equals the intersection of the closed half-spaces `{φ | φ β ≤ 0}` for `β ∈ cs.rootInversions a`
and `{φ | 0 ≤ φ β}` for `β ∈ cs.posGeometricRoots \ cs.rootInversions b`. -/
theorem biUnion_chamber_rightWeakIcc [Finite W] [Finite B] {a b : W} (hab : cs.RightWeakLE a b) :
    (⋃ u ∈ {u : W | cs.RightWeakLE a u ∧ cs.RightWeakLE u b}, cs.chamber u) =
      {φ : Module.Dual ℝ (B →₀ ℝ) |
        (∀ β ∈ cs.rootInversions a, φ β ≤ 0) ∧
        (∀ β ∈ cs.posGeometricRoots \ cs.rootInversions b, 0 ≤ φ β)} := by
  classical
  ext φ
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sdiff]
  refine ⟨?_, fun ⟨hφ_le, hφ_ge⟩ ↦ ?_⟩
  · rintro ⟨u, ⟨hau, hub⟩, hφu⟩
    have hsub_au := cs.rightWeakLE_iff_rootInversions_subset.mp hau
    have hsub_ub := cs.rightWeakLE_iff_rootInversions_subset.mp hub
    refine ⟨fun β hβa ↦ cs.apply_le_zero_of_mem_chamber_of_mem_rootInversions hφu (hsub_au hβa),
      fun β ⟨hβpos, hβnotb⟩ ↦ cs.apply_nonneg_of_mem_chamber_of_notMem_rootInversions hφu hβpos
        (fun hβu ↦ hβnotb (hsub_ub hβu))⟩
  · have hsub_ab : cs.rootInversions a ⊆ cs.rootInversions b :=
      cs.rightWeakLE_iff_rootInversions_subset.mp hab
    let ψ₀ : Module.Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))
    have hψ₀ : ψ₀ ∈ cs.openFundamentalChamber := fun i ↦ by simp [ψ₀]
    let q : Module.Dual ℝ (B →₀ ℝ) := cs.dualRepresentation a ψ₀
    have hqa : q ∈ cs.openChamber a := ⟨ψ₀, hψ₀, rfl⟩
    have hq_neg : ∀ β ∈ cs.rootInversions a, q β < 0 :=
      fun β hβ ↦ cs.apply_lt_zero_of_mem_openChamber_of_mem_rootInversions hqa hβ
    have hq_pos : ∀ β ∈ cs.posGeometricRoots, β ∉ cs.rootInversions b → 0 < q β :=
      fun β hβpos hnotb ↦ cs.apply_pos_of_mem_openChamber_of_notMem_rootInversions hqa hβpos
        (fun hβa ↦ hnotb (hsub_ab hβa))
    have hfin : cs.posGeometricRoots.Finite := cs.finite_posGeometricRoots
    let S : Finset (B →₀ ℝ) := hfin.toFinset.filter (fun β ↦ φ β ≠ 0)
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ β ∈ S, ε * |q β| < |φ β| := by
      rcases S.eq_empty_or_nonempty with hS | hS
      · exact ⟨1, one_pos, by simp [hS]⟩
      · let m : ℝ := S.inf' hS (fun β ↦ |φ β|)
        let Mq : ℝ := S.sup' hS (fun β ↦ |q β|)
        have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).mpr fun β hβ ↦
          abs_pos.mpr (Finset.mem_filter.mp hβ).2
        obtain ⟨β₀, hβ₀⟩ := hS
        have hMq_nonneg : 0 ≤ Mq :=
          (abs_nonneg (q β₀)).trans (Finset.le_sup' (fun β ↦ |q β|) hβ₀)
        have hden_pos : 0 < 2 + 2 * Mq := by linarith
        refine ⟨m / (2 + 2 * Mq), div_pos hm_pos hden_pos, fun β hβ ↦ ?_⟩
        have hm_le : m ≤ |φ β| := Finset.inf'_le (fun γ ↦ |φ γ|) hβ
        have hq_le : |q β| ≤ Mq := Finset.le_sup' (fun γ ↦ |q γ|) hβ
        have hnum_lt : m * |q β| < |φ β| * (2 + 2 * Mq) := by
          have h1 : m * |q β| ≤ m * Mq := mul_le_mul_of_nonneg_left hq_le hm_pos.le
          have h2 : m * Mq < m * (2 + 2 * Mq) := by nlinarith
          have h3 : m * (2 + 2 * Mq) ≤ |φ β| * (2 + 2 * Mq) :=
            mul_le_mul_of_nonneg_right hm_le hden_pos.le
          linarith
        exact (div_mul_eq_mul_div m (2 + 2 * Mq) |q β|).symm ▸
          (div_lt_iff₀ hden_pos).mpr hnum_lt
    obtain ⟨ε, hε_pos, hε_bound⟩ := hex_eps
    let φε : Module.Dual ℝ (B →₀ ℝ) := φ + ε • q
    have hφε_apply (x : B →₀ ℝ) : φε x = φ x + ε * q x := by
      simp [φε, smul_eq_mul]
    have hcov : φε ∈ ⋃ u : W, cs.chamber u := by
      rw [cs.iUnion_chamber_eq_univ]
      exact Set.mem_univ φε
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcov
    have hau : cs.RightWeakLE a u := by
      rw [cs.rightWeakLE_iff_rootInversions_subset]
      intro β hβa
      by_contra hnotu
      have hpos := cs.rootInversions_subset_posGeometricRoots a hβa
      have hge := cs.apply_nonneg_of_mem_chamber_of_notMem_rootInversions hu hpos hnotu
      have hlt : φε β < 0 := by
        rw [hφε_apply]
        linarith [hφ_le β hβa, mul_neg_of_pos_of_neg hε_pos (hq_neg β hβa)]
      linarith
    have hub : cs.RightWeakLE u b := by
      rw [cs.rightWeakLE_iff_rootInversions_subset]
      intro β hβu
      by_contra hnotb
      have hpos := cs.rootInversions_subset_posGeometricRoots u hβu
      have hle := cs.apply_le_zero_of_mem_chamber_of_mem_rootInversions hu hβu
      have hgt : 0 < φε β := by
        rw [hφε_apply]
        linarith [hφ_ge β ⟨hpos, hnotb⟩, mul_pos hε_pos (hq_pos β hpos hnotb)]
      linarith
    refine ⟨u, ⟨hau, hub⟩, cs.mem_chamber_iff.mpr fun i ↦ ?_⟩
    set γ := cs.geometricRepresentation u (Finsupp.single i 1)
    by_cases h0 : φ γ = 0
    · linarith
    · have hγ_root : γ ∈ cs.geometricRoots := cs.mem_geometricRoots.mpr ⟨u, i, rfl⟩
      have hbound : ε * |q γ| < |φ γ| := by
        rcases cs.pos_or_neg_of_mem_geometricRoots hγ_root with hγpos | hγneg
        · exact hε_bound γ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hγ_root, hγpos⟩, h0⟩)
        · have hmγ_pos : -γ ∈ cs.posGeometricRoots :=
            ⟨cs.neg_mem_geometricRoots_iff.mpr hγ_root, neg_pos.mpr hγneg⟩
          have hm0 : φ (-γ) ≠ 0 := by simpa [map_neg] using h0
          have hb := hε_bound (-γ) (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hmγ_pos, hm0⟩)
          simpa [map_neg] using hb
      have hφε_ge : 0 ≤ φε γ := cs.mem_chamber_iff.mp hu i
      by_contra! hneg
      have habs_φ : |φ γ| = -φ γ := abs_of_neg hneg
      have hq_le_abs : q γ ≤ |q γ| := le_abs_self (q γ)
      have hlt : φε γ < 0 := by
        rw [hφε_apply]
        have hmul : ε * q γ ≤ ε * |q γ| := mul_le_mul_of_nonneg_left hq_le_abs hε_pos.le
        linarith
      linarith

end ChamberIntervals

/-! ### Non-vacuity witness on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- On the nontrivial Coxeter group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`, the simple reflection `s₀ = cs.simple 0` has a nonempty root
inversion set while `cs.rootInversions 1 = ∅`, and there exists a linear functional
`φ : Module.Dual ℝ (Fin 2 →₀ ℝ)` lying in `cs.chamber s₀` outside `cs.fundamentalChamber`. -/
theorem exists_mem_chamber_and_notMem_fundamentalChamber_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ (s₀ : Equiv.Perm (Fin 3)) (φ : Module.Dual ℝ (Fin 2 →₀ ℝ)),
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      (cs.rootInversions s₀).Nonempty ∧
      cs.rootInversions 1 = ∅ ∧
      φ ∈ cs.chamber s₀ ∧
      φ ∉ cs.fundamentalChamber := by
  let cs := TauCeti.permCoxeterSystem 3
  let s₀ : Equiv.Perm (Fin 3) := cs.simple 0
  have hinv_nonempty : (cs.rootInversions s₀).Nonempty := by
    refine ⟨Finsupp.single 0 1, ?_⟩
    rw [cs.mem_rootInversions]
    refine ⟨cs.single_mem_posGeometricRoots 0, ?_⟩
    rw [show s₀⁻¹ = cs.simple 0 from cs.inv_simple 0, cs.geometricRepresentation_simple,
      (CoxeterMatrix.A 2).geometricReflection_apply_single_self, cs.neg_mem_negGeometricRoots_iff]
    exact cs.single_mem_posGeometricRoots 0
  let ψ : Module.Dual ℝ (Fin 2 →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : Fin 2 ↦ (1 : ℝ))
  have hψ : ψ ∈ cs.fundamentalChamber := fun i ↦ by simp [ψ]
  let φ : Module.Dual ℝ (Fin 2 →₀ ℝ) := cs.dualRepresentation s₀ ψ
  have hφ_chamber : φ ∈ cs.chamber s₀ := ⟨ψ, hψ, rfl⟩
  have hφ_not_fund : φ ∉ cs.fundamentalChamber := fun hfund ↦ by
    have hge : 0 ≤ φ (Finsupp.single 0 1) := hfund 0
    have hval : φ (Finsupp.single 0 1) = -1 := by
      simp [φ, s₀, ψ, (CoxeterMatrix.A 2).geometricReflection_apply_single_self]
    linarith
  exact ⟨s₀, φ, inferInstance, hinv_nonempty, cs.rootInversions_one, hφ_chamber, hφ_not_fund⟩

end NonVacuity

end CoxeterSystem

end
