module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Closure
public import Mathlib.Order.Setoid.Basic

/-!
# Pawlak Approximation Spaces, Product Indiscernibility, and Three-Valued Rough Membership

This module develops reusable order-theoretic and set-theoretic foundations for **Pawlak rough set
theory** (Pawlak 1982) and **$n$-ary product approximation spaces** (Sheeja 2021) directly on
Mathlib's canonical equivalence-relation carrier `Setoid U`:

1. **Pawlak approximations, boundary, and crisp sets (`PaperLib.Setoid.lowerApprox`,
   `PaperLib.Setoid.upperApprox`, `PaperLib.Setoid.roughBoundary`, `PaperLib.Setoid.IsCrisp`)**:
   equivalence-class characterizations via `PaperLib.Setoid.equivClass`, sandwiching, monotonicity,
   De Morgan duality, preservation of arbitrary intersections/unions, one-way dual inclusions with
   strict-inequality witnesses on `Bool`, $\mathbf{S5}$ idempotence and cross-absorption, the
   five-way `List.TFAE` characterization and complete Boolean closure of `PaperLib.Setoid.IsCrisp`,
   bundled `ClosureOperator` instances on `Set U` and `(Set U)ᵒᵈ`, and refinement/coarsening laws
   across the `Setoid U` complete lattice.
2. **Three-valued rough membership (`PaperLib.Setoid.roughMembership`,
   `PaperLib.Setoid.quotientRoughMembership`)**: level-set characterizations into `Fin 3`,
   indiscernibility invariance and descent to `Quotient s → Fin 3`, rough-equality classification,
   sharp lattice inequalities (with `Bool` strictness witnesses and exact equality when one operand
   is crisp), Kleene reversal via `Fin.rev`, and bi-Heyting pseudocomplement/supplement modalities
   on `Fin 3`.
3. **Product approximation spaces and quotient tuple relations (`PaperLib.Setoid.piSetoid`,
   `PaperLib.Setoid.powSetoid`, `PaperLib.Setoid.quotientLowerRel`,
   `PaperLib.Setoid.quotientUpperRel`)**: unconditional Cartesian box factorization for arbitrary
   indexed products and `Fin n → U`, `Finset.univ.inf` rough-membership factorization on boxes,
   crispness of nonempty boxes, and pullback/equality characterizations of quotient $n$-ary
   relations on `Fin n → Quotient s`.
4. **Two-point splitting realization (`PaperLib.Setoid.fstSetoid`,
   `PaperLib.Setoid.roughPairLift`)**: simultaneous realization of every nested pair `R₁ ⊆ R₂` of
   $n$-ary relations (`[NeZero n]`) as the lower and upper approximations of a single lifted
   relation on `Fin n → U × Bool`, together with the `n = 0` vacuous-quantification sharpness
   counterexample on `![]`.

## Main definitions

- `PaperLib.Setoid.equivClass`, `PaperLib.Setoid.lowerApprox`, `PaperLib.Setoid.upperApprox`,
  `PaperLib.Setoid.roughBoundary`, `PaperLib.Setoid.IsCrisp`
- `PaperLib.Setoid.upperClosureOperator`, `PaperLib.Setoid.lowerInteriorOperator`
- `PaperLib.Setoid.roughMembership`, `PaperLib.Setoid.quotientRoughMembership`
- `PaperLib.Setoid.piSetoid`, `PaperLib.Setoid.powSetoid`, `PaperLib.Setoid.quotientLowerRel`,
  `PaperLib.Setoid.quotientUpperRel`
- `PaperLib.Setoid.fstSetoid`, `PaperLib.Setoid.fstSetoidQuotientEquiv`,
  `PaperLib.Setoid.roughPairLift`

## Main results

- `PaperLib.Setoid.isCrisp_tfae`
- `PaperLib.Setoid.roughMembership_eq_iff`, `PaperLib.Setoid.roughMembership_compl`
- `PaperLib.Setoid.powSetoid_lowerApprox_pi_univ`, `PaperLib.Setoid.powSetoid_upperApprox_pi_univ`
- `PaperLib.Setoid.mem_upperApprox_roughPairLift_iff`,
  `PaperLib.Setoid.mem_lowerApprox_roughPairLift_iff`,
  `PaperLib.Setoid.vecEmpty_mem_lowerApprox_roughPairLift_zero`

## References

- Z. Pawlak, *Rough sets*, International Journal of Computer and Information Sciences **11**(5)
  (1982), 341–356, DOI `10.1007/bf01001956`.
* José Luis Castiglioni, Rodolfo C. Ertola-Biraben, *Rough sets semantics for the three-valued
  extension of first-order Priest's da Costa logic*, arXiv:2505.09302 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Setoid

/-! ### 1. Pawlak lower and upper approximations, boundary, and crisp sets -/

section PawlakApproximations

variable {U : Type*}

/-- The `s`-indiscernibility (equivalence) class `[u]_s = {x | s u x}` of `u : U`. -/
@[expose]
def equivClass (s : Setoid U) (u : U) : Set U :=
  {x | s u x}

/-- Definitional formula for `PaperLib.Setoid.equivClass`. -/
theorem equivClass_def (s : Setoid U) (u : U) : equivClass s u = {x | s u x} :=
  rfl

/-- Membership in `equivClass s u` unfolds to `s u x`. -/
@[simp, grind =]
theorem mem_equivClass {s : Setoid U} {u x : U} : x ∈ equivClass s u ↔ s u x :=
  Iff.rfl

/-- Every element belongs to its own `s`-equivalence class. -/
theorem self_mem_equivClass (s : Setoid U) (u : U) : u ∈ equivClass s u :=
  s.refl u

/-- Every `s`-equivalence class is nonempty. -/
theorem equivClass_nonempty (s : Setoid U) (u : U) : (equivClass s u).Nonempty :=
  ⟨u, self_mem_equivClass s u⟩

/-- Two elements have the same `s`-equivalence class if and only if they are `s`-related. -/
theorem equivClass_eq_iff {s : Setoid U} {u v : U} :
    equivClass s u = equivClass s v ↔ s u v :=
  ⟨fun h ↦ (Set.ext_iff.mp h v).mpr (s.refl v),
    fun h ↦ Set.ext fun _ ↦ ⟨s.trans (s.symm h), s.trans h⟩⟩

/-- Pawlak's lower approximation of `X : Set U` with respect to `s : Setoid U`, consisting of all
elements `u` whose entire `s`-indiscernibility class lies in `X`. -/
@[expose]
def lowerApprox (s : Setoid U) (X : Set U) : Set U :=
  {u | ∀ x, s u x → x ∈ X}

/-- Pawlak's upper approximation of `X : Set U` with respect to `s : Setoid U`, consisting of all
elements `u` whose `s`-indiscernibility class meets `X`. -/
@[expose]
def upperApprox (s : Setoid U) (X : Set U) : Set U :=
  {u | ∃ x ∈ X, s u x}

/-- Pawlak's rough boundary `upperApprox s X \ lowerApprox s X` of `X : Set U`. -/
@[expose]
def roughBoundary (s : Setoid U) (X : Set U) : Set U :=
  upperApprox s X \ lowerApprox s X

/-- A subset `X : Set U` is `s`-crisp (or `s`-definable) if membership in `X` is invariant across
`s`-indiscernible elements. -/
@[expose]
def IsCrisp (s : Setoid U) (X : Set U) : Prop :=
  ∀ ⦃u x : U⦄, s u x → (u ∈ X ↔ x ∈ X)

/-- Definitional formula for `PaperLib.Setoid.lowerApprox`. -/
theorem lowerApprox_def (s : Setoid U) (X : Set U) :
    lowerApprox s X = {u | ∀ x, s u x → x ∈ X} :=
  rfl

/-- Definitional formula for `PaperLib.Setoid.upperApprox`. -/
theorem upperApprox_def (s : Setoid U) (X : Set U) :
    upperApprox s X = {u | ∃ x ∈ X, s u x} :=
  rfl

/-- Definitional formula for `PaperLib.Setoid.roughBoundary`. -/
theorem roughBoundary_def (s : Setoid U) (X : Set U) :
    roughBoundary s X = upperApprox s X \ lowerApprox s X :=
  rfl

/-- Definitional formula for `PaperLib.Setoid.IsCrisp`. -/
theorem isCrisp_def (s : Setoid U) (X : Set U) :
    IsCrisp s X = ∀ ⦃u x : U⦄, s u x → (u ∈ X ↔ x ∈ X) :=
  rfl

/-- Membership characterization for `PaperLib.Setoid.lowerApprox`. -/
@[simp, grind =]
theorem mem_lowerApprox {s : Setoid U} {X : Set U} {u : U} :
    u ∈ lowerApprox s X ↔ ∀ x, s u x → x ∈ X :=
  Iff.rfl

/-- Membership characterization for `PaperLib.Setoid.upperApprox`. -/
@[simp, grind =]
theorem mem_upperApprox {s : Setoid U} {X : Set U} {u : U} :
    u ∈ upperApprox s X ↔ ∃ x ∈ X, s u x :=
  Iff.rfl

/-- Membership characterization for `PaperLib.Setoid.roughBoundary`. -/
@[simp, grind =]
theorem mem_roughBoundary {s : Setoid U} {X : Set U} {u : U} :
    u ∈ roughBoundary s X ↔ u ∈ upperApprox s X ∧ u ∉ lowerApprox s X :=
  Iff.rfl

/-- Unfolding equivalence for `PaperLib.Setoid.IsCrisp`. -/
@[grind =]
theorem isCrisp_iff {s : Setoid U} {X : Set U} :
    IsCrisp s X ↔ ∀ ⦃u x : U⦄, s u x → (u ∈ X ↔ x ∈ X) :=
  Iff.rfl

/-- An element `u` belongs to `lowerApprox s X` iff its equivalence class is contained in `X`. -/
theorem mem_lowerApprox_iff_equivClass_subset {s : Setoid U} {X : Set U} {u : U} :
    u ∈ lowerApprox s X ↔ equivClass s u ⊆ X :=
  Iff.rfl

/-- An element `u` belongs to `upperApprox s X` iff its equivalence class intersects `X`. -/
theorem mem_upperApprox_iff_equivClass_inter_nonempty {s : Setoid U} {X : Set U} {u : U} :
    u ∈ upperApprox s X ↔ (equivClass s u ∩ X).Nonempty :=
  ⟨fun ⟨x, hxX, hux⟩ ↦ ⟨x, hux, hxX⟩, fun ⟨x, hux, hxX⟩ ↦ ⟨x, hxX, hux⟩⟩

/-- The upper approximation is the union of equivalence classes of elements of `X`. -/
theorem upperApprox_eq_biUnion_equivClass (s : Setoid U) (X : Set U) :
    upperApprox s X = ⋃ x ∈ X, equivClass s x := by
  ext u
  simp [Setoid.comm']

/-- Contractivity: `lowerApprox s X` is contained in `X`. -/
theorem lowerApprox_subset (s : Setoid U) (X : Set U) : lowerApprox s X ⊆ X :=
  fun u hu ↦ hu u (s.refl u)

/-- Extensivity: `X` is contained in `upperApprox s X`. -/
theorem subset_upperApprox (s : Setoid U) (X : Set U) : X ⊆ upperApprox s X :=
  fun u hu ↦ ⟨u, hu, s.refl u⟩

/-- Lower approximation is contained in upper approximation. -/
theorem lowerApprox_subset_upperApprox (s : Setoid U) (X : Set U) :
    lowerApprox s X ⊆ upperApprox s X :=
  (lowerApprox_subset s X).trans (subset_upperApprox s X)

/-- Lower approximation of the empty set is empty. -/
@[simp, grind =]
theorem lowerApprox_empty (s : Setoid U) : lowerApprox s ∅ = ∅ :=
  Set.eq_empty_of_subset (lowerApprox_subset s ∅) rfl

/-- Upper approximation of the empty set is empty. -/
@[simp, grind =]
theorem upperApprox_empty (s : Setoid U) : upperApprox s ∅ = ∅ := by
  ext u
  simp

/-- Lower approximation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem lowerApprox_univ (s : Setoid U) : lowerApprox s Set.univ = Set.univ := by
  ext u
  simp

/-- Upper approximation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem upperApprox_univ (s : Setoid U) : upperApprox s Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_upperApprox s Set.univ)

/-- The rough boundary of the empty set is empty. -/
@[simp, grind =]
theorem roughBoundary_empty (s : Setoid U) : roughBoundary s ∅ = ∅ := by
  simp [roughBoundary_def]

/-- The rough boundary of `Set.univ` is empty. -/
@[simp, grind =]
theorem roughBoundary_univ (s : Setoid U) : roughBoundary s Set.univ = ∅ := by
  simp [roughBoundary_def]

/-- `lowerApprox s` is monotone with respect to subset inclusion. -/
theorem lowerApprox_mono (s : Setoid U) : Monotone (lowerApprox s) :=
  fun _ _ hXY _ hu x hux ↦ hXY (hu x hux)

/-- `upperApprox s` is monotone with respect to subset inclusion. -/
theorem upperApprox_mono (s : Setoid U) : Monotone (upperApprox s) :=
  fun _ _ hXY _ ⟨x, hx, hux⟩ ↦ ⟨x, hXY hx, hux⟩

/-- De Morgan duality for lower approximation: `lowerApprox s Xᶜ = (upperApprox s X)ᶜ`. -/
theorem lowerApprox_compl (s : Setoid U) (X : Set U) :
    lowerApprox s Xᶜ = (upperApprox s X)ᶜ := by
  ext u
  simp only [mem_lowerApprox, Set.mem_compl_iff, mem_upperApprox, not_exists, not_and]
  exact ⟨fun h x hx hux ↦ h x hux hx, fun h x hux hx ↦ h x hx hux⟩

/-- De Morgan duality for upper approximation: `upperApprox s Xᶜ = (lowerApprox s X)ᶜ`. -/
theorem upperApprox_compl (s : Setoid U) (X : Set U) :
    upperApprox s Xᶜ = (lowerApprox s X)ᶜ := by
  rw [← compl_compl (upperApprox s Xᶜ), ← lowerApprox_compl s, compl_compl]

/-- The rough boundary is invariant under set complementation. -/
@[simp, grind =]
theorem roughBoundary_compl (s : Setoid U) (X : Set U) :
    roughBoundary s Xᶜ = roughBoundary s X := by
  ext u
  simp [lowerApprox_compl, upperApprox_compl, and_comm]

/-- Lower approximation distributes over binary intersections. -/
theorem lowerApprox_inter (s : Setoid U) (X Y : Set U) :
    lowerApprox s (X ∩ Y) = lowerApprox s X ∩ lowerApprox s Y := by
  ext u
  simp [forall_and]

/-- Lower approximation distributes over arbitrary set-indexed intersections. -/
theorem lowerApprox_sInter (s : Setoid U) (𝒜 : Set (Set U)) :
    lowerApprox s (⋂₀ 𝒜) = ⋂ X ∈ 𝒜, lowerApprox s X := by
  ext u
  simp only [mem_lowerApprox, Set.mem_sInter, Set.mem_iInter]
  exact ⟨fun h X hX x hux ↦ h x hux X hX, fun h x hux X hX ↦ h X hX x hux⟩

/-- Lower approximation distributes over arbitrary family-indexed intersections. -/
theorem lowerApprox_iInter {ι : Sort*} (s : Setoid U) (f : ι → Set U) :
    lowerApprox s (⋂ i, f i) = ⋂ i, lowerApprox s (f i) := by
  ext u
  simp only [mem_lowerApprox, Set.mem_iInter]
  exact ⟨fun h i x hux ↦ h x hux i, fun h x hux i ↦ h i x hux⟩

/-- Upper approximation distributes over binary unions. -/
theorem upperApprox_union (s : Setoid U) (X Y : Set U) :
    upperApprox s (X ∪ Y) = upperApprox s X ∪ upperApprox s Y := by
  ext u
  simp only [mem_upperApprox, Set.mem_union]
  exact ⟨fun ⟨x, hx, hux⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hux⟩) (fun h ↦ Or.inr ⟨x, h, hux⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hux⟩ ↦ ⟨x, Or.inl hx, hux⟩)
      (fun ⟨x, hx, hux⟩ ↦ ⟨x, Or.inr hx, hux⟩)⟩

/-- Upper approximation distributes over arbitrary set-indexed unions. -/
theorem upperApprox_sUnion (s : Setoid U) (𝒜 : Set (Set U)) :
    upperApprox s (⋃₀ 𝒜) = ⋃ X ∈ 𝒜, upperApprox s X := by
  ext u
  simp only [mem_upperApprox, Set.mem_sUnion, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨X, hX, hxX⟩, hux⟩ ↦ ⟨X, hX, x, hxX, hux⟩,
    fun ⟨X, hX, x, hxX, hux⟩ ↦ ⟨x, ⟨X, hX, hxX⟩, hux⟩⟩

/-- Upper approximation distributes over arbitrary family-indexed unions. -/
theorem upperApprox_iUnion {ι : Sort*} (s : Setoid U) (f : ι → Set U) :
    upperApprox s (⋃ i, f i) = ⋃ i, upperApprox s (f i) := by
  ext u
  simp only [mem_upperApprox, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, hux⟩ ↦ ⟨i, x, hxi, hux⟩, fun ⟨i, x, hxi, hux⟩ ↦ ⟨x, ⟨i, hxi⟩, hux⟩⟩

/-- Superadditivity of lower approximation over binary unions. -/
theorem lowerApprox_union_subset (s : Setoid U) (X Y : Set U) :
    lowerApprox s X ∪ lowerApprox s Y ⊆ lowerApprox s (X ∪ Y) :=
  Set.union_subset (lowerApprox_mono s Set.subset_union_left)
    (lowerApprox_mono s Set.subset_union_right)

/-- Submultiplicativity of upper approximation over binary intersections. -/
theorem upperApprox_inter_subset (s : Setoid U) (X Y : Set U) :
    upperApprox s (X ∩ Y) ⊆ upperApprox s X ∩ upperApprox s Y :=
  Set.subset_inter (upperApprox_mono s Set.inter_subset_left)
    (upperApprox_mono s Set.inter_subset_right)

/-- Concrete witness on `Bool` with `⊤ : Setoid Bool` showing that `lowerApprox` does not
distribute over binary unions in general. -/
theorem top_lowerApprox_union_ne_bool :
    lowerApprox (⊤ : Setoid Bool) ({false} ∪ {true}) ≠
      lowerApprox (⊤ : Setoid Bool) {false} ∪ lowerApprox (⊤ : Setoid Bool) {true} := by
  intro h
  have hmem : true ∈ lowerApprox (⊤ : Setoid Bool) ({false} ∪ {true}) := by
    intro x _
    cases x <;> simp
  rw [h] at hmem
  rcases hmem with hfalse | htrue
  · exact Bool.false_ne_true (hfalse true trivial).symm
  · exact Bool.false_ne_true (htrue false trivial)

/-- Concrete witness on `Bool` with `⊤ : Setoid Bool` showing that `upperApprox` does not
distribute over binary intersections in general. -/
theorem top_upperApprox_inter_ne_bool :
    upperApprox (⊤ : Setoid Bool) ({false} ∩ {true}) ≠
      upperApprox (⊤ : Setoid Bool) {false} ∩ upperApprox (⊤ : Setoid Bool) {true} := by
  intro h
  have hmem : true ∈ upperApprox (⊤ : Setoid Bool) {false} ∩
      upperApprox (⊤ : Setoid Bool) {true} :=
    ⟨⟨false, rfl, trivial⟩, ⟨true, rfl, trivial⟩⟩
  rw [← h] at hmem
  rcases hmem with ⟨x, ⟨hx₁, hx₂⟩, _⟩
  exact Bool.false_ne_true (hx₁.symm.trans hx₂)

/-- Idempotence of lower approximation (`S4` necessity law). -/
@[simp, grind =]
theorem lowerApprox_lowerApprox (s : Setoid U) (X : Set U) :
    lowerApprox s (lowerApprox s X) = lowerApprox s X :=
  Set.Subset.antisymm (lowerApprox_subset s _) fun _ hu _ hux _ hxy ↦ hu _ (s.trans hux hxy)

/-- Idempotence of upper approximation (`S4` possibility law). -/
@[simp, grind =]
theorem upperApprox_upperApprox (s : Setoid U) (X : Set U) :
    upperApprox s (upperApprox s X) = upperApprox s X :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨x, hxX, hyx⟩, huy⟩ ↦ ⟨x, hxX, s.trans huy hyx⟩)
    (subset_upperApprox s _)

/-- `S5` cross-absorption: the upper approximation of a lower approximation is itself. -/
@[simp, grind =]
theorem upperApprox_lowerApprox (s : Setoid U) (X : Set U) :
    upperApprox s (lowerApprox s X) = lowerApprox s X :=
  Set.Subset.antisymm (fun _ ⟨_, hy, huy⟩ z huz ↦ hy z (s.trans (s.symm huy) huz))
    (subset_upperApprox s _)

/-- `S5` cross-absorption: the lower approximation of an upper approximation is itself. -/
@[simp, grind =]
theorem lowerApprox_upperApprox (s : Setoid U) (X : Set U) :
    lowerApprox s (upperApprox s X) = upperApprox s X :=
  Set.Subset.antisymm (lowerApprox_subset s _) fun _ ⟨x, hxX, hux⟩ _ huy ↦
    ⟨x, hxX, s.trans (s.symm huy) hux⟩

/-- `X` is `s`-crisp if and only if `upperApprox s X = X`. -/
theorem isCrisp_iff_upperApprox_eq (s : Setoid U) (X : Set U) :
    IsCrisp s X ↔ upperApprox s X = X := by
  constructor
  · intro h
    exact Set.Subset.antisymm (fun _ ⟨_, hxX, hux⟩ ↦ (h hux).mpr hxX) (subset_upperApprox s X)
  · intro h u x hux
    rw [← h]
    exact ⟨fun ⟨y, hyX, huy⟩ ↦ ⟨y, hyX, s.trans (s.symm hux) huy⟩,
      fun ⟨y, hyX, hxy⟩ ↦ ⟨y, hyX, s.trans hux hxy⟩⟩

/-- `X` is `s`-crisp if and only if `lowerApprox s X = X`. -/
theorem isCrisp_iff_lowerApprox_eq (s : Setoid U) (X : Set U) :
    IsCrisp s X ↔ lowerApprox s X = X := by
  constructor
  · intro h
    exact Set.Subset.antisymm (lowerApprox_subset s X) fun _ hu _ hux ↦ (h hux).mp hu
  · intro h u x hux
    rw [← h]
    exact ⟨fun hu z hxz ↦ hu z (s.trans hux hxz),
      fun hx z huz ↦ hx z (s.trans (s.symm hux) huz)⟩

/-- `X` is `s`-crisp if and only if `upperApprox s X = lowerApprox s X`. -/
theorem isCrisp_iff_upperApprox_eq_lowerApprox (s : Setoid U) (X : Set U) :
    IsCrisp s X ↔ upperApprox s X = lowerApprox s X := by
  constructor
  · intro h
    rw [(isCrisp_iff_upperApprox_eq s X).mp h, (isCrisp_iff_lowerApprox_eq s X).mp h]
  · intro h
    rw [isCrisp_iff_upperApprox_eq]
    exact Set.Subset.antisymm (h ▸ lowerApprox_subset s X) (subset_upperApprox s X)

/-- `X` is `s`-crisp if and only if its rough boundary is empty. -/
theorem isCrisp_iff_roughBoundary_eq_empty (s : Setoid U) (X : Set U) :
    IsCrisp s X ↔ roughBoundary s X = ∅ := by
  rw [isCrisp_iff_upperApprox_eq_lowerApprox, roughBoundary_def, Set.sdiff_eq_empty]
  exact ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h (lowerApprox_subset_upperApprox s X)⟩

/-- Five-way equivalence characterizing `s`-crisp subsets. -/
theorem isCrisp_tfae (s : Setoid U) (X : Set U) :
    List.TFAE [IsCrisp s X, upperApprox s X = X, lowerApprox s X = X,
      upperApprox s X = lowerApprox s X, roughBoundary s X = ∅] := by
  rw [← isCrisp_iff_upperApprox_eq, ← isCrisp_iff_lowerApprox_eq,
    ← isCrisp_iff_upperApprox_eq_lowerApprox, ← isCrisp_iff_roughBoundary_eq_empty]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every lower approximation is `s`-crisp. -/
@[simp]
theorem isCrisp_lowerApprox (s : Setoid U) (X : Set U) : IsCrisp s (lowerApprox s X) :=
  (isCrisp_iff_lowerApprox_eq s _).mpr (lowerApprox_lowerApprox s X)

/-- Every upper approximation is `s`-crisp. -/
@[simp]
theorem isCrisp_upperApprox (s : Setoid U) (X : Set U) : IsCrisp s (upperApprox s X) :=
  (isCrisp_iff_upperApprox_eq s _).mpr (upperApprox_upperApprox s X)

/-- Every `s`-equivalence class is `s`-crisp. -/
@[simp]
theorem isCrisp_equivClass (s : Setoid U) (u : U) : IsCrisp s (equivClass s u) :=
  fun _ _ hxy ↦ ⟨fun hx ↦ s.trans hx hxy, fun hy ↦ s.trans hy (s.symm hxy)⟩

/-- The empty set is `s`-crisp. -/
@[simp]
theorem isCrisp_empty (s : Setoid U) : IsCrisp s ∅ :=
  fun _ _ _ ↦ Iff.rfl

/-- The full universe `Set.univ` is `s`-crisp. -/
@[simp]
theorem isCrisp_univ (s : Setoid U) : IsCrisp s Set.univ :=
  fun _ _ _ ↦ Iff.rfl

/-- The complement of an `s`-crisp set is `s`-crisp. -/
theorem IsCrisp.compl {s : Setoid U} {X : Set U} (hX : IsCrisp s X) : IsCrisp s Xᶜ :=
  fun _ _ hux ↦ not_congr (hX hux)

/-- A set's complement is `s`-crisp if and only if the set itself is `s`-crisp. -/
@[simp]
theorem isCrisp_compl_iff {s : Setoid U} {X : Set U} : IsCrisp s Xᶜ ↔ IsCrisp s X :=
  ⟨fun h ↦ compl_compl X ▸ h.compl, IsCrisp.compl⟩

/-- Binary intersection of `s`-crisp sets is `s`-crisp. -/
theorem IsCrisp.inter {s : Setoid U} {X Y : Set U} (hX : IsCrisp s X) (hY : IsCrisp s Y) :
    IsCrisp s (X ∩ Y) :=
  fun _ _ hux ↦ and_congr (hX hux) (hY hux)

/-- Binary union of `s`-crisp sets is `s`-crisp. -/
theorem IsCrisp.union {s : Setoid U} {X Y : Set U} (hX : IsCrisp s X) (hY : IsCrisp s Y) :
    IsCrisp s (X ∪ Y) :=
  fun _ _ hux ↦ or_congr (hX hux) (hY hux)

/-- Set difference of `s`-crisp sets is `s`-crisp. -/
theorem IsCrisp.sdiff {s : Setoid U} {X Y : Set U} (hX : IsCrisp s X) (hY : IsCrisp s Y) :
    IsCrisp s (X \ Y) :=
  hX.inter hY.compl

/-- Arbitrary set-indexed intersection of `s`-crisp sets is `s`-crisp. -/
theorem isCrisp_sInter {s : Setoid U} {𝒜 : Set (Set U)} (h𝒜 : ∀ X ∈ 𝒜, IsCrisp s X) :
    IsCrisp s (⋂₀ 𝒜) :=
  fun _ _ hux ↦ ⟨fun hu X hX ↦ (h𝒜 X hX hux).mp (hu X hX),
    fun hx X hX ↦ (h𝒜 X hX hux).mpr (hx X hX)⟩

/-- Arbitrary set-indexed union of `s`-crisp sets is `s`-crisp. -/
theorem isCrisp_sUnion {s : Setoid U} {𝒜 : Set (Set U)} (h𝒜 : ∀ X ∈ 𝒜, IsCrisp s X) :
    IsCrisp s (⋃₀ 𝒜) :=
  fun _ _ hux ↦ ⟨fun ⟨X, hX, hu⟩ ↦ ⟨X, hX, (h𝒜 X hX hux).mp hu⟩,
    fun ⟨X, hX, hx⟩ ↦ ⟨X, hX, (h𝒜 X hX hux).mpr hx⟩⟩

/-- Arbitrary family-indexed intersection of `s`-crisp sets is `s`-crisp. -/
theorem isCrisp_iInter {ι : Sort*} {s : Setoid U} {f : ι → Set U} (hf : ∀ i, IsCrisp s (f i)) :
    IsCrisp s (⋂ i, f i) :=
  fun _ _ hux ↦ Set.mem_iInter.trans <| (forall_congr' fun i ↦ hf i hux).trans Set.mem_iInter.symm

/-- Arbitrary family-indexed union of `s`-crisp sets is `s`-crisp. -/
theorem isCrisp_iUnion {ι : Sort*} {s : Setoid U} {f : ι → Set U} (hf : ∀ i, IsCrisp s (f i)) :
    IsCrisp s (⋃ i, f i) :=
  fun _ _ hux ↦ Set.mem_iUnion.trans <| (exists_congr fun i ↦ hf i hux).trans Set.mem_iUnion.symm

/-- Exact union distributivity of `lowerApprox` when the left operand is `s`-crisp. -/
theorem IsCrisp.lowerApprox_union_left {s : Setoid U} {X : Set U} (hX : IsCrisp s X) (Y : Set U) :
    lowerApprox s (X ∪ Y) = lowerApprox s X ∪ lowerApprox s Y := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (lowerApprox_union_subset s X Y)
  rw [(isCrisp_iff_lowerApprox_eq s X).mp hX]
  by_cases huX : u ∈ X
  · exact Or.inl huX
  · exact Or.inr fun x hux ↦ (hu x hux).resolve_left fun hxX ↦ huX ((hX hux).mpr hxX)

/-- Exact intersection distributivity of `upperApprox` when the left operand is `s`-crisp. -/
theorem IsCrisp.upperApprox_inter_left {s : Setoid U} {X : Set U} (hX : IsCrisp s X) (Y : Set U) :
    upperApprox s (X ∩ Y) = upperApprox s X ∩ upperApprox s Y := by
  refine Set.Subset.antisymm (upperApprox_inter_subset s X Y) ?_
  rw [(isCrisp_iff_upperApprox_eq s X).mp hX]
  rintro u ⟨huX, x, hxY, hux⟩
  exact ⟨x, ⟨(hX hux).mp huX, hxY⟩, hux⟩

/-- Pawlak's upper approximation bundled as a Mathlib `ClosureOperator` on `Set U`, whose closed
elements are precisely the `s`-crisp subsets. -/
@[expose]
def upperClosureOperator (s : Setoid U) : ClosureOperator (Set U) where
  toFun := upperApprox s
  monotone' := upperApprox_mono s
  le_closure' := subset_upperApprox s
  idempotent' := upperApprox_upperApprox s
  IsClosed := IsCrisp s
  isClosed_iff := isCrisp_iff_upperApprox_eq s _

/-- Pointwise evaluation of `PaperLib.Setoid.upperClosureOperator`. -/
@[simp, grind =]
theorem upperClosureOperator_apply (s : Setoid U) (X : Set U) :
    upperClosureOperator s X = upperApprox s X :=
  rfl

/-- Closed sets of `upperClosureOperator s` coincide with `s`-crisp sets. -/
@[simp, grind =]
theorem upperClosureOperator_isClosed_iff (s : Setoid U) {X : Set U} :
    (upperClosureOperator s).IsClosed X ↔ IsCrisp s X :=
  Iff.rfl

/-- Pawlak's lower approximation bundled as an interior operator via `ClosureOperator (Set U)ᵒᵈ`,
whose closed elements are precisely the `s`-crisp subsets. -/
@[expose]
def lowerInteriorOperator (s : Setoid U) : ClosureOperator (Set U)ᵒᵈ where
  toFun X := OrderDual.toDual (lowerApprox s (OrderDual.ofDual X))
  monotone' _ _ h :=
    OrderDual.toDual_le_toDual.mpr (lowerApprox_mono s (OrderDual.ofDual_le_ofDual.mpr h))
  le_closure' X := OrderDual.le_toDual.mpr (lowerApprox_subset s (OrderDual.ofDual X))
  idempotent' X := congrArg OrderDual.toDual (lowerApprox_lowerApprox s (OrderDual.ofDual X))
  IsClosed X := IsCrisp s (OrderDual.ofDual X)
  isClosed_iff {X} := (isCrisp_iff_lowerApprox_eq s (OrderDual.ofDual X)).trans
    ⟨congrArg OrderDual.toDual, congrArg OrderDual.toDual⟩

/-- Pointwise evaluation of `PaperLib.Setoid.lowerInteriorOperator`. -/
@[simp, grind =]
theorem lowerInteriorOperator_apply (s : Setoid U) (X : (Set U)ᵒᵈ) :
    lowerInteriorOperator s X = OrderDual.toDual (lowerApprox s (OrderDual.ofDual X)) :=
  rfl

/-- Closed elements of `lowerInteriorOperator s` coincide with `s`-crisp sets. -/
@[simp, grind =]
theorem lowerInteriorOperator_isClosed_iff (s : Setoid U) {X : (Set U)ᵒᵈ} :
    (lowerInteriorOperator s).IsClosed X ↔ IsCrisp s (OrderDual.ofDual X) :=
  Iff.rfl

/-- Coarsening an equivalence relation (`s₁ ≤ s₂`) shrinks lower approximations. -/
theorem lowerApprox_subset_lowerApprox_of_le {s₁ s₂ : Setoid U} (h : s₁ ≤ s₂) (X : Set U) :
    lowerApprox s₂ X ⊆ lowerApprox s₁ X :=
  fun _ hu x hux ↦ hu x (h hux)

/-- `s ↦ lowerApprox s X` is antitone on `Setoid U`. -/
theorem lowerApprox_anti (X : Set U) : Antitone (fun s : Setoid U ↦ lowerApprox s X) :=
  fun _ _ h ↦ lowerApprox_subset_lowerApprox_of_le h X

/-- Coarsening an equivalence relation (`s₁ ≤ s₂`) enlarges upper approximations. -/
theorem upperApprox_subset_upperApprox_of_le {s₁ s₂ : Setoid U} (h : s₁ ≤ s₂) (X : Set U) :
    upperApprox s₁ X ⊆ upperApprox s₂ X :=
  fun _ ⟨x, hxX, hux⟩ ↦ ⟨x, hxX, h hux⟩

/-- `s ↦ upperApprox s X` is monotone on `Setoid U`. -/
theorem upperApprox_mono_setoid (X : Set U) : Monotone (fun s : Setoid U ↦ upperApprox s X) :=
  fun _ _ h ↦ upperApprox_subset_upperApprox_of_le h X

/-- Coarsening an equivalence relation (`s₁ ≤ s₂`) enlarges the rough boundary. -/
theorem roughBoundary_subset_roughBoundary_of_le {s₁ s₂ : Setoid U} (h : s₁ ≤ s₂) (X : Set U) :
    roughBoundary s₁ X ⊆ roughBoundary s₂ X :=
  Set.sdiff_subset_sdiff (upperApprox_subset_upperApprox_of_le h X)
    (lowerApprox_subset_lowerApprox_of_le h X)

/-- Any set crisp under a coarser equivalence relation `s₂` remains crisp under a finer `s₁`. -/
theorem IsCrisp.of_le {s₁ s₂ : Setoid U} {X : Set U} (h : s₁ ≤ s₂) (hX : IsCrisp s₂ X) :
    IsCrisp s₁ X :=
  fun _ _ hux ↦ hX (h hux)

/-- Under the discrete equivalence relation `⊥ : Setoid U`, lower approximation is the identity. -/
@[simp, grind =]
theorem bot_lowerApprox (X : Set U) : lowerApprox (⊥ : Setoid U) X = X := by
  ext u
  simp

/-- Under the discrete equivalence relation `⊥ : Setoid U`, upper approximation is the identity. -/
@[simp, grind =]
theorem bot_upperApprox (X : Set U) : upperApprox (⊥ : Setoid U) X = X := by
  ext u
  simp

/-- Under the discrete equivalence relation `⊥ : Setoid U`, every rough boundary is empty. -/
@[simp, grind =]
theorem bot_roughBoundary (X : Set U) : roughBoundary (⊥ : Setoid U) X = ∅ := by
  simp [roughBoundary_def]

/-- Every subset of `U` is crisp under the discrete equivalence relation `⊥ : Setoid U`. -/
@[simp]
theorem isCrisp_bot (X : Set U) : IsCrisp (⊥ : Setoid U) X :=
  (isCrisp_iff_lowerApprox_eq (⊥ : Setoid U) X).mpr (bot_lowerApprox X)

/-- Under the indiscrete equivalence relation `⊤ : Setoid U`, any proper subset `X ≠ Set.univ` has
empty lower approximation. -/
theorem top_lowerApprox_of_ne_univ {X : Set U} (hX : X ≠ Set.univ) :
    lowerApprox (⊤ : Setoid U) X = ∅ := by
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hX
  ext u
  simp only [mem_lowerApprox, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, forall_const,
    Set.mem_empty_iff_false, iff_false]
  exact fun hall ↦ hx (hall x)

/-- Under the indiscrete equivalence relation `⊤ : Setoid U`, any nonempty subset has `Set.univ`
as its upper approximation. -/
theorem top_upperApprox_of_nonempty {X : Set U} (hX : X.Nonempty) :
    upperApprox (⊤ : Setoid U) X = Set.univ := by
  obtain ⟨x, hx⟩ := hX
  ext u
  simp only [mem_upperApprox, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, and_true,
    Set.mem_univ, iff_true]
  exact ⟨x, hx⟩

/-- Under `⊤ : Setoid U`, any nonempty proper subset has rough boundary equal to `Set.univ`. -/
theorem top_roughBoundary_of_nonempty_of_ne_univ {X : Set U} (h₁ : X.Nonempty)
    (h₂ : X ≠ Set.univ) : roughBoundary (⊤ : Setoid U) X = Set.univ := by
  rw [roughBoundary_def, top_upperApprox_of_nonempty h₁, top_lowerApprox_of_ne_univ h₂,
    Set.sdiff_empty]

/-- A subset `X : Set U` is crisp under `⊤ : Setoid U` iff `X = ∅` or `X = Set.univ`. -/
theorem isCrisp_top_iff {X : Set U} :
    IsCrisp (⊤ : Setoid U) X ↔ X = ∅ ∨ X = Set.univ := by
  constructor
  · intro hX
    by_cases hne : X.Nonempty
    · obtain ⟨u, hu⟩ := hne
      exact Or.inr (Set.eq_univ_of_forall fun x ↦ (hX (by trivial)).mp hu)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl)
    · exact isCrisp_empty _
    · exact isCrisp_univ _

end PawlakApproximations

/-! ### 2. Three-valued rough membership (`Fin 3`), quotient bridges, and connectives -/

section RoughMembership

variable {U : Type*}

/-- Three-valued rough membership function `μ_s^X : U → Fin 3`, assigning `2` to elements of
`lowerApprox s X`, `1` to elements of `roughBoundary s X`, and `0` outside `upperApprox s X`. -/
@[expose]
noncomputable def roughMembership (s : Setoid U) (X : Set U) (u : U) : Fin 3 :=
  @ite _ (u ∈ lowerApprox s X) (Classical.dec _) 2
    (@ite _ (u ∈ upperApprox s X) (Classical.dec _) 1 0)

/-- Definitional formula for `PaperLib.Setoid.roughMembership`. -/
theorem roughMembership_def (s : Setoid U) (X : Set U) (u : U) :
    roughMembership s X u =
      @ite _ (u ∈ lowerApprox s X) (Classical.dec _) 2
        (@ite _ (u ∈ upperApprox s X) (Classical.dec _) 1 0) :=
  rfl

/-- `roughMembership s X u = 2` if and only if `u ∈ lowerApprox s X`. -/
@[simp, grind =]
theorem roughMembership_eq_two_iff {s : Setoid U} {X : Set U} {u : U} :
    roughMembership s X u = 2 ↔ u ∈ lowerApprox s X := by
  rw [roughMembership_def]
  split_ifs with h₁ h₂ <;> simp [h₁]

/-- `roughMembership s X u = ⊤` if and only if `u ∈ lowerApprox s X`. -/
theorem roughMembership_eq_top_iff {s : Setoid U} {X : Set U} {u : U} :
    roughMembership s X u = ⊤ ↔ u ∈ lowerApprox s X :=
  roughMembership_eq_two_iff

/-- `1 ≤ roughMembership s X u` if and only if `u ∈ upperApprox s X`. -/
@[simp, grind =]
theorem one_le_roughMembership_iff {s : Setoid U} {X : Set U} {u : U} :
    1 ≤ roughMembership s X u ↔ u ∈ upperApprox s X := by
  rw [roughMembership_def]
  split_ifs with h₁ h₂
  · exact iff_of_true (by decide) (lowerApprox_subset_upperApprox s X h₁)
  · exact iff_of_true le_rfl h₂
  · exact iff_of_false (by decide) h₂

/-- `roughMembership s X u = 1` if and only if `u ∈ roughBoundary s X`. -/
@[simp, grind =]
theorem roughMembership_eq_one_iff {s : Setoid U} {X : Set U} {u : U} :
    roughMembership s X u = 1 ↔ u ∈ roughBoundary s X := by
  rw [roughMembership_def, mem_roughBoundary]
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₁, h₂]
  · simp [h₂]

/-- `roughMembership s X u = 0` if and only if `u ∉ upperApprox s X`. -/
@[simp, grind =]
theorem roughMembership_eq_zero_iff {s : Setoid U} {X : Set U} {u : U} :
    roughMembership s X u = 0 ↔ u ∉ upperApprox s X := by
  rw [roughMembership_def]
  split_ifs with h₁ h₂
  · exact iff_of_false (by decide) (not_not.mpr (lowerApprox_subset_upperApprox s X h₁))
  · exact iff_of_false (by decide) (not_not.mpr h₂)
  · exact iff_of_true rfl h₂

/-- `roughMembership s X u = ⊥` if and only if `u ∉ upperApprox s X`. -/
theorem roughMembership_eq_bot_iff {s : Setoid U} {X : Set U} {u : U} :
    roughMembership s X u = ⊥ ↔ u ∉ upperApprox s X :=
  roughMembership_eq_zero_iff

/-- Rough membership of the empty set is identically `0`. -/
@[simp, grind =]
theorem roughMembership_empty (s : Setoid U) (u : U) : roughMembership s ∅ u = 0 := by
  simp

/-- Rough membership of `Set.univ` is identically `2`. -/
@[simp, grind =]
theorem roughMembership_univ (s : Setoid U) (u : U) : roughMembership s Set.univ u = 2 := by
  simp

/-- Two elements of `Fin 3` are equal iff they agree on the thresholds `= 2` and `1 ≤ ·`. -/
private lemma fin_three_eq_of_iff {a b : Fin 3} (h₂ : a = 2 ↔ b = 2) (h₁ : 1 ≤ a ↔ 1 ≤ b) :
    a = b := by
  ext
  omega

/-- A set `X` is `s`-crisp if and only if its rough membership never takes the boundary value `1`.
-/
theorem isCrisp_iff_forall_roughMembership_ne_one {s : Setoid U} {X : Set U} :
    IsCrisp s X ↔ ∀ u, roughMembership s X u ≠ 1 := by
  rw [isCrisp_iff_roughBoundary_eq_empty, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦ roughMembership_eq_one_iff.not.symm

/-- Indiscernible elements have identical rough membership in every subset `X`. -/
theorem roughMembership_eq_of_rel {s : Setoid U} {X : Set U} {u v : U} (huv : s u v) :
    roughMembership s X u = roughMembership s X v :=
  fin_three_eq_of_iff
    (by simp only [roughMembership_eq_two_iff]; exact isCrisp_lowerApprox s X huv)
    (by simp only [one_le_roughMembership_iff]; exact isCrisp_upperApprox s X huv)

/-- Descent of `roughMembership s X` to the quotient `Quotient s → Fin 3`. -/
@[expose]
noncomputable def quotientRoughMembership (s : Setoid U) (X : Set U) : Quotient s → Fin 3 :=
  Quotient.lift (roughMembership s X) fun _ _ ↦ roughMembership_eq_of_rel

/-- Definitional formula for `PaperLib.Setoid.quotientRoughMembership`. -/
theorem quotientRoughMembership_def (s : Setoid U) (X : Set U) :
    quotientRoughMembership s X =
      Quotient.lift (roughMembership s X) fun _ _ ↦ roughMembership_eq_of_rel :=
  rfl

/-- Evaluation of `quotientRoughMembership s X` on `Quotient.mk s u`. -/
@[simp, grind =]
theorem quotientRoughMembership_mk (s : Setoid U) (X : Set U) (u : U) :
    quotientRoughMembership s X (Quotient.mk s u) = roughMembership s X u :=
  rfl

/-- Quotient rough memberships agree if and only if rough memberships agree on `U`. -/
theorem quotientRoughMembership_eq_iff {s : Setoid U} {X Y : Set U} :
    quotientRoughMembership s X = quotientRoughMembership s Y ↔
      roughMembership s X = roughMembership s Y := by
  constructor
  · intro h
    funext u
    exact congrFun h (Quotient.mk s u)
  · intro h
    funext q
    induction q using Quotient.ind with
    | _ u => exact congrFun h u

/-- Two subsets have identical rough membership functions if and only if they are roughly equal
(same lower approximation and same upper approximation). -/
theorem roughMembership_eq_iff {s : Setoid U} {X Y : Set U} :
    roughMembership s X = roughMembership s Y ↔
      lowerApprox s X = lowerApprox s Y ∧ upperApprox s X = upperApprox s Y := by
  constructor
  · intro h
    refine ⟨Set.ext fun u ↦ ?_, Set.ext fun u ↦ ?_⟩
    · simp only [← roughMembership_eq_two_iff, h]
    · simp only [← one_le_roughMembership_iff, h]
  · rintro ⟨hL, hU⟩
    funext u
    exact fin_three_eq_of_iff
      (by simp only [roughMembership_eq_two_iff, hL])
      (by simp only [one_le_roughMembership_iff, hU])

/-- Pointwise monotonicity of `roughMembership s` in the target subset. -/
theorem roughMembership_mono (s : Setoid U) {X Y : Set U} (hXY : X ⊆ Y) (u : U) :
    roughMembership s X u ≤ roughMembership s Y u := by
  have hL : u ∈ lowerApprox s X → u ∈ lowerApprox s Y := fun h ↦ lowerApprox_mono s hXY h
  have hU : u ∈ upperApprox s X → u ∈ upperApprox s Y := fun h ↦ upperApprox_mono s hXY h
  by_cases hm₂ : roughMembership s X u = 2
  · have hm : u ∈ lowerApprox s X := roughMembership_eq_two_iff.mp hm₂
    rw [roughMembership_eq_two_iff.mpr (hL hm)]
    exact Fin.le_last _
  · by_cases hm₁ : 1 ≤ roughMembership s X u
    · have hX : roughMembership s X u = 1 := Fin.ext (by omega)
      rw [hX]
      exact one_le_roughMembership_iff.mpr (hU (one_le_roughMembership_iff.mp hm₁))
    · have hX : roughMembership s X u = 0 := Fin.ext (by omega)
      rw [hX]
      exact Fin.zero_le _

/-- Sharp submultiplicativity of rough membership over binary intersections. -/
theorem roughMembership_inter_le (s : Setoid U) (X Y : Set U) (u : U) :
    roughMembership s (X ∩ Y) u ≤ roughMembership s X u ⊓ roughMembership s Y u :=
  le_inf (roughMembership_mono s Set.inter_subset_left u)
    (roughMembership_mono s Set.inter_subset_right u)

/-- Sharp superadditivity of rough membership over binary unions. -/
theorem le_roughMembership_union (s : Setoid U) (X Y : Set U) (u : U) :
    roughMembership s X u ⊔ roughMembership s Y u ≤ roughMembership s (X ∪ Y) u :=
  sup_le (roughMembership_mono s Set.subset_union_left u)
    (roughMembership_mono s Set.subset_union_right u)

/-- Concrete witness on `Bool` with `⊤ : Setoid Bool` showing strict inequality in
`roughMembership_inter_le`. -/
theorem top_roughMembership_inter_lt_bool :
    roughMembership (⊤ : Setoid Bool) ({false} ∩ {true}) false <
      roughMembership (⊤ : Setoid Bool) {false} false ⊓
        roughMembership (⊤ : Setoid Bool) {true} false := by
  have hinter : ({false} ∩ {true} : Set Bool) = ∅ := by
    ext b; cases b <;> simp
  have h0 : roughMembership (⊤ : Setoid Bool) ({false} ∩ {true}) false = 0 := by
    rw [hinter, roughMembership_empty]
  have h1 : roughMembership (⊤ : Setoid Bool) {false} false = 1 := by
    rw [roughMembership_eq_one_iff, mem_roughBoundary]
    exact ⟨⟨false, rfl, trivial⟩, fun h ↦ Bool.false_ne_true (h true trivial).symm⟩
  have h2 : roughMembership (⊤ : Setoid Bool) {true} false = 1 := by
    rw [roughMembership_eq_one_iff, mem_roughBoundary]
    exact ⟨⟨true, rfl, trivial⟩, fun h ↦ Bool.false_ne_true (h false trivial)⟩
  rw [h0, h1, h2]
  decide

/-- Concrete witness on `Bool` with `⊤ : Setoid Bool` showing strict inequality in
`le_roughMembership_union`. -/
theorem top_roughMembership_union_gt_bool :
    roughMembership (⊤ : Setoid Bool) {false} false ⊔
        roughMembership (⊤ : Setoid Bool) {true} false <
      roughMembership (⊤ : Setoid Bool) ({false} ∪ {true}) false := by
  have huniv : ({false} ∪ {true} : Set Bool) = Set.univ := by
    ext b
    cases b <;> simp
  have h1 : roughMembership (⊤ : Setoid Bool) {false} false = 1 := by
    rw [roughMembership_eq_one_iff, mem_roughBoundary]
    exact ⟨⟨false, rfl, trivial⟩, fun h ↦ Bool.false_ne_true (h true trivial).symm⟩
  have h2 : roughMembership (⊤ : Setoid Bool) {true} false = 1 := by
    rw [roughMembership_eq_one_iff, mem_roughBoundary]
    exact ⟨⟨true, rfl, trivial⟩, fun h ↦ Bool.false_ne_true (h false trivial)⟩
  rw [huniv, roughMembership_univ, h1, h2]
  decide

/-- When `X` is `s`-crisp, rough membership preserves binary intersection with `X` on the left. -/
theorem IsCrisp.roughMembership_inter_left {s : Setoid U} {X : Set U} (hX : IsCrisp s X)
    (Y : Set U) (u : U) :
    roughMembership s (X ∩ Y) u = roughMembership s X u ⊓ roughMembership s Y u := by
  refine fin_three_eq_of_iff ?_ ?_
  · simp only [roughMembership_eq_two_iff, lowerApprox_inter, Set.mem_inter_iff]
    constructor
    · rintro ⟨huX, huY⟩
      rw [roughMembership_eq_two_iff.mpr huX, roughMembership_eq_two_iff.mpr huY]
      rfl
    · intro h
      have hleX : (2 : Fin 3) ≤ roughMembership s X u := h ▸ inf_le_left
      have hleY : (2 : Fin 3) ≤ roughMembership s Y u := h ▸ inf_le_right
      exact ⟨roughMembership_eq_two_iff.mp (le_antisymm (Fin.le_last _) hleX),
        roughMembership_eq_two_iff.mp (le_antisymm (Fin.le_last _) hleY)⟩
  · simp only [one_le_roughMembership_iff, hX.upperApprox_inter_left, Set.mem_inter_iff,
      le_inf_iff]

/-- When `Y` is `s`-crisp, rough membership preserves binary intersection with `Y` on the right. -/
theorem IsCrisp.roughMembership_inter_right {s : Setoid U} (X : Set U) {Y : Set U}
    (hY : IsCrisp s Y) (u : U) :
    roughMembership s (X ∩ Y) u = roughMembership s X u ⊓ roughMembership s Y u := by
  rw [Set.inter_comm, hY.roughMembership_inter_left, inf_comm]

/-- When `X` is `s`-crisp, rough membership preserves binary union with `X` on the left. -/
theorem IsCrisp.roughMembership_union_left {s : Setoid U} {X : Set U} (hX : IsCrisp s X)
    (Y : Set U) (u : U) :
    roughMembership s (X ∪ Y) u = roughMembership s X u ⊔ roughMembership s Y u := by
  refine fin_three_eq_of_iff ?_ ?_
  · simp only [roughMembership_eq_two_iff, hX.lowerApprox_union_left, Set.mem_union]
    constructor
    · rintro (huX | huY)
      · rw [roughMembership_eq_two_iff.mpr huX]
        exact le_antisymm (Fin.le_last _) le_sup_left
      · rw [roughMembership_eq_two_iff.mpr huY]
        exact le_antisymm (Fin.le_last _) le_sup_right
    · intro h
      rcases max_choice (roughMembership s X u) (roughMembership s Y u) with hmax | hmax
      · exact Or.inl (roughMembership_eq_two_iff.mp (hmax.symm.trans h))
      · exact Or.inr (roughMembership_eq_two_iff.mp (hmax.symm.trans h))
  · simp only [one_le_roughMembership_iff, upperApprox_union, Set.mem_union]
    exact ⟨fun h ↦ h.elim (fun hX' ↦ le_sup_of_le_left (one_le_roughMembership_iff.mpr hX'))
        (fun hY' ↦ le_sup_of_le_right (one_le_roughMembership_iff.mpr hY')),
      fun h ↦ (le_sup_iff.mp h).imp one_le_roughMembership_iff.mp one_le_roughMembership_iff.mp⟩

/-- When `Y` is `s`-crisp, rough membership preserves binary union with `Y` on the right. -/
theorem IsCrisp.roughMembership_union_right {s : Setoid U} (X : Set U) {Y : Set U}
    (hY : IsCrisp s Y) (u : U) :
    roughMembership s (X ∪ Y) u = roughMembership s X u ⊔ roughMembership s Y u := by
  rw [Set.union_comm, hY.roughMembership_union_left, sup_comm]

private lemma fin_three_rev_eq_two : ∀ a : Fin 3, a = 0 ↔ Fin.rev a = 2 := by
  decide

private lemma fin_three_one_le_rev : ∀ a : Fin 3, a ≠ 2 ↔ 1 ≤ Fin.rev a := by
  decide

private lemma fin_three_compl_eq_two : ∀ a : Fin 3, a = 0 ↔ aᶜ = 2 := by
  decide

private lemma fin_three_one_le_compl : ∀ a : Fin 3, a = 0 ↔ 1 ≤ aᶜ := by
  decide

private lemma fin_three_sdiff_top_eq_two : ∀ a : Fin 3, a ≠ 2 ↔ ￢a = 2 := by
  decide

private lemma fin_three_one_le_sdiff_top : ∀ a : Fin 3, a ≠ 2 ↔ 1 ≤ ￢a := by
  decide

/-- Exact Kleene negation identity: rough membership of `Xᶜ` is `Fin.rev (roughMembership s X u)`.
-/
@[simp, grind =]
theorem roughMembership_compl (s : Setoid U) (X : Set U) (u : U) :
    roughMembership s Xᶜ u = Fin.rev (roughMembership s X u) := by
  refine fin_three_eq_of_iff ?_ ?_
  · rw [roughMembership_eq_two_iff, lowerApprox_compl, Set.mem_compl_iff,
      ← roughMembership_eq_zero_iff]
    exact fin_three_rev_eq_two _
  · rw [one_le_roughMembership_iff, upperApprox_compl, Set.mem_compl_iff,
      ← roughMembership_eq_two_iff]
    exact fin_three_one_le_rev _

/-- Bi-Heyting pseudocomplement identity: rough membership of the exterior `(upperApprox s X)ᶜ`
equals the Heyting pseudocomplement `(roughMembership s X u)ᶜ` in `Fin 3`. -/
theorem roughMembership_compl_upperApprox (s : Setoid U) (X : Set U) (u : U) :
    roughMembership s (upperApprox s X)ᶜ u = (roughMembership s X u)ᶜ := by
  refine fin_three_eq_of_iff ?_ ?_
  · rw [roughMembership_eq_two_iff, lowerApprox_compl, upperApprox_upperApprox,
      Set.mem_compl_iff, ← roughMembership_eq_zero_iff]
    exact fin_three_compl_eq_two _
  · rw [one_le_roughMembership_iff, upperApprox_compl, lowerApprox_upperApprox,
      Set.mem_compl_iff, ← roughMembership_eq_zero_iff]
    exact fin_three_one_le_compl _

/-- Co-Heyting supplement identity: rough membership of `(lowerApprox s X)ᶜ` equals the co-Heyting
negation `￢(roughMembership s X u)` in `Fin 3`. -/
theorem roughMembership_compl_lowerApprox (s : Setoid U) (X : Set U) (u : U) :
    roughMembership s (lowerApprox s X)ᶜ u = ￢(roughMembership s X u) := by
  refine fin_three_eq_of_iff ?_ ?_
  · rw [roughMembership_eq_two_iff, lowerApprox_compl, upperApprox_lowerApprox,
      Set.mem_compl_iff, ← roughMembership_eq_two_iff]
    exact fin_three_sdiff_top_eq_two _
  · rw [one_le_roughMembership_iff, upperApprox_compl, lowerApprox_lowerApprox,
      Set.mem_compl_iff, ← roughMembership_eq_two_iff]
    exact fin_three_one_le_sdiff_top _

/-- Bi-Heyting necessity modality: rough membership of `lowerApprox s X` equals
`(￢(roughMembership s X u))ᶜ` in `Fin 3`. -/
theorem roughMembership_lowerApprox (s : Setoid U) (X : Set U) (u : U) :
    roughMembership s (lowerApprox s X) u = (￢(roughMembership s X u))ᶜ := by
  rw [← roughMembership_compl_lowerApprox, ← roughMembership_compl_upperApprox,
    upperApprox_compl, lowerApprox_lowerApprox, compl_compl]

/-- Bi-Heyting possibility modality: rough membership of `upperApprox s X` equals
`￢((roughMembership s X u)ᶜ)` in `Fin 3`. -/
theorem roughMembership_upperApprox (s : Setoid U) (X : Set U) (u : U) :
    roughMembership s (upperApprox s X) u = ￢((roughMembership s X u)ᶜ) := by
  rw [← roughMembership_compl_upperApprox, ← roughMembership_compl_lowerApprox,
    lowerApprox_compl, upperApprox_upperApprox, compl_compl]

end RoughMembership

/-! ### 3. Product approximation spaces, box factorization, and quotient relations -/

section ProductAndQuotientRelations

/-- Indexed product equivalence relation on `∀ i, α i`, relating `u` and `v` iff `s i (u i) (v i)`
holds at every coordinate `i`. -/
@[expose, instance_reducible]
protected def piSetoid {ι : Type*} {α : ι → Type*} (s : ∀ i, Setoid (α i)) :
    Setoid (∀ i, α i) :=
  @_root_.piSetoid ι α s

/-- Definitional formula for `PaperLib.Setoid.piSetoid`. -/
theorem piSetoid_def {ι : Type*} {α : ι → Type*} (s : ∀ i, Setoid (α i)) :
    PaperLib.Setoid.piSetoid s = @_root_.piSetoid ι α s :=
  rfl

/-- Coordinatewise characterization of `PaperLib.Setoid.piSetoid`. -/
@[simp, grind =]
theorem piSetoid_rel {ι : Type*} {α : ι → Type*} (s : ∀ i, Setoid (α i)) (u v : ∀ i, α i) :
    PaperLib.Setoid.piSetoid s u v ↔ ∀ i, s i (u i) (v i) :=
  Iff.rfl

/-- Unconditional lower-approximation factorization for arbitrary indexed Cartesian boxes
`Set.pi I X`. -/
theorem piSetoid_lowerApprox_pi {ι : Type*} {α : ι → Type*} (s : ∀ i, Setoid (α i))
    (I : Set ι) (X : ∀ i, Set (α i)) :
    lowerApprox (PaperLib.Setoid.piSetoid s) (Set.pi I X) =
      Set.pi I (fun i ↦ lowerApprox (s i) (X i)) := by
  classical
  ext u
  simp only [mem_lowerApprox, piSetoid_rel, Set.mem_pi]
  constructor
  · intro hu i hi y huy
    simpa only [Function.update_self] using
      hu (Function.update u i y)
        (fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa only [Function.update_self] using huy
          · simpa only [Function.update_of_ne hji] using (s j).refl (u j))
        i hi
  · exact fun hu v huv i hi ↦ hu i hi (v i) (huv i)

/-- Unconditional upper-approximation factorization for arbitrary indexed Cartesian boxes
`Set.pi I X`. -/
theorem piSetoid_upperApprox_pi {ι : Type*} {α : ι → Type*} (s : ∀ i, Setoid (α i))
    (I : Set ι) (X : ∀ i, Set (α i)) :
    upperApprox (PaperLib.Setoid.piSetoid s) (Set.pi I X) =
      Set.pi I (fun i ↦ upperApprox (s i) (X i)) := by
  classical
  ext u
  simp only [mem_upperApprox, piSetoid_rel, Set.mem_pi]
  constructor
  · rintro ⟨v, hv, huv⟩ i hi
    exact ⟨v i, hv i hi, huv i⟩
  · intro hu
    refine ⟨fun i ↦ if hi : i ∈ I then (hu i hi).choose else u i, fun i hi ↦ ?_, fun i ↦ ?_⟩
    · simp only [hi, ↓reduceDIte]
      exact (hu i hi).choose_spec.1
    · by_cases hi : i ∈ I
      · simp only [hi, ↓reduceDIte]
        exact (hu i hi).choose_spec.2
      · simp only [hi, ↓reduceDIte]
        exact (s i).refl (u i)

variable {U : Type*}

/-- The `n`-th power product equivalence relation on `Fin n → U` induced by `s : Setoid U`
(Sheeja 2021). -/
@[expose, instance_reducible]
def powSetoid (s : Setoid U) (n : ℕ) : Setoid (Fin n → U) :=
  PaperLib.Setoid.piSetoid fun _ ↦ s

/-- Definitional formula for `PaperLib.Setoid.powSetoid`. -/
theorem powSetoid_def (s : Setoid U) (n : ℕ) :
    powSetoid s n = PaperLib.Setoid.piSetoid (fun _ ↦ s) :=
  rfl

/-- Coordinatewise characterization of `powSetoid s n`. -/
@[grind =]
theorem powSetoid_rel (s : Setoid U) (n : ℕ) (u v : Fin n → U) :
    powSetoid s n u v ↔ ∀ i : Fin n, s (u i) (v i) :=
  Iff.rfl

/-- Equivalence classes in `powSetoid s n` factor as Cartesian boxes of `s`-equivalence classes. -/
theorem powSetoid_equivClass (s : Setoid U) (n : ℕ) (u : Fin n → U) :
    equivClass (powSetoid s n) u = Set.pi Set.univ (fun i ↦ equivClass s (u i)) := by
  ext v
  simp

/-- `n`-th power construction is monotone on `Setoid U`. -/
theorem powSetoid_mono {s₁ s₂ : Setoid U} (h : s₁ ≤ s₂) (n : ℕ) :
    powSetoid s₁ n ≤ powSetoid s₂ n :=
  fun _ _ huv i ↦ h (huv i)

/-- The `n`-th power of the discrete setoid `⊥` is the discrete setoid on `Fin n → U`. -/
@[simp, grind =]
theorem bot_powSetoid (n : ℕ) : powSetoid (⊥ : Setoid U) n = ⊥ := by
  ext u v
  simp [funext_iff]

/-- The `n`-th power of the indiscrete setoid `⊤` is the indiscrete setoid on `Fin n → U`. -/
@[simp, grind =]
theorem top_powSetoid (n : ℕ) : powSetoid (⊤ : Setoid U) n = ⊤ := by
  ext u v
  simp

/-- Unconditional rectangle lower-approximation law on `Fin n → U`. -/
@[simp, grind =]
theorem powSetoid_lowerApprox_pi_univ (s : Setoid U) (n : ℕ) (X : Fin n → Set U) :
    lowerApprox (powSetoid s n) (Set.pi Set.univ X) =
      Set.pi Set.univ (fun i ↦ lowerApprox s (X i)) :=
  piSetoid_lowerApprox_pi (fun _ ↦ s) Set.univ X

/-- Unconditional rectangle upper-approximation law on `Fin n → U`. -/
@[simp, grind =]
theorem powSetoid_upperApprox_pi_univ (s : Setoid U) (n : ℕ) (X : Fin n → Set U) :
    upperApprox (powSetoid s n) (Set.pi Set.univ X) =
      Set.pi Set.univ (fun i ↦ upperApprox s (X i)) :=
  piSetoid_upperApprox_pi (fun _ ↦ s) Set.univ X

/-- Exact finite-infimum factorization of three-valued rough membership on Cartesian boxes. -/
theorem powSetoid_roughMembership_pi_univ (s : Setoid U) (n : ℕ) (X : Fin n → Set U)
    (u : Fin n → U) :
    roughMembership (powSetoid s n) (Set.pi Set.univ X) u =
      Finset.univ.inf (fun i : Fin n ↦ roughMembership s (X i) (u i)) := by
  refine fin_three_eq_of_iff ?_ ?_
  · rw [roughMembership_eq_two_iff, powSetoid_lowerApprox_pi_univ, Set.mem_univ_pi]
    have htop : (2 : Fin 3) = ⊤ := rfl
    rw [htop, Finset.inf_eq_top_iff]
    exact forall_congr' fun i ↦
      (roughMembership_eq_two_iff (s := s) (X := X i) (u := u i)).symm.trans (by simp [htop])
  · rw [one_le_roughMembership_iff, powSetoid_upperApprox_pi_univ, Set.mem_univ_pi,
      Finset.le_inf_iff]
    exact ⟨fun h i _ ↦ one_le_roughMembership_iff.mpr (h i),
      fun h i ↦ one_le_roughMembership_iff.mp (h i (Finset.mem_univ i))⟩

/-- A Cartesian box of `s`-crisp sets is `(powSetoid s n)`-crisp. -/
theorem powSetoid_isCrisp_pi_univ_of_forall {s : Setoid U} {n : ℕ} {X : Fin n → Set U}
    (hX : ∀ i, IsCrisp s (X i)) :
    IsCrisp (powSetoid s n) (Set.pi Set.univ X) := by
  rw [isCrisp_iff_upperApprox_eq, powSetoid_upperApprox_pi_univ]
  ext u
  simp only [Set.mem_univ_pi]
  exact forall_congr' fun i ↦ by rw [(isCrisp_iff_upperApprox_eq s (X i)).mp (hX i)]

/-- When every factor `X i` is nonempty, the Cartesian box `Set.pi Set.univ X` is
`(powSetoid s n)`-crisp if and only if each factor `X i` is `s`-crisp. -/
theorem powSetoid_isCrisp_pi_univ_iff {s : Setoid U} {n : ℕ} {X : Fin n → Set U}
    (hX : ∀ i, (X i).Nonempty) :
    IsCrisp (powSetoid s n) (Set.pi Set.univ X) ↔ ∀ i, IsCrisp s (X i) := by
  refine ⟨fun h i a b hab ↦ ?_, powSetoid_isCrisp_pi_univ_of_forall⟩
  classical
  let base : Fin n → U := fun j ↦ (hX j).some
  have hrel : powSetoid s n (Function.update base i a) (Function.update base i b) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hab
    · simpa only [Function.update_of_ne hji] using s.refl (base j)
  have hmem (c : U) : Function.update base i c ∈ Set.pi Set.univ X ↔ c ∈ X i := by
    simp only [Set.mem_univ_pi]
    refine ⟨fun hc ↦ by simpa only [Function.update_self] using hc i, fun hc j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hc
    · simpa only [Function.update_of_ne hji] using (hX j).some_mem
  exact (hmem a).symm.trans ((h hrel).trans (hmem b))

/-- Quotient lower `n`-ary relation on `Fin n → Quotient s` induced by `R : Set (Fin n → U)`. -/
@[expose]
def quotientLowerRel (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    Set (Fin n → Quotient s) :=
  {q | ∃ u ∈ lowerApprox (powSetoid s n) R, (fun i ↦ Quotient.mk s (u i)) = q}

/-- Quotient upper `n`-ary relation on `Fin n → Quotient s` induced by `R : Set (Fin n → U)`. -/
@[expose]
def quotientUpperRel (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    Set (Fin n → Quotient s) :=
  {q | ∃ u ∈ upperApprox (powSetoid s n) R, (fun i ↦ Quotient.mk s (u i)) = q}

/-- Definitional formula for `PaperLib.Setoid.quotientLowerRel`. -/
theorem quotientLowerRel_def (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    quotientLowerRel s R =
      {q | ∃ u ∈ lowerApprox (powSetoid s n) R, (fun i ↦ Quotient.mk s (u i)) = q} :=
  rfl

/-- Definitional formula for `PaperLib.Setoid.quotientUpperRel`. -/
theorem quotientUpperRel_def (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    quotientUpperRel s R =
      {q | ∃ u ∈ upperApprox (powSetoid s n) R, (fun i ↦ Quotient.mk s (u i)) = q} :=
  rfl

/-- A projected tuple `(fun i ↦ Quotient.mk s (u i))` lies in `quotientLowerRel s R` iff
`u ∈ lowerApprox (powSetoid s n) R`. -/
theorem mk_mem_quotientLowerRel_iff {s : Setoid U} {n : ℕ} {R : Set (Fin n → U)}
    {u : Fin n → U} :
    (fun i ↦ Quotient.mk s (u i)) ∈ quotientLowerRel s R ↔
      u ∈ lowerApprox (powSetoid s n) R := by
  refine ⟨fun ⟨v, hv, hq⟩ ↦ ?_, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hrel : powSetoid s n v u := fun i ↦ Quotient.eq.mp (congrFun hq i)
  exact (isCrisp_lowerApprox (powSetoid s n) R hrel).mp hv

/-- A projected tuple `(fun i ↦ Quotient.mk s (u i))` lies in `quotientUpperRel s R` iff
`u ∈ upperApprox (powSetoid s n) R`. -/
theorem mk_mem_quotientUpperRel_iff {s : Setoid U} {n : ℕ} {R : Set (Fin n → U)}
    {u : Fin n → U} :
    (fun i ↦ Quotient.mk s (u i)) ∈ quotientUpperRel s R ↔
      u ∈ upperApprox (powSetoid s n) R := by
  refine ⟨fun ⟨v, hv, hq⟩ ↦ ?_, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hrel : powSetoid s n v u := fun i ↦ Quotient.eq.mp (congrFun hq i)
  exact (isCrisp_upperApprox (powSetoid s n) R hrel).mp hv

/-- Universal fiber characterization of `quotientLowerRel s R`. -/
theorem mem_quotientLowerRel_iff_forall {s : Setoid U} {n : ℕ} {R : Set (Fin n → U)}
    {q : Fin n → Quotient s} :
    q ∈ quotientLowerRel s R ↔
      ∀ v : Fin n → U, (fun i ↦ Quotient.mk s (v i)) = q → v ∈ R := by
  have hq : (fun i ↦ Quotient.mk s (q i).out) = q := funext fun i ↦ Quotient.out_eq (q i)
  rw [← hq, mk_mem_quotientLowerRel_iff, mem_lowerApprox]
  refine ⟨fun h v hv ↦ h v fun i ↦ Quotient.eq.mp (congrFun hv i).symm, fun h v hv ↦ h v ?_⟩
  exact funext fun i ↦ Quotient.sound (s.symm (hv i))

/-- Existential fiber characterization of `quotientUpperRel s R`. -/
theorem mem_quotientUpperRel_iff_exists {s : Setoid U} {n : ℕ} {R : Set (Fin n → U)}
    {q : Fin n → Quotient s} :
    q ∈ quotientUpperRel s R ↔
      ∃ v ∈ R, (fun i ↦ Quotient.mk s (v i)) = q := by
  constructor
  · rintro ⟨u, ⟨v, hvR, huv⟩, rfl⟩
    exact ⟨v, hvR, funext fun i ↦ Quotient.sound (s.symm (huv i))⟩
  · rintro ⟨v, hvR, rfl⟩
    exact ⟨v, subset_upperApprox (powSetoid s n) R hvR, rfl⟩

/-- The quotient lower relation is always contained in the quotient upper relation. -/
theorem quotientLowerRel_subset_quotientUpperRel (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    quotientLowerRel s R ⊆ quotientUpperRel s R :=
  fun _ ⟨u, hu, hq⟩ ↦ ⟨u, lowerApprox_subset_upperApprox (powSetoid s n) R hu, hq⟩

/-- Quotient lower and upper relations coincide if and only if `R` is `(powSetoid s n)`-crisp. -/
theorem quotientLowerRel_eq_quotientUpperRel_iff {s : Setoid U} {n : ℕ} {R : Set (Fin n → U)} :
    quotientLowerRel s R = quotientUpperRel s R ↔ IsCrisp (powSetoid s n) R := by
  rw [isCrisp_iff_upperApprox_eq_lowerApprox]
  constructor
  · intro h
    ext u
    rw [← mk_mem_quotientUpperRel_iff, ← mk_mem_quotientLowerRel_iff, h]
  · intro h
    ext q
    simp only [quotientLowerRel_def, quotientUpperRel_def, h]

end ProductAndQuotientRelations

/-! ### 4. Two-point splitting realization of nested `n`-ary relation pairs (`U × Bool`) -/

section TwoPointSplittingRealization

/-- First-coordinate equivalence relation on `U × Bool`, identifying `(u, false)` and `(u, true)`
for each `u : U`. -/
@[expose, instance_reducible]
def fstSetoid (U : Type*) : Setoid (U × Bool) where
  r p q := p.1 = q.1
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Definitional formula for `PaperLib.Setoid.fstSetoid`. -/
theorem fstSetoid_def (U : Type*) :
    fstSetoid U = ⟨fun p q ↦ p.1 = q.1, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩ :=
  rfl

/-- Relation evaluation for `PaperLib.Setoid.fstSetoid`. -/
@[grind =]
theorem fstSetoid_rel {U : Type*} (p q : U × Bool) : fstSetoid U p q ↔ p.1 = q.1 :=
  Iff.rfl

/-- `PaperLib.Setoid.fstSetoid U` coincides with the kernel `Setoid.ker Prod.fst`. -/
theorem fstSetoid_eq_ker_fst (U : Type*) : fstSetoid U = Setoid.ker Prod.fst :=
  rfl

/-- Canonical bijection `Quotient (fstSetoid U) ≃ U` induced by `Prod.fst`. -/
@[expose]
def fstSetoidQuotientEquiv (U : Type*) : Quotient (fstSetoid U) ≃ U where
  toFun := Quotient.lift Prod.fst fun _ _ h ↦ h
  invFun u := Quotient.mk (fstSetoid U) (u, false)
  left_inv q := by
    induction q using Quotient.ind with
    | _ p => exact Quotient.sound rfl
  right_inv _ := rfl

/-- Evaluation of `fstSetoidQuotientEquiv U` on a quotient class. -/
@[simp, grind =]
theorem fstSetoidQuotientEquiv_mk {U : Type*} (p : U × Bool) :
    fstSetoidQuotientEquiv U (Quotient.mk (fstSetoid U) p) = p.1 :=
  rfl

/-- Inverse evaluation of `fstSetoidQuotientEquiv U`. -/
@[simp, grind =]
theorem fstSetoidQuotientEquiv_symm_apply {U : Type*} (u : U) :
    (fstSetoidQuotientEquiv U).symm u = Quotient.mk (fstSetoid U) (u, false) :=
  rfl

/-- Two-point rough pair lift of `R₁ R₂ : Set (Fin n → U)` to `Fin n → U × Bool`, placing `R₂` on
the all-`false` section and `R₁` across full `fstSetoid` fibers. -/
@[expose]
def roughPairLift {U : Type*} {n : ℕ} (R₁ R₂ : Set (Fin n → U)) :
    Set (Fin n → U × Bool) :=
  {w | ((∀ i, (w i).2 = false) ∧ (fun i ↦ (w i).1) ∈ R₂) ∨ (fun i ↦ (w i).1) ∈ R₁}

/-- Definitional formula for `PaperLib.Setoid.roughPairLift`. -/
theorem roughPairLift_def {U : Type*} {n : ℕ} (R₁ R₂ : Set (Fin n → U)) :
    roughPairLift R₁ R₂ =
      {w | ((∀ i, (w i).2 = false) ∧ (fun i ↦ (w i).1) ∈ R₂) ∨ (fun i ↦ (w i).1) ∈ R₁} :=
  rfl

/-- Membership characterization for `PaperLib.Setoid.roughPairLift`. -/
@[simp, grind =]
theorem mem_roughPairLift {U : Type*} {n : ℕ} {R₁ R₂ : Set (Fin n → U)}
    {w : Fin n → U × Bool} :
    w ∈ roughPairLift R₁ R₂ ↔
      ((∀ i, (w i).2 = false) ∧ (fun i ↦ (w i).1) ∈ R₂) ∨ (fun i ↦ (w i).1) ∈ R₁ :=
  Iff.rfl

/-- Unconditional upper-approximation realization: whenever `R₁ ⊆ R₂`, the upper approximation of
`roughPairLift R₁ R₂` under `powSetoid (fstSetoid U) n` is the preimage of `R₂` for every `n : ℕ`.
-/
theorem mem_upperApprox_roughPairLift_iff {U : Type*} {n : ℕ} {R₁ R₂ : Set (Fin n → U)}
    (hR : R₁ ⊆ R₂) (w : Fin n → U × Bool) :
    w ∈ upperApprox (powSetoid (fstSetoid U) n) (roughPairLift R₁ R₂) ↔
      (fun i ↦ (w i).1) ∈ R₂ := by
  simp only [mem_upperApprox, powSetoid_rel, fstSetoid_rel, mem_roughPairLift]
  constructor
  · rintro ⟨v, (⟨_, hv₂⟩ | hv₁), hwv⟩
    · rwa [funext hwv]
    · rw [funext hwv]
      exact hR hv₁
  · intro hw₂
    exact ⟨fun i ↦ ((w i).1, false), Or.inl ⟨fun _ ↦ rfl, hw₂⟩, fun _ ↦ rfl⟩

/-- Set-level upper-approximation identity for `roughPairLift R₁ R₂` when `R₁ ⊆ R₂`. -/
theorem upperApprox_roughPairLift {U : Type*} {n : ℕ} {R₁ R₂ : Set (Fin n → U)}
    (hR : R₁ ⊆ R₂) :
    upperApprox (powSetoid (fstSetoid U) n) (roughPairLift R₁ R₂) =
      (fun w i ↦ (w i).1) ⁻¹' R₂ :=
  Set.ext (mem_upperApprox_roughPairLift_iff hR)

/-- Positive-arity lower-approximation realization: for `[NeZero n]`, the lower approximation of
`roughPairLift R₁ R₂` under `powSetoid (fstSetoid U) n` is the preimage of `R₁`. -/
theorem mem_lowerApprox_roughPairLift_iff {U : Type*} {n : ℕ} [NeZero n]
    (R₁ R₂ : Set (Fin n → U)) (w : Fin n → U × Bool) :
    w ∈ lowerApprox (powSetoid (fstSetoid U) n) (roughPairLift R₁ R₂) ↔
      (fun i ↦ (w i).1) ∈ R₁ := by
  simp only [mem_lowerApprox, powSetoid_rel, fstSetoid_rel, mem_roughPairLift]
  constructor
  · intro hw
    rcases hw (fun i ↦ ((w i).1, true)) (fun _ ↦ rfl) with ⟨hfalse, _⟩ | hw₁
    · exact absurd (hfalse 0).symm Bool.false_ne_true
    · exact hw₁
  · intro hw₁ v hwv
    exact Or.inr (funext hwv ▸ hw₁)

/-- Set-level lower-approximation identity for `roughPairLift R₁ R₂` when `[NeZero n]`. -/
theorem lowerApprox_roughPairLift {U : Type*} {n : ℕ} [NeZero n] (R₁ R₂ : Set (Fin n → U)) :
    lowerApprox (powSetoid (fstSetoid U) n) (roughPairLift R₁ R₂) =
      (fun w i ↦ (w i).1) ⁻¹' R₁ :=
  Set.ext (mem_lowerApprox_roughPairLift_iff R₁ R₂)

/-- Pushing the quotient lower relation of `roughPairLift R₁ R₂` along `fstSetoidQuotientEquiv U`
recovers `R₁` whenever `[NeZero n]`. -/
theorem image_quotientLowerRel_roughPairLift {U : Type*} {n : ℕ} [NeZero n]
    (R₁ R₂ : Set (Fin n → U)) :
    (fun q i ↦ fstSetoidQuotientEquiv U (q i)) ''
        (quotientLowerRel (fstSetoid U) (roughPairLift R₁ R₂)) = R₁ := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
    simpa only [fstSetoidQuotientEquiv_mk] using
      (mem_lowerApprox_roughPairLift_iff R₁ R₂ w).mp hw
  · intro hx
    refine ⟨fun i ↦ Quotient.mk (fstSetoid U) (x i, false), ?_, funext fun _ ↦ rfl⟩
    rw [mk_mem_quotientLowerRel_iff, mem_lowerApprox_roughPairLift_iff]
    exact hx

/-- Pushing the quotient upper relation of `roughPairLift R₁ R₂` along `fstSetoidQuotientEquiv U`
recovers `R₂` whenever `R₁ ⊆ R₂`. -/
theorem image_quotientUpperRel_roughPairLift {U : Type*} {n : ℕ} {R₁ R₂ : Set (Fin n → U)}
    (hR : R₁ ⊆ R₂) :
    (fun q i ↦ fstSetoidQuotientEquiv U (q i)) ''
        (quotientUpperRel (fstSetoid U) (roughPairLift R₁ R₂)) = R₂ := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
    simpa only [fstSetoidQuotientEquiv_mk] using
      (mem_upperApprox_roughPairLift_iff hR w).mp hw
  · intro hx
    refine ⟨fun i ↦ Quotient.mk (fstSetoid U) (x i, false), ?_, funext fun _ ↦ rfl⟩
    rw [mk_mem_quotientUpperRel_iff, mem_upperApprox_roughPairLift_iff hR]
    exact hx

/-- Sharpness of `[NeZero n]` in `mem_lowerApprox_roughPairLift_iff`: at `n = 0`, `R₁ = ∅`, and
`R₂ = Set.univ`, the empty tuple `![]` belongs to the lower approximation of
`roughPairLift ∅ Set.univ`, whereas its first-coordinate projection is not in `∅`. -/
theorem vecEmpty_mem_lowerApprox_roughPairLift_zero (U : Type*) :
    (![] : Fin 0 → U × Bool) ∈
        lowerApprox (powSetoid (fstSetoid U) 0)
          (roughPairLift (∅ : Set (Fin 0 → U)) Set.univ) ∧
      (fun i ↦ ((![] : Fin 0 → U × Bool) i).1) ∉ (∅ : Set (Fin 0 → U)) :=
  ⟨fun _ _ ↦ Or.inl ⟨fun i ↦ i.elim0, Set.mem_univ _⟩, Set.notMem_empty _⟩

end TwoPointSplittingRealization

end PaperLib.Setoid
