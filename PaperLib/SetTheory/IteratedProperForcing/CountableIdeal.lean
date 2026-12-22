module

public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import PaperLib.SetTheory.Cardinal.NormalIdeal

/-!
# Fine and Normal Ideals on $[X]^{\le\omega}$ and the Nonstationary Ideal

This module develops diagonal unions `Set.CountableSubset.diagUnion`, fine ideals
`Set.CountableSubset.IsFineIdeal`, normal ideals `Set.CountableSubset.IsNormalIdeal`, fine normal
ideals `Set.CountableSubset.IsFineNormalIdeal`, and the nonstationary ideal
`Set.CountableSubset.nonstationaryIdeal` on the poset $[X]^{\le\omega}$ (`Set.CountableSubset X`)
of countable subsets of an arbitrary type $X$.

## Main declarations

- `Set.CountableSubset.diagUnion`: diagonal union
  $\nabla_{x \in X} A_x = \{a \in [X]^{\le\omega} \mid \exists x \in a,\; a \in A_x\}$ on
  `CountableSubset X`, De Morgan dual to `Set.CountableSubset.diagInter`, with monotonicity,
  distribution over binary unions, and splitting along a cover $X = H_0 \cup H_1$.
- `Set.CountableSubset.IsFineIdeal`: proper, countably complete ideals on
  `Set (CountableSubset X)` containing $\{a \mid x \notin a\}$ for all $x \in X$, closed under
  positive ideal restriction and diagonal-intersection localization.
- `Set.CountableSubset.IsNormalIdeal`: proper ideals on `Set (CountableSubset X)` closed under
  diagonal unions `diagUnion`, equivalent to Fodor's pressing-down property for choice-regressive
  maps (`Set.CountableSubset.isNormalIdeal_iff_fodor`) and closed under positive restriction.
- `Set.CountableSubset.IsFineNormalIdeal`: fine normal ideals on `Set (CountableSubset X)`, closed
  under positive restriction and extending `nonstationaryIdeal X` (proved via Kueker's finitary
  Skolem hull characterization `exists_skolemClosedSet_subset_of_isClub` and induction on tuple
  length).
- `Set.CountableSubset.nonstationaryIdeal`: the ideal of nonstationary subsets of
  `CountableSubset X`, dual to `clubFilter X`, unconditionally a fine normal ideal and the least
  fine normal ideal on `Set (CountableSubset X)`.
- Concrete witnesses and separations: fine normality of `nonstationaryIdeal` on $\omega_1$ and
  `Set ℕ`; `Order.Ideal.principal ({⊥}ᶜ)` on `Set ℕ` separating countably complete normal ideals
  from fine ideals; and `Set.CountableSubset.nonCofinalIdeal` on $\omega_1$ and `Set ℕ` separating
  fine ideals from normal ideals.

## References

* Tanmay Inamdar, *A Ramsey theorem for the reals*, arXiv:2405.18431 (2024) (source licensed
  under CC BY 4.0).
-/

public section

universe u

namespace Set.CountableSubset

section DiagUnion

variable {X : Type u}

/-- Diagonal union
$\nabla_{x \in X} A_x = \{a \in [X]^{\le\omega} \mid \exists x \in a,\; a \in A_x\}$ of an
`X`-indexed family of subsets of `CountableSubset X`. -/
def diagUnion (A : X → Set (CountableSubset X)) : Set (CountableSubset X) :=
  {a | ∃ x ∈ a, a ∈ A x}

/-- Unfolding equation for `Set.CountableSubset.diagUnion`. -/
theorem diagUnion_def (A : X → Set (CountableSubset X)) :
    diagUnion A = {a | ∃ x ∈ a, a ∈ A x} := by rfl

/-- Membership characterization of `Set.CountableSubset.diagUnion`. -/
@[simp, grind =]
theorem mem_diagUnion_iff {A : X → Set (CountableSubset X)} {a : CountableSubset X} :
    a ∈ diagUnion A ↔ ∃ x ∈ a, a ∈ A x := Iff.rfl

/-- The complement of `diagUnion A` equals the diagonal intersection of `(A x)ᶜ`. -/
theorem compl_diagUnion (A : X → Set (CountableSubset X)) :
    (diagUnion A)ᶜ = diagInter fun x ↦ (A x)ᶜ := by
  ext a
  simp only [Set.mem_compl_iff, mem_diagUnion_iff, mem_diagInter_iff, not_exists, not_and]

/-- The diagonal union of `(C x)ᶜ` equals the complement of `diagInter C`. -/
theorem diagUnion_compl (C : X → Set (CountableSubset X)) :
    diagUnion (fun x ↦ (C x)ᶜ) = (diagInter C)ᶜ := by
  ext a
  simp only [mem_diagUnion_iff, Set.mem_compl_iff, mem_diagInter_iff, not_forall, exists_prop]

/-- The complement of `diagInter C` equals `diagUnion (fun x ↦ (C x)ᶜ)`. -/
theorem compl_diagInter (C : X → Set (CountableSubset X)) :
    (diagInter C)ᶜ = diagUnion fun x ↦ (C x)ᶜ :=
  (diagUnion_compl C).symm

/-- Pointwise monotonicity of `Set.CountableSubset.diagUnion`. -/
@[gcongr]
theorem diagUnion_mono {A B : X → Set (CountableSubset X)} (h : ∀ x, A x ⊆ B x) :
    diagUnion A ⊆ diagUnion B :=
  fun _ ⟨x, hxa, ha⟩ ↦ ⟨x, hxa, h x ha⟩

/-- The diagonal union of the constant empty family is empty. -/
@[simp, grind =]
theorem diagUnion_empty : diagUnion (fun _ : X ↦ (∅ : Set (CountableSubset X))) = ∅ := by
  ext a
  simp only [mem_diagUnion_iff, Set.mem_empty_iff_false, and_false, exists_false]

/-- Every diagonal union `diagUnion A` is contained in the full indexed union `⋃ x, A x`. -/
theorem diagUnion_subset_iUnion (A : X → Set (CountableSubset X)) :
    diagUnion A ⊆ ⋃ x, A x :=
  fun _ ⟨x, _, ha⟩ ↦ Set.mem_iUnion_of_mem x ha

/-- Diagonal union commutes with pointwise binary unions. -/
theorem diagUnion_union (A B : X → Set (CountableSubset X)) :
    diagUnion (fun x ↦ A x ∪ B x) = diagUnion A ∪ diagUnion B := by
  ext a
  simp only [mem_diagUnion_iff, Set.mem_union]
  exact ⟨fun ⟨x, hxa, hab⟩ ↦ hab.elim (fun hA ↦ Or.inl ⟨x, hxa, hA⟩)
      (fun hB ↦ Or.inr ⟨x, hxa, hB⟩),
    fun h ↦ h.elim (fun ⟨x, hxa, hA⟩ ↦ ⟨x, hxa, Or.inl hA⟩)
      (fun ⟨x, hxa, hB⟩ ↦ ⟨x, hxa, Or.inr hB⟩)⟩

/-- Splitting a diagonal union along a two-piece cover `H₀ ∪ H₁ = Set.univ` of `X`. -/
theorem diagUnion_ite_union {H₀ H₁ : Set X} [DecidablePred (· ∈ H₀)] [DecidablePred (· ∈ H₁)]
    (hcov : H₀ ∪ H₁ = Set.univ) (A : X → Set (CountableSubset X)) :
    diagUnion A =
      diagUnion (fun x ↦ if x ∈ H₀ then A x else ∅) ∪
        diagUnion (fun x ↦ if x ∈ H₁ then A x else ∅) := by
  rw [← diagUnion_union]
  congr 1
  funext x
  have hx : x ∈ H₀ ∪ H₁ := hcov ▸ Set.mem_univ x
  rcases hx with h0 | h1
  · by_cases h1 : x ∈ H₁ <;> simp [h0, h1]
  · by_cases h0 : x ∈ H₀ <;> simp [h0, h1]

end DiagUnion

section FineNormalIdeals

variable {X : Type u}

/-- An ideal `I : Order.Ideal (Set (CountableSubset X))` is *fine* if it is proper (`I ≠ ⊤`),
countably complete, and contains `{a : CountableSubset X | x ∉ a}` for every `x : X`. -/
def IsFineIdeal (I : Order.Ideal (Set (CountableSubset X))) : Prop :=
  I ≠ ⊤ ∧ I.IsCountablyComplete ∧ ∀ x : X, {a : CountableSubset X | x ∉ a} ∈ I

/-- Unfolding equation for `Set.CountableSubset.IsFineIdeal`. -/
theorem isFineIdeal_def (I : Order.Ideal (Set (CountableSubset X))) :
    IsFineIdeal I =
      (I ≠ ⊤ ∧ I.IsCountablyComplete ∧ ∀ x : X, {a : CountableSubset X | x ∉ a} ∈ I) := by rfl

/-- Characterization of `Set.CountableSubset.IsFineIdeal`. -/
@[simp, grind =]
theorem isFineIdeal_iff {I : Order.Ideal (Set (CountableSubset X))} :
    IsFineIdeal I ↔
      I ≠ ⊤ ∧ I.IsCountablyComplete ∧ ∀ x : X, {a : CountableSubset X | x ∉ a} ∈ I := Iff.rfl

/-- Every fine ideal is distinct from `⊤`. -/
theorem IsFineIdeal.ne_top {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineIdeal I) :
    I ≠ ⊤ := hI.1

/-- Every fine ideal satisfies `Order.Ideal.IsProper`. -/
theorem IsFineIdeal.isProper {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineIdeal I) :
    I.IsProper :=
  Order.Ideal.isProper_of_ne_top hI.ne_top

/-- `Set.univ` does not belong to any fine ideal. -/
theorem IsFineIdeal.univ_notMem {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineIdeal I) :
    (Set.univ : Set (CountableSubset X)) ∉ I :=
  Order.Ideal.top_notMem_iff_ne_top.mpr hI.ne_top

/-- Every fine ideal is countably complete. -/
theorem IsFineIdeal.isCountablyComplete {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineIdeal I) : I.IsCountablyComplete := hI.2.1

/-- For every `x : X`, `{a : CountableSubset X | x ∉ a}` belongs to any fine ideal `I`. -/
theorem IsFineIdeal.notMem_setOf_mem_ideal {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineIdeal I) (x : X) : {a : CountableSubset X | x ∉ a} ∈ I := hI.2.2 x

/-- For every `x : X`, `{a : CountableSubset X | x ∈ a}` belongs to the dual filter of any fine
ideal `I`. -/
theorem IsFineIdeal.mem_dualFilter_setOf_mem {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineIdeal I) (x : X) : {a : CountableSubset X | x ∈ a} ∈ I.dualFilter := by
  rw [Order.Ideal.mem_dualFilter_iff]
  exact hI.notMem_setOf_mem_ideal x

/-- Restricting a fine ideal `I` to an `I`-positive set `A ∉ I` yields a fine ideal. -/
theorem IsFineIdeal.restrict {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineIdeal I)
    {A : Set (CountableSubset X)} (hA : A ∉ I) : IsFineIdeal (I.restrict A) :=
  ⟨Order.Ideal.restrict_ne_top_iff.mpr hA, hI.isCountablyComplete.restrict A,
    fun x ↦ I.le_restrict A (hI.notMem_setOf_mem_ideal x)⟩

/-- If `I` is a fine ideal on `CountableSubset X` and `C : X → Set (CountableSubset X)`, then
every `C x` belongs to `(I.restrict (diagInter C)).dualFilter`. -/
theorem IsFineIdeal.mem_dualFilter_restrict_of_diagInter
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineIdeal I)
    (C : X → Set (CountableSubset X)) (x : X) :
    C x ∈ (I.restrict (diagInter C)).dualFilter := by
  rw [Order.Ideal.mem_dualFilter_iff, Order.Ideal.mem_restrict_iff]
  refine I.lower (fun a ⟨ha_diag, ha_not⟩ ↦ ?_) (hI.notMem_setOf_mem_ideal x)
  exact fun hx ↦ ha_not (mem_diagInter_iff.mp ha_diag x hx)

/-- An ideal `I : Order.Ideal (Set (CountableSubset X))` is *normal* if it is proper (`I ≠ ⊤`)
and closed under diagonal unions `diagUnion`. -/
def IsNormalIdeal (I : Order.Ideal (Set (CountableSubset X))) : Prop :=
  I ≠ ⊤ ∧ ∀ A : X → Set (CountableSubset X), (∀ x, A x ∈ I) → diagUnion A ∈ I

/-- Unfolding equation for `Set.CountableSubset.IsNormalIdeal`. -/
theorem isNormalIdeal_def (I : Order.Ideal (Set (CountableSubset X))) :
    IsNormalIdeal I =
      (I ≠ ⊤ ∧ ∀ A : X → Set (CountableSubset X), (∀ x, A x ∈ I) → diagUnion A ∈ I) := by rfl

/-- Characterization of `Set.CountableSubset.IsNormalIdeal`. -/
@[simp, grind =]
theorem isNormalIdeal_iff {I : Order.Ideal (Set (CountableSubset X))} :
    IsNormalIdeal I ↔
      I ≠ ⊤ ∧ ∀ A : X → Set (CountableSubset X), (∀ x, A x ∈ I) → diagUnion A ∈ I := Iff.rfl

/-- Every normal ideal is distinct from `⊤`. -/
theorem IsNormalIdeal.ne_top {I : Order.Ideal (Set (CountableSubset X))} (hI : IsNormalIdeal I) :
    I ≠ ⊤ := hI.1

/-- Every normal ideal satisfies `Order.Ideal.IsProper`. -/
theorem IsNormalIdeal.isProper {I : Order.Ideal (Set (CountableSubset X))} (hI : IsNormalIdeal I) :
    I.IsProper :=
  Order.Ideal.isProper_of_ne_top hI.ne_top

/-- `Set.univ` does not belong to any normal ideal. -/
theorem IsNormalIdeal.univ_notMem {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsNormalIdeal I) : (Set.univ : Set (CountableSubset X)) ∉ I :=
  Order.Ideal.top_notMem_iff_ne_top.mpr hI.ne_top

/-- Every normal ideal is closed under diagonal unions `diagUnion`. -/
theorem IsNormalIdeal.diagUnion_mem {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsNormalIdeal I) {A : X → Set (CountableSubset X)} (hA : ∀ x, A x ∈ I) :
    diagUnion A ∈ I := hI.2 A hA

/-- The dual filter of any normal ideal on `CountableSubset X` is closed under `diagInter`. -/
theorem IsNormalIdeal.diagInter_mem_dualFilter {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsNormalIdeal I) {C : X → Set (CountableSubset X)} (hC : ∀ x, C x ∈ I.dualFilter) :
    diagInter C ∈ I.dualFilter := by
  rw [Order.Ideal.mem_dualFilter_iff, compl_diagInter]
  exact hI.diagUnion_mem fun x ↦ Order.Ideal.mem_dualFilter_iff.mp (hC x)

/-- Pressing-down theorem for normal ideals on `CountableSubset X`: every choice-regressive
function `f` on an `I`-positive set `A ∉ I` has an `I`-positive fiber `{a ∈ A | f a = x₀} ∉ I`. -/
theorem IsNormalIdeal.exists_notMem_fiber_of_isChoiceRegressiveOn
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsNormalIdeal I)
    {A : Set (CountableSubset X)} (hA : A ∉ I) {f : CountableSubset X → X}
    (hf : IsChoiceRegressiveOn f A) : ∃ x₀ : X, {a ∈ A | f a = x₀} ∉ I := by
  by_contra! hall
  have hsub : A ⊆ diagUnion fun x ↦ {a ∈ A | f a = x} := fun a ha ↦ ⟨f a, hf a ha, ha, rfl⟩
  exact hA (I.lower hsub (hI.diagUnion_mem hall))

/-- Fodor pressing-down characterization of normal ideals on `CountableSubset X`. -/
theorem isNormalIdeal_iff_fodor {I : Order.Ideal (Set (CountableSubset X))} :
    IsNormalIdeal I ↔
      I ≠ ⊤ ∧ ∀ A : Set (CountableSubset X), A ∉ I →
        ∀ f : CountableSubset X → X, IsChoiceRegressiveOn f A →
          ∃ x₀ : X, {a ∈ A | f a = x₀} ∉ I := by
  refine ⟨fun hI ↦ ⟨hI.ne_top, fun _ hA _ hf ↦
      hI.exists_notMem_fiber_of_isChoiceRegressiveOn hA hf⟩,
    fun ⟨hne, hfodor⟩ ↦ ⟨hne, fun A hA ↦ ?_⟩⟩
  by_contra hnot
  have hne_diag : (diagUnion A).Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦
    hnot (hemp ▸ I.bot_mem)
  obtain ⟨_, x₀, _, _⟩ := hne_diag
  classical
  let f : CountableSubset X → X := fun a ↦
    if ha : ∃ x ∈ a, a ∈ A x then ha.choose else x₀
  have hf : IsChoiceRegressiveOn f (diagUnion A) := fun a ha ↦ by
    have hex : ∃ x ∈ a, a ∈ A x := mem_diagUnion_iff.mp ha
    simpa only [f, hex, ↓reduceDIte] using hex.choose_spec.1
  obtain ⟨y, hy⟩ := hfodor (diagUnion A) hnot f hf
  have hsub : {a ∈ diagUnion A | f a = y} ⊆ A y := by
    rintro a ⟨ha, rfl⟩
    have hex : ∃ x ∈ a, a ∈ A x := mem_diagUnion_iff.mp ha
    simpa only [f, hex, ↓reduceDIte] using hex.choose_spec.2
  exact hy (I.lower hsub (hA y))

/-- Restricting a normal ideal `I` to an `I`-positive set `A ∉ I` yields a normal ideal. -/
theorem IsNormalIdeal.restrict {I : Order.Ideal (Set (CountableSubset X))} (hI : IsNormalIdeal I)
    {A : Set (CountableSubset X)} (hA : A ∉ I) : IsNormalIdeal (I.restrict A) := by
  refine ⟨Order.Ideal.restrict_ne_top_iff.mpr hA, fun B hB ↦ ?_⟩
  rw [Order.Ideal.mem_restrict_iff]
  have heq : A ∩ diagUnion B = diagUnion fun x ↦ A ∩ B x := by
    ext a
    simp only [Set.mem_inter_iff, mem_diagUnion_iff]
    exact ⟨fun ⟨haA, x, hxa, haB⟩ ↦ ⟨x, hxa, haA, haB⟩,
      fun ⟨x, hxa, haA, haB⟩ ↦ ⟨haA, x, hxa, haB⟩⟩
  rw [heq]
  exact hI.diagUnion_mem hB

/-- An ideal `I : Order.Ideal (Set (CountableSubset X))` is a *fine normal ideal* if it is both
fine and normal. -/
def IsFineNormalIdeal (I : Order.Ideal (Set (CountableSubset X))) : Prop :=
  IsFineIdeal I ∧ IsNormalIdeal I

/-- Unfolding equation for `Set.CountableSubset.IsFineNormalIdeal`. -/
theorem isFineNormalIdeal_def (I : Order.Ideal (Set (CountableSubset X))) :
    IsFineNormalIdeal I = (IsFineIdeal I ∧ IsNormalIdeal I) := by rfl

/-- Characterization of `Set.CountableSubset.IsFineNormalIdeal`. -/
@[simp, grind =]
theorem isFineNormalIdeal_iff {I : Order.Ideal (Set (CountableSubset X))} :
    IsFineNormalIdeal I ↔ IsFineIdeal I ∧ IsNormalIdeal I := Iff.rfl

/-- Every fine normal ideal is fine. -/
theorem IsFineNormalIdeal.isFineIdeal {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) : IsFineIdeal I := hI.1

/-- Every fine normal ideal is normal. -/
theorem IsFineNormalIdeal.isNormalIdeal {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) : IsNormalIdeal I := hI.2

/-- Every fine normal ideal is distinct from `⊤`. -/
theorem IsFineNormalIdeal.ne_top {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) : I ≠ ⊤ := hI.1.ne_top

/-- Every fine normal ideal satisfies `Order.Ideal.IsProper`. -/
theorem IsFineNormalIdeal.isProper {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) : I.IsProper := hI.1.isProper

/-- `Set.univ` does not belong to any fine normal ideal. -/
theorem IsFineNormalIdeal.univ_notMem {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) : (Set.univ : Set (CountableSubset X)) ∉ I := hI.1.univ_notMem

/-- Every fine normal ideal is countably complete. -/
theorem IsFineNormalIdeal.isCountablyComplete {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) : I.IsCountablyComplete := hI.1.isCountablyComplete

/-- Restricting a fine normal ideal `I` to an `I`-positive set `A ∉ I` yields a fine normal
ideal. -/
theorem IsFineNormalIdeal.restrict {I : Order.Ideal (Set (CountableSubset X))}
    (hI : IsFineNormalIdeal I) {A : Set (CountableSubset X)} (hA : A ∉ I) :
    IsFineNormalIdeal (I.restrict A) :=
  ⟨hI.isFineIdeal.restrict hA, hI.isNormalIdeal.restrict hA⟩

private lemma IsFineNormalIdeal.skolemObstruction_mem
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I) :
    ∀ (n : ℕ) (h : List X → CountableSubset X),
      {a : CountableSubset X |
        ∃ u : List X, u.length = n ∧ (∀ x ∈ u, x ∈ a) ∧ ¬ h u ≤ a} ∈ I
  | 0, h => by
    have hU : (⋃ y : h [], {a : CountableSubset X | y.val ∉ a}) ∈ I :=
      hI.isCountablyComplete.iUnion_mem fun y ↦ hI.isFineIdeal.notMem_setOf_mem_ideal y.val
    refine I.lower (fun a ⟨u, hu_len, _, hu_not⟩ ↦ ?_) hU
    rw [List.length_eq_zero_iff] at hu_len
    subst hu_len
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, not_exists] at hnot
    exact hu_not fun y hy ↦ Classical.not_not.mp (hnot y hy)
  | n + 1, h => by
    let A : X → Set (CountableSubset X) := fun x ↦
      {a : CountableSubset X |
        ∃ v : List X, v.length = n ∧ (∀ z ∈ v, z ∈ a) ∧ ¬ h (x :: v) ≤ a}
    have hA : ∀ x, A x ∈ I := fun x ↦
      IsFineNormalIdeal.skolemObstruction_mem hI n (fun v ↦ h (x :: v))
    refine I.lower (fun a ⟨u, hu_len, hu_mem, hu_not⟩ ↦ ?_)
      (hI.isNormalIdeal.diagUnion_mem hA)
    cases u with
    | nil => simp at hu_len
    | cons x v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu_len
      exact ⟨x, hu_mem x List.mem_cons_self, v, hu_len,
        fun z hz ↦ hu_mem z (List.mem_cons_of_mem x hz), hu_not⟩

/-- For every finitary Skolem map `h : List X → CountableSubset X`, the complement
`(skolemClosedSet h)ᶜ` belongs to every fine normal ideal on `CountableSubset X`. -/
theorem IsFineNormalIdeal.compl_skolemClosedSet_mem
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I)
    (h : List X → CountableSubset X) : (skolemClosedSet h)ᶜ ∈ I := by
  have heq : (skolemClosedSet h)ᶜ =
      ⋃ n : ℕ, {a : CountableSubset X |
        ∃ u : List X, u.length = n ∧ (∀ x ∈ u, x ∈ a) ∧ ¬ h u ≤ a} := by
    ext a
    simp only [Set.mem_compl_iff, mem_skolemClosedSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    push Not
    exact ⟨fun ⟨u, hu, hnot⟩ ↦ ⟨u.length, u, rfl, hu, hnot⟩,
      fun ⟨_, u, _, hu, hnot⟩ ↦ ⟨u, hu, hnot⟩⟩
  rw [heq]
  exact hI.isCountablyComplete _ fun n ↦ hI.skolemObstruction_mem n h

/-- Every nonstationary subset of `CountableSubset X` belongs to every fine normal ideal on
`CountableSubset X`. -/
theorem IsFineNormalIdeal.notMem_of_not_isStationary
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I)
    {S : Set (CountableSubset X)} (hS : ¬ IsStationary S) : S ∈ I := by
  obtain ⟨𝒞, h𝒞, hdisj⟩ := not_isStationary_iff.mp hS
  obtain ⟨h, hh𝒞⟩ := exists_skolemClosedSet_subset_of_isClub h𝒞
  refine I.lower (show S ⊆ (skolemClosedSet h)ᶜ from
    fun _ haS ha_sk ↦ Set.disjoint_left.mp hdisj haS (hh𝒞 ha_sk))
    (hI.compl_skolemClosedSet_mem h)

/-- Every club in `CountableSubset X` belongs to the dual filter of any fine normal ideal. -/
theorem IsFineNormalIdeal.isClub_mem_dualFilter
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I)
    {𝒞 : Set (CountableSubset X)} (h𝒞 : IsClub 𝒞) : 𝒞 ∈ I.dualFilter := by
  rw [Order.Ideal.mem_dualFilter_iff]
  exact hI.notMem_of_not_isStationary (not_isStationary_iff.mpr ⟨𝒞, h𝒞, disjoint_compl_left⟩)

/-- The dual filter of every fine normal ideal on `CountableSubset X` refines `clubFilter X`. -/
theorem IsFineNormalIdeal.dualFilter_le_clubFilter
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I) :
    I.dualFilter ≤ clubFilter X := by
  intro ℱ hℱ
  obtain ⟨𝒞, h𝒞, hsub⟩ := mem_clubFilter_iff.mp hℱ
  exact Filter.mem_of_superset (hI.isClub_mem_dualFilter h𝒞) hsub

/-- Every `I`-positive subset of `CountableSubset X` for a fine normal ideal `I` is stationary. -/
theorem IsFineNormalIdeal.isStationary_of_notMem
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I)
    {A : Set (CountableSubset X)} (hA : A ∉ I) : IsStationary A :=
  fun 𝒞 h𝒞 ↦ by
    by_contra! hemp
    have hdisj : Disjoint A 𝒞 := Set.disjoint_iff_inter_eq_empty.mpr hemp
    exact hA (hI.notMem_of_not_isStationary (not_isStationary_iff.mpr ⟨𝒞, h𝒞, hdisj⟩))

end FineNormalIdeals

section NonstationaryIdeal

variable {X : Type u}

variable (X) in
/-- The nonstationary ideal $\mathrm{NS}([X]^{\le\omega})$ consisting of all nonstationary
families in `CountableSubset X`. -/
def nonstationaryIdeal : Order.Ideal (Set (CountableSubset X)) where
  carrier := {S : Set (CountableSubset X) | ¬ IsStationary S}
  lower' _ _ hST hT hS := hT (hS.mono hST)
  nonempty' := ⟨∅, fun h ↦ by obtain ⟨_, ha⟩ := h.nonempty; exact ha⟩
  directed' S hS T hT := ⟨S ∪ T, by
    change ¬ IsStationary (S ∪ T)
    rw [isStationary_iff_compl_notMem_clubFilter, not_not, Set.compl_union]
    exact Filter.inter_mem
      (Classical.not_not.mp (isStationary_iff_compl_notMem_clubFilter.not.mp hS))
      (Classical.not_not.mp (isStationary_iff_compl_notMem_clubFilter.not.mp hT)),
    Set.subset_union_left, Set.subset_union_right⟩

/-- Underlying carrier of `Set.CountableSubset.nonstationaryIdeal X`. -/
theorem coe_nonstationaryIdeal (X : Type u) :
    (nonstationaryIdeal X : Set (Set (CountableSubset X))) = {S | ¬ IsStationary S} := by rfl

/-- Membership characterization of `Set.CountableSubset.nonstationaryIdeal`. -/
@[simp, grind =]
theorem mem_nonstationaryIdeal_iff {S : Set (CountableSubset X)} :
    S ∈ nonstationaryIdeal X ↔ ¬ IsStationary S := Iff.rfl

/-- Stationary families are precisely the `nonstationaryIdeal X`-positive sets. -/
theorem notMem_nonstationaryIdeal_iff_isStationary {S : Set (CountableSubset X)} :
    S ∉ nonstationaryIdeal X ↔ IsStationary S := not_not

/-- The dual filter of `nonstationaryIdeal X` is `clubFilter X`. -/
@[simp, grind =]
theorem dualFilter_nonstationaryIdeal (X : Type u) :
    (nonstationaryIdeal X).dualFilter = clubFilter X := by
  ext ℱ
  rw [Order.Ideal.mem_dualFilter_iff, mem_nonstationaryIdeal_iff,
    isStationary_iff_compl_notMem_clubFilter, not_not, compl_compl]

/-- For every type `X : Type u`, `nonstationaryIdeal X` is a fine normal ideal on
`CountableSubset X`. -/
theorem nonstationaryIdeal_isFineNormalIdeal (X : Type u) :
    IsFineNormalIdeal (nonstationaryIdeal X) := by
  refine ⟨⟨?_, fun f hf ↦ ?_, fun x ↦ ?_⟩, ⟨?_, fun A hA ↦ ?_⟩⟩
  · exact Order.Ideal.top_notMem_iff_ne_top.mp
      (notMem_nonstationaryIdeal_iff_isStationary.mpr IsClub.univ.isStationary)
  · rw [mem_nonstationaryIdeal_iff, isStationary_iUnion_nat_iff]
    rintro ⟨n, hn⟩
    exact mem_nonstationaryIdeal_iff.mp (hf n) hn
  · refine mem_nonstationaryIdeal_iff.mpr (not_isStationary_iff.mpr
      ⟨Set.Ici (singleton x), isClub_Ici (singleton x), Set.disjoint_left.mpr fun a ha hle ↦ ?_⟩)
    exact ha (singleton_le_iff.mp hle)
  · exact Order.Ideal.top_notMem_iff_ne_top.mp
      (notMem_nonstationaryIdeal_iff_isStationary.mpr IsClub.univ.isStationary)
  · choose C hC_club hC_disj using fun x ↦ not_isStationary_iff.mp (mem_nonstationaryIdeal_iff.mp
      (hA x))
    refine mem_nonstationaryIdeal_iff.mpr (not_isStationary_iff.mpr
      ⟨diagInter C, IsClub.diagInter hC_club, Set.disjoint_left.mpr fun a ha_diag ha_inter ↦ ?_⟩)
    rcases mem_diagUnion_iff.mp ha_diag with ⟨x, hxa, hxA⟩
    exact Set.disjoint_left.mp (hC_disj x) hxA (mem_diagInter_iff.mp ha_inter x hxa)

/-- Minimality of `nonstationaryIdeal X`: every fine normal ideal on `CountableSubset X` contains
`nonstationaryIdeal X`. -/
theorem nonstationaryIdeal_le_of_isFineNormalIdeal
    {I : Order.Ideal (Set (CountableSubset X))} (hI : IsFineNormalIdeal I) :
    nonstationaryIdeal X ≤ I :=
  fun _ hS ↦ hI.notMem_of_not_isStationary (mem_nonstationaryIdeal_iff.mp hS)

end NonstationaryIdeal

section Witnesses

open scoped Cardinal

/-- Concrete uncountable cardinal witness: `nonstationaryIdeal` on
`(ℵ₁ : Cardinal.{u}).ord.ToType` is a fine normal ideal. -/
theorem nonstationaryIdeal_omega1_isFineNormalIdeal :
    IsFineNormalIdeal (nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType) :=
  nonstationaryIdeal_isFineNormalIdeal _

/-- Concrete `[Nontrivial]` witness: `nonstationaryIdeal (Set ℕ)` is a fine normal ideal. -/
theorem nonstationaryIdeal_set_nat_isFineNormalIdeal :
    IsFineNormalIdeal (nonstationaryIdeal (Set ℕ)) :=
  nonstationaryIdeal_isFineNormalIdeal (Set ℕ)

/-- For every `X : Type u`, `Order.Ideal.principal ({(⊥ : CountableSubset X)}ᶜ)` is countably
complete. -/
theorem isCountablyComplete_principal_compl_singleton_bot (X : Type u) :
    (Order.Ideal.principal ({(⊥ : CountableSubset X)}ᶜ)).IsCountablyComplete := by
  intro f hf
  rw [Order.Ideal.mem_principal, Set.subset_compl_singleton_iff, Set.mem_iUnion]
  rintro ⟨n, hn⟩
  exact Order.Ideal.mem_principal.mp (hf n) hn rfl

/-- For every `X : Type u`, `Order.Ideal.principal ({(⊥ : CountableSubset X)}ᶜ)` is a normal
ideal. -/
theorem isNormalIdeal_principal_compl_singleton_bot (X : Type u) :
    IsNormalIdeal (Order.Ideal.principal ({(⊥ : CountableSubset X)}ᶜ)) := by
  refine ⟨Order.Ideal.top_notMem_iff_ne_top.mp ?_, fun A _ ↦ ?_⟩
  · rw [Order.Ideal.mem_principal, Set.subset_compl_singleton_iff]
    exact fun h ↦ h (Set.mem_univ ⊥)
  · rw [Order.Ideal.mem_principal, Set.subset_compl_singleton_iff, mem_diagUnion_iff]
    rintro ⟨x, hx, _⟩
    exact notMem_bot hx

/-- `Order.Ideal.principal ({(⊥ : CountableSubset (Set ℕ))}ᶜ)` is not fine, separating countably
complete normal ideals from fine ideals. -/
theorem not_isFineIdeal_principal_compl_singleton_bot :
    ¬ IsFineIdeal (Order.Ideal.principal ({(⊥ : CountableSubset (Set ℕ))}ᶜ)) := by
  intro hfine
  have hmem : {a : CountableSubset (Set ℕ) | (∅ : Set ℕ) ∉ a} ∈
      Order.Ideal.principal ({(⊥ : CountableSubset (Set ℕ))}ᶜ) :=
    hfine.notMem_setOf_mem_ideal ∅
  rw [Order.Ideal.mem_principal, Set.subset_compl_singleton_iff] at hmem
  exact hmem notMem_bot

/-- `Order.Ideal.principal ({(⊥ : CountableSubset (Set ℕ))}ᶜ)` is not fine normal. -/
theorem not_isFineNormalIdeal_principal_compl_singleton_bot :
    ¬ IsFineNormalIdeal (Order.Ideal.principal ({(⊥ : CountableSubset (Set ℕ))}ᶜ)) :=
  fun h ↦ not_isFineIdeal_principal_compl_singleton_bot h.isFineIdeal

variable (X : Type u) in
/-- The ideal of non-cofinal families `{S : Set (CountableSubset X) | ¬ IsCofinal S}` on
`CountableSubset X`. -/
def nonCofinalIdeal : Order.Ideal (Set (CountableSubset X)) where
  carrier := {S : Set (CountableSubset X) | ¬ IsCofinal S}
  lower' _ _ hST hT hS := hT (hS.mono hST)
  nonempty' := ⟨∅, fun hcof ↦ by obtain ⟨_, ha, _⟩ := hcof ⊥; exact ha⟩
  directed' S hS T hT := ⟨S ∪ T, by
    change ¬ IsCofinal (S ∪ T)
    have ⟨c₁, hc₁⟩ : ∃ c₁ : CountableSubset X, ∀ a ∈ S, ¬ c₁ ≤ a := by
      by_contra! hall; exact hS hall
    have ⟨c₂, hc₂⟩ : ∃ c₂ : CountableSubset X, ∀ a ∈ T, ¬ c₂ ≤ a := by
      by_contra! hall; exact hT hall
    intro hcof
    obtain ⟨a, ha, hle⟩ := hcof (c₁ ⊔ c₂)
    exact ha.elim (fun haS ↦ hc₁ a haS (le_sup_left.trans hle))
      (fun haT ↦ hc₂ a haT (le_sup_right.trans hle)),
    Set.subset_union_left, Set.subset_union_right⟩

/-- Underlying carrier of `Set.CountableSubset.nonCofinalIdeal X`. -/
theorem coe_nonCofinalIdeal (X : Type u) :
    (nonCofinalIdeal X : Set (Set (CountableSubset X))) = {S | ¬ IsCofinal S} := by rfl

/-- Membership characterization of `Set.CountableSubset.nonCofinalIdeal`. -/
@[simp, grind =]
theorem mem_nonCofinalIdeal_iff {X : Type u} {S : Set (CountableSubset X)} :
    S ∈ nonCofinalIdeal X ↔ ¬ IsCofinal S := Iff.rfl

/-- For every `X : Type u`, `nonCofinalIdeal X` is a fine ideal on `CountableSubset X`. -/
theorem isFineIdeal_nonCofinalIdeal (X : Type u) : IsFineIdeal (nonCofinalIdeal X) := by
  refine ⟨Order.Ideal.top_notMem_iff_ne_top.mp ?_, fun f hf ↦ ?_, fun x ↦ ?_⟩
  · rw [mem_nonCofinalIdeal_iff, not_not]
    exact IsCofinal.univ
  · have hc : ∀ n : ℕ, ∃ c : CountableSubset X, ∀ a ∈ f n, ¬ c ≤ a := fun n ↦ by
      have hn : ¬ IsCofinal (f n) := mem_nonCofinalIdeal_iff.mp (hf n)
      by_contra! hall
      exact hn hall
    choose c hc using hc
    rw [mem_nonCofinalIdeal_iff]
    intro hcof
    obtain ⟨a, ha, hle⟩ := hcof (omegaSup c)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact hc n a hn ((le_omegaSup c n).trans hle)
  · rw [mem_nonCofinalIdeal_iff]
    intro hcof
    obtain ⟨a, ha, hle⟩ := hcof (singleton x)
    exact ha (singleton_le_iff.mp hle)

/-- On any linear order `X` with `ℵ₀ < Order.cof X`, `nonCofinalIdeal X` fails normality,
separating fine ideals from normal ideals. -/
theorem not_isNormalIdeal_nonCofinalIdeal_of_aleph0_lt_cof {X : Type u} [LinearOrder X]
    (hcof : ℵ₀ < Order.cof X) : ¬ IsNormalIdeal (nonCofinalIdeal X) := by
  have hnoMax : ∀ x : X, ∃ y : X, x < y := fun x ↦ by
    by_contra! hle
    have hcof_x : IsCofinal ({x} : Set X) := fun y ↦ ⟨x, rfl, hle y⟩
    have h1 : Order.cof X ≤ 1 := by
      simpa only [Cardinal.mk_singleton] using Order.cof_le hcof_x
    exact (h1.trans Cardinal.one_le_aleph0).not_gt hcof
  let A : X → Set (CountableSubset X) := fun x ↦ {a | ∀ y ∈ a, y ≤ x}
  have hA : ∀ x : X, A x ∈ nonCofinalIdeal X := fun x ↦ by
    obtain ⟨y, hxy⟩ := hnoMax x
    rw [mem_nonCofinalIdeal_iff]
    intro hcof_A
    obtain ⟨a, ha, hle⟩ := hcof_A (singleton y)
    exact hxy.not_ge (ha y (singleton_le_iff.mp hle))
  intro hnorm
  have hdiag : diagUnion A ∈ nonCofinalIdeal X := hnorm.diagUnion_mem hA
  rw [mem_nonCofinalIdeal_iff] at hdiag
  refine hdiag fun c ↦ ?_
  have hnot_cof : ¬ IsCofinal (c : Set X) := fun hc ↦
    ((Order.cof_le hc).trans (countable_coe c).le_aleph0).not_gt hcof
  have ⟨m, hm⟩ : ∃ m : X, ∀ y ∈ c, y < m := by
    by_contra! hall
    exact hnot_cof hall
  refine ⟨c ⊔ singleton m, ?_, le_sup_left⟩
  refine mem_diagUnion_iff.mpr ⟨m, mem_sup_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)),
    fun y hy ↦ ?_⟩
  rcases mem_sup_iff.mp hy with hyc | hym
  · exact (hm y hyc).le
  · exact (mem_singleton_iff.mp hym).le

/-- Concrete uncountable cardinal separation: `nonCofinalIdeal (ℵ₁ : Cardinal.{u}).ord.ToType` is
a fine ideal that is not normal. -/
theorem not_isNormalIdeal_nonCofinalIdeal_omega1 :
    ¬ IsNormalIdeal (nonCofinalIdeal (ℵ₁ : Cardinal.{u}).ord.ToType) := by
  refine not_isNormalIdeal_nonCofinalIdeal_of_aleph0_lt_cof ?_
  have hcof : Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType = ℵ₁ := by
    rw [← Ordinal.cof_type (ℵ₁ : Cardinal.{u}).ord.ToType, Ordinal.type_toType,
      Cardinal.isRegular_aleph_one.cof_ord]
  rw [hcof]
  exact Cardinal.aleph0_lt_aleph_one

/-- Concrete uncountable cardinal separation: `nonCofinalIdeal (ℵ₁ : Cardinal.{u}).ord.ToType` is
not fine normal. -/
theorem not_isFineNormalIdeal_nonCofinalIdeal_omega1 :
    ¬ IsFineNormalIdeal (nonCofinalIdeal (ℵ₁ : Cardinal.{u}).ord.ToType) :=
  fun h ↦ not_isNormalIdeal_nonCofinalIdeal_omega1 h.isNormalIdeal

/-- Concrete `[Nontrivial]` separation: `nonCofinalIdeal (Set ℕ)` is a fine ideal that is not
normal. -/
theorem not_isNormalIdeal_nonCofinalIdeal_set_nat :
    ¬ IsNormalIdeal (nonCofinalIdeal (Set ℕ)) := by
  let f : Set ℕ → Set ℕ := fun s ↦ symmDiff s {0}
  have hf_invol : Function.Involutive f := fun s ↦ by
    ext n
    by_cases hn : n = 0 <;> simp [f, hn]
  have hf_ne : ∀ s : Set ℕ, f s ≠ s := fun s h ↦ by
    have hmem := congrArg ((0 : ℕ) ∈ ·) h
    by_cases h0 : (0 : ℕ) ∈ s <;> simp [f, Set.mem_symmDiff, h0] at hmem
  let A : Set ℕ → Set (CountableSubset (Set ℕ)) := fun s ↦ {a | f s ∉ a}
  have hA : ∀ s : Set ℕ, A s ∈ nonCofinalIdeal (Set ℕ) := fun s ↦ by
    rw [mem_nonCofinalIdeal_iff]
    intro hcof
    obtain ⟨a, ha, hle⟩ := hcof (singleton (f s))
    exact ha (singleton_le_iff.mp hle)
  intro hnorm
  have hdiag : diagUnion A ∈ nonCofinalIdeal (Set ℕ) := hnorm.diagUnion_mem hA
  rw [mem_nonCofinalIdeal_iff] at hdiag
  refine hdiag fun c ↦ ?_
  have hcnt : ((c : Set (Set ℕ)) ∪ f '' (c : Set (Set ℕ))).Countable :=
    (countable_coe c).union ((countable_coe c).image f)
  have hne_univ : (c : Set (Set ℕ)) ∪ f '' (c : Set (Set ℕ)) ≠ Set.univ := fun heq ↦ by
    have huniv : #(Set.univ : Set (Set ℕ)) ≤ ℵ₀ := (heq ▸ hcnt).le_aleph0
    rw [Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_nat] at huniv
    exact (Cardinal.cantor ℵ₀).not_ge huniv
  obtain ⟨x, hx_not⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hne_univ
  have hfx_c : f x ∉ c := fun h ↦ hx_not (Or.inr ⟨f x, h, hf_invol x⟩)
  refine ⟨c ⊔ singleton x, ?_, le_sup_left⟩
  refine mem_diagUnion_iff.mpr ⟨x, mem_sup_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), ?_⟩
  intro hmem
  rcases mem_sup_iff.mp hmem with hc | hsing
  · exact hfx_c hc
  · exact hf_ne x (mem_singleton_iff.mp hsing)

/-- Concrete `[Nontrivial]` separation: `nonCofinalIdeal (Set ℕ)` is not fine normal. -/
theorem not_isFineNormalIdeal_nonCofinalIdeal_set_nat :
    ¬ IsFineNormalIdeal (nonCofinalIdeal (Set ℕ)) :=
  fun h ↦ not_isNormalIdeal_nonCofinalIdeal_set_nat h.isNormalIdeal

end Witnesses

end Set.CountableSubset
