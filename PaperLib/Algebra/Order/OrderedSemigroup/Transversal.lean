module

public import PaperLib.Algebra.Order.OrderedSemigroup.Basic

/-!
# Inverse Transversals and Absorbing-Top Universality in Ordered Semigroups

This module develops inverse transversals in regular ordered semigroups and proves the
universality of Green's relations (`ℒ`, `ℛ`, `𝒥`, `ℋ`, `𝒟`) and absence of proper two-sided
semigroup ideals in commutative regular ordered semigroups possessing an absorbing top element.

## Main definitions

- `PaperLib.OrderedSemigroup.mulOfMulClosed`, `PaperLib.OrderedSemigroup.semigroupOfMulClosed`,
  `PaperLib.OrderedSemigroup.mulLeftMonoOfMulClosed`,
  `PaperLib.OrderedSemigroup.mulRightMonoOfMulClosed`,
  `PaperLib.OrderedSemigroup.IsInverseTransversal`.

## Main results

- `PaperLib.OrderedSemigroup.IsInverseTransversal.exists_mem_orderedInverses`,
  `PaperLib.OrderedSemigroup.IsInverseTransversal.greenH_of_mem_orderedInverses`,
  `PaperLib.OrderedSemigroup.isInverseTransversal_univ`,
  `PaperLib.OrderedSemigroup.exists_isInverseTransversal_not_isInverseOrderedSemigroup`.
- `PaperLib.OrderedSemigroup.principalLeftIdeal_eq_univ_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.principalRightIdeal_eq_univ_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.principalIdeal_eq_univ_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.greenL_eq_top_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.greenR_eq_top_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.greenJ_eq_top_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.greenH_eq_top_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.greenD_eq_top_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.semigroupIdeal_eq_univ_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.not_exists_proper_semigroupIdeal_of_absorbing_top`,
  `PaperLib.OrderedSemigroup.exists_commRegularOrderedSemigroup_absorbing_top`.

## References

- T. S. Blyth and R. McFadden, *Regular semigroups with a multiplicative inverse transversal*,
  Proc. Roy. Soc. Edinburgh Sect. A 92 (1982), 253–270, DOI `10.1017/s0308210500032522`.
- D. B. McAlister and R. McFadden, *Regular semigroups with inverse transversals*,
  Quart. J. Math. Oxford Ser. (2) 34 (1983), 459–474, DOI `10.1093/qmath/34.4.459`.
- X. Tang, *Regular semigroups with inverse transversals*, Semigroup Forum 55 (1997), 24–32,
  DOI `10.1007/pl00005909`.
- T. S. Blyth, *Lattices and Ordered Algebraic Structures*, Springer, London, 2005,
  DOI `10.1007/b139095`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198511946.001.0001`.
* P. K. Minnumol, P. G. Romeo, *Ordered semigroups and ideal categories of principal ideal
  rings*, arXiv:2605.25184 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.OrderedSemigroup

section InverseTransversal

/-- Induced multiplication on a subset `S₀ : Set S` closed under multiplication. -/
abbrev mulOfMulClosed {S : Type*} [Mul S] {S₀ : Set S}
    (hMul : ∀ ⦃a b⦄, a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀) : Mul S₀ :=
  ⟨fun a b ↦ ⟨a.val * b.val, hMul a.property b.property⟩⟩

/-- Multiplication induced by `mulOfMulClosed` agrees with multiplication in `S`. -/
@[simp]
theorem coe_mul_mulOfMulClosed {S : Type*} [Mul S] {S₀ : Set S}
    (hMul : ∀ ⦃a b⦄, a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀) (a b : S₀) :
    ((@Mul.mul S₀ (mulOfMulClosed hMul) a b : S₀) : S) = (a : S) * (b : S) :=
  rfl

/-- Induced semigroup structure on a subset `S₀ : Set S` closed under multiplication. -/
abbrev semigroupOfMulClosed {S : Type*} [Semigroup S] {S₀ : Set S}
    (hMul : ∀ ⦃a b⦄, a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀) : Semigroup S₀ :=
  let instMul := mulOfMulClosed hMul
  { toMul := instMul
    mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.val b.val c.val) }

/-- Induced left-monotone multiplication on a subset `S₀ : Set S` closed under multiplication. -/
abbrev mulLeftMonoOfMulClosed {S : Type*} [Mul S] [Preorder S] [MulLeftMono S]
    {S₀ : Set S} (hMul : ∀ ⦃a b⦄, a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀) :
    @MulLeftMono S₀ (mulOfMulClosed hMul) _ :=
  ⟨fun a _ _ hbc ↦ Subtype.coe_le_coe.mp (mul_le_mul_right (α := S) hbc a.val)⟩

/-- Induced right-monotone multiplication on a subset `S₀ : Set S` closed under multiplication. -/
abbrev mulRightMonoOfMulClosed {S : Type*} [Mul S] [Preorder S] [MulRightMono S]
    {S₀ : Set S} (hMul : ∀ ⦃a b⦄, a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀) :
    @MulRightMono S₀ (mulOfMulClosed hMul) _ :=
  ⟨fun a _ _ hbc ↦ Subtype.coe_le_coe.mp (mul_le_mul_left (α := S) hbc a.val)⟩

/-- A subset `S₀` of a regular ordered semigroup `S` is an *inverse transversal* if:
1. `S₀` is closed under multiplication and forms an inverse ordered semigroup under the induced
   multiplication and order;
2. `S₀` is a lower set of `S`;
3. every `a ∈ S` admits at least one ordered inverse in `S₀` (`(orderedInverses a ∩ S₀).Nonempty`);
4. any two ordered inverses `a', a'' ∈ S₀` of the same element `a ∈ S` are `ℋ`-related in `S₀`. -/
@[expose] def IsInverseTransversal {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] (S₀ : Set S) : Prop :=
  ∃ hMul : ∀ ⦃a b⦄, a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀,
    @IsInverseOrderedSemigroup S₀ (semigroupOfMulClosed hMul) _
      (mulLeftMonoOfMulClosed hMul) (mulRightMonoOfMulClosed hMul) ∧
    IsLowerSet S₀ ∧
    (∀ a : S, (orderedInverses a ∩ S₀).Nonempty) ∧
    (∀ (a : S) (a' a'' : S₀),
      (a' : S) ∈ orderedInverses a → (a'' : S) ∈ orderedInverses a →
      @greenH S₀ (mulOfMulClosed hMul) _ a' a'')

section Properties

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S] {S₀ : Set S}

/-- An inverse transversal `S₀` is closed under multiplication. -/
theorem IsInverseTransversal.mul_mem (h : IsInverseTransversal S₀) ⦃a b : S⦄ (ha : a ∈ S₀)
    (hb : b ∈ S₀) :
    a * b ∈ S₀ :=
  let ⟨hMul, _⟩ := h
  hMul ha hb

/-- An inverse transversal `S₀` is a lower set of `S`. -/
theorem IsInverseTransversal.isLowerSet (h : IsInverseTransversal S₀) : IsLowerSet S₀ :=
  let ⟨_, _, hLow, _, _⟩ := h
  hLow

/-- Every element `a : S` has at least one ordered inverse lying in `S₀`. -/
theorem IsInverseTransversal.exists_mem_orderedInverses (h : IsInverseTransversal S₀) (a : S) :
    ∃ a' ∈ S₀, IsOrderedInverse a a' := by
  obtain ⟨_, _, _, hInv, _⟩ := h
  obtain ⟨a', ha'V, ha'S₀⟩ := hInv a
  exact ⟨a', ha'S₀, ha'V⟩

/-- Any two ordered inverses `a', a'' ∈ S₀` of the same element `a : S` are `ℋ`-related in `S₀`. -/
theorem IsInverseTransversal.greenH_of_mem_orderedInverses (h : IsInverseTransversal S₀)
    (a : S) (a' a'' : S₀) (ha' : (a' : S) ∈ orderedInverses a)
    (ha'' : (a'' : S) ∈ orderedInverses a) :
    @greenH S₀ (mulOfMulClosed h.mul_mem) _ a' a'' := by
  obtain ⟨hMul, _, _, _, hH⟩ := h
  exact hH a a' a'' ha' ha''

end Properties

/-- In an inverse ordered semigroup `S`, the whole carrier `Set.univ` is an inverse transversal. -/
theorem isInverseTransversal_univ {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S]
    [MulRightMono S] [IsInverseOrderedSemigroup S] :
    IsInverseTransversal (Set.univ : Set S) := by
  refine ⟨fun _ _ _ _ ↦ trivial, ?_, isLowerSet_univ, ?_, ?_⟩
  · let instSemigroup := semigroupOfMulClosed (S₀ := (Set.univ : Set S)) (fun _ _ _ _ ↦ trivial)
    let instLeft := mulLeftMonoOfMulClosed (S₀ := (Set.univ : Set S)) (fun _ _ _ _ ↦ trivial)
    let instRight := mulRightMonoOfMulClosed (S₀ := (Set.univ : Set S)) (fun _ _ _ _ ↦ trivial)
    let instReg : IsRegularOrderedSemigroup (Set.univ : Set S) :=
      { orderedRegular := fun a ↦ by
          obtain ⟨x, hx⟩ := IsRegularOrderedSemigroup.orderedRegular a.val
          exact ⟨⟨x, trivial⟩, Subtype.coe_le_coe.mpr hx⟩ }
    refine
      { toIsRegularOrderedSemigroup := instReg
        greenH_of_mem_orderedInverses := fun {a a' a''} ha' ha'' ↦ ?_ }
    have ha'S : (a' : S) ∈ orderedInverses a.val :=
      ⟨Subtype.coe_le_coe.mp ha'.1, Subtype.coe_le_coe.mp ha'.2⟩
    have ha''S : (a'' : S) ∈ orderedInverses a.val :=
      ⟨Subtype.coe_le_coe.mp ha''.1, Subtype.coe_le_coe.mp ha''.2⟩
    have hH : greenH (a' : S) (a'' : S) :=
      IsInverseOrderedSemigroup.greenH_of_mem_orderedInverses ha'S ha''S
    rw [greenH_iff, greenL_iff_exists_le, greenR_iff_exists_le] at hH ⊢
    rcases hH with ⟨⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩, ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩⟩
    exact ⟨⟨⟨⟨u₁, trivial⟩, Subtype.coe_le_coe.mpr hu₁⟩,
      ⟨⟨v₁, trivial⟩, Subtype.coe_le_coe.mpr hv₁⟩⟩,
      ⟨⟨⟨u₂, trivial⟩, Subtype.coe_le_coe.mpr hu₂⟩,
      ⟨⟨v₂, trivial⟩, Subtype.coe_le_coe.mpr hv₂⟩⟩⟩
  · intro a
    obtain ⟨a', ha'⟩ := orderedInverses_nonempty a
    exact ⟨a', ha', trivial⟩
  · intro a a' a'' ha' ha''
    let instSemigroup := semigroupOfMulClosed (S₀ := (Set.univ : Set S)) (fun _ _ _ _ ↦ trivial)
    let instLeft := mulLeftMonoOfMulClosed (S₀ := (Set.univ : Set S)) (fun _ _ _ _ ↦ trivial)
    let instRight := mulRightMonoOfMulClosed (S₀ := (Set.univ : Set S)) (fun _ _ _ _ ↦ trivial)
    let instReg : IsRegularOrderedSemigroup (Set.univ : Set S) :=
      { orderedRegular := fun x ↦ by
          obtain ⟨y, hy⟩ := IsRegularOrderedSemigroup.orderedRegular x.val
          exact ⟨⟨y, trivial⟩, Subtype.coe_le_coe.mpr hy⟩ }
    have hH : greenH (a' : S) (a'' : S) :=
      IsInverseOrderedSemigroup.greenH_of_mem_orderedInverses ha' ha''
    rw [greenH_iff, greenL_iff_exists_le, greenR_iff_exists_le] at hH ⊢
    rcases hH with ⟨⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩, ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩⟩
    exact ⟨⟨⟨⟨u₁, trivial⟩, Subtype.coe_le_coe.mpr hu₁⟩,
      ⟨⟨v₁, trivial⟩, Subtype.coe_le_coe.mpr hv₁⟩⟩,
      ⟨⟨⟨u₂, trivial⟩, Subtype.coe_le_coe.mpr hu₂⟩,
      ⟨⟨v₂, trivial⟩, Subtype.coe_le_coe.mpr hv₂⟩⟩⟩

/-- Benchmark non-vacuity witness: there exists a nontrivial regular ordered semigroup (the
two-element left-zero chain on `Bool`) that is not an inverse ordered semigroup yet admits a
proper lower-set inverse transversal. -/
theorem exists_isInverseTransversal_not_isInverseOrderedSemigroup :
    ∃ (S : Type) (_ : Semigroup S) (_ : PartialOrder S) (_ : MulLeftMono S)
      (_ : MulRightMono S) (_ : IsRegularOrderedSemigroup S),
      ¬ IsInverseOrderedSemigroup S ∧ ∃ S₀ : Set S, S₀ ≠ Set.univ ∧ IsInverseTransversal S₀ := by
  let instSemigroup : Semigroup Bool :=
    { mul := fun x _ ↦ x
      mul_assoc := fun _ _ _ ↦ rfl }
  let instMulLeftMono : MulLeftMono Bool :=
    { elim := fun _ _ _ _ ↦ le_rfl }
  let instMulRightMono : MulRightMono Bool :=
    { elim := fun _ _ _ hbc ↦ hbc }
  let instReg : IsRegularOrderedSemigroup Bool :=
    { orderedRegular := fun a ↦ ⟨a, le_rfl⟩ }
  refine ⟨Bool, instSemigroup, inferInstance, instMulLeftMono, instMulRightMono, instReg, ?_,
    {false}, ?_, ?_⟩
  · intro hInv
    have hfalse : false ∈ orderedInverses false := ⟨le_rfl, le_rfl⟩
    have htrue : true ∈ orderedInverses false := ⟨le_rfl, le_rfl⟩
    have hH : greenH false true :=
      @IsInverseOrderedSemigroup.greenH_of_mem_orderedInverses Bool instSemigroup inferInstance
        instMulLeftMono instMulRightMono hInv false false true hfalse htrue
    have hmem : true ∈ principalRightIdeal false := by
      rw [hH.2]
      exact self_mem_principalRightIdeal true
    rw [mem_principalRightIdeal_iff] at hmem
    rcases hmem with h1 | ⟨s, h2⟩
    · exact absurd h1 (by decide)
    · change true ≤ false at h2
      exact absurd h2 (by decide)
  · intro hEq
    have hmem : true ∈ ({false} : Set Bool) := hEq ▸ Set.mem_univ true
    cases hmem
  · have hMul : ∀ ⦃a b : Bool⦄, a ∈ ({false} : Set Bool) → b ∈ ({false} : Set Bool) →
        a * b ∈ ({false} : Set Bool) := by
      intro a b ha _
      simp only [Set.mem_singleton_iff] at ha ⊢
      exact ha
    refine ⟨hMul, ?_, ?_, ?_, ?_⟩
    · let _ := semigroupOfMulClosed hMul
      let _ := mulLeftMonoOfMulClosed hMul
      let _ := mulRightMonoOfMulClosed hMul
      refine
        { orderedRegular := fun a ↦ ⟨a, le_rfl⟩
          greenH_of_mem_orderedInverses := fun {a a' a''} _ _ ↦ ?_ }
      have hsub : a' = a'' := Subtype.ext (a'.property.trans a''.property.symm)
      subst hsub
      exact greenH_refl a'
    · intro x y hxy hx
      simp only [Set.mem_singleton_iff] at hx ⊢
      subst hx
      exact le_bot_iff.mp hxy
    · intro a
      exact ⟨false, ⟨le_rfl, le_rfl⟩, rfl⟩
    · intro _ a' a'' _ _
      have hsub : a' = a'' := Subtype.ext (a'.property.trans a''.property.symm)
      subst hsub
      exact @greenH_refl ({false} : Set Bool) (mulOfMulClosed hMul) _ a'

end InverseTransversal

section AbsorbingTop

/-- In an ordered semigroup with an absorbing top element `z` (`∀ a, a ≤ z` and `∀ a, z * a = z`),
every principal left ideal equals `Set.univ`. -/
theorem principalLeftIdeal_eq_univ_of_absorbing_top {S : Type*} [Semigroup S] [Preorder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) (a : S) :
    principalLeftIdeal a = Set.univ := by
  ext y
  simp only [mem_principalLeftIdeal_iff, Set.mem_univ, iff_true]
  exact Or.inr ⟨z, (hz_top y).trans (hz_abs a).ge⟩

/-- In a commutative ordered semigroup with an absorbing top element `z`, every principal right
ideal equals `Set.univ`. -/
theorem principalRightIdeal_eq_univ_of_absorbing_top {S : Type*} [CommSemigroup S] [Preorder S]
    {z : S} (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) (a : S) :
    principalRightIdeal a = Set.univ := by
  ext y
  simp only [mem_principalRightIdeal_iff, Set.mem_univ, iff_true]
  refine Or.inr ⟨z, ?_⟩
  calc
    y ≤ z := hz_top y
    _ = z * a := (hz_abs a).symm
    _ = a * z := mul_comm z a

/-- In an ordered semigroup with an absorbing top element `z`, every principal two-sided ideal
equals `Set.univ`. -/
theorem principalIdeal_eq_univ_of_absorbing_top {S : Type*} [Semigroup S] [Preorder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) (a : S) :
    principalIdeal a = Set.univ := by
  ext y
  simp only [mem_principalIdeal_iff, Set.mem_univ, iff_true]
  exact Or.inr (Or.inl ⟨z, (hz_top y).trans (hz_abs a).ge⟩)

/-- In a commutative ordered semigroup with an absorbing top element `z`, Green's
`ℒ`-relation is universal (`greenL = ⊤`). -/
theorem greenL_eq_top_of_absorbing_top {S : Type*} [CommSemigroup S] [PartialOrder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) :
    greenL (S := S) = ⊤ := by
  ext a b
  simp only [greenL_iff, principalLeftIdeal_eq_univ_of_absorbing_top hz_top hz_abs, Pi.top_apply,
    Prop.top_eq_true]

/-- In a commutative ordered semigroup with an absorbing top element `z`, Green's
`ℛ`-relation is universal (`greenR = ⊤`). -/
theorem greenR_eq_top_of_absorbing_top {S : Type*} [CommSemigroup S] [PartialOrder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) :
    greenR (S := S) = ⊤ := by
  ext a b
  simp only [greenR_iff, principalRightIdeal_eq_univ_of_absorbing_top hz_top hz_abs, Pi.top_apply,
    Prop.top_eq_true]

/-- In a commutative ordered semigroup with an absorbing top element `z`, Green's
`𝒥`-relation is universal (`greenJ = ⊤`). -/
theorem greenJ_eq_top_of_absorbing_top {S : Type*} [CommSemigroup S] [PartialOrder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) :
    greenJ (S := S) = ⊤ := by
  ext a b
  simp only [greenJ_iff, principalIdeal_eq_univ_of_absorbing_top hz_top hz_abs, Pi.top_apply,
    Prop.top_eq_true]

/-- In a commutative ordered semigroup with an absorbing top element `z`, Green's
`ℋ`-relation is universal (`greenH = ⊤`). -/
theorem greenH_eq_top_of_absorbing_top {S : Type*} [CommSemigroup S] [PartialOrder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) :
    greenH (S := S) = ⊤ := by
  ext a b
  have hL : greenL a b := by
    rw [greenL_eq_top_of_absorbing_top hz_top hz_abs]
    trivial
  have hR : greenR a b := by
    rw [greenR_eq_top_of_absorbing_top hz_top hz_abs]
    trivial
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hL, hR⟩⟩

/-- In a commutative ordered semigroup with an absorbing top element `z`, Green's
`𝒟`-relation is universal (`greenD = ⊤`). -/
theorem greenD_eq_top_of_absorbing_top {S : Type*} [CommSemigroup S] [PartialOrder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) :
    greenD (S := S) = ⊤ := by
  ext a b
  have hL : greenL a b := by
    rw [greenL_eq_top_of_absorbing_top hz_top hz_abs]
    trivial
  exact ⟨fun _ ↦ trivial, fun _ ↦ greenL_le_greenD hL⟩

/-- In an ordered semigroup with an absorbing top element `z`, every two-sided semigroup ideal
equals `Set.univ`. -/
theorem semigroupIdeal_eq_univ_of_absorbing_top {S : Type*} [Semigroup S] [Preorder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) {I : Set S}
    (hI : IsSemigroupIdeal I) :
    I = Set.univ := by
  obtain ⟨a, ha⟩ := hI.1
  have hz : z ∈ I := by
    rw [← hz_abs a]
    exact hI.2.1 z a ha
  ext y
  simp only [Set.mem_univ, iff_true]
  exact hI.2.2.2 (hz_top y) hz

/-- A commutative ordered semigroup with an absorbing top element admits no proper
two-sided semigroup ideal. -/
theorem not_exists_proper_semigroupIdeal_of_absorbing_top {S : Type*} [CommSemigroup S]
    [PartialOrder S] {z : S}
    (hz_top : ∀ a : S, a ≤ z) (hz_abs : ∀ a : S, z * a = z) :
    ¬ ∃ I : Set S, IsSemigroupIdeal I ∧ I ≠ Set.univ := by
  rintro ⟨I, hI, hne⟩
  exact hne (semigroupIdeal_eq_univ_of_absorbing_top hz_top hz_abs hI)

/-- Benchmark non-vacuity witness: there exists a nontrivial commutative regular ordered semigroup
possessing an absorbing top element (`Bool` under disjunction `||` with `false < true`). -/
theorem exists_commRegularOrderedSemigroup_absorbing_top :
    ∃ (S : Type) (_ : CommSemigroup S) (_ : PartialOrder S) (_ : MulLeftMono S)
      (_ : MulRightMono S) (_ : IsRegularOrderedSemigroup S),
      Nontrivial S ∧ ∃ z : S, (∀ a : S, a ≤ z) ∧ (∀ a : S, z * a = z) := by
  let instComm : CommSemigroup Bool :=
    { mul := (· || ·)
      mul_assoc := Bool.or_assoc
      mul_comm := Bool.or_comm }
  let instMulLeftMono : MulLeftMono Bool :=
    { elim := fun a b c hbc ↦ by revert a b c hbc; decide }
  let instMulRightMono : MulRightMono Bool :=
    { elim := fun a b c hbc ↦ by revert a b c hbc; decide }
  let instReg : IsRegularOrderedSemigroup Bool :=
    { orderedRegular := fun a ↦ ⟨a, by cases a <;> decide⟩ }
  refine ⟨Bool, instComm, inferInstance, instMulLeftMono, instMulRightMono, instReg,
    ⟨⟨false, true, by decide⟩⟩, true, fun a ↦ by cases a <;> decide, fun a ↦ by cases a <;> decide⟩

end AbsorbingTop

end PaperLib.OrderedSemigroup
