module

public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Polycyclic Monoids and Polycyclic Generating Sets

Algebraic foundations for inverse monoids with zero (`PaperLib.Semigroup.InverseMonoidWithZero`),
inverse-monoid generating sets (`PaperLib.InverseMonoid.IsGeneratingSet`), abstract polycyclic
monoids (`PaperLib.Semigroup.IsPolycyclicGeneratingSet`,
`PaperLib.Semigroup.IsPolycyclicMonoid`), the canonical normal-form polycyclic monoid
$\mathcal{P}_\alpha$ (`PaperLib.Semigroup.PolycyclicMonoid`), its faithful partial-bijection
representation into `InverseSemigroup.PartialPerm (FreeMonoid α)`
(`PaperLib.Semigroup.PolycyclicMonoid.toPartialPerm`,
`PaperLib.Semigroup.PolycyclicMonoid.toPartialPermMonoidHom`), idempotent semilattice and natural
partial order characterizations, quantitative finiteness and cardinality bounds for two-sided
multiplication fibers, and the cardinal-indexed $\kappa$-polycyclic monoid $\mathcal{P}_\kappa$
(`PaperLib.Semigroup.CardinalPolycyclicMonoid`).

## Main definitions

- `PaperLib.Semigroup.InverseMonoidWithZero`: inverse monoid with a two-sided absorbing zero.
- `PaperLib.InverseMonoid.IsGeneratingSet`: inverse-monoid generating set predicate.
- `PaperLib.Semigroup.IsPolycyclicGeneratingSet`, `PaperLib.Semigroup.IsPolycyclicMonoid`:
  abstract polycyclic generating sets and polycyclic monoids.
- `PaperLib.Semigroup.PolycyclicMonoid`, `PaperLib.Semigroup.PolycyclicMonoid.toPartialPerm`,
  `PaperLib.Semigroup.PolycyclicMonoid.toPartialPermMonoidHom`,
  `PaperLib.Semigroup.PolycyclicMonoid.gen`, `PaperLib.Semigroup.PolycyclicMonoid.posHom`,
  `PaperLib.Semigroup.PolycyclicMonoid.genSet`,
  `PaperLib.Semigroup.CardinalPolycyclicMonoid`: canonical reduced normal-form polycyclic monoid
  $\mathcal{P}_\alpha$, its partial-bijection representation, generators, positive-word embedding,
  and cardinal-indexed $\mathcal{P}_\kappa$.

## Main results

- `PaperLib.Semigroup.InverseMonoidWithZero.star_zero`,
  `PaperLib.Semigroup.InverseMonoidWithZero.star_eq_zero`,
  `PaperLib.Semigroup.greenRClass_zero`, `PaperLib.Semigroup.greenLClass_zero`,
  `PaperLib.Semigroup.greenHClass_zero`, `PaperLib.MulEquiv.map_zero_of_mulZeroClass`.
- `PaperLib.InverseMonoid.IsGeneratingSet.induction_on`,
  `PaperLib.Semigroup.isPolycyclicGeneratingSet_iff_submonoid_closure`,
  `PaperLib.Semigroup.IsPolycyclicGeneratingSet.nontrivial`,
  `PaperLib.Semigroup.IsPolycyclicGeneratingSet.two_le_card`.
- `PaperLib.Semigroup.PolycyclicMonoid.mem_toPartialPerm_elem_iff`,
  `PaperLib.Semigroup.PolycyclicMonoid.toPartialPerm_injective`,
  `PaperLib.Semigroup.PolycyclicMonoid.instInverseMonoidWithZero`,
  `PaperLib.Semigroup.PolycyclicMonoid.isPolycyclicGeneratingSet_genSet`,
  `PaperLib.Semigroup.PolycyclicMonoid.instIsPolycyclicMonoid`,
  `PaperLib.Semigroup.PolycyclicMonoid.isIdempotentElem_elem_iff`,
  `PaperLib.Semigroup.PolycyclicMonoid.mem_idempotents_iff_eq_zero_or_exists_elem_self`,
  `PaperLib.Semigroup.PolycyclicMonoid.idempotents_eq`,
  `PaperLib.Semigroup.PolycyclicMonoid.naturalLE_elem_self_iff`,
  `PaperLib.Semigroup.PolycyclicMonoid.mul_eq_fiber_eq_empty_of_eq_zero`,
  `PaperLib.Semigroup.PolycyclicMonoid.ncard_mul_eq_fiber_elem_le`,
  `PaperLib.Semigroup.PolycyclicMonoid.finite_mul_eq_fiber`,
  `PaperLib.Semigroup.PolycyclicMonoid.finite_mul_eq_fiber_of_ne_zero`,
  `PaperLib.Semigroup.isPolycyclicGeneratingSet_cardinalPolycyclicMonoid`,
  `PaperLib.Semigroup.isPolycyclicMonoid_cardinalPolycyclicMonoid`.

## References

- M. Nivat and J.-F. Perrot, *Une généralisation du monoïde bicyclique*,
  C. R. Acad. Sci. Paris Sér. A–B **271** (1970), A824–A827.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*,
  World Scientific, 1998, doi:10.1142/3645.
- A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*,
  Progress in Mathematics, Birkhäuser, 1999, doi:10.1007/978-1-4612-1774-9.
- R. Exel, *Inverse semigroups and combinatorial $C^*$-algebras*,
  Bull. Braz. Math. Soc. (N.S.) **39** (2008), no. 2, 191–313, doi:10.1007/s00574-008-0080-7.
* Serhii Bardyla, *Classifying locally compact semitopological polycyclic monoids*,
  arXiv:1609.02865 (2016) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib

namespace Semigroup

/-! ### 1. Inverse Monoids with Zero and Zero Green Classes -/

/-- An *inverse monoid with zero* is a monoid with zero that is simultaneously an inverse monoid
with the same multiplication and identity. -/
structure InverseMonoidWithZero (M₀ : Type u) extends
    MonoidWithZero M₀, _root_.InverseMonoid M₀

attribute [class] InverseMonoidWithZero

/-- Underlying `_root_.InverseMonoid` structure on an `InverseMonoidWithZero`. -/
add_decl_doc InverseMonoidWithZero.toInverseMonoid

/-- Scoped `MonoidWithZero` projection for `PaperLib.Semigroup.InverseMonoidWithZero`. -/
@[instance_reducible] scoped instance instMonoidWithZeroOfInverseMonoidWithZero {M₀ : Type u}
    [self : InverseMonoidWithZero M₀] : MonoidWithZero M₀ :=
  self.toMonoidWithZero

/-- Scoped `InverseMonoid` projection for `PaperLib.Semigroup.InverseMonoidWithZero`. -/
@[instance_reducible] scoped instance instInverseMonoidOfInverseMonoidWithZero {M₀ : Type u}
    [self : InverseMonoidWithZero M₀] : _root_.InverseMonoid M₀ :=
  self.toInverseMonoid

open scoped PaperLib.Semigroup

namespace InverseMonoidWithZero
/-- In any inverse monoid with zero, the semigroup inverse of `0` is `0`. -/
@[simp, grind =] theorem star_zero {M₀ : Type*} [InverseMonoidWithZero M₀] : star (0 : M₀) = 0 :=
  ((InverseSemigroup.isSemigroupInverse_iff_eq_star (0 : M₀) 0).mp
    ⟨by rw [zero_mul, zero_mul], by rw [zero_mul, zero_mul]⟩).symm

/-- In an inverse monoid with zero, `star x = 0` holds if and only if `x = 0`. -/
@[simp, grind =] theorem star_eq_zero {M₀ : Type*} [InverseMonoidWithZero M₀] {x : M₀} :
    star x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa only [star_star, star_zero] using congrArg star h,
    by rintro rfl; exact star_zero⟩
end InverseMonoidWithZero

section ZeroGreenClasses
variable {M₀ : Type*} [MonoidWithZero M₀]
/-- Right $\mathcal{R}$-relation with `0` in a monoid with zero holds iff `x = 0`. -/
@[grind =] theorem greenR_zero_right {x : M₀} : _root_.Semigroup.GreenR x (0 : M₀) ↔ x = 0 :=
  ⟨fun h ↦ let ⟨⟨u, hu⟩, _⟩ := _root_.Semigroup.greenR_monoid_iff.mp h; (zero_mul u ▸ hu).symm,
    by rintro rfl; exact _root_.Semigroup.GreenR.refl (0 : M₀)⟩

/-- Left $\mathcal{R}$-relation with `0` in a monoid with zero holds iff `x = 0`. -/
@[grind =] theorem greenR_zero_left {x : M₀} : _root_.Semigroup.GreenR (0 : M₀) x ↔ x = 0 :=
  ⟨fun h ↦ greenR_zero_right.mp h.symm,
    by rintro rfl; exact _root_.Semigroup.GreenR.refl (0 : M₀)⟩

/-- Right $\mathcal{L}$-relation with `0` in a monoid with zero holds iff `x = 0`. -/
@[grind =] theorem greenL_zero_right {x : M₀} : _root_.Semigroup.GreenL x (0 : M₀) ↔ x = 0 :=
  ⟨fun h ↦ let ⟨⟨u, hu⟩, _⟩ := _root_.Semigroup.greenL_monoid_iff.mp h; (mul_zero u ▸ hu).symm,
    by rintro rfl; exact _root_.Semigroup.GreenL.refl (0 : M₀)⟩

/-- Left $\mathcal{L}$-relation with `0` in a monoid with zero holds iff `x = 0`. -/
@[grind =] theorem greenL_zero_left {x : M₀} : _root_.Semigroup.GreenL (0 : M₀) x ↔ x = 0 :=
  ⟨fun h ↦ greenL_zero_right.mp h.symm,
    by rintro rfl; exact _root_.Semigroup.GreenL.refl (0 : M₀)⟩

/-- In a monoid with zero, the Green $\mathcal{R}$-class of `0` is `{0}`. -/
@[simp, grind =] theorem greenRClass_zero : _root_.Semigroup.greenRClass (0 : M₀) = {0} :=
  Set.ext fun _ ↦ by
    simp only [_root_.Semigroup.mem_greenRClass_iff, greenR_zero_right, Set.mem_singleton_iff]

/-- In a monoid with zero, the Green $\mathcal{L}$-class of `0` is `{0}`. -/
@[simp, grind =] theorem greenLClass_zero : _root_.Semigroup.greenLClass (0 : M₀) = {0} :=
  Set.ext fun _ ↦ by
    simp only [_root_.Semigroup.mem_greenLClass_iff, greenL_zero_right, Set.mem_singleton_iff]

/-- In a monoid with zero, the Green $\mathcal{H}$-class of `0` is `{0}`. -/
@[simp, grind =] theorem greenHClass_zero : _root_.Semigroup.greenHClass (0 : M₀) = {0} :=
  Set.ext fun _ ↦ by
    simp only [_root_.Semigroup.mem_greenHClass_iff, _root_.Semigroup.greenH_iff,
      greenL_zero_right, greenR_zero_right, and_self, Set.mem_singleton_iff]
end ZeroGreenClasses
end Semigroup

/-- Any multiplicative equivalence between structures with a two-sided zero maps `0` to `0`. -/
theorem MulEquiv.map_zero_of_mulZeroClass {M₀ N₀ : Type*} [MulZeroClass M₀] [MulZeroClass N₀]
    (e : M₀ ≃* N₀) : e 0 = 0 := by
  calc e 0 = e (0 * e.symm 0) := by rw [zero_mul]
    _ = e 0 * e (e.symm 0) := map_mul e 0 (e.symm 0)
    _ = e 0 * 0 := by rw [e.apply_symm_apply]
    _ = 0 := mul_zero (e 0)

/-! ### 2. Inverse-Monoid Generating Sets and Abstract Polycyclic Monoids -/

namespace InverseMonoid
/-- A subset $\Lambda \subseteq M$ *generates* an inverse monoid $M$ if $M$ coincides with the
smallest subsemigroup containing $\Lambda \cup \Lambda^*$. -/
@[expose] def IsGeneratingSet {M : Type u} [_root_.InverseMonoid M] (Λ : Set M) : Prop :=
  Subsemigroup.closure (Λ ∪ star '' Λ) = ⊤

lemma isGeneratingSet_def {M : Type u} [_root_.InverseMonoid M] (Λ : Set M) :
    IsGeneratingSet Λ = (Subsemigroup.closure (Λ ∪ star '' Λ) = ⊤) := rfl

@[simp, grind =] theorem isGeneratingSet_iff {M : Type u} [_root_.InverseMonoid M] {Λ : Set M} :
    IsGeneratingSet Λ ↔ Subsemigroup.closure (Λ ∪ star '' Λ) = ⊤ := Iff.rfl

/-- Elimination principle for elements of an inverse monoid generated by $\Lambda$. -/
@[elab_as_elim]
theorem IsGeneratingSet.induction_on {M : Type u} [_root_.InverseMonoid M] {Λ : Set M}
    (hΛ : IsGeneratingSet Λ) {p : M → Prop} (mem : ∀ x ∈ Λ, p x) (star_mem : ∀ x ∈ Λ, p (star x))
    (mul : ∀ x y, p x → p y → p (x * y)) (a : M) : p a := by
  have ha : a ∈ Subsemigroup.closure (Λ ∪ star '' Λ) := hΛ ▸ trivial
  refine Subsemigroup.closure_induction ?_ (fun x y _ _ hx hy ↦ mul x y hx hy) ha
  rintro x (hx | ⟨y, hy, rfl⟩); exacts [mem x hx, star_mem y hy]

/-- Every inverse-monoid generating set is nonempty, since `Subsemigroup.closure ∅ = ⊥` cannot
contain `1 : M`. -/
theorem IsGeneratingSet.nonempty {M : Type u} [_root_.InverseMonoid M] {Λ : Set M}
    (hΛ : IsGeneratingSet Λ) : Λ.Nonempty := by
  by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have h1 : (1 : M) ∈ Subsemigroup.closure (Λ ∪ star '' Λ) := hΛ ▸ trivial
  rw [hEmpty, Set.image_empty, Set.union_empty, Subsemigroup.closure_empty] at h1; exact h1

/-- If $\Lambda$ generates $M$ as an inverse monoid, then $\Lambda \cup \Lambda^*$ also generates
$M$ as a submonoid. -/
theorem IsGeneratingSet.submonoid_closure_eq_top {M : Type u} [_root_.InverseMonoid M] {Λ : Set M}
    (hΛ : IsGeneratingSet Λ) : Submonoid.closure (Λ ∪ star '' Λ) = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ hΛ.induction_on (fun _ hx ↦ Submonoid.subset_closure (Or.inl hx))
    (fun x hx ↦ Submonoid.subset_closure (Or.inr ⟨x, hx, rfl⟩))
    (fun _ _ hx hy ↦ Submonoid.mul_mem _ hx hy) a

/-- When `1` belongs to `Subsemigroup.closure (Λ ∪ star '' Λ)`, inverse-monoid generation agrees
with `Submonoid.closure (Λ ∪ star '' Λ) = ⊤`. -/
theorem isGeneratingSet_iff_submonoid_closure_eq_top_of_one_mem {M : Type u}
    [_root_.InverseMonoid M]
    {Λ : Set M} (h1 : (1 : M) ∈ Subsemigroup.closure (Λ ∪ star '' Λ)) :
    IsGeneratingSet Λ ↔ Submonoid.closure (Λ ∪ star '' Λ) = ⊤ := by
  refine ⟨IsGeneratingSet.submonoid_closure_eq_top, fun hcl ↦ ?_⟩
  rw [isGeneratingSet_iff, eq_top_iff]; intro a _
  let S : Submonoid M := ⟨Subsemigroup.closure (Λ ∪ star '' Λ), h1⟩
  exact (Submonoid.closure_le.mpr Subsemigroup.subset_closure : Submonoid.closure _ ≤ S)
    (hcl ▸ Submonoid.mem_top a)
end InverseMonoid

namespace Semigroup

/-- A subset $\Lambda \subseteq S$ of an inverse monoid with zero $S$ is a *polycyclic generating
set* if $0 \neq 1$, $\Lambda$ generates $S$ as an inverse monoid, $x x^* = 1$ for all $x \in
\Lambda$, and $x y^* = 0$ for all distinct $x, y \in \Lambda$. -/
@[expose] def IsPolycyclicGeneratingSet {S : Type u} [InverseMonoidWithZero S] (Λ : Set S) : Prop :=
  (0 : S) ≠ 1 ∧ InverseMonoid.IsGeneratingSet Λ ∧
    (∀ ⦃x : S⦄, x ∈ Λ → x * star x = 1) ∧ (∀ ⦃x y : S⦄, x ∈ Λ → y ∈ Λ → x ≠ y → x * star y = 0)

lemma isPolycyclicGeneratingSet_def {S : Type u} [InverseMonoidWithZero S] (Λ : Set S) :
    IsPolycyclicGeneratingSet Λ = ((0 : S) ≠ 1 ∧ InverseMonoid.IsGeneratingSet Λ ∧
      (∀ ⦃x : S⦄, x ∈ Λ → x * star x = 1) ∧
      (∀ ⦃x y : S⦄, x ∈ Λ → y ∈ Λ → x ≠ y → x * star y = 0)) := rfl

@[grind =] theorem isPolycyclicGeneratingSet_iff {S : Type u} [InverseMonoidWithZero S]
    {Λ : Set S} : IsPolycyclicGeneratingSet Λ ↔ (0 : S) ≠ 1 ∧ InverseMonoid.IsGeneratingSet Λ ∧
      (∀ ⦃x : S⦄, x ∈ Λ → x * star x = 1) ∧
      (∀ ⦃x y : S⦄, x ∈ Λ → y ∈ Λ → x ≠ y → x * star y = 0) := Iff.rfl

namespace IsPolycyclicGeneratingSet
variable {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}

/-- In a monoid with a polycyclic generating set, `0 ≠ 1`. -/
theorem zero_ne_one (hΛ : IsPolycyclicGeneratingSet Λ) : (0 : S) ≠ 1 := hΛ.1

/-- A polycyclic generating set generates `S` as an inverse monoid. -/
theorem isGeneratingSet (hΛ : IsPolycyclicGeneratingSet Λ) : InverseMonoid.IsGeneratingSet Λ :=
  hΛ.2.1

/-- Every generator $x \in \Lambda$ is a right unit satisfying $x x^* = 1$. -/
theorem mul_star_self (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} (hx : x ∈ Λ) :
    x * star x = 1 := hΛ.2.2.1 hx

/-- Distinct generators $x \neq y$ in $\Lambda$ satisfy $x y^* = 0$. -/
theorem mul_star_eq_zero_of_ne (hΛ : IsPolycyclicGeneratingSet Λ) {x y : S}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) : x * star y = 0 := hΛ.2.2.2 hx hy hxy

/-- Every element of a polycyclic generating set is nonzero. -/
theorem ne_zero_of_mem (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} (hx : x ∈ Λ) : x ≠ 0 :=
  fun hx0 ↦ hΛ.zero_ne_one (by simpa only [hx0, zero_mul] using hΛ.mul_star_self hx)

/-- Any inverse monoid with zero admitting a polycyclic generating set is nontrivial. -/
theorem nontrivial_monoid (hΛ : IsPolycyclicGeneratingSet Λ) : Nontrivial S :=
  ⟨⟨0, 1, hΛ.zero_ne_one⟩⟩

private lemma pow_mul_pow_of_mul_eq_one {M : Type*} [Monoid M] {x y : M} (hxy : x * y = 1) :
    ∀ m n : ℕ, x ^ m * y ^ n = y ^ (n - m) * x ^ (m - n)
  | 0, n => by rw [pow_zero, one_mul, Nat.sub_zero, Nat.zero_sub, pow_zero, mul_one]
  | m + 1, 0 => by rw [pow_zero, mul_one, Nat.zero_sub, pow_zero, one_mul, Nat.sub_zero]
  | m + 1, n + 1 => by
    calc x ^ (m + 1) * y ^ (n + 1) = x ^ m * (x * y) * y ^ n := by
          rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x y (y ^ n), ← mul_assoc (x ^ m)]
      _ = y ^ (n - m) * x ^ (m - n) := by rw [hxy, mul_one, pow_mul_pow_of_mul_eq_one hxy m n]
      _ = y ^ (n + 1 - (m + 1)) * x ^ (m + 1 - (n + 1)) := by
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

/-- Every polycyclic generating set contains at least two distinct elements. -/
theorem nontrivial (hΛ : IsPolycyclicGeneratingSet Λ) : Λ.Nontrivial := by
  obtain ⟨x, hx⟩ := hΛ.isGeneratingSet.nonempty
  by_contra hnot
  have hall : ∀ y ∈ Λ, y = x := fun y hy ↦
    Classical.byContradiction fun hyx ↦ hnot ⟨x, hx, y, hy, Ne.symm hyx⟩
  have hxs : x * star x = 1 := hΛ.mul_star_self hx
  have hspan : ∀ a : S, ∃ n m : ℕ, a = star x ^ n * x ^ m := by
    refine hΛ.isGeneratingSet.induction_on (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ha hb ↦ ?_)
    · exact ⟨0, 1, by rw [hall y hy, pow_zero, pow_one, one_mul]⟩
    · exact ⟨1, 0, by rw [hall y hy, pow_one, pow_zero, mul_one]⟩
    · rcases ha with ⟨n₁, m₁, rfl⟩; rcases hb with ⟨n₂, m₂, rfl⟩
      refine ⟨n₁ + (n₂ - m₁), m₁ - n₂ + m₂, ?_⟩
      calc star x ^ n₁ * x ^ m₁ * (star x ^ n₂ * x ^ m₂) =
            star x ^ n₁ * (x ^ m₁ * star x ^ n₂) * x ^ m₂ := by simp only [mul_assoc]
        _ = star x ^ (n₁ + (n₂ - m₁)) * x ^ (m₁ - n₂ + m₂) := by
          rw [pow_mul_pow_of_mul_eq_one hxs]; simp only [pow_add, mul_assoc]
  obtain ⟨n, m, h0⟩ := hspan 0
  have hxn : x ^ n * star x ^ n = 1 := by
    simpa only [Nat.sub_self, pow_zero, one_mul] using pow_mul_pow_of_mul_eq_one hxs n n
  have hxm : x ^ m * star x ^ m = 1 := by
    simpa only [Nat.sub_self, pow_zero, one_mul] using pow_mul_pow_of_mul_eq_one hxs m m
  refine hΛ.ne_zero_of_mem hx ?_
  calc x = x * (x ^ n * star x ^ n) * (x ^ m * star x ^ m) := by rw [hxn, hxm, mul_one, mul_one]
    _ = x ^ (n + 1) * (star x ^ n * x ^ m) * star x ^ m := by rw [pow_succ']; simp only [mul_assoc]
    _ = 0 := by rw [← h0, mul_zero, zero_mul]

/-- Every polycyclic generating set $\Lambda$ has cardinality $|\Lambda| \ge 2$. -/
theorem two_le_card (hΛ : IsPolycyclicGeneratingSet Λ) : 2 ≤ Cardinal.mk Λ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hΛ.nontrivial
  exact Cardinal.two_le_iff.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩

end IsPolycyclicGeneratingSet

/-- Characterization of `PaperLib.Semigroup.IsPolycyclicGeneratingSet` replacing
`Subsemigroup.closure` by `Submonoid.closure`. -/
theorem isPolycyclicGeneratingSet_iff_submonoid_closure
    {S : Type u} [InverseMonoidWithZero S] {Λ : Set S} :
    IsPolycyclicGeneratingSet Λ ↔ (0 : S) ≠ 1 ∧ Submonoid.closure (Λ ∪ star '' Λ) = ⊤ ∧
      (∀ ⦃x : S⦄, x ∈ Λ → x * star x = 1) ∧
      (∀ ⦃x y : S⦄, x ∈ Λ → y ∈ Λ → x ≠ y → x * star y = 0) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.zero_ne_one, hΛ.isGeneratingSet.submonoid_closure_eq_top,
    hΛ.2.2.1, hΛ.2.2.2⟩, fun ⟨h01, hcl, h1, horth⟩ ↦ ⟨h01, ?_, h1, horth⟩⟩
  have hne : Λ.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have h0mem : (0 : S) ∈ Submonoid.closure (Λ ∪ star '' Λ) := hcl ▸ trivial
    rw [hEmpty, Set.image_empty, Set.union_empty, Submonoid.closure_empty] at h0mem
    exact h01 (Submonoid.mem_bot.mp h0mem)
  obtain ⟨x, hx⟩ := hne
  have hone : (1 : S) ∈ Subsemigroup.closure (Λ ∪ star '' Λ) := h1 hx ▸ Subsemigroup.mul_mem _
    (Subsemigroup.subset_closure (Or.inl hx)) (Subsemigroup.subset_closure (Or.inr ⟨x, hx, rfl⟩))
  exact (InverseMonoid.isGeneratingSet_iff_submonoid_closure_eq_top_of_one_mem hone).mpr hcl

/-- An inverse monoid with zero $S$ is a *polycyclic monoid* if it admits a polycyclic generating
set $\Lambda \subseteq S$. -/
class IsPolycyclicMonoid (S : Type u) [InverseMonoidWithZero S] : Prop where
  /-- Existence of a polycyclic generating set for `S`. -/
  exists_isPolycyclicGeneratingSet : ∃ Λ : Set S, IsPolycyclicGeneratingSet Λ

/-- Characterization of `PaperLib.Semigroup.IsPolycyclicMonoid` by existence of a polycyclic
generating set. -/
theorem isPolycyclicMonoid_iff {S : Type u} [InverseMonoidWithZero S] :
    IsPolycyclicMonoid S ↔ ∃ Λ : Set S, IsPolycyclicGeneratingSet Λ :=
  ⟨fun h ↦ h.exists_isPolycyclicGeneratingSet, fun h ↦ ⟨h⟩⟩

/-- Every polycyclic monoid is nontrivial ($0 \neq 1$). -/
@[expose] scoped instance (priority := 100) IsPolycyclicMonoid.instNontrivial {S : Type u}
    [InverseMonoidWithZero S] [IsPolycyclicMonoid S] : Nontrivial S :=
  let ⟨_, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  hΛ.nontrivial_monoid

/-! ### 3. The Canonical Normal-Form Polycyclic Monoid -/

/-- The canonical polycyclic monoid $\mathcal{P}_\alpha$ over an alphabet $\alpha$, consisting of
`zero` ($0$) and reduced normal-form words `elem u v` representing $u^* v$ for positive words
$u, v \in \mathrm{FreeMonoid}\,\alpha$. -/
inductive PolycyclicMonoid (α : Type u) : Type u
  /-- The absorbing zero element of $\mathcal{P}_\alpha$. -/
  | zero : PolycyclicMonoid α
  /-- Normal-form nonzero element representing $u^* v$ for $u, v \in \mathrm{FreeMonoid}\,\alpha$.
-/
  | elem (u v : FreeMonoid α) : PolycyclicMonoid α

namespace PolycyclicMonoid
section BasicStructure
variable {α : Type u}

/-- Zero element `zero` of `PolycyclicMonoid α`. -/
instance instZero : Zero (PolycyclicMonoid α) := ⟨zero⟩

/-- Definitional equality `(zero : PolycyclicMonoid α) = 0`. -/
@[grind =] theorem zero_eq : (zero : PolycyclicMonoid α) = 0 := rfl

/-- Multiplicative identity `1 = elem 1 1` of `PolycyclicMonoid α`. -/
instance instOne : One (PolycyclicMonoid α) := ⟨elem 1 1⟩

/-- Definitional formula `(1 : PolycyclicMonoid α) = elem 1 1`. -/
theorem one_def : (1 : PolycyclicMonoid α) = elem 1 1 := rfl

@[simp, grind .] theorem elem_ne_zero (u v : FreeMonoid α) : (elem u v : PolycyclicMonoid α) ≠ 0 :=
  fun h ↦ nomatch h

/-- Injectivity of `PolycyclicMonoid.elem` in both word arguments. -/
@[grind =] theorem elem_inj {u₁ v₁ u₂ v₂ : FreeMonoid α} :
    (elem u₁ v₁ : PolycyclicMonoid α) = elem u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  iff_of_eq (PolycyclicMonoid.elem.injEq u₁ v₁ u₂ v₂)

/-- `PolycyclicMonoid α` is nontrivial for every type `α` (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial (PolycyclicMonoid α) := ⟨⟨0, 1, (elem_ne_zero 1 1).symm⟩⟩

/-- Involution on `PolycyclicMonoid α` fixing `0` and swapping `elem u v` with `elem v u`. -/
instance instStar : Star (PolycyclicMonoid α) where
  star | zero => 0 | elem u v => elem v u

/-- Involution on `0 : PolycyclicMonoid α` evaluates to `0`. -/
theorem star_zero : star (0 : PolycyclicMonoid α) = 0 := rfl

@[simp, grind =] theorem star_elem (u v : FreeMonoid α) :
    star (elem u v : PolycyclicMonoid α) = elem v u := rfl

/-- Right-suffix-cancelling multiplication on `PolycyclicMonoid α`. -/
noncomputable instance instMul : Mul (PolycyclicMonoid α) where
  mul x y := match x, y with
    | zero, _ => 0
    | _, zero => 0
    | elem u v, elem w z =>
      have := Classical.propDecidable (∃ p : FreeMonoid α, v = p * w)
      have := Classical.propDecidable (∃ q : FreeMonoid α, w = q * v)
      if hp : ∃ p : FreeMonoid α, v = p * w then elem u (hp.choose * z)
      else if hq : ∃ q : FreeMonoid α, w = q * v then elem (hq.choose * u) z
      else 0

private lemma eq_one_of_mul_eq_one {p q : FreeMonoid α} (h : p * q = 1) : p = 1 ∧ q = 1 := by
  have hl : p.toList ++ q.toList = [] := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_one] using congrArg FreeMonoid.toList h
  exact ⟨FreeMonoid.ext (List.append_eq_nil_iff.mp hl).1,
    FreeMonoid.ext (List.append_eq_nil_iff.mp hl).2⟩

private lemma levi_suffix {p v r w : FreeMonoid α} (h : p * v = r * w) :
    (∃ s : FreeMonoid α, v = s * w) ∨ (∃ q : FreeMonoid α, w = q * v) := by
  have hl : p.toList ++ v.toList = r.toList ++ w.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
  rcases List.append_eq_append_iff.mp hl with ⟨m, _, hvw⟩ | ⟨m, _, hwv⟩
  · exact Or.inl ⟨FreeMonoid.ofList m, by
      rw [← FreeMonoid.ofList_toList v, hvw, FreeMonoid.ofList_append, FreeMonoid.ofList_toList]⟩
  · exact Or.inr ⟨FreeMonoid.ofList m, by
      rw [← FreeMonoid.ofList_toList w, hwv, FreeMonoid.ofList_append, FreeMonoid.ofList_toList]⟩

@[simp, grind =] theorem elem_mul_elem_of_mul_right (u p w z : FreeMonoid α) :
    elem u (p * w) * elem w z = elem u (p * z) := by
  classical
  change (if hp : ∃ p' : FreeMonoid α, p * w = p' * w then elem u (hp.choose * z)
    else if hq : ∃ q : FreeMonoid α, w = q * (p * w) then elem (hq.choose * u) z else 0) = _
  split_ifs with hp
  exacts [by rw [mul_right_cancel hp.choose_spec.symm], False.elim (hp ⟨p, rfl⟩),
    False.elim (hp ⟨p, rfl⟩)]

@[simp, grind =] theorem elem_mul_elem_of_mul_left (u v q z : FreeMonoid α) :
    elem u v * elem (q * v) z = elem (q * u) z := by
  classical
  change (if hp : ∃ p : FreeMonoid α, v = p * (q * v) then elem u (hp.choose * z)
    else if hq : ∃ q' : FreeMonoid α, q * v = q' * v then elem (hq.choose * u) z else 0) = _
  split_ifs with hp hq
  · have hmul : (hp.choose * q) * v = 1 * v := by rw [mul_assoc, ← hp.choose_spec, one_mul]
    rcases eq_one_of_mul_eq_one (mul_right_cancel hmul) with ⟨hp1, hq1⟩
    rw [hp1, hq1, one_mul, one_mul]
  · rw [mul_right_cancel hq.choose_spec.symm]
  · exact False.elim (hq ⟨q, rfl⟩)

@[simp, grind =] theorem elem_mul_elem_same (u w z : FreeMonoid α) :
    elem u w * elem w z = elem u z := by
  simpa only [one_mul] using elem_mul_elem_of_mul_right u 1 w z

/-- When neither `w` is a suffix of `v` nor `v` is a suffix of `w`, `elem u v * elem w z = 0`. -/
theorem elem_mul_elem_eq_zero_of_not_exists {u v w z : FreeMonoid α}
    (hp : ¬ ∃ p : FreeMonoid α, v = p * w) (hq : ¬ ∃ q : FreeMonoid α, w = q * v) :
    elem u v * elem w z = 0 := by
  classical
  change (if hp' : ∃ p : FreeMonoid α, v = p * w then elem u (hp'.choose * z)
    else if hq' : ∃ q : FreeMonoid α, w = q * v then elem (hq'.choose * u) z else 0) = 0
  simp only [hp, hq, ↓reduceDIte]

private noncomputable def shiftFun (u v x : FreeMonoid α) : Option (FreeMonoid α) :=
  have := Classical.propDecidable (∃ p : FreeMonoid α, x = p * u)
  if h : ∃ p : FreeMonoid α, x = p * u then some (h.choose * v) else none

private lemma shiftFun_eq_some_iff {u v x y : FreeMonoid α} :
    shiftFun u v x = some y ↔ ∃ p : FreeMonoid α, x = p * u ∧ y = p * v := by
  classical
  dsimp only [shiftFun]; split_ifs with h
  · refine ⟨fun hy ↦ ?_, fun ⟨p, hx, hy⟩ ↦
      congrArg some (by rw [mul_right_cancel (h.choose_spec.symm.trans hx), hy])⟩
    injection hy with hy'; exact ⟨h.choose, h.choose_spec, hy'.symm⟩
  · exact ⟨fun hy ↦ (nomatch hy), fun ⟨p, hx, _⟩ ↦ False.elim (h ⟨p, hx⟩)⟩

private lemma shiftFun_inv_aux (u v x y : FreeMonoid α) :
    shiftFun v u y = some x ↔ shiftFun u v x = some y := by
  rw [shiftFun_eq_some_iff, shiftFun_eq_some_iff]
  exact ⟨fun ⟨p, hy, hx⟩ ↦ ⟨p, hx, hy⟩, fun ⟨p, hx, hy⟩ ↦ ⟨p, hy, hx⟩⟩

/-- Faithful partial-bijection representation $\rho : \mathcal{P}_\alpha \to
\mathcal{I}(\mathrm{FreeMonoid}\,\alpha)$ sending `0` to `⟨⊥⟩` and `elem u v` to the suffix-shift
partial bijection $p u \mapsto p v$. -/
noncomputable def toPartialPerm :
    PolycyclicMonoid α → InverseSemigroup.PartialPerm (FreeMonoid α)
  | zero => ⟨⊥⟩
  | elem u v =>
    ⟨{ toFun := fun x ↦
         have := Classical.propDecidable (∃ p : FreeMonoid α, x = p * u)
         if h : ∃ p : FreeMonoid α, x = p * u then some (h.choose * v) else none
       invFun := fun y ↦
         have := Classical.propDecidable (∃ p : FreeMonoid α, y = p * v)
         if h : ∃ p : FreeMonoid α, y = p * v then some (h.choose * u) else none
       inv := by exact shiftFun_inv_aux u v }⟩

/-- Graph membership characterization for `toPartialPerm (elem u v)`: $y \in \rho(u^* v)(x)$ holds
if and only if $x = p u$ and $y = p v$ for some word $p \in \mathrm{FreeMonoid}\,\alpha$. -/
theorem mem_toPartialPerm_elem_iff {u v x y : FreeMonoid α} :
    y ∈ (toPartialPerm (elem u v)).toPEquiv x ↔ ∃ p : FreeMonoid α, x = p * u ∧ y = p * v :=
  Option.mem_def.trans shiftFun_eq_some_iff

/-- The partial-bijection representation maps `0` to the empty partial bijection `⟨⊥⟩`. -/
@[simp, grind =] theorem toPartialPerm_zero :
    toPartialPerm (0 : PolycyclicMonoid α) = ⟨⊥⟩ := by
  simp only [toPartialPerm]

/-- The partial-bijection representation maps `1` to the identity partial bijection `1`. -/
@[simp, grind =] theorem toPartialPerm_one :
    toPartialPerm (1 : PolycyclicMonoid α) = 1 := by
  refine (mul_one (toPartialPerm (1 : PolycyclicMonoid α))).symm.trans
    (InverseSemigroup.PartialPerm.ext_mem_iff fun x y ↦ ?_)
  rw [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
  refine ⟨fun ⟨m, hm, hy⟩ ↦ ?_, fun hy ↦ ⟨x, ?_, hy⟩⟩
  · rcases mem_toPartialPerm_elem_iff.mp hm with ⟨p, hx, hm'⟩
    exact hx.trans hm'.symm ▸ hy
  · exact mem_toPartialPerm_elem_iff.mpr ⟨x, (mul_one x).symm, (mul_one x).symm⟩

private lemma toPartialPerm_elem_ne_zero (u v : FreeMonoid α) :
    toPartialPerm (elem u v) ≠ toPartialPerm (zero : PolycyclicMonoid α) := fun h ↦ by
  have hv : v ∈ (toPartialPerm (elem u v)).toPEquiv u :=
    mem_toPartialPerm_elem_iff.mpr ⟨1, (one_mul u).symm, (one_mul v).symm⟩
  rw [h, show (toPartialPerm (zero : PolycyclicMonoid α)).toPEquiv = ⊥ from rfl,
    Option.mem_def, PEquiv.bot_apply] at hv; nomatch hv

/-- The partial-bijection representation `toPartialPerm` is injective. -/
theorem toPartialPerm_injective : Function.Injective (toPartialPerm (α := α))
  | zero, zero, _ => rfl
  | zero, elem u v, h => False.elim (toPartialPerm_elem_ne_zero u v h.symm)
  | elem u v, zero, h => False.elim (toPartialPerm_elem_ne_zero u v h)
  | elem u₁ v₁, elem u₂ v₂, hab => by
    have h₁ : v₁ ∈ (toPartialPerm (elem u₂ v₂)).toPEquiv u₁ :=
      hab ▸ mem_toPartialPerm_elem_iff.mpr ⟨1, (one_mul u₁).symm, (one_mul v₁).symm⟩
    have h₂ : v₂ ∈ (toPartialPerm (elem u₁ v₁)).toPEquiv u₂ :=
      hab.symm ▸ mem_toPartialPerm_elem_iff.mpr ⟨1, (one_mul u₂).symm, (one_mul v₂).symm⟩
    rcases mem_toPartialPerm_elem_iff.mp h₁ with ⟨p, hu₁, hv₁⟩
    rcases mem_toPartialPerm_elem_iff.mp h₂ with ⟨q, hu₂, _⟩
    have hpq : (p * q) * u₁ = 1 * u₁ := by rw [mul_assoc, ← hu₂, ← hu₁, one_mul]
    rcases eq_one_of_mul_eq_one (mul_right_cancel hpq) with ⟨rfl, -⟩
    rw [one_mul] at hu₁ hv₁; rw [hu₁, hv₁]

/-- Two elements of `PolycyclicMonoid α` have equal partial-bijection images iff they are equal. -/
@[simp, grind =] theorem toPartialPerm_inj {a b : PolycyclicMonoid α} :
    toPartialPerm a = toPartialPerm b ↔ a = b :=
  toPartialPerm_injective.eq_iff

/-- The partial-bijection representation preserves multiplication. -/
@[simp, grind =] theorem toPartialPerm_mul (a b : PolycyclicMonoid α) :
    toPartialPerm (a * b) = toPartialPerm a * toPartialPerm b := by
  cases a with
  | zero => exact InverseSemigroup.PartialPerm.ext (PEquiv.bot_trans _).symm
  | elem u v =>
    cases b with
    | zero => exact InverseSemigroup.PartialPerm.ext (PEquiv.trans_bot _).symm
    | elem w z =>
      by_cases hp : ∃ p : FreeMonoid α, v = p * w
      · rcases hp with ⟨p, rfl⟩; rw [elem_mul_elem_of_mul_right]
        refine InverseSemigroup.PartialPerm.ext_mem_iff fun x y ↦ ?_
        simp only [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
          mem_toPartialPerm_elem_iff]
        refine ⟨fun ⟨r, hx, hy⟩ ↦ ⟨r * (p * w), ⟨r, hx, rfl⟩, r * p, (mul_assoc r p w).symm,
            by rw [mul_assoc, ← hy]⟩, fun ⟨m, ⟨r, hx, hm⟩, s, hms, hy⟩ ↦ ⟨r, hx, ?_⟩⟩
        have hrs : r * p = s := mul_right_cancel (by rw [mul_assoc, ← hm, hms])
        rw [hy, ← hrs, mul_assoc]
      · by_cases hq : ∃ q : FreeMonoid α, w = q * v
        · rcases hq with ⟨q, rfl⟩; rw [elem_mul_elem_of_mul_left]
          refine InverseSemigroup.PartialPerm.ext_mem_iff fun x y ↦ ?_
          simp only [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
            mem_toPartialPerm_elem_iff]
          refine ⟨fun ⟨s, hx, hy⟩ ↦ ⟨(s * q) * v, ⟨s * q, by rw [mul_assoc, ← hx], rfl⟩, s,
              mul_assoc s q v, hy⟩, fun ⟨m, ⟨r, hx, hm⟩, s, hms, hy⟩ ↦ ⟨s, ?_, hy⟩⟩
          have hrs : r = s * q := mul_right_cancel (by rw [← hm, hms, mul_assoc])
          rw [hx, hrs, mul_assoc]
        · rw [elem_mul_elem_eq_zero_of_not_exists hp hq]
          refine InverseSemigroup.PartialPerm.ext_mem_iff fun x y ↦ ⟨fun hmem ↦ ?_, ?_⟩
          · rw [show (toPartialPerm (0 : PolycyclicMonoid α)).toPEquiv = ⊥ from rfl,
              Option.mem_def, PEquiv.bot_apply] at hmem
            nomatch hmem
          · rw [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
            rintro ⟨m, hm₁, hm₂⟩
            rcases mem_toPartialPerm_elem_iff.mp hm₁ with ⟨r, -, rfl⟩
            rcases mem_toPartialPerm_elem_iff.mp hm₂ with ⟨s, hms, -⟩
            exact False.elim ((levi_suffix hms).elim hp hq)

/-- The partial-bijection representation commutes with `star`. -/
@[simp, grind =] theorem toPartialPerm_star (a : PolycyclicMonoid α) :
    toPartialPerm (star a) = star (toPartialPerm a) := by
  cases a with
  | zero => exact InverseSemigroup.PartialPerm.ext PEquiv.symm_bot.symm
  | elem u v =>
    exact InverseSemigroup.PartialPerm.ext_mem_iff fun x y ↦ by
      simp only [star_elem, InverseSemigroup.PartialPerm.toPEquiv_star,
        PEquiv.mem_iff_mem, mem_toPartialPerm_elem_iff, and_comm]

private lemma mul_assoc_aux (a b c : PolycyclicMonoid α) : a * b * c = a * (b * c) :=
  toPartialPerm_injective <| by simp only [toPartialPerm_mul, mul_assoc]

private lemma star_mul_aux (a b : PolycyclicMonoid α) : star (a * b) = star b * star a :=
  toPartialPerm_injective <| by simp only [toPartialPerm_star, toPartialPerm_mul, star_mul]

private lemma mul_star_mul_self_aux (a : PolycyclicMonoid α) : a * star a * a = a :=
  toPartialPerm_injective <| by
    simp only [toPartialPerm_mul, toPartialPerm_star, InverseSemigroup.mul_star_mul_self]

private lemma comm_of_idempotent_aux {e f : PolycyclicMonoid α}
    (he : e * e = e) (hf : f * f = f) : e * f = f * e :=
  toPartialPerm_injective <| by
    simp only [toPartialPerm_mul]
    exact InverseSemigroup.comm_of_idempotent
      (by rw [← toPartialPerm_mul, he]) (by rw [← toPartialPerm_mul, hf])

/-- Canonical `InverseMonoidWithZero` structure on `PolycyclicMonoid α` (without any decidability
assumption on `α`). -/
noncomputable instance instInverseMonoidWithZero :
    InverseMonoidWithZero (PolycyclicMonoid α) where
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by
    cases a with
    | zero => rfl
    | elem u v =>
      rw [one_def]; simpa only [mul_one, one_mul] using elem_mul_elem_of_mul_left 1 1 u v
  mul_one a := by
    cases a with
    | zero => rfl
    | elem u v => rw [one_def]; simpa only [mul_one] using elem_mul_elem_of_mul_right u v 1 1
  zero_mul _ := rfl
  mul_zero a := by cases a <;> rfl
  star_involutive a := by cases a <;> rfl
  star_mul a b := by exact star_mul_aux a b
  mul_star_mul_self a := by exact mul_star_mul_self_aux a
  comm_of_idempotent he hf := by exact comm_of_idempotent_aux he hf

/-- The faithful partial-bijection representation $\rho : \mathcal{P}_\alpha \to
\mathcal{I}(\mathrm{FreeMonoid}\,\alpha)$ bundled as a monoid homomorphism. -/
noncomputable def toPartialPermMonoidHom :
    PolycyclicMonoid α →* InverseSemigroup.PartialPerm (FreeMonoid α) where
  toFun := toPartialPerm
  map_one' := toPartialPerm_one
  map_mul' := toPartialPerm_mul

/-- Evaluation of `toPartialPermMonoidHom` agrees with `toPartialPerm`. -/
@[simp, grind =] theorem toPartialPermMonoidHom_apply (a : PolycyclicMonoid α) :
    toPartialPermMonoidHom a = toPartialPerm a := by
  simp only [toPartialPermMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
end BasicStructure

section GeneratorsAndPosHom
variable {α : Type u}

/-- Canonical positive generator `gen a = elem 1 (FreeMonoid.of a)` in `PolycyclicMonoid α`. -/
@[expose] def gen (a : α) : PolycyclicMonoid α := elem 1 (FreeMonoid.of a)

/-- Definitional formula for `PolycyclicMonoid.gen`. -/
theorem gen_def (a : α) : gen a = elem 1 (FreeMonoid.of a) := rfl

/-- The generator map `PolycyclicMonoid.gen` is injective. -/
theorem gen_injective : Function.Injective (gen (α := α)) :=
  fun _ _ h ↦ FreeMonoid.of_injective (elem_inj.mp h).2

@[simp, grind =] theorem gen_inj {a b : α} : gen a = gen b ↔ a = b := gen_injective.eq_iff

@[simp, grind .] theorem gen_ne_zero (a : α) : gen a ≠ 0 := elem_ne_zero 1 (FreeMonoid.of a)

@[simp, grind =] theorem gen_mul_star_gen_self (a : α) : gen a * star (gen a) = 1 := by
  rw [gen_def, star_elem, elem_mul_elem_same, one_def]

private lemma not_of_eq_mul_of_of_ne {a b : α} (h : a ≠ b) :
    ¬ ∃ p : FreeMonoid α, FreeMonoid.of a = p * FreeMonoid.of b := by
  rintro ⟨p, hp⟩
  have hl : [a] = p.toList ++ [b] := by
    simpa only [FreeMonoid.toList_of, FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hp
  have hlen : p.toList = [] := List.length_eq_zero_iff.mp <| by
    have := congrArg List.length hl
    simp only [List.length_singleton, List.length_append] at this; omega
  rw [hlen, List.nil_append, List.singleton_inj] at hl; exact h hl

@[simp, grind =] theorem gen_mul_star_gen_of_ne {a b : α} (h : a ≠ b) :
    gen a * star (gen b) = 0 := by
  rw [gen_def, gen_def, star_elem]
  exact elem_mul_elem_eq_zero_of_not_exists (not_of_eq_mul_of_of_ne h)
    (not_of_eq_mul_of_of_ne h.symm)

/-- Canonical embedding `v ↦ elem 1 v` of positive words `FreeMonoid α` into `PolycyclicMonoid α`.
-/
@[expose] noncomputable def posHom : FreeMonoid α →* PolycyclicMonoid α where
  toFun v := elem 1 v
  map_one' := rfl
  map_mul' u v := by simpa only [mul_one] using (elem_mul_elem_of_mul_right 1 u 1 v).symm

/-- Evaluation formula `posHom v = elem 1 v`. -/
@[grind =] theorem posHom_apply (v : FreeMonoid α) : posHom v = elem 1 v := rfl

@[simp, grind =] theorem posHom_of (a : α) : posHom (FreeMonoid.of a) = gen a := rfl

/-- The positive word homomorphism `PolycyclicMonoid.posHom` is injective. -/
theorem posHom_injective : Function.Injective (posHom (α := α)) := fun _ _ h ↦ (elem_inj.mp h).2

@[simp, grind =] theorem posHom_inj {u v : FreeMonoid α} : posHom u = posHom v ↔ u = v :=
  posHom_injective.eq_iff

@[simp, grind .] theorem posHom_ne_zero (u : FreeMonoid α) : posHom u ≠ 0 := elem_ne_zero 1 u

@[simp, grind =] theorem posHom_mul_star_posHom_self (u : FreeMonoid α) :
    posHom u * star (posHom u) = 1 := by
  rw [posHom_apply, star_elem, elem_mul_elem_same, one_def]

@[simp, grind =] theorem star_posHom_mul_posHom (u v : FreeMonoid α) :
    star (posHom u) * posHom v = elem u v := by
  rw [posHom_apply, posHom_apply, star_elem, elem_mul_elem_same]

/-- `PolycyclicMonoid α` is infinite whenever `α` is nonempty. -/
instance instInfinite [Nonempty α] : Infinite (PolycyclicMonoid α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine Infinite.of_injective
    (fun n : ℕ ↦ elem 1 (FreeMonoid.ofList (List.replicate n a))) fun m n h ↦ ?_
  have hl := congrArg (fun w : FreeMonoid α ↦ w.toList.length) (elem_inj.mp h).2
  simpa only [FreeMonoid.toList_ofList, List.length_replicate] using hl
end GeneratorsAndPosHom

section GeneratingSet
/-- The canonical generating set $\Lambda_\alpha = \{\mathrm{gen}\,a \mid a \in \alpha\}$ of
`PolycyclicMonoid α`. -/
def genSet (α : Type u) : Set (PolycyclicMonoid α) := Set.range (gen (α := α))

lemma genSet_def (α : Type u) : genSet α = Set.range (gen (α := α)) := by
  unfold genSet; rfl

@[grind =] theorem mem_genSet_iff {α : Type u} {x : PolycyclicMonoid α} :
    x ∈ genSet α ↔ ∃ a : α, gen a = x := Iff.rfl

/-- Every canonical generator `gen a` belongs to `genSet α`. -/
@[grind .] theorem gen_mem_genSet {α : Type u} (a : α) : gen a ∈ genSet α := ⟨a, rfl⟩

/-- The cardinality of `PolycyclicMonoid.genSet α` equals `#α`. -/
@[simp, grind =] theorem card_genSet (α : Type u) : Cardinal.mk (genSet α) = Cardinal.mk α :=
  Cardinal.mk_range_eq gen gen_injective

/-- For any nontrivial alphabet `α`, `PolycyclicMonoid.genSet α` is a polycyclic generating set for
`PolycyclicMonoid α`. -/
theorem isPolycyclicGeneratingSet_genSet {α : Type u} [Nontrivial α] :
    IsPolycyclicGeneratingSet (genSet α) := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne α
  let C := Subsemigroup.closure (genSet α ∪ star '' genSet α)
  have hgen_mem : ∀ a : α, gen a ∈ C := fun a ↦ Subsemigroup.subset_closure (Or.inl ⟨a, rfl⟩)
  have hstar_gen_mem : ∀ a : α, star (gen a) ∈ C :=
    fun a ↦ Subsemigroup.subset_closure (Or.inr ⟨gen a, ⟨a, rfl⟩, rfl⟩)
  have hone_mem : (1 : PolycyclicMonoid α) ∈ C :=
    gen_mul_star_gen_self a₀ ▸ Subsemigroup.mul_mem _ (hgen_mem a₀) (hstar_gen_mem a₀)
  have hzero_mem : (0 : PolycyclicMonoid α) ∈ C :=
    gen_mul_star_gen_of_ne hab₀ ▸ Subsemigroup.mul_mem _ (hgen_mem a₀) (hstar_gen_mem b₀)
  have hpos_mem : ∀ v : FreeMonoid α, posHom v ∈ C := fun v ↦ by
    induction v using FreeMonoid.inductionOn' with
    | one => simpa only [map_one] using hone_mem
    | of_mul c _ ih => rw [map_mul, posHom_of]; exact Subsemigroup.mul_mem _ (hgen_mem c) ih
  have hneg_mem : ∀ u : FreeMonoid α, star (posHom u) ∈ C := fun u ↦ by
    induction u using FreeMonoid.inductionOn' with
    | one => simpa only [map_one, star_one] using hone_mem
    | of_mul c _ ih =>
      rw [map_mul, posHom_of, star_mul]; exact Subsemigroup.mul_mem _ ih (hstar_gen_mem c)
  refine ⟨(elem_ne_zero 1 1).symm, ?_, ?_, ?_⟩
  · rw [InverseMonoid.isGeneratingSet_iff, eq_top_iff]; rintro (_ | ⟨u, v⟩) -
    exacts [hzero_mem,
      star_posHom_mul_posHom u v ▸ Subsemigroup.mul_mem _ (hneg_mem u) (hpos_mem v)]
  · rintro _ ⟨a, rfl⟩; exact gen_mul_star_gen_self a
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hne
    exact gen_mul_star_gen_of_ne fun hab ↦ hne (congrArg gen hab)

/-- `PolycyclicMonoid.genSet α` is a polycyclic generating set if and only if `α` is nontrivial. -/
theorem isPolycyclicGeneratingSet_genSet_iff_nontrivial {α : Type u} :
    IsPolycyclicGeneratingSet (genSet α) ↔ Nontrivial α :=
  ⟨fun hΛ ↦ let ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := hΛ.nontrivial
    ⟨⟨a, b, fun h ↦ hab (congrArg gen h)⟩⟩, fun _ ↦ isPolycyclicGeneratingSet_genSet⟩

/-- `PolycyclicMonoid α` is a polycyclic monoid whenever `α` is nontrivial. -/
instance instIsPolycyclicMonoid {α : Type u} [Nontrivial α] :
    IsPolycyclicMonoid (PolycyclicMonoid α) := ⟨⟨genSet α, isPolycyclicGeneratingSet_genSet⟩⟩

private lemma exists_mul_of_subsingleton {α : Type u} [Subsingleton α] {x y : FreeMonoid α}
    (hle : y.toList.length ≤ x.toList.length) : ∃ p : FreeMonoid α, x = p * y :=
  ⟨FreeMonoid.ofList (List.take (x.toList.length - y.toList.length) x.toList), FreeMonoid.ext <| by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]
    exact List.ext_get (by simp only [List.length_append, List.length_take]; omega)
      fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- `PolycyclicMonoid α` is an `IsPolycyclicMonoid` if and only if `α` is nontrivial. -/
theorem isPolycyclicMonoid_iff_nontrivial {α : Type u} :
    IsPolycyclicMonoid (PolycyclicMonoid α) ↔ Nontrivial α := by
  refine ⟨fun ⟨Λ, hΛ⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨x, hx, y, hy, hxy⟩ := hΛ.nontrivial
  have hx0 : x ≠ 0 := hΛ.ne_zero_of_mem hx
  have hsy0 : star y ≠ 0 := InverseMonoidWithZero.star_eq_zero.not.mpr (hΛ.ne_zero_of_mem hy)
  cases x with
  | zero => exact hx0 rfl
  | elem u₁ v₁ =>
    have hmul0 : elem u₁ v₁ * star y = 0 := hΛ.mul_star_eq_zero_of_ne hx hy hxy
    cases hsy : star y with
    | zero => exact hsy0 hsy
    | elem u₂ v₂ =>
      rw [hsy] at hmul0
      rcases le_total u₂.toList.length v₁.toList.length with hle | hle
      · rcases exists_mul_of_subsingleton hle with ⟨p, rfl⟩
        rw [elem_mul_elem_of_mul_right] at hmul0; exact elem_ne_zero _ _ hmul0
      · rcases exists_mul_of_subsingleton hle with ⟨q, rfl⟩
        rw [elem_mul_elem_of_mul_left] at hmul0; exact elem_ne_zero _ _ hmul0
end GeneratingSet

private lemma elem_mul_elem_eq_elem_cases {α : Type u} {u v w z r s : FreeMonoid α}
    (h : (elem u v : PolycyclicMonoid α) * elem w z = elem r s) :
    (∃ p : FreeMonoid α, v = p * w ∧ r = u ∧ s = p * z) ∨
      (∃ q : FreeMonoid α, w = q * v ∧ r = q * u ∧ s = z) := by
  by_cases hp : ∃ p : FreeMonoid α, v = p * w
  · rcases hp with ⟨p, rfl⟩
    rw [elem_mul_elem_of_mul_right, elem_inj] at h; exact Or.inl ⟨p, rfl, h.1.symm, h.2.symm⟩
  · by_cases hq : ∃ q : FreeMonoid α, w = q * v
    · rcases hq with ⟨q, rfl⟩
      rw [elem_mul_elem_of_mul_left, elem_inj] at h; exact Or.inr ⟨q, rfl, h.1.symm, h.2.symm⟩
    · rw [elem_mul_elem_eq_zero_of_not_exists hp hq] at h
      exact False.elim (elem_ne_zero r s h.symm)

section IdempotentsAndOrder

/-- A nonzero normal-form element `elem u v` of `PolycyclicMonoid α` is idempotent if and only if
`u = v`. -/
@[simp, grind =] theorem isIdempotentElem_elem_iff {α : Type u} {u v : FreeMonoid α} :
    IsIdempotentElem (elem u v) ↔ u = v :=
  ⟨fun he ↦ (elem_inj.mp (InverseSemigroup.star_eq_self_of_mem_idempotents he)).2,
    by rintro rfl; exact elem_mul_elem_same u u u⟩

/-- An element of `PolycyclicMonoid α` is idempotent if and only if it is `0` or of the form
`elem u u` for some word `u : FreeMonoid α`. -/
theorem mem_idempotents_iff_eq_zero_or_exists_elem_self {α : Type u} {a : PolycyclicMonoid α} :
    a ∈ InverseSemigroup.idempotents (PolycyclicMonoid α) ↔
      a = 0 ∨ ∃ u : FreeMonoid α, a = elem u u := by
  cases a with
  | zero => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ zero_mul 0⟩
  | elem u v =>
    rw [InverseSemigroup.mem_idempotents_iff_isIdempotentElem, isIdempotentElem_elem_iff]
    refine ⟨fun h ↦ Or.inr ⟨u, congrArg (elem u) h.symm⟩, fun h ↦ h.elim
      (fun h0 ↦ False.elim (elem_ne_zero u v h0)) fun ⟨_, hw⟩ ↦ ?_⟩
    rcases elem_inj.mp hw with ⟨rfl, rfl⟩; rfl

/-- The idempotent set $E(\mathcal{P}_\alpha)$ equals $\{0\} \cup \{u^* u \mid u \in
\mathrm{FreeMonoid}\,\alpha\}$. -/
theorem idempotents_eq (α : Type u) :
    InverseSemigroup.idempotents (PolycyclicMonoid α) =
      {0} ∪ Set.range (fun u : FreeMonoid α ↦ elem u u) := by
  ext a
  rw [mem_idempotents_iff_eq_zero_or_exists_elem_self, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_range]
  exact or_congr_right (exists_congr fun _ ↦ eq_comm)

/-- On nonzero idempotents of `PolycyclicMonoid α`, `NaturalLE (elem u u) (elem w w)` holds if and
only if `w` is a suffix of `u` ($u = p w$ for some $p \in \mathrm{FreeMonoid}\,\alpha$). -/
@[grind =] theorem naturalLE_elem_self_iff {α : Type u} {u w : FreeMonoid α} :
    InverseSemigroup.NaturalLE (elem u u : PolycyclicMonoid α) (elem w w) ↔
      ∃ p : FreeMonoid α, u = p * w := by
  rw [InverseSemigroup.naturalLE_def, star_elem, mul_assoc, elem_mul_elem_same]
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ by rw [hp, elem_mul_elem_of_mul_left]⟩
  rcases elem_mul_elem_eq_elem_cases h.symm with ⟨_, -, rfl, -⟩ | ⟨q, hu, -, -⟩
  · exact ⟨1, (one_mul u).symm⟩
  · exact ⟨q, hu⟩

end IdempotentsAndOrder

section FiniteMulFibers
variable {α : Type u}

private lemma subset_range_fin_right_mul_fiber {u_b v_b : FreeMonoid α}
    {c : PolycyclicMonoid α} (hc : c ≠ 0) :
    ∃ f : Fin (u_b.toList.length + 1) → PolycyclicMonoid α,
      {y : PolycyclicMonoid α | y * elem u_b v_b = c} ⊆ Set.range f := by
  cases c with
  | zero => exact False.elim (hc rfl)
  | elem u_c v_c =>
    by_cases hv : v_b = v_c
    · subst hv
      refine ⟨fun i ↦ elem (FreeMonoid.ofList (u_c.toList.drop i))
        (FreeMonoid.ofList (u_b.toList.drop i)), fun y hy ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hy
      cases y with
      | zero => rw [zero_eq, zero_mul] at hy; exact False.elim (elem_ne_zero u_c v_b hy.symm)
      | elem r s =>
        have hq : ∃ q : FreeMonoid α, u_b = q * s ∧ u_c = q * r := by
          rcases elem_mul_elem_eq_elem_cases hy with ⟨p, hs, huc, hvb⟩ | ⟨q, hub, huc, -⟩
          · have hp1 : p = 1 := mul_right_cancel (by rw [← hvb, one_mul])
            rw [hp1, one_mul] at hs
            exact ⟨1, by rw [hs, one_mul], by rw [huc, one_mul]⟩
          · exact ⟨q, hub, huc⟩
        rcases hq with ⟨q, hub, huc⟩
        have hl_b : q.toList ++ s.toList = u_b.toList := by
          simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hub.symm
        have hl_c : q.toList ++ r.toList = u_c.toList := by
          simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList huc.symm
        refine ⟨⟨q.toList.length, by rw [← hl_b, List.length_append]; omega⟩, ?_⟩
        simp only [← hl_b, ← hl_c, List.drop_left, FreeMonoid.ofList_toList]
    · by_cases hne : ∃ y : PolycyclicMonoid α, y * elem u_b v_b = elem u_c v_c
      · obtain ⟨y₀, hy₀⟩ := hne
        refine ⟨fun _ ↦ y₀, fun y hy ↦ ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩⟩
        rw [Set.mem_ofPred_eq] at hy
        cases y₀ with
        | zero => rw [zero_eq, zero_mul] at hy₀; exact False.elim (elem_ne_zero u_c v_c hy₀.symm)
        | elem r₀ s₀ =>
          cases y with
          | zero => rw [zero_eq, zero_mul] at hy; exact False.elim (elem_ne_zero u_c v_c hy.symm)
          | elem r s =>
            rcases elem_mul_elem_eq_elem_cases hy₀ with ⟨p₀, hs₀, hr₀, hp₀⟩ | ⟨_, -, -, hvc⟩
            · rcases elem_mul_elem_eq_elem_cases hy with ⟨p, hs, hr, hp⟩ | ⟨_, -, -, hvc⟩
              · have hpp : p₀ = p := mul_right_cancel (hp₀.symm.trans hp)
                rw [← hr₀, hr, hs₀, hs, hpp]
              · exact False.elim (hv hvc.symm)
            · exact False.elim (hv hvc.symm)
      · exact ⟨fun _ ↦ 0, fun y hy ↦ False.elim (hne ⟨y, hy⟩)⟩

private lemma finite_and_ncard_of_subset_range_fin {β : Type*} {n : ℕ} {S : Set β}
    {f : Fin n → β} (hS : S ⊆ Set.range f) : S.Finite ∧ S.ncard ≤ n := by
  have hfin : (Set.range f).Finite := Set.finite_range f
  refine ⟨hfin.subset hS, (Set.ncard_le_ncard hS hfin).trans ?_⟩
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans
    (by simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, le_refl])

private lemma finite_and_ncard_right_mul_fiber {u_b v_b : FreeMonoid α}
    {c : PolycyclicMonoid α} (hc : c ≠ 0) :
    {y : PolycyclicMonoid α | y * elem u_b v_b = c}.Finite ∧
      {y : PolycyclicMonoid α | y * elem u_b v_b = c}.ncard ≤ u_b.toList.length + 1 := by
  obtain ⟨f, hf⟩ := subset_range_fin_right_mul_fiber hc
  exact finite_and_ncard_of_subset_range_fin hf

private lemma finite_and_ncard_left_mul_fiber {u_a v_a : FreeMonoid α}
    {y : PolycyclicMonoid α} (hy : y ≠ 0) :
    {x : PolycyclicMonoid α | elem u_a v_a * x = y}.Finite ∧
      {x : PolycyclicMonoid α | elem u_a v_a * x = y}.ncard ≤ v_a.toList.length + 1 := by
  have hsy : star y ≠ 0 := InverseMonoidWithZero.star_eq_zero.not.mpr hy
  obtain ⟨g, hg⟩ := subset_range_fin_right_mul_fiber (u_b := v_a) (v_b := u_a) hsy
  refine finite_and_ncard_of_subset_range_fin (f := fun i ↦ star (g i)) fun x hx ↦ ?_
  have hsx : star x ∈ {z : PolycyclicMonoid α | z * elem v_a u_a = star y} := by
    simpa only [Set.mem_ofPred_eq, star_mul, star_elem] using congrArg star hx
  obtain ⟨i, hi⟩ := hg hsx
  exact ⟨i, show star (g i) = x by rw [hi, star_star]⟩

private lemma mul_eq_fiber_elem_eq_biUnion (u_a v_a u_b v_b : FreeMonoid α)
    (c : PolycyclicMonoid α) :
    {x : PolycyclicMonoid α | elem u_a v_a * x * elem u_b v_b = c} =
      ⋃ y ∈ {y : PolycyclicMonoid α | y * elem u_b v_b = c},
        {x : PolycyclicMonoid α | elem u_a v_a * x = y} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  exact ⟨fun h ↦ ⟨elem u_a v_a * x, h, rfl⟩, fun ⟨_, hy, hx⟩ ↦ hx ▸ hy⟩

/-- When `a = 0` or `b = 0` and `c ≠ 0`, the two-sided equation fiber `{x | a * x * b = c}` in
`PolycyclicMonoid α` is empty. -/
theorem mul_eq_fiber_eq_empty_of_eq_zero {a b c : PolycyclicMonoid α}
    (hab : a = 0 ∨ b = 0) (hc : c ≠ 0) :
    {x : PolycyclicMonoid α | a * x * b = c} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ hc <| by
    rcases hab with rfl | rfl
    · rw [← hx, zero_mul, zero_mul]
    · rw [← hx, mul_zero]

private lemma ncard_biUnion_finset_le {ι β : Type*} (t : Finset ι) (s : ι → Set β) :
    (⋃ i ∈ t, s i).ncard ≤ ∑ i ∈ t, (s i).ncard := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.ncard_empty,
      Finset.sum_empty, le_refl]
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- For any words `u_a, v_a, u_b, v_b : FreeMonoid α` and nonzero `c : PolycyclicMonoid α`, the
two-sided equation fiber `{x | elem u_a v_a * x * elem u_b v_b = c}` has cardinality at most
`(|v_a| + 1) * (|u_b| + 1)`. -/
theorem ncard_mul_eq_fiber_elem_le {u_a v_a u_b v_b : FreeMonoid α}
    {c : PolycyclicMonoid α} (hc : c ≠ 0) :
    {x : PolycyclicMonoid α | elem u_a v_a * x * elem u_b v_b = c}.ncard ≤
      (v_a.toList.length + 1) * (u_b.toList.length + 1) := by
  rw [mul_eq_fiber_elem_eq_biUnion]
  obtain ⟨hFR_fin, hFR_card⟩ := finite_and_ncard_right_mul_fiber (u_b := u_b) (v_b := v_b) hc
  have hbi : (⋃ y ∈ {y : PolycyclicMonoid α | y * elem u_b v_b = c},
      {x : PolycyclicMonoid α | elem u_a v_a * x = y}) =
      ⋃ y ∈ hFR_fin.toFinset, {x : PolycyclicMonoid α | elem u_a v_a * x = y} := by
    simp only [Set.Finite.mem_toFinset]
  rw [hbi]
  calc (⋃ y ∈ hFR_fin.toFinset, {x : PolycyclicMonoid α | elem u_a v_a * x = y}).ncard
      ≤ ∑ y ∈ hFR_fin.toFinset, {x : PolycyclicMonoid α | elem u_a v_a * x = y}.ncard :=
        ncard_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ hFR_fin.toFinset, (v_a.toList.length + 1) := Finset.sum_le_sum fun y hy ↦ by
        have hy0 : y ≠ 0 := fun h0 ↦ hc (by
          have hmem := hFR_fin.mem_toFinset.mp hy
          rw [Set.mem_ofPred_eq, h0, zero_mul] at hmem; exact hmem.symm)
        exact (finite_and_ncard_left_mul_fiber hy0).2
    _ = hFR_fin.toFinset.card * (v_a.toList.length + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = {y : PolycyclicMonoid α | y * elem u_b v_b = c}.ncard * (v_a.toList.length + 1) := by
        rw [Set.ncard_eq_toFinset_card _ hFR_fin]
    _ ≤ (u_b.toList.length + 1) * (v_a.toList.length + 1) := Nat.mul_le_mul_right _ hFR_card
    _ = (v_a.toList.length + 1) * (u_b.toList.length + 1) := Nat.mul_comm _ _

/-- For any nonzero elements `a, b, c : PolycyclicMonoid α`, the solution set
`{x | a * x * b = c}` is finite. -/
theorem finite_mul_eq_fiber {a b c : PolycyclicMonoid α}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {x : PolycyclicMonoid α | a * x * b = c}.Finite := by
  cases a with
  | zero => exact False.elim (ha rfl)
  | elem u_a v_a =>
    cases b with
    | zero => exact False.elim (hb rfl)
    | elem u_b v_b =>
      rw [mul_eq_fiber_elem_eq_biUnion]
      refine (finite_and_ncard_right_mul_fiber hc).1.biUnion fun y hy ↦ ?_
      have hy0 : y ≠ 0 :=
        fun h0 ↦ hc (by rw [Set.mem_ofPred_eq, h0, zero_mul] at hy; exact hy.symm)
      exact (finite_and_ncard_left_mul_fiber hy0).1

/-- For any elements `a, b, c : PolycyclicMonoid α` with `c ≠ 0`, the solution set
`{x | a * x * b = c}` is finite. -/
theorem finite_mul_eq_fiber_of_ne_zero {a b c : PolycyclicMonoid α}
    (hc : c ≠ 0) : {x : PolycyclicMonoid α | a * x * b = c}.Finite := by
  by_cases hab : a = 0 ∨ b = 0
  · rw [mul_eq_fiber_eq_empty_of_eq_zero hab hc]; exact Set.finite_empty
  · push Not at hab; exact finite_mul_eq_fiber hab.1 hab.2 hc

end FiniteMulFibers
end PolycyclicMonoid

/-- The canonical $\kappa$-polycyclic monoid $\mathcal{P}_\kappa$ for a cardinal $\kappa$. -/
abbrev CardinalPolycyclicMonoid (κ : Cardinal.{u}) : Type u := PolycyclicMonoid κ.out

/-- For every cardinal $\kappa \ge 2$, `PolycyclicMonoid.genSet κ.out` is a polycyclic generating
set of `CardinalPolycyclicMonoid κ`. -/
theorem isPolycyclicGeneratingSet_cardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    IsPolycyclicGeneratingSet (PolycyclicMonoid.genSet κ.out) := by
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp (by rwa [Cardinal.mk_out] : 2 ≤ Cardinal.mk κ.out)
  have : Nontrivial κ.out := ⟨⟨a, b, hab⟩⟩
  exact PolycyclicMonoid.isPolycyclicGeneratingSet_genSet

/-- For every cardinal $\kappa \ge 2$, `CardinalPolycyclicMonoid κ` is a polycyclic monoid. -/
theorem isPolycyclicMonoid_cardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    IsPolycyclicMonoid (CardinalPolycyclicMonoid κ) :=
  ⟨⟨PolycyclicMonoid.genSet κ.out, isPolycyclicGeneratingSet_cardinalPolycyclicMonoid hκ⟩⟩

/-- `CardinalPolycyclicMonoid κ` is a polycyclic monoid if and only if $2 \le \kappa$. -/
theorem isPolycyclicMonoid_cardinalPolycyclicMonoid_iff {κ : Cardinal.{u}} :
    IsPolycyclicMonoid (CardinalPolycyclicMonoid κ) ↔ 2 ≤ κ := by
  rw [PolycyclicMonoid.isPolycyclicMonoid_iff_nontrivial, nontrivial_iff, ← Cardinal.two_le_iff,
    Cardinal.mk_out]

end Semigroup

end PaperLib
