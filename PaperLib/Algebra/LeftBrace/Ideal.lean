module

public import PaperLib.Algebra.LeftBrace.Basic
public import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Left Ideals, Two-Sided Ideals, Quotient Left Braces, the Socle, and Torsion Left Ideals

This module develops the ideal and quotient theory of left braces (`LeftBrace`). We formalize left
ideals (`LeftBrace.IsLeftIdeal`) and their mutually inverse correspondence with $\lambda$-invariant
additive subgroups (`LeftBrace.IsLeftIdeal.toAddSubgroup`, `LeftBrace.toSubgroupOfLambdaInvariant`),
two-sided ideals (`LeftBrace.IsIdeal`) and Rump's star-product characterization via
$\lambda_u(a) - a \in I$, simple left braces (`LeftBrace.IsSimple`), coincidence of multiplicative
and additive cosets and quotient left braces (`LeftBrace.instLeftBraceQuotient`,
`LeftBrace.Quotient.mk`), the socle ideal (`LeftBrace.socle`), additive $n$-torsion left ideals for
$n \in \mathbb{Z}$ (`LeftBrace.torsionLeftIdeal`) built on `AddSubgroup.torsionBy` and
`AddEquiv.torsionByCongr`, and concrete separation witnesses on `ZMod4LeftBrace` and
`TrivialLeftBrace (ZMod 2)`.

## Main declarations

- `LeftBrace.IsLeftIdeal`, `LeftBrace.IsLeftIdealSet`, `LeftBrace.IsLeftIdeal.toAddSubgroup`,
  `LeftBrace.toSubgroupOfLambdaInvariant`: left ideals and the bijection with $\lambda$-invariant
  additive subgroups.
- `LeftBrace.IsIdeal`, `LeftBrace.IsLeftIdeal.normal_iff_lambda_sub_mem`,
  `LeftBrace.IsLeftIdeal.isIdeal_iff_lambda_sub_mem`,
  `LeftBrace.isIdeal_toSubgroupOfLambdaInvariant_iff`: two-sided ideals and the star-product
  characterization.
- `LeftBrace.IsSimple`: simple left braces.
- `LeftBrace.leftRel_eq_addLeftRel`, `LeftBrace.instLeftBraceQuotient`, `LeftBrace.Quotient.mk`:
  coset coincidence and quotient left braces modulo normal left ideals.
- `LeftBrace.socleSet`, `LeftBrace.socle`, `LeftBrace.lambda_eq_conj_of_mem_socle`,
  `LeftBrace.instIsIdealSocle`, `LeftBrace.isTrivial_iff_socle_eq_top`: the socle ideal and
  triviality criterion.
- `LeftBrace.addEquiv_mem_torsionBy`, `LeftBrace.lambda_mem_torsionBy`,
  `LeftBrace.torsionLeftIdeal`, `LeftBrace.instIsLeftIdealTorsion`: additive $n$-torsion left
  ideals for $n \in \mathbb{Z}$.
- `ZMod4LeftBrace.socle_eq_torsionLeftIdeal_two`, `ZMod4LeftBrace.nontrivial_quotient_socle`,
  `LeftBrace.isSimple_trivialLeftBrace_zmod2`, `LeftBrace.not_isSimple_zmod4LeftBrace`,
  `LeftBrace.exists_nontrivial_isLeftIdeal`, `LeftBrace.exists_nontrivial_not_isLeftIdeal`,
  `LeftBrace.exists_nontrivial_isIdeal`, `LeftBrace.exists_nontrivial_not_isIdeal`,
  `LeftBrace.exists_nontrivial_isSimple`, `LeftBrace.exists_nontrivial_not_isSimple`: concrete
  structural results and nontrivial separation witnesses.

## References

* Nishant, Manoj K. Yadav, *Cohomology, Extensions and Automorphisms of Skew Braces*,
  arXiv:2102.12235 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section LeftIdealsAndIdeals

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- A multiplicative subgroup $I$ (`Subgroup` $A$) of a left brace $A$ is a **left ideal** if
$\lambda_a(x) \in I$ for every $a \in A$ and $x \in I$. -/
class IsLeftIdeal (I : Subgroup A) : Prop where
  /-- Closure of `I` under `LeftBrace.lambda a` for every `a : A`. -/
  lambda_mem : ∀ a : A, ∀ {x : A}, x ∈ I → lambda a x ∈ I

/-- A subgroup $I$ (`Subgroup` $A$) of a left brace $A$ is an **ideal** if it is both a left ideal
of $A$ and a normal subgroup of the multiplicative group $(A, \cdot)$. -/
class IsIdeal (I : Subgroup A) : Prop extends IsLeftIdeal I, I.Normal

/-- Construct `LeftBrace.IsIdeal` from `LeftBrace.IsLeftIdeal` and `Subgroup.Normal`. -/
theorem IsIdeal.of_normal (I : Subgroup A) [IsLeftIdeal I] [I.Normal] : IsIdeal I := ⟨⟩

/-- Characterization of `LeftBrace.IsLeftIdeal` via pointwise closure under `LeftBrace.lambda`. -/
@[grind =]
theorem isLeftIdeal_iff {I : Subgroup A} :
    IsLeftIdeal I ↔ ∀ a : A, ∀ x ∈ I, lambda a x ∈ I :=
  ⟨fun h a _ hx ↦ h.lambda_mem a hx, fun h ↦ ⟨fun a {_} hx ↦ h a _ hx⟩⟩

/-- Characterization of `LeftBrace.IsIdeal` as the conjunction of `LeftBrace.IsLeftIdeal` and
`Subgroup.Normal`. -/
@[grind =]
theorem isIdeal_iff {I : Subgroup A} : IsIdeal I ↔ IsLeftIdeal I ∧ I.Normal :=
  ⟨fun h ↦ ⟨h.toIsLeftIdeal, h.toNormal⟩, fun ⟨hL, hN⟩ ↦ @IsIdeal.of_normal A _ I hL hN⟩

/-- Set-level predicate that $s \subseteq A$ is the carrier of a left ideal of $A$, i.e., $s$ is
the carrier of a multiplicative subgroup of $(A, \cdot)$ and is closed under $\lambda_a$ for every
$a \in A$. -/
def IsLeftIdealSet (s : Set A) : Prop :=
  (∃ H : Subgroup A, (H : Set A) = s) ∧ ∀ a : A, ∀ x ∈ s, lambda a x ∈ s

/-- Definitional equality for `LeftBrace.IsLeftIdealSet`. -/
theorem isLeftIdealSet_def (s : Set A) :
    IsLeftIdealSet s = ((∃ H : Subgroup A, (H : Set A) = s) ∧ ∀ a : A, ∀ x ∈ s, lambda a x ∈ s) :=
  rfl

/-- Unfolding characterization of `LeftBrace.IsLeftIdealSet`. -/
@[simp, grind =]
theorem isLeftIdealSet_iff {s : Set A} :
    IsLeftIdealSet s ↔ (∃ H : Subgroup A, (H : Set A) = s) ∧ ∀ a : A, ∀ x ∈ s, lambda a x ∈ s :=
  Iff.rfl

/-- Every left ideal $I$ (`Subgroup` $A$) has underlying carrier satisfying
`LeftBrace.IsLeftIdealSet`. -/
theorem IsLeftIdeal.isLeftIdealSet (I : Subgroup A) [IsLeftIdeal I] :
    IsLeftIdealSet (I : Set A) :=
  ⟨⟨I, rfl⟩, fun a _ hx ↦ IsLeftIdeal.lambda_mem a hx⟩

/-- The carrier set of a subgroup $I$ (`Subgroup` $A$) satisfies `LeftBrace.IsLeftIdealSet` if and
only if $I$ satisfies `LeftBrace.IsLeftIdeal`. -/
theorem isLeftIdealSet_coe_iff {I : Subgroup A} :
    IsLeftIdealSet (I : Set A) ↔ IsLeftIdeal I :=
  ⟨fun h ↦ isLeftIdeal_iff.mpr h.2, fun hI ↦ @IsLeftIdeal.isLeftIdealSet A _ I hI⟩

/-- Every left ideal $I$ (`Subgroup` $A$) of a left brace $A$ is also an additive subgroup of
$(A, +)$ with the same underlying carrier. -/
def IsLeftIdeal.toAddSubgroup (I : Subgroup A) [IsLeftIdeal I] : AddSubgroup A where
  carrier := I
  zero_mem' := by
    rw [← one_eq_zero]
    exact I.one_mem
  add_mem' {x y} hx hy := by
    rw [add_eq_mul_lambda_inv]
    exact I.mul_mem hx (IsLeftIdeal.lambda_mem x⁻¹ hy)
  neg_mem' {x} hx := by
    rw [neg_eq_lambda_inv_self]
    exact IsLeftIdeal.lambda_mem x (I.inv_mem hx)

/-- Definitional equality for `LeftBrace.IsLeftIdeal.toAddSubgroup`. -/
theorem IsLeftIdeal.toAddSubgroup_def (I : Subgroup A) [IsLeftIdeal I] :
    IsLeftIdeal.toAddSubgroup I =
      { carrier := I
        zero_mem' := by
          rw [← one_eq_zero]
          exact I.one_mem
        add_mem' := fun {x y} hx hy ↦ by
          rw [add_eq_mul_lambda_inv]
          exact I.mul_mem hx (IsLeftIdeal.lambda_mem x⁻¹ hy)
        neg_mem' := fun {x} hx ↦ by
          rw [neg_eq_lambda_inv_self]
          exact IsLeftIdeal.lambda_mem x (I.inv_mem hx) } :=
  rfl

/-- Membership in `LeftBrace.IsLeftIdeal.toAddSubgroup` $I$ is equivalent to membership in $I$. -/
@[simp, grind =]
theorem mem_toAddSubgroup_iff (I : Subgroup A) [IsLeftIdeal I] {x : A} :
    x ∈ IsLeftIdeal.toAddSubgroup I ↔ x ∈ I := Iff.rfl

/-- The carrier set of `LeftBrace.IsLeftIdeal.toAddSubgroup` $I$ equals the carrier set of $I$. -/
@[simp, grind =]
theorem coe_toAddSubgroup (I : Subgroup A) [IsLeftIdeal I] :
    (IsLeftIdeal.toAddSubgroup I : Set A) = (I : Set A) := rfl

/-- Every left ideal $I$ (`Subgroup` $A$) contains the additive identity $0$. -/
theorem IsLeftIdeal.zero_mem (I : Subgroup A) [IsLeftIdeal I] : (0 : A) ∈ I :=
  (IsLeftIdeal.toAddSubgroup I).zero_mem

/-- Every left ideal $I$ (`Subgroup` $A$) is closed under addition. -/
theorem IsLeftIdeal.add_mem {I : Subgroup A} [IsLeftIdeal I] {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  (IsLeftIdeal.toAddSubgroup I).add_mem hx hy

/-- Every left ideal $I$ (`Subgroup` $A$) is closed under additive negation. -/
theorem IsLeftIdeal.neg_mem {I : Subgroup A} [IsLeftIdeal I] {x : A} (hx : x ∈ I) : -x ∈ I :=
  (IsLeftIdeal.toAddSubgroup I).neg_mem hx

/-- Every left ideal $I$ (`Subgroup` $A$) is closed under subtraction. -/
theorem IsLeftIdeal.sub_mem {I : Subgroup A} [IsLeftIdeal I] {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x - y ∈ I :=
  (IsLeftIdeal.toAddSubgroup I).sub_mem hx hy

/-- Any $\lambda$-invariant additive subgroup $J$ (`AddSubgroup` $A$) of a left brace $A$ is also
a multiplicative subgroup of $(A, \cdot)$ with the same underlying carrier. -/
def toSubgroupOfLambdaInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) : Subgroup A where
  carrier := J
  one_mem' := by
    rw [one_eq_zero]
    exact J.zero_mem
  mul_mem' {x y} hx hy := by
    rw [mul_eq_add_lambda]
    exact J.add_mem hx (hJ x y hy)
  inv_mem' {x} hx := by
    rw [inv_eq_neg_lambda_inv]
    exact J.neg_mem (hJ x⁻¹ x hx)

/-- Definitional equality for `LeftBrace.toSubgroupOfLambdaInvariant`. -/
theorem toSubgroupOfLambdaInvariant_def (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) :
    toSubgroupOfLambdaInvariant J hJ =
      { carrier := J
        one_mem' := by
          rw [one_eq_zero]
          exact J.zero_mem
        mul_mem' := fun {x y} hx hy ↦ by
          rw [mul_eq_add_lambda]
          exact J.add_mem hx (hJ x y hy)
        inv_mem' := fun {x} hx ↦ by
          rw [inv_eq_neg_lambda_inv]
          exact J.neg_mem (hJ x⁻¹ x hx) } :=
  rfl

/-- Membership in `LeftBrace.toSubgroupOfLambdaInvariant` is equivalent to membership in $J$. -/
@[simp, grind =]
theorem mem_toSubgroupOfLambdaInvariant_iff (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) {x : A} :
    x ∈ toSubgroupOfLambdaInvariant J hJ ↔ x ∈ J := Iff.rfl

/-- The carrier set of `LeftBrace.toSubgroupOfLambdaInvariant` equals the carrier set of $J$. -/
@[simp, grind =]
theorem coe_toSubgroupOfLambdaInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) :
    (toSubgroupOfLambdaInvariant J hJ : Set A) = (J : Set A) := rfl

/-- For any $\lambda$-invariant additive subgroup $J$ (`AddSubgroup` $A$),
`LeftBrace.toSubgroupOfLambdaInvariant` $J$ $hJ$ is a left ideal of $A$. -/
instance instIsLeftIdealToSubgroupOfLambdaInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) :
    IsLeftIdeal (toSubgroupOfLambdaInvariant J hJ) where
  lambda_mem a {_} hx := hJ a _ hx

/-- Converting $J$ to a left ideal and back to an additive subgroup recovers $J$. -/
@[simp, grind =]
theorem toAddSubgroup_toSubgroupOfLambdaInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) :
    IsLeftIdeal.toAddSubgroup (toSubgroupOfLambdaInvariant J hJ) = J := by
  ext x
  rfl

/-- Converting a left ideal $I$ to an additive subgroup and back recovers $I$. -/
@[simp, grind =]
theorem toSubgroupOfLambdaInvariant_toAddSubgroup (I : Subgroup A) [IsLeftIdeal I]
    (hJ : ∀ a : A, ∀ x ∈ IsLeftIdeal.toAddSubgroup I, lambda a x ∈ IsLeftIdeal.toAddSubgroup I) :
    toSubgroupOfLambdaInvariant (IsLeftIdeal.toAddSubgroup I) hJ = I := by
  ext x
  rfl

/-- In any left brace $A$, multiplicative conjugation satisfies
$a \cdot u \cdot a^{-1} = \lambda_a(u + (\lambda_u(a^{-1}) - a^{-1}))$ for all $a, u \in A$. -/
theorem conj_eq_lambda_add_sub (a u : A) :
    a * u * a⁻¹ = lambda a (u + (lambda u a⁻¹ - a⁻¹)) := by
  have h1 : u + (lambda u a⁻¹ - a⁻¹) = u * a⁻¹ - a⁻¹ := by
    rw [← add_sub_assoc, ← mul_eq_add_lambda]
  rw [h1, map_sub, lambda_apply_inv_self, lambda_apply, mul_assoc]
  abel

/-- In any left brace $A$,
$\lambda_u(a^{-1}) - a^{-1} = \lambda_{a^{-1}}(a \cdot u \cdot a^{-1}) - u$ for all
$a, u \in A$. -/
theorem lambda_sub_inv_eq_lambda_inv_conj_sub (a u : A) :
    lambda u a⁻¹ - a⁻¹ = lambda a⁻¹ (a * u * a⁻¹) - u := by
  rw [conj_eq_lambda_add_sub a u, lambda_inv_self_apply]
  abel

/-- **Star-product characterization of ideals**: a left ideal $I$ (`Subgroup` $A$) is normal in
$(A, \cdot)$ if and only if $\lambda_u(a) - a \in I$ for all $u \in I$ and $a \in A$. -/
theorem IsLeftIdeal.normal_iff_lambda_sub_mem (I : Subgroup A) [IsLeftIdeal I] :
    I.Normal ↔ ∀ u ∈ I, ∀ a : A, lambda u a - a ∈ I := by
  constructor
  · intro hN u hu a
    have hconj : a⁻¹ * u * a⁻¹⁻¹ ∈ I := hN.conj_mem u hu a⁻¹
    have hsub : lambda a⁻¹⁻¹ (a⁻¹ * u * a⁻¹⁻¹) - u ∈ I :=
      IsLeftIdeal.sub_mem (IsLeftIdeal.lambda_mem a⁻¹⁻¹ hconj) hu
    rw [← lambda_sub_inv_eq_lambda_inv_conj_sub a⁻¹ u, inv_inv] at hsub
    exact hsub
  · intro h
    refine ⟨fun u hu a ↦ ?_⟩
    rw [conj_eq_lambda_add_sub a u]
    exact IsLeftIdeal.lambda_mem a (IsLeftIdeal.add_mem hu (h u hu a⁻¹))

/-- A left ideal $I$ (`Subgroup` $A$) of a left brace $A$ is an ideal of $A$ if and only if
$\lambda_u(a) - a \in I$ for all $u \in I$ and $a \in A$. -/
theorem IsLeftIdeal.isIdeal_iff_lambda_sub_mem (I : Subgroup A) [hI : IsLeftIdeal I] :
    IsIdeal I ↔ ∀ u ∈ I, ∀ a : A, lambda u a - a ∈ I := by
  rw [isIdeal_iff, and_iff_right hI, IsLeftIdeal.normal_iff_lambda_sub_mem I]

/-- A $\lambda$-invariant additive subgroup $J$ (`AddSubgroup` $A$) of a left brace $A$ determines
an ideal `LeftBrace.toSubgroupOfLambdaInvariant` $J$ $hJ$ of $A$ if and only if
$\lambda_u(a) - a \in J$ for all $u \in J$ and $a \in A$. -/
theorem isIdeal_toSubgroupOfLambdaInvariant_iff (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) :
    IsIdeal (toSubgroupOfLambdaInvariant J hJ) ↔ ∀ u ∈ J, ∀ a : A, lambda u a - a ∈ J := by
  simpa only [mem_toSubgroupOfLambdaInvariant_iff] using
    IsLeftIdeal.isIdeal_iff_lambda_sub_mem (toSubgroupOfLambdaInvariant J hJ)

/-- A $\lambda$-invariant additive subgroup $J$ (`AddSubgroup` $A$) satisfying
$\lambda_u(a) - a \in J$ for all $u \in J$ and $a \in A$ defines an ideal of $A$. -/
theorem isIdeal_toSubgroupOfLambdaInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambda a x ∈ J) (hstar : ∀ u ∈ J, ∀ a : A, lambda u a - a ∈ J) :
    IsIdeal (toSubgroupOfLambdaInvariant J hJ) :=
  (isIdeal_toSubgroupOfLambdaInvariant_iff J hJ).mpr hstar

/-- The trivial subgroup $\bot$ is a left ideal of $A$. -/
instance instIsLeftIdealBot : IsLeftIdeal (⊥ : Subgroup A) where
  lambda_mem a {_} hx := by
    rw [Subgroup.mem_bot] at hx ⊢
    rw [hx, one_eq_zero, map_zero]

/-- The trivial subgroup $\bot$ is an ideal of $A$. -/
instance instIsIdealBot : IsIdeal (⊥ : Subgroup A) where

/-- The whole subgroup $\top$ is a left ideal of $A$. -/
instance instIsLeftIdealTop : IsLeftIdeal (⊤ : Subgroup A) where
  lambda_mem _ {_} _ := Subgroup.mem_top _

/-- The whole subgroup $\top$ is an ideal of $A$. -/
instance instIsIdealTop : IsIdeal (⊤ : Subgroup A) where

variable (A) in
/-- A left brace $A$ is **simple** if $A$ is nontrivial and its only ideals are $\bot$ and $\top$.
-/
def IsSimple : Prop := Nontrivial A ∧ ∀ I : Subgroup A, IsIdeal I → I = ⊥ ∨ I = ⊤

variable (A) in
/-- Definitional equality for `LeftBrace.IsSimple`. -/
theorem isSimple_def : IsSimple A = (Nontrivial A ∧ ∀ I : Subgroup A, IsIdeal I → I = ⊥ ∨ I = ⊤) :=
  rfl

/-- Unfolding characterization of `LeftBrace.IsSimple`. -/
@[simp, grind =]
theorem isSimple_iff :
    IsSimple A ↔ Nontrivial A ∧ ∀ I : Subgroup A, IsIdeal I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

end LeftBrace

end LeftIdealsAndIdeals

section QuotientLeftBraces

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- For a left ideal $I$ (`Subgroup` $A$) and $a, b \in A$,
$a^{-1} \cdot b \in I \iff -a + b \in I$. -/
theorem inv_mul_mem_iff_neg_add_mem (I : Subgroup A) [IsLeftIdeal I] {a b : A} :
    a⁻¹ * b ∈ I ↔ -a + b ∈ I := by
  constructor
  · intro h
    have h1 : lambda a (a⁻¹ * b) ∈ I := IsLeftIdeal.lambda_mem a h
    rw [inv_mul_eq_lambda_inv_neg_add, apply_lambda_inv_self] at h1
    exact h1
  · intro h
    rw [inv_mul_eq_lambda_inv_neg_add]
    exact IsLeftIdeal.lambda_mem a⁻¹ h

/-- For a left ideal $I$ (`Subgroup` $A$) and $a, b \in A$,
$-a + b \in I \iff a - b \in I$. -/
theorem neg_add_mem_iff_sub_mem (I : Subgroup A) [IsLeftIdeal I] {a b : A} :
    -a + b ∈ I ↔ a - b ∈ I := by
  constructor
  · intro h
    have hneg := IsLeftIdeal.neg_mem h
    have heq : -(-a + b) = a - b := by abel
    rwa [heq] at hneg
  · intro h
    have hneg := IsLeftIdeal.neg_mem h
    have heq : -(a - b) = -a + b := by abel
    rwa [heq] at hneg

/-- For a left ideal $I$ (`Subgroup` $A$), the multiplicative left coset relation
`QuotientGroup.leftRel` $I$ and the additive coset relation `QuotientAddGroup.leftRel`
(`IsLeftIdeal.toAddSubgroup` $I$) coincide pointwise. -/
theorem leftRel_iff_addLeftRel (I : Subgroup A) [IsLeftIdeal I] {a b : A} :
    QuotientGroup.leftRel I a b ↔ QuotientAddGroup.leftRel (IsLeftIdeal.toAddSubgroup I) a b := by
  rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, mem_toAddSubgroup_iff,
    inv_mul_mem_iff_neg_add_mem I]

/-- For a left ideal $I$ (`Subgroup` $A$), `QuotientGroup.leftRel` $I$ and
`QuotientAddGroup.leftRel` (`IsLeftIdeal.toAddSubgroup` $I$) are equal as setoids on $A$. -/
theorem leftRel_eq_addLeftRel (I : Subgroup A) [IsLeftIdeal I] :
    QuotientGroup.leftRel I = QuotientAddGroup.leftRel (IsLeftIdeal.toAddSubgroup I) :=
  Setoid.ext fun _ _ ↦ leftRel_iff_addLeftRel I

/-- Two elements $a, b \in A$ are equivalent under `QuotientAddGroup.leftRel`
(`IsLeftIdeal.toAddSubgroup` $I$) if and only if $a^{-1} \cdot b \in I$. -/
theorem addLeftRel_iff_inv_mul_mem (I : Subgroup A) [IsLeftIdeal I] {a b : A} :
    @HasEquiv.Equiv A
        (@instHasEquivOfSetoid A (QuotientAddGroup.leftRel (IsLeftIdeal.toAddSubgroup I))) a b ↔
      a⁻¹ * b ∈ I :=
  QuotientAddGroup.leftRel_apply.trans (inv_mul_mem_iff_neg_add_mem I).symm

/-- Quotient left brace structure on $A / I_{\mathrm{add}}$ for any normal left ideal $I$
(`Subgroup` $A$). Because `IsIdeal` extends `IsLeftIdeal` and `Subgroup.Normal`, every ideal $I$
inherits this quotient left brace structure automatically. -/
instance instLeftBraceQuotient (I : Subgroup A) [IsLeftIdeal I] [hN : I.Normal] :
    LeftBrace (A ⧸ IsLeftIdeal.toAddSubgroup I) where
  one := (1 : A)
  mul := Quotient.map₂ (· * ·) fun a₁ a₂ ha b₁ b₂ hb ↦ by
    rw [addLeftRel_iff_inv_mul_mem I] at ha hb ⊢
    have heq : (a₁ * b₁)⁻¹ * (a₂ * b₂) = b₁⁻¹ * (a₁⁻¹ * a₂) * b₁⁻¹⁻¹ * (b₁⁻¹ * b₂) := by group
    rw [heq]
    exact I.mul_mem (hN.conj_mem _ ha b₁⁻¹) hb
  inv := Quotient.map (·⁻¹) fun a b hab ↦ by
    rw [addLeftRel_iff_inv_mul_mem I] at hab ⊢
    have heq : a⁻¹⁻¹ * b⁻¹ = b * (a⁻¹ * b)⁻¹ * b⁻¹ := by group
    rw [heq]
    exact hN.conj_mem _ (I.inv_mem hab) b
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    congr_arg QuotientAddGroup.mk (mul_assoc a b c)
  one_mul x := Quotient.inductionOn x fun a ↦
    congr_arg QuotientAddGroup.mk (one_mul a)
  mul_one x := Quotient.inductionOn x fun a ↦
    congr_arg QuotientAddGroup.mk (mul_one a)
  inv_mul_cancel x := Quotient.inductionOn x fun a ↦
    congr_arg QuotientAddGroup.mk (inv_mul_cancel a)
  mul_add_add_self x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    congr_arg QuotientAddGroup.mk (mul_add_add_self a b c)

/-- Canonical surjective left brace homomorphism $A \to A / I_{\mathrm{add}}$ onto the quotient
left brace modulo a normal left ideal $I$. -/
def Quotient.mk (I : Subgroup A) [IsLeftIdeal I] [I.Normal] :
    LeftBraceHom A (A ⧸ IsLeftIdeal.toAddSubgroup I) where
  toFun := QuotientAddGroup.mk
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional equality for `LeftBrace.Quotient.mk`. -/
theorem Quotient.mk_def (I : Subgroup A) [IsLeftIdeal I] [I.Normal] :
    Quotient.mk I =
      { toFun := QuotientAddGroup.mk
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `LeftBrace.Quotient.mk`. -/
@[grind =]
theorem Quotient.mk_apply (I : Subgroup A) [IsLeftIdeal I] [I.Normal] (a : A) :
    Quotient.mk I a = (a : A ⧸ IsLeftIdeal.toAddSubgroup I) := rfl

/-- The canonical projection `LeftBrace.Quotient.mk` is surjective. -/
theorem Quotient.mk_surjective (I : Subgroup A) [IsLeftIdeal I] [I.Normal] :
    Function.Surjective (Quotient.mk I) :=
  QuotientAddGroup.mk_surjective

/-- An element $a \in A$ maps to $0$ in $A / I_{\mathrm{add}}$ if and only if $a \in I$. -/
@[simp, grind =]
theorem Quotient.mk_eq_zero_iff (I : Subgroup A) [IsLeftIdeal I] [I.Normal] {a : A} :
    Quotient.mk I a = 0 ↔ a ∈ I := by
  rw [Quotient.mk_apply, QuotientAddGroup.eq_zero_iff, mem_toAddSubgroup_iff]

/-- An element $a \in A$ maps to $1$ in $A / I_{\mathrm{add}}$ if and only if $a \in I$. -/
@[grind =]
theorem Quotient.mk_eq_one_iff (I : Subgroup A) [IsLeftIdeal I] [I.Normal] {a : A} :
    Quotient.mk I a = 1 ↔ a ∈ I := by
  rw [one_eq_zero, Quotient.mk_eq_zero_iff]

/-- Membership in the multiplicative kernel of `LeftBrace.Quotient.mk` is equivalent to membership
in $I$. -/
theorem Quotient.mem_ker_mk_iff (I : Subgroup A) [IsLeftIdeal I] [I.Normal] {a : A} :
    a ∈ (Quotient.mk I).toMonoidHom.ker ↔ a ∈ I := by
  rw [MonoidHom.mem_ker, LeftBraceHom.toMonoidHom_apply, Quotient.mk_eq_one_iff]

/-- The multiplicative kernel of `LeftBrace.Quotient.mk` is $I$. -/
@[simp, grind =]
theorem Quotient.ker_mk (I : Subgroup A) [IsLeftIdeal I] [I.Normal] :
    (Quotient.mk I).toMonoidHom.ker = I := by
  ext a
  exact Quotient.mem_ker_mk_iff I

/-- The additive kernel of `LeftBrace.Quotient.mk` is `LeftBrace.IsLeftIdeal.toAddSubgroup` $I$. -/
@[simp, grind =]
theorem Quotient.addKer_mk (I : Subgroup A) [IsLeftIdeal I] [I.Normal] :
    (Quotient.mk I).toAddMonoidHom.ker = IsLeftIdeal.toAddSubgroup I :=
  QuotientAddGroup.ker_mk' (IsLeftIdeal.toAddSubgroup I)

end LeftBrace

end QuotientLeftBraces

section Socle

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

variable (A) in
/-- The **socle set** of a left brace $A$, defined as
$\{a \in A \mid \forall b \in A,\, a + b = a \cdot b\}$. -/
def socleSet : Set A := {a : A | ∀ b : A, a + b = a * b}

variable (A) in
/-- Definitional equality for `LeftBrace.socleSet`. -/
theorem socleSet_def : socleSet A = {a : A | ∀ b : A, a + b = a * b} := rfl

/-- Membership in `LeftBrace.socleSet` $A$. -/
@[simp, grind =]
theorem mem_socleSet_iff {a : A} : a ∈ socleSet A ↔ ∀ b : A, a + b = a * b := Iff.rfl

/-- An element $a \in A$ lies in `LeftBrace.socleSet` $A$ if and only if $\lambda_a(b) = b$ for
all $b \in A$. -/
theorem mem_socleSet_iff_lambda_apply {a : A} :
    a ∈ socleSet A ↔ ∀ b : A, lambda a b = b := by
  rw [mem_socleSet_iff]
  exact ⟨fun h b ↦ by rw [lambda_apply, ← h b, neg_add_cancel_left],
    fun h b ↦ by rw [mul_eq_add_lambda, h b]⟩

/-- An element $a \in A$ lies in `LeftBrace.socleSet` $A$ if and only if $\lambda_a = 1$ in
`Multiplicative` (`AddAut` $A$). -/
theorem mem_socleSet_iff_lambda_eq_one {a : A} :
    a ∈ socleSet A ↔ lambda a = 1 := by
  rw [mem_socleSet_iff_lambda_apply]
  exact ⟨fun h ↦ DFunLike.ext _ _ h, fun h b ↦ by rw [h]; rfl⟩

variable (A) in
/-- The **socle** of a left brace $A$, defined as the kernel of `LeftBrace.lambda`. -/
def socle : Subgroup A := (lambda : A →* Multiplicative (AddAut A)).ker

variable (A) in
/-- Definitional equality for `LeftBrace.socle`. -/
theorem socle_def : socle A = (lambda : A →* Multiplicative (AddAut A)).ker := rfl

/-- An element $a \in A$ belongs to `LeftBrace.socle` $A$ if and only if $a + b = a \cdot b$ for
all $b \in A$. -/
@[simp, grind =]
theorem mem_socle_iff {a : A} : a ∈ socle A ↔ ∀ b : A, a + b = a * b := by
  rw [socle_def, MonoidHom.mem_ker, ← mem_socleSet_iff_lambda_eq_one, mem_socleSet_iff]

/-- An element $a \in A$ belongs to `LeftBrace.socle` $A$ if and only if $\lambda_a(b) = b$ for
all $b \in A$. -/
theorem mem_socle_iff_lambda_apply {a : A} :
    a ∈ socle A ↔ ∀ b : A, lambda a b = b := by
  rw [mem_socle_iff, ← mem_socleSet_iff, mem_socleSet_iff_lambda_apply]

/-- An element $a \in A$ belongs to `LeftBrace.socle` $A$ if and only if $\lambda_a = 1$. -/
theorem mem_socle_iff_lambda_eq_one {a : A} : a ∈ socle A ↔ lambda a = 1 :=
  MonoidHom.mem_ker

/-- The underlying set of `LeftBrace.socle` $A$ equals `LeftBrace.socleSet` $A$. -/
@[simp, grind =]
theorem coe_socle_eq_socleSet : (socle A : Set A) = socleSet A := by
  ext a
  exact mem_socle_iff

/-- The socle of a left brace $A$ is a normal subgroup of $(A, \cdot)$. -/
instance instNormalSocle : (socle A).Normal :=
  MonoidHom.normal_ker (lambda : A →* Multiplicative (AddAut A))

/-- For any $a \in \mathrm{socle}(A)$ and $b \in A$, $\lambda_b(a) = b \cdot a \cdot b^{-1}$.
-/
theorem lambda_eq_conj_of_mem_socle {a : A} (ha : a ∈ socle A) (b : A) :
    lambda b a = b * a * b⁻¹ := by
  have hab : a + b⁻¹ = a * b⁻¹ := mem_socle_iff.mp ha b⁻¹
  calc
    lambda b a = -b + b * a := lambda_apply b a
    _ = b * a + b * b⁻¹ - b := by
      rw [mul_inv_cancel, one_eq_zero, add_zero]
      abel
    _ = b * (a + b⁻¹) := (mul_add b a b⁻¹).symm
    _ = b * a * b⁻¹ := by rw [hab, mul_assoc]

/-- The socle `LeftBrace.socle` $A$ is a left ideal of $A$. -/
instance instIsLeftIdealSocle : IsLeftIdeal (socle A) where
  lambda_mem b {a} ha := by
    rw [lambda_eq_conj_of_mem_socle ha b]
    exact instNormalSocle.conj_mem a ha b

/-- The socle `LeftBrace.socle` $A$ is an ideal of $A$. -/
instance instIsIdealSocle : IsIdeal (socle A) where

/-- A left brace $A$ is trivial if and only if `LeftBrace.socle` $A = \top$. -/
theorem isTrivial_iff_socle_eq_top : IsTrivial A ↔ socle A = ⊤ := by
  rw [isTrivial_iff_lambda_eq_one, Subgroup.eq_top_iff']
  refine forall_congr' fun a ↦ ?_
  rw [mem_socle_iff_lambda_apply]

end LeftBrace

end Socle

section TorsionLeftIdeals

namespace LeftBrace

/-- Every additive isomorphism $e : G \simeq_+ G$ of an additive commutative group $G$ preserves
the integer $n$-torsion subgroup `AddSubgroup.torsionBy` $G$ $n$. -/
theorem addEquiv_mem_torsionBy {G : Type*} [AddCommGroup G] (e : G ≃+ G) (n : ℤ) {a : G}
    (ha : a ∈ AddSubgroup.torsionBy G n) : e a ∈ AddSubgroup.torsionBy G n :=
  e.torsionByCongr_apply_coe n ⟨a, ha⟩ ▸ (e.torsionByCongr n ⟨a, ha⟩).property

section BraceTorsion

variable {A : Type*} [LeftBrace A]

/-- In any left brace $A$, the additive $n$-torsion subgroup `AddSubgroup.torsionBy` $A$ $n$ is
invariant under `LeftBrace.lambda` $b$ for every $b \in A$ and $n \in \mathbb{Z}$. -/
theorem lambda_mem_torsionBy (b : A) (n : ℤ) {a : A} (ha : a ∈ AddSubgroup.torsionBy A n) :
    lambda b a ∈ AddSubgroup.torsionBy A n :=
  addEquiv_mem_torsionBy (lambdaAddEquiv b) n ha

variable (A) in
/-- The additive $n$-torsion left ideal $\{a \in A \mid n \cdot a = 0\}$ of a left brace $A$ for
$n \in \mathbb{Z}$, viewed as a multiplicative subgroup of $(A, \cdot)$. -/
def torsionLeftIdeal (n : ℤ) : Subgroup A :=
  toSubgroupOfLambdaInvariant (AddSubgroup.torsionBy A n) (fun b _ ha ↦ lambda_mem_torsionBy b n ha)

variable (A) in
/-- Definitional equality for `LeftBrace.torsionLeftIdeal`. -/
theorem torsionLeftIdeal_def (n : ℤ) :
    torsionLeftIdeal A n =
      toSubgroupOfLambdaInvariant (AddSubgroup.torsionBy A n)
        (fun b _ ha ↦ lambda_mem_torsionBy b n ha) :=
  rfl

/-- Membership in `LeftBrace.torsionLeftIdeal` $A$ $n$ is equivalent to $n \cdot a = 0$ for
$n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem mem_torsionLeftIdeal_iff {n : ℤ} {a : A} :
    a ∈ torsionLeftIdeal A n ↔ n • a = 0 :=
  Submodule.mem_torsionBy_iff n a

/-- Membership in `LeftBrace.torsionLeftIdeal` $A$ $(n : \mathbb{Z})$ for $n \in \mathbb{N}$ is
equivalent to $n \cdot a = 0$. -/
@[simp high, grind =]
theorem mem_torsionLeftIdeal_natCast_iff {n : ℕ} {a : A} :
    a ∈ torsionLeftIdeal A (n : ℤ) ↔ n • a = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

/-- The carrier set of `LeftBrace.torsionLeftIdeal` $A$ $n$ equals the carrier set of
`AddSubgroup.torsionBy` $A$ $n$. -/
@[simp, grind =]
theorem coe_torsionLeftIdeal (n : ℤ) :
    (torsionLeftIdeal A n : Set A) = (AddSubgroup.torsionBy A n : Set A) :=
  rfl

/-- For every integer $n \in \mathbb{Z}$, `LeftBrace.torsionLeftIdeal` $A$ $n$ is a left ideal of
$A$. -/
instance instIsLeftIdealTorsion (n : ℤ) : IsLeftIdeal (torsionLeftIdeal A n) :=
  instIsLeftIdealToSubgroupOfLambdaInvariant (AddSubgroup.torsionBy A n) _

end BraceTorsion

end LeftBrace

end TorsionLeftIdeals

section NonVacuityWitnesses

namespace LeftBrace

/-- Non-tautology witness for `LeftBrace.IsLeftIdeal`: the multiplicative subgroup of
`ZMod4LeftBrace` generated by `ZMod4LeftBrace.mk` $1$ is not a left ideal. -/
theorem not_isLeftIdeal_zpowers_mk1_zmod4 :
    ¬ IsLeftIdeal (Subgroup.zpowers (ZMod4LeftBrace.mk 1)) := by
  intro h
  have hlam : lambda (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1) ∈
      Subgroup.zpowers (ZMod4LeftBrace.mk 1) :=
    h.lambda_mem (ZMod4LeftBrace.mk 1) (Subgroup.mem_zpowers _)
  rcases Subgroup.mem_zpowers_iff.mp hlam with ⟨k, hk⟩
  have hsq : ZMod4LeftBrace.mk 1 ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    decide
  have hpow : ∀ m : ℤ, (ZMod4LeftBrace.mk 1 ^ m).val = 0 ∨ (ZMod4LeftBrace.mk 1 ^ m).val = 1 := by
    intro m
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left
      rw [← two_mul, zpow_mul, hsq, one_zpow]
      rfl
    · right
      rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul]
  have hval : (lambda (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)).val = 3 := by
    rw [ZMod4LeftBrace.lambda_mk1_mk1]
  rcases hpow k with hk0 | hk1
  · have h03 : (0 : ZMod 4) = 3 := by rw [← hk0, hk, hval]
    revert h03
    decide
  · have h13 : (1 : ZMod 4) = 3 := by rw [← hk1, hk, hval]
    revert h13
    decide

/-- Non-tautology witness for `LeftBrace.IsLeftIdealSet`: the carrier of the multiplicative
subgroup of `ZMod4LeftBrace` generated by `ZMod4LeftBrace.mk` $1$ is not a left ideal subset. -/
theorem not_isLeftIdealSet_zpowers_mk1_zmod4 :
    ¬ IsLeftIdealSet (Subgroup.zpowers (ZMod4LeftBrace.mk 1) : Set ZMod4LeftBrace) := by
  rw [isLeftIdealSet_coe_iff]
  exact not_isLeftIdeal_zpowers_mk1_zmod4

/-- Non-tautology witness for `LeftBrace.IsIdeal`: the multiplicative subgroup of `ZMod4LeftBrace`
generated by `ZMod4LeftBrace.mk` $1$ is not an ideal. -/
theorem not_isIdeal_zpowers_mk1_zmod4 :
    ¬ IsIdeal (Subgroup.zpowers (ZMod4LeftBrace.mk 1)) :=
  fun h ↦ not_isLeftIdeal_zpowers_mk1_zmod4 h.toIsLeftIdeal

/-- Positive non-vacuity witness for `LeftBrace.IsIdeal`: the $2$-torsion subgroup of
`ZMod4LeftBrace` is a proper nontrivial ideal. -/
theorem isIdeal_torsionLeftIdeal_two_zmod4 :
    IsIdeal (torsionLeftIdeal ZMod4LeftBrace 2) := by
  rw [IsLeftIdeal.isIdeal_iff_lambda_sub_mem]
  intro u hu a
  rw [mem_torsionLeftIdeal_iff] at hu ⊢
  revert a u hu
  decide

/-- Positive non-vacuity witness for `LeftBrace.IsLeftIdealSet`: the carrier of the $2$-torsion
subgroup of `ZMod4LeftBrace` is a proper nontrivial left ideal subset. -/
theorem isLeftIdealSet_torsionLeftIdeal_two_zmod4 :
    IsLeftIdealSet (torsionLeftIdeal ZMod4LeftBrace 2 : Set ZMod4LeftBrace) :=
  IsLeftIdeal.isLeftIdealSet (torsionLeftIdeal ZMod4LeftBrace 2)

/-- The $2$-torsion ideal of `ZMod4LeftBrace` is nontrivial ($\ne \bot$). -/
theorem torsionLeftIdeal_two_zmod4_ne_bot :
    torsionLeftIdeal ZMod4LeftBrace 2 ≠ ⊥ := by
  intro hbot
  have h2_mem : ZMod4LeftBrace.mk 2 ∈ torsionLeftIdeal ZMod4LeftBrace 2 := by
    rw [mem_torsionLeftIdeal_iff]
    decide
  rw [hbot, Subgroup.mem_bot] at h2_mem
  revert h2_mem
  decide

/-- The $2$-torsion ideal of `ZMod4LeftBrace` is proper ($\ne \top$). -/
theorem torsionLeftIdeal_two_zmod4_ne_top :
    torsionLeftIdeal ZMod4LeftBrace 2 ≠ ⊤ := by
  intro htop
  have h1_mem : ZMod4LeftBrace.mk 1 ∈ torsionLeftIdeal ZMod4LeftBrace 2 :=
    htop ▸ Subgroup.mem_top _
  rw [mem_torsionLeftIdeal_iff] at h1_mem
  revert h1_mem
  decide

end LeftBrace

namespace ZMod4LeftBrace

/-- The socle of `ZMod4LeftBrace` coincides with its $2$-torsion ideal $\{0, 2\}$. -/
theorem socle_eq_torsionLeftIdeal_two :
    LeftBrace.socle ZMod4LeftBrace = LeftBrace.torsionLeftIdeal ZMod4LeftBrace 2 := by
  ext a
  rw [LeftBrace.mem_socle_iff_lambda_apply, LeftBrace.mem_torsionLeftIdeal_iff]
  constructor
  · intro h
    have h1 := h (mk 1)
    revert a h1
    decide
  · intro h b
    revert b a h
    decide

/-- The quotient left brace of `ZMod4LeftBrace` modulo its socle is nontrivial. -/
theorem nontrivial_quotient_socle :
    Nontrivial
      (ZMod4LeftBrace ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle ZMod4LeftBrace)) := by
  refine ⟨⟨LeftBrace.Quotient.mk (LeftBrace.socle ZMod4LeftBrace) (mk 0),
    LeftBrace.Quotient.mk (LeftBrace.socle ZMod4LeftBrace) (mk 1), fun h ↦ ?_⟩⟩
  have h0 : LeftBrace.Quotient.mk (LeftBrace.socle ZMod4LeftBrace) (mk 0) = 0 := rfl
  rw [h0] at h
  have hmem : mk 1 ∈ LeftBrace.socle ZMod4LeftBrace :=
    (LeftBrace.Quotient.mk_eq_zero_iff (LeftBrace.socle ZMod4LeftBrace)).mp h.symm
  rw [socle_eq_torsionLeftIdeal_two, LeftBrace.mem_torsionLeftIdeal_iff] at hmem
  revert hmem
  decide

end ZMod4LeftBrace

namespace LeftBrace

/-- Non-vacuity witness for `LeftBrace.IsSimple`: `TrivialLeftBrace` (`ZMod` $2$) is a simple left
brace. -/
theorem isSimple_trivialLeftBrace_zmod2 : IsSimple (TrivialLeftBrace (ZMod 2)) := by
  refine ⟨inferInstance, fun I _ ↦ ?_⟩
  have hcases : ∀ x : TrivialLeftBrace (ZMod 2), x = 1 ∨ x = TrivialLeftBrace.ofAdd 1 := by
    rintro ⟨v⟩
    have hv : v = 0 ∨ v = 1 := by
      revert v
      decide
    exact hv.imp (congrArg TrivialLeftBrace.ofAdd) (congrArg TrivialLeftBrace.ofAdd)
  by_cases h1 : TrivialLeftBrace.ofAdd 1 ∈ I
  · right
    rw [Subgroup.eq_top_iff']
    intro x
    rcases hcases x with rfl | rfl
    · exact I.one_mem
    · exact h1
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rcases hcases x with rfl | rfl
    · rfl
    · exact absurd hx h1

/-- Non-tautology witness for `LeftBrace.IsSimple`: `ZMod4LeftBrace` is not a simple left brace
because its $2$-torsion left ideal is a proper nontrivial ideal. -/
theorem not_isSimple_zmod4LeftBrace : ¬ IsSimple ZMod4LeftBrace := by
  intro hS
  rcases hS.2 (torsionLeftIdeal ZMod4LeftBrace 2) isIdeal_torsionLeftIdeal_two_zmod4 with
    hbot | htop
  · exact torsionLeftIdeal_two_zmod4_ne_bot hbot
  · exact torsionLeftIdeal_two_zmod4_ne_top htop

/-- Positive non-vacuity witness: there exists a nontrivial left brace with a proper nontrivial
left ideal. -/
theorem exists_nontrivial_isLeftIdeal :
    ∃ (A : Type) (inst : LeftBrace A) (I : @Subgroup A inst.toGroup),
      Nontrivial A ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ @IsLeftIdeal A inst I :=
  ⟨ZMod4LeftBrace, inferInstance, torsionLeftIdeal ZMod4LeftBrace 2, inferInstance,
    torsionLeftIdeal_two_zmod4_ne_bot, torsionLeftIdeal_two_zmod4_ne_top, inferInstance⟩

/-- Negative separation witness: there exists a nontrivial left brace with a multiplicative
subgroup failing `LeftBrace.IsLeftIdeal`. -/
theorem exists_nontrivial_not_isLeftIdeal :
    ∃ (A : Type) (inst : LeftBrace A) (I : @Subgroup A inst.toGroup),
      Nontrivial A ∧ ¬ @IsLeftIdeal A inst I :=
  ⟨ZMod4LeftBrace, inferInstance, Subgroup.zpowers (ZMod4LeftBrace.mk 1), inferInstance,
    not_isLeftIdeal_zpowers_mk1_zmod4⟩

/-- Positive non-vacuity witness: there exists a nontrivial left brace with a subset satisfying
`LeftBrace.IsLeftIdealSet`. -/
theorem exists_nontrivial_isLeftIdealSet :
    ∃ (A : Type) (inst : LeftBrace A) (s : Set A),
      Nontrivial A ∧ @IsLeftIdealSet A inst s :=
  ⟨ZMod4LeftBrace, inferInstance, (torsionLeftIdeal ZMod4LeftBrace 2 : Set ZMod4LeftBrace),
    inferInstance, isLeftIdealSet_torsionLeftIdeal_two_zmod4⟩

/-- Negative separation witness: there exists a nontrivial left brace with a subset failing
`LeftBrace.IsLeftIdealSet`. -/
theorem exists_nontrivial_not_isLeftIdealSet :
    ∃ (A : Type) (inst : LeftBrace A) (s : Set A),
      Nontrivial A ∧ ¬ @IsLeftIdealSet A inst s :=
  ⟨ZMod4LeftBrace, inferInstance, (Subgroup.zpowers (ZMod4LeftBrace.mk 1) : Set ZMod4LeftBrace),
    inferInstance, not_isLeftIdealSet_zpowers_mk1_zmod4⟩

/-- Positive non-vacuity witness: there exists a nontrivial left brace with a proper nontrivial
ideal. -/
theorem exists_nontrivial_isIdeal :
    ∃ (A : Type) (inst : LeftBrace A) (I : @Subgroup A inst.toGroup),
      Nontrivial A ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ @IsIdeal A inst I :=
  ⟨ZMod4LeftBrace, inferInstance, torsionLeftIdeal ZMod4LeftBrace 2, inferInstance,
    torsionLeftIdeal_two_zmod4_ne_bot, torsionLeftIdeal_two_zmod4_ne_top,
    isIdeal_torsionLeftIdeal_two_zmod4⟩

/-- Negative separation witness: there exists a nontrivial left brace with a multiplicative
subgroup failing `LeftBrace.IsIdeal`. -/
theorem exists_nontrivial_not_isIdeal :
    ∃ (A : Type) (inst : LeftBrace A) (I : @Subgroup A inst.toGroup),
      Nontrivial A ∧ ¬ @IsIdeal A inst I :=
  ⟨ZMod4LeftBrace, inferInstance, Subgroup.zpowers (ZMod4LeftBrace.mk 1), inferInstance,
    not_isIdeal_zpowers_mk1_zmod4⟩

/-- Positive non-vacuity witness: there exists a nontrivial left brace satisfying
`LeftBrace.IsSimple`. -/
theorem exists_nontrivial_isSimple :
    ∃ (A : Type) (inst : LeftBrace A), Nontrivial A ∧ @IsSimple A inst :=
  ⟨TrivialLeftBrace (ZMod 2), inferInstance, inferInstance, isSimple_trivialLeftBrace_zmod2⟩

/-- Negative separation witness: there exists a nontrivial left brace failing
`LeftBrace.IsSimple`. -/
theorem exists_nontrivial_not_isSimple :
    ∃ (A : Type) (inst : LeftBrace A), Nontrivial A ∧ ¬ @IsSimple A inst :=
  ⟨ZMod4LeftBrace, inferInstance, inferInstance, not_isSimple_zmod4LeftBrace⟩

end LeftBrace

end NonVacuityWitnesses
