module

public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.GroupTheory.Factorization.Basic
public import PaperLib.GroupTheory.Finite.PiNilpotent
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Trifactorized Semidirect Product and Hall/Sylow Subbrace Existence for Skew Left Braces

This module develops the associated semidirect product
$G_B = (B, +) \rtimes_\lambda (B, \cdot)$ of a skew left brace $B$, its canonical
trifactorization $G_B = K C = D C = K D$, the group-commutator dictionary translating star
products and additive commutators into commutators in $G_B$, the subbrace correspondence for
subgroups of $G_B$, and the resulting existence theorems for Hall $\pi$-subbraces and Sylow
$p$-subbraces.

## Main declarations

- `SkewLeftBrace.lambdaMulAut`, `SkewLeftBrace.SemidirectGroup`,
  `SkewLeftBrace.SemidirectGroup.inl`, `SkewLeftBrace.SemidirectGroup.inr`,
  `SkewLeftBrace.SemidirectGroup.diagHom`, `SkewLeftBrace.SemidirectGroup.rightHom`:
  the $\lambda$-action homomorphism into `MulAut (Multiplicative A)`, the associated semidirect
  product $G_A = (A, +) \rtimes_\lambda (A, \cdot)$, and its canonical embeddings and projection.
- `SkewLeftBrace.SemidirectGroup.kerSubgroup`, `SkewLeftBrace.SemidirectGroup.compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.diagSubgroup`, `SkewLeftBrace.SemidirectGroup.kerEquiv`,
  `SkewLeftBrace.SemidirectGroup.compEquiv`, `SkewLeftBrace.SemidirectGroup.diagEquiv`,
  `SkewLeftBrace.SemidirectGroup.quotientKerEquiv`,
  `SkewLeftBrace.SemidirectGroup.disjoint_kerSubgroup_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.disjoint_diagSubgroup_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.disjoint_kerSubgroup_diagSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isComplement'_kerSubgroup_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isComplement'_diagSubgroup_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isComplement'_kerSubgroup_diagSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isFactorization_kerSubgroup_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isFactorization_diagSubgroup_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isFactorization_compSubgroup_diagSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isFactorization_kerSubgroup_diagSubgroup`,
  `SkewLeftBrace.SemidirectGroup.natCard_eq`,
  `SkewLeftBrace.SemidirectGroup.natCard_kerSubgroup`,
  `SkewLeftBrace.SemidirectGroup.natCard_compSubgroup`,
  `SkewLeftBrace.SemidirectGroup.natCard_diagSubgroup`: canonical subgroups $K, C, D$, pairwise
  trivial intersections, trifactorization $G_A = K C = D C = C D = K D$, and cardinalities.
- `SkewLeftBrace.SemidirectGroup.commutator_inr_inl`,
  `SkewLeftBrace.SemidirectGroup.commutator_inl_inl`,
  `SkewLeftBrace.SemidirectGroup.commutator_map_inr_map_inl`,
  `SkewLeftBrace.SemidirectGroup.commutator_map_inl_map_inl`,
  `SkewLeftBrace.SemidirectGroup.starSubgroup_map_inl_eq_commutator`,
  `SkewLeftBrace.SemidirectGroup.addCommutator_map_inl_eq_commutator`: the commutator dictionary
  relating star products and additive commutators to group commutators in $G_A$.
- `SkewLeftBrace.SemidirectGroup.subbraceProdSubgroup`,
  `SkewLeftBrace.SemidirectGroup.isSubgroup_prod_iff_exists_subbrace`,
  `SkewLeftBrace.SemidirectGroup.subbraceOfFactorized`,
  `SkewLeftBrace.SemidirectGroup.subbraceOfCardEq`: subbrace correspondence in $G_A$.
- `SkewLeftBrace.SemidirectGroup.isSolvable_of_isSolvable`,
  `SkewLeftBrace.exists_isHallPiSubbrace_of_satisfiesPiSylow`,
  `SkewLeftBrace.exists_isHallPiSubbrace_of_isSolvable`,
  `SkewLeftBrace.exists_isSylowSubbrace`: solvability of $G_A$ and existence of Hall
  $\pi$-subbraces and Sylow $p$-subbraces.
- `SkewLeftBrace.SemidirectGroup.zmod4LeftBrace_trifactorization_witness`,
  `SkewLeftBrace.SemidirectGroup.sym3_sylowSubbrace_witness`: domain-authentic `[Nontrivial]`
  witnesses.

## References

* A. Ballester-Bolinches, P. Pérez-Altarriba, V. Pérez-Calabuig, *On finite trifactorised groups
  and Sylow and Hall theorems for skew braces*, arXiv:2606.24977 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace SkewLeftBrace

open PaperLib.SkewLeftBrace

/-! ### 1. Associated Semidirect Product $G_A = (A, +) \rtimes_\lambda (A, \cdot)$ -/

section SemidirectProductDef

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- The $\lambda$-action homomorphism `(A, ·) →* MulAut (Multiplicative A)` lifting
`SkewLeftBrace.lambda` along `MulAutMultiplicative A`. -/
def lambdaMulAut : A →* MulAut (Multiplicative A) :=
  (MulAutMultiplicative A).symm.toMonoidHom.comp (lambda (A := A))

variable (A) in
/-- Definitional expansion of `SkewLeftBrace.lambdaMulAut`. -/
theorem lambdaMulAut_def :
    lambdaMulAut A = (MulAutMultiplicative A).symm.toMonoidHom.comp (lambda (A := A)) :=
  rfl

@[simp, grind =]
theorem lambdaMulAut_apply (a : A) (x : Multiplicative A) :
    lambdaMulAut A a x = Multiplicative.ofAdd (lambdaFun a x.toAdd) :=
  rfl

@[simp, grind =]
theorem lambdaMulAut_symm_apply (a : A) (x : Multiplicative A) :
    (lambdaMulAut A a).symm x = Multiplicative.ofAdd (lambdaFun a⁻¹ x.toAdd) :=
  rfl

variable (A) in
/-- The **associated semidirect product** $G_A = (A, +) \rtimes_\lambda (A, \cdot)$ of a skew left
brace $A$, realized canonically as `SemidirectProduct (Multiplicative A) A (lambdaMulAut A)`. -/
abbrev SemidirectGroup : Type _ :=
  SemidirectProduct (Multiplicative A) A (lambdaMulAut A)

end SemidirectProductDef

namespace SemidirectGroup

section StructureAndSubgroups

variable {A : Type*} [SkewLeftBrace A]

/-- If $A$ is finite, then the associated semidirect product `SemidirectGroup A` is finite. -/
instance instFinite [Finite A] : Finite (SemidirectGroup A) :=
  Finite.of_equiv (Multiplicative A × A) SemidirectProduct.equivProd.symm

variable (A) in
/-- Canonical embedding `Multiplicative A →* SemidirectGroup A` sending $a \mapsto (a, 1)$. -/
def inl : Multiplicative A →* SemidirectGroup A :=
  SemidirectProduct.inl

variable (A) in
/-- Definitional expansion of `SemidirectGroup.inl`. -/
theorem inl_def : inl A = SemidirectProduct.inl := rfl

@[simp, grind =]
theorem left_inl (a : Multiplicative A) : (inl A a).left = a := rfl

@[simp, grind =]
theorem right_inl (a : Multiplicative A) : (inl A a).right = 1 := rfl

variable (A) in
/-- `SemidirectGroup.inl A` is injective. -/
theorem inl_injective : Function.Injective (inl A) :=
  SemidirectProduct.inl_injective

variable (A) in
/-- Canonical embedding `(A, ·) →* SemidirectGroup A` sending $b \mapsto (1, b)$. -/
def inr : A →* SemidirectGroup A :=
  SemidirectProduct.inr

variable (A) in
/-- Definitional expansion of `SemidirectGroup.inr`. -/
theorem inr_def : inr A = SemidirectProduct.inr := rfl

@[simp, grind =]
theorem left_inr (b : A) : (inr A b).left = 1 := rfl

@[simp, grind =]
theorem right_inr (b : A) : (inr A b).right = b := rfl

variable (A) in
/-- `SemidirectGroup.inr A` is injective. -/
theorem inr_injective : Function.Injective (inr A) :=
  SemidirectProduct.inr_injective

variable (A) in
/-- Canonical diagonal embedding `(A, ·) →* SemidirectGroup A` sending $b \mapsto (b, b)$. -/
def diagHom : A →* SemidirectGroup A where
  toFun b := ⟨Multiplicative.ofAdd b, b⟩
  map_one' := by
    ext
    · exact congrArg Multiplicative.ofAdd (one_eq_zero (A := A))
    · rfl
  map_mul' b₁ b₂ := by
    ext
    · change Multiplicative.ofAdd (b₁ * b₂) =
        Multiplicative.ofAdd b₁ * Multiplicative.ofAdd (lambdaFun b₁ b₂)
      exact congrArg Multiplicative.ofAdd (mul_eq_add_lambdaFun b₁ b₂)
    · rfl

variable (A) in
/-- Definitional expansion of `SemidirectGroup.diagHom`. -/
theorem diagHom_def (b : A) :
    diagHom A b = (⟨Multiplicative.ofAdd b, b⟩ : SemidirectGroup A) :=
  rfl

@[simp, grind =]
theorem left_diagHom (b : A) : (diagHom A b).left = Multiplicative.ofAdd b := rfl

@[simp, grind =]
theorem right_diagHom (b : A) : (diagHom A b).right = b := rfl

variable (A) in
/-- `SemidirectGroup.diagHom A` is injective. -/
theorem diagHom_injective : Function.Injective (diagHom A) :=
  fun _ _ h ↦ congrArg SemidirectProduct.right h

variable (A) in
/-- Canonical projection `SemidirectGroup A →* A` sending $(a, b) \mapsto b$. -/
def rightHom : SemidirectGroup A →* A :=
  SemidirectProduct.rightHom

variable (A) in
/-- Definitional expansion of `SemidirectGroup.rightHom`. -/
theorem rightHom_def : rightHom A = SemidirectProduct.rightHom := rfl

@[simp, grind =]
theorem rightHom_apply (x : SemidirectGroup A) : rightHom A x = x.right := rfl

variable (A) in
/-- `SemidirectGroup.rightHom A` is surjective. -/
theorem rightHom_surjective : Function.Surjective (rightHom A) :=
  SemidirectProduct.rightHom_surjective

variable (A) in
/-- The canonical normal kernel subgroup $K = \{(a, 0) \mid a \in A\} \trianglelefteq G_A$. -/
def kerSubgroup : Subgroup (SemidirectGroup A) :=
  (inl A).range

variable (A) in
/-- Definitional expansion of `SemidirectGroup.kerSubgroup`. -/
theorem kerSubgroup_def : kerSubgroup A = (inl A).range := rfl

variable (A) in
/-- The canonical complement subgroup $C = \{(0, b) \mid b \in A\} \le G_A$. -/
def compSubgroup : Subgroup (SemidirectGroup A) :=
  (inr A).range

variable (A) in
/-- Definitional expansion of `SemidirectGroup.compSubgroup`. -/
theorem compSubgroup_def : compSubgroup A = (inr A).range := rfl

variable (A) in
/-- The canonical diagonal subgroup $D = \{(b, b) \mid b \in A\} \le G_A$. -/
def diagSubgroup : Subgroup (SemidirectGroup A) :=
  (diagHom A).range

variable (A) in
/-- Definitional expansion of `SemidirectGroup.diagSubgroup`. -/
theorem diagSubgroup_def : diagSubgroup A = (diagHom A).range := rfl

variable (A) in
/-- `kerSubgroup A` coincides with `(rightHom A).ker`. -/
theorem kerSubgroup_eq_ker_rightHom : kerSubgroup A = (rightHom A).ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

variable (A) in
/-- `kerSubgroup A` is normal in `SemidirectGroup A`. -/
instance instNormalKerSubgroup : (kerSubgroup A).Normal := by
  rw [kerSubgroup_eq_ker_rightHom]
  infer_instance

@[simp, grind =]
theorem mem_kerSubgroup_iff {x : SemidirectGroup A} : x ∈ kerSubgroup A ↔ x.right = 1 := by
  rw [kerSubgroup_eq_ker_rightHom, MonoidHom.mem_ker, rightHom_apply]

@[simp, grind =]
theorem mem_compSubgroup_iff {x : SemidirectGroup A} : x ∈ compSubgroup A ↔ x.left = 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · intro h
    exact ⟨x.right, SemidirectProduct.ext h.symm rfl⟩

@[simp, grind =]
theorem mem_diagSubgroup_iff {x : SemidirectGroup A} :
    x ∈ diagSubgroup A ↔ x.left = Multiplicative.ofAdd x.right := by
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · intro h
    exact ⟨x.right, SemidirectProduct.ext h.symm rfl⟩

variable (A) in
/-- Canonical group isomorphism `Multiplicative A ≃* kerSubgroup A`. -/
noncomputable def kerEquiv : Multiplicative A ≃* kerSubgroup A :=
  MulEquiv.ofBijective (inl A).rangeRestrict
    ⟨fun _ _ h ↦ inl_injective A (congrArg Subtype.val h), (inl A).rangeRestrict_surjective⟩

variable (A) in
/-- Definitional expansion of `SemidirectGroup.kerEquiv`. -/
theorem kerEquiv_def :
    kerEquiv A =
      MulEquiv.ofBijective (inl A).rangeRestrict
        ⟨fun _ _ h ↦ inl_injective A (congrArg Subtype.val h),
          (inl A).rangeRestrict_surjective⟩ :=
  rfl

@[simp, grind =]
theorem kerEquiv_apply (a : Multiplicative A) :
    (kerEquiv A a : SemidirectGroup A) = inl A a :=
  rfl

variable (A) in
/-- Canonical group isomorphism `A ≃* compSubgroup A`. -/
noncomputable def compEquiv : A ≃* compSubgroup A :=
  MulEquiv.ofBijective (inr A).rangeRestrict
    ⟨fun _ _ h ↦ inr_injective A (congrArg Subtype.val h), (inr A).rangeRestrict_surjective⟩

variable (A) in
/-- Definitional expansion of `SemidirectGroup.compEquiv`. -/
theorem compEquiv_def :
    compEquiv A =
      MulEquiv.ofBijective (inr A).rangeRestrict
        ⟨fun _ _ h ↦ inr_injective A (congrArg Subtype.val h),
          (inr A).rangeRestrict_surjective⟩ :=
  rfl

@[simp, grind =]
theorem compEquiv_apply (b : A) : (compEquiv A b : SemidirectGroup A) = inr A b := rfl

variable (A) in
/-- Canonical group isomorphism `A ≃* diagSubgroup A`. -/
noncomputable def diagEquiv : A ≃* diagSubgroup A :=
  MulEquiv.ofBijective (diagHom A).rangeRestrict
    ⟨fun _ _ h ↦ diagHom_injective A (congrArg Subtype.val h),
      (diagHom A).rangeRestrict_surjective⟩

variable (A) in
/-- Definitional expansion of `SemidirectGroup.diagEquiv`. -/
theorem diagEquiv_def :
    diagEquiv A =
      MulEquiv.ofBijective (diagHom A).rangeRestrict
        ⟨fun _ _ h ↦ diagHom_injective A (congrArg Subtype.val h),
          (diagHom A).rangeRestrict_surjective⟩ :=
  rfl

@[simp, grind =]
theorem diagEquiv_apply (b : A) : (diagEquiv A b : SemidirectGroup A) = diagHom A b := rfl

variable (A) in
/-- Canonical quotient isomorphism `SemidirectGroup A ⧸ kerSubgroup A ≃* A`. -/
noncomputable def quotientKerEquiv : SemidirectGroup A ⧸ kerSubgroup A ≃* A :=
  (QuotientGroup.quotientMulEquivOfEq (kerSubgroup_eq_ker_rightHom A)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (rightHom A) (rightHom_surjective A))

@[grind =]
theorem quotientKerEquiv_mk (x : SemidirectGroup A) :
    quotientKerEquiv A (QuotientGroup.mk' (kerSubgroup A) x) = x.right :=
  rfl

/-! ### 2. Trifactorization $G_A = K C = D C = K D$ and Cardinalities -/

section
variable (A)

/-- Pairwise trivial intersection $K \cap C = \{1\}$. -/
theorem disjoint_kerSubgroup_compSubgroup :
    Disjoint (kerSubgroup A) (compSubgroup A) := by
  rw [Subgroup.disjoint_def]
  intro x hxK hxC
  ext
  · exact mem_compSubgroup_iff.mp hxC
  · exact mem_kerSubgroup_iff.mp hxK

/-- Pairwise trivial intersection $D \cap C = \{1\}$. -/
theorem disjoint_diagSubgroup_compSubgroup :
    Disjoint (diagSubgroup A) (compSubgroup A) := by
  rw [Subgroup.disjoint_def]
  intro x hxD hxC
  have hl : x.left = 1 := mem_compSubgroup_iff.mp hxC
  have hd : x.left = Multiplicative.ofAdd x.right := mem_diagSubgroup_iff.mp hxD
  have hr : x.right = 1 := by
    have h0 : x.right = 0 := Multiplicative.ofAdd.injective (hd.symm.trans hl)
    exact h0.trans (one_eq_zero (A := A)).symm
  exact SemidirectProduct.ext hl hr

/-- Pairwise trivial intersection $K \cap D = \{1\}$. -/
theorem disjoint_kerSubgroup_diagSubgroup :
    Disjoint (kerSubgroup A) (diagSubgroup A) := by
  rw [Subgroup.disjoint_def]
  intro x hxK hxD
  have hr : x.right = 1 := mem_kerSubgroup_iff.mp hxK
  have hd : x.left = Multiplicative.ofAdd x.right := mem_diagSubgroup_iff.mp hxD
  have hl : x.left = 1 := by
    rw [hd, hr, one_eq_zero]
    rfl
  exact SemidirectProduct.ext hl hr

/-- Global factorization $G_A = K C$. -/
theorem isFactorization_kerSubgroup_compSubgroup :
    (kerSubgroup A).IsFactorization (compSubgroup A) := by
  refine Subgroup.isFactorization_iff_exists_mul_eq.mpr fun x ↦ ?_
  refine ⟨inl A x.left, ⟨x.left, rfl⟩, inr A x.right, ⟨x.right, rfl⟩, ?_⟩
  exact SemidirectProduct.inl_left_mul_inr_right x

/-- Global factorization $G_A = D C$. -/
theorem isFactorization_diagSubgroup_compSubgroup :
    (diagSubgroup A).IsFactorization (compSubgroup A) := by
  refine Subgroup.isFactorization_iff_exists_mul_eq.mpr fun x ↦ ?_
  refine ⟨diagHom A x.left.toAdd, ⟨x.left.toAdd, rfl⟩,
    inr A (x.left.toAdd⁻¹ * x.right), ⟨x.left.toAdd⁻¹ * x.right, rfl⟩, ?_⟩
  ext
  · change Multiplicative.ofAdd x.left.toAdd *
      lambdaMulAut A x.left.toAdd 1 = x.left
    rw [map_one, mul_one]
    rfl
  · exact mul_inv_cancel_left x.left.toAdd x.right

/-- Global factorization $G_A = C D$. -/
theorem isFactorization_compSubgroup_diagSubgroup :
    (compSubgroup A).IsFactorization (diagSubgroup A) :=
  (isFactorization_diagSubgroup_compSubgroup A).symm

/-- Global factorization $G_A = K D$. -/
theorem isFactorization_kerSubgroup_diagSubgroup :
    (kerSubgroup A).IsFactorization (diagSubgroup A) := by
  refine Subgroup.isFactorization_iff_exists_mul_eq.mpr fun x ↦ ?_
  refine ⟨inl A (Multiplicative.ofAdd (x.left.toAdd - x.right)),
    ⟨Multiplicative.ofAdd (x.left.toAdd - x.right), rfl⟩,
    diagHom A x.right, ⟨x.right, rfl⟩, ?_⟩
  ext
  · change Multiplicative.ofAdd (x.left.toAdd - x.right) *
      lambdaMulAut A 1 (Multiplicative.ofAdd x.right) = x.left
    rw [map_one, MulAut.one_apply]
    exact congrArg Multiplicative.ofAdd (sub_add_cancel x.left.toAdd x.right)
  · exact one_mul x.right

/-- Exact complementary factorization $G_A = K C$ with $K \cap C = \{1\}$. -/
theorem isComplement'_kerSubgroup_compSubgroup :
    (kerSubgroup A).IsComplement' (compSubgroup A) :=
  Subgroup.isComplement'_iff_isFactorization_and_disjoint.mpr
    ⟨isFactorization_kerSubgroup_compSubgroup A, disjoint_kerSubgroup_compSubgroup A⟩

/-- Exact complementary factorization $G_A = D C$ with $D \cap C = \{1\}$. -/
theorem isComplement'_diagSubgroup_compSubgroup :
    (diagSubgroup A).IsComplement' (compSubgroup A) :=
  Subgroup.isComplement'_iff_isFactorization_and_disjoint.mpr
    ⟨isFactorization_diagSubgroup_compSubgroup A, disjoint_diagSubgroup_compSubgroup A⟩

/-- Exact complementary factorization $G_A = K D$ with $K \cap D = \{1\}$. -/
theorem isComplement'_kerSubgroup_diagSubgroup :
    (kerSubgroup A).IsComplement' (diagSubgroup A) :=
  Subgroup.isComplement'_iff_isFactorization_and_disjoint.mpr
    ⟨isFactorization_kerSubgroup_diagSubgroup A, disjoint_kerSubgroup_diagSubgroup A⟩

/-- Unconditional `Nat.card` formula $|G_A| = |A| \cdot |A|$. -/
@[grind =]
theorem natCard_eq : Nat.card (SemidirectGroup A) = Nat.card A * Nat.card A := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd]

/-- Unconditional `Nat.card` formula $|K| = |A|$. -/
@[grind =]
theorem natCard_kerSubgroup : Nat.card (kerSubgroup A) = Nat.card A := by
  rw [Nat.card_congr (kerEquiv A).symm.toEquiv, Nat.card_congr Multiplicative.toAdd]

/-- Unconditional `Nat.card` formula $|C| = |A|$. -/
@[grind =]
theorem natCard_compSubgroup : Nat.card (compSubgroup A) = Nat.card A :=
  Nat.card_congr (compEquiv A).symm.toEquiv

/-- Unconditional `Nat.card` formula $|D| = |A|$. -/
@[grind =]
theorem natCard_diagSubgroup : Nat.card (diagSubgroup A) = Nat.card A :=
  Nat.card_congr (diagEquiv A).symm.toEquiv

end
end StructureAndSubgroups

/-! ### 3. Commutator Dictionary in $G_A$ -/

section CommutatorDictionary

variable {A : Type*} [SkewLeftBrace A]

/-- Exact commutator identity in $G_A$:
$[\iota_C(x), \iota_K(y)] = \iota_K(x \ast y)$ for all $x, y \in A$. -/
@[simp, grind =]
theorem commutator_inr_inl (x y : A) :
    ⁅inr A x, inl A (Multiplicative.ofAdd y)⁆ = inl A (Multiplicative.ofAdd (star x y)) := by
  rw [commutatorElement_def]
  have h1 : inr A x * inl A (Multiplicative.ofAdd y) * (inr A x)⁻¹ =
      inl A (Multiplicative.ofAdd (lambdaFun x y)) := by
    rw [inl_def, inr_def, ← map_inv, ← SemidirectProduct.inl_aut]
    rfl
  rw [h1, ← map_inv, ← map_mul]
  congr 1
  exact congrArg Multiplicative.ofAdd (sub_eq_add_neg (lambdaFun x y) y).symm

/-- Exact commutator identity in $G_A$:
$[\iota_K(x), \iota_K(y)] = \iota_K([x, y]_+)$ for all $x, y \in A$. -/
@[grind =]
theorem commutator_inl_inl (x y : A) :
    ⁅inl A (Multiplicative.ofAdd x), inl A (Multiplicative.ofAdd y)⁆ =
      inl A ⁅Multiplicative.ofAdd x, Multiplicative.ofAdd y⁆ :=
  (map_commutatorElement (inl A) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)).symm

/-- Setwise star-product commutator dictionary in $G_A$: for any subsets $X, Y \subseteq A$,
$\iota_K(X \ast Y) = [\iota_C(X), \iota_K(Y)]_{G_A}$. -/
theorem starSubgroup_map_inl_eq_commutator (X Y : Set A) :
    (starSubgroup X Y).toSubgroup.map (inl A) =
      Subgroup.closure
        {g : SemidirectGroup A |
          ∃ x ∈ X, ∃ y ∈ Y, ⁅inr A x, inl A (Multiplicative.ofAdd y)⁆ = g} := by
  rw [starSubgroup_def, AddSubgroup.toSubgroup_closure, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_image2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨x, hx, y, hy, ha⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rw [commutator_inr_inl, ha]
    rfl
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨Multiplicative.ofAdd (star x y), ⟨x, hx, y, hy, rfl⟩,
      (commutator_inr_inl x y).symm⟩

/-- Subgroup commutator dictionary in $G_A$ for a multiplicative subgroup $M \le (A, \cdot)$ and
an additive subgroup $L \le (A, +)$:
$\iota_K(M \ast L) = [\iota_C(M), \iota_K(L)]_{G_A}$. -/
theorem commutator_map_inr_map_inl (M : Subgroup A) (L : AddSubgroup A) :
    ⁅M.map (inr A), L.toSubgroup.map (inl A)⁆ =
      (starSubgroup (M : Set A) (L : Set A)).toSubgroup.map (inl A) := by
  rw [Subgroup.commutator_def, starSubgroup_map_inl_eq_commutator]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Subgroup.mem_map, Multiplicative.mem_toSubgroup, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y.toAdd, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨inr A x, ⟨x, hx, rfl⟩, inl A (Multiplicative.ofAdd y),
      ⟨Multiplicative.ofAdd y, hy, rfl⟩, rfl⟩

/-- Setwise additive-commutator dictionary in $G_A$: for any subsets $X, Y \subseteq A$,
$\iota_K([X, Y]_+) = [\iota_K(X), \iota_K(Y)]_{G_A}$. -/
theorem addCommutator_map_inl_eq_commutator (X Y : Set A) :
    (AddSubgroup.closure
      {z : A | ∃ x ∈ X, ∃ y ∈ Y, x + y + -x + -y = z}).toSubgroup.map (inl A) =
      Subgroup.closure
        {g : SemidirectGroup A |
          ∃ x ∈ X, ∃ y ∈ Y,
            ⁅inl A (Multiplicative.ofAdd x), inl A (Multiplicative.ofAdd y)⁆ = g} := by
  rw [AddSubgroup.toSubgroup_closure, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨x, hx, y, hy, ha⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rw [commutator_inl_inl, commutatorElement_def]
    exact congrArg (inl A) (Multiplicative.toAdd.injective ha)
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨Multiplicative.ofAdd (x + y + -x + -y), ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [commutator_inl_inl, commutatorElement_def]
    rfl

/-- Subgroup commutator dictionary in $G_A$ for additive subgroups $L_1, L_2 \le (A, +)$:
$[\iota_K(L_1), \iota_K(L_2)]_{G_A} = \iota_K([L_1, L_2]_+)$. -/
theorem commutator_map_inl_map_inl (L₁ L₂ : AddSubgroup A) :
    ⁅L₁.toSubgroup.map (inl A), L₂.toSubgroup.map (inl A)⁆ =
      ⁅L₁.toSubgroup, L₂.toSubgroup⁆.map (inl A) :=
  (Subgroup.map_commutator L₁.toSubgroup L₂.toSubgroup (inl A)).symm

end CommutatorDictionary

/-! ### 4. Subbrace Correspondence in $G_A$ -/

section SubbraceCorrespondence

variable {A : Type*} [SkewLeftBrace A]

/-- The subgroup $\iota_K(S) \iota_C(S) = \{(s_1, s_2) \mid s_1, s_2 \in S\} \le G_A$ associated
to a subbrace $S$ of $A$. -/
def subbraceProdSubgroup (S : Subbrace A) : Subgroup (SemidirectGroup A) where
  carrier := {x : SemidirectGroup A | x.left.toAdd ∈ S ∧ x.right ∈ S}
  one_mem' := ⟨S.zero_mem', S.toSubgroup.one_mem⟩
  mul_mem' hx hy := ⟨S.add_mem' hx.1 (S.lambdaFun_mem hx.2 hy.1), S.mul_mem' hx.2 hy.2⟩
  inv_mem' hx := ⟨S.lambdaFun_mem (S.inv_mem' hx.2) (S.neg_mem' hx.1), S.inv_mem' hx.2⟩

/-- Definitional expansion of `SemidirectGroup.subbraceProdSubgroup`. -/
theorem subbraceProdSubgroup_def (S : Subbrace A) :
    (subbraceProdSubgroup S : Set (SemidirectGroup A)) =
      {x : SemidirectGroup A | x.left.toAdd ∈ S ∧ x.right ∈ S} :=
  rfl

@[simp, grind =]
theorem mem_subbraceProdSubgroup_iff (S : Subbrace A) {x : SemidirectGroup A} :
    x ∈ subbraceProdSubgroup S ↔ x.left.toAdd ∈ S ∧ x.right ∈ S :=
  Iff.rfl

/-- For a subbrace $S$ of $A$, `subbraceProdSubgroup S` equals $\iota_K(S) \cdot \iota_C(S)$ as
sets. -/
theorem coe_subbraceProdSubgroup (S : Subbrace A) :
    (subbraceProdSubgroup S : Set (SemidirectGroup A)) =
      ((S.toAddSubgroup.toSubgroup.map (inl A) : Subgroup (SemidirectGroup A)) :
        Set (SemidirectGroup A)) *
      ((S.toSubgroup.map (inr A) : Subgroup (SemidirectGroup A)) :
        Set (SemidirectGroup A)) := by
  ext x
  simp only [SetLike.mem_coe, mem_subbraceProdSubgroup_iff, Set.mem_mul, Subgroup.mem_map,
    Multiplicative.mem_toSubgroup, Subbrace.mem_toAddSubgroup, Subbrace.mem_toSubgroup]
  constructor
  · rintro ⟨hx1, hx2⟩
    exact ⟨inl A x.left, ⟨x.left, hx1, rfl⟩, inr A x.right, ⟨x.right, hx2, rfl⟩,
      SemidirectProduct.inl_left_mul_inr_right x⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    simpa [SemidirectProduct.mul_left, SemidirectProduct.mul_right] using And.intro ha hb

/-- **Subbrace-subgroup correspondence (forward/backward)**: for a subset $S \subseteq A$,
$\{(s_1, s_2) \mid s_1, s_2 \in S\}$ is the carrier of a subgroup of $G_A$ if and only if $S$ is
the carrier of a subbrace of $A$. -/
theorem isSubgroup_prod_iff_exists_subbrace (S : Set A) :
    (∃ H : Subgroup (SemidirectGroup A),
        (H : Set (SemidirectGroup A)) =
          {x : SemidirectGroup A | x.left.toAdd ∈ S ∧ x.right ∈ S}) ↔
      ∃ B : Subbrace A, (B : Set A) = S := by
  constructor
  · rintro ⟨H, hH⟩
    have hmem : ∀ x : SemidirectGroup A,
        x ∈ H ↔ x.left.toAdd ∈ S ∧ x.right ∈ S := fun x ↦ by
      rw [← SetLike.mem_coe, hH]; rfl
    have h0 : (0 : A) ∈ S := ((hmem 1).mp H.one_mem).1
    have h1 : (1 : A) ∈ S := ((hmem 1).mp H.one_mem).2
    refine ⟨{
      carrier := S
      zero_mem' := h0
      add_mem' := fun {a b} ha hb ↦ by
        have ha' : inl A (Multiplicative.ofAdd a) ∈ H := (hmem _).mpr ⟨ha, h1⟩
        have hb' : inl A (Multiplicative.ofAdd b) ∈ H := (hmem _).mpr ⟨hb, h1⟩
        have hab : inl A (Multiplicative.ofAdd (a + b)) ∈ H := by
          rw [ofAdd_add, map_mul]
          exact H.mul_mem ha' hb'
        exact ((hmem _).mp hab).1
      neg_mem' := fun {a} ha ↦ by
        have ha' : inl A (Multiplicative.ofAdd a) ∈ H := (hmem _).mpr ⟨ha, h1⟩
        have hneg : inl A (Multiplicative.ofAdd (-a)) ∈ H := by
          rw [ofAdd_neg, map_inv]
          exact H.inv_mem ha'
        exact ((hmem _).mp hneg).1
      mul_mem' := fun {a b} ha hb ↦ by
        have ha' : inr A a ∈ H := (hmem _).mpr ⟨h0, ha⟩
        have hb' : inr A b ∈ H := (hmem _).mpr ⟨h0, hb⟩
        exact ((hmem _).mp (H.mul_mem ha' hb')).2
      inv_mem' := fun {a} ha ↦ by
        have ha' : inr A a ∈ H := (hmem _).mpr ⟨h0, ha⟩
        exact ((hmem _).mp (H.inv_mem ha')).2 }, rfl⟩
  · rintro ⟨B, rfl⟩
    exact ⟨subbraceProdSubgroup B, rfl⟩

/-- **Subbrace extraction from a factorized subgroup of $G_A$**: if $H \le G_A$ satisfies
$\iota_K(a) \in H \iff \iota_C(a) \in H$ for all $a \in A$, then that common subset is a subbrace
$S$ of $A$. -/
def subbraceOfFactorized (H : Subgroup (SemidirectGroup A))
    (hEq : ∀ a : A, inl A (Multiplicative.ofAdd a) ∈ H ↔ inr A a ∈ H) : Subbrace A where
  carrier := {a : A | inr A a ∈ H}
  zero_mem' := by
    change inr A (0 : A) ∈ H
    rw [← one_eq_zero, map_one]
    exact H.one_mem
  add_mem' {a b} ha hb := by
    change inr A (a + b) ∈ H
    rw [← hEq, ofAdd_add, map_mul]
    exact H.mul_mem ((hEq a).mpr ha) ((hEq b).mpr hb)
  neg_mem' {a} ha := by
    change inr A (-a) ∈ H
    rw [← hEq, ofAdd_neg, map_inv]
    exact H.inv_mem ((hEq a).mpr ha)
  mul_mem' {a b} ha hb := by
    change inr A (a * b) ∈ H
    rw [map_mul]
    exact H.mul_mem ha hb
  inv_mem' {a} ha := by
    change inr A a⁻¹ ∈ H
    rw [map_inv]
    exact H.inv_mem ha

@[simp, grind =]
theorem mem_subbraceOfFactorized_iff (H : Subgroup (SemidirectGroup A))
    (hEq : ∀ a : A, inl A (Multiplicative.ofAdd a) ∈ H ↔ inr A a ∈ H) {a : A} :
    a ∈ subbraceOfFactorized H hEq ↔ inr A a ∈ H :=
  Iff.rfl

/-- Under the hypotheses of `subbraceOfFactorized` plus local factorization
$H = (H \cap K)(H \cap C)$, `subbraceProdSubgroup (subbraceOfFactorized H hEq) = H`. -/
theorem subbraceProdSubgroup_subbraceOfFactorized (H : Subgroup (SemidirectGroup A))
    (hFact : (H ⊓ kerSubgroup A).IsLocalFactorization (H ⊓ compSubgroup A) H)
    (hEq : ∀ a : A, inl A (Multiplicative.ofAdd a) ∈ H ↔ inr A a ∈ H) :
    subbraceProdSubgroup (subbraceOfFactorized H hEq) = H := by
  ext x
  rw [mem_subbraceProdSubgroup_iff, mem_subbraceOfFactorized_iff, mem_subbraceOfFactorized_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : inl A x.left ∈ H := (hEq x.left.toAdd).mpr hl
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact H.mul_mem hl' hr
  · intro hx
    obtain ⟨k, ⟨hkH, hkK⟩, c, ⟨hcH, hcC⟩, hkc⟩ := hFact.exists_mul_eq hx
    have hk_eq : k = inl A x.left := by
      ext
      · have h1 := congrArg SemidirectProduct.left hkc
        simp only [SemidirectProduct.mul_left, mem_compSubgroup_iff.mp hcC, map_one, mul_one] at h1
        exact h1
      · exact mem_kerSubgroup_iff.mp hkK
    have hc_eq : c = inr A x.right := by
      ext
      · exact mem_compSubgroup_iff.mp hcC
      · have h2 := congrArg SemidirectProduct.right hkc
        simp only [SemidirectProduct.mul_right, mem_kerSubgroup_iff.mp hkK, one_mul] at h2
        exact h2
    exact ⟨(hEq x.left.toAdd).mp (hk_eq ▸ hkH), hc_eq ▸ hcH⟩

private theorem natCard_mul_le_of_disjoint {G : Type*} [Group G] [Finite G]
    {P Q H : Subgroup G} (hPH : P ≤ H) (hQH : Q ≤ H) (hdisj : Disjoint P Q) :
    Nat.card P * Nat.card Q ≤ Nat.card H := by
  let f : P × Q → H := fun p ↦ ⟨(p.1 : G) * p.2, H.mul_mem (hPH p.1.property) (hQH p.2.property)⟩
  have hfinj : Function.Injective f := fun p₁ p₂ h ↦
    Subgroup.mul_injective_iff_disjoint.mpr hdisj (congrArg Subtype.val h)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hfinj

private theorem surjective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Surjective f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hfcard : Fintype.card α = Fintype.card β := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hfcard⟩ |>.2

private theorem isLocalFactorization_of_disjoint_of_card_eq {G : Type*} [Group G] [Finite G]
    {P Q H : Subgroup G} (hPH : P ≤ H) (hQH : Q ≤ H) (hdisj : Disjoint P Q)
    (hcard : Nat.card P * Nat.card Q = Nat.card H) :
    P.IsLocalFactorization Q H := by
  let f : P × Q → H := fun p ↦ ⟨(p.1 : G) * p.2, H.mul_mem (hPH p.1.property) (hQH p.2.property)⟩
  have hfinj : Function.Injective f := fun p₁ p₂ h ↦
    Subgroup.mul_injective_iff_disjoint.mpr hdisj (congrArg Subtype.val h)
  have hfsurj : Function.Surjective f :=
    surjective_of_injective_of_natCard_eq hfinj (by rw [Nat.card_prod, hcard])
  refine ⟨hPH, hQH, Set.Subset.antisymm (Subgroup.mul_subset hPH hQH) fun x hx ↦ ?_⟩
  obtain ⟨⟨p, q⟩, hpq⟩ := hfsurj ⟨x, hx⟩
  exact ⟨p.val, p.property, q.val, q.property, congrArg Subtype.val hpq⟩

/-- **Finite cardinality criterion for subbrace extraction**: if $A$ is finite and $H \le G_A$
satisfies $|H \cap K| = |H \cap C| = |H \cap D| = m$ and $|H| = m^2$, then $H = (H \cap K)(H \cap
C)$ and the common preimage $S = \iota_C^{-1}(H \cap C) = \iota_K^{-1}(H \cap K) = \iota_D^{-1}(H
\cap D)$ is a subbrace of $A$ of cardinality $m$ with `subbraceProdSubgroup S = H`. -/
theorem subbraceOfCardEq [Finite A] (H : Subgroup (SemidirectGroup A)) {m : ℕ}
    (hK : Nat.card ↥(H ⊓ kerSubgroup A) = m)
    (hC : Nat.card ↥(H ⊓ compSubgroup A) = m)
    (hD : Nat.card ↥(H ⊓ diagSubgroup A) = m)
    (hH : Nat.card H = m * m) :
    ∃ S : Subbrace A, Nat.card S = m ∧ subbraceProdSubgroup S = H := by
  have hdisjKC : Disjoint (H ⊓ kerSubgroup A) (H ⊓ compSubgroup A) :=
    (disjoint_kerSubgroup_compSubgroup A).mono inf_le_right inf_le_right
  have hFact : (H ⊓ kerSubgroup A).IsLocalFactorization (H ⊓ compSubgroup A) H :=
    isLocalFactorization_of_disjoint_of_card_eq inf_le_left inf_le_left hdisjKC (by rw [hK, hC, hH])
  let S_K : Subgroup (Multiplicative A) := H.comap (inl A)
  let S_C : Subgroup A := H.comap (inr A)
  let S_D : Subgroup A := H.comap (diagHom A)
  have hSK_card : Nat.card S_K = m := by
    let e : S_K ≃ ↥(H ⊓ kerSubgroup A) :=
      { toFun := fun a ↦ ⟨inl A a.val, a.property, ⟨a.val, rfl⟩⟩
        invFun := fun x ↦ ⟨x.val.left, by
          have hx : inl A x.val.left = x.val :=
            SemidirectProduct.ext rfl (mem_kerSubgroup_iff.mp x.property.2).symm
          exact hx.symm ▸ x.property.1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext
          (SemidirectProduct.ext rfl (mem_kerSubgroup_iff.mp x.property.2).symm) }
    rw [Nat.card_congr e, hK]
  have hSC_card : Nat.card S_C = m := by
    let e : S_C ≃ ↥(H ⊓ compSubgroup A) :=
      { toFun := fun b ↦ ⟨inr A b.val, b.property, ⟨b.val, rfl⟩⟩
        invFun := fun x ↦ ⟨x.val.right, by
          have hx : inr A x.val.right = x.val :=
            SemidirectProduct.ext (mem_compSubgroup_iff.mp x.property.2).symm rfl
          exact hx.symm ▸ x.property.1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext
          (SemidirectProduct.ext (mem_compSubgroup_iff.mp x.property.2).symm rfl) }
    rw [Nat.card_congr e, hC]
  have hSD_card : Nat.card S_D = m := by
    let e : S_D ≃ ↥(H ⊓ diagSubgroup A) :=
      { toFun := fun b ↦ ⟨diagHom A b.val, b.property, ⟨b.val, rfl⟩⟩
        invFun := fun x ↦ ⟨x.val.right, by
          have hx : diagHom A x.val.right = x.val :=
            SemidirectProduct.ext (mem_diagSubgroup_iff.mp x.property.2).symm rfl
          exact hx.symm ▸ x.property.1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext
          (SemidirectProduct.ext (mem_diagSubgroup_iff.mp x.property.2).symm rfl) }
    rw [Nat.card_congr e, hD]
  have hSD_sub_SK : ∀ b ∈ S_D, Multiplicative.ofAdd b ∈ S_K := by
    intro b hb
    obtain ⟨k, ⟨hkH, hkK⟩, c, ⟨hcH, hcC⟩, hkc⟩ := hFact.exists_mul_eq hb
    have hk_eq : k = inl A (Multiplicative.ofAdd b) := by
      ext
      · have h1 := congrArg SemidirectProduct.left hkc
        simp only [SemidirectProduct.mul_left, mem_compSubgroup_iff.mp hcC, map_one, mul_one,
          left_diagHom] at h1
        exact h1
      · exact mem_kerSubgroup_iff.mp hkK
    change inl A (Multiplicative.ofAdd b) ∈ H
    exact hk_eq ▸ hkH
  have hSD_sub_SC : S_D ≤ S_C := by
    intro b hb
    obtain ⟨k, ⟨hkH, hkK⟩, c, ⟨hcH, hcC⟩, hkc⟩ := hFact.exists_mul_eq hb
    have hc_eq : c = inr A b := by
      ext
      · exact mem_compSubgroup_iff.mp hcC
      · have h2 := congrArg SemidirectProduct.right hkc
        simp only [SemidirectProduct.mul_right, mem_kerSubgroup_iff.mp hkK, one_mul,
          right_diagHom] at h2
        exact h2
    change inr A b ∈ H
    exact hc_eq ▸ hcH
  have hSD_eq_SC : S_D = S_C := Subgroup.eq_of_le_of_card_ge hSD_sub_SC (by rw [hSD_card, hSC_card])
  have hSD_eq_SK : ∀ a : A, Multiplicative.ofAdd a ∈ S_K ↔ a ∈ S_D := by
    let ι : S_D → S_K := fun b ↦ ⟨Multiplicative.ofAdd b.val, hSD_sub_SK b.val b.property⟩
    have hι_inj : Function.Injective ι := fun b₁ b₂ h ↦
      Subtype.ext (Multiplicative.ofAdd.injective (congrArg (fun z : S_K ↦ z.val) h))
    have hι_surj : Function.Surjective ι :=
      surjective_of_injective_of_natCard_eq hι_inj (by rw [hSD_card, hSK_card])
    intro a
    refine ⟨fun ha ↦ ?_, hSD_sub_SK a⟩
    obtain ⟨⟨b, hb⟩, hba⟩ := hι_surj ⟨Multiplicative.ofAdd a, ha⟩
    have heq : b = a := Multiplicative.ofAdd.injective (congrArg (fun z : S_K ↦ z.val) hba)
    exact heq ▸ hb
  have hEq : ∀ a : A, inl A (Multiplicative.ofAdd a) ∈ H ↔ inr A a ∈ H := fun a ↦ by
    change Multiplicative.ofAdd a ∈ S_K ↔ a ∈ S_C
    rw [hSD_eq_SK a, hSD_eq_SC]
  refine ⟨subbraceOfFactorized H hEq, ?_, subbraceProdSubgroup_subbraceOfFactorized H hFact hEq⟩
  exact hSC_card

/-! ### 5. Solvability of $G_A$ and Hall / Sylow Subbrace Existence -/

/-- If both $(A, +)$ (as `Multiplicative A`) and $(A, \cdot)$ are solvable, then the associated
semidirect product $G_A = (A, +) \rtimes_\lambda (A, \cdot)$ is solvable. -/
theorem isSolvable_of_isSolvable [Group.IsSolvable (Multiplicative A)] [Group.IsSolvable A] :
    Group.IsSolvable (SemidirectGroup A) :=
  Group.isSolvable_of_ker_le_range (inl A) (rightHom A) (kerSubgroup_eq_ker_rightHom A).ge

end SubbraceCorrespondence

end SemidirectGroup

section HallAndSylowExistence

variable {A : Type*} [SkewLeftBrace A]

private theorem isHallPiSubgroup_inf_normal_subgroupOf {G : Type*} [Group G] [Finite G]
    {π : Set ℕ} {H N : Subgroup G} [N.Normal] (hH : H.IsHallPiSubgroup π) :
    ((H ⊓ N).subgroupOf N).IsHallPiSubgroup π := by
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  let ι : ↥((H ⊓ N).subgroupOf N) →* H :=
    ⟨⟨fun x ↦ ⟨x.val.val, x.property.1⟩, rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨hH.isPiGroup.of_injective ι (fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : H ↦ z.val) h))),
    fun p hp hpπ hdvd ↦ hH.not_dvd_index hp hpπ ?_⟩
  have hrel : ((H ⊓ N).subgroupOf N).index = H.relIndex (H ⊔ N) := by
    have hfact : N.IsLocalFactorization H (H ⊔ N) :=
      ⟨le_sup_right, le_sup_left, by rw [sup_comm, Subgroup.normal_mul]⟩
    have hidx := hfact.isFactorization_subgroupOf.index_right_eq_relIndex
    have h1 : (N.subgroupOf (H ⊔ N) ⧸
          (N.subgroupOf (H ⊔ N) ⊓ H.subgroupOf (H ⊔ N)).subgroupOf
            (N.subgroupOf (H ⊔ N))) ≃
        (N ⧸ (H ⊓ N).subgroupOf N) :=
      Quotient.congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv
        fun a b ↦ by
          simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
            Subgroup.coe_mul, Subgroup.coe_inv]
          exact and_comm
    change Nat.card (N ⧸ (H ⊓ N).subgroupOf N) = (H.subgroupOf (H ⊔ N)).index
    rw [hidx]
    exact Nat.card_congr h1.symm
  rw [hrel] at hdvd
  exact hdvd.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left)

private theorem natCard_hall_eq_of_natCard_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] {π : Set ℕ} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π)
    (hcard : Nat.card G₁ = Nat.card G₂) :
    Nat.card H₁ = Nat.card H₂ := by
  classical
  rw [h₁.natCard_eq_prod, h₂.natCard_eq_prod, hcard]

private theorem conj_smul_le_of_mem {G : Type*} [Group G] {K L : Subgroup G}
    {g : G} (hg : g ∈ K) (hLK : L ≤ K) :
    MulAut.conj g • L ≤ K := by
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hx
  have h1 : g * (g⁻¹ * x * g) * g⁻¹ ∈ K :=
    K.mul_mem (K.mul_mem hg (hLK hx)) (K.inv_mem hg)
  have h2 : g * (g⁻¹ * x * g) * g⁻¹ = x := by
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  rwa [h2] at h1

/-- **Existence of Hall $\pi$-subbraces under the $\pi$-Sylow property**: if $A$ is a finite skew
left brace such that both $G_A = (A, +) \rtimes_\lambda (A, \cdot)$ and $(A, \cdot)$ satisfy
`Group.SatisfiesPiSylow π`, then $A$ possesses a Hall $\pi$-subbrace. -/
theorem exists_isHallPiSubbrace_of_satisfiesPiSylow [Finite A] (π : Set ℕ)
    (hG : Group.SatisfiesPiSylow π (SemidirectGroup A))
    (hA : Group.SatisfiesPiSylow π A) :
    ∃ S : Subbrace A, S.IsHallPiSubbrace π := by
  obtain ⟨S₀, hS₀⟩ := hA.exists_isHallPiSubgroup
  set m : ℕ := Nat.card S₀
  have hm_pos : 0 < m := Nat.card_pos
  -- Embed Hall π-subgroups of C and D into Hall π-subgroups H₁, H₂ of G_A
  let C₀ : Subgroup (SemidirectGroup A) := S₀.map (SemidirectGroup.inr A)
  let D₀ : Subgroup (SemidirectGroup A) := S₀.map (SemidirectGroup.diagHom A)
  have hC₀_le : C₀ ≤ SemidirectGroup.compSubgroup A := by
    rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have hD₀_le : D₀ ≤ SemidirectGroup.diagSubgroup A := by
    rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have hC₀_pi : IsPiGroup π C₀ := hS₀.isPiGroup.map (SemidirectGroup.inr A)
  have hD₀_pi : IsPiGroup π D₀ := hS₀.isPiGroup.map (SemidirectGroup.diagHom A)
  have hC₀_card : Nat.card C₀ = m :=
    Nat.card_congr (Equiv.ofBijective
      (fun s : S₀ ↦ (⟨SemidirectGroup.inr A s.val, ⟨s.val, s.property, rfl⟩⟩ : C₀))
      ⟨fun _ _ h ↦ Subtype.ext (SemidirectGroup.inr_injective A (congrArg Subtype.val h)),
        fun ⟨_, s, hs, hEq⟩ ↦ ⟨⟨s, hs⟩, Subtype.ext hEq⟩⟩).symm
  have hD₀_card : Nat.card D₀ = m :=
    Nat.card_congr (Equiv.ofBijective
      (fun s : S₀ ↦ (⟨SemidirectGroup.diagHom A s.val, ⟨s.val, s.property, rfl⟩⟩ : D₀))
      ⟨fun _ _ h ↦ Subtype.ext (SemidirectGroup.diagHom_injective A (congrArg Subtype.val h)),
        fun ⟨_, s, hs, hEq⟩ ↦ ⟨⟨s, hs⟩, Subtype.ext hEq⟩⟩).symm
  obtain ⟨H₁, hH₁, hC₀H₁⟩ := hG.exists_le_isHallPiSubgroup hC₀_pi
  obtain ⟨H₂, hH₂, hD₀H₂⟩ := hG.exists_le_isHallPiSubgroup hD₀_pi
  obtain ⟨g, hg⟩ := hG.exists_conj_eq hH₂ hH₁
  -- Factor g = c * d using G_A = C D and form H = c⁻¹ H₁ c = d H₂ d⁻¹
  obtain ⟨c, hcC, d, hdD, hcd⟩ :=
    (SemidirectGroup.isFactorization_compSubgroup_diagSubgroup A).exists_mul_eq g
  let H : Subgroup (SemidirectGroup A) := MulAut.conj c⁻¹ • H₁
  have hH_hall : H.IsHallPiSubgroup π := hH₁.conj_smul c⁻¹
  have hH_eq_d : H = MulAut.conj d • H₂ := by
    change MulAut.conj c⁻¹ • H₁ = MulAut.conj d • H₂
    rw [← hg, ← hcd, map_mul, mul_smul, ← mul_smul,
      ← map_mul, inv_mul_cancel, map_one, one_smul]
  -- Compute |H ∩ K| = m and |H| = m * m using K ◁ G_A and G_A / K ≃* A
  have hHK_hall : ((H ⊓ SemidirectGroup.kerSubgroup A).subgroupOf
      (SemidirectGroup.kerSubgroup A)).IsHallPiSubgroup π :=
    isHallPiSubgroup_inf_normal_subgroupOf hH_hall
  have hHK_card : Nat.card ↥(H ⊓ SemidirectGroup.kerSubgroup A) = m := by
    have h1 := natCard_hall_eq_of_natCard_eq hHK_hall hS₀ (SemidirectGroup.natCard_kerSubgroup A)
    have h2 : Nat.card ↥((H ⊓ SemidirectGroup.kerSubgroup A).subgroupOf
        (SemidirectGroup.kerSubgroup A)) = Nat.card ↥(H ⊓ SemidirectGroup.kerSubgroup A) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    exact h2.symm.trans h1
  let q := QuotientGroup.mk' (SemidirectGroup.kerSubgroup A)
  have hHq_hall : (H.map q).IsHallPiSubgroup π :=
    hH_hall.map_quotient (SemidirectGroup.kerSubgroup A)
  have hHq_card : Nat.card ↥(H.map q) = m :=
    natCard_hall_eq_of_natCard_eq hHq_hall hS₀
      (Nat.card_congr (SemidirectGroup.quotientKerEquiv A).toEquiv)
  have hH_card : Nat.card H = m * m := by
    let φ : H →* SemidirectGroup A ⧸ SemidirectGroup.kerSubgroup A := q.domRestrict H
    have hker_card : Nat.card φ.ker = m := by
      let e : φ.ker ≃ ↥(H ⊓ SemidirectGroup.kerSubgroup A) :=
        { toFun := fun x ↦ ⟨x.val.val, x.val.property,
            (QuotientGroup.eq_one_iff x.val.val).mp x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩,
              (QuotientGroup.eq_one_iff y.val).mpr y.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, hHK_card]
    have hrange_card : Nat.card φ.range = m := by
      have hrange : φ.range = H.map q := by
        ext y
        simp only [MonoidHom.mem_range, Subgroup.mem_map, φ, MonoidHom.domRestrict_apply]
        exact ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩,
          fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩⟩
      rw [hrange, hHq_card]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange_card, hker_card]
      at hlag
    exact hlag
  -- Lower bounds m ≤ |H ∩ C| and m ≤ |H ∩ D| from conjugates of C₀ and D₀
  have hC_ge : m ≤ Nat.card ↥(H ⊓ SemidirectGroup.compSubgroup A) := by
    have hle : MulAut.conj c⁻¹ • C₀ ≤ H ⊓ SemidirectGroup.compSubgroup A :=
      le_inf (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hC₀H₁)
        (conj_smul_le_of_mem ((SemidirectGroup.compSubgroup A).inv_mem hcC) hC₀_le)
    have hcard_conj : Nat.card ↥(MulAut.conj c⁻¹ • C₀) = m := by
      rw [← hC₀_card]
      exact Nat.card_congr ((MulAut.conj c⁻¹).subgroupMap C₀).symm.toEquiv
    rw [← hcard_conj]
    exact Subgroup.card_le_of_le hle
  have hD_ge : m ≤ Nat.card ↥(H ⊓ SemidirectGroup.diagSubgroup A) := by
    have hle : MulAut.conj d • D₀ ≤ H ⊓ SemidirectGroup.diagSubgroup A := by
      rw [hH_eq_d]
      exact le_inf (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hD₀H₂)
        (conj_smul_le_of_mem hdD hD₀_le)
    have hcard_conj : Nat.card ↥(MulAut.conj d • D₀) = m := by
      rw [← hD₀_card]
      exact Nat.card_congr ((MulAut.conj d).subgroupMap D₀).symm.toEquiv
    rw [← hcard_conj]
    exact Subgroup.card_le_of_le hle
  -- Upper bound |H ∩ D| * |H ∩ C| ≤ |H| = m * m forces |H ∩ D| = m and |H ∩ C| = m
  have hDC_le :
      Nat.card ↥(H ⊓ SemidirectGroup.diagSubgroup A) *
        Nat.card ↥(H ⊓ SemidirectGroup.compSubgroup A) ≤ m * m := by
    rw [← hH_card]
    have hdisjDC :
        Disjoint (H ⊓ SemidirectGroup.diagSubgroup A) (H ⊓ SemidirectGroup.compSubgroup A) :=
      (SemidirectGroup.disjoint_diagSubgroup_compSubgroup A).mono inf_le_right inf_le_right
    exact SemidirectGroup.natCard_mul_le_of_disjoint inf_le_left inf_le_left hdisjDC
  have hD_card : Nat.card ↥(H ⊓ SemidirectGroup.diagSubgroup A) = m := by
    have hle : Nat.card ↥(H ⊓ SemidirectGroup.diagSubgroup A) * m ≤ m * m :=
      le_trans (Nat.mul_le_mul_left _ hC_ge) hDC_le
    exact le_antisymm (Nat.le_of_mul_le_mul_right hle hm_pos) hD_ge
  have hC_card : Nat.card ↥(H ⊓ SemidirectGroup.compSubgroup A) = m := by
    have hle : m * Nat.card ↥(H ⊓ SemidirectGroup.compSubgroup A) ≤ m * m :=
      le_trans (Nat.mul_le_mul_right _ hD_ge) hDC_le
    exact le_antisymm (Nat.le_of_mul_le_mul_left hle hm_pos) hC_ge
  -- Extract the subbrace S of order m and verify S.IsHallPiSubbrace π
  obtain ⟨S, hS_card, _⟩ := SemidirectGroup.subbraceOfCardEq H hHK_card hC_card hD_card hH_card
  refine ⟨S, (Subbrace.isHallPiSubbrace_iff_subgroup_of_finite π S).mpr ?_⟩
  classical
  rw [Subgroup.isHallPiSubgroup_iff_factorization]
  have hS_toSub : Nat.card S.toSubgroup = Nat.card S₀ := hS_card
  intro p hp
  rw [hS_toSub]
  exact (Subgroup.isHallPiSubgroup_iff_factorization.mp hS₀) p hp

/-- **Existence of Hall $\pi$-subbraces for finite solvable skew left braces**: if $A$ is a finite
skew left brace whose additive group $(A, +)$ (`Multiplicative A`) and multiplicative group
$(A, \cdot)$ are both solvable, then $A$ possesses a Hall $\pi$-subbrace for every set of natural
numbers $\pi$. -/
theorem exists_isHallPiSubbrace_of_isSolvable [Finite A]
    [Group.IsSolvable (Multiplicative A)] [Group.IsSolvable A] (π : Set ℕ) :
    ∃ S : Subbrace A, S.IsHallPiSubbrace π := by
  have : Group.IsSolvable (SemidirectGroup A) := SemidirectGroup.isSolvable_of_isSolvable
  exact exists_isHallPiSubbrace_of_satisfiesPiSylow π
    (Group.IsSolvable.satisfiesPiSylow π) (Group.IsSolvable.satisfiesPiSylow π)

/-- **Existence of Sylow $p$-subbraces**: every finite skew left brace $A$ unconditionally
possesses a Sylow $p$-subbrace for every prime $p$. -/
theorem exists_isSylowSubbrace [Finite A] (p : ℕ) (hp : p.Prime) :
    ∃ S : Subbrace A, S.IsSylowSubbrace p := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_isHallPiSubbrace_of_satisfiesPiSylow {p}
    (Group.satisfiesPiSylow_singleton p) (Group.satisfiesPiSylow_singleton p)

end HallAndSylowExistence

/-! ### 6. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

namespace SemidirectGroup

/-- Concrete nontrivial witness on `ZMod4LeftBrace`: the associated semidirect product has order
$16$, admits the trifactorization $G_A = K C = D C = K D$, and exhibits a nonzero group commutator
$[\iota_C(1), \iota_K(1)] = \iota_K(1 \ast 1) = \iota_K(2) \ne 1$. -/
theorem zmod4LeftBrace_trifactorization_witness :
    Nontrivial ZMod4LeftBrace ∧
      Nat.card (SemidirectGroup ZMod4LeftBrace) = 16 ∧
      (kerSubgroup ZMod4LeftBrace).IsComplement' (compSubgroup ZMod4LeftBrace) ∧
      (diagSubgroup ZMod4LeftBrace).IsComplement' (compSubgroup ZMod4LeftBrace) ∧
      (kerSubgroup ZMod4LeftBrace).IsComplement' (diagSubgroup ZMod4LeftBrace) ∧
      ⁅inr ZMod4LeftBrace (ZMod4LeftBrace.mk 1),
        inl ZMod4LeftBrace (Multiplicative.ofAdd (ZMod4LeftBrace.mk 1))⁆ ≠ 1 := by
  refine ⟨inferInstance, ?_, isComplement'_kerSubgroup_compSubgroup ZMod4LeftBrace,
    isComplement'_diagSubgroup_compSubgroup ZMod4LeftBrace,
    isComplement'_kerSubgroup_diagSubgroup ZMod4LeftBrace, ?_⟩
  · rw [natCard_eq, Nat.card_congr ZMod4LeftBrace.equiv, Nat.card_zmod]
  · rw [commutator_inr_inl]
    intro h
    have hval : (star (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)).val = (0 : ZMod 4) :=
      congrArg (fun g : SemidirectGroup ZMod4LeftBrace ↦ g.left.toAdd.val) h
    have hcalc : (star (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)).val = (2 : ZMod 4) := by
      rw [star_apply, ZMod4LeftBrace.val_sub, ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_neg,
        ZMod4LeftBrace.val_mul]
      decide
    rw [hcalc] at hval
    revert hval
    decide

/-- Concrete nontrivial witness of Sylow $2$- and $3$-subbrace existence on the non-abelian trivial
skew left brace of order $6$ on $\mathrm{Sym}(3)$. -/
theorem sym3_sylowSubbrace_witness :
    Nontrivial (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))) ∧
      (∃ S₂ : Subbrace (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))),
        S₂.IsSylowSubbrace 2) ∧
      (∃ S₃ : Subbrace (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))),
        S₃.IsSylowSubbrace 3) :=
  ⟨inferInstance,
    exists_isSylowSubbrace 2 Nat.prime_two,
    exists_isSylowSubbrace 3 Nat.prime_three⟩

end SemidirectGroup

end Witnesses

end SkewLeftBrace
