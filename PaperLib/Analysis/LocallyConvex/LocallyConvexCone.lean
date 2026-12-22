module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Preordered Cones and Locally Convex Cones

This module develops the foundational theory of preordered cones and locally convex cones over
`ℝ≥0 = [0, ∞)` following Chapter I of Keimel and Roth (*Ordered Cones and Approximation*,
Lecture Notes in Mathematics 1517, Springer, 1992).

## Main declarations

- `ConvexCone.IsPreorderedCone`: compatibility of a preorder on an `ℝ≥0`-module with addition and
  nonnegative scalar multiplication, together with a low-priority instance from
  `[IsOrderedAddMonoid P] [PosSMulMono ℝ≥0 P]`.
- `ConvexCone.natConePreorder`, `ConvexCone.natConePreorder_le_iff`,
  `ConvexCone.isPreorderedCone_natConePreorder`: the natural algebraic preorder
  `a ≤ b ↔ ∃ c, a + c = b` and proof that it makes any `ℝ≥0`-module a preordered cone.
- `ConvexCone.IsAbstractZeroNhds`, `ConvexCone.upperConeNhds`, `ConvexCone.lowerConeNhds`,
  `ConvexCone.symmConeNhds`: abstract zero-neighborhood systems and upper, lower, and symmetric
  cone neighborhoods with algebraic and order compatibility API.
- `ConvexCone.IsLowerConeBounded`, `ConvexCone.IsUpperConeBounded`, `ConvexCone.IsConeBounded`:
  lower, upper, and two-sided boundedness with respect to an abstract zero-neighborhood system,
  closed under `0`, `+`, and `ℝ≥0`-scalar multiplication.
- `ConvexCone.FullLocallyConvexCone`, `ConvexCone.LocallyConvexCone`,
  `ConvexCone.FullLocallyConvexCone.toLocallyConvexCone`: full locally convex cones (every element
  lower bounded) and locally convex subcones.
- `ConvexCone.coneClosure`, `ConvexCone.IsSeparatedCone`, `ConvexCone.IsSeparatedFullCone`,
  `ConvexCone.IsSeparatedCone.eq_of_forall_mem_symmConeNhds`,
  `ConvexCone.IsSeparatedCone.eq_of_forall_add_eq`: singleton cone closures, separatedness, the
  Keimel–Roth separation lemma, and additive absorption cancellation.
- `ConvexCone.ConeTendsto`, `ConvexCone.IsConeCauchyNet`, `ConvexCone.IsSymmConeComplete`,
  `ConvexCone.IsSymmConeNetComplete`, `ConvexCone.ConeTendsto.unique`,
  `ConvexCone.isConeBounded_iff_coneTendsto_smul_zero`: symmetric filter/net/sequence convergence,
  Cauchy nets, sequential and net symmetric completeness, uniqueness of limits in separated cones,
  and the scalar-sequence characterization of bounded elements.
- `ConvexCone.FullLocallyConvexCone.real`, `ConvexCone.FullLocallyConvexCone.ennreal`,
  `ConvexCone.ExtendedRealCone`, `ConvexCone.FullLocallyConvexCone.extendedReal`: canonical
  separated, sequentially symmetrically complete full locally convex cone structures on `ℝ`,
  `ℝ≥0∞`, and `ℝ ∪ {+∞}`.

## References

* Jafar Mohammadpour, Abbas Najati, Iz-iddine EL-Fassi, *Hyers-Ulam Type Stability of the
  Pexiderized Cauchy Functional Equation in Locally Convex Cones*, arXiv:2504.07546 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace ConvexCone

/-! ### 1. Preordered Cones and Natural Algebraic Preorder -/

section PreorderedCone

/-- A preordered cone is an `ℝ≥0`-module equipped with a preorder compatible with addition and
nonnegative scalar multiplication. -/
class IsPreorderedCone (P : Type*) [AddCommMonoid P] [Preorder P] [Module ℝ≥0 P] : Prop where
  /-- Addition on the right preserves the preorder. -/
  add_le_add_right : ∀ a b c : P, a ≤ b → a + c ≤ b + c
  /-- Scalar multiplication by `c : ℝ≥0` preserves the preorder. -/
  smul_le_smul_of_nonneg : ∀ (c : ℝ≥0) (a b : P), a ≤ b → c • a ≤ c • b

/-- Low-priority automatic `IsPreorderedCone` instance from `[IsOrderedAddMonoid P]` and
`[PosSMulMono ℝ≥0 P]`. -/
instance (priority := 100) IsPreorderedCone.ofOrderedAddMonoid
    {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
    [Module ℝ≥0 P] [PosSMulMono ℝ≥0 P] : IsPreorderedCone P where
  add_le_add_right _ _ _ h := add_le_add h le_rfl
  smul_le_smul_of_nonneg c _ _ h := smul_le_smul_of_nonneg_left h (zero_le : (0 : ℝ≥0) ≤ c)

/-- Simultaneous addition monotonicity in a preordered cone. -/
theorem IsPreorderedCone.add_le_add {P : Type*} [AddCommMonoid P] [Preorder P] [Module ℝ≥0 P]
    [IsPreorderedCone P] {a₁ b₁ a₂ b₂ : P} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁ + a₂ ≤ b₁ + b₂ := by
  have h1 : a₁ + a₂ ≤ b₁ + a₂ := IsPreorderedCone.add_le_add_right a₁ b₁ a₂ h₁
  have h2 : b₁ + a₂ ≤ b₁ + b₂ := by
    simpa [add_comm] using IsPreorderedCone.add_le_add_right a₂ b₂ b₁ h₂
  exact le_trans h1 h2

/-- The natural algebraic preorder on a commutative additive monoid `P`, defined by `a ≤ b` iff
there exists `c : P` with `a + c = b`. -/
@[instance_reducible]
def natConePreorder (P : Type*) [AddCommMonoid P] : Preorder P where
  le a b := ∃ c : P, a + c = b
  le_refl a := ⟨0, add_zero a⟩
  le_trans a b d := by
    rintro ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, (add_assoc a c₁ c₂).symm⟩

/-- Characterization of inequality in `natConePreorder P`. -/
@[simp]
theorem natConePreorder_le_iff {P : Type*} [AddCommMonoid P] (a b : P) :
    @LE.le P (natConePreorder P).toLE a b ↔ ∃ c : P, a + c = b :=
  Iff.rfl

/-- The natural algebraic preorder `natConePreorder P` makes `P` a preordered cone. -/
theorem isPreorderedCone_natConePreorder (P : Type*) [AddCommMonoid P] [Module ℝ≥0 P] :
    @IsPreorderedCone P _ (natConePreorder P) _ := by
  let _ := natConePreorder P
  exact
    { add_le_add_right := by
        rintro a _ d ⟨c, rfl⟩
        exact ⟨c, (add_right_comm a c d).symm⟩
      smul_le_smul_of_nonneg := by
        rintro r a _ ⟨c, rfl⟩
        exact ⟨r • c, (smul_add r a c).symm⟩ }

end PreorderedCone

/-! ### 2. Abstract Zero-Neighborhood Systems and Cone Neighborhoods -/

section ConeNhdsDefs

variable {P : Type*} [AddCommMonoid P] [Preorder P]

/-- The upper cone neighborhood `{b : P | b ≤ a + v}` of `a` with respect to `v`. -/
def upperConeNhds (v a : P) : Set P := {b : P | b ≤ a + v}

/-- Definitional unfolding of `upperConeNhds`. -/
theorem upperConeNhds_def (v a : P) : upperConeNhds v a = {b : P | b ≤ a + v} := rfl

/-- Membership characterization for `upperConeNhds`. -/
@[simp, grind =]
theorem mem_upperConeNhds_iff {v a b : P} : b ∈ upperConeNhds v a ↔ b ≤ a + v := Iff.rfl

/-- The lower cone neighborhood `{b : P | a ≤ b + v}` of `a` with respect to `v`. -/
def lowerConeNhds (a v : P) : Set P := {b : P | a ≤ b + v}

/-- Definitional unfolding of `lowerConeNhds`. -/
theorem lowerConeNhds_def (a v : P) : lowerConeNhds a v = {b : P | a ≤ b + v} := rfl

/-- Membership characterization for `lowerConeNhds`. -/
@[simp, grind =]
theorem mem_lowerConeNhds_iff {a v b : P} : b ∈ lowerConeNhds a v ↔ a ≤ b + v := Iff.rfl

/-- The symmetric cone neighborhood `upperConeNhds v a ∩ lowerConeNhds a v` of `a` with respect
to `v`. -/
def symmConeNhds (v a : P) : Set P := upperConeNhds v a ∩ lowerConeNhds a v

/-- Definitional unfolding of `symmConeNhds`. -/
theorem symmConeNhds_def (v a : P) :
    symmConeNhds v a = upperConeNhds v a ∩ lowerConeNhds a v := rfl

/-- Membership characterization for `symmConeNhds`. -/
@[simp, grind =]
theorem mem_symmConeNhds_iff {v a b : P} :
    b ∈ symmConeNhds v a ↔ b ≤ a + v ∧ a ≤ b + v := Iff.rfl

/-- Symmetry of membership in `symmConeNhds`. -/
theorem mem_symmConeNhds_comm {v a b : P} :
    b ∈ symmConeNhds v a ↔ a ∈ symmConeNhds v b := by
  simp only [mem_symmConeNhds_iff, and_comm]

end ConeNhdsDefs

section Neighborhoods

variable {P : Type*} [AddCommMonoid P] [Preorder P] [Module ℝ≥0 P]

/-- An abstract zero-neighborhood system `V` on a preordered `ℝ≥0`-module `P` consists of strictly
positive elements closed under downward bounds, addition, and positive `ℝ≥0`-scaling. -/
structure IsAbstractZeroNhds (V : Set P) : Prop where
  /-- Every element of `V` is strictly greater than `0`. -/
  zero_lt : ∀ v ∈ V, (0 : P) < v
  /-- `V` is downward directed with respect to `≤`. -/
  directed_le : ∀ u ∈ V, ∀ v ∈ V, ∃ w ∈ V, w ≤ u ∧ w ≤ v
  /-- `V` is closed under addition. -/
  add_mem : ∀ u ∈ V, ∀ v ∈ V, u + v ∈ V
  /-- `V` is closed under scalar multiplication by strictly positive elements of `ℝ≥0`. -/
  smul_mem : ∀ v ∈ V, ∀ c : ℝ≥0, 0 < c → c • v ∈ V

/-- Reflexivity of `symmConeNhds` whenever `0 ≤ v` in a preordered cone. -/
theorem self_mem_symmConeNhds [IsPreorderedCone P] {v : P} (hv : 0 ≤ v) (a : P) :
    a ∈ symmConeNhds v a := by
  have h : a ≤ a + v := by
    simpa [add_comm] using IsPreorderedCone.add_le_add_right 0 v a hv
  exact ⟨h, h⟩

/-- Additive compatibility of symmetric cone neighborhoods. -/
theorem add_mem_symmConeNhds [IsPreorderedCone P] {u v a₁ a₂ b₁ b₂ : P}
    (h₁ : b₁ ∈ symmConeNhds u a₁) (h₂ : b₂ ∈ symmConeNhds v a₂) :
    b₁ + b₂ ∈ symmConeNhds (u + v) (a₁ + a₂) := by
  simp only [mem_symmConeNhds_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · calc b₁ + b₂ ≤ (a₁ + u) + (a₂ + v) := IsPreorderedCone.add_le_add h₁.1 h₂.1
      _ = (a₁ + a₂) + (u + v) := add_add_add_comm a₁ u a₂ v
  · calc a₁ + a₂ ≤ (b₁ + u) + (b₂ + v) := IsPreorderedCone.add_le_add h₁.2 h₂.2
      _ = (b₁ + b₂) + (u + v) := add_add_add_comm b₁ u b₂ v

/-- Scalar multiplication compatibility of symmetric cone neighborhoods for `c : ℝ≥0`. -/
theorem smul_mem_symmConeNhds [IsPreorderedCone P] (c : ℝ≥0) {v a b : P}
    (h : b ∈ symmConeNhds v a) :
    c • b ∈ symmConeNhds (c • v) (c • a) := by
  simp only [mem_symmConeNhds_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · simpa [smul_add] using IsPreorderedCone.smul_le_smul_of_nonneg c _ _ h.1
  · simpa [smul_add] using IsPreorderedCone.smul_le_smul_of_nonneg c _ _ h.2

/-- Monotonicity of `symmConeNhds v a` in the neighborhood parameter `v`. -/
theorem symmConeNhds_mono [IsPreorderedCone P] {u v : P} (huv : u ≤ v) (a : P) :
    symmConeNhds u a ⊆ symmConeNhds v a := by
  intro b hb
  simp only [mem_symmConeNhds_iff] at hb ⊢
  have h1 : a + u ≤ a + v := by
    simpa [add_comm] using IsPreorderedCone.add_le_add_right u v a huv
  have h2 : b + u ≤ b + v := by
    simpa [add_comm] using IsPreorderedCone.add_le_add_right u v b huv
  exact ⟨le_trans hb.1 h1, le_trans hb.2 h2⟩

/-- Triangle inequality for symmetric cone neighborhoods. -/
theorem mem_symmConeNhds_trans [IsPreorderedCone P] {u v a b c : P}
    (h₁ : b ∈ symmConeNhds u a) (h₂ : c ∈ symmConeNhds v b) :
    c ∈ symmConeNhds (u + v) a := by
  simp only [mem_symmConeNhds_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · calc c ≤ b + v := h₂.1
      _ ≤ (a + u) + v := IsPreorderedCone.add_le_add_right b (a + u) v h₁.1
      _ = a + (u + v) := add_assoc a u v
  · calc a ≤ b + u := h₁.2
      _ ≤ (c + v) + u := IsPreorderedCone.add_le_add_right b (c + v) u h₂.2
      _ = c + (u + v) := by rw [add_assoc, add_comm v u]

end Neighborhoods

/-! ### 3. Bounded Elements, Full Locally Convex Cones, and Subcones -/

section BoundedAndCones

variable {P : Type*} [AddCommMonoid P] [Preorder P] [Module ℝ≥0 P]

/-- An element `a : P` is lower bounded with respect to `V` if for every `v ∈ V` there is
`ρ > 0` in `ℝ≥0` such that `0 ≤ a + ρ • v`. -/
def IsLowerConeBounded (V : Set P) (a : P) : Prop :=
  ∀ v ∈ V, ∃ ρ : ℝ≥0, 0 < ρ ∧ 0 ≤ a + ρ • v

/-- Definitional unfolding of `IsLowerConeBounded`. -/
theorem isLowerConeBounded_def (V : Set P) (a : P) :
    IsLowerConeBounded V a = ∀ v ∈ V, ∃ ρ : ℝ≥0, 0 < ρ ∧ 0 ≤ a + ρ • v := rfl

/-- Unfolding lemma for `IsLowerConeBounded`. -/
@[simp, grind =]
theorem isLowerConeBounded_iff {V : Set P} {a : P} :
    IsLowerConeBounded V a ↔ ∀ v ∈ V, ∃ ρ : ℝ≥0, 0 < ρ ∧ 0 ≤ a + ρ • v := Iff.rfl

/-- An element `a : P` is upper bounded with respect to `V` if for every `v ∈ V` there is
`l > 0` in `ℝ≥0` such that `a ≤ l • v`. -/
def IsUpperConeBounded (V : Set P) (a : P) : Prop :=
  ∀ v ∈ V, ∃ l : ℝ≥0, 0 < l ∧ a ≤ l • v

/-- Definitional unfolding of `IsUpperConeBounded`. -/
theorem isUpperConeBounded_def (V : Set P) (a : P) :
    IsUpperConeBounded V a = ∀ v ∈ V, ∃ l : ℝ≥0, 0 < l ∧ a ≤ l • v := rfl

/-- Unfolding lemma for `IsUpperConeBounded`. -/
@[simp, grind =]
theorem isUpperConeBounded_iff {V : Set P} {a : P} :
    IsUpperConeBounded V a ↔ ∀ v ∈ V, ∃ l : ℝ≥0, 0 < l ∧ a ≤ l • v := Iff.rfl

/-- An element `a : P` is `V`-bounded if it is both lower and upper bounded with respect to `V`. -/
def IsConeBounded (V : Set P) (a : P) : Prop :=
  IsLowerConeBounded V a ∧ IsUpperConeBounded V a

/-- Definitional unfolding of `IsConeBounded`. -/
theorem isConeBounded_def (V : Set P) (a : P) :
    IsConeBounded V a = (IsLowerConeBounded V a ∧ IsUpperConeBounded V a) := rfl

/-- Unfolding lemma for `IsConeBounded`. -/
@[simp, grind =]
theorem isConeBounded_iff {V : Set P} {a : P} :
    IsConeBounded V a ↔ IsLowerConeBounded V a ∧ IsUpperConeBounded V a := Iff.rfl

/-- `0` is lower `V`-bounded whenever `V` is an abstract zero-neighborhood system. -/
theorem IsLowerConeBounded.zero {V : Set P} (hV : IsAbstractZeroNhds V) :
    IsLowerConeBounded V 0 := by
  intro v hv
  refine ⟨1, zero_lt_one, ?_⟩
  simpa using le_of_lt (hV.zero_lt v hv)

/-- `0` is upper `V`-bounded whenever `V` is an abstract zero-neighborhood system. -/
theorem IsUpperConeBounded.zero {V : Set P} (hV : IsAbstractZeroNhds V) :
    IsUpperConeBounded V 0 := by
  intro v hv
  refine ⟨1, zero_lt_one, ?_⟩
  simpa using le_of_lt (hV.zero_lt v hv)

/-- `0` is `V`-bounded whenever `V` is an abstract zero-neighborhood system. -/
theorem IsConeBounded.zero {V : Set P} (hV : IsAbstractZeroNhds V) :
    IsConeBounded V 0 :=
  ⟨IsLowerConeBounded.zero hV, IsUpperConeBounded.zero hV⟩

/-- The sum of two lower `V`-bounded elements is lower `V`-bounded. -/
theorem IsLowerConeBounded.add [IsPreorderedCone P] {V : Set P} {a b : P}
    (ha : IsLowerConeBounded V a) (hb : IsLowerConeBounded V b) :
    IsLowerConeBounded V (a + b) := by
  intro v hv
  obtain ⟨ρ₁, hρ₁, ha₁⟩ := ha v hv
  obtain ⟨ρ₂, _, hb₂⟩ := hb v hv
  refine ⟨ρ₁ + ρ₂, add_pos_of_pos_of_nonneg hρ₁ (zero_le : (0 : ℝ≥0) ≤ ρ₂), ?_⟩
  have hsum : (0 : P) ≤ (a + ρ₁ • v) + (b + ρ₂ • v) := by
    simpa using IsPreorderedCone.add_le_add ha₁ hb₂
  have hrearr : (a + ρ₁ • v) + (b + ρ₂ • v) = (a + b) + (ρ₁ + ρ₂) • v := by
    rw [add_smul, add_add_add_comm]
  rwa [hrearr] at hsum

/-- The sum of two upper `V`-bounded elements is upper `V`-bounded. -/
theorem IsUpperConeBounded.add [IsPreorderedCone P] {V : Set P} {a b : P}
    (ha : IsUpperConeBounded V a) (hb : IsUpperConeBounded V b) :
    IsUpperConeBounded V (a + b) := by
  intro v hv
  obtain ⟨l₁, hl₁, ha₁⟩ := ha v hv
  obtain ⟨l₂, _, hb₂⟩ := hb v hv
  refine ⟨l₁ + l₂, add_pos_of_pos_of_nonneg hl₁ (zero_le : (0 : ℝ≥0) ≤ l₂), ?_⟩
  rw [add_smul]
  exact IsPreorderedCone.add_le_add ha₁ hb₂

/-- The sum of two `V`-bounded elements is `V`-bounded. -/
theorem IsConeBounded.add [IsPreorderedCone P] {V : Set P} {a b : P}
    (ha : IsConeBounded V a) (hb : IsConeBounded V b) :
    IsConeBounded V (a + b) :=
  ⟨ha.1.add hb.1, ha.2.add hb.2⟩

/-- Scalar multiples `c • a` (`c : ℝ≥0`) of lower `V`-bounded elements are lower `V`-bounded. -/
theorem IsLowerConeBounded.smul [IsPreorderedCone P] {V : Set P} (hV : IsAbstractZeroNhds V)
    (c : ℝ≥0) {a : P} (ha : IsLowerConeBounded V a) :
    IsLowerConeBounded V (c • a) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc
  · simpa using IsLowerConeBounded.zero hV
  · intro v hv
    obtain ⟨ρ, hρ, haρ⟩ := ha v hv
    refine ⟨c * ρ, mul_pos hc hρ, ?_⟩
    have hsmul : c • (0 : P) ≤ c • (a + ρ • v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg c 0 (a + ρ • v) haρ
    simpa [smul_add, mul_smul] using hsmul

/-- Scalar multiples `c • a` (`c : ℝ≥0`) of upper `V`-bounded elements are upper `V`-bounded. -/
theorem IsUpperConeBounded.smul [IsPreorderedCone P] {V : Set P} (hV : IsAbstractZeroNhds V)
    (c : ℝ≥0) {a : P} (ha : IsUpperConeBounded V a) :
    IsUpperConeBounded V (c • a) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc
  · simpa using IsUpperConeBounded.zero hV
  · intro v hv
    obtain ⟨l, hl, hal⟩ := ha v hv
    refine ⟨c * l, mul_pos hc hl, ?_⟩
    have hsmul : c • a ≤ c • (l • v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg c a (l • v) hal
    simpa [mul_smul] using hsmul

/-- Scalar multiples `c • a` (`c : ℝ≥0`) of `V`-bounded elements are `V`-bounded. -/
theorem IsConeBounded.smul [IsPreorderedCone P] {V : Set P} (hV : IsAbstractZeroNhds V)
    (c : ℝ≥0) {a : P} (ha : IsConeBounded V a) :
    IsConeBounded V (c • a) :=
  ⟨ha.1.smul hV c, ha.2.smul hV c⟩

/-- Every element `v ∈ V` of an abstract zero-neighborhood system is lower `V`-bounded. -/
theorem IsAbstractZeroNhds.isLowerConeBounded_of_mem [IsPreorderedCone P] {V : Set P}
    (hV : IsAbstractZeroNhds V) {v : P} (hv : v ∈ V) :
    IsLowerConeBounded V v := by
  intro u hu
  refine ⟨1, zero_lt_one, ?_⟩
  have h0 : (0 : P) + 0 ≤ v + u :=
    IsPreorderedCone.add_le_add (le_of_lt (hV.zero_lt v hv)) (le_of_lt (hV.zero_lt u hu))
  simpa using h0

/-- An element `v ∈ V` of an abstract zero-neighborhood system is `V`-bounded if and only if
it is upper `V`-bounded. -/
theorem IsAbstractZeroNhds.isConeBounded_iff_isUpperConeBounded_of_mem [IsPreorderedCone P]
    {V : Set P} (hV : IsAbstractZeroNhds V) {v : P} (hv : v ∈ V) :
    IsConeBounded V v ↔ IsUpperConeBounded V v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hV.isLowerConeBounded_of_mem hv, h⟩⟩

universe u

/-- A full locally convex cone is a preordered cone equipped with an abstract zero-neighborhood
system `zeroNhds` with respect to which every element of the carrier is lower bounded. -/
structure FullLocallyConvexCone where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- Commutative additive monoid structure on `Carrier`. -/
  [addCommMonoid : AddCommMonoid Carrier]
  /-- Preorder structure on `Carrier`. -/
  [preorder : Preorder Carrier]
  /-- `ℝ≥0`-module structure on `Carrier`. -/
  [moduleNNReal : Module ℝ≥0 Carrier]
  /-- Compatibility of the preorder with addition and `ℝ≥0`-scalar multiplication. -/
  [isPreorderedCone : IsPreorderedCone Carrier]
  /-- Abstract zero-neighborhood system. -/
  zeroNhds : Set Carrier
  /-- Proof that `zeroNhds` is an abstract zero-neighborhood system. -/
  isAbstractZeroNhds : IsAbstractZeroNhds zeroNhds
  /-- Every element of `Carrier` is lower bounded with respect to `zeroNhds`. -/
  lower_bounded : ∀ a : Carrier, IsLowerConeBounded zeroNhds a

attribute [instance] FullLocallyConvexCone.addCommMonoid FullLocallyConvexCone.preorder
  FullLocallyConvexCone.moduleNNReal FullLocallyConvexCone.isPreorderedCone

instance : CoeSort FullLocallyConvexCone.{u} (Type u) :=
  ⟨FullLocallyConvexCone.Carrier⟩

/-- In a full locally convex cone, an element is `zeroNhds`-bounded iff it is upper
`zeroNhds`-bounded. -/
theorem FullLocallyConvexCone.isConeBounded_iff (C : FullLocallyConvexCone.{u}) (a : C) :
    IsConeBounded C.zeroNhds a ↔ IsUpperConeBounded C.zeroNhds a :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨C.lower_bounded a, h⟩⟩

/-- A locally convex cone is an `ℝ≥0`-subcone (`Submodule ℝ≥0`) inside an ambient full locally
convex cone. -/
structure LocallyConvexCone where
  /-- The ambient full locally convex cone. -/
  ambient : FullLocallyConvexCone.{u}
  /-- The underlying `ℝ≥0`-subcone of `ambient.Carrier`. -/
  subcone : Submodule ℝ≥0 ambient.Carrier

instance : CoeSort LocallyConvexCone.{u} (Type u) :=
  ⟨fun C ↦ ↥C.subcone⟩

instance (C : LocallyConvexCone.{u}) : IsPreorderedCone C where
  add_le_add_right a b c h :=
    IsPreorderedCone.add_le_add_right (a : C.ambient.Carrier) (b : C.ambient.Carrier)
      (c : C.ambient.Carrier) h
  smul_le_smul_of_nonneg r a b h :=
    IsPreorderedCone.smul_le_smul_of_nonneg r (a : C.ambient.Carrier) (b : C.ambient.Carrier) h

/-- View a full locally convex cone `C` as a locally convex cone with full subcone `Set.univ`. -/
def FullLocallyConvexCone.toLocallyConvexCone (C : FullLocallyConvexCone.{u}) :
    LocallyConvexCone.{u} where
  ambient := C
  subcone :=
    { carrier := Set.univ
      add_mem' := fun _ _ ↦ trivial
      zero_mem' := trivial
      smul_mem' := fun _ _ _ ↦ trivial }

end BoundedAndCones

/-! ### 4. Closures of Singletons, Separation, and Cancellation -/

section SeparationDefs

variable {P : Type*} [AddCommMonoid P] [Preorder P]

/-- The `V`-closure of a point `a : P`, defined as `⋂ v ∈ V, upperConeNhds v a`. -/
def coneClosure (V : Set P) (a : P) : Set P :=
  ⋂ v ∈ V, upperConeNhds v a

/-- Definitional unfolding of `coneClosure`. -/
theorem coneClosure_def (V : Set P) (a : P) :
    coneClosure V a = ⋂ v ∈ V, upperConeNhds v a := rfl

/-- Membership characterization for `coneClosure`. -/
@[simp, grind =]
theorem mem_coneClosure_iff {V : Set P} {a x : P} :
    x ∈ coneClosure V a ↔ ∀ v ∈ V, x ≤ a + v := by
  simp [coneClosure_def]

/-- A subset `S ⊆ P` is `V`-separated if distinct elements of `S` have distinct `V`-closures. -/
def IsSeparatedCone (V : Set P) (S : Set P) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, coneClosure V a = coneClosure V b → a = b

/-- Definitional unfolding of `IsSeparatedCone`. -/
theorem isSeparatedCone_def (V : Set P) (S : Set P) :
    IsSeparatedCone V S = (∀ a ∈ S, ∀ b ∈ S, coneClosure V a = coneClosure V b → a = b) := rfl

/-- Unfolding lemma for `IsSeparatedCone`. -/
@[simp, grind =]
theorem isSeparatedCone_iff {V S : Set P} :
    IsSeparatedCone V S ↔ ∀ a ∈ S, ∀ b ∈ S, coneClosure V a = coneClosure V b → a = b := Iff.rfl

/-- A full locally convex cone `C` is separated if its entire carrier `Set.univ` is
`C.zeroNhds`-separated. -/
def IsSeparatedFullCone (C : FullLocallyConvexCone) : Prop :=
  IsSeparatedCone C.zeroNhds Set.univ

/-- Definitional unfolding of `IsSeparatedFullCone`. -/
theorem isSeparatedFullCone_def (C : FullLocallyConvexCone) :
    IsSeparatedFullCone C = IsSeparatedCone C.zeroNhds Set.univ := rfl

/-- Unfolding lemma for `IsSeparatedFullCone`. -/
@[simp, grind =]
theorem isSeparatedFullCone_iff {C : FullLocallyConvexCone} :
    IsSeparatedFullCone C ↔ IsSeparatedCone C.zeroNhds Set.univ := Iff.rfl

end SeparationDefs

section SeparationLemmas

variable {P : Type*} [AddCommMonoid P] [Preorder P] [Module ℝ≥0 P]

/-- **Keimel–Roth separation lemma (symmetric neighborhood form):** in a `V`-separated subset `S`
of a preordered cone, if `a ∈ symmConeNhds v b` for every `v ∈ V`, then `a = b`. -/
theorem IsSeparatedCone.eq_of_forall_mem_symmConeNhds [IsPreorderedCone P]
    {V S : Set P} (hV : IsAbstractZeroNhds V) (hS : IsSeparatedCone V S)
    {a b : P} (ha : a ∈ S) (hb : b ∈ S) (h : ∀ v ∈ V, a ∈ symmConeNhds v b) :
    a = b := by
  refine hS a ha b hb ?_
  ext x
  simp only [mem_coneClosure_iff]
  constructor
  · intro hx u hu
    have hw : (1 / 2 : ℝ≥0) • u ∈ V := hV.smul_mem u hu (1 / 2 : ℝ≥0) (by norm_num)
    have h1 : x ≤ a + (1 / 2 : ℝ≥0) • u := hx _ hw
    have h2 : a ≤ b + (1 / 2 : ℝ≥0) • u := (h _ hw).1
    have hsum : (1 / 2 : ℝ≥0) • u + (1 / 2 : ℝ≥0) • u = u := by
      rw [← add_smul]
      norm_num
    calc x ≤ a + (1 / 2 : ℝ≥0) • u := h1
      _ ≤ (b + (1 / 2 : ℝ≥0) • u) + (1 / 2 : ℝ≥0) • u :=
          IsPreorderedCone.add_le_add_right a _ _ h2
      _ = b + ((1 / 2 : ℝ≥0) • u + (1 / 2 : ℝ≥0) • u) := add_assoc b _ _
      _ = b + u := by rw [hsum]
  · intro hx u hu
    have hw : (1 / 2 : ℝ≥0) • u ∈ V := hV.smul_mem u hu (1 / 2 : ℝ≥0) (by norm_num)
    have h1 : x ≤ b + (1 / 2 : ℝ≥0) • u := hx _ hw
    have h2 : b ≤ a + (1 / 2 : ℝ≥0) • u := (h _ hw).2
    have hsum : (1 / 2 : ℝ≥0) • u + (1 / 2 : ℝ≥0) • u = u := by
      rw [← add_smul]
      norm_num
    calc x ≤ b + (1 / 2 : ℝ≥0) • u := h1
      _ ≤ (a + (1 / 2 : ℝ≥0) • u) + (1 / 2 : ℝ≥0) • u :=
          IsPreorderedCone.add_le_add_right b _ _ h2
      _ = a + ((1 / 2 : ℝ≥0) • u + (1 / 2 : ℝ≥0) • u) := add_assoc a _ _
      _ = a + u := by rw [hsum]

/-- **Keimel–Roth separation lemma (inequality form):** in a `V`-separated subset `S` of a
preordered cone, if `a ≤ b + v` and `b ≤ a + v` for all `v ∈ V`, then `a = b`. -/
theorem IsSeparatedCone.eq_of_forall_le_add [IsPreorderedCone P]
    {V S : Set P} (hV : IsAbstractZeroNhds V) (hS : IsSeparatedCone V S)
    {a b : P} (ha : a ∈ S) (hb : b ∈ S) (h : ∀ v ∈ V, a ≤ b + v ∧ b ≤ a + v) :
    a = b :=
  hS.eq_of_forall_mem_symmConeNhds hV ha hb h

/-- **Additive absorption cancellation:** in a `V`-separated subset `S` of a preordered cone, if
`a + v = b + v` for all `v ∈ V`, then `a = b`. -/
theorem IsSeparatedCone.eq_of_forall_add_eq [IsPreorderedCone P]
    {V S : Set P} (hV : IsAbstractZeroNhds V) (hS : IsSeparatedCone V S)
    {a b : P} (ha : a ∈ S) (hb : b ∈ S) (h : ∀ v ∈ V, a + v = b + v) :
    a = b := by
  refine hS.eq_of_forall_le_add hV ha hb fun v hv ↦ ?_
  have hle : (0 : P) ≤ v := le_of_lt (hV.zero_lt v hv)
  have ha_le : a ≤ a + v := by
    simpa [add_comm] using IsPreorderedCone.add_le_add_right 0 v a hle
  have hb_le : b ≤ b + v := by
    simpa [add_comm] using IsPreorderedCone.add_le_add_right 0 v b hle
  exact ⟨by rwa [h v hv] at ha_le, by rwa [← h v hv] at hb_le⟩

end SeparationLemmas

/-! ### 5. Symmetric Net Convergence, Completeness, and Boundedness Criterion -/

section ConvergenceDefs

variable {P : Type*} [AddCommMonoid P] [Preorder P]

/-- Symmetric convergence of a family `x : ι → P` along a filter `l` to `a : P` with respect to
`V`. -/
def ConeTendsto (V : Set P) {ι : Type*} (l : Filter ι) (x : ι → P) (a : P) : Prop :=
  ∀ v ∈ V, ∀ᶠ i in l, x i ∈ symmConeNhds v a

/-- Definitional unfolding of `ConeTendsto`. -/
theorem coneTendsto_def (V : Set P) {ι : Type*} (l : Filter ι) (x : ι → P) (a : P) :
    ConeTendsto V l x a = (∀ v ∈ V, ∀ᶠ i in l, x i ∈ symmConeNhds v a) := rfl

/-- Unfolding lemma for `ConeTendsto`. -/
@[simp, grind =]
theorem coneTendsto_iff {V : Set P} {ι : Type*} {l : Filter ι} {x : ι → P} {a : P} :
    ConeTendsto V l x a ↔ ∀ v ∈ V, ∀ᶠ i in l, x i ∈ symmConeNhds v a := Iff.rfl

/-- Symmetric Cauchy property of a family `x : ι → P` along a filter `l` with respect to `V`. -/
def IsConeCauchyNet (V : Set P) {ι : Type*} (l : Filter ι) (x : ι → P) : Prop :=
  ∀ v ∈ V, ∀ᶠ p : ι × ι in l ×ˢ l, x p.1 ∈ symmConeNhds v (x p.2)

/-- Definitional unfolding of `IsConeCauchyNet`. -/
theorem isConeCauchyNet_def (V : Set P) {ι : Type*} (l : Filter ι) (x : ι → P) :
    IsConeCauchyNet V l x = (∀ v ∈ V, ∀ᶠ p : ι × ι in l ×ˢ l, x p.1 ∈ symmConeNhds v (x p.2)) :=
  rfl

/-- Unfolding lemma for `IsConeCauchyNet`. -/
@[simp, grind =]
theorem isConeCauchyNet_iff {V : Set P} {ι : Type*} {l : Filter ι} {x : ι → P} :
    IsConeCauchyNet V l x ↔ ∀ v ∈ V, ∀ᶠ p : ι × ι in l ×ˢ l, x p.1 ∈ symmConeNhds v (x p.2) :=
  Iff.rfl

/-- Sequential symmetric completeness of `S ⊆ P` with respect to `V`. -/
def IsSymmConeComplete (V : Set P) (S : Set P) : Prop :=
  ∀ x : ℕ → P, (∀ n, x n ∈ S) → IsConeCauchyNet V Filter.atTop x →
    ∃ a ∈ S, ConeTendsto V Filter.atTop x a

/-- Definitional unfolding of `IsSymmConeComplete`. -/
theorem isSymmConeComplete_def (V : Set P) (S : Set P) :
    IsSymmConeComplete V S =
      (∀ x : ℕ → P, (∀ n, x n ∈ S) → IsConeCauchyNet V Filter.atTop x →
        ∃ a ∈ S, ConeTendsto V Filter.atTop x a) := rfl

/-- Unfolding lemma for `IsSymmConeComplete`. -/
@[simp, grind =]
theorem isSymmConeComplete_iff {V S : Set P} :
    IsSymmConeComplete V S ↔
      ∀ x : ℕ → P, (∀ n, x n ∈ S) → IsConeCauchyNet V Filter.atTop x →
        ∃ a ∈ S, ConeTendsto V Filter.atTop x a := Iff.rfl

end ConvergenceDefs

section NetCompleteness

universe u w

/-- Net symmetric completeness of `S ⊆ P` with respect to `V` over arbitrary directed preorders. -/
def IsSymmConeNetComplete {P : Type u} [AddCommMonoid P] [Preorder P]
    (V : Set P) (S : Set P) : Prop :=
  ∀ {ι : Type w} [Preorder ι] [IsDirectedOrder ι] (x : ι → P),
    (∀ i, x i ∈ S) → IsConeCauchyNet V Filter.atTop x →
      ∃ a ∈ S, ConeTendsto V Filter.atTop x a

/-- Definitional unfolding of `IsSymmConeNetComplete`. -/
theorem isSymmConeNetComplete_def {P : Type u} [AddCommMonoid P] [Preorder P]
    (V : Set P) (S : Set P) :
    IsSymmConeNetComplete.{u, w} V S =
      (∀ {ι : Type w} [Preorder ι] [IsDirectedOrder ι] (x : ι → P),
        (∀ i, x i ∈ S) → IsConeCauchyNet V Filter.atTop x →
          ∃ a ∈ S, ConeTendsto V Filter.atTop x a) := rfl

/-- Unfolding lemma for `IsSymmConeNetComplete`. -/
@[simp, grind =]
theorem isSymmConeNetComplete_iff {P : Type u} [AddCommMonoid P] [Preorder P]
    {V S : Set P} :
    IsSymmConeNetComplete.{u, w} V S ↔
      ∀ {ι : Type w} [Preorder ι] [IsDirectedOrder ι] (x : ι → P),
        (∀ i, x i ∈ S) → IsConeCauchyNet V Filter.atTop x →
          ∃ a ∈ S, ConeTendsto V Filter.atTop x a := Iff.rfl

/-- Net symmetric completeness implies sequential symmetric completeness. -/
theorem IsSymmConeNetComplete.isSymmConeComplete {P : Type u} [AddCommMonoid P] [Preorder P]
    {V S : Set P} (h : IsSymmConeNetComplete.{u, 0} V S) :
    IsSymmConeComplete V S :=
  fun x hxS hxc ↦ h x hxS hxc

end NetCompleteness

section ConvergenceLemmas

variable {P : Type*} [AddCommMonoid P] [Preorder P] [Module ℝ≥0 P]

/-- Uniqueness of symmetric `ConeTendsto` limits along any `NeBot` filter in a separated subset. -/
theorem ConeTendsto.unique [IsPreorderedCone P] {V S : Set P} (hV : IsAbstractZeroNhds V)
    (hS : IsSeparatedCone V S) {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → P} {a b : P}
    (ha : a ∈ S) (hb : b ∈ S) (hxa : ConeTendsto V l x a) (hxb : ConeTendsto V l x b) :
    a = b := by
  refine hS.eq_of_forall_mem_symmConeNhds hV ha hb fun v hv ↦ ?_
  have hw : (1 / 2 : ℝ≥0) • v ∈ V := hV.smul_mem v hv (1 / 2 : ℝ≥0) (by norm_num)
  have hsum : (1 / 2 : ℝ≥0) • v + (1 / 2 : ℝ≥0) • v = v := by
    rw [← add_smul, add_halves, one_smul]
  obtain ⟨i, hia, hib⟩ := ((hxa _ hw).and (hxb _ hw)).exists
  rw [← hsum]
  exact mem_symmConeNhds_trans hib (mem_symmConeNhds_comm.1 hia)

/-- If `a` is `V`-bounded and `lam n → 0` in `ℝ≥0`, then `lam n • a → 0` symmetrically. -/
theorem IsConeBounded.coneTendsto_smul_zero [IsPreorderedCone P] {V : Set P}
    (hV : IsAbstractZeroNhds V) {a : P} (ha : IsConeBounded V a)
    {lam : ℕ → ℝ≥0} (hlam : Filter.Tendsto lam Filter.atTop (nhds 0)) :
    ConeTendsto V Filter.atTop (fun n ↦ lam n • a) 0 := by
  intro v hv
  obtain ⟨ρ, hρ, haρ⟩ := ha.1 v hv
  obtain ⟨l, hl, hal⟩ := ha.2 v hv
  have hv0 : (0 : P) ≤ v := le_of_lt (hV.zero_lt v hv)
  have hδ : 0 < min ρ⁻¹ l⁻¹ := lt_min (inv_pos.2 hρ) (inv_pos.2 hl)
  filter_upwards [hlam (Iio_mem_nhds hδ)] with n hn
  have hle_ρ : lam n ≤ ρ⁻¹ := le_of_lt (lt_of_lt_of_le hn (min_le_left _ _))
  have hle_l : lam n ≤ l⁻¹ := le_of_lt (lt_of_lt_of_le hn (min_le_right _ _))
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ lam n) with h0 | _
  · rw [← h0, zero_smul]
    exact self_mem_symmConeNhds hv0 0
  · rw [mem_symmConeNhds_iff, zero_add]
    have hmul_l : lam n * l ≤ 1 := by
      calc lam n * l ≤ l⁻¹ * l := mul_le_mul_of_nonneg_right hle_l (zero_le : (0 : ℝ≥0) ≤ l)
        _ = 1 := inv_mul_cancel₀ hl.ne'
    have hmul_ρ : lam n * ρ ≤ 1 := by
      calc lam n * ρ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_right hle_ρ (zero_le : (0 : ℝ≥0) ≤ ρ)
        _ = 1 := inv_mul_cancel₀ hρ.ne'
    have hv_l : (lam n * l) • v ≤ v := by
      have hdiff : (1 - lam n * l) • (0 : P) ≤ (1 - lam n * l) • v :=
        IsPreorderedCone.smul_le_smul_of_nonneg (1 - lam n * l) 0 v hv0
      rw [smul_zero] at hdiff
      have h1 : (lam n * l) • v + (1 - lam n * l) • v = v := by
        rw [← add_smul, add_tsub_cancel_of_le hmul_l, one_smul]
      have hle := IsPreorderedCone.add_le_add_right 0 ((1 - lam n * l) • v) ((lam n * l) • v) hdiff
      rw [zero_add, add_comm] at hle
      exact le_trans hle (le_of_eq h1)
    have hv_ρ : (lam n * ρ) • v ≤ v := by
      have hdiff : (1 - lam n * ρ) • (0 : P) ≤ (1 - lam n * ρ) • v :=
        IsPreorderedCone.smul_le_smul_of_nonneg (1 - lam n * ρ) 0 v hv0
      rw [smul_zero] at hdiff
      have h1 : (lam n * ρ) • v + (1 - lam n * ρ) • v = v := by
        rw [← add_smul, add_tsub_cancel_of_le hmul_ρ, one_smul]
      have hle := IsPreorderedCone.add_le_add_right 0 ((1 - lam n * ρ) • v) ((lam n * ρ) • v) hdiff
      rw [zero_add, add_comm] at hle
      exact le_trans hle (le_of_eq h1)
    refine ⟨?_, ?_⟩
    · calc lam n • a ≤ lam n • (l • v) :=
            IsPreorderedCone.smul_le_smul_of_nonneg (lam n) a (l • v) hal
        _ = (lam n * l) • v := (mul_smul (lam n) l v).symm
        _ ≤ v := hv_l
    · have h0_le : lam n • (0 : P) ≤ lam n • (a + ρ • v) :=
        IsPreorderedCone.smul_le_smul_of_nonneg (lam n) 0 (a + ρ • v) haρ
      rw [smul_zero, smul_add, ← mul_smul] at h0_le
      exact le_trans h0_le
        (by simpa [add_comm] using
          IsPreorderedCone.add_le_add_right ((lam n * ρ) • v) v (lam n • a) hv_ρ)

/-- **Scalar-sequence characterization of bounded elements:** when `lam n → 0` in `ℝ≥0` and
`0 < lam n` frequently, `a` is `V`-bounded iff `lam n • a → 0` symmetrically. -/
theorem isConeBounded_iff_coneTendsto_smul_zero [IsPreorderedCone P] {V : Set P}
    (hV : IsAbstractZeroNhds V) (a : P) {lam : ℕ → ℝ≥0}
    (hlam : Filter.Tendsto lam Filter.atTop (nhds 0))
    (hpos : ∃ᶠ n in Filter.atTop, 0 < lam n) :
    IsConeBounded V a ↔ ConeTendsto V Filter.atTop (fun n ↦ lam n • a) 0 := by
  refine ⟨fun ha ↦ ha.coneTendsto_smul_zero hV hlam, fun hconv ↦ ⟨?_, ?_⟩⟩
  · intro v hv
    obtain ⟨n, hn_pos, hn_mem⟩ := (hpos.and_eventually (hconv v hv)).exists
    rw [mem_symmConeNhds_iff, zero_add] at hn_mem
    refine ⟨(lam n)⁻¹, inv_pos.2 hn_pos, ?_⟩
    have h1 : (lam n)⁻¹ • (0 : P) ≤ (lam n)⁻¹ • (lam n • a + v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg (lam n)⁻¹ 0 _ hn_mem.2
    rw [smul_zero, smul_add, inv_smul_smul₀ hn_pos.ne'] at h1
    exact h1
  · intro v hv
    obtain ⟨n, hn_pos, hn_mem⟩ := (hpos.and_eventually (hconv v hv)).exists
    rw [mem_symmConeNhds_iff, zero_add] at hn_mem
    refine ⟨(lam n)⁻¹, inv_pos.2 hn_pos, ?_⟩
    have h1 : (lam n)⁻¹ • (lam n • a) ≤ (lam n)⁻¹ • v :=
      IsPreorderedCone.smul_le_smul_of_nonneg (lam n)⁻¹ _ v hn_mem.1
    rwa [inv_smul_smul₀ hn_pos.ne'] at h1

end ConvergenceLemmas

/-! ### 6. Canonical Concrete Instances -/

section ConcreteInstances

/-! #### 6.1 The Real Line `ℝ` -/

/-- The real line `ℝ` as a full locally convex cone with `zeroNhds = Set.Ioi (0 : ℝ)`. -/
def FullLocallyConvexCone.real : FullLocallyConvexCone.{0} where
  Carrier := ℝ
  zeroNhds := Set.Ioi (0 : ℝ)
  isAbstractZeroNhds :=
    { zero_lt := fun _ hv ↦ Set.mem_Ioi.1 hv
      directed_le := fun u hu v hv ↦
        ⟨min u v, lt_min (Set.mem_Ioi.1 hu) (Set.mem_Ioi.1 hv), min_le_left u v, min_le_right u v⟩
      add_mem := fun _ hu _ hv ↦ add_pos (Set.mem_Ioi.1 hu) (Set.mem_Ioi.1 hv)
      smul_mem := fun _ hv c hc ↦ mul_pos (NNReal.coe_pos.2 hc) (Set.mem_Ioi.1 hv) }
  lower_bounded := by
    intro a v hv
    have hv' : (0 : ℝ) < v := Set.mem_Ioi.1 hv
    let ρ : ℝ≥0 := ⟨max 1 ((-a) / v), le_trans zero_le_one (le_max_left _ _)⟩
    have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨ρ, hρ, ?_⟩
    have hle : (-a) / v ≤ (ρ : ℝ) := le_max_right _ _
    have hmul : -a ≤ (ρ : ℝ) * v := (div_le_iff₀ hv').1 hle
    change 0 ≤ a + (ρ : ℝ) * v
    linarith

/-- `FullLocallyConvexCone.real` is separated. -/
theorem isSeparatedFullCone_real : IsSeparatedFullCone FullLocallyConvexCone.real := by
  change IsSeparatedCone (Set.Ioi (0 : ℝ)) Set.univ
  intro a _ b _ hcl
  have hab : ∀ v ∈ Set.Ioi (0 : ℝ), a ≤ b + v ∧ b ≤ a + v := by
    intro v hv
    have hb_mem : b ∈ coneClosure (Set.Ioi (0 : ℝ)) a := by
      rw [hcl]
      exact mem_coneClosure_iff.2 fun u hu ↦ le_add_of_nonneg_right (le_of_lt (Set.mem_Ioi.1 hu))
    have ha_mem : a ∈ coneClosure (Set.Ioi (0 : ℝ)) b := by
      rw [← hcl]
      exact mem_coneClosure_iff.2 fun u hu ↦ le_add_of_nonneg_right (le_of_lt (Set.mem_Ioi.1 hu))
    exact ⟨mem_coneClosure_iff.1 ha_mem v hv, mem_coneClosure_iff.1 hb_mem v hv⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hv : (b - a) / 2 ∈ Set.Ioi (0 : ℝ) := half_pos (sub_pos.2 hlt)
    have hle := (hab _ hv).2
    linarith
  · have hv : (a - b) / 2 ∈ Set.Ioi (0 : ℝ) := half_pos (sub_pos.2 hgt)
    have hle := (hab _ hv).1
    linarith

/-- `FullLocallyConvexCone.real` is sequentially symmetrically complete. -/
theorem isSymmConeComplete_real :
    IsSymmConeComplete FullLocallyConvexCone.real.zeroNhds Set.univ := by
  change IsSymmConeComplete (Set.Ioi (0 : ℝ)) Set.univ
  intro x _ hxc
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hv : ε / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hε
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 (hxc _ hv)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hp
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hq
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hmn := hpq (hN₁ m (le_trans (le_max_left _ _) hm)) (hN₂ n (le_trans (le_max_right _ _) hn))
    rw [mem_symmConeNhds_iff] at hmn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hmn.1, hmn.2]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, trivial, fun v hv ↦ ?_⟩
  have hv' : (0 : ℝ) < v := Set.mem_Ioi.1 hv
  filter_upwards [Metric.tendsto_nhds.1 ha v hv'] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  rw [mem_symmConeNhds_iff]
  constructor <;> linarith [hn.1, hn.2]

/-! #### 6.2 The Extended Nonnegative Reals `ℝ≥0∞` -/

/-- The extended nonnegative reals `ℝ≥0∞` as a full locally convex cone with
`zeroNhds = {v : ℝ≥0∞ | 0 < v ∧ v < ⊤}`. -/
noncomputable def FullLocallyConvexCone.ennreal : FullLocallyConvexCone.{0} where
  Carrier := ℝ≥0∞
  zeroNhds := {v : ℝ≥0∞ | 0 < v ∧ v < ⊤}
  isAbstractZeroNhds :=
    { zero_lt := fun _ hv ↦ hv.1
      directed_le := fun u hu v hv ↦
        ⟨min u v, ⟨lt_min hu.1 hv.1, lt_of_le_of_lt (min_le_left _ _) hu.2⟩,
          min_le_left u v, min_le_right u v⟩
      add_mem := fun _ hu _ hv ↦
        ⟨add_pos_iff.2 (Or.inl hu.1), ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩⟩
      smul_mem := fun _ hv _ hc ↦
        ⟨ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hc.ne') hv.1.ne',
          ENNReal.mul_lt_top ENNReal.coe_lt_top hv.2⟩ }
  lower_bounded := fun _ _ _ ↦ ⟨1, zero_lt_one, (zero_le : (0 : ℝ≥0∞) ≤ _)⟩

/-- `FullLocallyConvexCone.ennreal` is separated. -/
theorem isSeparatedFullCone_ennreal : IsSeparatedFullCone FullLocallyConvexCone.ennreal := by
  change IsSeparatedCone {v : ℝ≥0∞ | 0 < v ∧ v < ⊤} Set.univ
  intro a _ b _ hcl
  let V : Set ℝ≥0∞ := {v : ℝ≥0∞ | 0 < v ∧ v < ⊤}
  have hab : ∀ v ∈ V, a ≤ b + v ∧ b ≤ a + v := by
    intro v hv
    have hb_mem : b ∈ coneClosure V a := by
      rw [hcl]
      exact mem_coneClosure_iff.2 fun _ _ ↦ le_self_add
    have ha_mem : a ∈ coneClosure V b := by
      rw [← hcl]
      exact mem_coneClosure_iff.2 fun _ _ ↦ le_self_add
    exact ⟨mem_coneClosure_iff.1 ha_mem v hv, mem_coneClosure_iff.1 hb_mem v hv⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha_lt : a < ⊤ := lt_of_lt_of_le hlt le_top
    rcases eq_top_or_lt_top b with rfl | hb_lt
    · have hle := (hab 1 ⟨zero_lt_one, ENNReal.one_lt_top⟩).2
      have htop : a + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨ha_lt, ENNReal.one_lt_top⟩
      exact not_lt_of_ge hle htop
    · have hnn : a.toNNReal < b.toNNReal := (ENNReal.toNNReal_lt_toNNReal ha_lt.ne hb_lt.ne).2 hlt
      let r : ℝ≥0 := (b.toNNReal - a.toNNReal) / 2
      have hr : 0 < r := half_pos (tsub_pos_of_lt hnn)
      have hv : (r : ℝ≥0∞) ∈ V := ⟨ENNReal.coe_pos.2 hr, ENNReal.coe_lt_top⟩
      have hle := (hab _ hv).2
      rw [← ENNReal.coe_toNNReal ha_lt.ne, ← ENNReal.coe_toNNReal hb_lt.ne,
        ← ENNReal.coe_add, ENNReal.coe_le_coe] at hle
      have : (b.toNNReal : ℝ) ≤ (a.toNNReal : ℝ) + ((b.toNNReal : ℝ) - (a.toNNReal : ℝ)) / 2 := by
        exact_mod_cast hle
      have hlt_real : (a.toNNReal : ℝ) < (b.toNNReal : ℝ) := hnn
      linarith
  · have hb_lt : b < ⊤ := lt_of_lt_of_le hgt le_top
    rcases eq_top_or_lt_top a with rfl | ha_lt
    · have hle := (hab 1 ⟨zero_lt_one, ENNReal.one_lt_top⟩).1
      have htop : b + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨hb_lt, ENNReal.one_lt_top⟩
      exact not_lt_of_ge hle htop
    · have hnn : b.toNNReal < a.toNNReal := (ENNReal.toNNReal_lt_toNNReal hb_lt.ne ha_lt.ne).2 hgt
      let r : ℝ≥0 := (a.toNNReal - b.toNNReal) / 2
      have hr : 0 < r := half_pos (tsub_pos_of_lt hnn)
      have hv : (r : ℝ≥0∞) ∈ V := ⟨ENNReal.coe_pos.2 hr, ENNReal.coe_lt_top⟩
      have hle := (hab _ hv).1
      rw [← ENNReal.coe_toNNReal ha_lt.ne, ← ENNReal.coe_toNNReal hb_lt.ne,
        ← ENNReal.coe_add, ENNReal.coe_le_coe] at hle
      have : (a.toNNReal : ℝ) ≤ (b.toNNReal : ℝ) + ((a.toNNReal : ℝ) - (b.toNNReal : ℝ)) / 2 := by
        exact_mod_cast hle
      have hlt_real : (b.toNNReal : ℝ) < (a.toNNReal : ℝ) := hnn
      linarith

/-- `FullLocallyConvexCone.ennreal` is sequentially symmetrically complete. -/
theorem isSymmConeComplete_ennreal :
    IsSymmConeComplete FullLocallyConvexCone.ennreal.zeroNhds Set.univ := by
  change IsSymmConeComplete {v : ℝ≥0∞ | 0 < v ∧ v < ⊤} Set.univ
  intro x _ hxc
  let V : Set ℝ≥0∞ := {v : ℝ≥0∞ | 0 < v ∧ v < ⊤}
  by_cases htop : ∃ᶠ n in Filter.atTop, x n = ⊤
  · refine ⟨⊤, trivial, fun v hv ↦ ?_⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 (hxc v hv)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hp
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hq
    let N := max N₁ N₂
    obtain ⟨n₀, hn₀_ge, hn₀_top⟩ := Filter.frequently_atTop.1 htop N
    refine Filter.eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
    have hmn := hpq (hN₁ m (le_trans (le_max_left _ _) hm))
      (hN₂ n₀ (le_trans (le_max_right _ _) hn₀_ge))
    dsimp only at hmn
    rw [mem_symmConeNhds_iff, hn₀_top] at hmn
    have hxm_top : x m = ⊤ := by
      by_contra hne
      have hlt : x m + v < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, hv.2⟩
      exact not_lt_of_ge hmn.2 hlt
    rw [hxm_top]
    exact self_mem_symmConeNhds (zero_le : (0 : ℝ≥0∞) ≤ v) ⊤
  · rw [Filter.not_frequently] at htop
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 htop
    let y : ℕ → ℝ := fun n ↦ (x (n + N₀)).toReal
    have hcauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let r : ℝ≥0 := ⟨ε / 2, le_of_lt (half_pos hε)⟩
      have hr : 0 < r := half_pos hε
      have hv : (r : ℝ≥0∞) ∈ V := ⟨ENNReal.coe_pos.2 hr, ENNReal.coe_lt_top⟩
      obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 (hxc _ hv)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hp
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hq
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hmn := hpq
        (hN₁ (m + N₀) (le_trans (le_max_left _ _) (le_add_of_le_of_nonneg hm (Nat.zero_le N₀))))
        (hN₂ (n + N₀) (le_trans (le_max_right _ _) (le_add_of_le_of_nonneg hn (Nat.zero_le N₀))))
      dsimp only at hmn
      rw [mem_symmConeNhds_iff] at hmn
      have hm_ne : x (m + N₀) ≠ ⊤ := hN₀ _ (Nat.le_add_left N₀ m)
      have hn_ne : x (n + N₀) ≠ ⊤ := hN₀ _ (Nat.le_add_left N₀ n)
      have h1 : y m ≤ y n + (r : ℝ) := by
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hn_ne, ENNReal.coe_ne_top⟩) hmn.1
        simpa [y, ENNReal.toReal_add hn_ne ENNReal.coe_ne_top] using this
      have h2 : y n ≤ y m + (r : ℝ) := by
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm_ne, ENNReal.coe_ne_top⟩) hmn.2
        simpa [y, ENNReal.toReal_add hm_ne ENNReal.coe_ne_top] using this
      rw [Real.dist_eq, abs_lt]
      have hr_lt : (r : ℝ) < ε := half_lt_self hε
      constructor <;> linarith
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_nonneg : 0 ≤ L :=
      ge_of_tendsto' hL fun _ ↦ ENNReal.toReal_nonneg
    refine ⟨ENNReal.ofReal L, trivial, fun v hv ↦ ?_⟩
    have hv_pos : 0 < v.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.ne
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hL v.toReal hv_pos)
    refine Filter.eventually_atTop.2 ⟨M + N₀, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    let m := M + d
    have hm_ge : M ≤ m := Nat.le_add_right M d
    rw [Nat.add_right_comm M N₀ d]
    have hdist := hM m hm_ge
    rw [Real.dist_eq, abs_lt] at hdist
    have hm_ne : x (m + N₀) ≠ ⊤ := hN₀ _ (Nat.le_add_left N₀ m)
    rw [mem_symmConeNhds_iff]
    refine ⟨?_, ?_⟩
    · have hreal : (x (m + N₀)).toReal ≤ L + v.toReal := by linarith [hdist.2]
      calc x (m + N₀) = ENNReal.ofReal (x (m + N₀)).toReal := (ENNReal.ofReal_toReal hm_ne).symm
        _ ≤ ENNReal.ofReal (L + v.toReal) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal L + ENNReal.ofReal v.toReal :=
            ENNReal.ofReal_add hL_nonneg (le_of_lt hv_pos)
        _ = ENNReal.ofReal L + v := by rw [ENNReal.ofReal_toReal hv.2.ne]
    · have hreal : L ≤ (x (m + N₀)).toReal + v.toReal := by linarith [hdist.1]
      calc ENNReal.ofReal L ≤ ENNReal.ofReal ((x (m + N₀)).toReal + v.toReal) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (x (m + N₀)).toReal + ENNReal.ofReal v.toReal :=
            ENNReal.ofReal_add ENNReal.toReal_nonneg (le_of_lt hv_pos)
        _ = x (m + N₀) + v := by
            rw [ENNReal.ofReal_toReal hm_ne, ENNReal.ofReal_toReal hv.2.ne]

/-! #### 6.3 The Extended Real Cone `ℝ ∪ {+∞}` -/

/-- Wrapper around `WithTop ℝ` modeling `ℝ ∪ {+∞}` as a preordered cone over `ℝ≥0`
(with `0 • ⊤ = 0` and `c • ⊤ = ⊤` for `c > 0`), avoiding orphan global instances on `WithTop`. -/
@[ext]
structure ExtendedRealCone where
  /-- The underlying element of `WithTop ℝ`. -/
  toWithTop : WithTop ℝ

namespace ExtendedRealCone

/-- Embed a finite real number into `ExtendedRealCone`. -/
def some (r : ℝ) : ExtendedRealCone := ⟨(r : WithTop ℝ)⟩

/-- The top element `+∞` of `ExtendedRealCone`. -/
def top : ExtendedRealCone := ⟨⊤⟩

/-- Case induction principle on `ExtendedRealCone` into finite reals and `+∞`. -/
@[elab_as_elim]
theorem induction_on {motive : ExtendedRealCone → Prop}
    (h_some : ∀ r : ℝ, motive (some r)) (h_top : motive top) (x : ExtendedRealCone) :
    motive x := by
  rcases x with ⟨_ | r⟩
  · exact h_top
  · exact h_some r

@[simp]
theorem some_inj {r s : ℝ} : some r = some s ↔ r = s := by
  simp [some, ExtendedRealCone.ext_iff]

@[simp]
theorem some_ne_top (r : ℝ) : some r ≠ top := by
  simp [some, top, ExtendedRealCone.ext_iff]

@[simp]
theorem top_ne_some (r : ℝ) : top ≠ some r :=
  (some_ne_top r).symm

instance : PartialOrder ExtendedRealCone where
  le a b := a.toWithTop ≤ b.toWithTop
  lt a b := a.toWithTop < b.toWithTop
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ExtendedRealCone.ext (le_antisymm h₁ h₂)

@[simp]
theorem some_le_some_iff {r s : ℝ} : some r ≤ some s ↔ r ≤ s :=
  WithTop.coe_le_coe

@[simp]
theorem some_lt_some_iff {r s : ℝ} : some r < some s ↔ r < s :=
  WithTop.coe_lt_coe

@[simp]
theorem le_top (x : ExtendedRealCone) : x ≤ top :=
  OrderTop.le_top x.toWithTop

@[simp]
theorem not_top_le_some (r : ℝ) : ¬ top ≤ some r := by
  change ¬ (⊤ : WithTop ℝ) ≤ (r : WithTop ℝ)
  simp

@[simp]
theorem some_lt_top (r : ℝ) : some r < top :=
  WithTop.coe_lt_top r

instance : Zero ExtendedRealCone where
  zero := some (0 : ℝ)

noncomputable instance : Add ExtendedRealCone where
  add a b := ⟨a.toWithTop + b.toWithTop⟩

noncomputable instance : AddCommMonoid ExtendedRealCone where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_assoc a b c := ExtendedRealCone.ext (add_assoc a.toWithTop b.toWithTop c.toWithTop)
  zero_add a := ExtendedRealCone.ext (zero_add a.toWithTop)
  add_zero a := ExtendedRealCone.ext (add_zero a.toWithTop)
  add_comm a b := ExtendedRealCone.ext (add_comm a.toWithTop b.toWithTop)

@[simp]
theorem zero_eq_some : (0 : ExtendedRealCone) = some 0 := rfl

@[simp]
theorem some_add_some (r s : ℝ) : some r + some s = some (r + s) :=
  ExtendedRealCone.ext (WithTop.coe_add r s).symm

@[simp]
theorem top_add (x : ExtendedRealCone) : top + x = top :=
  ExtendedRealCone.ext (WithTop.top_add x.toWithTop)

@[simp]
theorem add_top (x : ExtendedRealCone) : x + top = top :=
  ExtendedRealCone.ext (WithTop.add_top x.toWithTop)

noncomputable instance : SMul ℝ≥0 ExtendedRealCone where
  smul c x :=
    if c = 0 then 0
    else match x.toWithTop with
      | ⊤ => top
      | (r : ℝ) => some ((c : ℝ) * r)

theorem zero_smul_eq (x : ExtendedRealCone) : (0 : ℝ≥0) • x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

@[simp]
theorem smul_top_of_pos {c : ℝ≥0} (hc : 0 < c) : c • top = top :=
  ite_eq_right_iff.mpr fun h ↦ (hc.ne' h).elim

@[simp]
theorem smul_some_of_pos {c : ℝ≥0} (hc : 0 < c) (r : ℝ) :
    c • some r = some ((c : ℝ) * r) :=
  ite_eq_right_iff.mpr fun h ↦ (hc.ne' h).elim

noncomputable instance : Module ℝ≥0 ExtendedRealCone where
  one_smul x := by
    induction x using induction_on with
    | h_some r => rw [smul_some_of_pos zero_lt_one, NNReal.coe_one, one_mul]
    | h_top => exact smul_top_of_pos zero_lt_one
  mul_smul c₁ c₂ x := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c₁) with rfl | hc₁
    · simp [zero_smul_eq]
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c₂) with rfl | hc₂
      · simp [zero_smul_eq, smul_some_of_pos hc₁]
      · have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
        induction x using induction_on with
        | h_some r => simp [smul_some_of_pos, hc, hc₁, hc₂, mul_assoc]
        | h_top => simp [smul_top_of_pos, hc, hc₁, hc₂]
  smul_zero c := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc
    · simp [zero_smul_eq]
    · simp [smul_some_of_pos hc]
  smul_add c x y := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc
    · simp [zero_smul_eq]
    · induction x using induction_on with
      | h_some r =>
        induction y using induction_on with
        | h_some s => simp [smul_some_of_pos hc, mul_add]
        | h_top => simp [smul_top_of_pos hc]
      | h_top =>
        induction y using induction_on with
        | h_some s => simp [smul_top_of_pos hc]
        | h_top => simp [smul_top_of_pos hc]
  add_smul c₁ c₂ x := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c₁) with rfl | hc₁
    · simp only [zero_add, zero_smul_eq]
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c₂) with rfl | hc₂
      · simp only [add_zero, zero_smul_eq]
      · have hc : 0 < c₁ + c₂ := add_pos hc₁ hc₂
        induction x using induction_on with
        | h_some r => simp [smul_some_of_pos, hc, hc₁, hc₂, add_mul]
        | h_top => simp [smul_top_of_pos, hc, hc₁, hc₂]
  zero_smul := zero_smul_eq

instance : IsPreorderedCone ExtendedRealCone where
  add_le_add_right a b c h := by
    induction a using induction_on with
    | h_some r₁ =>
      induction b using induction_on with
      | h_some r₂ =>
        induction c using induction_on with
        | h_some r₃ =>
          simp only [some_add_some, some_le_some_iff] at h ⊢
          linarith
        | h_top => simp
      | h_top =>
        induction c using induction_on with
        | h_some r₃ => simp
        | h_top => simp
    | h_top =>
      induction b using induction_on with
      | h_some r₂ => exact False.elim (not_top_le_some r₂ h)
      | h_top => simp
  smul_le_smul_of_nonneg c a b h := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc
    · simp
    · induction a using induction_on with
      | h_some r₁ =>
        induction b using induction_on with
        | h_some r₂ =>
          simp only [smul_some_of_pos hc, some_le_some_iff] at h ⊢
          exact mul_le_mul_of_nonneg_left h c.coe_nonneg
        | h_top => simp [smul_top_of_pos hc]
      | h_top =>
        induction b using induction_on with
        | h_some r₂ => exact False.elim (not_top_le_some r₂ h)
        | h_top => simp

end ExtendedRealCone

/-- The extended real cone `ExtendedRealCone` (`ℝ ∪ {+∞}`) as a full locally convex cone with
`zeroNhds = {v : ExtendedRealCone | ∃ r : ℝ, 0 < r ∧ v = ExtendedRealCone.some r}`. -/
noncomputable def FullLocallyConvexCone.extendedReal : FullLocallyConvexCone.{0} where
  Carrier := ExtendedRealCone
  zeroNhds := {v : ExtendedRealCone | ∃ r : ℝ, 0 < r ∧ v = ExtendedRealCone.some r}
  isAbstractZeroNhds :=
    { zero_lt := by
        rintro _ ⟨r, hr, rfl⟩
        exact ExtendedRealCone.some_lt_some_iff.2 hr
      directed_le := by
        rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
        exact ⟨ExtendedRealCone.some (min r₁ r₂),
          ⟨min r₁ r₂, lt_min hr₁ hr₂, rfl⟩,
          ExtendedRealCone.some_le_some_iff.2 (min_le_left r₁ r₂),
          ExtendedRealCone.some_le_some_iff.2 (min_le_right r₁ r₂)⟩
      add_mem := by
        rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ + r₂, add_pos hr₁ hr₂, ExtendedRealCone.some_add_some r₁ r₂⟩
      smul_mem := by
        rintro _ ⟨r, hr, rfl⟩ c hc
        exact ⟨(c : ℝ) * r, mul_pos hc hr, ExtendedRealCone.smul_some_of_pos hc r⟩ }
  lower_bounded := by
    intro a
    induction a using ExtendedRealCone.induction_on with
    | h_some x =>
      rintro _ ⟨r, hr, rfl⟩
      let ρ : ℝ≥0 := ⟨max 1 ((-x) / r), le_trans zero_le_one (le_max_left _ _)⟩
      have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨ρ, hρ, ?_⟩
      rw [ExtendedRealCone.smul_some_of_pos hρ, ExtendedRealCone.some_add_some,
        ExtendedRealCone.zero_eq_some, ExtendedRealCone.some_le_some_iff]
      have hmul : -x ≤ (ρ : ℝ) * r := (div_le_iff₀ hr).1 (le_max_right _ _)
      linarith
    | h_top =>
      rintro _ ⟨r, _, rfl⟩
      refine ⟨1, zero_lt_one, ?_⟩
      simp

/-- `FullLocallyConvexCone.extendedReal` is separated. -/
theorem isSeparatedFullCone_extendedReal :
    IsSeparatedFullCone FullLocallyConvexCone.extendedReal := by
  change IsSeparatedCone {v : ExtendedRealCone | ∃ r : ℝ, 0 < r ∧ v = ExtendedRealCone.some r}
    Set.univ
  intro a _ b _ hcl
  let V : Set ExtendedRealCone :=
    {v : ExtendedRealCone | ∃ r : ℝ, 0 < r ∧ v = ExtendedRealCone.some r}
  have hab : ∀ v ∈ V, a ≤ b + v ∧ b ≤ a + v := by
    intro v hv
    have hb_mem : b ∈ coneClosure V a := by
      rw [hcl]
      exact mem_coneClosure_iff.2 fun u hu ↦ by
        have hu0 : (0 : ExtendedRealCone) ≤ u :=
          le_of_lt (FullLocallyConvexCone.extendedReal.isAbstractZeroNhds.zero_lt u hu)
        have h1 := IsPreorderedCone.add_le_add_right 0 u b hu0
        rwa [zero_add, add_comm] at h1
    have ha_mem : a ∈ coneClosure V b := by
      rw [← hcl]
      exact mem_coneClosure_iff.2 fun u hu ↦ by
        have hu0 : (0 : ExtendedRealCone) ≤ u :=
          le_of_lt (FullLocallyConvexCone.extendedReal.isAbstractZeroNhds.zero_lt u hu)
        have h1 := IsPreorderedCone.add_le_add_right 0 u a hu0
        rwa [zero_add, add_comm] at h1
    exact ⟨mem_coneClosure_iff.1 ha_mem v hv, mem_coneClosure_iff.1 hb_mem v hv⟩
  induction a using ExtendedRealCone.induction_on with
  | h_some x =>
    induction b using ExtendedRealCone.induction_on with
    | h_some y =>
      by_contra hne
      have hxy : x ≠ y := fun h ↦ hne (congrArg ExtendedRealCone.some h)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hv : ExtendedRealCone.some ((y - x) / 2) ∈ V :=
          ⟨(y - x) / 2, half_pos (sub_pos.2 hlt), rfl⟩
        have hle := (hab _ hv).2
        rw [ExtendedRealCone.some_add_some, ExtendedRealCone.some_le_some_iff] at hle
        linarith
      · have hv : ExtendedRealCone.some ((x - y) / 2) ∈ V :=
          ⟨(x - y) / 2, half_pos (sub_pos.2 hgt), rfl⟩
        have hle := (hab _ hv).1
        rw [ExtendedRealCone.some_add_some, ExtendedRealCone.some_le_some_iff] at hle
        linarith
    | h_top =>
      exfalso
      have hle := (hab (ExtendedRealCone.some 1) ⟨1, zero_lt_one, rfl⟩).2
      rw [ExtendedRealCone.some_add_some] at hle
      exact ExtendedRealCone.not_top_le_some (x + 1) hle
  | h_top =>
    induction b using ExtendedRealCone.induction_on with
    | h_some y =>
      exfalso
      have hle := (hab (ExtendedRealCone.some 1) ⟨1, zero_lt_one, rfl⟩).1
      rw [ExtendedRealCone.some_add_some] at hle
      exact ExtendedRealCone.not_top_le_some (y + 1) hle
    | h_top => rfl

/-- `FullLocallyConvexCone.extendedReal` is sequentially symmetrically complete. -/
theorem isSymmConeComplete_extendedReal :
    IsSymmConeComplete FullLocallyConvexCone.extendedReal.zeroNhds Set.univ := by
  change IsSymmConeComplete
    {v : ExtendedRealCone | ∃ r : ℝ, 0 < r ∧ v = ExtendedRealCone.some r} Set.univ
  intro x _ hxc
  let V : Set ExtendedRealCone :=
    {v : ExtendedRealCone | ∃ r : ℝ, 0 < r ∧ v = ExtendedRealCone.some r}
  by_cases htop : ∃ᶠ n in Filter.atTop, x n = ExtendedRealCone.top
  · refine ⟨ExtendedRealCone.top, trivial, fun v hv ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := hv
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 (hxc _ ⟨r, hr, rfl⟩)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hp
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hq
    let N := max N₁ N₂
    obtain ⟨n₀, hn₀_ge, hn₀_top⟩ := Filter.frequently_atTop.1 htop N
    refine Filter.eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
    have hmn := hpq (hN₁ m (le_trans (le_max_left _ _) hm))
      (hN₂ n₀ (le_trans (le_max_right _ _) hn₀_ge))
    dsimp only at hmn
    rw [mem_symmConeNhds_iff, hn₀_top] at hmn
    have hxm_top : x m = ExtendedRealCone.top := by
      induction hx_eq : x m using ExtendedRealCone.induction_on with
      | h_some s =>
        have hle := hmn.2
        rw [hx_eq, ExtendedRealCone.some_add_some] at hle
        exact False.elim (ExtendedRealCone.not_top_le_some (s + r) hle)
      | h_top => rfl
    rw [hxm_top]
    exact self_mem_symmConeNhds (ExtendedRealCone.some_le_some_iff.2 (le_of_lt hr))
      ExtendedRealCone.top
  · rw [Filter.not_frequently] at htop
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 htop
    let y : ℕ → ℝ := fun n ↦ (x (n + N₀)).toWithTop.untopD 0
    have hy_eq : ∀ n, x (n + N₀) = ExtendedRealCone.some (y n) := by
      intro n
      have hne := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      induction hx_eq : x (n + N₀) using ExtendedRealCone.induction_on with
      | h_some s => simp [y, hx_eq, ExtendedRealCone.some]
      | h_top => exact False.elim (hne hx_eq)
    have hcauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hv : ExtendedRealCone.some (ε / 2) ∈ V := ⟨ε / 2, half_pos hε, rfl⟩
      obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 (hxc _ hv)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hp
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hq
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hmn := hpq
        (hN₁ (m + N₀) (le_trans (le_max_left _ _) (le_add_of_le_of_nonneg hm (Nat.zero_le N₀))))
        (hN₂ (n + N₀) (le_trans (le_max_right _ _) (le_add_of_le_of_nonneg hn (Nat.zero_le N₀))))
      dsimp only at hmn
      rw [mem_symmConeNhds_iff, hy_eq m, hy_eq n, ExtendedRealCone.some_add_some,
        ExtendedRealCone.some_add_some, ExtendedRealCone.some_le_some_iff,
        ExtendedRealCone.some_le_some_iff] at hmn
      rw [Real.dist_eq, abs_lt]
      have hr_lt : ε / 2 < ε := half_lt_self hε
      constructor <;> linarith [hmn.1, hmn.2]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨ExtendedRealCone.some L, trivial, fun v hv ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := hv
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hL r hr)
    refine Filter.eventually_atTop.2 ⟨M + N₀, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    let m := M + d
    have hm_ge : M ≤ m := Nat.le_add_right M d
    rw [Nat.add_right_comm M N₀ d]
    have hdist := hM m hm_ge
    rw [Real.dist_eq, abs_lt] at hdist
    rw [mem_symmConeNhds_iff, hy_eq m, ExtendedRealCone.some_add_some,
      ExtendedRealCone.some_add_some, ExtendedRealCone.some_le_some_iff,
      ExtendedRealCone.some_le_some_iff]
    constructor <;> linarith [hdist.1, hdist.2]

end ConcreteInstances

end ConvexCone
