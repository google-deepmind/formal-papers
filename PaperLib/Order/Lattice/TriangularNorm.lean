module

public import Mathlib.Topology.UnitInterval

/-!
# Triangular Norms, Triangular Conorms, and De Morgan Duality

This module develops the axiomatic foundations of triangular norms (t-norms), triangular conorms
(s-norms), their boundary and monotonicity laws, pointwise dominance partial orders, and the
order-reversing De Morgan duality isomorphism on the real unit interval $[0, 1]$.

## Main declarations

- `IsTNorm`, `IsSNorm`: characteristic predicates for triangular norms and triangular conorms on
  `unitInterval`.
- `TNorm`, `SNorm`: bundled structures of triangular norms and triangular conorms on
  `unitInterval`, equipped with `PartialOrder` instances for pointwise dominance.
- `IsDualTSNorm`, `TNorm.toSNorm`, `SNorm.toTNorm`, `TNorm.dualEquiv`, `TNorm.dualOrderIso`:
  De Morgan duality relation $S(x, y) = 1 - T(1 - x, 1 - y)$ and canonical order-reversing
  isomorphism `TNorm ≃o SNormᵒᵈ`.

## References

* Delavar Varasteh Tafti, Mahdi Azhini, *Bounded linear operators in PN-spaces*,
  arXiv:1807.02767 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

section TNormDefs

open unitInterval

/-- A binary operation $T : [0, 1] \to [0, 1] \to [0, 1]$ is a triangular norm (t-norm) if it is
associative, commutative, non-decreasing in both arguments, and has $1$ as a left neutral
element ($T(1, x) = x$ for all $x \in [0, 1]$). -/
def IsTNorm (T : unitInterval → unitInterval → unitInterval) : Prop :=
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y, T x y = T y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
  (∀ x, T 1 x = x)

/-- Definitional unfolding of `IsTNorm`. -/
@[simp, grind =]
lemma isTNorm_iff {T : unitInterval → unitInterval → unitInterval} : IsTNorm T ↔
      (∀ x y z, T (T x y) z = T x (T y z)) ∧
      (∀ x y, T x y = T y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
      (∀ x, T 1 x = x) := Iff.rfl

/-- A binary operation $S : [0, 1] \to [0, 1] \to [0, 1]$ is a triangular conorm (s-norm) if it is
associative, commutative, non-decreasing in both arguments, and has $0$ as a left neutral
element ($S(0, x) = x$ for all $x \in [0, 1]$). -/
def IsSNorm (S : unitInterval → unitInterval → unitInterval) : Prop :=
  (∀ x y z, S (S x y) z = S x (S y z)) ∧
  (∀ x y, S x y = S y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
  (∀ x, S 0 x = x)

/-- Definitional unfolding of `IsSNorm`. -/
@[simp, grind =]
lemma isSNorm_iff {S : unitInterval → unitInterval → unitInterval} : IsSNorm S ↔
      (∀ x y z, S (S x y) z = S x (S y z)) ∧
      (∀ x y, S x y = S y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
      (∀ x, S 0 x = x) := Iff.rfl

/-- Bundled structure of a triangular norm (t-norm) on the unit interval $[0, 1]$. -/
structure TNorm where
  /-- The underlying binary operation $[0, 1] \to [0, 1] \to [0, 1]$. -/
  toFun : unitInterval → unitInterval → unitInterval
  /-- Associativity of the t-norm: $T(T(x, y), z) = T(x, T(y, z))$. -/
  assoc' : ∀ x y z, toFun (toFun x y) z = toFun x (toFun y z)
  /-- Commutativity of the t-norm: $T(x, y) = T(y, x)$. -/
  comm' : ∀ x y, toFun x y = toFun y x
  /-- Monotonicity of the t-norm in both arguments. -/
  mono' : ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → toFun x₁ y₁ ≤ toFun x₂ y₂
  /-- Boundary condition: $T(1, x) = x$ for all $x \in [0, 1]$. -/
  one_left' : ∀ x, toFun 1 x = x

namespace TNorm

/-- Underlying curried binary function of a bundled triangular norm on $[0, 1]$. -/
@[coe]
def coeFn (T : TNorm) : unitInterval → unitInterval → unitInterval := T.toFun

/-- Coercion of a bundled triangular norm to a binary function on $[0, 1]$. -/
instance instCoeFun : CoeFun TNorm (fun _ ↦ unitInterval → unitInterval → unitInterval) where
  coe := coeFn

/-- The raw `TNorm.toFun` projection of a bundled triangular norm agrees with its function
coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (T : TNorm) : T.toFun = ⇑T := (rfl)

/-- Two bundled triangular norms are equal iff they agree on all pairs in $[0, 1]$. -/
@[ext]
lemma ext {T₁ T₂ : TNorm} (h : ∀ x y, T₁ x y = T₂ x y) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; funext x y; exact h x y

/-- Every bundled `TNorm` satisfies the predicate `IsTNorm`. -/
lemma isTNorm (T : TNorm) : IsTNorm T := ⟨T.assoc', T.comm', T.mono', T.one_left'⟩

/-- Construct a bundled `TNorm` from a binary operation satisfying `IsTNorm`. -/
def ofIsTNorm (f : unitInterval → unitInterval → unitInterval) (hf : IsTNorm f) : TNorm where
  toFun := f
  assoc' := hf.1
  comm' := hf.2.1
  mono' := hf.2.2.1
  one_left' := hf.2.2.2

/-- Evaluating `TNorm.ofIsTNorm` recovers the underlying binary operation. -/
@[simp, grind =]
lemma ofIsTNorm_apply (f : unitInterval → unitInterval → unitInterval) (hf : IsTNorm f)
    (x y : unitInterval) : ofIsTNorm f hf x y = f x y := rfl

/-- Associativity of a bundled triangular norm: $T(T(x, y), z) = T(x, T(y, z))$. -/
lemma assoc (T : TNorm) (x y z : unitInterval) : T (T x y) z = T x (T y z) := T.assoc' x y z

/-- Commutativity of a bundled triangular norm: $T(x, y) = T(y, x)$. -/
lemma comm (T : TNorm) (x y : unitInterval) : T x y = T y x := T.comm' x y

/-- Joint monotonicity of a bundled triangular norm in both arguments. -/
lemma mono (T : TNorm) {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    T x₁ y₁ ≤ T x₂ y₂ := T.mono' hx hy

/-- A t-norm $T$ is non-decreasing in its first argument. -/
lemma mono_left (T : TNorm) (y : unitInterval) : Monotone (fun x ↦ T x y) :=
  fun _ _ hx ↦ T.mono hx le_rfl

/-- A t-norm $T$ is non-decreasing in its second argument. -/
lemma mono_right (T : TNorm) (x : unitInterval) : Monotone (fun y ↦ T x y) :=
  fun _ _ hy ↦ T.mono le_rfl hy

/-- Left boundary condition for a t-norm: $T(1, x) = x$. -/
@[simp, grind =]
lemma one_left (T : TNorm) (x : unitInterval) : T 1 x = x := T.one_left' x

/-- Right boundary condition for a t-norm: $T(x, 1) = x$. -/
@[simp, grind =]
lemma one_right (T : TNorm) (x : unitInterval) : T x 1 = x := by rw [T.comm, T.one_left]

/-- A t-norm is bounded above by its second argument: $T(x, y) \le y$. -/
lemma le_right (T : TNorm) (x y : unitInterval) : T x y ≤ y := by
  calc
    T x y ≤ T 1 y := T.mono (le_one x) le_rfl
    _ = y := T.one_left y

/-- A t-norm is bounded above by its first argument: $T(x, y) \le x$. -/
lemma le_left (T : TNorm) (x y : unitInterval) : T x y ≤ x := by
  calc
    T x y ≤ T x 1 := T.mono le_rfl (le_one y)
    _ = x := T.one_right x

/-- Every t-norm is bounded above by the minimum of its arguments: $T(x, y) \le \min(x, y)$. -/
lemma le_min (T : TNorm) (x y : unitInterval) : T x y ≤ min x y :=
  le_min_iff.mpr ⟨T.le_left x y, T.le_right x y⟩

/-- Zero is a left absorbing element for any t-norm: $T(0, x) = 0$. -/
@[simp, grind =]
lemma zero_left (T : TNorm) (x : unitInterval) : T 0 x = 0 := le_antisymm (T.le_left 0 x) (nonneg _)

/-- Zero is a right absorbing element for any t-norm: $T(x, 0) = 0$. -/
@[simp, grind =]
lemma zero_right (T : TNorm) (x : unitInterval) : T x 0 = 0 :=
  le_antisymm (T.le_right x 0) (nonneg _)

/-- For any t-norm $T$, $T(x, y) = 1$ if and only if $x = 1$ and $y = 1$. -/
@[simp]
lemma eq_one_iff (T : TNorm) {x y : unitInterval} : T x y = 1 ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, T.one_left]⟩
  · exact le_antisymm (le_one x) (h ▸ T.le_left x y)
  · exact le_antisymm (le_one y) (h ▸ T.le_right x y)

/-- Pointwise dominance partial order on triangular norms: $T_1 \le T_2$ if and only if
$T_1(x, y) \le T_2(x, y)$ for all $x, y \in [0, 1]$. -/
instance instPartialOrder : PartialOrder TNorm where
  le T₁ T₂ := ∀ x y, T₁ x y ≤ T₂ x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := le_trans (h₁₂ x y) (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y)

/-- A t-norm $T_1$ is weaker than $T_2$ ($T_1 \le T_2$) iff $T_1(x, y) \le T_2(x, y)$ for all
$x, y \in [0, 1]$. -/
lemma le_def {T₁ T₂ : TNorm} : T₁ ≤ T₂ ↔ ∀ x y, T₁ x y ≤ T₂ x y := Iff.rfl

end TNorm

/-- Bundled structure of a triangular conorm (s-norm) on the unit interval $[0, 1]$. -/
structure SNorm where
  /-- The underlying binary operation $[0, 1] \to [0, 1] \to [0, 1]$. -/
  toFun : unitInterval → unitInterval → unitInterval
  /-- Associativity of the s-norm: $S(S(x, y), z) = S(x, S(y, z))$. -/
  assoc' : ∀ x y z, toFun (toFun x y) z = toFun x (toFun y z)
  /-- Commutativity of the s-norm: $S(x, y) = S(y, x)$. -/
  comm' : ∀ x y, toFun x y = toFun y x
  /-- Monotonicity of the s-norm in both arguments. -/
  mono' : ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → toFun x₁ y₁ ≤ toFun x₂ y₂
  /-- Boundary condition: $S(0, x) = x$ for all $x \in [0, 1]$. -/
  zero_left' : ∀ x, toFun 0 x = x

namespace SNorm

/-- Underlying curried binary function of a bundled triangular conorm on $[0, 1]$. -/
@[coe]
def coeFn (S : SNorm) : unitInterval → unitInterval → unitInterval := S.toFun

/-- Coercion of a bundled triangular conorm to a binary function on $[0, 1]$. -/
instance instCoeFun : CoeFun SNorm (fun _ ↦ unitInterval → unitInterval → unitInterval) where
  coe := coeFn

/-- The raw `SNorm.toFun` projection of a bundled triangular conorm agrees with its function
coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (S : SNorm) : S.toFun = ⇑S := (rfl)

/-- Two bundled triangular conorms are equal iff they agree on all pairs in $[0, 1]$. -/
@[ext]
lemma ext {S₁ S₂ : SNorm} (h : ∀ x y, S₁ x y = S₂ x y) : S₁ = S₂ := by
  cases S₁; cases S₂; congr; funext x y; exact h x y

/-- Every bundled `SNorm` satisfies the predicate `IsSNorm`. -/
lemma isSNorm (S : SNorm) : IsSNorm S := ⟨S.assoc', S.comm', S.mono', S.zero_left'⟩

/-- Construct a bundled `SNorm` from a binary operation satisfying `IsSNorm`. -/
def ofIsSNorm (f : unitInterval → unitInterval → unitInterval) (hf : IsSNorm f) : SNorm where
  toFun := f
  assoc' := hf.1
  comm' := hf.2.1
  mono' := hf.2.2.1
  zero_left' := hf.2.2.2

/-- Evaluating `SNorm.ofIsSNorm` recovers the underlying binary operation. -/
@[simp, grind =]
lemma ofIsSNorm_apply (f : unitInterval → unitInterval → unitInterval) (hf : IsSNorm f)
    (x y : unitInterval) : ofIsSNorm f hf x y = f x y := rfl

/-- Associativity of a bundled triangular conorm: $S(S(x, y), z) = S(x, S(y, z))$. -/
lemma assoc (S : SNorm) (x y z : unitInterval) : S (S x y) z = S x (S y z) := S.assoc' x y z

/-- Commutativity of a bundled triangular conorm: $S(x, y) = S(y, x)$. -/
lemma comm (S : SNorm) (x y : unitInterval) : S x y = S y x := S.comm' x y

/-- Joint monotonicity of a bundled triangular conorm in both arguments. -/
lemma mono (S : SNorm) {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    S x₁ y₁ ≤ S x₂ y₂ := S.mono' hx hy

/-- An s-norm $S$ is non-decreasing in its first argument. -/
lemma mono_left (S : SNorm) (y : unitInterval) : Monotone (fun x ↦ S x y) :=
  fun _ _ hx ↦ S.mono hx le_rfl

/-- An s-norm $S$ is non-decreasing in its second argument. -/
lemma mono_right (S : SNorm) (x : unitInterval) : Monotone (fun y ↦ S x y) :=
  fun _ _ hy ↦ S.mono le_rfl hy

/-- Left boundary condition for an s-norm: $S(0, x) = x$. -/
@[simp, grind =]
lemma zero_left (S : SNorm) (x : unitInterval) : S 0 x = x := S.zero_left' x

/-- Right boundary condition for an s-norm: $S(x, 0) = x$. -/
@[simp, grind =]
lemma zero_right (S : SNorm) (x : unitInterval) : S x 0 = x := by rw [S.comm, S.zero_left]

/-- An s-norm is bounded below by its second argument: $y \le S(x, y)$. -/
lemma right_le (S : SNorm) (x y : unitInterval) : y ≤ S x y := by
  calc
    y = S 0 y := (S.zero_left y).symm
    _ ≤ S x y := S.mono (nonneg x) le_rfl

/-- An s-norm is bounded below by its first argument: $x \le S(x, y)$. -/
lemma left_le (S : SNorm) (x y : unitInterval) : x ≤ S x y := by
  calc
    x = S x 0 := (S.zero_right x).symm
    _ ≤ S x y := S.mono le_rfl (nonneg y)

/-- Every s-norm is bounded below by the maximum of its arguments: $\max(x, y) \le S(x, y)$. -/
lemma max_le (S : SNorm) (x y : unitInterval) : max x y ≤ S x y :=
  max_le_iff.mpr ⟨S.left_le x y, S.right_le x y⟩

/-- One is a left absorbing element for any s-norm: $S(1, x) = 1$. -/
@[simp, grind =]
lemma one_left (S : SNorm) (x : unitInterval) : S 1 x = 1 := le_antisymm (le_one _) (S.left_le 1 x)

/-- One is a right absorbing element for any s-norm: $S(x, 1) = 1$. -/
@[simp, grind =]
lemma one_right (S : SNorm) (x : unitInterval) : S x 1 = 1 :=
  le_antisymm (le_one _) (S.right_le x 1)

/-- For any s-norm $S$, $S(x, y) = 0$ if and only if $x = 0$ and $y = 0$. -/
@[simp]
lemma eq_zero_iff (S : SNorm) {x y : unitInterval} : S x y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, S.zero_left]⟩
  · exact le_antisymm (h ▸ S.left_le x y) (nonneg x)
  · exact le_antisymm (h ▸ S.right_le x y) (nonneg y)

/-- Pointwise dominance partial order on triangular conorms: $S_1 \le S_2$ if and only if
$S_1(x, y) \le S_2(x, y)$ for all $x, y \in [0, 1]$. -/
instance instPartialOrder : PartialOrder SNorm where
  le S₁ S₂ := ∀ x y, S₁ x y ≤ S₂ x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := le_trans (h₁₂ x y) (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y)

/-- An s-norm $S_1$ is weaker than $S_2$ ($S_1 \le S_2$) iff $S_1(x, y) \le S_2(x, y)$ for all
$x, y \in [0, 1]$. -/
lemma le_def {S₁ S₂ : SNorm} : S₁ ≤ S₂ ↔ ∀ x y, S₁ x y ≤ S₂ x y := Iff.rfl

end SNorm

end TNormDefs

section Duality

open unitInterval

/-- Two binary operations $T, S : [0, 1] \to [0, 1] \to [0, 1]$ are De Morgan dual if
$S(x, y) = 1 - T(1 - x, 1 - y)$ for all $x, y \in [0, 1]$, expressed via the order-reversing
involution $\sigma(x) = 1 - x$ on `unitInterval`. -/
def IsDualTSNorm (T S : unitInterval → unitInterval → unitInterval) : Prop :=
  ∀ x y, S x y = σ (T (σ x) (σ y))

/-- Definitional unfolding of `IsDualTSNorm`. -/
@[simp, grind =]
lemma isDualTSNorm_iff {T S : unitInterval → unitInterval → unitInterval} :
    IsDualTSNorm T S ↔ ∀ x y, S x y = σ (T (σ x) (σ y)) := Iff.rfl

/-- Characterization of `IsDualTSNorm` in terms of real values:
$S(x, y) = 1 - T(1 - x, 1 - y)$ for all $x, y \in [0, 1]$. -/
lemma isDualTSNorm_iff_coe {T S : unitInterval → unitInterval → unitInterval} :
    IsDualTSNorm T S ↔ ∀ x y, (S x y : ℝ) = 1 - (T (σ x) (σ y) : ℝ) := by
  simp only [IsDualTSNorm, Subtype.ext_iff, coe_symm_eq]

/-- Symmetry of the duality relation between $T$ and $S$: $S(x, y) = 1 - T(1 - x, 1 - y)$ for all
$x, y$ if and only if $T(x, y) = 1 - S(1 - x, 1 - y)$ for all $x, y$. -/
lemma isDualTSNorm_comm {T S : unitInterval → unitInterval → unitInterval} :
    IsDualTSNorm T S ↔ IsDualTSNorm S T := by
  refine ⟨?_, ?_⟩ <;> exact fun h x y ↦ by rw [h (σ x) (σ y), symm_symm, symm_symm, symm_symm]

namespace unitInterval

/-- The involution $\sigma(x) = 1 - x$ swaps `min` and `max`:
$\sigma(\min(x, y)) = \max(\sigma(x), \sigma(y))$. -/
lemma symm_min (x y : unitInterval) : σ (min x y) = max (σ x) (σ y) := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_left (symm_le_symm.mpr hxy)]
  · rw [min_eq_right hyx, max_eq_right (symm_le_symm.mpr hyx)]

/-- The involution $\sigma(x) = 1 - x$ swaps `max` and `min`:
$\sigma(\max(x, y)) = \min(\sigma(x), \sigma(y))$. -/
lemma symm_max (x y : unitInterval) : σ (max x y) = min (σ x) (σ y) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_right (symm_le_symm.mpr hxy)]
  · rw [max_eq_left hyx, min_eq_left (symm_le_symm.mpr hyx)]

/-- The maximum of two elements in $[0, 1]$ equals $1$ iff at least one equals $1$. -/
lemma max_eq_one_iff {x y : unitInterval} : max x y = 1 ↔ x = 1 ∨ y = 1 := by
  refine ⟨fun h ↦ (max_choice x y).imp (·.symm.trans h) (·.symm.trans h), ?_⟩
  rintro (rfl | rfl)
  · exact max_eq_left le_one'
  · exact max_eq_right le_one'

/-- The minimum of two elements in $[0, 1]$ equals $0$ iff at least one equals $0$. -/
lemma min_eq_zero_iff {x y : unitInterval} : min x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ (min_choice x y).imp (·.symm.trans h) (·.symm.trans h), ?_⟩
  rintro (rfl | rfl)
  · exact min_eq_left nonneg'
  · exact min_eq_right nonneg'

end unitInterval

namespace TNorm

/-- The dual s-norm associated with a t-norm $T$, defined by $T^*(x, y) = 1 - T(1 - x, 1 - y)$. -/
def toSNorm (T : TNorm) : SNorm where
  toFun x y := σ (T (σ x) (σ y))
  assoc' x y z := by simp only [symm_symm, T.assoc]
  comm' x y := by rw [T.comm]
  mono' _ _ _ _ hx hy :=
    symm_le_symm.mpr (T.mono (symm_le_symm.mpr hx) (symm_le_symm.mpr hy))
  zero_left' x := by simp only [symm_zero, T.one_left, symm_symm]

/-- Pointwise formula for the De Morgan dual s-norm `TNorm.toSNorm`. -/
@[simp, grind =]
lemma toSNorm_apply (T : TNorm) (x y : unitInterval) : T.toSNorm x y = σ (T (σ x) (σ y)) := rfl

/-- Every t-norm $T$ is De Morgan dual to `T.toSNorm`. -/
lemma isDualTSNorm_toSNorm (T : TNorm) : IsDualTSNorm T T.toSNorm := fun _ _ ↦ rfl

end TNorm

namespace SNorm

/-- The dual t-norm associated with an s-norm $S$, defined by $S^*(x, y) = 1 - S(1 - x, 1 - y)$. -/
def toTNorm (S : SNorm) : TNorm where
  toFun x y := σ (S (σ x) (σ y))
  assoc' x y z := by simp only [symm_symm, S.assoc]
  comm' x y := by rw [S.comm]
  mono' _ _ _ _ hx hy :=
    symm_le_symm.mpr (S.mono (symm_le_symm.mpr hx) (symm_le_symm.mpr hy))
  one_left' x := by simp only [symm_one, S.zero_left, symm_symm]

/-- Pointwise formula for the De Morgan dual t-norm `SNorm.toTNorm`. -/
@[simp, grind =]
lemma toTNorm_apply (S : SNorm) (x y : unitInterval) : S.toTNorm x y = σ (S (σ x) (σ y)) := rfl

/-- The dual t-norm `S.toTNorm` is De Morgan dual to $S$. -/
lemma isDualTSNorm_toTNorm (S : SNorm) : IsDualTSNorm S.toTNorm S :=
  fun x y ↦ by simp only [toTNorm_apply, symm_symm]

end SNorm

/-- Taking the dual s-norm and then the dual t-norm returns the original t-norm. -/
@[simp, grind =]
lemma TNorm.toTNorm_toSNorm (T : TNorm) : T.toSNorm.toTNorm = T := by
  ext x y; simp only [SNorm.toTNorm_apply, TNorm.toSNorm_apply, symm_symm]

/-- Taking the dual t-norm and then the dual s-norm returns the original s-norm. -/
@[simp, grind =]
lemma SNorm.toSNorm_toTNorm (S : SNorm) : S.toTNorm.toSNorm = S := by
  ext x y; simp only [TNorm.toSNorm_apply, SNorm.toTNorm_apply, symm_symm]

/-- Two norms $T : \mathrm{TNorm}$ and $S : \mathrm{SNorm}$ are dual if and only if
$S = T.\mathrm{toSNorm}$. -/
lemma isDualTSNorm_iff_eq_toSNorm {T : TNorm} {S : SNorm} :
    IsDualTSNorm T S ↔ S = T.toSNorm := ⟨fun h ↦ SNorm.ext h, fun h ↦ h ▸ T.isDualTSNorm_toSNorm⟩

/-- Two norms $T : \mathrm{TNorm}$ and $S : \mathrm{SNorm}$ are dual if and only if
$T = S.\mathrm{toTNorm}$. -/
lemma isDualTSNorm_iff_eq_toTNorm {T : TNorm} {S : SNorm} : IsDualTSNorm T S ↔ T = S.toTNorm := by
  rw [isDualTSNorm_comm]
  exact ⟨fun h ↦ TNorm.ext h, fun h ↦ h ▸ isDualTSNorm_comm.mp S.isDualTSNorm_toTNorm⟩

/-- The canonical duality equivalence between t-norms and s-norms. -/
def TNorm.dualEquiv : TNorm ≃ SNorm where
  toFun := TNorm.toSNorm
  invFun := SNorm.toTNorm
  left_inv := TNorm.toTNorm_toSNorm
  right_inv := SNorm.toSNorm_toTNorm

/-- Forward direction of `TNorm.dualEquiv`, sending $T$ to `T.toSNorm`. -/
@[simp, grind =]
lemma TNorm.dualEquiv_apply (T : TNorm) : TNorm.dualEquiv T = T.toSNorm := rfl

/-- Inverse direction of `TNorm.dualEquiv`, sending $S$ to `S.toTNorm`. -/
@[simp, grind =]
lemma TNorm.dualEquiv_symm_apply (S : SNorm) : TNorm.dualEquiv.symm S = S.toTNorm := rfl

/-- Duality reverses the "weaker than" order: $T_1 \le T_2 \iff T_2^* \le T_1^*$. -/
@[simp]
lemma TNorm.toSNorm_le_toSNorm_iff {T₁ T₂ : TNorm} : T₂.toSNorm ≤ T₁.toSNorm ↔ T₁ ≤ T₂ := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ symm_le_symm.mpr (h (σ x) (σ y))⟩
  have hxy := h (σ x) (σ y)
  simp only [toSNorm_apply, symm_symm, symm_le_symm] at hxy; exact hxy

/-- Duality on s-norms reverses the "weaker than" order: $S_1 \le S_2 \iff S_2^* \le S_1^*$. -/
@[simp]
lemma SNorm.toTNorm_le_toTNorm_iff {S₁ S₂ : SNorm} : S₂.toTNorm ≤ S₁.toTNorm ↔ S₁ ≤ S₂ := by
  rw [← TNorm.toSNorm_le_toSNorm_iff, toSNorm_toTNorm, toSNorm_toTNorm]

/-- The canonical order-reversing isomorphism between `TNorm` and `SNormᵒᵈ`. -/
def TNorm.dualOrderIso : TNorm ≃o SNormᵒᵈ where
  toEquiv := TNorm.dualEquiv.trans OrderDual.toDual
  map_rel_iff' := TNorm.toSNorm_le_toSNorm_iff

/-- Forward evaluation of `TNorm.dualOrderIso`. -/
@[simp, grind =]
lemma TNorm.dualOrderIso_apply (T : TNorm) :
    TNorm.dualOrderIso T = OrderDual.toDual T.toSNorm := rfl

/-- Inverse evaluation of `TNorm.dualOrderIso`. -/
@[simp, grind =]
lemma TNorm.dualOrderIso_symm_apply (S : SNorm) :
    TNorm.dualOrderIso.symm (OrderDual.toDual S) = S.toTNorm := rfl

end Duality

section Witnesses

open unitInterval

/-- Minimum on $[0, 1]$ satisfies `IsTNorm`. -/
lemma isTNorm_min : IsTNorm (min : unitInterval → unitInterval → unitInterval) :=
  ⟨min_assoc, min_comm, fun _ _ _ _ hx hy ↦ min_le_min hx hy, fun x ↦ min_eq_right (le_one x)⟩

/-- Multiplication on $[0, 1]$ satisfies `IsTNorm`. -/
lemma isTNorm_mul : IsTNorm ((· * ·) : unitInterval → unitInterval → unitInterval) :=
  ⟨mul_assoc, mul_comm, fun _ _ _ _ hx hy ↦ mul_le_mul hx hy (nonneg _) (nonneg _), one_mul⟩

/-- The constant-$0$ binary operation on $[0, 1]$ fails `IsTNorm`. -/
lemma not_isTNorm_const_zero : ¬ IsTNorm (fun _ _ : unitInterval ↦ (0 : unitInterval)) :=
  fun h ↦ zero_ne_one (h.2.2.2 1)

/-- Maximum on $[0, 1]$ satisfies `IsSNorm`. -/
lemma isSNorm_max : IsSNorm (max : unitInterval → unitInterval → unitInterval) :=
  ⟨max_assoc, max_comm, fun _ _ _ _ hx hy ↦ max_le_max hx hy, fun _ ↦ max_eq_right nonneg'⟩

/-- The constant-$1$ binary operation on $[0, 1]$ fails `IsSNorm`. -/
lemma not_isSNorm_const_one : ¬ IsSNorm (fun _ _ : unitInterval ↦ (1 : unitInterval)) :=
  fun h ↦ one_ne_zero (h.2.2.2 0)

/-- Minimum and maximum on $[0, 1]$ form a De Morgan dual pair. -/
lemma isDualTSNorm_min_max :
    IsDualTSNorm (min : unitInterval → unitInterval → unitInterval) max :=
  fun x y ↦ by rw [symm_min, symm_symm, symm_symm]

/-- Constant-$0$ operations on $[0, 1]$ are not De Morgan dual. -/
lemma not_isDualTSNorm_const_zero :
    ¬ IsDualTSNorm (fun _ _ : unitInterval ↦ (0 : unitInterval)) (fun _ _ ↦ 0) :=
  fun h ↦ zero_ne_one ((h 0 0).trans symm_zero)

namespace TNorm

/-- `TNorm` is nontrivial, witnessed by `min` and multiplication on $[0, 1]$. -/
instance instNontrivial : Nontrivial TNorm := by
  refine ⟨TNorm.ofIsTNorm min isTNorm_min, TNorm.ofIsTNorm (· * ·) isTNorm_mul, fun h ↦ ?_⟩
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu : (TNorm.ofIsTNorm min isTNorm_min u u : ℝ) =
      (TNorm.ofIsTNorm (· * ·) isTNorm_mul u u : ℝ) :=
    congrArg Subtype.val (congrFun₂ (congrArg TNorm.toFun h) u u)
  change min (1 / 2 : ℝ) (1 / 2) = (1 / 2 : ℝ) * (1 / 2) at hu
  norm_num at hu

end TNorm

namespace SNorm

/-- `SNorm` is nontrivial via De Morgan duality with `TNorm`. -/
instance instNontrivial : Nontrivial SNorm :=
  TNorm.dualEquiv.injective.nontrivial

end SNorm

end Witnesses
