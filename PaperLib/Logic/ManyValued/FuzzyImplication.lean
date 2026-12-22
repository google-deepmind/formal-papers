module

public import PaperLib.Logic.ManyValued.Aggregation

/-!
# Fuzzy Implications, Logical Axioms, Canonical Families, and Triangular-Norm Residua

This module develops fuzzy implications on `unitInterval`: `IsFuzzyImplication`, boundary laws,
the natural negation $N_I(x) = I(x, 0)$, the bundled type `FuzzyImplication` with its pointwise
`BoundedOrder`, logical postulates (left neutrality, identity, exchange, contraposition, ordering)
and their algebraic deductions, the eight canonical fuzzy implications, and the axiom profiles of
triangular-norm residua $R_T$.

## Main declarations

- `IsFuzzyImplication`, `FuzzyImplication`, `naturalNegation`: fuzzy implications on
  `unitInterval`, pointwise `BoundedOrder` (`FuzzyImplication.{botImp,topImp}`), and natural
  negations.
- `HasLeftNeutrality`, `HasIdentityPrinciple`, `HasExchangePrinciple`, `HasContraposition`,
  `HasLeftContraposition`, `HasRightContraposition`, `HasOrderingProperty`: logical postulates,
  `hasContraposition_tfae`, and deduction of `IsFuzzyImplication` from exchange and ordering.
- `TNorm.isFuzzyImplication_resid`, `TNorm.{resid_godel,resid_lukasiewicz,resid_product}`,
  `TNorm.{resid_nilpotentMin_eq_fodorImplication,resid_drastic}`: residuum $R_T$ as a fuzzy
  implication and identification of the five canonical $R$-implications.
- `godelImplication`, `lukasiewiczImplication`, `goguenImplication`, `kleeneDienesImplication`,
  `reichenbachImplication`, `weberImplication`, `rescherImplication`, `fodorImplication`: the
  eight canonical fuzzy implications on `unitInterval` and their axiom and continuity profiles.
-/

@[expose] public section

section FuzzyImplicationsAndOrder

open unitInterval

variable {J : I → I → I}

/-- A binary operation $I : [0, 1] \to [0, 1] \to [0, 1]$ is a fuzzy implication if it is
non-increasing in its first variable, non-decreasing in its second variable, and satisfies the
Boolean corner conditions $I(0, 0) = 1$, $I(1, 1) = 1$, and $I(1, 0) = 0$. -/
def IsFuzzyImplication (J : I → I → I) : Prop :=
  (∀ ⦃x₁ x₂ y⦄, x₁ ≤ x₂ → J x₂ y ≤ J x₁ y) ∧ (∀ ⦃x y₁ y₂⦄, y₁ ≤ y₂ → J x y₁ ≤ J x y₂) ∧
    J 0 0 = 1 ∧ J 1 1 = 1 ∧ J 1 0 = 0

/-- Definitional unfolding of `IsFuzzyImplication`. -/
@[simp, grind =] lemma isFuzzyImplication_iff : IsFuzzyImplication J ↔
    (∀ ⦃x₁ x₂ y⦄, x₁ ≤ x₂ → J x₂ y ≤ J x₁ y) ∧ (∀ ⦃x y₁ y₂⦄, y₁ ≤ y₂ → J x y₁ ≤ J x y₂) ∧
      J 0 0 = 1 ∧ J 1 1 = 1 ∧ J 1 0 = 0 := Iff.rfl

/-- Antitonicity of a fuzzy implication in its first variable. -/
lemma IsFuzzyImplication.anti_left (hJ : IsFuzzyImplication J) {x₁ x₂ : I} (y : I)
    (hx : x₁ ≤ x₂) : J x₂ y ≤ J x₁ y := hJ.1 hx

/-- Sectionwise antitonicity of a fuzzy implication in its first variable. -/
lemma IsFuzzyImplication.antitone_left (hJ : IsFuzzyImplication J) (y : I) :
    Antitone (fun x ↦ J x y) := fun _ _ hx ↦ hJ.1 hx

/-- Monotonicity of a fuzzy implication in its second variable. -/
lemma IsFuzzyImplication.mono_right (hJ : IsFuzzyImplication J) (x : I) {y₁ y₂ : I}
    (hy : y₁ ≤ y₂) : J x y₁ ≤ J x y₂ := hJ.2.1 hy

/-- Sectionwise monotonicity of a fuzzy implication in its second variable. -/
lemma IsFuzzyImplication.monotone_right (hJ : IsFuzzyImplication J) (x : I) : Monotone (J x) :=
  fun _ _ hy ↦ hJ.2.1 hy

/-- Boundary condition $I(0, 0) = 1$ for a fuzzy implication. -/
lemma IsFuzzyImplication.zero_zero (hJ : IsFuzzyImplication J) : J 0 0 = 1 := hJ.2.2.1

/-- Boundary condition $I(1, 1) = 1$ for a fuzzy implication. -/
lemma IsFuzzyImplication.one_one (hJ : IsFuzzyImplication J) : J 1 1 = 1 := hJ.2.2.2.1

/-- Boundary condition $I(1, 0) = 0$ for a fuzzy implication. -/
lemma IsFuzzyImplication.one_zero (hJ : IsFuzzyImplication J) : J 1 0 = 0 := hJ.2.2.2.2

/-- Left boundary law for a fuzzy implication: $I(0, y) = 1$ for every $y \in [0, 1]$. -/
theorem IsFuzzyImplication.zero_left (hJ : IsFuzzyImplication J) (y : I) : J 0 y = 1 :=
  le_antisymm (le_one _) (hJ.zero_zero.symm.trans_le (hJ.mono_right 0 (nonneg y)))

/-- Right boundary law for a fuzzy implication: $I(x, 1) = 1$ for every $x \in [0, 1]$. -/
theorem IsFuzzyImplication.one_right (hJ : IsFuzzyImplication J) (x : I) : J x 1 = 1 :=
  le_antisymm (le_one _) (hJ.one_one.symm.trans_le (hJ.anti_left 1 (le_one x)))

/-- The natural unary negation $N_I(x) = I(x, 0)$ induced by a binary operation $I$ on $[0, 1]$. -/
def naturalNegation (J : I → I → I) (x : I) : I := J x 0

/-- Definitional unfolding of `naturalNegation`. -/
lemma naturalNegation_def (J : I → I → I) : naturalNegation J = fun x ↦ J x 0 := rfl

/-- Evaluation formula for `naturalNegation`. -/
@[simp, grind =] lemma naturalNegation_apply (J : I → I → I) (x : I) :
    naturalNegation J x = J x 0 := rfl

/-- The natural negation $N_I(x) = I(x, 0)$ of a fuzzy implication $I$ is a fuzzy negation. -/
theorem IsFuzzyImplication.isFuzzyNegation_naturalNegation (hJ : IsFuzzyImplication J) :
    IsFuzzyNegation (naturalNegation J) := ⟨hJ.zero_zero, hJ.one_zero, hJ.antitone_left 0⟩

/-- Bundled structure of a fuzzy implication $[0, 1] \to [0, 1] \to [0, 1]$. -/
structure FuzzyImplication where
  /-- The underlying curried binary operation $[0, 1] \to [0, 1] \to [0, 1]$. -/
  toFun : I → I → I
  /-- Antitonicity in the first variable: $x_1 \le x_2 \implies I(x_2, y) \le I(x_1, y)$. -/
  anti_left' : ∀ ⦃x₁ x₂ y⦄, x₁ ≤ x₂ → toFun x₂ y ≤ toFun x₁ y
  /-- Monotonicity in the second variable: $y_1 \le y_2 \implies I(x, y_1) \le I(x, y_2)$. -/
  mono_right' : ∀ ⦃x y₁ y₂⦄, y₁ ≤ y₂ → toFun x y₁ ≤ toFun x y₂
  /-- Boundary condition at $(0, 0)$: $I(0, 0) = 1$. -/
  zero_zero' : toFun 0 0 = 1
  /-- Boundary condition at $(1, 1)$: $I(1, 1) = 1$. -/
  one_one' : toFun 1 1 = 1
  /-- Boundary condition at $(1, 0)$: $I(1, 0) = 0$. -/
  one_zero' : toFun 1 0 = 0

namespace FuzzyImplication

/-- `FunLike` instance coercing a `FuzzyImplication` to a binary operation on `unitInterval`. -/
instance instFunLike : FunLike FuzzyImplication I (I → I) :=
  { coe := toFun, coe_injective := fun J₁ J₂ h ↦ by cases J₁; cases J₂; congr }

/-- Underlying function coercion equals `FuzzyImplication.toFun`. -/
@[simp, grind =] lemma toFun_eq_coe (J : FuzzyImplication) : J.toFun = ⇑J := rfl

/-- Extensionality for bundled fuzzy implications. -/
@[ext] lemma ext {J₁ J₂ : FuzzyImplication} (h : ∀ x y, J₁ x y = J₂ x y) : J₁ = J₂ :=
  DFunLike.ext J₁ J₂ fun x ↦ funext (h x)

/-- The underlying operation of a bundled `FuzzyImplication` satisfies `IsFuzzyImplication`. -/
lemma isFuzzyImplication (J : FuzzyImplication) : IsFuzzyImplication J :=
  ⟨J.anti_left', J.mono_right', J.zero_zero', J.one_one', J.one_zero'⟩

/-- Boundary condition $J(0, 0) = 1$ for a bundled fuzzy implication. -/
@[grind =] lemma zero_zero (J : FuzzyImplication) : J 0 0 = 1 := J.zero_zero'

/-- Boundary condition $J(1, 1) = 1$ for a bundled fuzzy implication. -/
@[grind =] lemma one_one (J : FuzzyImplication) : J 1 1 = 1 := J.one_one'

/-- Boundary condition $J(1, 0) = 0$ for a bundled fuzzy implication. -/
@[simp, grind =] lemma one_zero (J : FuzzyImplication) : J 1 0 = 0 := J.one_zero'

/-- Left boundary law $J(0, y) = 1$ for a bundled fuzzy implication. -/
@[simp, grind =] lemma zero_left (J : FuzzyImplication) (y : I) : J 0 y = 1 :=
  J.isFuzzyImplication.zero_left y

/-- Right boundary law $J(x, 1) = 1$ for a bundled fuzzy implication. -/
@[simp, grind =] lemma one_right (J : FuzzyImplication) (x : I) : J x 1 = 1 :=
  J.isFuzzyImplication.one_right x

/-- Antitonicity of a bundled fuzzy implication in its first variable. -/
lemma anti_left (J : FuzzyImplication) {x₁ x₂ : I} (y : I) (hx : x₁ ≤ x₂) : J x₂ y ≤ J x₁ y :=
  J.anti_left' hx

/-- Monotonicity of a bundled fuzzy implication in its second variable. -/
lemma mono_right (J : FuzzyImplication) (x : I) {y₁ y₂ : I} (hy : y₁ ≤ y₂) : J x y₁ ≤ J x y₂ :=
  J.mono_right' hy

/-- Construct a bundled `FuzzyImplication` from an operation satisfying `IsFuzzyImplication`. -/
def ofIsFuzzyImplication (f : I → I → I) (hf : IsFuzzyImplication f) : FuzzyImplication :=
  ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩

/-- Definitional unfolding of `ofIsFuzzyImplication`. -/
lemma ofIsFuzzyImplication_def (f : I → I → I) (hf : IsFuzzyImplication f) :
    ofIsFuzzyImplication f hf = ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩ := rfl

/-- Evaluation of `ofIsFuzzyImplication f hf` at `(x, y)` equals `f x y`. -/
@[simp, grind =] lemma ofIsFuzzyImplication_apply (f : I → I → I) (hf : IsFuzzyImplication f)
    (x y : I) : ofIsFuzzyImplication f hf x y = f x y := rfl

/-- Bundled natural negation $N_J(x) = J(x, 0)$ of a `FuzzyImplication`. -/
def toFuzzyNegation (J : FuzzyImplication) : FuzzyNegation :=
  FuzzyNegation.ofIsFuzzyNegation (naturalNegation J)
    J.isFuzzyImplication.isFuzzyNegation_naturalNegation

/-- Definitional unfolding of `FuzzyImplication.toFuzzyNegation`. -/
lemma toFuzzyNegation_def (J : FuzzyImplication) : J.toFuzzyNegation =
    FuzzyNegation.ofIsFuzzyNegation (naturalNegation J)
      J.isFuzzyImplication.isFuzzyNegation_naturalNegation := rfl

/-- Evaluation of `J.toFuzzyNegation` at `x` equals `J x 0`. -/
@[simp, grind =] lemma toFuzzyNegation_apply (J : FuzzyImplication) (x : I) :
    J.toFuzzyNegation x = J x 0 := rfl

/-- Pointwise dominance partial order on bundled fuzzy implications. -/
instance instPartialOrder : PartialOrder FuzzyImplication :=
  { le := fun J₁ J₂ ↦ ∀ x y, J₁ x y ≤ J₂ x y, le_refl := fun _ _ _ ↦ le_rfl,
    le_trans := fun _ _ _ h₁₂ h₂₃ x y ↦ (h₁₂ x y).trans (h₂₃ x y),
    le_antisymm := fun _ _ h₁₂ h₂₁ ↦ ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y) }

/-- Pointwise dominance on `FuzzyImplication`: $J_1 \le J_2$ iff $\forall x\, y, J_1(x, y) \le
J_2(x, y)$. -/
lemma le_def {J₁ J₂ : FuzzyImplication} : J₁ ≤ J₂ ↔ ∀ x y, J₁ x y ≤ J₂ x y := Iff.rfl

/-- Underlying operation of the weakest fuzzy implication ($1$ if $x = 0$ or $y = 1$, else $0$). -/
noncomputable def botImpFun (x y : I) : I := by classical exact if x = 0 ∨ y = 1 then 1 else 0

/-- Evaluation formula for `botImpFun x y`. -/
@[simp, grind =] lemma botImpFun_apply (x y : I) [Decidable (x = 0 ∨ y = 1)] :
    botImpFun x y = if x = 0 ∨ y = 1 then 1 else 0 := by
  dsimp only [botImpFun]; split_ifs <;> rfl

/-- The weakest fuzzy implication $I_\bot$ ($1$ when $x = 0$ or $y = 1$, and $0$ otherwise). -/
noncomputable def botImp : FuzzyImplication where
  toFun := botImpFun
  anti_left' x₁ _ _ hx := by
    classical simp only [botImpFun_apply]; split_ifs with h₂ h₁ h₁ <;>
      [exact le_rfl; exact False.elim (h₂.elim (fun h ↦ h₁ (Or.inl (le_antisymm (h ▸ hx)
        (nonneg x₁)))) (h₁ ∘ Or.inr)); exact nonneg'; exact le_rfl]
  mono_right' _ _ y₂ hy := by
    classical simp only [botImpFun_apply]; split_ifs with h₁ h₂ h₂ <;>
      [exact le_rfl; exact False.elim (h₁.elim (h₂ ∘ Or.inl) (fun h ↦ h₂ (Or.inr
        (le_antisymm (le_one y₂) (h ▸ hy))))); exact nonneg'; exact le_rfl]
  zero_zero' := by classical simp [botImpFun_apply]
  one_one' := by classical simp [botImpFun_apply]
  one_zero' := by classical simp [botImpFun_apply, one_ne_zero, zero_ne_one]

/-- Evaluation formula for the weakest fuzzy implication `botImp x y`. -/
@[simp, grind =] lemma botImp_apply (x y : I) [Decidable (x = 0 ∨ y = 1)] :
    botImp x y = if x = 0 ∨ y = 1 then 1 else 0 := botImpFun_apply x y

/-- Underlying operation of the strongest fuzzy implication ($0$ at $(1, 0)$ and $1$ elsewhere). -/
noncomputable def topImpFun (x y : I) : I := by classical exact if x = 1 ∧ y = 0 then 0 else 1

/-- Evaluation formula for `topImpFun x y`. -/
@[simp, grind =] lemma topImpFun_apply (x y : I) [Decidable (x = 1 ∧ y = 0)] :
    topImpFun x y = if x = 1 ∧ y = 0 then 0 else 1 := by
  dsimp only [topImpFun]; split_ifs <;> rfl

/-- The strongest fuzzy implication $I_\top$ ($0$ at $(1, 0)$ and $1$ elsewhere). -/
noncomputable def topImp : FuzzyImplication where
  toFun := topImpFun
  anti_left' _ x₂ _ hx := by
    classical simp only [topImpFun_apply]; split_ifs with h₂ h₁ h₁ <;>
      [exact le_rfl; exact nonneg';
        exact False.elim (h₂ ⟨le_antisymm (le_one x₂) (h₁.1 ▸ hx), h₁.2⟩); exact le_rfl]
  mono_right' _ y₁ _ hy := by
    classical simp only [topImpFun_apply]; split_ifs with h₁ h₂ h₂ <;>
      [exact le_rfl; exact nonneg';
        exact False.elim (h₁ ⟨h₂.1, le_antisymm (h₂.2 ▸ hy) (nonneg y₁)⟩); exact le_rfl]
  zero_zero' := by classical simp [topImpFun_apply, zero_ne_one]
  one_one' := by classical simp [topImpFun_apply, one_ne_zero]
  one_zero' := by classical simp [topImpFun_apply]

/-- Evaluation formula for the strongest fuzzy implication `topImp x y`. -/
@[simp, grind =] lemma topImp_apply (x y : I) [Decidable (x = 1 ∧ y = 0)] :
    topImp x y = if x = 1 ∧ y = 0 then 0 else 1 := topImpFun_apply x y

/-- Every bundled fuzzy implication dominates `FuzzyImplication.botImp`. -/
theorem botImp_le (J : FuzzyImplication) : botImp ≤ J := le_def.mpr fun x y ↦ by
  classical rw [botImp_apply]; split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · exact nonneg'

/-- Every bundled fuzzy implication is dominated by `FuzzyImplication.topImp`. -/
theorem le_topImp (J : FuzzyImplication) : J ≤ topImp := le_def.mpr fun x y ↦ by
  classical rw [topImp_apply]; split_ifs with h
  · rw [h.1, h.2, J.one_zero]
  · exact le_one'

/-- Pointwise bounded-order structure on `FuzzyImplication` (`botImp` and `topImp`). -/
noncomputable instance instBoundedOrder : BoundedOrder FuzzyImplication :=
  { bot := botImp, bot_le := botImp_le, top := topImp, le_top := le_topImp }

/-- The bottom element of `FuzzyImplication` is `botImp`. -/
@[simp, grind =] lemma bot_eq_botImp : (⊥ : FuzzyImplication) = botImp := rfl

/-- The top element of `FuzzyImplication` is `topImp`. -/
@[simp, grind =] lemma top_eq_topImp : (⊤ : FuzzyImplication) = topImp := rfl

/-- Bundled fuzzy implications form a nontrivial type, witnessed by `botImp` and `topImp`. -/
instance instNontrivial : Nontrivial FuzzyImplication := ⟨⟨botImp, topImp, fun h ↦ by
  classical
  have hv := congrFun (DFunLike.congr_fun h 1) halfUnitInterval
  simp only [botImp_apply, topImp_apply, one_ne_zero, halfUnitInterval_ne_one, or_self,
    halfUnitInterval_ne_zero, and_false, ↓reduceIte, zero_ne_one] at hv⟩⟩

end FuzzyImplication

end FuzzyImplicationsAndOrder

section LogicalAxioms

open unitInterval

variable {N : I → I} {J : I → I → I}

/-- Left neutrality property for $I : [0, 1]^2 \to [0, 1]$: $I(1, y) = y$ for all $y \in [0, 1]$. -/
def HasLeftNeutrality (J : I → I → I) : Prop := ∀ y, J 1 y = y

/-- Definitional unfolding of `HasLeftNeutrality`. -/
@[simp, grind =] lemma hasLeftNeutrality_iff : HasLeftNeutrality J ↔ ∀ y, J 1 y = y := Iff.rfl

/-- Equivalence between `HasLeftNeutrality` and `IsLeftNeutral` at $1$. -/
lemma hasLeftNeutrality_iff_isLeftNeutral : HasLeftNeutrality J ↔ IsLeftNeutral J 1 := Iff.rfl

/-- Left neutrality makes the unary section $y \mapsto I(1, y)$ strictly increasing. -/
theorem HasLeftNeutrality.strictMono_one (h : HasLeftNeutrality J) : StrictMono (J 1) :=
  fun y₁ y₂ hy ↦ by simpa only [h y₁, h y₂] using hy

/-- Left neutrality implies $I(1, y) < 1$ whenever $y < 1$. -/
theorem HasLeftNeutrality.lt_one_of_lt (h : HasLeftNeutrality J) {y : I} (hy : y < 1) : J 1 y < 1 :=
  by simpa only [h y] using hy

/-- A fuzzy implication with `StrictMono (I 1)` satisfies $I(1, y) < 1$ whenever $y < 1$. -/
theorem IsFuzzyImplication.lt_one_of_strictMono_one (hJ : IsFuzzyImplication J)
    (hm : StrictMono (J 1)) {y : I} (hy : y < 1) : J 1 y < 1 := (hm hy).trans_eq hJ.one_one

/-- Identity principle for $I : [0, 1]^2 \to [0, 1]$: $I(x, x) = 1$ for all $x \in [0, 1]$. -/
def HasIdentityPrinciple (J : I → I → I) : Prop := ∀ x, J x x = 1

/-- Definitional unfolding of `HasIdentityPrinciple`. -/
@[simp, grind =] lemma hasIdentityPrinciple_iff : HasIdentityPrinciple J ↔ ∀ x, J x x = 1 := Iff.rfl

/-- Exchange principle for $I : [0, 1]^2 \to [0, 1]$: $I(x, I(y, z)) = I(y, I(x, z))$. -/
def HasExchangePrinciple (J : I → I → I) : Prop := ∀ x y z, J x (J y z) = J y (J x z)

/-- Definitional unfolding of `HasExchangePrinciple`. -/
@[simp, grind =] lemma hasExchangePrinciple_iff :
    HasExchangePrinciple J ↔ ∀ x y z, J x (J y z) = J y (J x z) := Iff.rfl

/-- Contraposition with respect to $N$: $I(x, y) = I(N(y), N(x))$ for all $x, y \in [0, 1]$. -/
def HasContraposition (N : I → I) (J : I → I → I) : Prop := ∀ x y, J x y = J (N y) (N x)

/-- Definitional unfolding of `HasContraposition`. -/
@[simp, grind =] lemma hasContraposition_iff :
    HasContraposition N J ↔ ∀ x y, J x y = J (N y) (N x) := Iff.rfl

/-- Left contraposition with respect to $N$: $I(N(x), y) = I(N(y), x)$ for all $x, y \in [0, 1]$. -/
def HasLeftContraposition (N : I → I) (J : I → I → I) : Prop := ∀ x y, J (N x) y = J (N y) x

/-- Definitional unfolding of `HasLeftContraposition`. -/
@[simp, grind =] lemma hasLeftContraposition_iff :
    HasLeftContraposition N J ↔ ∀ x y, J (N x) y = J (N y) x := Iff.rfl

/-- Right contraposition with respect to $N$: $I(x, N(y)) = I(y, N(x))$ for $x, y \in [0, 1]$. -/
def HasRightContraposition (N : I → I) (J : I → I → I) : Prop := ∀ x y, J x (N y) = J y (N x)

/-- Definitional unfolding of `HasRightContraposition`. -/
@[simp, grind =] lemma hasRightContraposition_iff :
    HasRightContraposition N J ↔ ∀ x y, J x (N y) = J y (N x) := Iff.rfl

/-- For an involutive unary map $N$, contraposition is equivalent to left contraposition. -/
theorem hasContraposition_iff_hasLeftContraposition (hN : Function.Involutive N) :
    HasContraposition N J ↔ HasLeftContraposition N J :=
  ⟨fun h x y ↦ by simpa only [hN x] using h (N x) y,
    fun h x y ↦ by simpa only [hN x] using h (N x) y⟩

/-- For an involutive unary map $N$, contraposition is equivalent to right contraposition. -/
theorem hasContraposition_iff_hasRightContraposition (hN : Function.Involutive N) :
    HasContraposition N J ↔ HasRightContraposition N J :=
  ⟨fun h x y ↦ by simpa only [hN y] using h x (N y),
    fun h x y ↦ by simpa only [hN y] using h x (N y)⟩

/-- For an involutive unary map $N$ on $[0, 1]$, contraposition, left contraposition, and right
contraposition of $I : [0, 1]^2 \to [0, 1]$ with respect to $N$ are mutually equivalent. -/
theorem hasContraposition_tfae (hN : Function.Involutive N) :
    [HasContraposition N J, HasLeftContraposition N J, HasRightContraposition N J].TFAE := by
  tfae_have 1 ↔ 2 := hasContraposition_iff_hasLeftContraposition hN
  tfae_have 1 ↔ 3 := hasContraposition_iff_hasRightContraposition hN
  tfae_finish

/-- Ordering property for $I : [0, 1]^2 \to [0, 1]$: $I(x, y) = 1 \iff x \le y$. -/
def HasOrderingProperty (J : I → I → I) : Prop := ∀ x y, J x y = 1 ↔ x ≤ y

/-- Definitional unfolding of `HasOrderingProperty`. -/
@[simp, grind =] lemma hasOrderingProperty_iff : HasOrderingProperty J ↔ ∀ x y, J x y = 1 ↔ x ≤ y :=
  Iff.rfl

/-- Every operation satisfying the ordering property satisfies the identity principle. -/
theorem HasOrderingProperty.hasIdentityPrinciple (h : HasOrderingProperty J) :
    HasIdentityPrinciple J := fun x ↦ (h x x).mpr le_rfl

/-- Under the ordering property, $y < x$ implies $I(x, y) < 1$. -/
theorem HasOrderingProperty.apply_lt_one_of_lt (h : HasOrderingProperty J) {x y : I} (hyx : y < x) :
    J x y < 1 := lt_of_le_of_ne (le_one _) fun heq ↦ not_le_of_gt hyx ((h x y).mp heq)

/-- Every binary operation on $[0, 1]$ satisfying both the ordering property and the exchange
principle satisfies left neutrality $I(1, y) = y$. -/
theorem HasOrderingProperty.hasLeftNeutrality_of_hasExchangePrinciple
    (hop : HasOrderingProperty J) (hep : HasExchangePrinciple J) : HasLeftNeutrality J := fun y ↦ by
  refine le_antisymm ?_ ((hop y (J 1 y)).mp ?_)
  · have h1 : J 1 (J (J 1 y) y) = 1 := (hep 1 (J 1 y) y).trans ((hop _ _).mpr le_rfl)
    exact (hop (J 1 y) y).mp (le_antisymm (le_one _) ((hop 1 _).mp h1))
  · rw [hep y 1 y, (hop y y).mpr le_rfl, (hop 1 1).mpr le_rfl]

/-- Every binary operation on $[0, 1]$ satisfying both the ordering property and the exchange
principle is non-increasing in its first variable. -/
theorem HasOrderingProperty.anti_left_of_hasExchangePrinciple (hop : HasOrderingProperty J)
    (hep : HasExchangePrinciple J) {x₁ x₂ : I} (y : I) (hx : x₁ ≤ x₂) : J x₂ y ≤ J x₁ y := by
  have hx₂ : x₂ ≤ J (J x₂ y) y :=
    (hop x₂ _).mp ((hep x₂ (J x₂ y) y).trans ((hop _ _).mpr le_rfl))
  exact (hop (J x₂ y) (J x₁ y)).mp ((hep (J x₂ y) x₁ y).trans ((hop x₁ _).mpr (hx.trans hx₂)))

/-- Any binary operation on $[0, 1]$ that is non-decreasing in its second variable and satisfies
both the exchange principle and the ordering property is a fuzzy implication. -/
theorem IsFuzzyImplication.of_monotone_right (hmono : ∀ x, Monotone (J x))
    (hep : HasExchangePrinciple J) (hop : HasOrderingProperty J) : IsFuzzyImplication J :=
  ⟨fun _ _ y hx ↦ hop.anti_left_of_hasExchangePrinciple hep y hx, fun x _ _ hy ↦ hmono x hy,
    (hop 0 0).mpr le_rfl, (hop 1 1).mpr le_rfl, hop.hasLeftNeutrality_of_hasExchangePrinciple hep 0⟩

end LogicalAxioms

section TriangularNormResidua

open unitInterval

/-- For every triangular norm $T$, its residuum $R_T(x, y)$ is a fuzzy implication on $[0, 1]$. -/
theorem TNorm.isFuzzyImplication_resid (T : TNorm) : IsFuzzyImplication T.resid := by
  refine ⟨fun x₁ x₂ y hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_, T.zero_resid 0,
    le_antisymm le_one' (T.le_resid_of_mul_le (by simp)), le_antisymm ?_ nonneg'⟩
  · rw [← Subtype.coe_le_coe, T.coe_resid, T.coe_resid]
    refine csSup_le_csSup (T.residSet_bddAbove x₁ y) (T.residSet_nonempty x₂ y) ?_
    rintro r ⟨z, hz, rfl⟩; exact ⟨z, (T.mono le_rfl hx).trans hz, rfl⟩
  · rw [← Subtype.coe_le_coe, T.coe_resid, T.coe_resid]
    refine csSup_le_csSup (T.residSet_bddAbove x y₂) (T.residSet_nonempty x y₁) ?_
    rintro r ⟨z, hz, rfl⟩; exact ⟨z, hz.trans hy, rfl⟩
  · rw [← Subtype.coe_le_coe, T.coe_resid, Set.Icc.coe_zero]
    refine csSup_le (T.residSet_nonempty 1 0) ?_
    rintro r ⟨z, hz, rfl⟩
    simp only [Set.mem_ofPred_eq, T.one_right] at hz; exact Subtype.coe_le_coe.mpr hz

/-- For every triangular norm $T$, the residuum $R_T(x, y)$ is antitone in its first argument. -/
theorem TNorm.resid_anti_left (T : TNorm) (y : I) : Antitone (fun x ↦ T.resid x y) :=
  T.isFuzzyImplication_resid.antitone_left y

/-- For every triangular norm $T$, the residuum $R_T(x, y)$ is monotone in its second argument. -/
theorem TNorm.resid_mono_right (T : TNorm) (x : I) : Monotone (T.resid x) :=
  T.isFuzzyImplication_resid.monotone_right x

/-- Right boundary property $R_T(x, 1) = 1$ for the residuum of any triangular norm $T$. -/
@[simp, grind =] theorem TNorm.resid_one (T : TNorm) (x : I) : T.resid x 1 = 1 :=
  T.isFuzzyImplication_resid.one_right x

/-- Every $R$-implication $R_T$ of a triangular norm $T$ satisfies left neutrality. -/
theorem TNorm.hasLeftNeutrality_resid (T : TNorm) : HasLeftNeutrality T.resid := fun y ↦ by
  refine le_antisymm ?_ (T.le_resid_of_mul_le (by simp))
  rw [← Subtype.coe_le_coe, T.coe_resid]
  refine csSup_le (T.residSet_nonempty 1 y) ?_
  rintro r ⟨z, hz, rfl⟩
  simp only [Set.mem_ofPred_eq, T.one_right] at hz; exact Subtype.coe_le_coe.mpr hz

/-- Every $R$-implication $R_T$ of a triangular norm $T$ satisfies the identity principle. -/
theorem TNorm.hasIdentityPrinciple_resid (T : TNorm) : HasIdentityPrinciple T.resid := fun _ ↦
  le_antisymm le_one' (T.le_resid_of_mul_le (by simp))

/-- For a residuated triangular norm $T$, $R_T$ satisfies the ordering property. -/
theorem TNorm.IsResiduated.hasOrderingProperty_resid {T : TNorm} (hT : T.IsResiduated) :
    HasOrderingProperty T.resid := fun _ _ ↦ hT.le_iff_resid_eq_one.symm

/-- For a residuated triangular norm $T$, $R_T$ satisfies the exchange principle. -/
theorem TNorm.IsResiduated.hasExchangePrinciple_resid {T : TNorm} (hT : T.IsResiduated) :
    HasExchangePrinciple T.resid := hT.resid_comm

/-- For a residuated triangular norm $T$, $R_T$ is right-continuous in its second variable. -/
theorem TNorm.IsResiduated.isRightContinuousSecond_resid {T : TNorm} (hT : T.IsResiduated) :
    IsRightContinuousSecond T.resid :=
  (isRightContinuousSecond_iff_rightOrdContinuous T.resid_mono_right).mpr fun x ↦
    (hT.galoisConnection x).rightOrdContinuous

end TriangularNormResidua

section CanonicalExamplesAndProfiles

open unitInterval

/-- Gödel fuzzy implication $I_{\mathrm{G}}(x, y) = 1$ if $x \le y$ and $y$ if $x > y$. -/
noncomputable def godelImplication (x y : I) : I := by classical exact if x ≤ y then 1 else y

/-- Evaluation formula for `godelImplication x y`. -/
@[simp, grind =] lemma godelImplication_apply (x y : I) [Decidable (x ≤ y)] :
    godelImplication x y = if x ≤ y then 1 else y := by
  dsimp only [godelImplication]; split_ifs <;> rfl

/-- The residuum of the Gödel t-norm $T_{\mathrm{G}}$ is `godelImplication`. -/
theorem TNorm.resid_godel : TNorm.godel.resid = godelImplication := by
  classical funext x y
  have hiff : ∀ z, z ≤ TNorm.godel.resid x y ↔ z ≤ godelImplication x y := fun z ↦ by
    rw [TNorm.isResiduated_godel x y z, TNorm.godel_apply, godelImplication_apply]
    split_ifs with hxy
    · exact ⟨fun _ ↦ le_one', fun _ ↦ (min_le_right z x).trans hxy⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ (min_le_left z x).trans h⟩
      rcases le_total z x with hzx | hxz
      · rwa [min_eq_left hzx] at h
      · exact False.elim (hxy ((min_eq_right hxz) ▸ h))
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- The Gödel implication $I_{\mathrm{G}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_godelImplication : IsFuzzyImplication godelImplication :=
  TNorm.resid_godel ▸ TNorm.godel.isFuzzyImplication_resid

/-- The Gödel implication satisfies left neutrality. -/
theorem hasLeftNeutrality_godelImplication : HasLeftNeutrality godelImplication :=
  TNorm.resid_godel ▸ TNorm.godel.hasLeftNeutrality_resid

/-- The Gödel implication satisfies the ordering property. -/
theorem hasOrderingProperty_godelImplication : HasOrderingProperty godelImplication :=
  TNorm.resid_godel ▸ TNorm.isResiduated_godel.hasOrderingProperty_resid

/-- The Gödel implication satisfies the identity principle. -/
theorem hasIdentityPrinciple_godelImplication : HasIdentityPrinciple godelImplication :=
  hasOrderingProperty_godelImplication.hasIdentityPrinciple

/-- The Gödel implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_godelImplication : HasExchangePrinciple godelImplication :=
  TNorm.resid_godel ▸ TNorm.isResiduated_godel.hasExchangePrinciple_resid

/-- The Gödel implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_godelImplication : IsRightContinuousSecond godelImplication :=
  TNorm.resid_godel ▸ TNorm.isResiduated_godel.isRightContinuousSecond_resid

/-- The Gödel implication does not satisfy contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem not_hasContraposition_symm_godelImplication : ¬ HasContraposition σ godelImplication := by
  classical intro h
  have hval := congrArg Subtype.val (h halfUnitInterval quarterUnitInterval)
  have h1 : ¬ (halfUnitInterval ≤ quarterUnitInterval) := by
    rw [← Subtype.coe_le_coe, coe_halfUnitInterval, coe_quarterUnitInterval]; norm_num
  have h2 : ¬ (σ quarterUnitInterval ≤ σ halfUnitInterval) := by
    rw [symm_le_symm, ← Subtype.coe_le_coe, coe_halfUnitInterval, coe_quarterUnitInterval]; norm_num
  simp only [godelImplication_apply, h1, h2, ↓reduceIte, coe_quarterUnitInterval, coe_symm_eq,
    coe_halfUnitInterval] at hval
  norm_num at hval

/-- Łukasiewicz fuzzy implication $I_{\mathrm{L}}(x, y) = \min(1, 1 - x + y)$. -/
def lukasiewiczImplication (x y : I) : I :=
  ⟨min 1 (1 - (x : ℝ) + y), le_min zero_le_one (by linarith [le_one x, nonneg y]), min_le_left _ _⟩

/-- Real coercion of `lukasiewiczImplication x y` equals $\min(1, 1 - x + y)$. -/
@[simp, grind =] lemma coe_lukasiewiczImplication (x y : I) :
    (lukasiewiczImplication x y : ℝ) = min 1 (1 - (x : ℝ) + y) := rfl

/-- The residuum of the Łukasiewicz t-norm $T_{\mathrm{L}}$ is `lukasiewiczImplication`. -/
theorem TNorm.resid_lukasiewicz : TNorm.lukasiewicz.resid = lukasiewiczImplication := by
  funext x y
  have hiff : ∀ z, z ≤ TNorm.lukasiewicz.resid x y ↔ z ≤ lukasiewiczImplication x y := fun z ↦ by
    rw [TNorm.isResiduated_lukasiewicz x y z, ← Subtype.coe_le_coe, TNorm.coe_lukasiewicz,
      ← Subtype.coe_le_coe, coe_lukasiewiczImplication, max_le_iff, le_min_iff]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨le_one z, by linarith⟩, fun ⟨_, h⟩ ↦ ⟨nonneg y, by linarith⟩⟩
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- The Łukasiewicz implication $I_{\mathrm{L}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_lukasiewiczImplication : IsFuzzyImplication lukasiewiczImplication :=
  TNorm.resid_lukasiewicz ▸ TNorm.lukasiewicz.isFuzzyImplication_resid

/-- The Łukasiewicz implication satisfies left neutrality. -/
theorem hasLeftNeutrality_lukasiewiczImplication : HasLeftNeutrality lukasiewiczImplication :=
  TNorm.resid_lukasiewicz ▸ TNorm.lukasiewicz.hasLeftNeutrality_resid

/-- The Łukasiewicz implication satisfies the ordering property. -/
theorem hasOrderingProperty_lukasiewiczImplication : HasOrderingProperty lukasiewiczImplication :=
  TNorm.resid_lukasiewicz ▸ TNorm.isResiduated_lukasiewicz.hasOrderingProperty_resid

/-- The Łukasiewicz implication satisfies the identity principle. -/
theorem hasIdentityPrinciple_lukasiewiczImplication : HasIdentityPrinciple lukasiewiczImplication :=
  hasOrderingProperty_lukasiewiczImplication.hasIdentityPrinciple

/-- The Łukasiewicz implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_lukasiewiczImplication : HasExchangePrinciple lukasiewiczImplication :=
  TNorm.resid_lukasiewicz ▸ TNorm.isResiduated_lukasiewicz.hasExchangePrinciple_resid

/-- The Łukasiewicz implication satisfies contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem hasContraposition_symm_lukasiewiczImplication :
    HasContraposition σ lukasiewiczImplication := fun _ _ ↦ Subtype.ext <| by
  simp only [coe_lukasiewiczImplication, coe_symm_eq]; ring_nf

/-- The Łukasiewicz implication is jointly continuous on $[0, 1]^2$. -/
theorem continuous_lukasiewiczImplication :
    Continuous (fun p : I × I ↦ lukasiewiczImplication p.1 p.2) :=
  Continuous.subtype_mk (continuous_const.min
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
      (continuous_subtypeVal.comp continuous_snd))) _

/-- The Łukasiewicz implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_lukasiewiczImplication :
    IsRightContinuousSecond lukasiewiczImplication :=
  isRightContinuousSecond_of_continuous continuous_lukasiewiczImplication

/-- Goguen implication $I_{\mathrm{GG}}(x, y) = 1$ if $x = 0$ and $\min(y / x, 1)$ if $x > 0$. -/
noncomputable def goguenImplication (x y : I) : I :=
  ⟨if (x : ℝ) = 0 then 1 else min ((y : ℝ) / x) 1, by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_min (div_nonneg (nonneg y) (nonneg x)) zero_le_one, min_le_right _ _⟩⟩

/-- At antecedent $0$, the Goguen implication evaluates to $1$. -/
@[simp, grind =] lemma goguenImplication_zero_left (y : I) : goguenImplication 0 y = 1 := by
  ext; simp [goguenImplication]

/-- For $x > 0$, the real value of `goguenImplication x y` is $\min(y / x, 1)$. -/
@[simp, grind =] lemma coe_goguenImplication_of_pos {x : I} (hx : 0 < x) (y : I) :
    (goguenImplication x y : ℝ) = min ((y : ℝ) / x) 1 := by
  have hx' : (x : ℝ) ≠ 0 := ne_of_gt (Subtype.coe_lt_coe.mpr hx)
  simp [goguenImplication, hx']

/-- Piecewise real evaluation formula for `goguenImplication x y`. -/
lemma coe_goguenImplication (x y : I) [Decidable (x = 0)] :
    (goguenImplication x y : ℝ) = if x = 0 then 1 else min ((y : ℝ) / x) 1 := by
  split_ifs with hx
  · rw [hx, goguenImplication_zero_left, Set.Icc.coe_one]
  · exact coe_goguenImplication_of_pos (unitInterval.pos_iff_ne_zero.mpr hx) y

/-- The residuum of the product t-norm $T_{\mathrm{P}}$ is `goguenImplication`. -/
theorem TNorm.resid_product : TNorm.product.resid = goguenImplication := by
  funext x y
  have hiff : ∀ z, z ≤ TNorm.product.resid x y ↔ z ≤ goguenImplication x y := fun z ↦ by
    rw [TNorm.isResiduated_product x y z, ← Subtype.coe_le_coe, TNorm.coe_product,
      ← Subtype.coe_le_coe]
    by_cases hx : x = 0
    · subst hx; simp [le_one z, nonneg y]
    · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
      have hxpos' : (0 : ℝ) < x := hxpos
      rw [coe_goguenImplication_of_pos hxpos, le_min_iff, le_div_iff₀ hxpos']
      exact ⟨fun h ↦ ⟨h, le_one z⟩, fun h ↦ h.1⟩
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- The Goguen implication $I_{\mathrm{GG}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_goguenImplication : IsFuzzyImplication goguenImplication :=
  TNorm.resid_product ▸ TNorm.product.isFuzzyImplication_resid

/-- The Goguen implication satisfies left neutrality. -/
theorem hasLeftNeutrality_goguenImplication : HasLeftNeutrality goguenImplication :=
  TNorm.resid_product ▸ TNorm.product.hasLeftNeutrality_resid

/-- The Goguen implication satisfies the ordering property. -/
theorem hasOrderingProperty_goguenImplication : HasOrderingProperty goguenImplication :=
  TNorm.resid_product ▸ TNorm.isResiduated_product.hasOrderingProperty_resid

/-- The Goguen implication satisfies the identity principle. -/
theorem hasIdentityPrinciple_goguenImplication : HasIdentityPrinciple goguenImplication :=
  hasOrderingProperty_goguenImplication.hasIdentityPrinciple

/-- The Goguen implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_goguenImplication : HasExchangePrinciple goguenImplication :=
  TNorm.resid_product ▸ TNorm.isResiduated_product.hasExchangePrinciple_resid

/-- Every section $y \mapsto I_{\mathrm{GG}}(x, y)$ of the Goguen implication is continuous. -/
theorem continuous_goguenImplication_right (x : I) : Continuous (goguenImplication x) := by
  by_cases hx : x = 0
  · subst hx
    have heq : goguenImplication 0 = fun _ ↦ (1 : I) := funext fun _ ↦ by simp
    rw [heq]; exact continuous_const
  · have hxp : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
    have hmem : ∀ y : I, min ((y : ℝ) / x) 1 ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
      rw [← coe_goguenImplication_of_pos hxp y]; exact (goguenImplication x y).property
    have heq : goguenImplication x = fun y ↦ ⟨min ((y : ℝ) / x) 1, hmem y⟩ :=
      funext fun y ↦ Subtype.ext (coe_goguenImplication_of_pos hxp y)
    rw [heq]
    exact Continuous.subtype_mk ((continuous_subtypeVal.div_const (x : ℝ)).min continuous_const)
      hmem

/-- The Goguen implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_goguenImplication : IsRightContinuousSecond goguenImplication :=
  isRightContinuousSecond_of_continuous_right continuous_goguenImplication_right

/-- The Goguen implication does not satisfy contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem not_hasContraposition_symm_goguenImplication : ¬ HasContraposition σ goguenImplication := by
  intro h
  have hval := congrArg Subtype.val (h halfUnitInterval quarterUnitInterval)
  have h2 : (0 : I) < σ quarterUnitInterval := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero, coe_symm_eq, coe_quarterUnitInterval]; norm_num
  rw [coe_goguenImplication_of_pos zero_lt_halfUnitInterval,
    coe_goguenImplication_of_pos h2] at hval
  simp only [coe_quarterUnitInterval, coe_halfUnitInterval, coe_symm_eq] at hval; norm_num at hval

/-- Kleene–Dienes fuzzy implication $I_{\mathrm{KD}}(x, y) = \max(1 - x, y)$. -/
def kleeneDienesImplication (x y : I) : I := max (σ x) y

/-- Evaluation formula for `kleeneDienesImplication x y`. -/
@[simp, grind =] lemma kleeneDienesImplication_apply (x y : I) :
    kleeneDienesImplication x y = max (σ x) y := rfl

/-- The Kleene–Dienes implication $I_{\mathrm{KD}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_kleeneDienesImplication : IsFuzzyImplication kleeneDienesImplication :=
  ⟨fun _ _ _ hx ↦ max_le_max_right _ (symm_le_symm.mpr hx),
    fun _ _ _ hy ↦ max_le_max_left _ hy, by simp, by simp, by simp⟩

/-- The Kleene–Dienes implication satisfies left neutrality. -/
theorem hasLeftNeutrality_kleeneDienesImplication : HasLeftNeutrality kleeneDienesImplication :=
  fun _ ↦ by simp

/-- The Kleene–Dienes implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_kleeneDienesImplication :
    HasExchangePrinciple kleeneDienesImplication := fun x y _ ↦ by
  simp only [kleeneDienesImplication_apply, ← max_assoc, max_comm (σ x) (σ y)]

/-- The Kleene–Dienes implication satisfies contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem hasContraposition_symm_kleeneDienesImplication :
    HasContraposition σ kleeneDienesImplication := fun _ _ ↦ by
  simp only [kleeneDienesImplication_apply, symm_symm, max_comm]

/-- The Kleene–Dienes implication is jointly continuous on $[0, 1]^2$. -/
theorem continuous_kleeneDienesImplication :
    Continuous (fun p : I × I ↦ kleeneDienesImplication p.1 p.2) :=
  (continuous_symm.comp continuous_fst).max continuous_snd

/-- The Kleene–Dienes implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_kleeneDienesImplication :
    IsRightContinuousSecond kleeneDienesImplication :=
  isRightContinuousSecond_of_continuous continuous_kleeneDienesImplication

/-- The Kleene–Dienes implication fails the identity principle. -/
theorem not_hasIdentityPrinciple_kleeneDienesImplication :
    ¬ HasIdentityPrinciple kleeneDienesImplication := fun h ↦ by
  have hval := h halfUnitInterval
  rw [kleeneDienesImplication_apply, symm_halfUnitInterval, max_self] at hval
  exact halfUnitInterval_ne_one hval

/-- The Kleene–Dienes implication fails the ordering property. -/
theorem not_hasOrderingProperty_kleeneDienesImplication :
    ¬ HasOrderingProperty kleeneDienesImplication :=
  fun h ↦ not_hasIdentityPrinciple_kleeneDienesImplication h.hasIdentityPrinciple

/-- Reichenbach fuzzy implication $I_{\mathrm{RC}}(x, y) = 1 - x + x y$. -/
def reichenbachImplication (x y : I) : I :=
  ⟨1 - (x : ℝ) + (x : ℝ) * y, by nlinarith [nonneg x, le_one x, nonneg y],
    by nlinarith [nonneg x, le_one x, le_one y]⟩

/-- Real coercion of `reichenbachImplication x y` equals $1 - x + x y$. -/
@[simp, grind =] lemma coe_reichenbachImplication (x y : I) :
    (reichenbachImplication x y : ℝ) = 1 - (x : ℝ) + (x : ℝ) * y := rfl

/-- The Reichenbach implication $I_{\mathrm{RC}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_reichenbachImplication : IsFuzzyImplication reichenbachImplication := by
  refine ⟨fun x₁ x₂ y hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_, by ext; simp, by ext; simp, by ext; simp⟩
  · rw [← Subtype.coe_le_coe]; simp only [coe_reichenbachImplication]
    nlinarith [Subtype.coe_le_coe.mpr hx, le_one y]
  · rw [← Subtype.coe_le_coe]; simp only [coe_reichenbachImplication]
    nlinarith [Subtype.coe_le_coe.mpr hy, nonneg x]

/-- The Reichenbach implication satisfies left neutrality. -/
theorem hasLeftNeutrality_reichenbachImplication : HasLeftNeutrality reichenbachImplication :=
  fun _ ↦ Subtype.ext (by simp)

/-- The Reichenbach implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_reichenbachImplication :
    HasExchangePrinciple reichenbachImplication := fun _ _ _ ↦ Subtype.ext <| by
  simp only [coe_reichenbachImplication]; ring

/-- The Reichenbach implication satisfies contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem hasContraposition_symm_reichenbachImplication :
    HasContraposition σ reichenbachImplication := fun _ _ ↦ Subtype.ext <| by
  simp only [coe_reichenbachImplication, coe_symm_eq]; ring

/-- The Reichenbach implication is jointly continuous on $[0, 1]^2$. -/
theorem continuous_reichenbachImplication :
    Continuous (fun p : I × I ↦ reichenbachImplication p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))) _

/-- The Reichenbach implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_reichenbachImplication :
    IsRightContinuousSecond reichenbachImplication :=
  isRightContinuousSecond_of_continuous continuous_reichenbachImplication

/-- The Reichenbach implication fails the identity principle. -/
theorem not_hasIdentityPrinciple_reichenbachImplication :
    ¬ HasIdentityPrinciple reichenbachImplication := fun h ↦ by
  have hval := congrArg Subtype.val (h halfUnitInterval)
  norm_num [coe_reichenbachImplication, coe_halfUnitInterval] at hval

/-- The Reichenbach implication fails the ordering property. -/
theorem not_hasOrderingProperty_reichenbachImplication :
    ¬ HasOrderingProperty reichenbachImplication :=
  fun h ↦ not_hasIdentityPrinciple_reichenbachImplication h.hasIdentityPrinciple

/-- Weber fuzzy implication $I_{\mathrm{WB}}(x, y) = 1$ if $x < 1$ and $y$ if $x = 1$. -/
noncomputable def weberImplication (x y : I) : I := by classical exact if x < 1 then 1 else y

/-- Evaluation formula for `weberImplication x y`. -/
@[simp, grind =] lemma weberImplication_apply (x y : I) [Decidable (x < 1)] :
    weberImplication x y = if x < 1 then 1 else y := by
  dsimp only [weberImplication]; split_ifs <;> rfl

/-- The residuum of the non-residuated drastic t-norm $T_{\mathrm{D}}$ is `weberImplication`. -/
theorem TNorm.resid_drastic : TNorm.drastic.resid = weberImplication := by
  classical funext x y
  rw [weberImplication_apply]; split_ifs with hx
  · refine le_antisymm le_one' ?_
    by_contra hlt
    rcases exists_between (lt_of_not_ge hlt) with ⟨m, hrm, hm1⟩
    have hmax : max m x ≠ 1 := mt max_eq_one_iff.mp (not_or.mpr ⟨ne_of_lt hm1, ne_of_lt hx⟩)
    have hmd : TNorm.drastic m x ≤ y := (TNorm.drastic_eq_zero_of_max_ne_one hmax).trans_le nonneg'
    exact hrm.not_ge (TNorm.drastic.le_resid_of_mul_le hmd)
  · rw [le_antisymm le_one' (not_lt.mp hx)]; exact TNorm.drastic.hasLeftNeutrality_resid y

/-- The Weber implication $I_{\mathrm{WB}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_weberImplication : IsFuzzyImplication weberImplication :=
  TNorm.resid_drastic ▸ TNorm.drastic.isFuzzyImplication_resid

/-- The Weber implication satisfies left neutrality. -/
theorem hasLeftNeutrality_weberImplication : HasLeftNeutrality weberImplication :=
  TNorm.resid_drastic ▸ TNorm.drastic.hasLeftNeutrality_resid

/-- The Weber implication satisfies the identity principle. -/
theorem hasIdentityPrinciple_weberImplication : HasIdentityPrinciple weberImplication :=
  TNorm.resid_drastic ▸ TNorm.drastic.hasIdentityPrinciple_resid

/-- The Weber implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_weberImplication : HasExchangePrinciple weberImplication :=
  fun _ _ _ ↦ by classical simp only [weberImplication_apply]; split_ifs <;> simp

/-- The Weber implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_weberImplication : IsRightContinuousSecond weberImplication :=
  isRightContinuousSecond_of_continuous_right fun x ↦ by
    classical by_cases hx : x < 1
    · rw [show weberImplication x = fun _ ↦ (1 : I) from funext fun _ ↦ by simp [hx]]
      exact continuous_const
    · rw [show weberImplication x = id from funext fun _ ↦ by simp [hx]]; exact continuous_id

/-- The Weber implication fails the ordering property. -/
theorem not_hasOrderingProperty_weberImplication : ¬ HasOrderingProperty weberImplication := by
  classical intro h
  exact zero_lt_halfUnitInterval.not_ge
    ((h halfUnitInterval 0).mp (by simp [halfUnitInterval_lt_one]))

/-- Rescher sharp implication $I_{\mathrm{RS}}(x, y) = 1$ if $x \le y$ and $0$ if $x > y$. -/
noncomputable def rescherImplication (x y : I) : I := by classical exact if x ≤ y then 1 else 0

/-- Evaluation formula for `rescherImplication x y`. -/
@[simp, grind =] lemma rescherImplication_apply (x y : I) [Decidable (x ≤ y)] :
    rescherImplication x y = if x ≤ y then 1 else 0 := by
  dsimp only [rescherImplication]; split_ifs <;> rfl

/-- The Rescher implication $I_{\mathrm{RS}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_rescherImplication : IsFuzzyImplication rescherImplication := by
  classical
  refine ⟨fun _ _ _ hx ↦ ?_, fun _ _ _ hy ↦ ?_, by simp, by simp, by simp [one_ne_zero]⟩
  · simp only [rescherImplication_apply]; split_ifs with h₂ h₁ h₁ <;>
      [exact le_rfl; exact False.elim (h₁ (hx.trans h₂)); exact nonneg'; exact le_rfl]
  · simp only [rescherImplication_apply]; split_ifs with h₁ h₂ h₂ <;>
      [exact le_rfl; exact False.elim (h₂ (h₁.trans hy)); exact nonneg'; exact le_rfl]

/-- The Rescher implication satisfies the ordering property. -/
theorem hasOrderingProperty_rescherImplication : HasOrderingProperty rescherImplication :=
  fun _ _ ↦ by classical simp [rescherImplication_apply, zero_ne_one]

/-- The Rescher implication satisfies the identity principle. -/
theorem hasIdentityPrinciple_rescherImplication : HasIdentityPrinciple rescherImplication :=
  hasOrderingProperty_rescherImplication.hasIdentityPrinciple

/-- The Rescher implication satisfies contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem hasContraposition_symm_rescherImplication : HasContraposition σ rescherImplication :=
  fun _ _ ↦ by classical simp [rescherImplication_apply, symm_le_symm]

/-- The Rescher implication fails left neutrality. -/
theorem not_hasLeftNeutrality_rescherImplication : ¬ HasLeftNeutrality rescherImplication := by
  classical intro h
  have hval := h halfUnitInterval
  simp only [rescherImplication_apply, halfUnitInterval_lt_one.not_ge, ↓reduceIte] at hval
  exact halfUnitInterval_ne_zero hval.symm

/-- The Rescher implication fails the exchange principle. -/
theorem not_hasExchangePrinciple_rescherImplication :
    ¬ HasExchangePrinciple rescherImplication := by
  classical intro h
  have hval := h quarterUnitInterval threeQuartersUnitInterval halfUnitInterval
  have h1 : ¬ (threeQuartersUnitInterval ≤ halfUnitInterval) := by
    rw [← Subtype.coe_le_coe, coe_threeQuartersUnitInterval, coe_halfUnitInterval]; norm_num
  have h2 : ¬ (quarterUnitInterval ≤ (0 : I)) := by
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, Set.Icc.coe_zero]; norm_num
  have h3 : quarterUnitInterval ≤ halfUnitInterval := by
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_halfUnitInterval]; norm_num
  have h4 : threeQuartersUnitInterval ≤ (1 : I) := le_one'
  simp only [rescherImplication_apply, h1, h2, h3, h4, ↓reduceIte] at hval
  exact zero_ne_one hval

/-- Fodor implication $I_{\mathrm{FD}}(x, y) = 1$ if $x \le y$ and $\max(1 - x, y)$ if $x > y$. -/
noncomputable def fodorImplication (x y : I) : I := by
  classical exact if x ≤ y then 1 else max (σ x) y

/-- Evaluation formula for `fodorImplication x y`. -/
@[simp, grind =] lemma fodorImplication_apply (x y : I) [Decidable (x ≤ y)] :
    fodorImplication x y = if x ≤ y then 1 else max (σ x) y := by
  dsimp only [fodorImplication]; split_ifs <;> rfl

/-- The residuum of Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}$ is `fodorImplication`. -/
theorem TNorm.resid_nilpotentMin_eq_fodorImplication :
    TNorm.nilpotentMin.resid = fodorImplication := by
  classical funext x y; rw [TNorm.resid_nilpotentMin, fodorImplication_apply]

/-- The Fodor implication $I_{\mathrm{FD}}$ is a fuzzy implication. -/
theorem isFuzzyImplication_fodorImplication : IsFuzzyImplication fodorImplication :=
  TNorm.resid_nilpotentMin_eq_fodorImplication ▸ TNorm.nilpotentMin.isFuzzyImplication_resid

/-- The Fodor implication satisfies left neutrality. -/
theorem hasLeftNeutrality_fodorImplication : HasLeftNeutrality fodorImplication :=
  TNorm.resid_nilpotentMin_eq_fodorImplication ▸ TNorm.nilpotentMin.hasLeftNeutrality_resid

/-- The Fodor implication satisfies the ordering property. -/
theorem hasOrderingProperty_fodorImplication : HasOrderingProperty fodorImplication :=
  TNorm.resid_nilpotentMin_eq_fodorImplication ▸
    TNorm.isResiduated_nilpotentMin.hasOrderingProperty_resid

/-- The Fodor implication satisfies the identity principle. -/
theorem hasIdentityPrinciple_fodorImplication : HasIdentityPrinciple fodorImplication :=
  hasOrderingProperty_fodorImplication.hasIdentityPrinciple

/-- The Fodor implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_fodorImplication : HasExchangePrinciple fodorImplication :=
  TNorm.resid_nilpotentMin_eq_fodorImplication ▸
    TNorm.isResiduated_nilpotentMin.hasExchangePrinciple_resid

/-- The Fodor implication satisfies contraposition with respect to $\sigma(x) = 1 - x$. -/
theorem hasContraposition_symm_fodorImplication : HasContraposition σ fodorImplication :=
  fun _ _ ↦ by classical simp [fodorImplication_apply, symm_le_symm, symm_symm, max_comm]

/-- The Fodor implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_fodorImplication : IsRightContinuousSecond fodorImplication :=
  TNorm.resid_nilpotentMin_eq_fodorImplication ▸
    TNorm.isResiduated_nilpotentMin.isRightContinuousSecond_resid

/-- Non-vacuity witness: there exists a fuzzy implication on $[0, 1]$. -/
lemma exists_isFuzzyImplication : ∃ J, IsFuzzyImplication J :=
  ⟨godelImplication, isFuzzyImplication_godelImplication⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a fuzzy
implication. -/
lemma exists_not_isFuzzyImplication : ∃ J, ¬ IsFuzzyImplication J :=
  ⟨fun _ _ ↦ 0, fun h ↦ zero_ne_one h.zero_zero⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ satisfying left neutrality. -/
lemma exists_hasLeftNeutrality : ∃ J, HasLeftNeutrality J :=
  ⟨godelImplication, hasLeftNeutrality_godelImplication⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ failing left neutrality. -/
lemma exists_not_hasLeftNeutrality : ∃ J, ¬ HasLeftNeutrality J :=
  ⟨rescherImplication, not_hasLeftNeutrality_rescherImplication⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ satisfying the identity
principle. -/
lemma exists_hasIdentityPrinciple : ∃ J, HasIdentityPrinciple J :=
  ⟨godelImplication, hasIdentityPrinciple_godelImplication⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ failing the identity
principle. -/
lemma exists_not_hasIdentityPrinciple : ∃ J, ¬ HasIdentityPrinciple J :=
  ⟨kleeneDienesImplication, not_hasIdentityPrinciple_kleeneDienesImplication⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ satisfying the exchange
principle. -/
lemma exists_hasExchangePrinciple : ∃ J, HasExchangePrinciple J :=
  ⟨godelImplication, hasExchangePrinciple_godelImplication⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ failing the exchange
principle. -/
lemma exists_not_hasExchangePrinciple : ∃ J, ¬ HasExchangePrinciple J :=
  ⟨rescherImplication, not_hasExchangePrinciple_rescherImplication⟩

/-- Non-vacuity witness: there exists a negation-implication pair satisfying contraposition. -/
lemma exists_hasContraposition : ∃ N J, HasContraposition N J :=
  ⟨σ, lukasiewiczImplication, hasContraposition_symm_lukasiewiczImplication⟩

/-- Non-tautology witness: there exists a negation-implication pair failing contraposition. -/
lemma exists_not_hasContraposition : ∃ N J, ¬ HasContraposition N J :=
  ⟨σ, godelImplication, not_hasContraposition_symm_godelImplication⟩

/-- Non-vacuity witness: there exists a negation-implication pair satisfying left
contraposition. -/
lemma exists_hasLeftContraposition : ∃ N J, HasLeftContraposition N J :=
  ⟨σ, lukasiewiczImplication, (hasContraposition_iff_hasLeftContraposition symm_involutive).mp
    hasContraposition_symm_lukasiewiczImplication⟩

/-- Non-tautology witness: there exists a negation-implication pair failing left contraposition. -/
lemma exists_not_hasLeftContraposition : ∃ N J, ¬ HasLeftContraposition N J :=
  ⟨σ, godelImplication, mt (hasContraposition_iff_hasLeftContraposition symm_involutive).mpr
    not_hasContraposition_symm_godelImplication⟩

/-- Non-vacuity witness: there exists a negation-implication pair satisfying right
contraposition. -/
lemma exists_hasRightContraposition : ∃ N J, HasRightContraposition N J :=
  ⟨σ, lukasiewiczImplication, (hasContraposition_iff_hasRightContraposition symm_involutive).mp
    hasContraposition_symm_lukasiewiczImplication⟩

/-- Non-tautology witness: there exists a negation-implication pair failing right
contraposition. -/
lemma exists_not_hasRightContraposition : ∃ N J, ¬ HasRightContraposition N J :=
  ⟨σ, godelImplication, mt (hasContraposition_iff_hasRightContraposition symm_involutive).mpr
    not_hasContraposition_symm_godelImplication⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ satisfying the ordering
property. -/
lemma exists_hasOrderingProperty : ∃ J, HasOrderingProperty J :=
  ⟨godelImplication, hasOrderingProperty_godelImplication⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ failing the ordering
property. -/
lemma exists_not_hasOrderingProperty : ∃ J, ¬ HasOrderingProperty J :=
  ⟨kleeneDienesImplication, not_hasOrderingProperty_kleeneDienesImplication⟩

end CanonicalExamplesAndProfiles
