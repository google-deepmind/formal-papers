module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanSubalgebra

/-!
# Finitely Additive Probability Measures on Boolean Algebras

This module develops finitely additive nonnegative measures and probability measures on abstract
Boolean algebras, their valuation calculus, strict positivity, pullbacks and subalgebra
restrictions, restriction of countably additive probability measures to measurable Boolean
subalgebras, conditional probability, algebraic covariance, and Reichenbach's
conditional-independence covariance factorization:

1. **Finitely additive nonnegative measures (`BooleanAlgebra.AddMeasure`)**: functions `μ : B → ℝ`
   satisfying `μ ⊥ = 0`, `0 ≤ μ a`, and `μ (a ⊔ b) = μ a + μ b` for `Disjoint a b`, equipped with
   `FunLike`, constructor `AddMeasure.ofDisjoint`, monotonicity, relative-difference identities,
   modular valuation `μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b`, subadditivity, finite pairwise-disjoint
   supremum additivity, pullbacks along `BoundedLatticeHom`, and restrictions to
   `BooleanSubalgebra`.
2. **Finitely additive probability measures (`BooleanAlgebra.ProbMeasure`)**: measures normalized
   by `p ⊤ = 1`, bounds `p a ∈ Set.Icc 0 1`, complementation `p aᶜ = 1 - p a`, strict positivity
   `ProbMeasure.IsStrictlyPositive` (`p a = 0 → a = ⊥`) and its order-reflection and strict
   monotonicity consequences, pullbacks and subalgebra restrictions, the bridge
   `ProbMeasure.ofMeasureSubalgebra` from `MeasureTheory.Measure` on measurable Boolean
   subalgebras, and the fundamental product inequality `p (a ⊔ b) * p (a ⊓ b) ≤ p a * p b`.
3. **Conditional probability and algebraic covariance (`ProbMeasure.condProb`, `ProbMeasure.cov`)**:
   conditional probability `p.condProb a b = p (a ⊓ b) / p b`, the law of total probability
   `ProbMeasure.total_prob`, covariance `p.cov a b = p (a ⊓ b) - p a * p b`, symmetry and
   complementation laws, positivity bounds for `0 < p.cov a b`, and Reichenbach's
   conditional-independence covariance factorization `ProbMeasure.cov_eq_of_cond_indep`.
4. **Finite weight measures and separation witnesses**: finite atomic probability measures on
   `Set α` (`ProbMeasure.ofWeights`), the strictly positive fair coin `ProbMeasure.fairCoinBool` on
   `Set Bool` witnessing positive self-covariance `1 / 4` and negative complement covariance
   `-1 / 4`, and the degenerate measure `ProbMeasure.twoPointFinThree` on `Set (Fin 3)` separating
   `ProbMeasure` from `ProbMeasure.IsStrictlyPositive`.

## Main declarations

- `BooleanAlgebra.AddMeasure`, `BooleanAlgebra.AddMeasure.ofDisjoint`,
  `BooleanAlgebra.AddMeasure.mono`, `BooleanAlgebra.AddMeasure.map_sdiff_of_le`,
  `BooleanAlgebra.AddMeasure.map_sdiff`, `BooleanAlgebra.AddMeasure.map_sup_add_map_inf`,
  `BooleanAlgebra.AddMeasure.map_finset_sup_disjoint`, `BooleanAlgebra.AddMeasure.comap`,
  `BooleanAlgebra.AddMeasure.restrictSubalgebra`
- `BooleanAlgebra.ProbMeasure`, `BooleanAlgebra.ProbMeasure.ofDisjoint`,
  `BooleanAlgebra.ProbMeasure.map_compl`, `BooleanAlgebra.ProbMeasure.IsStrictlyPositive`,
  `BooleanAlgebra.ProbMeasure.IsStrictlyPositive.strictMono`,
  `BooleanAlgebra.ProbMeasure.comap`, `BooleanAlgebra.ProbMeasure.restrictSubalgebra`,
  `BooleanAlgebra.ProbMeasure.IsStrictlyPositive.restrictSubalgebra`,
  `BooleanAlgebra.ProbMeasure.ofMeasureSubalgebra`,
  `BooleanAlgebra.ProbMeasure.mul_sub_map_sup_mul_map_inf`,
  `BooleanAlgebra.ProbMeasure.map_sup_mul_map_inf_le`
- `BooleanAlgebra.ProbMeasure.condProb`, `BooleanAlgebra.ProbMeasure.total_prob`,
  `BooleanAlgebra.ProbMeasure.cov`, `BooleanAlgebra.ProbMeasure.cov_compl_right`,
  `BooleanAlgebra.ProbMeasure.cov_compl_left`,
  `BooleanAlgebra.ProbMeasure.one_add_map_inf_sub_pos_of_cov_pos`,
  `BooleanAlgebra.ProbMeasure.cov_eq_of_cond_indep`
- `BooleanAlgebra.ProbMeasure.ofWeights`, `BooleanAlgebra.ProbMeasure.fairCoinBool`,
  `BooleanAlgebra.ProbMeasure.fairCoinBool_isStrictlyPositive`,
  `BooleanAlgebra.ProbMeasure.twoPointFinThree`,
  `BooleanAlgebra.ProbMeasure.not_isStrictlyPositive_twoPointFinThree`
-/

@[expose] public section

namespace BooleanAlgebra

/-! ### Finitely additive nonnegative measures on Boolean algebras -/

/-- A finitely additive nonnegative real-valued measure on a Boolean algebra `B`: a map
`toFun : B → ℝ` sending `⊥` to `0`, taking nonnegative values, and satisfying
`toFun (a ⊔ b) = toFun a + toFun b` whenever `Disjoint a b`. -/
structure AddMeasure (B : Type*) [BooleanAlgebra B] where
  /-- Underlying valuation map `B → ℝ`. -/
  toFun : B → ℝ
  /-- Vanishing at the bottom element `⊥`. -/
  map_bot' : toFun ⊥ = 0
  /-- Pointwise nonnegativity on `B`. -/
  nonneg' (a : B) : 0 ≤ toFun a
  /-- Finite additivity across disjoint binary joins. -/
  map_sup_disjoint' {a b : B} : Disjoint a b → toFun (a ⊔ b) = toFun a + toFun b

namespace AddMeasure

section Basic

variable {B : Type*} [BooleanAlgebra B]

/-- `FunLike` coercion evaluating a finitely additive measure on elements of `B`. -/
instance instFunLike : FunLike (AddMeasure B) B ℝ where
  coe μ := μ.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[simp] lemma toFun_eq_coe (μ : AddMeasure B) : μ.toFun = μ := rfl

@[simp] lemma mk_apply (f : B → ℝ) (hbot : f ⊥ = 0) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ {a b : B}, Disjoint a b → f (a ⊔ b) = f a + f b) (a : B) :
    (⟨f, hbot, hnn, hsup⟩ : AddMeasure B) a = f a := rfl

/-- Two finitely additive measures on `B` are equal iff they agree on every element of `B`. -/
@[ext]
lemma ext {μ ν : AddMeasure B} (h : ∀ a, μ a = ν a) : μ = ν :=
  DFunLike.ext μ ν h

/-- Construct a finitely additive nonnegative measure on `B` from nonnegativity and disjoint binary
additivity, deriving `f ⊥ = 0` automatically from `Disjoint ⊥ ⊥`. -/
def ofDisjoint (f : B → ℝ) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ ⦃a b : B⦄, Disjoint a b → f (a ⊔ b) = f a + f b) : AddMeasure B where
  toFun := f
  map_bot' := by
    have h := hsup (a := ⊥) (b := ⊥) disjoint_bot_left
    rw [bot_sup_eq] at h
    linarith
  nonneg' := hnn
  map_sup_disjoint' hab := hsup hab

@[simp, grind =]
lemma ofDisjoint_apply (f : B → ℝ) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ ⦃a b : B⦄, Disjoint a b → f (a ⊔ b) = f a + f b) (a : B) :
    ofDisjoint f hnn hsup a = f a := rfl

/-- Every finitely additive measure maps `⊥` to `0`. -/
@[simp, grind =]
lemma map_bot (μ : AddMeasure B) : μ ⊥ = 0 := μ.map_bot'

/-- Every finitely additive measure takes nonnegative values. -/
lemma nonneg (μ : AddMeasure B) (a : B) : 0 ≤ μ a := μ.nonneg' a

/-- Finite additivity of `μ` on disjoint elements `a` and `b`. -/
lemma map_sup_disjoint (μ : AddMeasure B) {a b : B} (h : Disjoint a b) :
    μ (a ⊔ b) = μ a + μ b :=
  μ.map_sup_disjoint' h

/-- Monotonicity of a finitely additive nonnegative measure: `a ≤ b` implies `μ a ≤ μ b`. -/
lemma mono (μ : AddMeasure B) {a b : B} (hab : a ≤ b) : μ a ≤ μ b := by
  have h := μ.map_sup_disjoint (disjoint_sdiff_self_right : Disjoint a (b \ a))
  rw [sup_sdiff_cancel_right hab] at h
  linarith [μ.nonneg (b \ a)]

/-- If `a ≤ b` and `μ a < μ b`, then `a < b`. -/
lemma lt_of_le_of_map_lt (μ : AddMeasure B) {a b : B} (hab : a ≤ b) (hm : μ a < μ b) : a < b :=
  lt_of_le_of_ne hab fun h ↦ hm.ne (congrArg μ h)

/-- Measure of a relative difference `b \ a` when `a ≤ b`. -/
lemma map_sdiff_of_le (μ : AddMeasure B) {a b : B} (hab : a ≤ b) :
    μ (b \ a) = μ b - μ a := by
  have h := μ.map_sup_disjoint (disjoint_sdiff_self_right : Disjoint a (b \ a))
  rw [sup_sdiff_cancel_right hab] at h
  linarith

/-- Measure of a general relative difference `a \ b` in terms of `a ⊓ b`. -/
lemma map_sdiff (μ : AddMeasure B) (a b : B) : μ (a \ b) = μ a - μ (a ⊓ b) := by
  have h := μ.map_sup_disjoint (disjoint_inf_sdiff : Disjoint (a ⊓ b) (a \ b))
  rw [sup_inf_sdiff] at h
  linarith

/-- Partition identity `μ (a ⊓ b) + μ (a ⊓ bᶜ) = μ a`. -/
lemma map_inf_add_map_inf_compl (μ : AddMeasure B) (a b : B) :
    μ (a ⊓ b) + μ (a ⊓ bᶜ) = μ a := by
  rw [← sdiff_eq, μ.map_sdiff a b]
  ring

/-- Modular valuation identity `μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b`. -/
lemma map_sup_add_map_inf (μ : AddMeasure B) (a b : B) :
    μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b := by
  have h := μ.map_sup_disjoint (disjoint_sdiff_self_right : Disjoint a (b \ a))
  rw [sup_sdiff_self_right, μ.map_sdiff b a, inf_comm b a] at h
  linarith

/-- Inclusion–exclusion formula for binary joins: `μ (a ⊔ b) = μ a + μ b - μ (a ⊓ b)`. -/
lemma map_sup (μ : AddMeasure B) (a b : B) : μ (a ⊔ b) = μ a + μ b - μ (a ⊓ b) := by
  linarith [μ.map_sup_add_map_inf a b]

/-- Binary subadditivity `μ (a ⊔ b) ≤ μ a + μ b`. -/
lemma map_sup_le (μ : AddMeasure B) (a b : B) : μ (a ⊔ b) ≤ μ a + μ b := by
  linarith [μ.map_sup a b, μ.nonneg (a ⊓ b)]

/-- Finite additivity of `μ` over a `Finset` supremum of pairwise disjoint elements. -/
lemma map_finset_sup_disjoint {ι : Type*} (μ : AddMeasure B) (s : Finset ι) (f : ι → B)
    (hd : (s : Set ι).PairwiseDisjoint f) :
    μ (s.sup f) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hd
    have hdisj : Disjoint (f i) (s.sup f) :=
      Finset.disjoint_sup_right.mpr fun j hj ↦ hd.2 j hj (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sup_insert, μ.map_sup_disjoint hdisj, Finset.sum_insert hi, ih hd.1]

/-- Pullback of a finitely additive measure along a bounded lattice homomorphism `f : A → B`. -/
def comap {A : Type*} [BooleanAlgebra A] (μ : AddMeasure B) (f : BoundedLatticeHom A B) :
    AddMeasure A where
  toFun a := μ (f a)
  map_bot' := by rw [BotHomClass.map_bot f, μ.map_bot]
  nonneg' a := μ.nonneg (f a)
  map_sup_disjoint' {a b} hab := by
    have hdisj : Disjoint (f a) (f b) := by
      rw [disjoint_iff] at hab ⊢
      rw [← InfHomClass.map_inf f a b, hab, BotHomClass.map_bot f]
    rw [SupHomClass.map_sup f a b, μ.map_sup_disjoint hdisj]

@[simp, grind =]
lemma comap_apply {A : Type*} [BooleanAlgebra A] (μ : AddMeasure B) (f : BoundedLatticeHom A B)
    (a : A) : μ.comap f a = μ (f a) := rfl

@[simp]
lemma comap_id (μ : AddMeasure B) : μ.comap (BoundedLatticeHom.id B) = μ := rfl

lemma comap_comp {A C : Type*} [BooleanAlgebra A] [BooleanAlgebra C] (μ : AddMeasure C)
    (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B) :
    μ.comap (g.comp f) = (μ.comap g).comap f := rfl

/-- Restriction of a finitely additive measure `μ` on `B` to a Boolean subalgebra `S`. -/
def restrictSubalgebra (μ : AddMeasure B) (S : BooleanSubalgebra B) : AddMeasure S :=
  μ.comap S.subtype

@[simp, grind =]
lemma restrictSubalgebra_apply (μ : AddMeasure B) (S : BooleanSubalgebra B) (a : S) :
    μ.restrictSubalgebra S a = μ a := rfl

end Basic

end AddMeasure

/-! ### Finitely additive probability measures, strict positivity, and measure-space bridge -/

/-- A finitely additive probability measure on a Boolean algebra `B`: a finitely additive
nonnegative measure normalized by `toFun ⊤ = 1`. -/
structure ProbMeasure (B : Type*) [BooleanAlgebra B] extends AddMeasure B where
  /-- Normalization at the top element `⊤`. -/
  map_top' : toFun ⊤ = 1

namespace ProbMeasure

section Basic

variable {B : Type*} [BooleanAlgebra B]

/-- `FunLike` coercion evaluating a finitely additive probability measure on elements of `B`. -/
instance instFunLike : FunLike (ProbMeasure B) B ℝ where
  coe p := p.toFun
  coe_injective p q h := by
    cases p
    cases q
    congr
    exact AddMeasure.ext (congrFun h)

/-- Coercing `p.toAddMeasure` to `B → ℝ` agrees definitionally with coercing `p`. -/
@[simp, grind =]
lemma coe_toAddMeasure (p : ProbMeasure B) : (p.toAddMeasure : B → ℝ) = p := rfl

/-- Two finitely additive probability measures on `B` are equal iff they agree pointwise. -/
@[ext]
lemma ext {p q : ProbMeasure B} (h : ∀ a, p a = q a) : p = q :=
  DFunLike.ext p q h

/-- Construct a finitely additive probability measure on `B` from `f ⊤ = 1`, nonnegativity, and
disjoint binary additivity (deriving `f ⊥ = 0` automatically). -/
def ofDisjoint (f : B → ℝ) (htop : f ⊤ = 1) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ ⦃a b : B⦄, Disjoint a b → f (a ⊔ b) = f a + f b) : ProbMeasure B where
  toAddMeasure := AddMeasure.ofDisjoint f hnn hsup
  map_top' := htop

@[simp, grind =]
lemma ofDisjoint_apply (f : B → ℝ) (htop : f ⊤ = 1) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ ⦃a b : B⦄, Disjoint a b → f (a ⊔ b) = f a + f b) (a : B) :
    ofDisjoint f htop hnn hsup a = f a := rfl

/-- Every finitely additive probability measure maps `⊥` to `0`. -/
@[simp, grind =]
lemma map_bot (p : ProbMeasure B) : p ⊥ = 0 := p.toAddMeasure.map_bot

/-- Every finitely additive probability measure maps `⊤` to `1`. -/
@[simp, grind =]
lemma map_top (p : ProbMeasure B) : p ⊤ = 1 := p.map_top'

/-- Every probability measure takes nonnegative values. -/
lemma nonneg (p : ProbMeasure B) (a : B) : 0 ≤ p a := p.toAddMeasure.nonneg a

/-- Finite additivity of `p` across disjoint binary joins. -/
lemma map_sup_disjoint (p : ProbMeasure B) {a b : B} (h : Disjoint a b) :
    p (a ⊔ b) = p a + p b :=
  p.toAddMeasure.map_sup_disjoint h

/-- Monotonicity of a probability measure: `a ≤ b` implies `p a ≤ p b`. -/
lemma mono (p : ProbMeasure B) {a b : B} (hab : a ≤ b) : p a ≤ p b :=
  p.toAddMeasure.mono hab

/-- Every probability value is bounded above by `1`. -/
lemma le_one (p : ProbMeasure B) (a : B) : p a ≤ 1 :=
  (p.mono (BooleanAlgebra.le_top a)).trans_eq p.map_top

/-- Every probability value lies in the unit interval `Set.Icc 0 1`. -/
lemma mem_Icc (p : ProbMeasure B) (a : B) : p a ∈ Set.Icc 0 1 :=
  ⟨p.nonneg a, p.le_one a⟩

/-- If `a ≤ b` and `p a < p b`, then `a < b`. -/
lemma lt_of_le_of_map_lt (p : ProbMeasure B) {a b : B} (hab : a ≤ b) (hm : p a < p b) : a < b :=
  p.toAddMeasure.lt_of_le_of_map_lt hab hm

/-- Probability of a relative difference `b \ a` when `a ≤ b`. -/
lemma map_sdiff_of_le (p : ProbMeasure B) {a b : B} (hab : a ≤ b) :
    p (b \ a) = p b - p a :=
  p.toAddMeasure.map_sdiff_of_le hab

/-- Probability of a relative difference `a \ b` in terms of `a ⊓ b`. -/
lemma map_sdiff (p : ProbMeasure B) (a b : B) : p (a \ b) = p a - p (a ⊓ b) :=
  p.toAddMeasure.map_sdiff a b

/-- Partition identity `p (a ⊓ b) + p (a ⊓ bᶜ) = p a`. -/
lemma map_inf_add_map_inf_compl (p : ProbMeasure B) (a b : B) :
    p (a ⊓ b) + p (a ⊓ bᶜ) = p a :=
  p.toAddMeasure.map_inf_add_map_inf_compl a b

/-- Modular valuation identity `p (a ⊔ b) + p (a ⊓ b) = p a + p b`. -/
lemma map_sup_add_map_inf (p : ProbMeasure B) (a b : B) :
    p (a ⊔ b) + p (a ⊓ b) = p a + p b :=
  p.toAddMeasure.map_sup_add_map_inf a b

/-- Inclusion–exclusion formula `p (a ⊔ b) = p a + p b - p (a ⊓ b)`. -/
lemma map_sup (p : ProbMeasure B) (a b : B) : p (a ⊔ b) = p a + p b - p (a ⊓ b) :=
  p.toAddMeasure.map_sup a b

/-- Binary subadditivity `p (a ⊔ b) ≤ p a + p b`. -/
lemma map_sup_le (p : ProbMeasure B) (a b : B) : p (a ⊔ b) ≤ p a + p b :=
  p.toAddMeasure.map_sup_le a b

/-- Finite additivity of `p` over a `Finset` supremum of pairwise disjoint elements. -/
lemma map_finset_sup_disjoint {ι : Type*} (p : ProbMeasure B) (s : Finset ι) (f : ι → B)
    (hd : (s : Set ι).PairwiseDisjoint f) :
    p (s.sup f) = ∑ i ∈ s, p (f i) :=
  p.toAddMeasure.map_finset_sup_disjoint s f hd

/-- Complement law `p aᶜ = 1 - p a`. -/
@[simp, grind =]
lemma map_compl (p : ProbMeasure B) (a : B) : p aᶜ = 1 - p a := by
  have h := p.map_sup_disjoint (disjoint_compl_right (a := a))
  rw [sup_compl_eq_top, p.map_top] at h
  linarith

/-- The complement `aᶜ` has strictly positive probability iff `p a < 1`. -/
@[grind =]
lemma map_compl_pos_iff (p : ProbMeasure B) {a : B} : 0 < p aᶜ ↔ p a < 1 := by
  rw [p.map_compl, sub_pos]

/-- The complement `aᶜ` has zero probability iff `p a = 1`. -/
@[grind =]
lemma map_compl_eq_zero_iff (p : ProbMeasure B) {a : B} : p aᶜ = 0 ↔ p a = 1 := by
  rw [p.map_compl, sub_eq_zero, eq_comm]

/-- Joint complement identity `p (aᶜ ⊓ bᶜ) = 1 + p (a ⊓ b) - p a - p b`. -/
lemma map_compl_inf_compl (p : ProbMeasure B) (a b : B) :
    p (aᶜ ⊓ bᶜ) = 1 + p (a ⊓ b) - p a - p b := by
  rw [← compl_sup, p.map_compl, p.map_sup]
  ring

/-! ### Strict positivity -/

/-- A probability measure `p` on `B` is strictly positive if `⊥` is the only element of measure
zero (`p a = 0 → a = ⊥`). -/
def IsStrictlyPositive (p : ProbMeasure B) : Prop :=
  ∀ ⦃a : B⦄, p a = 0 → a = ⊥

/-- Definitional unfolding of `ProbMeasure.IsStrictlyPositive`. -/
lemma isStrictlyPositive_def (p : ProbMeasure B) :
    p.IsStrictlyPositive = (∀ ⦃a : B⦄, p a = 0 → a = ⊥) := rfl

@[simp, grind =]
lemma isStrictlyPositive_iff (p : ProbMeasure B) :
    p.IsStrictlyPositive ↔ ∀ a : B, p a = 0 → a = ⊥ :=
  ⟨fun h a ha ↦ @h a ha, fun h a ha ↦ h a ha⟩

namespace IsStrictlyPositive

/-- Under strict positivity, `p a = 0` holds iff `a = ⊥`. -/
lemma map_eq_zero_iff {p : ProbMeasure B} (hp : p.IsStrictlyPositive) {a : B} :
    p a = 0 ↔ a = ⊥ :=
  ⟨fun h ↦ hp h, fun h ↦ h ▸ p.map_bot⟩

/-- Under strict positivity, `0 < p a` holds iff `a ≠ ⊥`. -/
lemma map_pos_iff {p : ProbMeasure B} (hp : p.IsStrictlyPositive) {a : B} :
    0 < p a ↔ a ≠ ⊥ :=
  ⟨fun h ha ↦ h.ne' (ha ▸ p.map_bot),
    fun ha ↦ lt_of_le_of_ne (p.nonneg a) (Ne.symm (mt hp.map_eq_zero_iff.mp ha))⟩

/-- Under strict positivity, `p a = 1` holds iff `a = ⊤`. -/
lemma map_eq_one_iff {p : ProbMeasure B} (hp : p.IsStrictlyPositive) {a : B} :
    p a = 1 ↔ a = ⊤ := by
  rw [← p.map_compl_eq_zero_iff, hp.map_eq_zero_iff, compl_eq_bot]

/-- Under strict positivity, `p a < 1` holds iff `a ≠ ⊤`. -/
lemma map_lt_one_iff {p : ProbMeasure B} (hp : p.IsStrictlyPositive) {a : B} :
    p a < 1 ↔ a ≠ ⊤ := by
  rw [← p.map_compl_pos_iff, hp.map_pos_iff, Ne, compl_eq_bot]

/-- Under strict positivity, `a ≤ b` and `p a = p b` force `a = b`. -/
lemma eq_of_le_of_map_eq {p : ProbMeasure B} (hp : p.IsStrictlyPositive) {a b : B}
    (hab : a ≤ b) (hm : p a = p b) : a = b := by
  have h0 : p (b \ a) = 0 := by rw [p.map_sdiff_of_le hab, hm, sub_self]
  exact le_antisymm hab (sdiff_eq_bot_iff.mp (hp h0))

/-- Every strictly positive probability measure on a Boolean algebra is strictly monotone. -/
lemma strictMono {p : ProbMeasure B} (hp : p.IsStrictlyPositive) : StrictMono p := by
  intro a b hab
  have hne : b \ a ≠ ⊥ := fun h ↦ hab.not_ge (sdiff_eq_bot_iff.mp h)
  have hpos : 0 < p (b \ a) := hp.map_pos_iff.mpr hne
  rw [p.map_sdiff_of_le hab.le, sub_pos] at hpos
  exact hpos

/-- Under strict positivity, `a < b` holds iff `a ≤ b` and `p a < p b`. -/
lemma lt_iff_le_and_map_lt {p : ProbMeasure B} (hp : p.IsStrictlyPositive) {a b : B} :
    a < b ↔ a ≤ b ∧ p a < p b :=
  ⟨fun h ↦ ⟨h.le, hp.strictMono h⟩, fun ⟨hab, hm⟩ ↦ p.lt_of_le_of_map_lt hab hm⟩

end IsStrictlyPositive

/-! ### Pullbacks, subalgebra restrictions, and σ-additive probability spaces -/

/-- Pullback of a probability measure along a bounded lattice homomorphism `f : A → B`. -/
def comap {A : Type*} [BooleanAlgebra A] (p : ProbMeasure B) (f : BoundedLatticeHom A B) :
    ProbMeasure A where
  toAddMeasure := p.toAddMeasure.comap f
  map_top' := by simp

@[simp, grind =]
lemma comap_apply {A : Type*} [BooleanAlgebra A] (p : ProbMeasure B) (f : BoundedLatticeHom A B)
    (a : A) : p.comap f a = p (f a) := rfl

@[simp]
lemma comap_id (p : ProbMeasure B) : p.comap (BoundedLatticeHom.id B) = p := rfl

lemma comap_comp {A C : Type*} [BooleanAlgebra A] [BooleanAlgebra C] (p : ProbMeasure C)
    (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B) :
    p.comap (g.comp f) = (p.comap g).comap f := rfl

/-- Strict positivity pulls back along any injective bounded lattice homomorphism. -/
lemma IsStrictlyPositive.comap_of_injective {A : Type*} [BooleanAlgebra A] {p : ProbMeasure B}
    (hp : p.IsStrictlyPositive) {f : BoundedLatticeHom A B} (hf : Function.Injective f) :
    (p.comap f).IsStrictlyPositive := by
  intro a ha
  exact hf ((hp ha).trans (BotHomClass.map_bot f).symm)

/-- Restriction of a probability measure `p` on `B` to a Boolean subalgebra `S`. -/
def restrictSubalgebra (p : ProbMeasure B) (S : BooleanSubalgebra B) : ProbMeasure S :=
  p.comap S.subtype

@[simp, grind =]
lemma restrictSubalgebra_apply (p : ProbMeasure B) (S : BooleanSubalgebra B) (a : S) :
    p.restrictSubalgebra S a = p a := rfl

/-- Strict positivity is preserved upon restricting `p` to any Boolean subalgebra `S`. -/
lemma IsStrictlyPositive.restrictSubalgebra {p : ProbMeasure B} (hp : p.IsStrictlyPositive)
    (S : BooleanSubalgebra B) : (p.restrictSubalgebra S).IsStrictlyPositive :=
  hp.comap_of_injective S.subtype_injective

/-- Restriction of a countably additive Mathlib probability measure `μ` on `(Ω, Σ)` to any
Boolean subalgebra `S : BooleanSubalgebra (Set Ω)` consisting of measurable sets, sending `s : S`
to `μ.real (s : Set Ω)`. -/
noncomputable def ofMeasureSubalgebra {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (S : BooleanSubalgebra (Set Ω)) (hS : ∀ s ∈ S, MeasurableSet s) : ProbMeasure S where
  toFun s := μ.real (s : Set Ω)
  map_bot' := MeasureTheory.measureReal_empty
  nonneg' _ := MeasureTheory.measureReal_nonneg
  map_sup_disjoint' {s t} hd := by
    have hd_set : Disjoint (s : Set Ω) (t : Set Ω) := by
      rw [disjoint_iff] at hd ⊢
      exact congrArg Subtype.val hd
    exact MeasureTheory.measureReal_union hd_set (hS t.val t.property)
  map_top' := MeasureTheory.probReal_univ

@[simp, grind =]
lemma ofMeasureSubalgebra_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (S : BooleanSubalgebra (Set Ω)) (hS : ∀ s ∈ S, MeasurableSet s) (s : S) :
    ofMeasureSubalgebra μ S hS s = μ.real (s : Set Ω) := rfl

/-! ### Fundamental probability product identity and inequality -/

/-- Exact algebraic factorization
`p a * p b - p (a ⊔ b) * p (a ⊓ b) = (p a - p (a ⊓ b)) * (p b - p (a ⊓ b))`. -/
lemma mul_sub_map_sup_mul_map_inf (p : ProbMeasure B) (a b : B) :
    p a * p b - p (a ⊔ b) * p (a ⊓ b) = (p a - p (a ⊓ b)) * (p b - p (a ⊓ b)) := by
  rw [p.map_sup a b]
  ring

/-- Fundamental product inequality `p (a ⊔ b) * p (a ⊓ b) ≤ p a * p b` for any finitely additive
probability measure on a Boolean algebra. -/
theorem map_sup_mul_map_inf_le (p : ProbMeasure B) (a b : B) :
    p (a ⊔ b) * p (a ⊓ b) ≤ p a * p b := by
  have ha : 0 ≤ p a - p (a ⊓ b) := sub_nonneg.mpr (p.mono inf_le_left)
  have hb : 0 ≤ p b - p (a ⊓ b) := sub_nonneg.mpr (p.mono inf_le_right)
  have hprod : 0 ≤ (p a - p (a ⊓ b)) * (p b - p (a ⊓ b)) := mul_nonneg ha hb
  linarith [p.mul_sub_map_sup_mul_map_inf a b]

/-! ### Conditional probability, covariance, and Reichenbach's factorization -/

/-- Conditional probability `p(a | b) := p (a ⊓ b) / p b` on a Boolean algebra (meaningful when
`0 < p b`). -/
noncomputable def condProb (p : ProbMeasure B) (a b : B) : ℝ :=
  p (a ⊓ b) / p b

/-- Definitional unfolding of `ProbMeasure.condProb`. -/
lemma condProb_def (p : ProbMeasure B) (a b : B) :
    p.condProb a b = p (a ⊓ b) / p b := rfl

/-- Conditioning the bottom event `⊥` on any event gives `0`. -/
@[simp, grind =]
lemma condProb_bot_left (p : ProbMeasure B) (b : B) : p.condProb ⊥ b = 0 := by
  simp [condProb]

/-- Self-conditioning law `p(b | b) = 1` when `0 < p b`. -/
lemma condProb_self (p : ProbMeasure B) {b : B} (hb : 0 < p b) : p.condProb b b = 1 := by
  rw [condProb, inf_idem, div_self hb.ne']

/-- If `b ≤ a` and `0 < p b`, then `p(a | b) = 1`. -/
lemma condProb_eq_one_of_le (p : ProbMeasure B) {a b : B} (hba : b ≤ a) (hb : 0 < p b) :
    p.condProb a b = 1 := by
  rw [condProb, inf_eq_right.mpr hba, div_self hb.ne']

/-- If `a` and `b` are disjoint, then `p(a | b) = 0`. -/
lemma condProb_eq_zero_of_disjoint (p : ProbMeasure B) {a b : B} (hab : Disjoint a b) :
    p.condProb a b = 0 := by
  rw [condProb, hab.eq_bot, p.map_bot, zero_div]

/-- Conditional probability is always nonnegative. -/
lemma condProb_nonneg (p : ProbMeasure B) (a b : B) : 0 ≤ p.condProb a b :=
  div_nonneg (p.nonneg (a ⊓ b)) (p.nonneg b)

/-- Conditional probability never exceeds `1`. -/
lemma condProb_le_one (p : ProbMeasure B) (a b : B) : p.condProb a b ≤ 1 :=
  div_le_one_of_le₀ (p.mono inf_le_right) (p.nonneg b)

/-- Complement law in the conditioned argument: `p(aᶜ | b) = 1 - p(a | b)` when `0 < p b`. -/
lemma condProb_compl_left (p : ProbMeasure B) (a : B) {b : B} (hb : 0 < p b) :
    p.condProb aᶜ b = 1 - p.condProb a b := by
  have hpart : p (aᶜ ⊓ b) = p b - p (a ⊓ b) := by
    have h := p.map_inf_add_map_inf_compl b a
    rw [inf_comm b a, inf_comm b aᶜ] at h
    linarith
  rw [condProb, condProb, hpart, sub_div, div_self hb.ne']

/-- Multiplication rule `p b * p(a | b) = p (a ⊓ b)` when `0 < p b`. -/
lemma mul_condProb (p : ProbMeasure B) (a : B) {b : B} (hb : 0 < p b) :
    p b * p.condProb a b = p (a ⊓ b) :=
  mul_div_cancel₀ (p (a ⊓ b)) hb.ne'

/-- Binary law of total probability: for any `c : B` with `0 < p c` and `0 < p cᶜ`,
`p a = p c * p(a | c) + p cᶜ * p(a | cᶜ)`. -/
theorem total_prob (p : ProbMeasure B) (a : B) {c : B} (hc : 0 < p c) (hc' : 0 < p cᶜ) :
    p a = p c * p.condProb a c + p cᶜ * p.condProb a cᶜ := by
  rw [p.mul_condProb a hc, p.mul_condProb a hc', p.map_inf_add_map_inf_compl a c]

/-- Algebraic covariance `cov_p(a, b) := p (a ⊓ b) - p a * p b` on a Boolean algebra. -/
def cov (p : ProbMeasure B) (a b : B) : ℝ :=
  p (a ⊓ b) - p a * p b

/-- Definitional unfolding of `ProbMeasure.cov`. -/
lemma cov_def (p : ProbMeasure B) (a b : B) : p.cov a b = p (a ⊓ b) - p a * p b := rfl

/-- Symmetry of algebraic covariance: `p.cov a b = p.cov b a`. -/
lemma cov_comm (p : ProbMeasure B) (a b : B) : p.cov a b = p.cov b a := by
  rw [cov_def, cov_def, inf_comm, mul_comm]

/-- Covariance of `⊥` on the left with any event vanishes. -/
@[simp, grind =]
lemma cov_bot_left (p : ProbMeasure B) (b : B) : p.cov ⊥ b = 0 := by
  simp [cov_def]

/-- Covariance of `⊥` on the right with any event vanishes. -/
@[simp, grind =]
lemma cov_bot_right (p : ProbMeasure B) (a : B) : p.cov a ⊥ = 0 := by
  simp [cov_def]

/-- Covariance of `⊤` on the left with any event vanishes. -/
@[simp, grind =]
lemma cov_top_left (p : ProbMeasure B) (b : B) : p.cov ⊤ b = 0 := by
  simp [cov_def]

/-- Covariance of `⊤` on the right with any event vanishes. -/
@[simp, grind =]
lemma cov_top_right (p : ProbMeasure B) (a : B) : p.cov a ⊤ = 0 := by
  simp [cov_def]

/-- Self-covariance formula `p.cov a a = p a * (1 - p a)`. -/
lemma cov_self (p : ProbMeasure B) (a : B) : p.cov a a = p a * (1 - p a) := by
  rw [cov_def, inf_idem]
  ring

/-- Complementation in the second argument negates covariance: `p.cov a bᶜ = -p.cov a b`. -/
@[simp, grind =]
lemma cov_compl_right (p : ProbMeasure B) (a b : B) : p.cov a bᶜ = -p.cov a b := by
  have h : p (a ⊓ bᶜ) = p a - p (a ⊓ b) := by linarith [p.map_inf_add_map_inf_compl a b]
  rw [cov_def, cov_def, h, p.map_compl b]
  ring

/-- Complementation in the first argument negates covariance: `p.cov aᶜ b = -p.cov a b`. -/
@[simp, grind =]
lemma cov_compl_left (p : ProbMeasure B) (a b : B) : p.cov aᶜ b = -p.cov a b := by
  rw [p.cov_comm aᶜ b, p.cov_compl_right b a, p.cov_comm b a]

/-- Simultaneous complementation preserves covariance: `p.cov aᶜ bᶜ = p.cov a b`. -/
lemma cov_compl_compl (p : ProbMeasure B) (a b : B) : p.cov aᶜ bᶜ = p.cov a b := by
  simp

/-- Positive covariance implies `0 < p (a ⊓ b)`. -/
lemma map_inf_pos_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    0 < p (a ⊓ b) := by
  rw [cov_def] at hcov
  linarith [mul_nonneg (p.nonneg a) (p.nonneg b)]

/-- Positive covariance implies `0 < p a`. -/
lemma map_pos_left_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    0 < p a :=
  (p.map_inf_pos_of_cov_pos hcov).trans_le (p.mono inf_le_left)

/-- Positive covariance implies `0 < p b`. -/
lemma map_pos_right_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    0 < p b :=
  (p.map_inf_pos_of_cov_pos hcov).trans_le (p.mono inf_le_right)

/-- Positive covariance implies `p a < 1`. -/
lemma map_lt_one_left_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    p a < 1 := by
  rw [← p.map_compl_pos_iff]
  exact p.map_pos_left_of_cov_pos ((p.cov_compl_compl a b).symm ▸ hcov)

/-- Positive covariance implies `p b < 1`. -/
lemma map_lt_one_right_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    p b < 1 := by
  rw [← p.map_compl_pos_iff]
  exact p.map_pos_right_of_cov_pos ((p.cov_compl_compl a b).symm ▸ hcov)

/-- Positive covariance implies `0 < 1 + p (a ⊓ b) - p a - p b` (`= p (aᶜ ⊓ bᶜ)`). -/
lemma one_add_map_inf_sub_pos_of_cov_pos (p : ProbMeasure B) {a b : B} (hcov : 0 < p.cov a b) :
    0 < 1 + p (a ⊓ b) - p a - p b := by
  rw [← p.map_compl_inf_compl a b]
  exact p.map_inf_pos_of_cov_pos ((p.cov_compl_compl a b).symm ▸ hcov)

/-- Reichenbach's conditional-independence covariance factorization: if `c` has nontrivial
probability (`0 < p c` and `0 < p cᶜ`) and screens off `a` from `b` (`p(a ⊓ b | c) =
p(a | c) * p(b | c)` and `p(a ⊓ b | cᶜ) = p(a | cᶜ) * p(b | cᶜ)`), then
`p.cov a b = p c * p cᶜ * (p(a | c) - p(a | cᶜ)) * (p(b | c) - p(b | cᶜ))`. -/
theorem cov_eq_of_cond_indep (p : ProbMeasure B) {a b c : B}
    (hc : 0 < p c) (hc' : 0 < p cᶜ)
    (h1 : p.condProb (a ⊓ b) c = p.condProb a c * p.condProb b c)
    (h2 : p.condProb (a ⊓ b) cᶜ = p.condProb a cᶜ * p.condProb b cᶜ) :
    p.cov a b = p c * p cᶜ * (p.condProb a c - p.condProb a cᶜ) *
      (p.condProb b c - p.condProb b cᶜ) := by
  let α₁ := p.condProb a c
  let α₀ := p.condProb a cᶜ
  let β₁ := p.condProb b c
  let β₀ := p.condProb b cᶜ
  have ha : p a = p c * α₁ + (1 - p c) * α₀ := by
    simpa [α₁, α₀] using p.total_prob a hc hc'
  have hb : p b = p c * β₁ + (1 - p c) * β₀ := by
    simpa [β₁, β₀] using p.total_prob b hc hc'
  have hab : p (a ⊓ b) = p c * (α₁ * β₁) + (1 - p c) * (α₀ * β₀) := by
    have htot := p.total_prob (a ⊓ b) hc hc'
    rw [h1, h2, p.map_compl c] at htot
    exact htot
  change p (a ⊓ b) - p a * p b = p c * p cᶜ * (α₁ - α₀) * (β₁ - β₀)
  rw [hab, ha, hb, p.map_compl c]
  ring

end Basic

/-! ### Finite weight probability measures and benchmark separation witnesses -/

section FiniteWeightsAndWitnesses

/-- Atomic probability measure on `Set α` (`[Fintype α]`) induced by nonnegative weights
`w : α → ℝ` summing to `1`, sending `s : Set α` to `∑ x : α, s.indicator w x`. -/
noncomputable def ofWeights {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) : ProbMeasure (Set α) where
  toFun s := ∑ x, s.indicator w x
  map_bot' := by simp
  nonneg' s := Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun y _ ↦ hw y) x
  map_sup_disjoint' {s t} hst := by
    simp only [Set.indicator_union_of_disjoint hst, Finset.sum_add_distrib]
  map_top' := by simpa using hsum

/-- Definitional evaluation of `ProbMeasure.ofWeights` on a subset `s : Set α`. -/
lemma ofWeights_apply {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) (s : Set α) :
    ofWeights w hw hsum s = ∑ x, s.indicator w x := rfl

@[simp, grind =]
lemma ofWeights_singleton {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) (x : α) :
    ofWeights w hw hsum {x} = w x := by
  classical
  rw [ofWeights_apply]
  simp [Set.indicator_singleton]

/-- `ProbMeasure.ofWeights w hw hsum` is strictly positive iff every point has strictly positive
weight `0 < w x`. -/
lemma isStrictlyPositive_ofWeights_iff {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) :
    (ofWeights w hw hsum).IsStrictlyPositive ↔ ∀ x, 0 < w x := by
  refine ⟨fun hp x ↦ ?_, fun hpos s hs ↦ ?_⟩
  · refine lt_of_le_of_ne (hw x) fun h0 ↦ ?_
    have h0' : ofWeights w hw hsum {x} = 0 := by rw [ofWeights_singleton, ← h0]
    exact (Set.singleton_nonempty x).ne_empty (hp h0')
  · by_contra hne
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hle : w x ≤ ofWeights w hw hsum s := by
      have hsub : ({x} : Set α) ≤ s := Set.singleton_subset_iff.mpr hx
      simpa [ofWeights_singleton] using (ofWeights w hw hsum).mono hsub
    linarith [hpos x]

/-- Concrete fair coin probability measure on `Set Bool` putting mass `1 / 2` on `true` and
`1 / 2` on `false`. -/
noncomputable def fairCoinBool : ProbMeasure (Set Bool) :=
  ofWeights (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by norm_num)

@[simp, grind =]
lemma fairCoinBool_singleton (b : Bool) : fairCoinBool {b} = 1 / 2 := by
  simp [fairCoinBool]

/-- The fair coin measure on `Set Bool` is strictly positive. -/
theorem fairCoinBool_isStrictlyPositive : fairCoinBool.IsStrictlyPositive := by
  rw [fairCoinBool, isStrictlyPositive_ofWeights_iff]
  intro _
  norm_num

/-- Positive self-covariance witness on `Set Bool`: `fairCoinBool.cov {true} {true} = 1 / 4`. -/
theorem fairCoinBool_cov_true_self : fairCoinBool.cov {true} {true} = 1 / 4 := by
  rw [fairCoinBool.cov_self, fairCoinBool_singleton]
  norm_num

/-- Negative complement-covariance witness on `Set Bool`:
`fairCoinBool.cov {true} {false} = -1 / 4`. -/
theorem fairCoinBool_cov_true_false : fairCoinBool.cov {true} {false} = -1 / 4 := by
  have hdisj : ({true} : Set Bool) ⊓ {false} = ⊥ := by
    ext b
    cases b <;> simp
  rw [cov_def, hdisj, fairCoinBool.map_bot, fairCoinBool_singleton, fairCoinBool_singleton]
  norm_num

/-- Concrete probability measure on `Set (Fin 3)` putting mass `1 / 2` on `0`, `1 / 2` on `1`,
and `0` on `2`. -/
noncomputable def twoPointFinThree : ProbMeasure (Set (Fin 3)) :=
  ofWeights (fun i : Fin 3 ↦ if i = 2 then 0 else 1 / 2)
    (fun i ↦ by split_ifs <;> norm_num)
    (by
      have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [huniv]
      norm_num)

@[simp, grind =]
lemma twoPointFinThree_singleton_zero : twoPointFinThree {0} = 1 / 2 := by
  simp [twoPointFinThree]

@[simp, grind =]
lemma twoPointFinThree_singleton_one : twoPointFinThree {1} = 1 / 2 := by
  simp [twoPointFinThree]

@[simp, grind =]
lemma twoPointFinThree_singleton_two : twoPointFinThree {2} = 0 := by
  simp [twoPointFinThree]

/-- Separation witness: `twoPointFinThree` is a genuine `ProbMeasure` on `Set (Fin 3)` that is not
strictly positive (since `{2} ≠ ⊥` has probability `0`). -/
theorem not_isStrictlyPositive_twoPointFinThree : ¬ twoPointFinThree.IsStrictlyPositive := by
  rw [twoPointFinThree, isStrictlyPositive_ofWeights_iff]
  push Not
  exact ⟨2, by norm_num⟩

end FiniteWeightsAndWitnesses

end ProbMeasure

end BooleanAlgebra
