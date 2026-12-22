module

public import PaperLib.Logic.Propositional.BasicLogic.Specialization

/-!
# Chang MV-Algebra Order Calculus, Distance Metric, and Partial Addition

This module develops the equational, order-theoretic, metric, and partial-addition calculus of
Chang's MV-algebras (`MVAlgebra`): extensionality of `MVAlgebra` instances (`MVAlgebra.ext_inst`),
iterated additive multiples (`MVAlgebra.mvNSMul`), multiplicative powers (`MVAlgebra.mvPow`),
Chang's symmetric distance metric (`MVAlgebra.mvDist`), partial addition and partial natural
multiples (`MVAlgebra.IsPartialAddDefined`, `MVAlgebra.IsPartialNSMulDefined`), infinitesimals,
Archimedean MV-algebras, and MV-chains (`MVAlgebra.IsInfinitesimal`, `MVAlgebra.IsArchimedeanMV`,
`MVAlgebra.IsMVChain`), four-way `List.TFAE` order characterization (`MVAlgebra.mvLe_tfae`),
distance metric and operation subadditivity laws, partial cancellation, Riesz decomposition, and
nontrivial witnesses on `Set.Icc (0 : ℤ) 2`.

## Main declarations

- `MVAlgebra.ext_inst`, `MVAlgebra.mvNSMul`, `MVAlgebra.mvPow`, `MVAlgebra.mvDist`: instance
  extensionality, iterated `⊕`-multiples, iterated `⊙`-powers, and Chang's symmetric distance
  `d(x, y) = (x ⊖ y) ⊕ (y ⊖ x)`.
- `MVAlgebra.IsPartialAddDefined`, `MVAlgebra.IsPartialNSMulDefined`,
  `MVAlgebra.IsInfinitesimal`, `MVAlgebra.IsArchimedeanMV`, `MVAlgebra.IsMVChain`: partial addition,
  partial natural multiples, infinitesimals, Archimedean MV-algebras, and linearly ordered
  MV-chains.
- `MVAlgebra.mvLe_tfae`, `MVAlgebra.mvDist_eq_zero_iff`, `MVAlgebra.mvDist_triangle`,
  `MVAlgebra.exists_mvAdd_of_mvLe_mvAdd`: 4-way `List.TFAE` order characterization, distance metric
  laws and operation subadditivity, partial cancellation, and Riesz decomposition.
- `MVAlgebra.isMVChain_icc_two_int`, `MVAlgebra.isArchimedeanMV_icc_two_int`: positive witnesses
  on `Set.Icc (0 : ℤ) 2`.
-/

@[expose] public section

namespace MVAlgebra

/-! ### Iterated Operations, Chang Distance, and Partial Addition Predicates -/

section ExtInst

/-- Extensionality for `MVAlgebra` instances on the same carrier `A`. -/
@[ext]
theorem ext_inst {A : Type*} {M₁ M₂ : MVAlgebra A}
    (hAdd : ∀ x y : A, @mvAdd A M₁ x y = @mvAdd A M₂ x y)
    (hNeg : ∀ x : A, @mvNeg A M₁ x = @mvNeg A M₂ x)
    (hZero : @mvZero A M₁ = @mvZero A M₂) : M₁ = M₂ := by
  cases M₁ with | mk f₁ g₁ z₁ _ _ _ _ _ _ =>
  cases M₂ with | mk f₂ g₂ z₂ _ _ _ _ _ _ =>
  have hA : f₁ = f₂ := funext fun x ↦ funext fun y ↦ hAdd x y
  have hN : g₁ = g₂ := funext hNeg
  dsimp only at hZero
  subst hA hN hZero
  rfl

end ExtInst

section IteratedDistancePartial

variable {A : Type*} [MVAlgebra A]

/-- Iterated `n`-fold Łukasiewicz sum `n · x` in an MV-algebra (`0 · x = 0`,
`(n + 1) · x = (n · x) ⊕ x`). -/
def mvNSMul : ℕ → A → A
  | 0, _ => mvZero
  | n + 1, x => mvAdd (mvNSMul n x) x

/-- Definitional characterization of `MVAlgebra.mvNSMul` via `Nat.rec`. -/
theorem mvNSMul_def (n : ℕ) (x : A) :
    mvNSMul n x = Nat.rec mvZero (fun _ acc ↦ mvAdd acc x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (mvAdd · x) ih

@[simp, grind =] theorem mvNSMul_zero (x : A) : mvNSMul 0 x = mvZero := rfl

@[simp, grind =] theorem mvNSMul_succ (n : ℕ) (x : A) :
    mvNSMul (n + 1) x = mvAdd (mvNSMul n x) x := rfl

/-- The one-fold Łukasiewicz sum `1 · x` equals `x`. -/
@[grind =] theorem mvNSMul_one (x : A) : mvNSMul 1 x = x := zero_mvAdd x

@[simp, grind =] theorem mvNSMul_mvZero (n : ℕ) : mvNSMul n (mvZero : A) = mvZero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mvNSMul_succ, ih, mvAdd_zero]

/-- Iterated `n`-th Łukasiewicz power `x^(n)` in an MV-algebra (`x^(0) = 1`,
`x^(n + 1) = x^(n) ⊙ x`). -/
def mvPow : A → ℕ → A
  | _, 0 => mvOne
  | x, n + 1 => mvMul (mvPow x n) x

/-- Definitional characterization of `MVAlgebra.mvPow` via `Nat.rec`. -/
theorem mvPow_def (x : A) (n : ℕ) :
    mvPow x n = Nat.rec mvOne (fun _ acc ↦ mvMul acc x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (mvMul · x) ih

@[simp, grind =] theorem mvPow_zero (x : A) : mvPow x 0 = mvOne := rfl

@[simp, grind =] theorem mvPow_succ (x : A) (n : ℕ) :
    mvPow x (n + 1) = mvMul (mvPow x n) x := rfl

/-- The first Łukasiewicz power `x^(1)` equals `x`. -/
@[grind =] theorem mvPow_one (x : A) : mvPow x 1 = x := one_mvMul x

@[simp, grind =] theorem mvOne_mvPow (n : ℕ) : mvPow (mvOne : A) n = mvOne := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mvPow_succ, ih, mvMul_one]

/-- Chang's symmetric distance `d(x, y) := (x ⊖ y) ⊕ (y ⊖ x)` in an MV-algebra. -/
def mvDist (x y : A) : A := mvAdd (mvSub x y) (mvSub y x)

/-- Definitional expansion of `MVAlgebra.mvDist`. -/
theorem mvDist_def (x y : A) : mvDist x y = mvAdd (mvSub x y) (mvSub y x) := rfl

/-- Partial addition of `x` and `y` is defined (`x ⊥ y`) if `x ⊙ y = 0`. -/
def IsPartialAddDefined (x y : A) : Prop := mvMul x y = mvZero

/-- Definitional expansion of `MVAlgebra.IsPartialAddDefined`. -/
theorem isPartialAddDefined_def (x y : A) :
    IsPartialAddDefined x y = (mvMul x y = mvZero) := rfl

@[simp, grind =] theorem isPartialAddDefined_iff {x y : A} :
    IsPartialAddDefined x y ↔ mvMul x y = mvZero := Iff.rfl

/-- Recursive predicate expressing that the `n`-fold partial multiple of `x` is defined in `A`. -/
def IsPartialNSMulDefined : ℕ → A → Prop
  | 0, _ => True
  | n + 1, x => IsPartialNSMulDefined n x ∧ IsPartialAddDefined (mvNSMul n x) x

/-- Definitional characterization of `MVAlgebra.IsPartialNSMulDefined` via `Nat.rec`. -/
theorem isPartialNSMulDefined_def (n : ℕ) (x : A) :
    IsPartialNSMulDefined n x ↔
      Nat.rec True (fun k acc ↦ acc ∧ IsPartialAddDefined (mvNSMul k x) x) n := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact and_congr_left' ih

@[simp] theorem isPartialNSMulDefined_zero (x : A) : IsPartialNSMulDefined 0 x := trivial

@[simp, grind =] theorem isPartialNSMulDefined_succ (n : ℕ) (x : A) :
    IsPartialNSMulDefined (n + 1) x ↔
      IsPartialNSMulDefined n x ∧ IsPartialAddDefined (mvNSMul n x) x := Iff.rfl

/-- An element `x : A` of an MV-algebra is *infinitesimal* if `(n + 1) · x` is defined as a
partial multiple for every `n : ℕ`. -/
def IsInfinitesimal (x : A) : Prop :=
  ∀ n : ℕ, IsPartialNSMulDefined (n + 1) x

/-- Definitional expansion of `MVAlgebra.IsInfinitesimal`. -/
theorem isInfinitesimal_def (x : A) :
    IsInfinitesimal x = (∀ n : ℕ, IsPartialNSMulDefined (n + 1) x) := rfl

@[simp, grind =] theorem isInfinitesimal_iff {x : A} :
    IsInfinitesimal x ↔ ∀ n : ℕ, IsPartialNSMulDefined (n + 1) x := Iff.rfl

variable (A) in
/-- An MV-algebra `A` is *Archimedean* if `mvZero` is its only infinitesimal element. -/
def IsArchimedeanMV : Prop :=
  ∀ ⦃x : A⦄, IsInfinitesimal x → x = mvZero

variable (A) in
/-- Definitional expansion of `MVAlgebra.IsArchimedeanMV`. -/
theorem isArchimedeanMV_def :
    IsArchimedeanMV A = (∀ ⦃x : A⦄, IsInfinitesimal x → x = mvZero) := rfl

@[simp, grind =] theorem isArchimedeanMV_iff :
    IsArchimedeanMV A ↔ ∀ ⦃x : A⦄, IsInfinitesimal x → x = mvZero := Iff.rfl

variable (A) in
/-- An MV-algebra `A` is an *MV-chain* (linearly ordered MV-algebra) if `A` is nontrivial and
`mvLe` is total on `A`. -/
def IsMVChain : Prop :=
  Nontrivial A ∧ ∀ x y : A, mvLe x y ∨ mvLe y x

variable (A) in
/-- Definitional expansion of `MVAlgebra.IsMVChain`. -/
theorem isMVChain_def :
    IsMVChain A = (Nontrivial A ∧ ∀ x y : A, mvLe x y ∨ mvLe y x) := rfl

@[simp, grind =] theorem isMVChain_iff :
    IsMVChain A ↔ Nontrivial A ∧ ∀ x y : A, mvLe x y ∨ mvLe y x := Iff.rfl

end IteratedDistancePartial

/-! ### Order Characterizations, Iterated Laws, Distance Metric, and Partial Sums -/

section OrderAndDistanceCalculus

variable {A : Type*} [MVAlgebra A]

/-- Negation of `mvMul` via De Morgan duality: `¬(x ⊙ y) = ¬x ⊕ ¬y`. -/
@[simp, grind =] theorem mvNeg_mvMul (x y : A) :
    mvNeg (mvMul x y) = mvAdd (mvNeg x) (mvNeg y) := by
  rw [mvMul_def, mvNeg_neg]

/-- Negation of `mvAdd` via De Morgan duality: `¬(x ⊕ y) = ¬x ⊙ ¬y`. -/
theorem mvNeg_mvAdd (x y : A) : mvNeg (mvAdd x y) = mvMul (mvNeg x) (mvNeg y) := by
  rw [mvMul_def, mvNeg_neg, mvNeg_neg]

/-- Negation of `mvSup` via De Morgan duality: `¬(x ∨ y) = ¬x ∧ ¬y`. -/
theorem mvNeg_mvSup (x y : A) : mvNeg (mvSup x y) = mvInf (mvNeg x) (mvNeg y) := by
  rw [mvInf_def, mvNeg_neg, mvNeg_neg]

/-- Negation of `mvInf` via De Morgan duality: `¬(x ∧ y) = ¬x ∨ ¬y`. -/
@[simp, grind =] theorem mvNeg_mvInf (x y : A) :
    mvNeg (mvInf x y) = mvSup (mvNeg x) (mvNeg y) := by
  rw [mvInf_def, mvNeg_neg]

/-- Negation of `mvImp`: `¬(x →_W y) = x ⊖ y`. -/
theorem mvNeg_mvImp (x y : A) : mvNeg (mvImp x y) = mvSub x y := by
  rw [mvImp_def, mvNeg_mvAdd, mvNeg_neg, mvSub_def]

/-- Negation of `mvSub`: `¬(x ⊖ y) = x →_W y`. -/
@[simp, grind =] theorem mvNeg_mvSub (x y : A) : mvNeg (mvSub x y) = mvImp x y := by
  rw [← mvNeg_mvImp, mvNeg_neg]

/-- Contraposition identity for truncated subtraction: `¬x ⊖ ¬y = y ⊖ x`. -/
theorem mvSub_mvNeg (x y : A) : mvSub (mvNeg x) (mvNeg y) = mvSub y x := by
  rw [mvSub_def, mvNeg_neg, mvMul_comm, ← mvSub_def]

/-- Truncated subtraction by `mvOne` vanishes: `x ⊖ 1 = 0`. -/
@[simp, grind =] theorem mvSub_one (x : A) : mvSub x mvOne = mvZero := by
  rw [mvSub_def, mvNeg_one, mvMul_zero]

/-- Truncated subtraction from `mvOne` equals negation: `1 ⊖ x = ¬x`. -/
@[simp, grind =] theorem one_mvSub (x : A) : mvSub mvOne x = mvNeg x := by
  rw [mvSub_def, one_mvMul]

/-- Upper bound `x ⊙ y ≤ x` for Łukasiewicz conjunction. -/
theorem mvMul_le_left (x y : A) : mvLe (mvMul x y) x := by
  simpa only [mvMul_one] using mvMul_mono (mvLe_refl x) (mvLe_one y)

/-- Upper bound `x ⊙ y ≤ y` for Łukasiewicz conjunction. -/
theorem mvMul_le_right (x y : A) : mvLe (mvMul x y) y :=
  mvMul_comm y x ▸ mvMul_le_left y x

/-- Upper bound `x ⊙ y ≤ x ∧ y`. -/
theorem mvMul_le_mvInf (x y : A) : mvLe (mvMul x y) (mvInf x y) :=
  le_mvInf (mvMul_le_left x y) (mvMul_le_right x y)

/-- Lower bound `x ≤ x ⊕ y` for Łukasiewicz disjunction. -/
theorem mvLe_mvAdd_left (x y : A) : mvLe x (mvAdd x y) := by
  simpa only [mvAdd_zero] using mvAdd_mono (mvLe_refl x) (zero_mvLe y)

/-- Lower bound `y ≤ x ⊕ y` for Łukasiewicz disjunction. -/
theorem mvLe_mvAdd_right (x y : A) : mvLe y (mvAdd x y) :=
  mvAdd_comm y x ▸ mvLe_mvAdd_left y x

/-- Lower bound `x ∨ y ≤ x ⊕ y`. -/
theorem mvSup_le_mvAdd (x y : A) : mvLe (mvSup x y) (mvAdd x y) :=
  mvSup_le (mvLe_mvAdd_left x y) (mvLe_mvAdd_right x y)

/-- Upper bound `x ⊖ y ≤ x` for truncated subtraction. -/
theorem mvSub_le_self (x y : A) : mvLe (mvSub x y) x := mvMul_le_left x (mvNeg y)

/-- Monotonicity of `mvSub`: `x₁ ≤ x₂` and `y₂ ≤ y₁` imply `x₁ ⊖ y₁ ≤ x₂ ⊖ y₂`. -/
theorem mvSub_mono {x₁ x₂ y₁ y₂ : A} (hx : mvLe x₁ x₂) (hy : mvLe y₂ y₁) :
    mvLe (mvSub x₁ y₁) (mvSub x₂ y₂) :=
  mvMul_mono hx (mvNeg_mvLe_mvNeg_iff.mpr hy)

/-- Monotonicity of `mvNSMul`: `x ≤ y → n · x ≤ n · y`. -/
theorem mvNSMul_mono {x y : A} (h : mvLe x y) (n : ℕ) : mvLe (mvNSMul n x) (mvNSMul n y) := by
  induction n with
  | zero => exact mvLe_refl mvZero
  | succ n ih => exact mvAdd_mono ih h

/-- Monotonicity of `mvPow`: `x ≤ y → x^(n) ≤ y^(n)`. -/
theorem mvPow_mono {x y : A} (h : mvLe x y) (n : ℕ) : mvLe (mvPow x n) (mvPow y n) := by
  induction n with
  | zero => exact mvLe_refl mvOne
  | succ n ih => exact mvMul_mono ih h

/-- Self-annihilation `x ⊙ ¬x = 0`. -/
@[simp, grind =] theorem mvMul_mvNeg_self (x : A) : mvMul x (mvNeg x) = mvZero :=
  mvSub_self x

/-- Self-annihilation `¬x ⊙ x = 0`. -/
@[simp, grind =] theorem mvNeg_mvMul_self (x : A) : mvMul (mvNeg x) x = mvZero := by
  rw [mvMul_comm, mvMul_mvNeg_self]

/-- Characterization `mvLe x y ↔ mvSub x y = mvZero`. -/
theorem mvLe_iff_mvSub_eq_zero {x y : A} : mvLe x y ↔ mvSub x y = mvZero := by
  have hz1 : mvNeg (mvZero : A) = mvOne := rfl
  rw [mvLe_iff_mvImp_eq_one, ← mvNeg_mvImp]
  exact ⟨fun h ↦ by rw [h, mvNeg_one], fun h ↦ by
    have h' := congrArg mvNeg h; rwa [mvNeg_neg, hz1] at h'⟩

/-- Join formula `x ∨ y = (x ⊖ y) ⊕ y`. -/
theorem mvSup_eq_mvSub_mvAdd (x y : A) : mvSup x y = mvAdd (mvSub x y) y := by
  rw [mvSup_def]
  exact congrArg (mvAdd · y) (mvNeg_mvImp x y)

/-- Commuted join formula `x ∨ y = x ⊕ (y ⊖ x)`. -/
theorem mvSup_eq_mvAdd_mvSub (x y : A) : mvSup x y = mvAdd x (mvSub y x) := by
  rw [mvSup_comm, mvSup_eq_mvSub_mvAdd, mvAdd_comm]

/-- Cancellation `x ⊕ (y ⊖ x) = y` when `x ≤ y`. -/
theorem mvAdd_mvSub_of_mvLe {x y : A} (h : mvLe x y) : mvAdd x (mvSub y x) = y := by
  rw [← mvSup_eq_mvAdd_mvSub, mvSup_eq_right_of_mvLe h]

/-- Characterization `mvLe x y ↔ ∃ u : A, mvAdd x u = y`. -/
theorem mvLe_iff_exists_mvAdd {x y : A} : mvLe x y ↔ ∃ u : A, mvAdd x u = y := by
  refine ⟨fun h ↦ ⟨mvSub y x, mvAdd_mvSub_of_mvLe h⟩, ?_⟩
  rintro ⟨u, rfl⟩
  exact mvLe_mvAdd_left x u

/-- Four-way `List.TFAE` characterization of the natural MV-order `mvLe x y`. -/
theorem mvLe_tfae (x y : A) :
    List.TFAE [mvLe x y, mvImp x y = mvOne, mvSub x y = mvZero, ∃ u : A, mvAdd x u = y] := by
  tfae_have 1 ↔ 2 := mvLe_iff_mvImp_eq_one
  tfae_have 1 ↔ 3 := mvLe_iff_mvSub_eq_zero
  tfae_have 1 ↔ 4 := mvLe_iff_exists_mvAdd
  tfae_finish

/-- Residuation for truncated subtraction: `mvSub x y ≤ z ↔ x ≤ y ⊕ z`. -/
theorem mvSub_le_iff {x y z : A} : mvLe (mvSub x y) z ↔ mvLe x (mvAdd y z) := by
  rw [mvSub_def, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp, mvImp_def, mvNeg_neg]

/-- `mvLe x mvZero` holds iff `x = mvZero`. -/
@[simp, grind =] theorem mvLe_zero_iff {x : A} : mvLe x mvZero ↔ x = mvZero :=
  ⟨fun h ↦ mvLe_antisymm h (zero_mvLe x), fun h ↦ h ▸ mvLe_refl _⟩

/-- `mvLe mvOne x` holds iff `x = mvOne`. -/
@[simp, grind =] theorem one_mvLe_iff {x : A} : mvLe mvOne x ↔ x = mvOne :=
  ⟨fun h ↦ mvLe_antisymm (mvLe_one x) h, fun h ↦ h ▸ mvLe_refl _⟩

/-- `mvAdd x y = mvZero` iff `x = mvZero ∧ y = mvZero`. -/
@[simp, grind =] theorem mvAdd_eq_zero_iff {x y : A} :
    mvAdd x y = mvZero ↔ x = mvZero ∧ y = mvZero := by
  refine ⟨fun h ↦ ⟨mvLe_zero_iff.mp (h ▸ mvLe_mvAdd_left x y),
    mvLe_zero_iff.mp (h ▸ mvLe_mvAdd_right x y)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact mvAdd_zero mvZero

/-- Nontriviality of an MV-algebra is equivalent to `mvOne ≠ mvZero`. -/
theorem nontrivial_iff_mvOne_ne_mvZero : Nontrivial A ↔ (mvOne : A) ≠ mvZero := by
  refine ⟨fun ⟨x, y, hxy⟩ h10 ↦ hxy ?_, fun h ↦ ⟨mvOne, mvZero, h⟩⟩
  have hx0 : x = mvZero := mvLe_antisymm (h10 ▸ mvLe_one x) (zero_mvLe x)
  have hy0 : y = mvZero := mvLe_antisymm (h10 ▸ mvLe_one y) (zero_mvLe y)
  exact hx0.trans hy0.symm

/-- Orthogonality of mutual truncated differences: `(x ⊖ y) ∧ (y ⊖ x) = 0`. -/
@[simp, grind =] theorem mvSub_mvInf_mvSub (x y : A) :
    mvInf (mvSub x y) (mvSub y x) = mvZero := by
  have h := congrArg mvNeg (PaperLib.MVAlgebra.mvSup_mvImp_mvImp x y)
  rwa [mvNeg_mvSup, mvNeg_mvImp, mvNeg_mvImp, mvNeg_one] at h

/-- Decomposition `(x ⊖ y) ⊕ (x ∧ y) = x` in any MV-algebra. -/
theorem mvSub_mvAdd_mvInf (x y : A) : mvAdd (mvSub x y) (mvInf x y) = x := by
  have hinf : mvInf x y = mvNeg (mvAdd (mvNeg x) (mvSub x y)) := by
    rw [mvInf_def, mvSup_eq_mvAdd_mvSub, mvSub_mvNeg]
  rw [hinf, mvAdd_comm, ← mvSup_def, mvSup_comm, mvSup_eq_right_of_mvLe (mvSub_le_self x y)]

/-- Disjoint elements multiply to `0`: `x ∧ y = 0 → x ⊙ y = 0`. -/
theorem mvMul_eq_zero_of_mvInf_eq_zero {x y : A} (h : mvInf x y = mvZero) :
    mvMul x y = mvZero :=
  mvLe_zero_iff.mp (h ▸ mvMul_le_mvInf x y)

/-- Disjoint elements have Łukasiewicz sum equal to their join: `x ∧ y = 0 → x ⊕ y = x ∨ y`. -/
theorem mvAdd_eq_mvSup_of_mvInf_eq_zero {x y : A} (h : mvInf x y = mvZero) :
    mvAdd x y = mvSup x y := by
  have hy : mvSub y x = y := by
    have hd := mvSub_mvAdd_mvInf y x
    rwa [mvInf_comm, h, mvAdd_zero] at hd
  rw [mvSup_eq_mvAdd_mvSub, hy]

/-- Left distributivity of `mvAdd` over `mvInf`: `x ⊕ (y ∧ z) = (x ⊕ y) ∧ (x ⊕ z)`. -/
theorem mvAdd_mvInf (x y z : A) : mvAdd x (mvInf y z) = mvInf (mvAdd x y) (mvAdd x z) := by
  refine mvLe_antisymm (le_mvInf (mvAdd_mono (mvLe_refl x) (mvInf_le_left y z))
    (mvAdd_mono (mvLe_refl x) (mvInf_le_right y z))) ?_
  have h1 : mvLe (mvSub (mvInf (mvAdd x y) (mvAdd x z)) x) (mvInf y z) := by
    rw [le_mvInf_iff, mvSub_le_iff, mvSub_le_iff]
    exact ⟨mvInf_le_left _ _, mvInf_le_right _ _⟩
  exact mvSub_le_iff.mp h1

/-- Right distributivity of `mvAdd` over `mvInf`: `(x ∧ y) ⊕ z = (x ⊕ z) ∧ (y ⊕ z)`. -/
theorem mvInf_mvAdd (x y z : A) : mvAdd (mvInf x y) z = mvInf (mvAdd x z) (mvAdd y z) := by
  rw [mvAdd_comm, mvAdd_mvInf, mvAdd_comm z x, mvAdd_comm z y]

/-- Left distributivity of `mvMul` over `mvInf`: `x ⊙ (y ∧ z) = (x ⊙ y) ∧ (x ⊙ z)`. -/
theorem mvMul_mvInf_left (x y z : A) : mvMul x (mvInf y z) = mvInf (mvMul x y) (mvMul x z) := by
  let d := mvInf (mvMul x y) (mvMul x z)
  have hxd : mvInf x d = d :=
    mvLe_antisymm (mvInf_le_right x d)
      (le_mvInf (mvLe_trans (mvInf_le_left _ _) (mvMul_le_left x y)) (mvLe_refl d))
  have haux (a b : A) : mvAdd (mvNeg a) (mvMul a b) = mvSup (mvNeg a) b := by
    rw [mvSup_comm, mvSup_def, mvAdd_comm (mvNeg b) (mvNeg a), ← mvMul_def, mvAdd_comm]
  have hstep : mvAdd (mvNeg x) d = mvSup (mvNeg x) (mvInf y z) := by
    rw [mvAdd_mvInf, haux, haux, ← mvSup_mvInf_left]
  calc mvMul x (mvInf y z)
      = mvSup mvZero (mvMul x (mvInf y z)) := (mvSup_eq_right_of_mvLe (zero_mvLe _)).symm
    _ = mvSup (mvMul x (mvNeg x)) (mvMul x (mvInf y z)) := by rw [mvMul_mvNeg_self]
    _ = mvMul x (mvSup (mvNeg x) (mvInf y z)) := (mvMul_mvSup x (mvNeg x) (mvInf y z)).symm
    _ = mvMul x (mvAdd (mvNeg x) d) := by rw [← hstep]
    _ = mvInf x d := by rw [← mvImp_def, ← mvInf_eq_mvMul_mvImp]
    _ = d := hxd

/-- Right distributivity of `mvMul` over `mvInf`: `(x ∧ y) ⊙ z = (x ⊙ z) ∧ (y ⊙ z)`. -/
theorem mvInf_mvMul (x y z : A) : mvMul (mvInf x y) z = mvInf (mvMul x z) (mvMul y z) := by
  rw [mvMul_comm, mvMul_mvInf_left, mvMul_comm z x, mvMul_comm z y]

/-- Left distributivity of `mvAdd` over `mvSup`: `x ⊕ (y ∨ z) = (x ⊕ y) ∨ (x ⊕ z)`. -/
theorem mvAdd_mvSup (x y z : A) : mvAdd x (mvSup y z) = mvSup (mvAdd x y) (mvAdd x z) := by
  have h := congrArg mvNeg (mvMul_mvInf_left (mvNeg x) (mvNeg y) (mvNeg z))
  simpa only [mvNeg_mvMul, mvNeg_mvInf, mvNeg_neg, ← mvImp_def, mvImp_def] using h

/-- Right distributivity of `mvAdd` over `mvSup`: `(x ∨ y) ⊕ z = (x ⊕ z) ∨ (y ⊕ z)`. -/
theorem mvSup_mvAdd (x y z : A) : mvAdd (mvSup x y) z = mvSup (mvAdd x z) (mvAdd y z) := by
  rw [mvAdd_comm, mvAdd_mvSup, mvAdd_comm z x, mvAdd_comm z y]

/-- De Morgan law for iterated multiples: `¬(n · x) = (¬x)^(n)`. -/
theorem mvNeg_mvNSMul (n : ℕ) (x : A) : mvNeg (mvNSMul n x) = mvPow (mvNeg x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mvNSMul_succ, mvNeg_mvAdd, ih, mvPow_succ]

/-- De Morgan law for iterated powers: `¬(x^(n)) = n · (¬x)`. -/
theorem mvNeg_mvPow (x : A) (n : ℕ) : mvNeg (mvPow x n) = mvNSMul n (mvNeg x) := by
  have h := congrArg mvNeg (mvNeg_mvNSMul n (mvNeg x))
  rw [mvNeg_neg, mvNeg_neg] at h
  exact h.symm

/-- Additivity of iterated multiples: `(m + n) · x = (m · x) ⊕ (n · x)`. -/
theorem mvNSMul_add (m n : ℕ) (x : A) :
    mvNSMul (m + n) x = mvAdd (mvNSMul m x) (mvNSMul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, mvNSMul_zero, mvAdd_zero]
  | succ n ih => rw [Nat.add_succ, mvNSMul_succ, ih, mvNSMul_succ, mvAdd_assoc]

/-- Distributivity of `mvNSMul` over `mvAdd`: `n · (x ⊕ y) = (n · x) ⊕ (n · y)`. -/
theorem mvNSMul_mvAdd (n : ℕ) (x y : A) :
    mvNSMul n (mvAdd x y) = mvAdd (mvNSMul n x) (mvNSMul n y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mvNSMul_succ, ih, mvNSMul_succ, mvNSMul_succ, mvAdd_assoc,
      ← mvAdd_assoc (mvNSMul n y) x y, mvAdd_comm (mvNSMul n y) x, mvAdd_assoc, mvAdd_assoc]

/-- Multiplicativity of iterated multiples: `(m * n) · x = m · (n · x)`. -/
theorem mvNSMul_mul (m n : ℕ) (x : A) : mvNSMul (m * n) x = mvNSMul m (mvNSMul n x) := by
  induction m with
  | zero => rw [Nat.zero_mul, mvNSMul_zero, mvNSMul_zero]
  | succ m ih => rw [Nat.succ_mul, mvNSMul_add, ih, mvNSMul_succ]

/-- Exponent addition for `mvPow`: `x^(m + n) = x^(m) ⊙ x^(n)`. -/
theorem mvPow_add (x : A) (m n : ℕ) : mvPow x (m + n) = mvMul (mvPow x m) (mvPow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, mvPow_zero, mvMul_one]
  | succ n ih => rw [Nat.add_succ, mvPow_succ, ih, mvPow_succ, mvMul_assoc]

/-- Exponent multiplication for `mvPow`: `(x^(m))^(n) = x^(m * n)`. -/
theorem mvPow_mul (x : A) (m n : ℕ) : mvPow (mvPow x m) n = mvPow x (m * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, mvPow_zero, mvPow_zero]
  | succ n ih => rw [mvPow_succ, ih, ← mvPow_add, ← Nat.mul_succ]

private lemma mvInf_mvAdd_le_mvAdd_mvInf (a b c : A) :
    mvLe (mvInf (mvAdd a b) c) (mvAdd (mvInf a c) (mvInf b c)) := by
  rw [mvInf_mvAdd, mvAdd_mvInf, mvAdd_mvInf]
  refine le_mvInf (le_mvInf (mvInf_le_left _ _) ?_) (le_mvInf ?_ ?_)
  · exact mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_right a c)
  · exact mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_left c b)
  · exact mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_left c c)

private lemma mvNSMul_mvInf_mvNSMul_eq_zero {a b : A} (h : mvInf a b = mvZero) (m n : ℕ) :
    mvInf (mvNSMul m a) (mvNSMul n b) = mvZero := by
  have step : ∀ (u v : A), mvInf u v = mvZero → ∀ k : ℕ, mvInf (mvNSMul k u) v = mvZero := by
    intro u v huv k
    induction k with
    | zero => exact mvLe_zero_iff.mp (mvInf_le_left mvZero v)
    | succ k ih =>
      refine mvLe_zero_iff.mp ?_
      have hle := mvInf_mvAdd_le_mvAdd_mvInf (mvNSMul k u) u v
      rwa [ih, huv, mvAdd_zero] at hle
  have h1 : mvInf (mvNSMul m a) b = mvZero := step a b h m
  have h2 : mvInf (mvNSMul n b) (mvNSMul m a) = mvZero :=
    step b (mvNSMul m a) (by rw [mvInf_comm, h1]) n
  rwa [mvInf_comm] at h2

/-- Distributivity of iterated multiples over meet: `n · (x ∧ y) = (n · x) ∧ (n · y)`. -/
theorem mvNSMul_mvInf (n : ℕ) (x y : A) :
    mvNSMul n (mvInf x y) = mvInf (mvNSMul n x) (mvNSMul n y) := by
  have hx := (mvNSMul_mvAdd n (mvSub x y) (mvInf x y)).symm
  rw [mvSub_mvAdd_mvInf] at hx
  have hy := (mvNSMul_mvAdd n (mvSub y x) (mvInf y x)).symm
  rw [mvSub_mvAdd_mvInf, mvInf_comm y x] at hy
  rw [← hx, ← hy, ← mvInf_mvAdd,
    mvNSMul_mvInf_mvNSMul_eq_zero (mvSub_mvInf_mvSub x y) n n, zero_mvAdd]

/-- Distributivity of iterated multiples over join: `n · (x ∨ y) = (n · x) ∨ (n · y)`. -/
theorem mvNSMul_mvSup (n : ℕ) (x y : A) :
    mvNSMul n (mvSup x y) = mvSup (mvNSMul n x) (mvNSMul n y) := by
  have hxy : mvSup x y = mvAdd (mvAdd (mvSub x y) (mvSub y x)) (mvInf x y) := by
    rw [mvAdd_assoc, mvAdd_comm (mvSub y x) (mvInf x y), ← mvAdd_assoc, mvSub_mvAdd_mvInf,
      mvSup_eq_mvAdd_mvSub]
  have hx := mvNSMul_mvAdd n (mvSub x y) (mvInf x y)
  rw [mvSub_mvAdd_mvInf] at hx
  have hy := mvNSMul_mvAdd n (mvSub y x) (mvInf y x)
  rw [mvSub_mvAdd_mvInf, mvInf_comm y x] at hy
  have hdisj :
      mvAdd (mvNSMul n (mvSub x y)) (mvNSMul n (mvSub y x)) =
        mvSup (mvNSMul n (mvSub x y)) (mvNSMul n (mvSub y x)) :=
    mvAdd_eq_mvSup_of_mvInf_eq_zero (mvNSMul_mvInf_mvNSMul_eq_zero (mvSub_mvInf_mvSub x y) n n)
  rw [hxy, mvNSMul_mvAdd, mvNSMul_mvAdd, hdisj, mvSup_mvAdd, ← hx, ← hy]

/-- Distributivity of iterated powers over meet: `(x ∧ y)^(n) = x^(n) ∧ y^(n)`. -/
theorem mvPow_mvInf (x y : A) (n : ℕ) :
    mvPow (mvInf x y) n = mvInf (mvPow x n) (mvPow y n) := by
  have h := congrArg mvNeg (mvNSMul_mvSup n (mvNeg x) (mvNeg y))
  simpa only [mvNeg_mvNSMul, mvNeg_mvSup, mvNeg_neg] using h

/-- Distributivity of iterated powers over join: `(x ∨ y)^(n) = x^(n) ∨ y^(n)`. -/
theorem mvPow_mvSup (x y : A) (n : ℕ) :
    mvPow (mvSup x y) n = mvSup (mvPow x n) (mvPow y n) := by
  have h := congrArg mvNeg (mvNSMul_mvInf n (mvNeg x) (mvNeg y))
  simpa only [mvNeg_mvNSMul, mvNeg_mvInf, mvNeg_neg] using h

/-! ### Chang Distance Calculus -/

/-- `mvDist x x = 0`. -/
@[simp, grind =] theorem mvDist_self (x : A) : mvDist x x = mvZero := by
  rw [mvDist_def, mvSub_self, mvAdd_zero]

/-- Symmetry of Chang's distance: `d(x, y) = d(y, x)`. -/
theorem mvDist_comm (x y : A) : mvDist x y = mvDist y x := mvAdd_comm _ _

/-- `d(x, 0) = x`. -/
@[simp, grind =] theorem mvDist_zero_right (x : A) : mvDist x mvZero = x := by
  rw [mvDist_def, mvSub_zero, zero_mvSub, mvAdd_zero]

/-- `d(0, x) = x`. -/
@[simp, grind =] theorem mvDist_zero_left (x : A) : mvDist mvZero x = x := by
  rw [mvDist_comm, mvDist_zero_right]

/-- `d(x, 1) = ¬x`. -/
@[simp, grind =] theorem mvDist_one_right (x : A) : mvDist x mvOne = mvNeg x := by
  rw [mvDist_def, mvSub_one, one_mvSub, zero_mvAdd]

/-- `d(1, x) = ¬x`. -/
@[simp, grind =] theorem mvDist_one_left (x : A) : mvDist mvOne x = mvNeg x := by
  rw [mvDist_comm, mvDist_one_right]

/-- Negation invariance of Chang's distance: `d(¬x, ¬y) = d(x, y)`. -/
@[simp, grind =] theorem mvDist_mvNeg (x y : A) : mvDist (mvNeg x) (mvNeg y) = mvDist x y := by
  rw [mvDist_def, mvSub_mvNeg, mvSub_mvNeg, mvAdd_comm, ← mvDist_def]

/-- Separation law for Chang's distance: `d(x, y) = 0 ↔ x = y`. -/
@[simp, grind =] theorem mvDist_eq_zero_iff {x y : A} : mvDist x y = mvZero ↔ x = y := by
  rw [mvDist_def, mvAdd_eq_zero_iff, ← mvLe_iff_mvSub_eq_zero, ← mvLe_iff_mvSub_eq_zero]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ mvLe_antisymm hxy hyx, fun h ↦ ⟨h ▸ mvLe_refl x, h ▸ mvLe_refl x⟩⟩

/-- Join representation of Chang's distance: `d(x, y) = (x ⊖ y) ∨ (y ⊖ x)`. -/
theorem mvDist_eq_mvSup_mvSub (x y : A) : mvDist x y = mvSup (mvSub x y) (mvSub y x) :=
  mvAdd_eq_mvSup_of_mvInf_eq_zero (mvSub_mvInf_mvSub x y)

/-- Lattice-interval representation of Chang's distance: `d(x, y) = (x ∨ y) ⊖ (x ∧ y)`. -/
theorem mvDist_eq_mvSub_mvSup_mvInf (x y : A) :
    mvDist x y = mvSub (mvSup x y) (mvInf x y) := by
  symm
  rw [mvSub_def, mvNeg_mvInf, mvMul_mvSup, mvSup_mvMul, mvSup_mvMul]
  simp only [← mvSub_def, mvSub_self]
  have h1 : mvSup mvZero (mvSub y x) = mvSub y x := mvSup_eq_right_of_mvLe (zero_mvLe _)
  have h2 : mvSup (mvSub x y) mvZero = mvSub x y := by
    rw [mvSup_comm]; exact mvSup_eq_right_of_mvLe (zero_mvLe _)
  rw [h1, h2, mvSup_comm, ← mvDist_eq_mvSup_mvSub]

/-- Triangle inequality for truncated subtraction: `x ⊖ z ≤ (x ⊖ y) ⊕ (y ⊖ z)`. -/
theorem mvSub_triangle (x y z : A) : mvLe (mvSub x z) (mvAdd (mvSub x y) (mvSub y z)) := by
  rw [mvSub_le_iff]
  have h1 : mvLe x (mvAdd y (mvSub x y)) := mvSub_le_iff.mp (mvLe_refl (mvSub x y))
  have h2 : mvLe y (mvAdd z (mvSub y z)) := mvSub_le_iff.mp (mvLe_refl (mvSub y z))
  have h3 : mvLe (mvAdd y (mvSub x y)) (mvAdd (mvAdd z (mvSub y z)) (mvSub x y)) :=
    mvAdd_mono h2 (mvLe_refl _)
  rw [mvAdd_assoc, mvAdd_comm (mvSub y z) (mvSub x y)] at h3
  exact mvLe_trans h1 h3

/-- Triangle inequality for Chang's distance: `d(x, z) ≤ d(x, y) ⊕ d(y, z)`. -/
theorem mvDist_triangle (x y z : A) : mvLe (mvDist x z) (mvAdd (mvDist x y) (mvDist y z)) := by
  rw [mvDist_eq_mvSup_mvSub x z]
  refine mvSup_le ?_ ?_
  · exact mvLe_trans (mvSub_triangle x y z)
      (mvAdd_mono (mvLe_mvAdd_left _ _) (mvLe_mvAdd_left _ _))
  · rw [mvAdd_comm (mvDist x y)]
    exact mvLe_trans (mvSub_triangle z y x)
      (mvAdd_mono (mvLe_mvAdd_right _ _) (mvLe_mvAdd_right _ _))

/-- Subadditivity of truncated subtraction under `mvAdd`:
`(x ⊕ z) ⊖ (y ⊕ w) ≤ (x ⊖ y) ⊕ (z ⊖ w)`. -/
theorem mvSub_mvAdd_le (x y z w : A) :
    mvLe (mvSub (mvAdd x z) (mvAdd y w)) (mvAdd (mvSub x y) (mvSub z w)) := by
  rw [mvSub_le_iff]
  have hx : mvLe x (mvAdd y (mvSub x y)) := mvSub_le_iff.mp (mvLe_refl (mvSub x y))
  have hz : mvLe z (mvAdd w (mvSub z w)) := mvSub_le_iff.mp (mvLe_refl (mvSub z w))
  have hxz : mvLe (mvAdd x z) (mvAdd (mvAdd y (mvSub x y)) (mvAdd w (mvSub z w))) :=
    mvAdd_mono hx hz
  have heq : mvAdd (mvAdd y (mvSub x y)) (mvAdd w (mvSub z w)) =
      mvAdd (mvAdd y w) (mvAdd (mvSub x y) (mvSub z w)) := by
    rw [mvAdd_assoc y (mvSub x y), ← mvAdd_assoc (mvSub x y) w,
      mvAdd_comm (mvSub x y) w, mvAdd_assoc w (mvSub x y), ← mvAdd_assoc y w]
  rwa [heq] at hxz

/-- Subadditivity of Chang's distance under `mvAdd`:
`d(x ⊕ z, y ⊕ w) ≤ d(x, y) ⊕ d(z, w)`. -/
theorem mvDist_mvAdd_le (x y z w : A) :
    mvLe (mvDist (mvAdd x z) (mvAdd y w)) (mvAdd (mvDist x y) (mvDist z w)) := by
  rw [mvDist_eq_mvSup_mvSub]
  refine mvSup_le ?_ ?_
  · exact mvLe_trans (mvSub_mvAdd_le x y z w)
      (mvAdd_mono (mvLe_mvAdd_left _ _) (mvLe_mvAdd_left _ _))
  · exact mvLe_trans (mvSub_mvAdd_le y x w z)
      (mvAdd_mono (mvLe_mvAdd_right _ _) (mvLe_mvAdd_right _ _))

/-- Subadditivity of Chang's distance under `mvMul`:
`d(x ⊙ z, y ⊙ w) ≤ d(x, y) ⊕ d(z, w)`. -/
theorem mvDist_mvMul_le (x y z w : A) :
    mvLe (mvDist (mvMul x z) (mvMul y w)) (mvAdd (mvDist x y) (mvDist z w)) := by
  rw [← mvDist_mvNeg (mvMul x z), mvNeg_mvMul, mvNeg_mvMul, ← mvDist_mvNeg x y,
    ← mvDist_mvNeg z w]
  exact mvDist_mvAdd_le (mvNeg x) (mvNeg y) (mvNeg z) (mvNeg w)

/-- Subadditivity of Chang's distance under `mvSub`:
`d(x ⊖ z, y ⊖ w) ≤ d(x, y) ⊕ d(z, w)`. -/
theorem mvDist_mvSub_le (x y z w : A) :
    mvLe (mvDist (mvSub x z) (mvSub y w)) (mvAdd (mvDist x y) (mvDist z w)) := by
  rw [mvSub_def, mvSub_def, ← mvDist_mvNeg z w]
  exact mvDist_mvMul_le x y (mvNeg z) (mvNeg w)

/-- Subadditivity of Chang's distance under `mvSup`:
`d(x ∨ z, y ∨ w) ≤ d(x, y) ⊕ d(z, w)`. -/
theorem mvDist_mvSup_le (x y z w : A) :
    mvLe (mvDist (mvSup x z) (mvSup y w)) (mvAdd (mvDist x y) (mvDist z w)) := by
  have hsub (a b c d : A) :
      mvLe (mvSub (mvSup a c) (mvSup b d)) (mvAdd (mvSub a b) (mvSub c d)) := by
    rw [mvSub_def, mvSup_mvMul]
    refine mvSup_le ?_ ?_
    · exact mvLe_trans (mvSub_mono (mvLe_refl a) (mvLe_mvSup_left b d)) (mvLe_mvAdd_left _ _)
    · exact mvLe_trans (mvSub_mono (mvLe_refl c) (mvLe_mvSup_right b d)) (mvLe_mvAdd_right _ _)
  rw [mvDist_eq_mvSup_mvSub]
  exact mvSup_le
    (mvLe_trans (hsub x y z w) (mvAdd_mono (mvLe_mvAdd_left _ _) (mvLe_mvAdd_left _ _)))
    (mvLe_trans (hsub y x w z) (mvAdd_mono (mvLe_mvAdd_right _ _) (mvLe_mvAdd_right _ _)))

/-- Subadditivity of Chang's distance under `mvInf`:
`d(x ∧ z, y ∧ w) ≤ d(x, y) ⊕ d(z, w)`. -/
theorem mvDist_mvInf_le (x y z w : A) :
    mvLe (mvDist (mvInf x z) (mvInf y w)) (mvAdd (mvDist x y) (mvDist z w)) := by
  rw [← mvDist_mvNeg (mvInf x z), mvNeg_mvInf, mvNeg_mvInf, ← mvDist_mvNeg x y,
    ← mvDist_mvNeg z w]
  exact mvDist_mvSup_le (mvNeg x) (mvNeg y) (mvNeg z) (mvNeg w)

/-! ### Partial Addition, Partial Cancellation, and Riesz Decomposition -/

/-- `IsPartialAddDefined x y` holds iff `x ≤ ¬y`. -/
theorem isPartialAddDefined_iff_mvLe_mvNeg {x y : A} :
    IsPartialAddDefined x y ↔ mvLe x (mvNeg y) := by
  rw [isPartialAddDefined_iff, mvLe_iff_mvSub_eq_zero, mvSub_def, mvNeg_neg]

/-- Symmetry of `IsPartialAddDefined`. -/
theorem IsPartialAddDefined.symm {x y : A} (h : IsPartialAddDefined x y) :
    IsPartialAddDefined y x := by
  rwa [isPartialAddDefined_iff, mvMul_comm]

/-- `0` is always partially summable with `x`. -/
theorem isPartialAddDefined_zero_left (x : A) : IsPartialAddDefined mvZero x :=
  zero_mvMul x

/-- `x` is always partially summable with `0`. -/
theorem isPartialAddDefined_zero_right (x : A) : IsPartialAddDefined x mvZero :=
  mvMul_zero x

/-- `x` is always partially summable with `¬x`. -/
theorem isPartialAddDefined_mvNeg_self (x : A) : IsPartialAddDefined x (mvNeg x) :=
  mvMul_mvNeg_self x

/-- Recovering `y` from `x ⊕ y` when `x ⊥ y`: `(x ⊕ y) ⊖ x = y`. -/
theorem IsPartialAddDefined.mvSub_mvAdd_self {x y : A} (h : IsPartialAddDefined x y) :
    mvSub (mvAdd x y) x = y := by
  have hx : mvLe x (mvNeg y) := isPartialAddDefined_iff_mvLe_mvNeg.mp h
  have hsup : mvSup (mvNeg y) x = mvNeg y := by
    rw [mvSup_comm]; exact mvSup_eq_right_of_mvLe hx
  have h1 : mvNeg y = mvAdd (mvNeg (mvAdd x y)) x := by
    rw [← hsup, mvSup_eq_mvSub_mvAdd, mvSub_def, ← mvNeg_mvAdd, mvAdd_comm y x]
  have h2 := congrArg mvNeg h1
  rw [mvNeg_neg, mvNeg_mvAdd, mvNeg_neg, ← mvSub_def] at h2
  exact h2.symm

/-- Cancellation law for partial addition: if `x ⊥ y`, `x ⊥ z`, and `x ⊕ y = x ⊕ z`, then
`y = z`. -/
theorem IsPartialAddDefined.cancel_left {x y z : A}
    (hxy : IsPartialAddDefined x y) (hxz : IsPartialAddDefined x z)
    (heq : mvAdd x y = mvAdd x z) : y = z := by
  rw [← hxy.mvSub_mvAdd_self, heq, hxz.mvSub_mvAdd_self]

/-- General bound `(x ⊕ y) ⊖ x ≤ y` in any MV-algebra. -/
theorem mvSub_mvAdd_le_right (x y : A) : mvLe (mvSub (mvAdd x y) x) y := by
  rw [mvSub_le_iff]
  exact mvLe_refl _

/-- Riesz decomposition in an MV-algebra: if `z ≤ x ⊕ y`, there exist `x₁ ≤ x` and `y₁ ≤ y`
with `x₁ ⊥ y₁` and `z = x₁ ⊕ y₁`. -/
theorem exists_mvAdd_of_mvLe_mvAdd {x y z : A} (h : mvLe z (mvAdd x y)) :
    ∃ x₁ y₁ : A, mvLe x₁ x ∧ mvLe y₁ y ∧ IsPartialAddDefined x₁ y₁ ∧ z = mvAdd x₁ y₁ := by
  refine ⟨mvInf z x, mvSub z x, mvInf_le_right z x, ?_, ?_, ?_⟩
  · exact mvLe_trans (mvSub_mono h (mvLe_refl x)) (mvSub_mvAdd_le_right x y)
  · rw [isPartialAddDefined_iff]
    refine mvLe_zero_iff.mp ?_
    have h1 : mvLe (mvMul (mvInf z x) (mvSub z x)) (mvMul x (mvMul z (mvNeg x))) :=
      mvMul_mono (mvInf_le_right z x) (mvLe_refl _)
    rwa [mvMul_comm z (mvNeg x), ← mvMul_assoc, mvMul_mvNeg_self, zero_mvMul] at h1
  · rw [mvAdd_comm, mvSub_mvAdd_mvInf]

/-- Characterization of `IsPartialNSMulDefined (n + 1) x` as `n · x ≤ ¬x`. -/
theorem isPartialNSMulDefined_succ_iff_mvLe_mvNeg (n : ℕ) (x : A) :
    IsPartialNSMulDefined (n + 1) x ↔ mvLe (mvNSMul n x) (mvNeg x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [isPartialNSMulDefined_succ, ih, isPartialAddDefined_iff_mvLe_mvNeg]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mvLe_trans (mvLe_mvAdd_left _ _) h, h⟩⟩

/-- An element `x : A` is infinitesimal iff `n · x ≤ ¬x` for every `n : ℕ`. -/
theorem isInfinitesimal_iff_forall_mvNSMul_le_mvNeg (x : A) :
    IsInfinitesimal x ↔ ∀ n : ℕ, mvLe (mvNSMul n x) (mvNeg x) :=
  forall_congr' fun n ↦ isPartialNSMulDefined_succ_iff_mvLe_mvNeg n x

/-- `mvZero` is always infinitesimal. -/
theorem isInfinitesimal_zero : IsInfinitesimal (mvZero : A) := by
  rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]
  intro n; rw [mvNSMul_mvZero]; exact zero_mvLe _

/-- In a nontrivial MV-algebra, `mvOne` is not infinitesimal. -/
theorem not_isInfinitesimal_one [Nontrivial A] : ¬ IsInfinitesimal (mvOne : A) := by
  rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]
  intro h
  have h1 := h 1
  rw [mvNSMul_one, mvNeg_one, mvLe_zero_iff] at h1
  exact nontrivial_iff_mvOne_ne_mvZero.mp inferInstance h1

end OrderAndDistanceCalculus

end MVAlgebra

/-! ### Nontrivial MV-Algebra Witnesses -/

section Witnesses

/-- Positive witness: `Set.Icc (0 : ℤ) 2` (`Ł₃`) is a nontrivial MV-chain. -/
theorem MVAlgebra.isMVChain_icc_two_int :
    MVAlgebra.IsMVChain (Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val) := by
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  rw [mvLe_icc_iff, mvLe_icc_iff]
  exact le_total x y

/-- Positive witness: `Set.Icc (0 : ℤ) 2` (`Ł₃`) is an Archimedean MV-algebra. -/
theorem MVAlgebra.isArchimedeanMV_icc_two_int :
    MVAlgebra.IsArchimedeanMV (Set.Icc (0 : ℤ) 2) := by
  intro x hx
  have h2 := (MVAlgebra.isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x).mp hx 2
  rw [mvLe_icc_iff, Subtype.mk_le_mk, coe_mvNeg_icc] at h2
  have hval : ((MVAlgebra.mvNSMul 2 x : Set.Icc (0 : ℤ) 2) : ℤ) =
      (((0 + x.val) ⊓ 2) + x.val) ⊓ 2 := rfl
  rw [hval] at h2
  ext
  change x.val = 0
  have hx0 := x.property.1
  have hx2 := x.property.2
  omega

end Witnesses
