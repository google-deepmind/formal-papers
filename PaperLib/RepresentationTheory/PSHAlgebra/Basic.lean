module

public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Self-Adjoint Hopf Algebras, Inner Product, and Support Decomposition

Combinatorial foundation for Zelevinsky's theory of positive self-adjoint Hopf (PSH) algebras
under standard Lean axioms: abstract PSH-algebra axioms (`RepresentationTheory.PSHAlgebra`), the
graded $\mathbb{Z}$-ring `RepresentationTheory.PSHAlgebra.Carrier` with its positive cone,
canonical orthonormal inner product, adjoint operator, and universal multiplicative ring
homomorphism lift, together with primitive elements acting as derivations and the unique
two-factor tensor product decomposition across any partition of primitives.

## Main declarations

- `RepresentationTheory.PSHAlgebra`, `RepresentationTheory.PSHAlgebra.structConst`,
  `RepresentationTheory.PSHAlgebra.trivial`,
  `RepresentationTheory.PSHAlgebra.nontrivial_trivial_carrier`: combinatorial PSH-algebra axioms,
  graded structure constants, and a concrete witness.
- `RepresentationTheory.PSHAlgebra.Carrier`, `RepresentationTheory.PSHAlgebra.ofBasis`,
  `RepresentationTheory.PSHAlgebra.IsPos`, `RepresentationTheory.PSHAlgebra.inner`,
  `RepresentationTheory.PSHAlgebra.adj`, `RepresentationTheory.PSHAlgebra.inner_adj`,
  `RepresentationTheory.PSHAlgebra.adj_ofBasis_mul`: commutative ring structure, positive cone,
  orthonormal inner product, adjoint operator, and the master Hopf adjoint multiplication
  identity.
- `RepresentationTheory.PSHAlgebra.liftRingHom`,
  `RepresentationTheory.PSHAlgebra.liftRingHom_ofBasis`: universal ring homomorphism
  `P.Carrier →+* R` extending a multiplicative map on the graded basis.
- `RepresentationTheory.PSHAlgebra.IsPrimitive`, `RepresentationTheory.PSHAlgebra.Primitive`,
  `RepresentationTheory.PSHAlgebra.not_isPrimitive_unit`,
  `RepresentationTheory.PSHAlgebra.adj_ofBasis_mul_of_isPrimitive`,
  `RepresentationTheory.PSHAlgebra.exists_primitive_adj_ne_zero`: primitive (cuspidal) basis
  elements, their derivation action, and existence of annihilating primitives in positive degree.
- `RepresentationTheory.PSHAlgebra.IsSupportedOn`, `RepresentationTheory.PSHAlgebra.IsPurePrim`,
  `RepresentationTheory.PSHAlgebra.adj_ofBasis_mul_of_disjoint`,
  `RepresentationTheory.PSHAlgebra.inner_mul_of_disjoint`,
  `RepresentationTheory.PSHAlgebra.exists_unique_mul_of_partition`: primitive support sets,
  disjoint-support factorization, and unique two-factor tensor product decomposition.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory

/-! ### Abstract PSH-algebra structure and structure constants -/

/-- Combinatorial data defining a positive self-adjoint Hopf (PSH) algebra over $\mathbb{Z}$:
finite graded basis sets $\Omega_n$, a unique degree-$0$ unit, and nonnegative integer
multiplication structure constants satisfying unit, commutativity, associativity, and Mackey–Hopf
compatibility laws. -/
structure PSHAlgebra where
  /-- The finite basis set in each degree $n \in \mathbb{N}$. -/
  Ω : ℕ → Type*
  /-- Finiteness of each graded basis set. -/
  [fintypeΩ : ∀ n, Fintype (Ω n)]
  /-- Decidable equality on each graded basis set. -/
  [decEqΩ : ∀ n, DecidableEq (Ω n)]
  /-- The unique basis element of degree $0$. -/
  unit : Ω 0
  /-- Uniqueness of the degree-$0$ basis element. -/
  unique_zero : ∀ ω : Ω 0, ω = unit
  /-- Structure constants $m(\omega_1, \omega_2; \psi) \in \mathbb{N}$ of multiplication. -/
  mult : ∀ {a b : ℕ}, Ω a → Ω b → Ω (a + b) → ℕ
  /-- Left unit law for the multiplication structure constants. -/
  mult_unit_left : ∀ {b : ℕ} (ω ψ : Ω b),
    mult unit ω ((Nat.zero_add b).symm ▸ ψ) = if ω = ψ then 1 else 0
  /-- Commutativity of the multiplication structure constants. -/
  mult_comm : ∀ {a b : ℕ} (ω₁ : Ω a) (ω₂ : Ω b) (ψ : Ω (b + a)),
    mult ω₁ ω₂ (Nat.add_comm b a ▸ ψ) = mult ω₂ ω₁ ψ
  /-- Associativity of the multiplication structure constants. -/
  mult_assoc : ∀ {a b c : ℕ} (ω₁ : Ω a) (ω₂ : Ω b) (ω₃ : Ω c) (ψ : Ω (a + (b + c))),
    ∑ τ : Ω (a + b), mult ω₁ ω₂ τ * mult τ ω₃ ((Nat.add_assoc a b c).symm ▸ ψ) =
    ∑ τ : Ω (b + c), mult ω₂ ω₃ τ * mult ω₁ τ ψ
  /-- Mackey–Hopf compatibility identity between multiplication and its adjoint. -/
  hopf_axiom : ∀ {a b c d : ℕ} (h : a + b = c + d)
    (χ₁ : Ω c) (χ₂ : Ω d) (ψ₁ : Ω a) (ψ₂ : Ω b),
    ∑ ω : Ω (c + d), mult χ₁ χ₂ ω * mult ψ₁ ψ₂ (h.symm ▸ ω) =
    ∑ k ∈ (Finset.Icc (a - d) (min a c)).attach,
      ∑ α₁ : Ω k.val, ∑ α₂ : Ω (c - k.val), ∑ α₃ : Ω (a - k.val), ∑ α₄ : Ω (d - (a - k.val)),
        mult α₁ α₂ ((by have :=
          Finset.mem_Icc.mp k.property; omega : c = k.val + (c - k.val)) ▸ χ₁) *
        mult α₃ α₄ ((by have := Finset.mem_Icc.mp k.property; omega :
          d = (a - k.val) + (d - (a - k.val))) ▸ χ₂) *
        mult α₁ α₃ ((by have :=
          Finset.mem_Icc.mp k.property; omega : a = k.val + (a - k.val)) ▸ ψ₁) *
        mult α₂ α₄ ((by have := Finset.mem_Icc.mp k.property; omega :
          b = (c - k.val) + (d - (a - k.val))) ▸ ψ₂)

namespace PSHAlgebra

/-- `Fintype` instance on each graded basis piece `P.Ω n`. -/
instance instFintypeΩ (P : PSHAlgebra) (n : ℕ) : Fintype (P.Ω n) := P.fintypeΩ n

/-- `DecidableEq` instance on each graded basis piece `P.Ω n`. -/
instance instDecidableEqΩ (P : PSHAlgebra) (n : ℕ) : DecidableEq (P.Ω n) := P.decEqΩ n

/-- Transport a basis element along an equality of degrees. -/
def castΩ (P : PSHAlgebra) {m n : ℕ} (h : m = n) (ω : P.Ω m) : P.Ω n := h ▸ ω

lemma castΩ_def (P : PSHAlgebra) {m n : ℕ} (h : m = n) (ω : P.Ω m) : P.castΩ h ω = h ▸ ω := rfl

@[simp, grind =]
lemma castΩ_rfl (P : PSHAlgebra) {n : ℕ} (ω : P.Ω n) : P.castΩ rfl ω = ω := rfl

@[simp, grind =]
lemma sigma_castΩ_eq (P : PSHAlgebra) {m : ℕ} (α : Σ n, P.Ω n) (h : m = α.1) :
    (⟨m, P.castΩ h.symm α.2⟩ : Σ n, P.Ω n) = α := by
  rcases α with ⟨a, α⟩; dsimp only at h ⊢; subst h; rfl

lemma sigma_eq_unit_of_zero (P : PSHAlgebra) {n : ℕ} (hn : n = 0) (ω : P.Ω n) :
    (⟨n, ω⟩ : Σ k, P.Ω k) = ⟨0, P.unit⟩ := by subst hn; rw [P.unique_zero ω]

/-- Uncurried multiplication structure constants on $\bigsqcup_n \Omega_n$, extended by zero when
degrees do not add. -/
def structConst (P : PSHAlgebra) (α β γ : Σ n, P.Ω n) : ℕ :=
  if h : α.1 + β.1 = γ.1 then P.mult α.2 β.2 (P.castΩ h.symm γ.2) else 0

lemma structConst_def (P : PSHAlgebra) (α β γ : Σ n, P.Ω n) :
    P.structConst α β γ =
      if h : α.1 + β.1 = γ.1 then P.mult α.2 β.2 (P.castΩ h.symm γ.2) else 0 := rfl

lemma structConst_eq_zero_of_ne (P : PSHAlgebra) {α β γ : Σ n, P.Ω n} (h : α.1 + β.1 ≠ γ.1) :
    P.structConst α β γ = 0 := dite_eq_right h

@[simp, grind =]
lemma structConst_mk_add (P : PSHAlgebra) {a b : ℕ} (α : P.Ω a) (β : P.Ω b)
    (γ : P.Ω (a + b)) : P.structConst ⟨a, α⟩ ⟨b, β⟩ ⟨a + b, γ⟩ = P.mult α β γ := by
  simp [structConst]

lemma structConst_eq_mult (P : PSHAlgebra) {a b c : ℕ} (h : a + b = c)
    (α : P.Ω a) (β : P.Ω b) (γ : P.Ω c) :
    P.structConst ⟨a, α⟩ ⟨b, β⟩ ⟨c, γ⟩ = P.mult α β (h.symm ▸ γ) := by
  simp [structConst, h, castΩ]

lemma structConst_unit_left (P : PSHAlgebra) (α β : Σ n, P.Ω n) :
    P.structConst ⟨0, P.unit⟩ α β = if α = β then 1 else 0 := by
  rcases α with ⟨a, α⟩; rcases β with ⟨b, β⟩
  by_cases h : a = b
  · subst h; rw [structConst_eq_mult P (Nat.zero_add a), P.mult_unit_left]; simp
  · rw [structConst_eq_zero_of_ne P (by dsimp; omega),
      ite_eq_right (fun heq ↦ h (congrArg Sigma.fst heq))]

lemma structConst_comm (P : PSHAlgebra) (α β γ : Σ n, P.Ω n) :
    P.structConst α β γ = P.structConst β α γ := by
  rcases α with ⟨a, α⟩; rcases β with ⟨b, β⟩; rcases γ with ⟨c, γ⟩
  by_cases h : a + b = c
  · have h' : b + a = c := by omega
    rw [structConst_eq_mult P h, structConst_eq_mult P h']; subst h'; exact P.mult_comm α β γ
  · rw [structConst_eq_zero_of_ne P h, structConst_eq_zero_of_ne P (by dsimp; omega)]

lemma structConst_unit_right (P : PSHAlgebra) (α β : Σ n, P.Ω n) :
    P.structConst α ⟨0, P.unit⟩ β = if α = β then 1 else 0 := by
  rw [structConst_comm, structConst_unit_left]

lemma structConst_assoc (P : PSHAlgebra) (α β γ δ : Σ n, P.Ω n) :
    ∑ τ : P.Ω (α.1 + β.1), P.structConst α β ⟨α.1 + β.1, τ⟩ *
        P.structConst ⟨α.1 + β.1, τ⟩ γ δ =
      ∑ τ : P.Ω (β.1 + γ.1), P.structConst β γ ⟨β.1 + γ.1, τ⟩ *
        P.structConst α ⟨β.1 + γ.1, τ⟩ δ := by
  rcases α with ⟨a, α⟩; rcases β with ⟨b, β⟩; rcases γ with ⟨c, γ⟩; rcases δ with ⟨d, δ⟩
  by_cases h : a + (b + c) = d
  · subst h
    simpa only [structConst_mk_add, structConst_eq_mult P (Nat.add_assoc a b c)] using
      P.mult_assoc α β γ δ
  · simp [fun τ : P.Ω (a + b) ↦ structConst_eq_zero_of_ne P (α := ⟨a + b, τ⟩) (β := ⟨c, γ⟩)
      (γ := ⟨d, δ⟩) (by dsimp; omega),
      fun τ : P.Ω (b + c) ↦ structConst_eq_zero_of_ne P (α := ⟨a, α⟩) (β := ⟨b + c, τ⟩)
      (γ := ⟨d, δ⟩) (by dsimp; omega)]

lemma structConst_hopf (P : PSHAlgebra) (χ₁ χ₂ ψ₁ ψ₂ : Σ n, P.Ω n) :
    ∑ ω : P.Ω (χ₁.1 + χ₂.1), P.structConst χ₁ χ₂ ⟨χ₁.1 + χ₂.1, ω⟩ *
        P.structConst ψ₁ ψ₂ ⟨χ₁.1 + χ₂.1, ω⟩ =
      ∑ k ∈ (Finset.Icc (ψ₁.1 - χ₂.1) (min ψ₁.1 χ₁.1)).attach,
        ∑ α₁ : P.Ω k.val, ∑ α₂ : P.Ω (χ₁.1 - k.val),
        ∑ α₃ : P.Ω (ψ₁.1 - k.val), ∑ α₄ : P.Ω (χ₂.1 - (ψ₁.1 - k.val)),
          P.structConst ⟨k.val, α₁⟩ ⟨χ₁.1 - k.val, α₂⟩ χ₁ *
          P.structConst ⟨ψ₁.1 - k.val, α₃⟩ ⟨χ₂.1 - (ψ₁.1 - k.val), α₄⟩ χ₂ *
          P.structConst ⟨k.val, α₁⟩ ⟨ψ₁.1 - k.val, α₃⟩ ψ₁ *
          P.structConst ⟨χ₁.1 - k.val, α₂⟩ ⟨χ₂.1 - (ψ₁.1 - k.val), α₄⟩ ψ₂ := by
  rcases χ₁ with ⟨c, χ₁⟩; rcases χ₂ with ⟨d, χ₂⟩
  rcases ψ₁ with ⟨a, ψ₁⟩; rcases ψ₂ with ⟨b, ψ₂⟩
  by_cases h : a + b = c + d
  · convert P.hopf_axiom h χ₁ χ₂ ψ₁ ψ₂ using 1
    · exact Finset.sum_congr rfl fun ω _ ↦ by rw [structConst_mk_add, structConst_eq_mult P h]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α₁ _ ↦
        Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun α₃ _ ↦
        Finset.sum_congr rfl fun α₄ _ ↦ ?_
      have hk : a - d ≤ k.val ∧ k.val ≤ min a c := Finset.mem_Icc.mp k.property
      rw [structConst_eq_mult P (by omega : k.val + (c - k.val) = c),
        structConst_eq_mult P (by omega : (a - k.val) + (d - (a - k.val)) = d),
        structConst_eq_mult P (by omega : k.val + (a - k.val) = a),
        structConst_eq_mult P (by omega : (c - k.val) + (d - (a - k.val)) = b)]
  · rw [Finset.sum_eq_zero fun ω _ ↦ by
        rw [structConst_eq_zero_of_ne P (α := ⟨a, ψ₁⟩) (β := ⟨b, ψ₂⟩) (γ := ⟨c + d, ω⟩) h,
          mul_zero]]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α₁ _ ↦
      Finset.sum_eq_zero fun α₂ _ ↦ Finset.sum_eq_zero fun α₃ _ ↦
      Finset.sum_eq_zero fun α₄ _ ↦ ?_
    have hk : a - d ≤ k.val ∧ k.val ≤ min a c := Finset.mem_Icc.mp k.property
    rw [structConst_eq_zero_of_ne P (α := ⟨c - k.val, α₂⟩) (β := ⟨d - (a - k.val), α₄⟩)
      (γ := ⟨b, ψ₂⟩) (by dsimp; omega), mul_zero]

/-- The trivial PSH-algebra having a single basis element in degree $0$ and empty higher degrees,
providing a concrete witness whose carrier ring is isomorphic to $\mathbb{Z}$. -/
def trivial : PSHAlgebra.{0} where
  Ω := fun n ↦ match n with | 0 => Unit | _ + 1 => Empty
  fintypeΩ := fun n ↦ match n with
    | 0 => inferInstanceAs (Fintype Unit) | _ + 1 => inferInstanceAs (Fintype Empty)
  decEqΩ := fun n ↦ match n with
    | 0 => inferInstanceAs (DecidableEq Unit) | _ + 1 => inferInstanceAs (DecidableEq Empty)
  unit := ()
  unique_zero ω := Subsingleton.elim ω ()
  mult {a b} ω₁ ω₂ _ := match a, b with
    | 0, 0 => 1 | _ + 1, _ => Empty.elim ω₁ | 0, _ + 1 => Empty.elim ω₂
  mult_unit_left {b} ω _ := by cases b with | zero => rfl | succ _ => exact Empty.elim ω
  mult_comm {a b} ω₁ ω₂ _ := by
    cases a with
    | zero => cases b with | zero => rfl | succ _ => exact Empty.elim ω₂
    | succ _ => exact Empty.elim ω₁
  mult_assoc {a b c} ω₁ ω₂ ω₃ _ := by
    cases a with
    | zero => cases b with
      | zero => cases c with | zero => rfl | succ _ => exact Empty.elim ω₃
      | succ _ => exact Empty.elim ω₂
    | succ _ => exact Empty.elim ω₁
  hopf_axiom {a b c d} _ χ₁ χ₂ ψ₁ ψ₂ := by
    cases a with
    | zero => cases b with
      | zero => cases c with
        | zero => cases d with
          | zero =>
            rw [Finset.sum_eq_single (⟨0, by simp⟩ : {k // k ∈ Finset.Icc (0 - 0) (min 0 0)})]
            · simp
            · intro k _ hne
              have hk : k.val = 0 := by have := Finset.mem_Icc.mp k.property; omega
              exact absurd (Subtype.ext hk) hne
            · intro h; exact absurd (Finset.mem_attach _ _) h
          | succ _ => exact Empty.elim χ₂
        | succ _ => exact Empty.elim χ₁
      | succ _ => exact Empty.elim ψ₂
    | succ _ => exact Empty.elim ψ₁

/-! ### Carrier ring, positivity, inner product, adjoint, and universal lift -/

/-- The underlying free abelian group $\bigoplus_{n \ge 0} \mathbb{Z}\Omega_n$ of a
PSH-algebra. -/
abbrev Carrier (P : PSHAlgebra) : Type _ := (Σ n, P.Ω n) →₀ ℤ

section CarrierRing

variable {P : PSHAlgebra}

/-- The canonical basis element corresponding to $\omega \in \bigsqcup_n \Omega_n$. -/
noncomputable def ofBasis (P : PSHAlgebra) (ω : Σ n, P.Ω n) : P.Carrier := Finsupp.single ω 1

lemma ofBasis_def (P : PSHAlgebra) (ω : Σ n, P.Ω n) : P.ofBasis ω = Finsupp.single ω 1 := rfl

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℤ)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, add_apply, ih, Finset.sum_insert hx]

private lemma addMonoidHom_sum_apply {A B ι : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A →+ B) (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddMonoidHom.add_apply, ih, Finset.sum_insert ha]

/-- Multiplication bilinear map on `P.Carrier`. -/
noncomputable def mulLin (P : PSHAlgebra) : P.Carrier →+ P.Carrier →+ P.Carrier :=
  (Finsupp.linearCombination ℤ fun α : Σ n, P.Ω n ↦
    (Finsupp.linearCombination ℤ fun β : Σ n, P.Ω n ↦
      ∑ γ : P.Ω (α.1 + β.1), (P.mult α.2 β.2 γ : ℤ) • P.ofBasis ⟨α.1 + β.1, γ⟩).toAddMonoidHom
  ).toAddMonoidHom

lemma mulLin_def (P : PSHAlgebra) :
    P.mulLin = (Finsupp.linearCombination ℤ fun α : Σ n, P.Ω n ↦
      (Finsupp.linearCombination ℤ fun β : Σ n, P.Ω n ↦
        ∑ γ : P.Ω (α.1 + β.1),
          (P.mult α.2 β.2 γ : ℤ) • P.ofBasis ⟨α.1 + β.1, γ⟩).toAddMonoidHom).toAddMonoidHom := rfl

lemma mulLin_ofBasis (P : PSHAlgebra) (α β : Σ n, P.Ω n) :
    P.mulLin (P.ofBasis α) (P.ofBasis β) =
      ∑ γ : P.Ω (α.1 + β.1), (P.mult α.2 β.2 γ : ℤ) • P.ofBasis ⟨α.1 + β.1, γ⟩ := by
  simp only [mulLin, ofBasis, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    one_smul]

lemma mulLin_ofBasis_apply (P : PSHAlgebra) (α β δ : Σ n, P.Ω n) :
    P.mulLin (P.ofBasis α) (P.ofBasis β) δ = (P.structConst α β δ : ℤ) := by
  rw [mulLin_ofBasis, finsupp_sum_apply]
  simp only [ofBasis, smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rcases δ with ⟨d, δ⟩
  by_cases h : α.1 + β.1 = d
  · subst h; rw [structConst_mk_add, Finset.sum_eq_single δ
      (fun _ _ hγ ↦ ite_eq_right fun heq ↦ hγ (eq_of_heq (Sigma.mk.inj heq).2).symm)
      (fun hmem ↦ absurd (Finset.mem_univ δ) hmem), ite_eq_left rfl]
  · rw [structConst_eq_zero_of_ne P h, Nat.cast_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun heq ↦ h (congrArg Sigma.fst heq).symm

private lemma single_eq_zsmul_ofBasis (P : PSHAlgebra) (ω : Σ n, P.Ω n) (c : ℤ) :
    Finsupp.single ω c = c • P.ofBasis ω := by simp [ofBasis, Finsupp.smul_single]

lemma mulLin_one_left (P : PSHAlgebra) (x : P.Carrier) :
    P.mulLin (P.ofBasis ⟨0, P.unit⟩) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single β b =>
    rw [single_eq_zsmul_ofBasis, map_zsmul]; congr 1; ext δ
    rw [mulLin_ofBasis_apply, structConst_unit_left, ofBasis, Finsupp.single_apply]
    by_cases h : β = δ <;> simp [h, eq_comm]

lemma mulLin_comm (P : PSHAlgebra) (x y : P.Carrier) : P.mulLin x y = P.mulLin y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single α a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single β b =>
      rw [single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis]
      simp only [map_zsmul, AddMonoidHom.zsmul_apply]
      rw [smul_comm]; congr 2; ext δ
      rw [mulLin_ofBasis_apply, mulLin_ofBasis_apply, structConst_comm]

lemma mulLin_assoc (P : PSHAlgebra) (x y z : P.Carrier) :
    P.mulLin (P.mulLin x y) z = P.mulLin x (P.mulLin y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single α a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single β b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | single γ c =>
        rw [single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis]
        simp only [map_zsmul, AddMonoidHom.zsmul_apply]
        congr 3; ext δ
        rw [mulLin_ofBasis, mulLin_ofBasis, map_sum, addMonoidHom_sum_apply, map_sum,
          finsupp_sum_apply, finsupp_sum_apply]
        simp_rw [map_zsmul, AddMonoidHom.zsmul_apply, smul_apply, smul_eq_mul,
          mulLin_ofBasis_apply]
        rcases α with ⟨a, α⟩; rcases β with ⟨b, β⟩; rcases γ with ⟨c, γ⟩
        simpa only [Nat.cast_sum, Nat.cast_mul, structConst_mk_add] using
          congrArg (Nat.cast (R := ℤ)) (P.structConst_assoc ⟨a, α⟩ ⟨b, β⟩ ⟨c, γ⟩ δ)

/-- The commutative ring structure on `P.Carrier` induced by `P.mult`. -/
noncomputable instance instCommRingCarrier (P : PSHAlgebra) : CommRing P.Carrier where
  mul x y := P.mulLin x y
  one := P.ofBasis ⟨0, P.unit⟩
  left_distrib x y z := map_add (P.mulLin x) y z
  right_distrib x y z := by
    change P.mulLin (x + y) z = P.mulLin x z + P.mulLin y z; simp
  zero_mul x := by change P.mulLin 0 x = 0; simp
  mul_zero x := map_zero (P.mulLin x)
  mul_assoc := P.mulLin_assoc
  one_mul := P.mulLin_one_left
  mul_one x := by
    change P.mulLin x (P.ofBasis ⟨0, P.unit⟩) = x; rw [P.mulLin_comm, P.mulLin_one_left]
  mul_comm := P.mulLin_comm

@[simp, grind =]
lemma ofBasis_unit (P : PSHAlgebra) : P.ofBasis ⟨0, P.unit⟩ = 1 := rfl

@[simp, grind =]
lemma ofBasis_apply (P : PSHAlgebra) (α β : Σ n, P.Ω n) :
    P.ofBasis α β = if α = β then 1 else 0 :=
  Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

lemma ofBasis_ne_zero (P : PSHAlgebra) (ω : Σ n, P.Ω n) : P.ofBasis ω ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun z : P.Carrier ↦ z ω) h0
  rw [ofBasis_apply, ite_eq_left rfl, FunLike.coe_zero, Pi.zero_apply] at h; omega

/-- Every PSH-algebra has a nontrivial carrier ring ($1 \ne 0$). -/
instance instNontrivialCarrier (P : PSHAlgebra) : Nontrivial P.Carrier :=
  ⟨⟨1, 0, P.ofBasis_ne_zero ⟨0, P.unit⟩⟩⟩

/-- The trivial PSH-algebra has a nontrivial carrier ring ($\cong \mathbb{Z}$). -/
theorem nontrivial_trivial_carrier : Nontrivial trivial.Carrier := inferInstance

lemma support_ofBasis (P : PSHAlgebra) (ω : Σ n, P.Ω n) : (P.ofBasis ω).support = {ω} := by
  ext η; simp [Finsupp.mem_support_iff, eq_comm]

lemma eq_sum_support (x : P.Carrier) : x = ∑ ω ∈ x.support, x ω • P.ofBasis ω := by
  ext η; rw [finsupp_sum_apply]
  simp only [smul_apply, ofBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hη : η ∈ x.support
  · rw [Finset.sum_eq_single η (fun _ _ h ↦ ite_eq_right h) (fun h ↦ absurd hη h),
      ite_eq_left rfl]
  · rw [Finsupp.notMem_support_iff.mp hη]
    exact (Finset.sum_eq_zero fun ω hω ↦ ite_eq_right fun h ↦ hη (by subst h; exact hω)).symm

lemma ofBasis_mul (P : PSHAlgebra) (α β : Σ n, P.Ω n) :
    P.ofBasis α * P.ofBasis β =
      ∑ γ : P.Ω (α.1 + β.1), (P.mult α.2 β.2 γ : ℤ) • P.ofBasis ⟨α.1 + β.1, γ⟩ :=
  P.mulLin_ofBasis α β

@[simp, grind =]
lemma ofBasis_mul_apply (P : PSHAlgebra) (α β γ : Σ n, P.Ω n) :
    (P.ofBasis α * P.ofBasis β) γ = (P.structConst α β γ : ℤ) :=
  P.mulLin_ofBasis_apply α β γ

lemma mul_apply (x y : P.Carrier) (δ : Σ n, P.Ω n) :
    (x * y) δ = ∑ α ∈ x.support, ∑ β ∈ y.support, x α * y β * (P.structConst α β δ : ℤ) := by
  conv_lhs => rw [eq_sum_support x, eq_sum_support y]
  rw [Finset.sum_mul, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ofBasis_mul_apply]; ring

lemma ofBasis_injective (P : PSHAlgebra) : Function.Injective P.ofBasis := fun α β h ↦ by
  have h1 := congrArg (fun x : P.Carrier ↦ x α) h
  rw [ofBasis_apply, ofBasis_apply, ite_eq_left rfl] at h1
  by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h1; omega

/-! ### Positivity, canonical inner product, and adjoint operator -/

/-- Positivity predicate on `P.Carrier`: all basis coefficients are nonnegative. -/
def IsPos (x : P.Carrier) : Prop := ∀ ω, 0 ≤ x ω

lemma isPos_def (x : P.Carrier) : IsPos x ↔ ∀ ω, 0 ≤ x ω := Iff.rfl

lemma isPos_iff {x : P.Carrier} : IsPos x ↔ ∀ ω, 0 ≤ x ω := Iff.rfl

@[simp]
lemma isPos_zero : IsPos (0 : P.Carrier) := fun _ ↦ le_rfl

@[simp]
lemma isPos_ofBasis (P : PSHAlgebra) (ω : Σ n, P.Ω n) : IsPos (P.ofBasis ω) := fun η ↦ by
  rw [ofBasis_apply]; split_ifs <;> omega

@[simp]
lemma isPos_one : IsPos (1 : P.Carrier) := isPos_ofBasis P ⟨0, P.unit⟩

lemma isPos_add {x y : P.Carrier} (hx : IsPos x) (hy : IsPos y) : IsPos (x + y) := fun ω ↦ by
  rw [add_apply]; linarith [hx ω, hy ω]

lemma isPos_zsmul {c : ℤ} {x : P.Carrier} (hc : 0 ≤ c) (hx : IsPos x) : IsPos (c • x) :=
  fun ω ↦ by rw [smul_apply, smul_eq_mul]; exact mul_nonneg hc (hx ω)

lemma isPos_sum {ι : Type*} {s : Finset ι} {f : ι → P.Carrier} (hf : ∀ i ∈ s, IsPos (f i)) :
    IsPos (∑ i ∈ s, f i) := fun ω ↦ by
  rw [finsupp_sum_apply]; exact Finset.sum_nonneg fun i hi ↦ hf i hi ω

lemma isPos_mul {x y : P.Carrier} (hx : IsPos x) (hy : IsPos y) : IsPos (x * y) := fun δ ↦ by
  rw [mul_apply]
  exact Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦
    mul_nonneg (mul_nonneg (hx α) (hy β)) (Nat.cast_nonneg _)

lemma isPos_prod {ι : Type*} {s : Finset ι} {f : ι → P.Carrier} (hf : ∀ i ∈ s, IsPos (f i)) :
    IsPos (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPos_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma add_eq_zero_iff_of_isPos {x y : P.Carrier} (hx : IsPos x) (hy : IsPos y) :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ⟨Finsupp.ext fun ω ↦ ?_, Finsupp.ext fun ω ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  · have hω := congrArg (fun z : P.Carrier ↦ z ω) h
    simp only [add_apply, FunLike.coe_zero, Pi.zero_apply] at hω ⊢
    linarith [hx ω, hy ω]
  · have hω := congrArg (fun z : P.Carrier ↦ z ω) h
    simp only [add_apply, FunLike.coe_zero, Pi.zero_apply] at hω ⊢
    linarith [hx ω, hy ω]

lemma add_eq_ofBasis_of_isPos {x y : P.Carrier} {ω : Σ n, P.Ω n}
    (hx : IsPos x) (hy : IsPos y) (h : x + y = P.ofBasis ω) :
    (x = P.ofBasis ω ∧ y = 0) ∨ (x = 0 ∧ y = P.ofBasis ω) := by
  have hω := congrArg (fun z : P.Carrier ↦ z ω) h
  rw [add_apply, ofBasis_apply, ite_eq_left rfl] at hω
  have h0 : ∀ η ≠ ω, x η = 0 ∧ y η = 0 := fun η hη ↦ by
    have h1 := congrArg (fun z : P.Carrier ↦ z η) h
    rw [add_apply, ofBasis_apply, ite_eq_right (Ne.symm hη)] at h1
    exact ⟨by linarith [hx η, hy η], by linarith [hx η, hy η]⟩
  have hxω := hx ω; have hyω := hy ω
  rcases (by omega : (x ω = 1 ∧ y ω = 0) ∨ (x ω = 0 ∧ y ω = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨Finsupp.ext fun η ↦ ?_, Finsupp.ext fun η ↦ ?_⟩
    · by_cases hη : η = ω
      · subst hη; simp [h1]
      · rw [ofBasis_apply, ite_eq_right (Ne.symm hη), (h0 η hη).1]
    · by_cases hη : η = ω
      · subst hη; simp [h2]
      · rw [FunLike.coe_zero, Pi.zero_apply, (h0 η hη).2]
  · right; refine ⟨Finsupp.ext fun η ↦ ?_, Finsupp.ext fun η ↦ ?_⟩
    · by_cases hη : η = ω
      · subst hη; simp [h1]
      · rw [FunLike.coe_zero, Pi.zero_apply, (h0 η hη).1]
    · by_cases hη : η = ω
      · subst hη; simp [h2]
      · rw [ofBasis_apply, ite_eq_right (Ne.symm hη), (h0 η hη).2]

/-- The canonical symmetric positive-definite bilinear inner product on `P.Carrier` in which the
elements `P.ofBasis ω` form an orthonormal basis. -/
noncomputable def inner (P : PSHAlgebra) : P.Carrier →+ P.Carrier →+ ℤ :=
  (Finsupp.linearCombination ℤ fun ω : Σ n, P.Ω n ↦
    FunLike.evalAddMonoidHom P.Carrier ω).toAddMonoidHom

lemma inner_def (P : PSHAlgebra) :
    P.inner = (Finsupp.linearCombination ℤ fun ω : Σ n, P.Ω n ↦
      FunLike.evalAddMonoidHom P.Carrier ω).toAddMonoidHom := rfl

@[simp, grind =]
lemma inner_ofBasis_left (P : PSHAlgebra) (ω : Σ n, P.Ω n) (y : P.Carrier) :
    P.inner (P.ofBasis ω) y = y ω := by
  simp only [inner, ofBasis, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    one_smul, FunLike.evalAddMonoidHom_apply]

lemma inner_apply (x y : P.Carrier) : P.inner x y = ∑ ω ∈ x.support, x ω * y ω := by
  conv_lhs => rw [eq_sum_support x]
  rw [map_sum, addMonoidHom_sum_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul, inner_ofBasis_left]

lemma inner_comm (x y : P.Carrier) : P.inner x y = P.inner y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single α a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single β b =>
      rw [single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis]
      simp only [map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul, inner_ofBasis_left,
        ofBasis_apply]
      by_cases h : α = β <;> simp [h, eq_comm, mul_comm]

@[simp, grind =]
lemma inner_ofBasis_right (P : PSHAlgebra) (x : P.Carrier) (ω : Σ n, P.Ω n) :
    P.inner x (P.ofBasis ω) = x ω := by rw [inner_comm, inner_ofBasis_left]

lemma inner_ofBasis_ofBasis (P : PSHAlgebra) (ω₁ ω₂ : Σ n, P.Ω n) :
    P.inner (P.ofBasis ω₁) (P.ofBasis ω₂) = if ω₁ = ω₂ then 1 else 0 := by
  rw [inner_ofBasis_left, ofBasis_apply]; by_cases h : ω₁ = ω₂ <;> simp [h, eq_comm]

lemma inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → P.Carrier) (y : P.Carrier) :
    P.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, P.inner (f i) y := by
  rw [map_sum, addMonoidHom_sum_apply]

lemma inner_sum_right {ι : Type*} (x : P.Carrier) (s : Finset ι) (f : ι → P.Carrier) :
    P.inner x (∑ i ∈ s, f i) = ∑ i ∈ s, P.inner x (f i) := map_sum (P.inner x) f s

lemma inner_zsmul_left (c : ℤ) (x y : P.Carrier) : P.inner (c • x) y = c * P.inner x y := by
  rw [map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul]

lemma inner_zsmul_right (c : ℤ) (x y : P.Carrier) : P.inner x (c • y) = c * P.inner x y := by
  rw [map_zsmul, smul_eq_mul]

lemma inner_nonneg_of_isPos {x y : P.Carrier} (hx : IsPos x) (hy : IsPos y) :
    0 ≤ P.inner x y := by
  rw [inner_apply]; exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hx ω) (hy ω)

lemma inner_self_nonneg (x : P.Carrier) : 0 ≤ P.inner x x := by
  rw [inner_apply]; exact Finset.sum_nonneg fun ω _ ↦ mul_self_nonneg (x ω)

@[simp, grind =]
lemma inner_self_eq_zero_iff (x : P.Carrier) : P.inner x x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun ω ↦ ?_, fun h ↦ by simp [h]⟩
  rw [FunLike.coe_zero, Pi.zero_apply]
  by_cases hω : ω ∈ x.support
  · rw [inner_apply] at h
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun η _ ↦ mul_self_nonneg (x η)).mp h ω hω)
  · exact Finsupp.notMem_support_iff.mp hω

lemma eq_of_inner_eq {x y : P.Carrier} (h : ∀ z, P.inner x z = P.inner y z) : x = y :=
  Finsupp.ext fun ω ↦ by simpa only [inner_ofBasis_right] using h (P.ofBasis ω)

lemma inner_self_eq_one_iff (x : P.Carrier) :
    P.inner x x = 1 ↔ ∃ ω, x = P.ofBasis ω ∨ x = -P.ofBasis ω := by
  refine ⟨fun h ↦ ?_, fun ⟨ω, hω⟩ ↦ by rcases hω with rfl | rfl <;> simp⟩
  have hge : ∀ ω ∈ x.support, 1 ≤ x ω * x ω := fun ω hω ↦ by
    have hne : x ω ≠ 0 := Finsupp.mem_support_iff.mp hω
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hcard : x.support.card ≤ 1 := by
    have h2 : ∑ _ω ∈ x.support, (1 : ℤ) ≤ ∑ ω ∈ x.support, x ω * x ω :=
      Finset.sum_le_sum fun ω hω ↦ hge ω hω
    rw [← inner_apply, h, Finset.sum_const, nsmul_eq_mul, mul_one] at h2; omega
  have hne : x.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [inner_apply, hemp, Finset.sum_empty] at h; omega
  obtain ⟨ω, hω⟩ := hne
  have hsupp : x.support = {ω} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hω, fun η hη ↦ Finset.card_le_one.mp hcard η hη ω hω⟩
  rw [inner_apply, hsupp, Finset.sum_singleton] at h
  have hval : x ω = 1 ∨ x ω = -1 := by
    rcases le_or_gt 0 (x ω) with h0 | h0 <;> [left; right] <;> nlinarith
  refine ⟨ω, hval.imp (fun h1 ↦ ?_) (fun h1 ↦ ?_)⟩ <;>
    rw [eq_sum_support x, hsupp, Finset.sum_singleton, h1] <;> simp

lemma inner_self_eq_one_of_isPos {x : P.Carrier} (hx : IsPos x) (h : P.inner x x = 1) :
    ∃ ω, x = P.ofBasis ω := by
  obtain ⟨ω, rfl | rfl⟩ := (inner_self_eq_one_iff x).mp h
  · exact ⟨ω, rfl⟩
  · have := hx ω; simp at this

lemma inner_self_eq_two_of_isPos {x : P.Carrier} (hx : IsPos x) (h : P.inner x x = 2) :
    ∃ ω₁ ω₂, ω₁ ≠ ω₂ ∧ x = P.ofBasis ω₁ + P.ofBasis ω₂ := by
  have hle1 : ∀ ω ∈ x.support, x ω = 1 := fun ω hω ↦ by
    have hpos : 1 ≤ x ω := by have := hx ω; have := Finsupp.mem_support_iff.mp hω; omega
    have hsq : x ω * x ω ≤ 2 := by
      rw [← h, inner_apply]
      exact Finset.single_le_sum (fun η _ ↦ mul_self_nonneg (x η)) hω
    nlinarith
  have hcard : x.support.card = 2 := by
    have hsum : ∑ ω ∈ x.support, x ω * x ω = (x.support.card : ℤ) := by
      rw [Finset.sum_congr rfl fun ω hω ↦ by rw [hle1 ω hω, mul_one]]; simp
    rw [← inner_apply, h] at hsum; omega
  obtain ⟨ω₁, ω₂, hne, hsupp⟩ := Finset.card_eq_two.mp hcard
  refine ⟨ω₁, ω₂, hne, ?_⟩
  rw [eq_sum_support x, hsupp, Finset.sum_pair hne,
    hle1 ω₁ (hsupp ▸ Finset.mem_insert_self ω₁ {ω₂}),
    hle1 ω₂ (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self ω₂)),
    one_zsmul, one_zsmul]

/-- The adjoint action of a basis element $\alpha$ on a basis element $\gamma$. -/
noncomputable def adjBasis (P : PSHAlgebra) (α γ : Σ n, P.Ω n) : P.Carrier :=
  if α.1 ≤ γ.1 then
    ∑ β : P.Ω (γ.1 - α.1), (P.structConst α ⟨γ.1 - α.1, β⟩ γ : ℤ) • P.ofBasis ⟨γ.1 - α.1, β⟩
  else 0

lemma adjBasis_def (P : PSHAlgebra) (α γ : Σ n, P.Ω n) :
    P.adjBasis α γ =
      if α.1 ≤ γ.1 then
        ∑ β : P.Ω (γ.1 - α.1), (P.structConst α ⟨γ.1 - α.1, β⟩ γ : ℤ) • P.ofBasis ⟨γ.1 - α.1, β⟩
      else 0 := rfl

lemma adjBasis_apply (P : PSHAlgebra) (α γ β : Σ n, P.Ω n) :
    P.adjBasis α γ β = (P.structConst α β γ : ℤ) := by
  rw [adjBasis_def]; rcases β with ⟨b, β⟩
  by_cases hle : α.1 ≤ γ.1
  · rw [ite_eq_left hle, finsupp_sum_apply]
    simp only [smul_apply, ofBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hb : γ.1 - α.1 = b
    · subst hb
      rw [Finset.sum_eq_single β (fun _ _ hη ↦ ite_eq_right fun h ↦
          hη (eq_of_heq (Sigma.mk.inj h).2))
        (fun h ↦ absurd (Finset.mem_univ β) h), ite_eq_left rfl]
    · rw [structConst_eq_zero_of_ne P (by dsimp; omega), Nat.cast_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hb (congrArg Sigma.fst h)
  · rw [ite_eq_right hle, FunLike.coe_zero, Pi.zero_apply,
      structConst_eq_zero_of_ne P (by dsimp; omega), Nat.cast_zero]

/-- The adjoint operator `P.adj y : P.Carrier →+ P.Carrier` satisfying
$\langle \mathrm{adj}(y)(x), z \rangle = \langle x, y z \rangle$. -/
noncomputable def adj (P : PSHAlgebra) : P.Carrier →+ P.Carrier →+ P.Carrier :=
  (Finsupp.linearCombination ℤ fun α : Σ n, P.Ω n ↦
    (Finsupp.linearCombination ℤ fun γ : Σ n, P.Ω n ↦ P.adjBasis α γ).toAddMonoidHom
  ).toAddMonoidHom

lemma adj_def (P : PSHAlgebra) :
    P.adj = (Finsupp.linearCombination ℤ fun α : Σ n, P.Ω n ↦
      (Finsupp.linearCombination ℤ fun γ : Σ n, P.Ω n ↦ P.adjBasis α γ).toAddMonoidHom
    ).toAddMonoidHom := rfl

lemma adj_ofBasis_ofBasis (P : PSHAlgebra) (α γ : Σ n, P.Ω n) :
    P.adj (P.ofBasis α) (P.ofBasis γ) = P.adjBasis α γ := by
  simp only [adj, ofBasis, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    one_smul]

lemma adj_ofBasis_eq_sum (P : PSHAlgebra) (α γ : Σ n, P.Ω n) :
    P.adj (P.ofBasis α) (P.ofBasis γ) =
      if α.1 ≤ γ.1 then
        ∑ β : P.Ω (γ.1 - α.1),
          (P.structConst α ⟨γ.1 - α.1, β⟩ γ : ℤ) • P.ofBasis ⟨γ.1 - α.1, β⟩
      else 0 :=
  adj_ofBasis_ofBasis P α γ

/-- Adjointness of `P.adj` with multiplication under `P.inner`:
$\langle \mathrm{adj}(y)(x), z \rangle = \langle x, y z \rangle$. -/
theorem inner_adj (x y z : P.Carrier) : P.inner (P.adj y x) z = P.inner x (y * z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single γ c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
    | single α a =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
      | single β b =>
        rw [single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis]
        simp only [map_zsmul, AddMonoidHom.zsmul_apply, smul_mul_assoc, mul_smul_comm,
          smul_eq_mul, adj_ofBasis_ofBasis, inner_ofBasis_right, adjBasis_apply,
          inner_ofBasis_left, ofBasis_mul_apply]; ring

@[simp, grind =]
lemma adj_one (x : P.Carrier) : P.adj 1 x = x :=
  eq_of_inner_eq fun z ↦ by rw [inner_adj, one_mul]

lemma adj_mul (y₁ y₂ x : P.Carrier) : P.adj (y₁ * y₂) x = P.adj y₂ (P.adj y₁ x) :=
  eq_of_inner_eq fun z ↦ by rw [inner_adj, inner_adj, inner_adj, mul_assoc]

lemma adj_comm (y₁ y₂ x : P.Carrier) : P.adj y₁ (P.adj y₂ x) = P.adj y₂ (P.adj y₁ x) := by
  rw [← adj_mul, mul_comm, adj_mul]

@[simp, grind =]
lemma adj_ofBasis_apply (P : PSHAlgebra) (α γ β : Σ n, P.Ω n) :
    P.adj (P.ofBasis α) (P.ofBasis γ) β = (P.structConst α β γ : ℤ) := by
  rw [adj_ofBasis_ofBasis, adjBasis_apply]

lemma isPos_adj {x y : P.Carrier} (hy : IsPos y) (hx : IsPos x) : IsPos (P.adj y x) := fun β ↦ by
  rw [← inner_ofBasis_right, inner_adj]
  exact inner_nonneg_of_isPos hx (isPos_mul hy (isPos_ofBasis P β))

lemma adj_ofBasis_eq_zero_of_lt (P : PSHAlgebra) {α γ : Σ n, P.Ω n} (h : γ.1 < α.1) :
    P.adj (P.ofBasis α) (P.ofBasis γ) = 0 := Finsupp.ext fun β ↦ by
  rw [adj_ofBasis_apply, FunLike.coe_zero, Pi.zero_apply,
    structConst_eq_zero_of_ne P (by omega), Nat.cast_zero]

lemma adj_ofBasis_of_deg_eq (P : PSHAlgebra) {α γ : Σ n, P.Ω n} (h : α.1 = γ.1) :
    P.adj (P.ofBasis α) (P.ofBasis γ) = if α = γ then 1 else 0 := Finsupp.ext fun β ↦ by
  rw [adj_ofBasis_apply]
  by_cases hβ0 : β.1 = 0
  · rcases β with ⟨b, β⟩; dsimp only at hβ0; subst hβ0
    rw [P.unique_zero β, structConst_unit_right]
    by_cases hαγ : α = γ
    · subst hαγ; rw [ite_eq_left rfl, ite_eq_left rfl, ← ofBasis_unit, ofBasis_apply,
        ite_eq_left rfl, Nat.cast_one]
    · rw [ite_eq_right hαγ, ite_eq_right hαγ, FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero]
  · rw [structConst_eq_zero_of_ne P (by omega), Nat.cast_zero]
    split_ifs
    · rw [← ofBasis_unit, ofBasis_apply, ite_eq_right fun heq ↦ hβ0 (congrArg Sigma.fst heq).symm]
    · rfl

@[simp, grind =]
lemma adj_ofBasis_self (P : PSHAlgebra) (α : Σ n, P.Ω n) :
    P.adj (P.ofBasis α) (P.ofBasis α) = 1 := by
  rw [adj_ofBasis_of_deg_eq P rfl, ite_eq_left rfl]

lemma adj_ofBasis_unit (P : PSHAlgebra) {α : Σ n, P.Ω n} (h : 1 ≤ α.1) :
    P.adj (P.ofBasis α) 1 = 0 := by
  rw [← ofBasis_unit]
  exact adj_ofBasis_eq_zero_of_lt P (show (⟨0, P.unit⟩ : Σ n, P.Ω n).1 < α.1 by dsimp; omega)

lemma adj_eq_zero_of_le_of_isPos {y u v : P.Carrier} (hy : IsPos y) (hu : IsPos u)
    (huv : IsPos (v - u)) (hv : P.adj y v = 0) : P.adj y u = 0 := by
  have h1 : P.adj y u + P.adj y (v - u) = 0 := by rw [← map_add, add_sub_cancel, hv]
  exact ((add_eq_zero_iff_of_isPos (isPos_adj hy hu) (isPos_adj hy huv)).mp h1).1

lemma adj_eq_zero_of_adj_le_zero {y v x : P.Carrier}
    (hy : IsPos y) (hsub : IsPos (v - y)) (hx : IsPos x) (hv : P.adj v x = 0) :
    P.adj y x = 0 := by
  have h1 : P.adj y x + P.adj (v - y) x = 0 := by
    rw [← AddMonoidHom.add_apply, ← map_add, add_sub_cancel, hv]
  exact ((add_eq_zero_iff_of_isPos (isPos_adj hy hx) (isPos_adj hsub hx)).mp h1).1

lemma isPos_sub_ofBasis_of_mem_support {x : P.Carrier} {ω : Σ n, P.Ω n}
    (hx : IsPos x) (hω : ω ∈ x.support) : IsPos (x - P.ofBasis ω) := fun η ↦ by
  rw [sub_apply, ofBasis_apply]
  by_cases h : ω = η
  · subst h; rw [ite_eq_left rfl]; have := hx ω; have := Finsupp.mem_support_iff.mp hω; omega
  · rw [ite_eq_right h, sub_zero]; exact hx η

/-- Master Hopf adjoint multiplication identity: the adjoint action of a basis element $\alpha$
on a product $x y$ expands via the comultiplication of $\alpha$. -/
theorem adj_ofBasis_mul (P : PSHAlgebra) (α : Σ n, P.Ω n) (x y : P.Carrier) :
    P.adj (P.ofBasis α) (x * y) =
      ∑ k ∈ Finset.range (α.1 + 1),
        ∑ α₁ : P.Ω k, ∑ α₃ : P.Ω (α.1 - k),
          (P.structConst ⟨k, α₁⟩ ⟨α.1 - k, α₃⟩ α : ℤ) •
            (P.adj (P.ofBasis ⟨k, α₁⟩) x * P.adj (P.ofBasis ⟨α.1 - k, α₃⟩) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, smul_add, Finset.sum_add_distrib]
  | single χ₁ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, smul_add, Finset.sum_add_distrib]
    | single χ₂ b =>
      rw [single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis]
      simp only [smul_mul_assoc, mul_smul_comm, map_zsmul]
      suffices hbase : P.adj (P.ofBasis α) (P.ofBasis χ₁ * P.ofBasis χ₂) =
          ∑ k ∈ Finset.range (α.1 + 1), ∑ α₁ : P.Ω k, ∑ α₃ : P.Ω (α.1 - k),
            (P.structConst ⟨k, α₁⟩ ⟨α.1 - k, α₃⟩ α : ℤ) •
              (P.adj (P.ofBasis ⟨k, α₁⟩) (P.ofBasis χ₁) *
                P.adj (P.ofBasis ⟨α.1 - k, α₃⟩) (P.ofBasis χ₂)) by
        rw [hbase, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α₃ _ ↦ by rw [smul_comm a, smul_comm b]
      refine Finsupp.ext fun β ↦ ?_
      rw [← inner_ofBasis_right, ← inner_ofBasis_right, inner_adj, ofBasis_mul, inner_sum_left]
      simp_rw [inner_zsmul_left, inner_ofBasis_left, ofBasis_mul_apply]
      have hLHS : ∑ ω : P.Ω (χ₁.1 + χ₂.1),
          (P.mult χ₁.2 χ₂.2 ω : ℤ) * (P.structConst α β ⟨χ₁.1 + χ₂.1, ω⟩ : ℤ) =
          ((∑ ω : P.Ω (χ₁.1 + χ₂.1), P.structConst χ₁ χ₂ ⟨χ₁.1 + χ₂.1, ω⟩ *
            P.structConst α β ⟨χ₁.1 + χ₂.1, ω⟩ : ℕ) : ℤ) := by
        push_cast; exact Finset.sum_congr rfl fun ω _ ↦ by rw [structConst_mk_add]
      rw [hLHS, structConst_hopf P χ₁ χ₂ α β, inner_sum_left]
      simp_rw [inner_sum_left, inner_zsmul_left]
      have hterm : ∀ k ∈ Finset.range (α.1 + 1), ∀ (α₁ : P.Ω k) (α₃ : P.Ω (α.1 - k)),
          P.inner (P.adj (P.ofBasis ⟨k, α₁⟩) (P.ofBasis χ₁) *
            P.adj (P.ofBasis ⟨α.1 - k, α₃⟩) (P.ofBasis χ₂)) (P.ofBasis β) =
          if k ≤ χ₁.1 ∧ α.1 - k ≤ χ₂.1 then
            ∑ α₂ : P.Ω (χ₁.1 - k), ∑ α₄ : P.Ω (χ₂.1 - (α.1 - k)),
              (P.structConst ⟨k, α₁⟩ ⟨χ₁.1 - k, α₂⟩ χ₁ : ℤ) *
              (P.structConst ⟨α.1 - k, α₃⟩ ⟨χ₂.1 - (α.1 - k), α₄⟩ χ₂ : ℤ) *
              (P.structConst ⟨χ₁.1 - k, α₂⟩ ⟨χ₂.1 - (α.1 - k), α₄⟩ β : ℤ)
          else 0 := fun k _ α₁ α₃ ↦ by
        rw [adj_ofBasis_ofBasis, adj_ofBasis_ofBasis, adjBasis_def, adjBasis_def]
        by_cases hcond : k ≤ χ₁.1 ∧ α.1 - k ≤ χ₂.1
        · rw [ite_eq_left hcond, ite_eq_left hcond.1, ite_eq_left hcond.2, Finset.sum_mul,
            inner_sum_left]
          refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
          rw [Finset.mul_sum, inner_sum_left]
          refine Finset.sum_congr rfl fun α₄ _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, inner_zsmul_left, inner_zsmul_left,
            inner_ofBasis_right, ofBasis_mul_apply]; ring
        · rw [ite_eq_right hcond]
          rcases not_and_or.mp hcond with h1 | h2
          · rw [ite_eq_right h1, zero_mul, map_zero, AddMonoidHom.zero_apply]
          · rw [ite_eq_right h2, mul_zero, map_zero, AddMonoidHom.zero_apply]
      symm
      rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun α₁ _ ↦
        Finset.sum_congr rfl fun α₃ _ ↦ by rw [hterm k hk α₁ α₃]]
      have hsub : Finset.Icc (α.1 - χ₂.1) (min α.1 χ₁.1) ⊆ Finset.range (α.1 + 1) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub (fun k hk hnot ↦ by
        rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
        exact Finset.sum_eq_zero fun α₁ _ ↦ Finset.sum_eq_zero fun α₃ _ ↦ by
          rw [ite_eq_right (by omega), mul_zero]),
        ← Finset.sum_attach (Finset.Icc (α.1 - χ₂.1) (min α.1 χ₁.1))]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α₁ _ ↦ ?_
      have hk := Finset.mem_Icc.mp k.property
      symm; rw [Finset.sum_comm]; symm
      refine Finset.sum_congr rfl fun α₃ _ ↦ ?_
      rw [ite_eq_left (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α₄ _ ↦ by ring

private lemma sum_top_term (P : PSHAlgebra) (α : Σ n, P.Ω n) (x y : P.Carrier) :
    ∑ α₁ : P.Ω α.1, ∑ α₃ : P.Ω (α.1 - α.1),
        (P.structConst ⟨α.1, α₁⟩ ⟨α.1 - α.1, α₃⟩ α : ℤ) •
          (P.adj (P.ofBasis ⟨α.1, α₁⟩) x * P.adj (P.ofBasis ⟨α.1 - α.1, α₃⟩) y) =
      P.adj (P.ofBasis α) x * y := by
  have hu : ∀ α₃ : P.Ω (α.1 - α.1), (⟨α.1 - α.1, α₃⟩ : Σ k, P.Ω k) = ⟨0, P.unit⟩ :=
    fun α₃ ↦ P.sigma_eq_unit_of_zero (Nat.sub_self α.1) α₃
  rw [Finset.sum_eq_single α.2]
  · rw [Finset.sum_eq_single (P.castΩ (Nat.sub_self α.1).symm P.unit)]
    · rw [hu, structConst_unit_right, ite_eq_left rfl, Nat.cast_one, one_zsmul, ofBasis_unit,
        adj_one]
    · intro α₃ _ hne
      have h1 := hu α₃; have h2 := hu (P.castΩ (Nat.sub_self α.1).symm P.unit)
      exact absurd (eq_of_heq (Sigma.mk.inj (h1.trans h2.symm)).2) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro α₁ _ hne; refine Finset.sum_eq_zero fun α₃ _ ↦ ?_
    rw [hu, structConst_unit_right, ite_eq_right (fun heq ↦ hne (eq_of_heq (Sigma.mk.inj heq).2)),
      Nat.cast_zero, zero_zsmul]
  · intro h; exact absurd (Finset.mem_univ α.2) h

private lemma sum_bot_term (P : PSHAlgebra) (α : Σ n, P.Ω n) (x y : P.Carrier) :
    ∑ α₁ : P.Ω 0, ∑ α₃ : P.Ω (α.1 - 0),
        (P.structConst ⟨0, α₁⟩ ⟨α.1 - 0, α₃⟩ α : ℤ) •
          (P.adj (P.ofBasis ⟨0, α₁⟩) x * P.adj (P.ofBasis ⟨α.1 - 0, α₃⟩) y) =
      x * P.adj (P.ofBasis α) y := by
  rw [Finset.sum_eq_single P.unit]
  · simp only [Nat.sub_zero]
    rw [Finset.sum_eq_single α.2]
    · rw [structConst_unit_left, ite_eq_left rfl, Nat.cast_one, one_zsmul, ofBasis_unit, adj_one]
    · intro α₃ _ hne
      rw [structConst_unit_left, ite_eq_right (fun heq ↦ hne (eq_of_heq (Sigma.mk.inj heq).2)),
        Nat.cast_zero, zero_zsmul]
    · intro h; exact absurd (Finset.mem_univ α.2) h
  · intro α₁ _ hne; exact absurd (P.unique_zero α₁) hne
  · intro h; exact absurd (Finset.mem_univ P.unit) h

/-! ### Universal multiplicative ring homomorphism lift -/

/-- Universal ring homomorphism `P.Carrier →+* R` extending a function on the graded basis
$\bigsqcup_n P.\Omega\;n$ that maps the degree-$0$ unit to `1` and respects multiplication
structure constants. -/
noncomputable def liftRingHom (P : PSHAlgebra) {R : Type*} [CommRing R]
    (f : (Σ n, P.Ω n) → R)
    (hunit : f ⟨0, P.unit⟩ = 1)
    (hmul : ∀ (α β : Σ n, P.Ω n),
      ∑ γ : P.Ω (α.1 + β.1), (P.mult α.2 β.2 γ : R) * f ⟨α.1 + β.1, γ⟩ = f α * f β) :
    P.Carrier →+* R :=
  let φ : P.Carrier →+ R :=
    Finsupp.liftAddHom fun ω ↦
      { toFun := fun c : ℤ ↦ (c : R) * f ω
        map_zero' := by simp
        map_add' := fun a b ↦ by push_cast; ring }
  have hφ_ofBasis : ∀ ω : Σ n, P.Ω n, φ (P.ofBasis ω) = f ω := fun ω ↦ by
    simp [φ, P.ofBasis_def]
  have hφ_zsmul : ∀ (c : ℤ) (x : P.Carrier), φ (c • x) = (c : R) * φ x := fun c x ↦ by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
    | single ω a =>
      simp only [φ, Finsupp.smul_single, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, Int.cast_mul, mul_assoc]
  { toFun := φ
    map_zero' := map_zero φ
    map_add' := map_add φ
    map_one' := by rw [← P.ofBasis_unit, hφ_ofBasis, hunit]
    map_mul' := fun x y ↦ by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul]
      | single α c =>
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add]
        | single β d =>
          rw [single_eq_zsmul_ofBasis, single_eq_zsmul_ofBasis, smul_mul_assoc, mul_smul_comm,
            hφ_zsmul, hφ_zsmul, hφ_zsmul, hφ_zsmul, hφ_ofBasis, hφ_ofBasis, P.ofBasis_mul,
            map_sum]
          have hsum : ∑ γ : P.Ω (α.1 + β.1),
              φ ((P.mult α.2 β.2 γ : ℤ) • P.ofBasis ⟨α.1 + β.1, γ⟩) = f α * f β := by
            simp_rw [hφ_zsmul, hφ_ofBasis, Int.cast_natCast]
            exact hmul α β
          rw [hsum]; ring }

@[simp, grind =]
lemma liftRingHom_ofBasis (P : PSHAlgebra) {R : Type*} [CommRing R]
    (f : (Σ n, P.Ω n) → R)
    (hunit : f ⟨0, P.unit⟩ = 1)
    (hmul : ∀ (α β : Σ n, P.Ω n),
      ∑ γ : P.Ω (α.1 + β.1), (P.mult α.2 β.2 γ : R) * f ⟨α.1 + β.1, γ⟩ = f α * f β)
    (ω : Σ n, P.Ω n) :
    P.liftRingHom f hunit hmul (P.ofBasis ω) = f ω := by
  simp [liftRingHom, P.ofBasis_def]

lemma liftRingHom_apply (P : PSHAlgebra) {R : Type*} [CommRing R]
    (f : (Σ n, P.Ω n) → R)
    (hunit : f ⟨0, P.unit⟩ = 1)
    (hmul : ∀ (α β : Σ n, P.Ω n),
      ∑ γ : P.Ω (α.1 + β.1), (P.mult α.2 β.2 γ : R) * f ⟨α.1 + β.1, γ⟩ = f α * f β)
    (x : P.Carrier) :
    P.liftRingHom f hunit hmul x = ∑ ω ∈ x.support, (x ω : R) * f ω := by
  conv_lhs => rw [eq_sum_support x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [map_zsmul, zsmul_eq_mul, liftRingHom_ofBasis]

/-! ### Primitives, derivations, and global support decomposition -/

/-- A basis element $\rho \in \bigsqcup_n \Omega_n$ is primitive if its degree is at least $1$
and it has no nontrivial multiplicative decomposition. -/
def IsPrimitive (P : PSHAlgebra) (ρ : Σ n, P.Ω n) : Prop :=
  1 ≤ ρ.1 ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ (α : P.Ω a) (β : P.Ω b),
    P.structConst ⟨a, α⟩ ⟨b, β⟩ ρ = 0

lemma isPrimitive_def (P : PSHAlgebra) (ρ : Σ n, P.Ω n) :
    P.IsPrimitive ρ ↔
      1 ≤ ρ.1 ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ (α : P.Ω a) (β : P.Ω b),
        P.structConst ⟨a, α⟩ ⟨b, β⟩ ρ = 0 := Iff.rfl

lemma isPrimitive_iff (P : PSHAlgebra) (ρ : Σ n, P.Ω n) :
    P.IsPrimitive ρ ↔
      1 ≤ ρ.1 ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ (α : P.Ω a) (β : P.Ω b),
        P.structConst ⟨a, α⟩ ⟨b, β⟩ ρ = 0 := Iff.rfl

/-- The unit basis element of degree $0$ is never primitive. -/
@[simp]
theorem not_isPrimitive_unit (P : PSHAlgebra) : ¬ P.IsPrimitive ⟨0, P.unit⟩ := fun h ↦ by
  have : 1 ≤ 0 := h.1; omega

/-- The subtype of primitive basis elements of a PSH-algebra. -/
abbrev Primitive (P : PSHAlgebra) : Type _ := {ρ : Σ n, P.Ω n // P.IsPrimitive ρ}

/-- The adjoint of a primitive basis element acts as a derivation on `P.Carrier`:
$\mathrm{adj}(e_\rho)(x y) = \mathrm{adj}(e_\rho)(x)\, y + x\, \mathrm{adj}(e_\rho)(y)$. -/
theorem adj_ofBasis_mul_of_isPrimitive (P : PSHAlgebra) {ρ : Σ n, P.Ω n} (hρ : P.IsPrimitive ρ)
    (x y : P.Carrier) :
    P.adj (P.ofBasis ρ) (x * y) =
      P.adj (P.ofBasis ρ) x * y + x * P.adj (P.ofBasis ρ) y := by
  rw [adj_ofBasis_mul P ρ x y]
  have hpair : ({0, ρ.1} : Finset ℕ) ⊆ Finset.range (ρ.1 + 1) := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
  rw [← Finset.sum_subset hpair (fun k hk hnot ↦ by
      rw [Finset.mem_range] at hk
      have h0 : k ≠ 0 := fun h ↦ hnot (by simp [h])
      have htop : k ≠ ρ.1 := fun h ↦ hnot (by simp [h])
      exact Finset.sum_eq_zero fun α₁ _ ↦ Finset.sum_eq_zero fun α₃ _ ↦ by
        rw [hρ.2 k (ρ.1 - k) (by omega) (by omega) α₁ α₃, Nat.cast_zero, zero_zsmul]),
    Finset.sum_pair (by have := hρ.1; omega : (0 : ℕ) ≠ ρ.1), sum_bot_term, sum_top_term,
    add_comm]

lemma adj_primitive_primitive (P : PSHAlgebra) (τ ρ : P.Primitive) :
    P.adj (P.ofBasis τ.val) (P.ofBasis ρ.val) = if τ = ρ then 1 else 0 := by
  by_cases h : τ = ρ
  · subst h; rw [ite_eq_left rfl, adj_ofBasis_self]
  · rw [ite_eq_right h]
    rcases lt_trichotomy τ.val.1 ρ.val.1 with hlt | heq | hgt
    · refine Finsupp.ext fun β ↦ ?_
      rw [adj_ofBasis_apply, FunLike.coe_zero, Pi.zero_apply]
      by_cases hβ : β.1 = 0
      · rw [structConst_eq_zero_of_ne P (by omega), Nat.cast_zero]
      · rw [ρ.property.2 τ.val.1 β.1 (by have := τ.property.1; omega) (by omega)
          τ.val.2 β.2, Nat.cast_zero]
    · rw [adj_ofBasis_of_deg_eq P heq, ite_eq_right (fun heq' ↦ h (Subtype.ext heq'))]
    · exact adj_ofBasis_eq_zero_of_lt P hgt

/-- Every basis element of degree at least $1$ has a nonzero adjoint image under some
primitive. -/
theorem exists_primitive_adj_ne_zero (P : PSHAlgebra) (ω : Σ n, P.Ω n) (hω : 1 ≤ ω.1) :
    ∃ ρ : P.Primitive, P.adj (P.ofBasis ρ.val) (P.ofBasis ω) ≠ 0 := by
  suffices ∀ n (ω : P.Ω n), 1 ≤ n →
      ∃ ρ : P.Primitive, P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨n, ω⟩) ≠ 0 from this ω.1 ω.2 hω
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ω hn
    by_cases hprim : P.IsPrimitive ⟨n, ω⟩
    · refine ⟨⟨⟨n, ω⟩, hprim⟩, ?_⟩
      rw [adj_ofBasis_self, ← ofBasis_unit]; exact P.ofBasis_ne_zero _
    · rw [isPrimitive_iff] at hprim; push Not at hprim
      obtain ⟨a, b, ha, hb, α, β, hne⟩ := hprim hn
      have hab : a + b = n := by
        by_contra hne'; exact hne (structConst_eq_zero_of_ne P hne')
      obtain ⟨ρ, hρ⟩ := ih a (by omega) α (by omega)
      refine ⟨ρ, fun hzero ↦ hρ ?_⟩
      have hmem : (⟨a, α⟩ : Σ k, P.Ω k) ∈
          (P.adj (P.ofBasis ⟨b, β⟩) (P.ofBasis ⟨n, ω⟩)).support := by
        rw [Finsupp.mem_support_iff, adj_ofBasis_apply, structConst_comm]
        exact Nat.cast_ne_zero.mpr hne
      exact adj_eq_zero_of_le_of_isPos (isPos_ofBasis P ρ.val) (isPos_ofBasis P ⟨a, α⟩)
        (isPos_sub_ofBasis_of_mem_support (isPos_adj (isPos_ofBasis P ⟨b, β⟩)
          (isPos_ofBasis P ⟨n, ω⟩)) hmem) (by rw [adj_comm, hzero, map_zero])

/-- A basis element $\omega$ is supported on a subset $S$ of primitives if every primitive outside
$S$ annihilates $\omega$ under `P.adj`. -/
def IsSupportedOn (P : PSHAlgebra) (S : P.Primitive → Prop) (ω : Σ n, P.Ω n) : Prop :=
  ∀ ρ : P.Primitive, ¬ S ρ → P.adj (P.ofBasis ρ.val) (P.ofBasis ω) = 0

lemma isSupportedOn_def (P : PSHAlgebra) (S : P.Primitive → Prop) (ω : Σ n, P.Ω n) :
    P.IsSupportedOn S ω ↔
      ∀ ρ : P.Primitive, ¬ S ρ → P.adj (P.ofBasis ρ.val) (P.ofBasis ω) = 0 := Iff.rfl

lemma isSupportedOn_iff (P : PSHAlgebra) (S : P.Primitive → Prop) (ω : Σ n, P.Ω n) :
    P.IsSupportedOn S ω ↔
      ∀ ρ : P.Primitive, ¬ S ρ → P.adj (P.ofBasis ρ.val) (P.ofBasis ω) = 0 := Iff.rfl

/-- A basis element $\omega$ is purely supported on a single primitive $\rho$. -/
def IsPurePrim (P : PSHAlgebra) (ρ : P.Primitive) (ω : Σ n, P.Ω n) : Prop :=
  P.IsSupportedOn (· = ρ) ω

lemma isPurePrim_def (P : PSHAlgebra) (ρ : P.Primitive) (ω : Σ n, P.Ω n) :
    P.IsPurePrim ρ ω ↔ P.IsSupportedOn (· = ρ) ω := Iff.rfl

lemma isPurePrim_iff (P : PSHAlgebra) (ρ : P.Primitive) (ω : Σ n, P.Ω n) :
    P.IsPurePrim ρ ω ↔ ∀ τ : P.Primitive, τ ≠ ρ → P.adj (P.ofBasis τ.val) (P.ofBasis ω) = 0 :=
  Iff.rfl

@[simp]
lemma isSupportedOn_unit (P : PSHAlgebra) (S : P.Primitive → Prop) :
    P.IsSupportedOn S ⟨0, P.unit⟩ := fun ρ _ ↦ by
  rw [ofBasis_unit]; exact adj_ofBasis_unit P ρ.property.1

@[simp, grind =]
lemma isSupportedOn_primitive_iff (P : PSHAlgebra) (S : P.Primitive → Prop) (ρ : P.Primitive) :
    P.IsSupportedOn S ρ.val ↔ S ρ := by
  refine ⟨fun h ↦ by
    by_contra hnot; have h0 := h ρ hnot
    rw [adj_ofBasis_self, ← ofBasis_unit] at h0
    exact P.ofBasis_ne_zero _ h0,
   fun h τ hτ ↦ by rw [adj_primitive_primitive, ite_eq_right (fun heq : τ = ρ ↦ hτ (heq ▸ h))]⟩

@[simp]
lemma isPurePrim_unit (P : PSHAlgebra) (ρ : P.Primitive) :
    P.IsPurePrim ρ ⟨0, P.unit⟩ := isSupportedOn_unit P (· = ρ)

@[simp]
lemma isPurePrim_self (P : PSHAlgebra) (ρ : P.Primitive) :
    P.IsPurePrim ρ ρ.val := (isSupportedOn_primitive_iff P (· = ρ) ρ).mpr rfl

lemma isSupportedOn_of_mem_support_adj (P : PSHAlgebra) {S : P.Primitive → Prop}
    {α ω η : Σ n, P.Ω n} (hω : P.IsSupportedOn S ω)
    (hη : η ∈ (P.adj (P.ofBasis α) (P.ofBasis ω)).support) : P.IsSupportedOn S η := fun ρ hρ ↦
  adj_eq_zero_of_le_of_isPos (isPos_ofBasis P ρ.val) (isPos_ofBasis P η)
    (isPos_sub_ofBasis_of_mem_support (isPos_adj (isPos_ofBasis P α) (isPos_ofBasis P ω)) hη)
    (by rw [adj_comm, hω ρ hρ, map_zero])

lemma isSupportedOn_left_of_structConst_ne_zero (P : PSHAlgebra) {S : P.Primitive → Prop}
    {α β ω : Σ n, P.Ω n} (hω : P.IsSupportedOn S ω) (h : P.structConst α β ω ≠ 0) :
    P.IsSupportedOn S α :=
  isSupportedOn_of_mem_support_adj P hω <| by
    rw [Finsupp.mem_support_iff, adj_ofBasis_apply, structConst_comm]
    exact Nat.cast_ne_zero.mpr h

lemma isSupportedOn_right_of_structConst_ne_zero (P : PSHAlgebra) {S : P.Primitive → Prop}
    {α β ω : Σ n, P.Ω n} (hω : P.IsSupportedOn S ω) (h : P.structConst α β ω ≠ 0) :
    P.IsSupportedOn S β :=
  isSupportedOn_of_mem_support_adj P hω <| by
    rw [Finsupp.mem_support_iff, adj_ofBasis_apply]; exact Nat.cast_ne_zero.mpr h

lemma isSupportedOn_of_mem_support_mul (P : PSHAlgebra) {S : P.Primitive → Prop}
    {α β ω : Σ n, P.Ω n} (hα : P.IsSupportedOn S α) (hβ : P.IsSupportedOn S β)
    (hω : ω ∈ (P.ofBasis α * P.ofBasis β).support) : P.IsSupportedOn S ω := fun ρ hρ ↦
  adj_eq_zero_of_le_of_isPos (isPos_ofBasis P ρ.val) (isPos_ofBasis P ω)
    (isPos_sub_ofBasis_of_mem_support (isPos_mul (isPos_ofBasis P α) (isPos_ofBasis P β)) hω)
    (by rw [adj_ofBasis_mul_of_isPrimitive P ρ.property, hα ρ hρ, hβ ρ hρ, zero_mul, mul_zero,
      add_zero])

lemma adj_ofBasis_eq_zero_of_disjoint (P : PSHAlgebra) {S T : P.Primitive → Prop}
    (hdisj : ∀ ρ, ¬ (S ρ ∧ T ρ)) {α β : Σ n, P.Ω n} (hα : P.IsSupportedOn S α)
    (hβ : P.IsSupportedOn T β) (hpos : 1 ≤ α.1) : P.adj (P.ofBasis α) (P.ofBasis β) = 0 := by
  by_contra hne
  obtain ⟨η, hη⟩ := Finsupp.support_nonempty_iff.mpr hne
  rw [Finsupp.mem_support_iff, adj_ofBasis_apply] at hη
  have hαT := isSupportedOn_left_of_structConst_ne_zero P hβ (Nat.cast_ne_zero.mp hη)
  obtain ⟨ρ, hρ⟩ := exists_primitive_adj_ne_zero P α hpos
  exact hdisj ρ ⟨by by_contra h; exact hρ (hα ρ h), by by_contra h; exact hρ (hαT ρ h)⟩

/-- Disjoint-support tensor lemma: if $\alpha$ is supported on $S$ and $y$ is supported on a
disjoint subset $T$ of primitives, then
$\mathrm{adj}(e_\alpha)(x y) = \mathrm{adj}(e_\alpha)(x)\, y$. -/
theorem adj_ofBasis_mul_of_disjoint (P : PSHAlgebra) {S T : P.Primitive → Prop}
    (hdisj : ∀ ρ, ¬ (S ρ ∧ T ρ)) {α : Σ n, P.Ω n} (hα : P.IsSupportedOn S α)
    (x y : P.Carrier) (hy : ∀ β ∈ y.support, P.IsSupportedOn T β) :
    P.adj (P.ofBasis α) (x * y) = P.adj (P.ofBasis α) x * y := by
  rw [adj_ofBasis_mul P α x y, Finset.sum_eq_single α.1]
  · exact sum_top_term P α x y
  · intro k hk hne; rw [Finset.mem_range] at hk
    refine Finset.sum_eq_zero fun α₁ _ ↦ Finset.sum_eq_zero fun α₃ _ ↦ ?_
    by_cases hc : P.structConst ⟨k, α₁⟩ ⟨α.1 - k, α₃⟩ α = 0
    · rw [hc, Nat.cast_zero, zero_zsmul]
    · have hα₃ := isSupportedOn_right_of_structConst_ne_zero P hα hc
      have hzero : P.adj (P.ofBasis ⟨α.1 - k, α₃⟩) y = 0 := by
        rw [eq_sum_support y, map_sum]
        exact Finset.sum_eq_zero fun β hβ ↦ by
          rw [map_zsmul, adj_ofBasis_eq_zero_of_disjoint P hdisj hα₃ (hy β hβ) (by dsimp; omega),
            smul_zero]
      rw [hzero, mul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self α.1)) h

/-- Factorized inner product across disjoint primitive supports: if $\alpha_1, \alpha_2$ are
supported on $S$ and $y_1, y_2$ are supported on a disjoint subset $T$, then
$\langle e_{\alpha_1} y_1, e_{\alpha_2} y_2 \rangle =
\delta_{\alpha_1, \alpha_2} \langle y_1, y_2 \rangle$. -/
theorem inner_mul_of_disjoint (P : PSHAlgebra) {S T : P.Primitive → Prop}
    (hdisj : ∀ ρ, ¬ (S ρ ∧ T ρ)) {α₁ α₂ : Σ n, P.Ω n}
    (hα₁ : P.IsSupportedOn S α₁) (hα₂ : P.IsSupportedOn S α₂)
    {y₁ y₂ : P.Carrier}
    (hy₁ : ∀ β ∈ y₁.support, P.IsSupportedOn T β) (hy₂ : ∀ β ∈ y₂.support, P.IsSupportedOn T β) :
    P.inner (P.ofBasis α₁ * y₁) (P.ofBasis α₂ * y₂) =
      (if α₁ = α₂ then 1 else 0) * P.inner y₁ y₂ := by
  rcases lt_trichotomy α₁.1 α₂.1 with hlt | heq | hgt
  · rw [ite_eq_right (fun h ↦ hlt.ne (congrArg Sigma.fst h)), zero_mul, ← inner_adj,
      adj_ofBasis_mul_of_disjoint P hdisj hα₂ _ _ hy₁, adj_ofBasis_eq_zero_of_lt P hlt,
      zero_mul, map_zero, AddMonoidHom.zero_apply]
  · rw [← inner_adj, adj_ofBasis_mul_of_disjoint P hdisj hα₂ _ _ hy₁,
      adj_ofBasis_of_deg_eq P heq.symm]
    by_cases h : α₁ = α₂
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul, zero_mul, map_zero,
        AddMonoidHom.zero_apply]
  · rw [ite_eq_right (fun h ↦ hgt.ne' (congrArg Sigma.fst h)), zero_mul, inner_comm, ← inner_adj,
      adj_ofBasis_mul_of_disjoint P hdisj hα₁ _ _ hy₂, adj_ofBasis_eq_zero_of_lt P hgt,
      zero_mul, map_zero, AddMonoidHom.zero_apply]

/-- Two-factor tensor product decomposition of every basis element across any partition of
the primitives into $S$ and $\neg S$. -/
theorem exists_unique_mul_of_partition (P : PSHAlgebra) (S : P.Primitive → Prop)
    (ω : Σ n, P.Ω n) :
    ∃! p : (Σ n, P.Ω n) × (Σ n, P.Ω n),
      P.IsSupportedOn S p.1 ∧ P.IsSupportedOn (fun τ ↦ ¬ S τ) p.2 ∧
        P.ofBasis ω = P.ofBasis p.1 * P.ofBasis p.2 := by
  have hdisj : ∀ ρ, ¬ (S ρ ∧ ¬ S ρ) := fun ρ ⟨h1, h2⟩ ↦ h2 h1
  have hsupp_ofBasis : ∀ {T : P.Primitive → Prop} {β : Σ n, P.Ω n}, P.IsSupportedOn T β →
      ∀ γ ∈ (P.ofBasis β).support, P.IsSupportedOn T γ := fun hβ γ hγ ↦ by
    rw [support_ofBasis, Finset.mem_singleton] at hγ; rwa [hγ]
  have hex : ∀ n (ω : P.Ω n), ∃ α β : Σ k, P.Ω k,
      P.IsSupportedOn S α ∧ P.IsSupportedOn (fun τ ↦ ¬ S τ) β ∧
        P.ofBasis ⟨n, ω⟩ = P.ofBasis α * P.ofBasis β := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ω
      by_cases hT : P.IsSupportedOn (fun τ ↦ ¬ S τ) ⟨n, ω⟩
      · exact ⟨⟨0, P.unit⟩, ⟨n, ω⟩, isSupportedOn_unit P S, hT, by simp⟩
      · rw [isSupportedOn_iff] at hT; push Not at hT
        obtain ⟨ρ, hρS, hne⟩ := hT
        obtain ⟨⟨m, η⟩, hη⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hη_deg : m < n := by
          rw [Finsupp.mem_support_iff, adj_ofBasis_apply] at hη
          have hsum : ρ.val.1 + m = n := by
            by_contra hne'; exact hη (by rw [structConst_eq_zero_of_ne P hne', Nat.cast_zero])
          have := ρ.property.1; omega
        obtain ⟨α₀, β, hα₀, hβ, hη_eq⟩ := ih m hη_deg η
        set z := P.ofBasis ρ.val * P.ofBasis α₀
        have hpos_in : 0 < P.inner (P.ofBasis ⟨n, ω⟩) (z * P.ofBasis β) := by
          rw [mul_assoc, ← hη_eq, ← inner_adj, inner_ofBasis_right]
          have := isPos_adj (isPos_ofBasis P ρ.val) (isPos_ofBasis P ⟨n, ω⟩) ⟨m, η⟩
          have := Finsupp.mem_support_iff.mp hη; omega
        rw [eq_sum_support z, Finset.sum_mul, inner_sum_right] at hpos_in
        have hex_α : ∃ α ∈ z.support,
            0 < P.inner (P.ofBasis ⟨n, ω⟩) (P.ofBasis α * P.ofBasis β) := by
          by_contra hnone; push Not at hnone
          have hle : ∑ α ∈ z.support,
              P.inner (P.ofBasis ⟨n, ω⟩) (z α • P.ofBasis α * P.ofBasis β) ≤ 0 :=
            Finset.sum_nonpos fun α hα ↦ by
              rw [smul_mul_assoc, inner_zsmul_right]
              exact mul_nonpos_of_nonneg_of_nonpos
                (isPos_mul (isPos_ofBasis P ρ.val) (isPos_ofBasis P α₀) α) (hnone α hα)
          linarith
        obtain ⟨α, hαz, hpos_α⟩ := hex_α
        have hαS := isSupportedOn_of_mem_support_mul P
          ((isSupportedOn_primitive_iff P S ρ).mpr hρS) hα₀ hαz
        have hnorm : P.inner (P.ofBasis α * P.ofBasis β) (P.ofBasis α * P.ofBasis β) = 1 := by
          rw [inner_mul_of_disjoint P hdisj hαS hαS (hsupp_ofBasis hβ) (hsupp_ofBasis hβ)]; simp
        obtain ⟨γ, hγ⟩ := inner_self_eq_one_of_isPos
          (isPos_mul (isPos_ofBasis P α) (isPos_ofBasis P β)) hnorm
        rw [hγ, inner_ofBasis_ofBasis] at hpos_α
        have hγε : (⟨n, ω⟩ : Σ k, P.Ω k) = γ := by
          by_contra hne'; rw [ite_eq_right hne'] at hpos_α; omega
        exact ⟨α, β, hαS, hβ, hγε.symm ▸ hγ.symm⟩
  obtain ⟨α, β, hα, hβ, hω⟩ := hex ω.1 ω.2
  refine ⟨(α, β), ⟨hα, hβ, hω⟩, fun ⟨α', β'⟩ ⟨hα', hβ', hω'⟩ ↦ ?_⟩
  have h1 : P.inner (P.ofBasis α' * P.ofBasis β') (P.ofBasis α * P.ofBasis β) = 1 := by
    rw [← hω', ← hω]; simp
  rw [inner_mul_of_disjoint P hdisj hα' hα (hsupp_ofBasis hβ') (hsupp_ofBasis hβ),
    inner_ofBasis_ofBasis] at h1
  refine Prod.ext ?_ ?_
  · by_contra hne; rw [ite_eq_right hne, zero_mul] at h1; omega
  · by_contra hne; rw [ite_eq_right hne, mul_zero] at h1; omega

end CarrierRing

end PSHAlgebra

end RepresentationTheory
