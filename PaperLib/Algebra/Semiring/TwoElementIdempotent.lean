module

public import PaperLib.Algebra.Semiring.AddIdempotentWord

/-!
# Classification, Identities, and Finite Equational Bases of Two-Element AI-Semirings

Complete isomorphism classification of the six two-element constant-free additively idempotent
semirings (`L2`, `R2`, `M2`, `D2`, `T2`, `N2`), the quotient homomorphism
`AbsorberExtension.toM2Hom`, multiplicative-opposite dualities (`mulOppositeL2EquivR2`,
`mulOppositeR2EquivL2`), exact equational-theory characterizations in terms of word-support
invariants, explicit finite relative equational bases over `AddIdempSemiring.aiAxioms`, and
pairwise separation witnesses.

## Main declarations

- `AddIdempSemiring.L2`, `AddIdempSemiring.R2`, `AddIdempSemiring.M2`, `AddIdempSemiring.D2`,
  `AddIdempSemiring.T2`, `AddIdempSemiring.N2`.
- `AddIdempSemiring.AbsorberExtension.toM2Hom`,
  `AddIdempSemiring.AbsorberExtension.toM2Hom_surjective`,
  `AddIdempSemiring.mulOppositeL2EquivR2`, `AddIdempSemiring.mulOppositeR2EquivL2`,
  `AddIdempSemiring.two_element_classification`.
- `AddIdempSemiring.satisfiesEquation_M2_iff`, `AddIdempSemiring.satisfiesEquation_T2_iff`,
  `AddIdempSemiring.satisfiesEquation_N2_iff`, `AddIdempSemiring.satisfiesEquation_L2_iff`,
  `AddIdempSemiring.satisfiesEquation_R2_iff`, `AddIdempSemiring.satisfiesEquation_D2_iff`,
  `AddIdempSemiring.satisfiesEquation_D2_iff_forall_vars`.
- `AddIdempSemiring.l2RelAxioms`, `AddIdempSemiring.r2RelAxioms`, `AddIdempSemiring.m2RelAxioms`,
  `AddIdempSemiring.d2RelAxioms`, `AddIdempSemiring.t2RelAxioms`, `AddIdempSemiring.n2RelAxioms`.
- `AddIdempSemiring.isBasisFor_L2`, `AddIdempSemiring.isBasisFor_R2`,
  `AddIdempSemiring.isBasisFor_M2`, `AddIdempSemiring.isBasisFor_D2`,
  `AddIdempSemiring.isBasisFor_T2`, `AddIdempSemiring.isBasisFor_N2`.
- `AddIdempSemiring.isFinitelyBased_L2`, `AddIdempSemiring.isFinitelyBased_R2`,
  `AddIdempSemiring.isFinitelyBased_M2`, `AddIdempSemiring.isFinitelyBased_D2`,
  `AddIdempSemiring.isFinitelyBased_T2`, `AddIdempSemiring.isFinitelyBased_N2`.

## References

* Xiaolei Shao, Mengya Yue, *The unique limit subvariety of the max-plus variety and finite
  basis properties*, arXiv:2609.25843 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u
open FirstOrder FirstOrder.Language

namespace AddIdempSemiring

/-! ### The Six Two-Element AI-Semirings -/

/-- Two-element left-zero ai-semiring `L₂` (`+` is `max`, `x * y = x`). -/
inductive L2 : Type | zero | one deriving DecidableEq

/-- Two-element right-zero ai-semiring `R₂` (`+` is `max`, `x * y = y`). -/
inductive R2 : Type | zero | one deriving DecidableEq

/-- Two-element semilattice ai-semiring `M₂` (`+` is `max`, `x * y = x + y`). -/
inductive M2 : Type | zero | one deriving DecidableEq

/-- Two-element distributive-lattice ai-semiring `D₂` (`+` is `max`, `x * y = min x y`). -/
inductive D2 : Type | zero | one deriving DecidableEq

/-- Two-element constant-top ai-semiring `T₂` (`+` is `max`, `x * y = 1`). -/
inductive T2 : Type | zero | one deriving DecidableEq

/-- Two-element zero-multiplication ai-semiring `N₂` (`+` is `max`, `x * y = 0`). -/
inductive N2 : Type | zero | one deriving DecidableEq

section TwoElementInstances
/-- `Fintype` on `L2`. -/ instance : Fintype L2 := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` on `L2`. -/ instance : Nonempty L2 := ⟨.zero⟩

/-- `Nontrivial` on `L2`. -/ instance : Nontrivial L2 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_L2 : Fintype.card L2 = 2 := rfl

/-- `AddIdempSemiring` on `L2`: `x + y = max x y`, `x * y = x`. -/
instance : AddIdempSemiring L2 :=
  { add := fun | .zero, .zero => .zero | _, _ => .one, mul := fun x _ ↦ x,
    add_assoc := by decide, add_comm := by decide, add_self := by decide,
    mul_assoc := fun _ _ _ ↦ rfl, left_distrib := by decide, right_distrib := fun _ _ _ ↦ rfl }

@[simp, grind =] theorem L2.zero_add (x : L2) : L2.zero + x = x := by cases x <;> rfl

@[simp, grind =] theorem L2.add_zero (x : L2) : x + L2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem L2.one_add (x : L2) : L2.one + x = L2.one := by cases x <;> rfl

@[simp, grind =] theorem L2.add_one (x : L2) : x + L2.one = L2.one := by cases x <;> rfl

@[simp, grind =] theorem L2.mul_apply (x y : L2) : x * y = x := rfl

/-- `Fintype` on `R2`. -/ instance : Fintype R2 := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` on `R2`. -/ instance : Nonempty R2 := ⟨.zero⟩

/-- `Nontrivial` on `R2`. -/ instance : Nontrivial R2 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_R2 : Fintype.card R2 = 2 := rfl

/-- `AddIdempSemiring` on `R2`: `x + y = max x y`, `x * y = y`. -/
instance : AddIdempSemiring R2 :=
  { add := fun | .zero, .zero => .zero | _, _ => .one, mul := fun _ y ↦ y,
    add_assoc := by decide, add_comm := by decide, add_self := by decide,
    mul_assoc := fun _ _ _ ↦ rfl, left_distrib := fun _ _ _ ↦ rfl, right_distrib := by decide }

@[simp, grind =] theorem R2.zero_add (x : R2) : R2.zero + x = x := by cases x <;> rfl

@[simp, grind =] theorem R2.add_zero (x : R2) : x + R2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem R2.one_add (x : R2) : R2.one + x = R2.one := by cases x <;> rfl

@[simp, grind =] theorem R2.add_one (x : R2) : x + R2.one = R2.one := by cases x <;> rfl

@[simp, grind =] theorem R2.mul_apply (x y : R2) : x * y = y := rfl

/-- `Fintype` on `M2`. -/ instance : Fintype M2 := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` on `M2`. -/ instance : Nonempty M2 := ⟨.zero⟩

/-- `Nontrivial` on `M2`. -/ instance : Nontrivial M2 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_M2 : Fintype.card M2 = 2 := rfl

/-- `AddIdempSemiring` on `M2`: `x + y = max x y`, `x * y = x + y`. -/
instance : AddIdempSemiring M2 :=
  { add := fun | .zero, .zero => .zero | _, _ => .one,
    mul := fun | .zero, .zero => .zero | _, _ => .one,
    add_assoc := by decide, add_comm := by decide, add_self := by decide,
    mul_assoc := by decide, left_distrib := by decide, right_distrib := by decide }

@[simp, grind =] theorem M2.zero_add (x : M2) : M2.zero + x = x := by cases x <;> rfl

@[simp, grind =] theorem M2.add_zero (x : M2) : x + M2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem M2.one_add (x : M2) : M2.one + x = M2.one := by cases x <;> rfl

@[simp, grind =] theorem M2.add_one (x : M2) : x + M2.one = M2.one := by cases x <;> rfl

@[simp, grind =] theorem M2.zero_mul (x : M2) : M2.zero * x = x := by cases x <;> rfl

@[simp, grind =] theorem M2.mul_zero (x : M2) : x * M2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem M2.one_mul (x : M2) : M2.one * x = M2.one := by cases x <;> rfl

@[simp, grind =] theorem M2.mul_one (x : M2) : x * M2.one = M2.one := by cases x <;> rfl

/-- `Fintype` on `D2`. -/ instance : Fintype D2 := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` on `D2`. -/ instance : Nonempty D2 := ⟨.zero⟩

/-- `Nontrivial` on `D2`. -/ instance : Nontrivial D2 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_D2 : Fintype.card D2 = 2 := rfl

/-- `AddIdempSemiring` on `D2`: `x + y = max x y`, `x * y = min x y`. -/
instance : AddIdempSemiring D2 :=
  { add := fun | .zero, .zero => .zero | _, _ => .one,
    mul := fun | .one, .one => .one | _, _ => .zero,
    add_assoc := by decide, add_comm := by decide, add_self := by decide,
    mul_assoc := by decide, left_distrib := by decide, right_distrib := by decide }

@[simp, grind =] theorem D2.zero_add (x : D2) : D2.zero + x = x := by cases x <;> rfl

@[simp, grind =] theorem D2.add_zero (x : D2) : x + D2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem D2.one_add (x : D2) : D2.one + x = D2.one := by cases x <;> rfl

@[simp, grind =] theorem D2.add_one (x : D2) : x + D2.one = D2.one := by cases x <;> rfl

@[simp, grind =] theorem D2.zero_mul (x : D2) : D2.zero * x = D2.zero := by cases x <;> rfl

@[simp, grind =] theorem D2.mul_zero (x : D2) : x * D2.zero = D2.zero := by cases x <;> rfl

@[simp, grind =] theorem D2.one_mul (x : D2) : D2.one * x = x := by cases x <;> rfl

@[simp, grind =] theorem D2.mul_one (x : D2) : x * D2.one = x := by cases x <;> rfl

/-- `Fintype` on `T2`. -/ instance : Fintype T2 := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` on `T2`. -/ instance : Nonempty T2 := ⟨.zero⟩

/-- `Nontrivial` on `T2`. -/ instance : Nontrivial T2 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_T2 : Fintype.card T2 = 2 := rfl

/-- `AddIdempSemiring` on `T2`: `x + y = max x y`, `x * y = 1`. -/
instance : AddIdempSemiring T2 :=
  { add := fun | .zero, .zero => .zero | _, _ => .one, mul := fun _ _ ↦ .one,
    add_assoc := by decide, add_comm := by decide, add_self := by decide,
    mul_assoc := fun _ _ _ ↦ rfl, left_distrib := fun _ _ _ ↦ rfl,
    right_distrib := fun _ _ _ ↦ rfl }

@[simp, grind =] theorem T2.zero_add (x : T2) : T2.zero + x = x := by cases x <;> rfl

@[simp, grind =] theorem T2.add_zero (x : T2) : x + T2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem T2.one_add (x : T2) : T2.one + x = T2.one := by cases x <;> rfl

@[simp, grind =] theorem T2.add_one (x : T2) : x + T2.one = T2.one := by cases x <;> rfl

@[simp, grind =] theorem T2.mul_apply (x y : T2) : x * y = T2.one := rfl

/-- `Fintype` on `N2`. -/ instance : Fintype N2 := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` on `N2`. -/ instance : Nonempty N2 := ⟨.zero⟩

/-- `Nontrivial` on `N2`. -/ instance : Nontrivial N2 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_N2 : Fintype.card N2 = 2 := rfl

/-- `AddIdempSemiring` on `N2`: `x + y = max x y`, `x * y = 0`. -/
instance : AddIdempSemiring N2 :=
  { add := fun | .zero, .zero => .zero | _, _ => .one, mul := fun _ _ ↦ .zero,
    add_assoc := by decide, add_comm := by decide, add_self := by decide,
    mul_assoc := fun _ _ _ ↦ rfl, left_distrib := fun _ _ _ ↦ rfl,
    right_distrib := fun _ _ _ ↦ rfl }

@[simp, grind =] theorem N2.zero_add (x : N2) : N2.zero + x = x := by cases x <;> rfl

@[simp, grind =] theorem N2.add_zero (x : N2) : x + N2.zero = x := by cases x <;> rfl

@[simp, grind =] theorem N2.one_add (x : N2) : N2.one + x = N2.one := by cases x <;> rfl

@[simp, grind =] theorem N2.add_one (x : N2) : x + N2.one = N2.one := by cases x <;> rfl

@[simp, grind =] theorem N2.mul_apply (x y : N2) : x * y = N2.zero := rfl

/-- Quotient homomorphism `AbsorberExtension S → M2` sending `some _` to `0` and `infty` to `1`. -/
def AbsorberExtension.toM2Hom (S : Type u) [AddIdempSemiring S] :
    AbsorberExtension S →[addIdempSemiring] M2 where
  toFun | .some _ => M2.zero | .infty => M2.one
  map_fun' f x := by
    cases f <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases x 0 <;> cases x 1 <;> rfl
  map_rel' r _ := r.elim

theorem AbsorberExtension.toM2Hom_def (S : Type u) [AddIdempSemiring S] :
    (AbsorberExtension.toM2Hom S).toFun = fun | .some _ => M2.zero | .infty => M2.one := rfl

@[simp, grind =] theorem AbsorberExtension.toM2Hom_some {S : Type u} [AddIdempSemiring S]
    (a : S) : AbsorberExtension.toM2Hom S (.some a) = M2.zero := rfl

@[simp, grind =] theorem AbsorberExtension.toM2Hom_infty (S : Type u) [AddIdempSemiring S] :
    AbsorberExtension.toM2Hom S .infty = M2.one := rfl

/-- `AbsorberExtension.toM2Hom S` is surjective whenever `S` is nonempty. -/
theorem AbsorberExtension.toM2Hom_surjective (S : Type u) [AddIdempSemiring S] [Nonempty S] :
    Function.Surjective (AbsorberExtension.toM2Hom S) := fun y ↦ by
  cases y <;> [exact let ⟨a⟩ := ‹Nonempty S›; ⟨.some a, rfl⟩; exact ⟨.infty, rfl⟩]

/-- Canonical `addIdempSemiring`-isomorphism `L2ᵐᵒᵖ ≃ R2`. -/
def mulOppositeL2EquivR2 : L2ᵐᵒᵖ ≃[addIdempSemiring] R2 where
  toFun x := match x.unop with | .zero => .zero | .one => .one
  invFun y := .op (match y with | .zero => .zero | .one => .one)
  left_inv x := by rcases x with ⟨_ | _⟩ <;> rfl
  right_inv y := by cases y <;> rfl
  map_fun' f x := by
    cases f <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      rcases x 0 with ⟨_ | _⟩ <;> rcases x 1 with ⟨_ | _⟩ <;> rfl
  map_rel' r _ := r.elim

theorem mulOppositeL2EquivR2_def :
    mulOppositeL2EquivR2.toFun = fun x ↦ match x.unop with | .zero => .zero | .one => .one := rfl

@[simp] theorem mulOppositeL2EquivR2_zero : mulOppositeL2EquivR2 (.op .zero) = R2.zero := rfl

@[simp] theorem mulOppositeL2EquivR2_one : mulOppositeL2EquivR2 (.op .one) = R2.one := rfl

@[simp] theorem mulOppositeL2EquivR2_symm_zero : mulOppositeL2EquivR2.symm .zero = .op .zero := rfl

@[simp] theorem mulOppositeL2EquivR2_symm_one : mulOppositeL2EquivR2.symm .one = .op .one := rfl

/-- Canonical `addIdempSemiring`-isomorphism `R2ᵐᵒᵖ ≃ L2`. -/
def mulOppositeR2EquivL2 : R2ᵐᵒᵖ ≃[addIdempSemiring] L2 where
  toFun x := match x.unop with | .zero => .zero | .one => .one
  invFun y := .op (match y with | .zero => .zero | .one => .one)
  left_inv x := by rcases x with ⟨_ | _⟩ <;> rfl
  right_inv y := by cases y <;> rfl
  map_fun' f x := by
    cases f <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      rcases x 0 with ⟨_ | _⟩ <;> rcases x 1 with ⟨_ | _⟩ <;> rfl
  map_rel' r _ := r.elim

theorem mulOppositeR2EquivL2_def :
    mulOppositeR2EquivL2.toFun = fun x ↦ match x.unop with | .zero => .zero | .one => .one := rfl

@[simp] theorem mulOppositeR2EquivL2_zero : mulOppositeR2EquivL2 (.op .zero) = L2.zero := rfl

@[simp] theorem mulOppositeR2EquivL2_one : mulOppositeR2EquivL2 (.op .one) = L2.one := rfl

@[simp] theorem mulOppositeR2EquivL2_symm_zero : mulOppositeR2EquivL2.symm .zero = .op .zero := rfl

@[simp] theorem mulOppositeR2EquivL2_symm_one : mulOppositeR2EquivL2.symm .one = .op .one := rfl
end TwoElementInstances

/-! ### Classification of Two-Element AI-Semirings -/

section TwoElementClassification
private lemma iso_twoElem {E T : Type*} [AddIdempSemiring E] [AddIdempSemiring T] [DecidableEq E]
    {e₀ e₁ : E} (hne : e₀ ≠ e₁) (hcov : ∀ x : E, x = e₀ ∨ x = e₁) (hadd : e₀ + e₁ = e₁)
    (t₀ t₁ : T) (htne : t₀ ≠ t₁) (htcov : ∀ y : T, y = t₀ ∨ y = t₁) (htadd : t₀ + t₁ = t₁)
    (hm : ∀ x y : E, (if x * y = e₀ then t₀ else t₁) =
      (if x = e₀ then t₀ else t₁) * (if y = e₀ then t₀ else t₁)) :
    Nonempty (E ≃[addIdempSemiring] T) := by
  classical
  exact ⟨{ toFun x := if x = e₀ then t₀ else t₁, invFun y := if y = t₀ then e₀ else e₁
           left_inv x := by rcases hcov x with rfl | rfl <;> simp [hne.symm, htne.symm]
           right_inv y := by rcases htcov y with rfl | rfl <;> simp [hne.symm, htne.symm]
           map_fun' f x := by
             cases f <;> simp only [CompatibleAddIdempSemiring.funMap_add,
               CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
             · rcases hcov (x 0) with h0 | h0 <;> rcases hcov (x 1) with h1 | h1 <;>
                 simp [h0, h1, hne.symm, hadd, add_comm e₁ e₀, htadd, add_comm t₁ t₀]
             · exact hm (x 0) (x 1)
           map_rel' r _ := r.elim }⟩

/-- **Classification of two-element ai-semirings**: every two-element additively idempotent
semiring is isomorphic to one of `L2`, `R2`, `M2`, `D2`, `T2`, or `N2`. -/
theorem two_element_classification (E : Type*) [AddIdempSemiring E] [Fintype E]
    (hcard : Fintype.card E = 2) :
    Nonempty (E ≃[addIdempSemiring] L2) ∨ Nonempty (E ≃[addIdempSemiring] R2) ∨
    Nonempty (E ≃[addIdempSemiring] M2) ∨ Nonempty (E ≃[addIdempSemiring] D2) ∨
    Nonempty (E ≃[addIdempSemiring] T2) ∨ Nonempty (E ≃[addIdempSemiring] N2) := by
  classical
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, huniv⟩
  have hcov_ab : ∀ x : E, x = a ∨ x = b := fun x ↦ by
    have hx : x ∈ ({a, b} : Finset E) := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  obtain ⟨e₀, e₁, hne, hcov, hadd⟩ :
      ∃ e₀ e₁ : E, e₀ ≠ e₁ ∧ (∀ x : E, x = e₀ ∨ x = e₁) ∧ e₀ + e₁ = e₁ := by
    rcases hcov_ab (a + b) with h | h
    · exact ⟨b, a, hab.symm, fun x ↦ (hcov_ab x).symm, by rw [add_comm, h]⟩
    · exact ⟨a, b, hab, hcov_ab, h⟩
  have hle01 : natLE e₀ e₁ := natLE_iff.mpr hadd
  have hnot10 : ¬ natLE e₁ e₀ := fun h ↦ hne (natLE_antisymm hle01 h)
  have mkIso {T : Type} [AddIdempSemiring T] (t₀ t₁ : T) (htne : t₀ ≠ t₁)
      (htcov : ∀ y : T, y = t₀ ∨ y = t₁) (htadd : t₀ + t₁ = t₁)
      (hm : ∀ x y : E, (if x * y = e₀ then t₀ else t₁) =
        (if x = e₀ then t₀ else t₁) * (if y = e₀ then t₀ else t₁)) :=
    iso_twoElem hne hcov hadd t₀ t₁ htne htcov htadd hm
  rcases hcov (e₀ * e₀) with h00 | h00
  · rcases hcov (e₁ * e₁) with h11 | h11
    · have h01 : e₀ * e₁ = e₀ := (hcov _).resolve_right fun h ↦
        hnot10 (by have hm := mul_natLE_mul_right hle01 e₁; rwa [h, h11] at hm)
      have h10 : e₁ * e₀ = e₀ := (hcov _).resolve_right fun h ↦
        hnot10 (by have hm := mul_natLE_mul_left e₁ hle01; rwa [h, h11] at hm)
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| mkIso N2.zero N2.one
        (by decide) (by decide) rfl fun x y ↦ by
          rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
            simp [h00, h01, h10, h11]
    · rcases hcov (e₀ * e₁) with h01 | h01 <;> rcases hcov (e₁ * e₀) with h10 | h10
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| mkIso D2.zero D2.one
          (by decide) (by decide) rfl fun x y ↦ by
            rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
              simp [h00, h01, h10, h11, hne.symm]
      · exact Or.inl <| mkIso L2.zero L2.one (by decide) (by decide) rfl fun x y ↦ by
            rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
              simp [h00, h01, h10, h11, hne.symm]
      · exact Or.inr <| Or.inl <| mkIso R2.zero R2.one (by decide) (by decide) rfl fun x y ↦ by
            rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
              simp [h00, h01, h10, h11, hne.symm]
      · exact Or.inr <| Or.inr <| Or.inl <| mkIso M2.zero M2.one (by decide) (by decide) rfl
          fun x y ↦ by
            rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
              simp [h00, h01, h10, h11, hne.symm]
  · have h01 : e₀ * e₁ = e₁ := (hcov _).resolve_left fun h ↦
      hnot10 (by have hm := mul_natLE_mul_left e₀ hle01; rwa [h00, h] at hm)
    have h10 : e₁ * e₀ = e₁ := (hcov _).resolve_left fun h ↦
      hnot10 (by have hm := mul_natLE_mul_right hle01 e₀; rwa [h00, h] at hm)
    have h11 : e₁ * e₁ = e₁ := (hcov _).resolve_left fun h ↦
      hnot10 (by have hm := mul_natLE_mul hle01 hle01; rwa [h00, h] at hm)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| mkIso T2.zero T2.one
      (by decide) (by decide) rfl fun x y ↦ by
        rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
          simp [h00, h01, h10, h11, hne.symm]
end TwoElementClassification

/-! ### Identity Characterizations and Finite Equational Bases of Two-Element AI-Semirings -/

section TwoElementIdentities

private lemma satisfiesEquation_twoElem_iff {E α : Type*} [addIdempSemiring.Structure E]
    (z o : E) (hcov : ∀ x : E, x = z ∨ x = o) (hne : z ≠ o)
    {t₁ t₂ : addIdempSemiring.Term α} {P₁ P₂ : (α → E) → Prop}
    (h1 : ∀ v, t₁.realize v = o ↔ P₁ v) (h2 : ∀ v, t₂.realize v = o ↔ P₂ v) :
    SatisfiesEquation E t₁ t₂ ↔ ∀ v, P₁ v ↔ P₂ v := by
  refine ⟨fun h v ↦ by rw [← h1, ← h2, h v], fun h v ↦ ?_⟩
  rcases hcov (t₁.realize v) with ha | ha <;> rcases hcov (t₂.realize v) with hb | hb <;>
    [rw [ha, hb]; exact False.elim (hne (ha ▸ (h1 v).mpr ((h v).mpr ((h2 v).mp hb))));
     exact False.elim (hne (hb ▸ (h2 v).mpr ((h v).mp ((h1 v).mp ha)))); rw [ha, hb] ]

private lemma satisfiesEquation_twoElem_finset_iff {E α : Type*} [addIdempSemiring.Structure E]
    (z o : E) (hcov : ∀ x : E, x = z ∨ x = o) (hne : z ≠ o)
    {t₁ t₂ : addIdempSemiring.Term α} {s₁ s₂ : Finset α}
    (h1 : ∀ v, t₁.realize v = o ↔ ∃ a ∈ s₁, v a = o)
    (h2 : ∀ v, t₂.realize v = o ↔ ∃ a ∈ s₂, v a = o) :
    SatisfiesEquation E t₁ t₂ ↔ s₁ = s₂ := by
  classical
  rw [satisfiesEquation_twoElem_iff z o hcov hne h1 h2]
  exact ⟨fun h ↦ Finset.ext fun x ↦ by simpa [hne] using h (fun a ↦ if a = x then o else z),
    fun h _ ↦ by rw [h]⟩

private lemma realize_M2_eq_one_iff {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → M2) :
    t.realize v = M2.one ↔ ∃ a ∈ t.varFinset, v a = M2.one := by
  induction t using term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ =>
    rw [realize_addTerm, (by decide : ∀ x y : M2, x + y = M2.one ↔ x = M2.one ∨ y = M2.one),
      ih₁, ih₂, varFinset_addTerm]; aesop
  | mul _ _ ih₁ ih₂ =>
    rw [realize_mulTerm, (by decide : ∀ x y : M2, x * y = M2.one ↔ x = M2.one ∨ y = M2.one),
      ih₁, ih₂, varFinset_mulTerm]; aesop

/-- `M2` satisfies `t₁ ≈ t₂` iff `t₁` and `t₂` have the same variable set (regular identity). -/
theorem satisfiesEquation_M2_iff {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation M2 t₁ t₂ ↔ t₁.varFinset = t₂.varFinset :=
  satisfiesEquation_twoElem_finset_iff M2.zero M2.one (by decide) (by decide)
    (realize_M2_eq_one_iff t₁) (realize_M2_eq_one_iff t₂)

private lemma realize_T2_of_isProper {α : Type*} {t : addIdempSemiring.Term α} (ht : t.IsProper)
    (v : α → T2) : t.realize v = T2.one := by
  induction t using term_ind with
  | var a => exact False.elim ((Term.isProper_var a).mp ht)
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm]
    rcases (Term.isProper_addTerm t₁ t₂).mp ht with h1 | h2 <;> [rw [ih₁ h1]; rw [ih₂ h2] ] <;> simp
  | mul _ _ _ _ => simp

private lemma realize_T2_eq_one_iff_of_not_isProper {α : Type*} [DecidableEq α]
    {t : addIdempSemiring.Term α} (ht : ¬ t.IsProper) (v : α → T2) :
    t.realize v = T2.one ↔ ∃ a ∈ t.varFinset, v a = T2.one := by
  induction t using term_ind with
  | var _ => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm, (by decide : ∀ x y : T2, x + y = T2.one ↔ x = T2.one ∨ y = T2.one),
      ih₁ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h))),
      ih₂ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h))),
      varFinset_addTerm]; aesop
  | mul t₁ t₂ _ _ => exact False.elim (ht ((Term.isProper_mulTerm t₁ t₂).mpr trivial))

/-- `T2` satisfies `t₁ ≈ t₂` iff both terms are proper, or neither is proper and both have the
same variable set. -/
theorem satisfiesEquation_T2_iff {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation T2 t₁ t₂ ↔
      (t₁.IsProper ∧ t₂.IsProper) ∨
        (¬ t₁.IsProper ∧ ¬ t₂.IsProper ∧ t₁.varFinset = t₂.varFinset) := by
  by_cases hp1 : t₁.IsProper <;> by_cases hp2 : t₂.IsProper
  · simp [hp1, hp2, satisfiesEquation_iff, realize_T2_of_isProper hp1, realize_T2_of_isProper hp2]
  · simp only [hp1, hp2, and_false, not_true_eq_false, false_and, or_self, iff_false]
    intro h; have h0 := h (fun _ ↦ T2.zero); rw [realize_T2_of_isProper hp1] at h0
    rcases (realize_T2_eq_one_iff_of_not_isProper hp2 _).mp h0.symm with ⟨_, _, hc⟩; cases hc
  · simp only [hp1, hp2, false_and, not_true_eq_false, and_false, or_self, iff_false]
    intro h; have h0 := h (fun _ ↦ T2.zero); rw [realize_T2_of_isProper hp2] at h0
    rcases (realize_T2_eq_one_iff_of_not_isProper hp1 _).mp h0 with ⟨_, _, hc⟩; cases hc
  · simp only [hp1, hp2, and_self, false_or, not_false_eq_true, true_and]
    exact satisfiesEquation_twoElem_finset_iff T2.zero T2.one (by decide) (by decide)
      (realize_T2_eq_one_iff_of_not_isProper hp1) (realize_T2_eq_one_iff_of_not_isProper hp2)

private lemma realize_N2_eq_one_iff {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → N2) :
    t.realize v = N2.one ↔ ∃ a ∈ t.linearVars, v a = N2.one := by
  induction t using term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ =>
    rw [realize_addTerm, (by decide : ∀ x y : N2, x + y = N2.one ↔ x = N2.one ∨ y = N2.one),
      ih₁, ih₂, Term.linearVars_addTerm]; aesop
  | mul _ _ _ _ => simp

/-- `N2` satisfies `t₁ ≈ t₂` iff `t₁` and `t₂` have the same singleton-word support. -/
theorem satisfiesEquation_N2_iff {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation N2 t₁ t₂ ↔ t₁.linearVars = t₂.linearVars :=
  satisfiesEquation_twoElem_finset_iff N2.zero N2.one (by decide) (by decide)
    (realize_N2_eq_one_iff t₁) (realize_N2_eq_one_iff t₂)

private lemma realize_L2_eq_one_iff {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → L2) :
    t.realize v = L2.one ↔ ∃ a ∈ t.headVars, v a = L2.one := by
  induction t using term_ind with
  | var _ => simp
  | add _ _ ih₁ ih₂ =>
    rw [realize_addTerm, (by decide : ∀ x y : L2, x + y = L2.one ↔ x = L2.one ∨ y = L2.one),
      ih₁, ih₂, Term.headVars_addTerm]; aesop
  | mul _ _ ih₁ _ => rw [realize_mulTerm, L2.mul_apply, Term.headVars_mulTerm]; exact ih₁

/-- `L2` satisfies `t₁ ≈ t₂` iff `t₁` and `t₂` have the same set of first letters. -/
theorem satisfiesEquation_L2_iff {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation L2 t₁ t₂ ↔ t₁.headVars = t₂.headVars :=
  satisfiesEquation_twoElem_finset_iff L2.zero L2.one (by decide) (by decide)
    (realize_L2_eq_one_iff t₁) (realize_L2_eq_one_iff t₂)

/-- `R2` satisfies `t₁ ≈ t₂` iff `t₁` and `t₂` have the same set of last letters. -/
theorem satisfiesEquation_R2_iff {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation R2 t₁ t₂ ↔ t₁.lastVars = t₂.lastVars := by
  rw [← mulOppositeL2EquivR2.satisfiesEquation_iff, satisfiesEquation_mulOpposite_iff,
    satisfiesEquation_L2_iff, Term.headVars_reverse, Term.headVars_reverse]

private lemma lift_D2_eq_one_iff {α : Type*} [DecidableEq α] (w : FreeSemigroup α) (v : α → D2) :
    FreeSemigroup.lift v w = D2.one ↔ ∀ a ∈ w.vars, v a = D2.one := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp
  | ih2 _ _ _ ih =>
    rw [map_mul, FreeSemigroup.lift_of,
      (by decide : ∀ x y : D2, x * y = D2.one ↔ x = D2.one ∧ y = D2.one),
      ih, FreeSemigroup.vars_mul, FreeSemigroup.vars_of]; simp

private lemma realize_D2_eq_one_iff {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → D2) :
    t.realize v = D2.one ↔ ∃ w ∈ t.wordSupport, (w.vars : Set α) ⊆ {a | v a = D2.one} := by
  rw [realize_eq_finsetSum_wordSupport]; refine ⟨fun h ↦ ?_, fun ⟨w, hw, hsub⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have hle : natLE (finsetSum t.wordSupport t.wordSupport_nonempty (FreeSemigroup.lift v))
        D2.zero := (finsetSum_natLE_iff _ _).mpr fun w hw ↦ by
      cases hval : FreeSemigroup.lift v w
      · simp
      · exact False.elim (hnone w hw ((lift_D2_eq_one_iff w v).mp hval))
    rw [h] at hle; simp at hle
  · have hle := natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hw
    rw [(lift_D2_eq_one_iff w v).mpr fun a ha ↦ hsub ha, natLE_iff] at hle
    simpa using hle.symm

/-- `D2` satisfies `t₁ ≈ t₂` iff for every `S : Set α`, `t₁.wordSupport` contains a word whose
variables lie in `S` precisely when `t₂.wordSupport` does. -/
theorem satisfiesEquation_D2_iff {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation D2 t₁ t₂ ↔
      ∀ S : Set α, (∃ w ∈ t₁.wordSupport, (w.vars : Set α) ⊆ S) ↔
        (∃ w ∈ t₂.wordSupport, (w.vars : Set α) ⊆ S) := by
  rw [satisfiesEquation_twoElem_iff D2.zero D2.one (by decide) (by decide)
    (realize_D2_eq_one_iff t₁) (realize_D2_eq_one_iff t₂)]
  refine ⟨fun h S ↦ ?_, fun h v ↦ h {a | v a = D2.one}⟩
  classical
  let v : α → D2 := fun a ↦ if a ∈ S then D2.one else D2.zero
  simpa [(by ext a; simp [v] : {a | v a = D2.one} = S)] using h v

/-- Equivalent finite-witness form of `satisfiesEquation_D2_iff`. -/
theorem satisfiesEquation_D2_iff_forall_vars {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation D2 t₁ t₂ ↔
      (∀ w₁ ∈ t₁.wordSupport, ∃ w₂ ∈ t₂.wordSupport, w₂.vars ⊆ w₁.vars) ∧
      (∀ w₂ ∈ t₂.wordSupport, ∃ w₁ ∈ t₁.wordSupport, w₁.vars ⊆ w₂.vars) := by
  rw [satisfiesEquation_D2_iff]
  refine ⟨fun h ↦ ⟨fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ S ↦ ⟨?_, ?_⟩⟩
  · rcases (h w₁.vars).mp ⟨w₁, hw₁, Set.Subset.rfl⟩ with ⟨w₂, hw₂, hsub⟩
    exact ⟨w₂, hw₂, Finset.coe_subset.mp hsub⟩
  · rcases (h w₂.vars).mpr ⟨w₂, hw₂, Set.Subset.rfl⟩ with ⟨w₁, hw₁, hsub⟩
    exact ⟨w₁, hw₁, Finset.coe_subset.mp hsub⟩
  · rintro ⟨w₁, hw₁, hsub⟩; rcases h₁ w₁ hw₁ with ⟨w₂, hw₂, h21⟩
    exact ⟨w₂, hw₂, (Finset.coe_subset.mpr h21).trans hsub⟩
  · rintro ⟨w₂, hw₂, hsub⟩; rcases h₂ w₂ hw₂ with ⟨w₁, hw₁, h12⟩
    exact ⟨w₁, hw₁, (Finset.coe_subset.mpr h12).trans hsub⟩

/-- Relative equational axiom `{x y ≈ x}` for `L2`. -/
def l2RelAxioms : Finset addIdempSemiring.FinEquation := {⟨2, mulTerm (.var 0) (.var 1), .var 0⟩}

theorem l2RelAxioms_def : l2RelAxioms = {⟨2, mulTerm (.var 0) (.var 1), .var 0⟩} := rfl

/-- Relative equational axiom `{x y ≈ y}` for `R2`. -/
def r2RelAxioms : Finset addIdempSemiring.FinEquation := {⟨2, mulTerm (.var 0) (.var 1), .var 1⟩}

theorem r2RelAxioms_def : r2RelAxioms = {⟨2, mulTerm (.var 0) (.var 1), .var 1⟩} := rfl

/-- Relative equational axiom `{x y ≈ x + y}` for `M2`. -/
def m2RelAxioms : Finset addIdempSemiring.FinEquation :=
  {⟨2, mulTerm (.var 0) (.var 1), addTerm (.var 0) (.var 1)⟩}

theorem m2RelAxioms_def :
    m2RelAxioms = {⟨2, mulTerm (.var 0) (.var 1), addTerm (.var 0) (.var 1)⟩} := rfl

/-- Relative equational axioms `{x y ≈ y x, x² ≈ x, x + x y ≈ x}` for `D2`. -/
def d2RelAxioms : Finset addIdempSemiring.FinEquation :=
  {⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩,
   ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩,
   ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)), .var 0⟩}

theorem d2RelAxioms_def : d2RelAxioms =
    {⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩,
     ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩,
     ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)), .var 0⟩} := rfl

/-- Relative equational axioms `{x₁ x₂ ≈ y₁ y₂, x² ≈ x² + x}` for `T2`. -/
def t2RelAxioms : Finset addIdempSemiring.FinEquation :=
  {⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩,
   ⟨1, mulTerm (.var 0) (.var 0), addTerm (mulTerm (.var 0) (.var 0)) (.var 0)⟩}

theorem t2RelAxioms_def : t2RelAxioms =
    {⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩,
     ⟨1, mulTerm (.var 0) (.var 0), addTerm (mulTerm (.var 0) (.var 0)) (.var 0)⟩} := rfl

/-- Relative equational axioms `{x₁ x₂ ≈ y₁ y₂, x ≈ x² + x}` for `N2`. -/
def n2RelAxioms : Finset addIdempSemiring.FinEquation :=
  {⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩,
   ⟨1, .var 0, addTerm (mulTerm (.var 0) (.var 0)) (.var 0)⟩}

theorem n2RelAxioms_def : n2RelAxioms =
    {⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩,
     ⟨1, .var 0, addTerm (mulTerm (.var 0) (.var 0)) (.var 0)⟩} := rfl

private lemma realize_eq_finsetSum_of_term {S α : Type*} [AddIdempSemiring S]
    {f : addIdempSemiring.Term α → Finset α} (hf : ∀ t, (f t).Nonempty)
    (heval : ∀ (t : addIdempSemiring.Term α) (v : α → S), t.realize v = finsetSum (f t) (hf t) v)
    {t₁ t₂ : addIdempSemiring.Term α} (h : f t₁ = f t₂) : SatisfiesEquation S t₁ t₂ :=
  fun v ↦ by rw [heval, heval]; exact finsetSum_congr _ _ h fun _ _ ↦ rfl

/-- `aiAxioms ∪ l2RelAxioms` is a finite equational basis for `L2`. -/
theorem isBasisFor_L2 :
    IsBasisFor ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ l2RelAxioms)
      (finEqTheory addIdempSemiring L2) := by
  refine isBasisFor_aiAxioms_union_of_aiModels (fun e he ↦ ?_) fun e he T _ hT ↦ ?_
  · rcases Finset.mem_singleton.mp (Finset.mem_coe.mp he) with rfl
    exact (satisfiesEquation_L2_iff _ _).mpr rfl
  · have hmul : ∀ a b : T, a * b = a := fun a b ↦ by
      have h := hT ⟨2, mulTerm (.var 0) (.var 1), .var 0⟩ (by simp [l2RelAxioms_def]) ![a, b]
      simpa using h
    have hev : ∀ (t : addIdempSemiring.Term (Fin e.1)) (v : Fin e.1 → T),
        t.realize v = finsetSum t.headVars t.headVars_nonempty v := fun t v ↦ by
      induction t using term_ind with
      | var _ => simp
      | add t₁ t₂ ih₁ ih₂ =>
        rw [realize_addTerm, ih₁, ih₂, ← finsetSum_union]
        exact finsetSum_congr _ _ (Term.headVars_addTerm t₁ t₂).symm fun _ _ ↦ rfl
      | mul t₁ t₂ ih₁ _ =>
        rw [realize_mulTerm, hmul, ih₁]
        exact finsetSum_congr _ _ (Term.headVars_mulTerm t₁ t₂).symm fun _ _ ↦ rfl
    exact realize_eq_finsetSum_of_term Term.headVars_nonempty hev
      ((satisfiesEquation_L2_iff _ _).mp (mem_finEqTheory_iff.mp he))

/-- `L2` is finitely based. -/
theorem isFinitelyBased_L2 : IsFinitelyBased addIdempSemiring L2 := by
  classical exact ⟨aiAxioms ∪ l2RelAxioms, by simpa [Finset.coe_union] using isBasisFor_L2⟩

/-- `aiAxioms ∪ r2RelAxioms` is a finite equational basis for `R2`. -/
theorem isBasisFor_R2 :
    IsBasisFor ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ r2RelAxioms)
      (finEqTheory addIdempSemiring R2) := by
  refine isBasisFor_aiAxioms_union_of_aiModels (fun e he ↦ ?_) fun e he T _ hT ↦ ?_
  · rcases Finset.mem_singleton.mp (Finset.mem_coe.mp he) with rfl
    exact (satisfiesEquation_R2_iff _ _).mpr rfl
  · have hmul : ∀ a b : T, a * b = b := fun a b ↦ by
      have h := hT ⟨2, mulTerm (.var 0) (.var 1), .var 1⟩ (by simp [r2RelAxioms_def]) ![a, b]
      simpa using h
    have hev : ∀ (t : addIdempSemiring.Term (Fin e.1)) (v : Fin e.1 → T),
        t.realize v = finsetSum t.lastVars t.lastVars_nonempty v := fun t v ↦ by
      induction t using term_ind with
      | var _ => simp
      | add t₁ t₂ ih₁ ih₂ =>
        rw [realize_addTerm, ih₁, ih₂, ← finsetSum_union]
        exact finsetSum_congr _ _ (Term.lastVars_addTerm t₁ t₂).symm fun _ _ ↦ rfl
      | mul t₁ t₂ _ ih₂ =>
        rw [realize_mulTerm, hmul, ih₂]
        exact finsetSum_congr _ _ (Term.lastVars_mulTerm t₁ t₂).symm fun _ _ ↦ rfl
    exact realize_eq_finsetSum_of_term Term.lastVars_nonempty hev
      ((satisfiesEquation_R2_iff _ _).mp (mem_finEqTheory_iff.mp he))

/-- `R2` is finitely based. -/
theorem isFinitelyBased_R2 : IsFinitelyBased addIdempSemiring R2 := by
  classical exact ⟨aiAxioms ∪ r2RelAxioms, by simpa [Finset.coe_union] using isBasisFor_R2⟩

/-- `aiAxioms ∪ m2RelAxioms` is a finite equational basis for `M2`. -/
theorem isBasisFor_M2 :
    IsBasisFor ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ m2RelAxioms)
      (finEqTheory addIdempSemiring M2) := by
  refine isBasisFor_aiAxioms_union_of_aiModels (fun e he ↦ ?_) fun e he T _ hT ↦ ?_
  · rcases Finset.mem_singleton.mp (Finset.mem_coe.mp he) with rfl
    exact (satisfiesEquation_M2_iff _ _).mpr rfl
  · have hmul : ∀ a b : T, a * b = a + b := fun a b ↦ by
      have h := hT ⟨2, mulTerm (.var 0) (.var 1), addTerm (.var 0) (.var 1)⟩
        (by simp [m2RelAxioms_def]) ![a, b]
      simpa using h
    have hev : ∀ (t : addIdempSemiring.Term (Fin e.1)) (v : Fin e.1 → T),
        t.realize v = finsetSum t.varFinset (varFinset_nonempty t) v := fun t v ↦ by
      induction t using term_ind with
      | var _ => simp
      | add t₁ t₂ ih₁ ih₂ =>
        rw [realize_addTerm, ih₁, ih₂, ← finsetSum_union]
        exact finsetSum_congr _ _ (varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
      | mul t₁ t₂ ih₁ ih₂ =>
        rw [realize_mulTerm, hmul, ih₁, ih₂, ← finsetSum_union]
        exact finsetSum_congr _ _ (varFinset_mulTerm t₁ t₂).symm fun _ _ ↦ rfl
    exact realize_eq_finsetSum_of_term varFinset_nonempty hev
      ((satisfiesEquation_M2_iff _ _).mp (mem_finEqTheory_iff.mp he))

/-- `M2` is finitely based. -/
theorem isFinitelyBased_M2 : IsFinitelyBased addIdempSemiring M2 := by
  classical exact ⟨aiAxioms ∪ m2RelAxioms, by simpa [Finset.coe_union] using isBasisFor_M2⟩

private lemma d2_word_natLE_of_vars_subset {T α : Type*} [AddIdempSemiring T] [DecidableEq α]
    (hcomm : ∀ a b : T, a * b = b * a) (hidem : ∀ a : T, a * a = a)
    (habs : ∀ a b : T, a + a * b = a) {w₁ w₂ : FreeSemigroup α} (hsub : w₂.vars ⊆ w₁.vars)
    (v : α → T) : natLE (FreeSemigroup.lift v w₁) (FreeSemigroup.lift v w₂) := by
  let _ : CommSemigroup T := { mul_comm := hcomm }
  have habs_var : ∀ (w : FreeSemigroup α) (x : α), x ∈ w.vars →
      FreeSemigroup.lift v w * v x = FreeSemigroup.lift v w := by
    intro w x
    induction w using FreeSemigroup.recOnMul with
    | ih1 b =>
      intro hbx; rw [FreeSemigroup.vars_of, Finset.mem_singleton] at hbx
      rw [FreeSemigroup.lift_of, hbx, hidem]
    | ih2 b u _ ihu =>
      intro hx; rw [FreeSemigroup.vars_mul, Finset.mem_union] at hx
      rcases hx with hxb | hxu
      · rw [FreeSemigroup.vars_of, Finset.mem_singleton] at hxb
        rw [map_mul, FreeSemigroup.lift_of, hxb, mul_comm (v b), mul_assoc, hidem, mul_comm]
      · rw [map_mul, mul_assoc, ihu hxu]
  have habs_word : ∀ u : FreeSemigroup α, u.vars ⊆ w₁.vars →
      FreeSemigroup.lift v w₁ * FreeSemigroup.lift v u = FreeSemigroup.lift v w₁ := by
    intro u
    induction u using FreeSemigroup.recOnMul with
    | ih1 c => intro hc; rw [FreeSemigroup.lift_of]; exact habs_var w₁ c (hc (by simp))
    | ih2 c u _ ihu =>
      intro hcu; rw [FreeSemigroup.vars_mul, Finset.union_subset_iff] at hcu
      rw [map_mul, ← mul_assoc, FreeSemigroup.lift_of, habs_var w₁ c (hcu.1 (by simp)), ihu hcu.2]
  rw [natLE_iff, ← habs_word w₂ hsub, mul_comm (FreeSemigroup.lift v w₁), add_comm]
  exact habs (FreeSemigroup.lift v w₂) (FreeSemigroup.lift v w₁)

/-- `aiAxioms ∪ d2RelAxioms` is a finite equational basis for `D2`. -/
theorem isBasisFor_D2 :
    IsBasisFor ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ d2RelAxioms)
      (finEqTheory addIdempSemiring D2) := by
  refine isBasisFor_aiAxioms_union_of_aiModels (fun e he ↦ ?_) fun e he T _ hT ↦ ?_
  · simp only [d2RelAxioms_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [satisfiesEquation_D2_iff_forall_vars] <;> decide
  · have hcomm : ∀ a b : T, a * b = b * a := fun a b ↦ by
      have h := hT ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩
        (by simp [d2RelAxioms_def]) ![a, b]
      simpa using h
    have hidem : ∀ a : T, a * a = a := fun a ↦ by
      have h := hT ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩ (by simp [d2RelAxioms_def]) ![a]
      simpa using h
    have habs : ∀ a b : T, a + a * b = a := fun a b ↦ by
      have h := hT ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)), .var 0⟩
        (by simp [d2RelAxioms_def]) ![a, b]
      simpa using h
    rcases (satisfiesEquation_D2_iff_forall_vars _ _).mp (mem_finEqTheory_iff.mp he) with ⟨h12, h21⟩
    intro v; refine natLE_antisymm ?_ ?_
    · rw [realize_eq_finsetSum_wordSupport e.2.1, realize_eq_finsetSum_wordSupport e.2.2,
        finsetSum_natLE_iff]
      intro w₁ hw₁; rcases h12 w₁ hw₁ with ⟨w₂, hw₂, hsub⟩
      exact natLE_trans (d2_word_natLE_of_vars_subset hcomm hidem habs hsub v)
        (natLE_finsetSum e.2.2.wordSupport_nonempty (FreeSemigroup.lift v) hw₂)
    · rw [realize_eq_finsetSum_wordSupport e.2.2, realize_eq_finsetSum_wordSupport e.2.1,
        finsetSum_natLE_iff]
      intro w₂ hw₂; rcases h21 w₂ hw₂ with ⟨w₁, hw₁, hsub⟩
      exact natLE_trans (d2_word_natLE_of_vars_subset hcomm hidem habs hsub v)
        (natLE_finsetSum e.2.1.wordSupport_nonempty (FreeSemigroup.lift v) hw₁)

/-- `D2` is finitely based. -/
theorem isFinitelyBased_D2 : IsFinitelyBased addIdempSemiring D2 := by
  classical exact ⟨aiAxioms ∪ d2RelAxioms, by simpa [Finset.coe_union] using isBasisFor_D2⟩

private lemma realize_not_isProper_eq_finsetSum {T α : Type*} [AddIdempSemiring T] [DecidableEq α]
    {t : addIdempSemiring.Term α} (ht : ¬ t.IsProper) (v : α → T) :
    t.realize v = finsetSum t.varFinset (varFinset_nonempty t) v := by
  induction t using term_ind with
  | var _ => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm,
      ih₁ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h))),
      ih₂ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h))),
      ← finsetSum_union]
    exact finsetSum_congr _ _ (varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
  | mul t₁ t₂ _ _ => exact False.elim (ht ((Term.isProper_mulTerm t₁ t₂).mpr trivial))

/-- `aiAxioms ∪ t2RelAxioms` is a finite equational basis for `T2`. -/
theorem isBasisFor_T2 :
    IsBasisFor ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ t2RelAxioms)
      (finEqTheory addIdempSemiring T2) := by
  refine isBasisFor_aiAxioms_union_of_aiModels (fun e he ↦ ?_) fun e he T _ hT ↦ ?_
  · simp only [t2RelAxioms_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [satisfiesEquation_T2_iff] <;> simp
  · have hconst : ∀ a b c d : T, a * b = c * d := fun a b c d ↦ by
      have h := hT ⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩
        (by simp [t2RelAxioms_def]) ![a, b, c, d]
      simpa using h
    have htop : ∀ a b : T, a * a + b = a * a := fun a b ↦ by
      have hb := hT ⟨1, mulTerm (.var 0) (.var 0), addTerm (mulTerm (.var 0) (.var 0)) (.var 0)⟩
        (by simp [t2RelAxioms_def]) ![b]
      have hb' : b * b + b = b * b := (by simpa using hb : b * b = b * b + b).symm
      rwa [hconst b b a a] at hb'
    have hprop : ∀ {t : addIdempSemiring.Term (Fin e.1)}, t.IsProper →
        ∀ (v : Fin e.1 → T) (a : T), t.realize v = a * a := by
      intro t ht v a
      induction t using term_ind with
      | var i => exact False.elim ((Term.isProper_var i).mp ht)
      | add t₁ t₂ ih₁ ih₂ =>
        rw [realize_addTerm]; rcases (Term.isProper_addTerm t₁ t₂).mp ht with h1 | h2
        · rw [ih₁ h1, htop]
        · rw [ih₂ h2, add_comm, htop]
      | mul _ _ _ _ => rw [realize_mulTerm]; exact hconst _ _ a a
    rcases (satisfiesEquation_T2_iff _ _).mp (mem_finEqTheory_iff.mp he) with
      ⟨hp1, hp2⟩ | ⟨hnp1, hnp2, hvars⟩
    · intro v; rcases varFinset_nonempty e.2.1 with ⟨i, _⟩
      rw [hprop hp1 v (v i), hprop hp2 v (v i)]
    · intro v
      rw [realize_not_isProper_eq_finsetSum hnp1, realize_not_isProper_eq_finsetSum hnp2]
      exact finsetSum_congr _ _ hvars fun _ _ ↦ rfl

/-- `T2` is finitely based. -/
theorem isFinitelyBased_T2 : IsFinitelyBased addIdempSemiring T2 := by
  classical exact ⟨aiAxioms ∪ t2RelAxioms, by simpa [Finset.coe_union] using isBasisFor_T2⟩

/-- `aiAxioms ∪ n2RelAxioms` is a finite equational basis for `N2`. -/
theorem isBasisFor_N2 :
    IsBasisFor ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ n2RelAxioms)
      (finEqTheory addIdempSemiring N2) := by
  refine isBasisFor_aiAxioms_union_of_aiModels (fun e he ↦ ?_) fun e he T _ hT ↦ ?_
  · simp only [n2RelAxioms_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [satisfiesEquation_N2_iff] <;> decide
  · have hconst : ∀ a b c d : T, a * b = c * d := fun a b c d ↦ by
      have h := hT ⟨4, mulTerm (.var 0) (.var 1), mulTerm (.var 2) (.var 3)⟩
        (by simp [n2RelAxioms_def]) ![a, b, c, d]
      simpa using h
    have hbot : ∀ a b : T, a * a + b = b := fun a b ↦ by
      have hb := hT ⟨1, .var 0, addTerm (mulTerm (.var 0) (.var 0)) (.var 0)⟩
        (by simp [n2RelAxioms_def]) ![b]
      have hb' : b * b + b = b := (by simpa using hb : b = b * b + b).symm
      rwa [hconst b b a a] at hb'
    have hev : ∀ (t : addIdempSemiring.Term (Fin e.1)) (v : Fin e.1 → T) (z : T),
        t.realize v = if h : t.linearVars.Nonempty then finsetSum t.linearVars h v else z * z := by
      intro t v z; induction t using term_ind with
      | var i => simp
      | add t₁ t₂ ih₁ ih₂ =>
        rw [realize_addTerm, ih₁, ih₂]
        by_cases h1 : t₁.linearVars.Nonempty <;> by_cases h2 : t₂.linearVars.Nonempty
        · have hu : (addTerm t₁ t₂).linearVars.Nonempty :=
            (Term.linearVars_addTerm t₁ t₂).symm ▸ h1.mono Finset.subset_union_left
          simp only [h1, h2, hu, ↓reduceDIte]
          rw [← finsetSum_union]
          exact finsetSum_congr _ _ (Term.linearVars_addTerm t₁ t₂) fun _ _ ↦ rfl
        · have heq : t₂.linearVars = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
          have hu : (addTerm t₁ t₂).linearVars.Nonempty :=
            (Term.linearVars_addTerm t₁ t₂).symm ▸ h1.mono Finset.subset_union_left
          simp only [h1, h2, hu, ↓reduceDIte]
          rw [add_comm, hbot]; exact finsetSum_congr _ _ (by simp [heq]) fun _ _ ↦ rfl
        · have heq : t₁.linearVars = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
          have hu : (addTerm t₁ t₂).linearVars.Nonempty :=
            (Term.linearVars_addTerm t₁ t₂).symm ▸ h2.mono Finset.subset_union_right
          simp only [h1, h2, hu, ↓reduceDIte, hbot]
          exact finsetSum_congr _ _ (by simp [heq]) fun _ _ ↦ rfl
        · have heq1 : t₁.linearVars = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
          have heq2 : t₂.linearVars = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
          have hu : ¬ (addTerm t₁ t₂).linearVars.Nonempty := by simp [heq1, heq2]
          simp only [h1, h2, hu, ↓reduceDIte, add_self]
      | mul t₁ t₂ _ _ =>
        simp only [Term.linearVars_mulTerm, Finset.not_nonempty_empty, ↓reduceDIte, realize_mulTerm]
        exact hconst _ _ z z
    have hlin := (satisfiesEquation_N2_iff _ _).mp (mem_finEqTheory_iff.mp he)
    intro v; rcases varFinset_nonempty e.2.1 with ⟨i, _⟩
    rw [hev e.2.1 v (v i), hev e.2.2 v (v i)]
    by_cases hne : e.2.1.linearVars.Nonempty
    · have hne2 : e.2.2.linearVars.Nonempty := hlin ▸ hne
      simp only [hne, hne2, ↓reduceDIte]; exact finsetSum_congr _ _ hlin fun _ _ ↦ rfl
    · have hne2 : ¬ e.2.2.linearVars.Nonempty := hlin ▸ hne
      simp [hne, hne2]

/-- `N2` is finitely based. -/
theorem isFinitelyBased_N2 : IsFinitelyBased addIdempSemiring N2 := by
  classical exact ⟨aiAxioms ∪ n2RelAxioms, by simpa [Finset.coe_union] using isBasisFor_N2⟩

end TwoElementIdentities

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness for `IsAbsorbingTop` on a nontrivial carrier (`M2.one`). -/
theorem isAbsorbingTop_M2_one : IsAbsorbingTop M2.one := by simp

/-- Negative witness for `IsAbsorbingTop` on a nontrivial carrier (`M2.zero`). -/
theorem not_isAbsorbingTop_M2_zero : ¬ IsAbsorbingTop M2.zero := fun h ↦ by cases h.add_top M2.one

/-- Active witness separating `L2` from `R2`: `x₀ * x₁ ≈ x₀` holds in `L2` and fails in `R2`. -/
theorem l2_satisfies_leftZero_and_not_r2 :
    SatisfiesEquation L2 (mulTerm (.var 0) (.var 1) : addIdempSemiring.Term (Fin 2)) (.var 0) ∧
    ¬ SatisfiesEquation R2 (mulTerm (.var 0) (.var 1) : addIdempSemiring.Term (Fin 2)) (.var 0) :=
  ⟨by rw [satisfiesEquation_L2_iff]; decide, by rw [satisfiesEquation_R2_iff]; decide⟩

/-- Active witness separating `M2` from `D2`: `x₀ * x₁ ≈ x₀ + x₁` holds in `M2` and fails in
`D2`. -/
theorem m2_satisfies_mul_eq_add_and_not_d2 :
    SatisfiesEquation M2 (mulTerm (.var 0) (.var 1) : addIdempSemiring.Term (Fin 2))
      (addTerm (.var 0) (.var 1)) ∧
    ¬ SatisfiesEquation D2 (mulTerm (.var 0) (.var 1) : addIdempSemiring.Term (Fin 2))
      (addTerm (.var 0) (.var 1)) :=
  ⟨by rw [satisfiesEquation_M2_iff]; decide,
   by rw [satisfiesEquation_D2_iff_forall_vars]; decide⟩

/-- Active witness separating `T2` from `N2`: `x₀ * x₀ + x₀ ≈ x₀ * x₀` holds in `T2` and fails
in `N2`. -/
theorem t2_satisfies_absorb_sq_and_not_n2 :
    SatisfiesEquation T2
      (addTerm (mulTerm (.var 0) (.var 0)) (.var 0) : addIdempSemiring.Term (Fin 1))
      (mulTerm (.var 0) (.var 0)) ∧
    ¬ SatisfiesEquation N2
      (addTerm (mulTerm (.var 0) (.var 0)) (.var 0) : addIdempSemiring.Term (Fin 1))
      (mulTerm (.var 0) (.var 0)) :=
  ⟨by rw [satisfiesEquation_T2_iff]; simp,
   by rw [satisfiesEquation_N2_iff]; decide⟩

end Witnesses
end AddIdempSemiring
