module

public import PaperLib.Combinatorics.MenonDifferenceSet.IiamsModels
public import PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups
public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Classification of Finite Groups of Order $4p^2$ ($p \ge 5$ Prime)

This module classifies every finite group $G$ of order $4p^2$ ($p \ge 5$ prime) into the 16
canonical isomorphism classes $G_1, \dots, G_{16}$: the six presented families `IiamsG4`,
`IiamsG11`, `IiamsG13`, `IiamsG14`, `IiamsG15`, `IiamsG16` and the ten concrete models `IiamsG1`,
`IiamsG2`, `IiamsG3`, `IiamsG5`, `IiamsG6`, `IiamsG7`, `IiamsG8`, `IiamsG9`, `IiamsG10`,
`IiamsG12`. All proofs use standard Lean axioms.

## Main declarations

- `PresentedGroup.IiamsG1`, `PresentedGroup.IiamsG2`, `PresentedGroup.IiamsG3`,
  `PresentedGroup.IiamsG5`, `PresentedGroup.IiamsG6`, `PresentedGroup.IiamsG7`,
  `PresentedGroup.IiamsG8`, `PresentedGroup.IiamsG9`, `PresentedGroup.IiamsG10`,
  `PresentedGroup.IiamsG12`, together with `natCard_iiamsG1`, `natCard_iiamsG2`,
  `natCard_iiamsG6`, `natCard_iiamsG10`.
- `PresentedGroup.classify_group_four_mul_prime_sq`: classification of finite groups of order
  $4p^2$ ($p \ge 5$ prime) into $G_1, \dots, G_{16}$.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PresentedGroup

open PaperLib.GroupTheory PaperLib.Combinatorics.MenonDifferenceSet

universe u

/-! ### Explicit concrete models for the ten remaining classes -/

/-- Abelian group $G_1(p) = \mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
abbrev IiamsG1 (p : ℕ) : Type := Multiplicative (ZMod (p ^ 2) × ZMod 4)

/-- Abelian group $G_2(p) = \mathbb{Z}/p^2\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^2$. -/
abbrev IiamsG2 (p : ℕ) : Type := Multiplicative (ZMod (p ^ 2) × (ZMod 2 × ZMod 2))

/-- Semidirect product $G_3(p) = (\mathbb{Z}/p^2\mathbb{Z}) \rtimes_{-1} \mathbb{Z}/4\mathbb{Z}$. -/
abbrev IiamsG3 (p : ℕ) : Type :=
  Multiplicative (ZMod (p ^ 2)) ⋊[zmodFourAction (AddEquiv.neg (ZMod (p ^ 2))) (fun a ↦ by simp)]
    Multiplicative (ZMod 4)

/-- Generalized dihedral group $G_5(p) = \mathrm{Dih}(C_{p^2} \times C_2)$. -/
abbrev IiamsG5 (p : ℕ) : Type := GeneralizedDihedral (Multiplicative (ZMod (p ^ 2) × ZMod 2))

/-- Abelian group $G_6(p) = (\mathbb{Z}/p\mathbb{Z})^2 \times (\mathbb{Z}/2\mathbb{Z})^2$. -/
abbrev IiamsG6 (p : ℕ) : Type := Multiplicative ((ZMod p × ZMod p) × (ZMod 2 × ZMod 2))

/-- Direct product $G_7(p) = \mathrm{Dih}(C_p) \times (C_p \times C_2)$. -/
abbrev IiamsG7 (p : ℕ) : Type :=
  GeneralizedDihedral (Multiplicative (ZMod p)) × Multiplicative (ZMod p × ZMod 2)

/-- Generalized dihedral group $G_8(p) = \mathrm{Dih}(C_p^2 \times C_2)$. -/
abbrev IiamsG8 (p : ℕ) : Type :=
  GeneralizedDihedral (Multiplicative ((ZMod p × ZMod p) × ZMod 2))

/-- Direct product $G_9(p) = \mathrm{Dih}(C_p) \times \mathrm{Dih}(C_p)$. -/
abbrev IiamsG9 (p : ℕ) : Type :=
  GeneralizedDihedral (Multiplicative (ZMod p)) × GeneralizedDihedral (Multiplicative (ZMod p))

/-- Abelian group $G_{10}(p) = (\mathbb{Z}/p\mathbb{Z})^2 \times \mathbb{Z}/4\mathbb{Z}$. -/
abbrev IiamsG10 (p : ℕ) : Type := Multiplicative ((ZMod p × ZMod p) × ZMod 4)

/-- Semidirect product $G_{12}(p) = C_p^2 \rtimes_{-1} C_4$. -/
abbrev IiamsG12 (p : ℕ) : Type :=
  Multiplicative (ZMod p × ZMod p)
    ⋊[zmodFourAction (AddEquiv.neg (ZMod p × ZMod p)) (fun a ↦ by simp)]
    Multiplicative (ZMod 4)

/-- Exact order `4 * p ^ 2` of `IiamsG1 p`. -/
@[scoped simp] theorem natCard_iiamsG1 (p : ℕ) : Nat.card (IiamsG1 p) = 4 * p ^ 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_comm]

/-- Exact order `4 * p ^ 2` of `IiamsG2 p`. -/
@[scoped simp] theorem natCard_iiamsG2 (p : ℕ) : Nat.card (IiamsG2 p) = 4 * p ^ 2 := by
  simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; ring

/-- Exact order `4 * p ^ 2` of `IiamsG6 p`. -/
@[scoped simp] theorem natCard_iiamsG6 (p : ℕ) : Nat.card (IiamsG6 p) = 4 * p ^ 2 := by
  simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; ring

/-- Exact order `4 * p ^ 2` of `IiamsG10 p`. -/
@[scoped simp] theorem natCard_iiamsG10 (p : ℕ) : Nat.card (IiamsG10 p) = 4 * p ^ 2 := by
  simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; ring

/-! ### Internal abbreviations, semidirect transport, and concrete model equivalences -/

section SemidirectTransport
open Multiplicative (ofAdd toAdd)

private abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

private abbrev C4 : Type := Multiplicative (ZMod 4)

private abbrev Plane (p : ℕ) : Type := ZMod p × ZMod p

private abbrev MPlane (p : ℕ) : Type := Multiplicative (ZMod p × ZMod p)

private abbrev MCyc (p : ℕ) : Type := Multiplicative (ZMod (p ^ 2))

private lemma bij_of_inj_card {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) : Function.Bijective f := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma ofAdd_one_one_zmod2 :
    (ofAdd ((1 : ZMod 2), (1 : ZMod 2)) : V4) = ofAdd (1, 0) * ofAdd (0, 1) := by
  rw [← ofAdd_add]; rfl

private lemma v4_hom_eval {N : Type*} [Group N] (φ : V4 →* MulAut N) (b c : ZMod 2) (x : N) :
    φ (ofAdd (b, c)) x = (if b = 0 then (1 : MulAut N) else φ (ofAdd (1, 0)))
      ((if c = 0 then (1 : MulAut N) else φ (ofAdd (0, 1))) x) := by
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl
  · exact congrFun (congrArg DFunLike.coe (map_one φ)) x
  · simp
  · simp
  · rw [ofAdd_one_one_zmod2, map_mul]; simp

private def sdpCongr {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    {φ₁ : H₁ →* MulAut N₁} {φ₂ : H₂ →* MulAut N₂} (eN : N₁ ≃* N₂) (eH : H₁ ≃* H₂)
    (hc : ∀ h n, eN (φ₁ h n) = φ₂ (eH h) (eN n)) : N₁ ⋊[φ₁] H₁ ≃* N₂ ⋊[φ₂] H₂ where
  toFun x := ⟨eN x.left, eH x.right⟩
  invFun y := ⟨eN.symm y.left, eH.symm y.right⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' _ _ := SemidirectProduct.ext (by simp only [SemidirectProduct.mul_left, map_mul, hc])
    (by simp only [SemidirectProduct.mul_right, map_mul])

private def conjAction {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (φ : H₁ →* MulAut N₁) (eN : N₁ ≃* N₂) (eH : H₁ ≃* H₂) : H₂ →* MulAut N₂ where
  toFun h := (eN.symm.trans (φ (eH.symm h))).trans eN
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

private lemma conjAction_apply {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (φ : H₁ →* MulAut N₁) (eN : N₁ ≃* N₂) (eH : H₁ ≃* H₂) (h : H₂) (n : N₂) :
    conjAction φ eN eH h n = eN (φ (eH.symm h) (eN.symm n)) := rfl

private def sdpTransport {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (φ : H₁ →* MulAut N₁) (eN : N₁ ≃* N₂) (eH : H₁ ≃* H₂) :
    N₁ ⋊[φ] H₁ ≃* N₂ ⋊[conjAction φ eN eH] H₂ :=
  sdpCongr eN eH (fun _ _ ↦ by simp [conjAction_apply])

private def sdpTrivialEquiv {A B : Type*} [AddGroup A] [AddGroup B]
    {φ : Multiplicative B →* MulAut (Multiplicative A)} (hφ : ∀ b a, φ b a = a) :
    Multiplicative A ⋊[φ] Multiplicative B ≃* Multiplicative (A × B) where
  toFun x := ofAdd (toAdd x.left, toAdd x.right)
  invFun y := ⟨ofAdd (toAdd y).1, ofAdd (toAdd y).2⟩
  left_inv x := by ext <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hφ, toAdd_mul]; rfl

private def sdpNegEquivDih {A : Type*} [AddCommGroup A] (φ : V4 →* MulAut (Multiplicative A))
    (h10 : φ (ofAdd (1, 0)) = 1) (h01 : φ (ofAdd (0, 1)) = MulEquiv.inv (Multiplicative A)) :
    Multiplicative A ⋊[φ] V4 ≃* GeneralizedDihedral (Multiplicative (A × ZMod 2)) where
  toFun x := ⟨ofAdd (toAdd x.left, (toAdd x.right).1), ofAdd (toAdd x.right).2⟩
  invFun y := ⟨ofAdd (toAdd y.left).1, ofAdd ((toAdd y.left).2, toAdd y.right)⟩
  left_inv x := by ext <;> rfl
  right_inv y := by ext <;> rfl
  map_mul' := fun ⟨_, rx⟩ ⟨_, _⟩ ↦ by
    rcases hx : toAdd rx with ⟨bx, cx⟩
    have hrx : rx = ofAdd (bx, cx) := by rw [← hx, ofAdd_toAdd]
    refine SemidirectProduct.ext (toAdd.injective ?_)
      (by simp only [SemidirectProduct.mul_right, toAdd_mul, Prod.snd_add, hrx]; rfl)
    simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, hrx, v4_hom_eval, h10, h01,
      GeneralizedDihedral.action_apply]
    rcases zmod2_cases bx with rfl | rfl <;> rcases zmod2_cases cx with rfl | rfl <;> simp

private def sdpG7Equiv (p : ℕ) (φ : V4 →* MulAut (MPlane p))
    (h10 : ∀ v, φ (ofAdd (1, 0)) (ofAdd v) = ofAdd v)
    (h01 : ∀ v, φ (ofAdd (0, 1)) (ofAdd v) = ofAdd (-v.1, v.2)) :
    MPlane p ⋊[φ] V4 ≃* IiamsG7 p where
  toFun x := (⟨ofAdd (toAdd x.left).1, ofAdd (toAdd x.right).2⟩,
    ofAdd ((toAdd x.left).2, (toAdd x.right).1))
  invFun y := ⟨ofAdd (toAdd y.1.left, (toAdd y.2).1), ofAdd ((toAdd y.2).2, toAdd y.1.right)⟩
  left_inv x := by ext <;> rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> rfl
  map_mul' := fun ⟨_, rx⟩ ⟨ay, _⟩ ↦ by
    obtain ⟨v, rfl⟩ := ofAdd.surjective ay; rcases hx : toAdd rx with ⟨bx, cx⟩
    have hrx : rx = ofAdd (bx, cx) := by rw [← hx, ofAdd_toAdd]
    refine Prod.ext (SemidirectProduct.ext (toAdd.injective ?_)
      (by simp only [SemidirectProduct.mul_right, toAdd_mul, Prod.snd_add, toAdd_ofAdd, hrx]; rfl))
      (toAdd.injective ?_) <;>
      (simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd,
        hrx, v4_hom_eval];
       rcases zmod2_cases bx with rfl | rfl <;> rcases zmod2_cases cx with rfl | rfl <;>
         simp [h10, h01])

private def sdpG9Equiv (p : ℕ) (φ : V4 →* MulAut (MPlane p))
    (h10 : ∀ v, φ (ofAdd (1, 0)) (ofAdd v) = ofAdd (-v.1, v.2))
    (h01 : ∀ v, φ (ofAdd (0, 1)) (ofAdd v) = ofAdd (v.1, -v.2)) :
    MPlane p ⋊[φ] V4 ≃* IiamsG9 p where
  toFun x := (⟨ofAdd (toAdd x.left).1, ofAdd (toAdd x.right).1⟩,
    ⟨ofAdd (toAdd x.left).2, ofAdd (toAdd x.right).2⟩)
  invFun y := ⟨ofAdd (toAdd y.1.left, toAdd y.2.left), ofAdd (toAdd y.1.right, toAdd y.2.right)⟩
  left_inv x := by ext <;> rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> rfl
  map_mul' := fun ⟨_, rx⟩ ⟨ay, _⟩ ↦ by
    obtain ⟨v, rfl⟩ := ofAdd.surjective ay; rcases hx : toAdd rx with ⟨bx, cx⟩
    have hrx : rx = ofAdd (bx, cx) := by rw [← hx, ofAdd_toAdd]
    refine Prod.ext
      (SemidirectProduct.ext (toAdd.injective ?_)
        (by simp only [SemidirectProduct.mul_right, toAdd_mul, Prod.fst_add, toAdd_ofAdd,
          hrx]; rfl))
      (SemidirectProduct.ext (toAdd.injective ?_)
        (by simp only [SemidirectProduct.mul_right, toAdd_mul, Prod.snd_add, toAdd_ofAdd,
          hrx]; rfl))
      <;> (simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, hrx, v4_hom_eval];
           rcases zmod2_cases bx with rfl | rfl <;> rcases zmod2_cases cx with rfl | rfl <;>
             simp [h10, h01])

private def zmodFourActionOfHom {A : Type*} [AddGroup A] (φ : C4 →* MulAut (Multiplicative A)) :
    Σ' (α : A ≃+ A) (hα : ∀ a, α (α (α (α a))) = a), φ = zmodFourAction α hα := by
  let β : A ≃+ A := AddEquiv.toMultiplicative.symm (φ (ofAdd 1)); let α : A ≃+ A := β.symm
  have hpow4 : (φ (ofAdd 1)) ^ 4 = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]; exact map_one φ
  have hα (a : A) : α (α (α (α a))) = a := by
    have h4 : ((φ (ofAdd 1)) ^ 4) (ofAdd (α (α (α (α a))))) = ofAdd (α (α (α (α a)))) := by
      rw [hpow4]; rfl
    have hstep (x : A) : φ (ofAdd 1) (ofAdd (α x)) = ofAdd x := by
      change AddEquiv.toMultiplicative β (ofAdd (β.symm x)) = _; simp
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, hstep] at h4
    exact (ofAdd.injective h4).symm
  refine ⟨α, hα, monoidHom_ext_zmod ?_⟩
  rw [zmodFourAction_ofAdd_one]
  change φ (ofAdd 1) = AddEquiv.toMultiplicative β.symm.symm; simp [β]

private def sdpC4Conj {A : Type*} [AddGroup A] (α₁ α₂ : A ≃+ A)
    (hα₁ : ∀ a, α₁ (α₁ (α₁ (α₁ a))) = a) (hα₂ : ∀ a, α₂ (α₂ (α₂ (α₂ a))) = a)
    (T : A ≃+ A) (hT : ∀ a, T (α₂ a) = α₁ (T a)) :
    Multiplicative A ⋊[zmodFourAction α₁ hα₁] C4 ≃*
      Multiplicative A ⋊[zmodFourAction α₂ hα₂] C4 := by
  have heq : conjAction (zmodFourAction α₁ hα₁) (AddEquiv.toMultiplicative T.symm)
      (MulEquiv.refl _) = zmodFourAction α₂ hα₂ := by
    refine monoidHom_ext_zmod (MulEquiv.ext fun x ↦ ?_)
    rw [conjAction_apply, MulEquiv.refl_symm, MulEquiv.refl_apply, zmodFourAction_ofAdd_one,
      zmodFourAction_ofAdd_one]
    apply toAdd.injective
    change T.symm (α₁.symm (T (toAdd x))) = α₂.symm (toAdd x)
    apply α₂.injective; apply T.injective; simp [hT]
  refine sdpCongr (AddEquiv.toMultiplicative T.symm) (MulEquiv.refl _) fun h n ↦ ?_
  have := DFunLike.congr_fun (DFunLike.congr_fun heq h) (AddEquiv.toMultiplicative T.symm n)
  simpa [conjAction_apply] using this

end SemidirectTransport

/-! ### Step 1: Sylow decomposition for groups of order $4p^2$ ($p \ge 5$) -/

section SylowStep

private lemma sylow_semidirect_four_mul_prime_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 4 * p ^ 2) :
    ∃ (P Q : Subgroup G), Nat.card P = p ^ 2 ∧ Nat.card Q = 4 ∧
      ∃ φ : Q →* MulAut P, Nonempty (G ≃* P ⋊[φ] Q) := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hGcard : Nat.card G = 4 * p ^ 2 := by rw [Nat.card_eq_fintype_card, hcard]
  let P : Sylow p G := default; let Q : Sylow 2 G := default
  have hp4 : ¬ p ∣ 4 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have h2p : ¬ 2 ∣ p := fun h ↦ by rcases (hp.dvd_iff_eq (by decide)).mp h with rfl; omega
  have hPcard : Nat.card P = p ^ 2 := by
    rw [P.card_eq_multiplicity, hGcard,
      Nat.factorization_mul (by decide) (pow_ne_zero 2 hp.ne_zero), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
      Nat.factorization_eq_zero_of_not_dvd hp4, zero_add]
  have hQcard : Nat.card Q = 4 := by
    rw [Q.card_eq_multiplicity, hGcard,
      Nat.factorization_mul (by decide) (pow_ne_zero 2 hp.ne_zero), add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ h2p (Nat.prime_two.dvd_of_dvd_pow h)),
      add_zero, show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_pow, smul_apply,
      smul_eq_mul, Nat.prime_two.factorization_self, mul_one]
  have hPidx : P.toSubgroup.index = 4 := by
    have hmul := Subgroup.index_mul_card P.toSubgroup
    rw [hPcard, hGcard] at hmul; exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) hmul
  have hsylow_one : Nat.card (Sylow p G) = 1 := by
    have hdvd : Nat.card (Sylow p G) ∣ 4 := by
      rw [← hPidx, P.card_eq_index_normalizer]
      exact Subgroup.index_dvd_of_le Subgroup.le_normalizer
    have hmod : Nat.card (Sylow p G) % p = 1 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using card_sylow_modEq_one p G
    have := Nat.pos_of_dvd_of_pos hdvd (by decide); have := Nat.le_of_dvd (by decide) hdvd
    interval_cases n : Nat.card (Sylow p G)
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at hmod; omega
    · exact absurd hdvd (by decide)
    · rw [Nat.mod_eq_of_lt (by omega : 4 < p)] at hmod; omega
  have _ : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hsylow_one).1
  have hPnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  let φ : Q.toSubgroup →* MulAut P.toSubgroup :=
    { toFun := fun q ↦
        ⟨⟨fun x ↦ ⟨(q : G) * x * (q : G)⁻¹, hPnorm.conj_mem _ x.property _⟩,
          fun x ↦ ⟨(q : G)⁻¹ * x * (q : G), by simpa using hPnorm.conj_mem _ x.property (q : G)⁻¹⟩,
          fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩,
          fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group)⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp [mul_assoc] }
  let ψ := SemidirectProduct.lift P.toSubgroup.subtype Q.toSubgroup.subtype (φ := φ) fun _ ↦ by
    ext; simp [φ, MulAut.conj_apply]
  have hcop : Nat.Coprime (p ^ 2) 4 :=
    ((hp.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 2) h; omega).pow_left 2).pow_right 2
  have hinj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun ⟨x, y⟩ hxy ↦ by
    have hmul : (x : G) * (y : G) = 1 := hxy
    have hx1 : (x : G) = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
      (by rw [← hPcard, Subgroup.orderOf_coe]; exact orderOf_dvd_natCard x)
      (by rw [eq_inv_of_mul_eq_one_left hmul, orderOf_inv, ← hQcard, Subgroup.orderOf_coe]
          exact orderOf_dvd_natCard y))
    exact SemidirectProduct.ext (by simpa using hx1)
      (by simpa using (by rw [hx1, one_mul] at hmul; exact hmul : (y : G) = 1))
  exact ⟨P.toSubgroup, Q.toSubgroup, hPcard, hQcard, φ,
    ⟨(MulEquiv.ofBijective ψ (bij_of_inj_card hinj (by
      rw [SemidirectProduct.card, hPcard, hQcard, hGcard, mul_comm]))).symm⟩⟩

end SylowStep

/-! ### Step 2: Classification of finite groups of order $q^2$ ($q$ prime) -/

section PrimeSqGroups

private lemma classify_prime_sq {q : ℕ} (hq : q.Prime) {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = q ^ 2) : Nonempty (H ≃* MCyc q) ∨ Nonempty (H ≃* MPlane q) := by
  let _ : Fact q.Prime := ⟨hq⟩; let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have hcomm := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hH).is_comm.comm
  by_cases hex : ∃ x : H, orderOf x = q ^ 2
  · obtain ⟨x, hx⟩ := hex
    let f := zmodPowHom (q ^ 2) x (by rw [← hx, pow_orderOf_eq_one])
    have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun a ha ↦ by
      have hord := orderOf_dvd_of_pow_eq_one ha; rw [hx] at hord
      exact Multiplicative.toAdd.injective
        ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hord (ZMod.val_lt _)))
    exact Or.inl ⟨(MulEquiv.ofBijective f (bij_of_inj_card hinj
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hH]))).symm⟩
  · push Not at hex
    have hexp (x : H) : x ^ q = 1 := by
      obtain ⟨i, hi, hord⟩ := (Nat.dvd_prime_pow hq).mp (hH ▸ orderOf_dvd_natCard x)
      have hi1 : i ≤ 1 := by have : i ≠ 2 := fun h ↦ hex x (hord.trans (by rw [h])); omega
      interval_cases i
      · rw [pow_zero] at hord; rw [orderOf_eq_one_iff.mp hord, one_pow]
      · rw [pow_one] at hord; rw [← hord, pow_orderOf_eq_one]
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hH]; exact one_lt_pow₀ hq.one_lt (by decide))
    obtain ⟨x, hx1⟩ := exists_ne (1 : H)
    have hordx : orderOf x = q := orderOf_eq_prime (hexp x) hx1
    let S : Subgroup H := Subgroup.zpowers x
    have hy_ex : ∃ y : H, y ∉ S := by
      by_contra h; push Not at h
      have htop : S = ⊤ := eq_top_iff.mpr fun z _ ↦ h z
      have hcardS : Nat.card S = Nat.card H := by
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
      rw [Nat.card_zpowers, hordx, hH] at hcardS; have := hq.one_lt; nlinarith
    obtain ⟨y, hyS⟩ := hy_ex
    let f := zmodProdPowHom q q x y (hexp x) (hexp y) (hcomm x y)
    have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun v hv ↦ by
      have hmul : x ^ (Multiplicative.toAdd v).1.val * y ^ (Multiplicative.toAdd v).2.val = 1 := hv
      have hb0 : (Multiplicative.toAdd v).2 = 0 := by
        by_contra hbne
        have hyb : y ^ (Multiplicative.toAdd v).2.val ∈ S := by
          rw [eq_inv_of_mul_eq_one_right hmul]
          exact S.inv_mem (S.pow_mem (Subgroup.mem_zpowers x) _)
        let c : ZMod q := (Multiplicative.toAdd v).2⁻¹
        have hbc : ((Multiplicative.toAdd v).2.val * c.val : ℕ) % q = 1 := by
          have h2 := congrArg ZMod.val (show (((Multiplicative.toAdd v).2.val * c.val : ℕ) :
            ZMod q) = 1 by push_cast; simp [c, mul_inv_cancel₀ hbne])
          rwa [ZMod.val_natCast, (ZMod.val_eq_one hq.one_lt 1).mpr rfl] at h2
        have hy1 : y = (y ^ (Multiplicative.toAdd v).2.val) ^ c.val := by
          rw [← pow_mul]
          conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd v).2.val * c.val) q]
          rw [pow_add, pow_mul, hexp y, one_pow, mul_one, hbc, pow_one]
        exact hyS (hy1 ▸ S.pow_mem hyb c.val)
      have ha0 : (Multiplicative.toAdd v).1 = 0 := by
        rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hmul
        have hord := orderOf_dvd_of_pow_eq_one hmul; rw [hordx] at hord
        exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hord (ZMod.val_lt _))
      exact Multiplicative.toAdd.injective (Prod.ext ha0 hb0)
    exact Or.inr ⟨(MulEquiv.ofBijective f (bij_of_inj_card hinj
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, ← sq, hH]))).symm⟩

end PrimeSqGroups

/-! ### Step 3a: Actions on $\mathbb{Z}/p^2\mathbb{Z}$ (classes $G_1$–$G_5$) -/

section CyclicBase

private lemma mod_sq_add_one {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ^ 2 = -1) :
    (a.val ^ 2 + 1) % n = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast; rw [ZMod.natCast_zmod_val, ha, neg_add_cancel]

private lemma int_prime_sq_dvd_of_dvd_mul {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hdvd : (p : ℤ) ^ 2 ∣ u * v) (hndvd : ¬ (p : ℤ) ∣ v) : (p : ℤ) ^ 2 ∣ u := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨m, rfl⟩ :=
    (hpZ.dvd_or_dvd (dvd_trans (dvd_pow_self _ (by decide)) hdvd)).resolve_right hndvd
  obtain ⟨t, ht⟩ := hdvd
  have hpmv : (p : ℤ) ∣ m * v := ⟨t, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
    (by rw [← mul_assoc, ht]; ring)⟩
  obtain ⟨r, rfl⟩ := (hpZ.dvd_or_dvd hpmv).resolve_right hndvd
  exact ⟨r, by ring⟩

private lemma zmod_sq_eq_pm_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x : ZMod (p ^ 2))
    (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let k : ℤ := x.val
  have hdvd : (p : ℤ) ^ 2 ∣ (k - 1) * (k + 1) := by
    have h0 : ((p ^ 2 : ℕ) : ℤ) ∣ (k - 1) * (k + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [k]; rw [ZMod.natCast_zmod_val]
      rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring, hx, sub_self]
    simpa using h0
  have hnotboth : ¬ ((p : ℤ) ∣ k - 1 ∧ (p : ℤ) ∣ k + 1) := by
    rintro ⟨h1, h2⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) (Int.ofNat_dvd.mp (by simpa using dvd_sub h2 h1))
    have := hp.two_le; omega
  by_cases h1 : (p : ℤ) ∣ k - 1
  · have hz : ((k - 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using int_prime_sq_dvd_of_dvd_mul hp hdvd (fun h ↦ hnotboth ⟨h1, h⟩)
    push_cast [k] at hz; rw [ZMod.natCast_zmod_val] at hz; exact Or.inl (sub_eq_zero.mp hz)
  · have hz : ((k + 1 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using int_prime_sq_dvd_of_dvd_mul hp (by rwa [mul_comm]) h1
    push_cast [k] at hz; rw [ZMod.natCast_zmod_val] at hz
    exact Or.inr (eq_neg_of_add_eq_zero_left hz)

private lemma addEquiv_zmod_apply {n : ℕ} [NeZero n] (α : ZMod n ≃+ ZMod n) (x : ZMod n) :
    α x = α 1 * x := by
  calc α x = α (x.val • (1 : ZMod n)) := by rw [nsmul_one, ZMod.natCast_zmod_val]
    _ = (x.val : ZMod n) * α 1 := by rw [map_nsmul, nsmul_eq_mul]
    _ = α 1 * x := by rw [ZMod.natCast_zmod_val, mul_comm]

private lemma classify_cyclic_c4 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : C4 →* MulAut (MCyc p)) :
    Nonempty (MCyc p ⋊[φ] C4 ≃* IiamsG1 p) ∨ Nonempty (MCyc p ⋊[φ] C4 ≃* IiamsG3 p) ∨
      ∃ f : ℕ, (f ^ 2 + 1) % (p ^ 2) = 0 ∧ Nonempty (MCyc p ⋊[φ] C4 ≃* IiamsG4 p f) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨α, hα, rfl⟩ := zmodFourActionOfHom φ
  let a : ZMod (p ^ 2) := α 1
  have hα_mul : ∀ x, α x = a * x := addEquiv_zmod_apply α
  have ha4 : a ^ 4 = 1 := by
    have h1 := hα 1; simp only [hα_mul] at h1; simpa [pow_succ, mul_assoc] using h1
  rcases zmod_sq_eq_pm_one hp hp2 (a ^ 2) (by rw [← pow_mul]; exact ha4) with hsq1 | hsqm1
  · rcases zmod_sq_eq_pm_one hp hp2 a hsq1 with ha1 | ham1
    · left; refine ⟨sdpTrivialEquiv fun _ _ ↦ ?_⟩
      have hαid : α = AddEquiv.refl _ := by ext x; simp [hα_mul, ha1]
      have htriv : zmodFourAction α hα = 1 :=
        monoidHom_ext_zmod (by rw [zmodFourAction_ofAdd_one, hαid]; ext; rfl)
      rw [htriv]; rfl
    · right; left
      have hαneg : α = AddEquiv.neg (ZMod (p ^ 2)) := by ext x; simp [hα_mul, ham1]
      subst hαneg; exact ⟨MulEquiv.refl _⟩
  · right; right; have hf := mod_sq_add_one hsqm1
    exact ⟨a.val, hf, ⟨(sdpC4Conj α (iiamsG4Aut p a.val hf) hα
      (iiamsG4Aut_iter_four p a.val hf) (AddEquiv.refl _)
      fun _ ↦ by simp [hα_mul, iiamsG4Aut_apply]).trans (iiamsG4MulEquiv hp hf).symm⟩⟩

private def mkKleinAut (f g : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (hl : ∀ v, g (f v) = v := by decide) (hr : ∀ v, f (g v) = v := by decide)
    (hadd : ∀ u v, f (u + v) = f u + f v := by decide) : V4 ≃* V4 :=
  AddEquiv.toMultiplicative ⟨⟨f, g, hl, hr⟩, hadd⟩

private def kleinSwap := mkKleinAut (fun v ↦ (v.2, v.1)) (fun v ↦ (v.2, v.1))

private def kleinShear := mkKleinAut (fun v ↦ (v.1, v.1 + v.2)) (fun v ↦ (v.1, v.1 + v.2))

private def kleinMix := mkKleinAut (fun v ↦ (v.1 + v.2, v.1)) (fun v ↦ (v.2, v.1 + v.2))

private def kleinMix2 := mkKleinAut (fun v ↦ (v.2, v.1 + v.2)) (fun v ↦ (v.1 + v.2, v.1))

private lemma classify_cyclic_v4 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : V4 →* MulAut (MCyc p)) :
    Nonempty (MCyc p ⋊[φ] V4 ≃* IiamsG2 p) ∨ Nonempty (MCyc p ⋊[φ] V4 ≃* IiamsG5 p) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hinv_or_id (u : V4) : φ u = 1 ∨ φ u = MulEquiv.inv (MCyc p) := by
    let α : ZMod (p ^ 2) ≃+ ZMod (p ^ 2) := AddEquiv.toMultiplicative.symm (φ u)
    have hu2 : u ^ 2 = 1 := by
      rcases hu : Multiplicative.toAdd u with ⟨a, b⟩; rw [← ofAdd_toAdd u, hu, ← ofAdd_nsmul]
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
    have ha2 : (α 1) ^ 2 = 1 := by
      have h := DFunLike.congr_fun (by rw [← map_pow, hu2, map_one] : (φ u) ^ 2 = 1)
        (Multiplicative.ofAdd 1)
      have h1 : α (α 1) = 1 := by simpa [pow_two, α] using congrArg Multiplicative.toAdd h
      rw [addEquiv_zmod_apply α, addEquiv_zmod_apply α] at h1; simpa [sq] using h1
    rcases zmod_sq_eq_pm_one hp hp2 (α 1) ha2 with h1 | hm1
    · left; exact MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective
        (by have hx := addEquiv_zmod_apply α (Multiplicative.toAdd x); rwa [h1, one_mul] at hx)
    · right; exact MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective
        (by have hx := addEquiv_zmod_apply α (Multiplicative.toAdd x); rwa [hm1, neg_one_mul] at hx)
  rcases hinv_or_id (Multiplicative.ofAdd (1, 0)) with h10 | h10 <;>
    rcases hinv_or_id (Multiplicative.ofAdd (0, 1)) with h01 | h01
  · left; refine ⟨sdpTrivialEquiv fun b x ↦ ?_⟩
    rcases hb : Multiplicative.toAdd b with ⟨a, c⟩
    rw [← ofAdd_toAdd b, hb, v4_hom_eval, h10, h01]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;> simp
  · right; exact ⟨sdpNegEquivDih φ h10 h01⟩
  · right; exact ⟨(sdpTransport φ (MulEquiv.refl _) kleinSwap).trans (sdpNegEquivDih _
      (by ext; rw [conjAction_apply]; exact DFunLike.congr_fun h01 _)
      (by ext; rw [conjAction_apply]; exact DFunLike.congr_fun h10 _))⟩
  · right; exact ⟨(sdpTransport φ (MulEquiv.refl _) kleinShear).trans (sdpNegEquivDih _
      (by ext x; rw [conjAction_apply]
          change φ (Multiplicative.ofAdd (1, 1)) x = x
          rw [ofAdd_one_one_zmod2, map_mul, h10, h01]; simp)
      (by ext; rw [conjAction_apply]; exact DFunLike.congr_fun h01 _))⟩

end CyclicBase

/-! ### Step 3b: Elementary linear algebra on $(\mathbb{Z}/p\mathbb{Z})^2$ -/

section PlaneLinearAlgebra

private lemma addEquiv_zmodProd_smul {p : ℕ} (hp : p.Prime) (T : Plane p ≃+ Plane p) (c : ZMod p)
    (v : Plane p) : T (c • v) = c • T v := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [show c • v = c.val • v by ext <;> simp, show c • T v = c.val • T v by ext <;> simp,
    map_nsmul]

private lemma zmodProd_smul_eq_zero {p : ℕ} (hp : p.Prime) {c : ZMod p} {v : Plane p}
    (h : c • v = 0) : c = 0 ∨ v = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hc : c = 0
  · exact Or.inl hc
  · exact Or.inr (Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hc)
      ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hc))

private noncomputable def basisAddEquiv {p : ℕ} (hp : p.Prime) (v₁ v₂ : Plane p)
    (hli : ∀ a b : ZMod p, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) : Plane p ≃+ Plane p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f : Plane p →+ Plane p :=
    { toFun := fun u ↦ u.1 • v₁ + u.2 • v₂, map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  exact AddEquiv.ofBijective f ((Finite.injective_iff_bijective).mp
    ((injective_iff_map_eq_zero f).mpr fun ⟨a, b⟩ hab ↦
      Prod.ext (hli a b hab).1 (hli a b hab).2))

private lemma basisAddEquiv_apply {p : ℕ} (hp : p.Prime) (v₁ v₂ : Plane p)
    (hli : ∀ a b : ZMod p, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) (u : Plane p) :
    basisAddEquiv hp v₁ v₂ hli u = u.1 • v₁ + u.2 • v₂ := rfl

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have := hp.two_le; omega

private lemma zmod_field_sq_eq_one {p : ℕ} (hp : p.Prime) (a : ZMod p) (ha : a ^ 2 = 1) :
    a = 1 ∨ a = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (mul_eq_zero.mp (by calc (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
    _ = 0 := by rw [ha, sub_self])).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

private lemma involution_trichotomy {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (S : Plane p ≃+ Plane p)
    (hS : ∀ v, S (S v) = v) :
    (∀ v, S v = v) ∨ (∀ v, S v = -v) ∨
      ∃ v₁ v₂ : Plane p,
        S v₁ = v₁ ∧ S v₂ = -v₂ ∧ (∀ a b : ZMod p, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) := by
  let _ : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp hp2
  by_cases hpos : ∀ v, S v = v
  · exact Or.inl hpos
  · by_cases hneg : ∀ v, S v = -v
    · exact Or.inr (Or.inl hneg)
    · right; right; push Not at hpos hneg
      obtain ⟨u, hu⟩ := hpos; obtain ⟨w, hw⟩ := hneg
      let v₁ := w + S w; let v₂ := u - S u
      have hv1 : S v₁ = v₁ := by simp [v₁, map_add, hS, add_comm]
      have hv2 : S v₂ = -v₂ := by simp [v₂, map_sub, hS, neg_sub]
      refine ⟨v₁, v₂, hv1, hv2, fun a b hab ↦ ?_⟩
      have hSab : a • v₁ - b • v₂ = 0 := by
        have h := congrArg S hab
        rwa [map_add, map_zero, addEquiv_zmodProd_smul hp S, addEquiv_zmodProd_smul hp S,
          hv1, hv2, smul_neg, ← sub_eq_add_neg] at h
      have hadd : (2 * a) • v₁ = 0 := by
        simpa [show (a • v₁ + b • v₂) + (a • v₁ - b • v₂) = (2 * a) • v₁ by
          rw [two_mul, add_smul]; abel] using congrArg₂ (· + ·) hab hSab
      have hsub : (2 * b) • v₂ = 0 := by
        simpa [show (a • v₁ + b • v₂) - (a • v₁ - b • v₂) = (2 * b) • v₂ by
          rw [two_mul, add_smul]; abel] using congrArg₂ (· - ·) hab hSab
      exact ⟨(mul_eq_zero.mp ((zmodProd_smul_eq_zero hp hadd).resolve_right
          fun h ↦ hw (eq_neg_of_add_eq_zero_right h))).resolve_left h2,
        (mul_eq_zero.mp ((zmodProd_smul_eq_zero hp hsub).resolve_right
          fun h ↦ hu (sub_eq_zero.mp h).symm)).resolve_left h2⟩

private lemma commuting_preserve_eigenspace {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (B A : Plane p ≃+ Plane p) (hcomm : ∀ v, B (A v) = A (B v)) {v₁ v₂ : Plane p}
    (hv1 : B v₁ = v₁) (hv2 : B v₂ = -v₂)
    (hli : ∀ a b : ZMod p, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) :
    (∃ a : ZMod p, A v₁ = a • v₁) ∧ (∃ d : ZMod p, A v₂ = d • v₂) := by
  let _ : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp hp2
  let T := basisAddEquiv hp v₁ v₂ hli
  have hBcomb (a b : ZMod p) : B (a • v₁ + b • v₂) = a • v₁ - b • v₂ := by
    rw [map_add, addEquiv_zmodProd_smul hp B, addEquiv_zmodProd_smul hp B,
      hv1, hv2, smul_neg, ← sub_eq_add_neg]
  constructor
  · obtain ⟨⟨a, b⟩, hab⟩ := T.surjective (A v₁); have hab' : a • v₁ + b • v₂ = A v₁ := hab
    have hzero : (0 : ZMod p) • v₁ + (2 * b) • v₂ = 0 := by
      have := sub_eq_zero.mpr (by rw [← hBcomb, hab', hcomm, hv1, ← hab'] :
        a • v₁ - b • v₂ = a • v₁ + b • v₂).symm
      rwa [show (a • v₁ + b • v₂) - (a • v₁ - b • v₂) = (0 : ZMod p) • v₁ + (2 * b) • v₂ by
        rw [zero_smul, zero_add, two_mul, add_smul]; abel] at this
    exact ⟨a, by
      rw [← hab', (mul_eq_zero.mp (hli 0 (2 * b) hzero).2).resolve_left h2, zero_smul, add_zero]⟩
  · obtain ⟨⟨c, d⟩, hcd⟩ := T.surjective (A v₂); have hcd' : c • v₁ + d • v₂ = A v₂ := hcd
    have hzero : (2 * c) • v₁ + (0 : ZMod p) • v₂ = 0 := by
      have : (c • v₁ - d • v₂) + (c • v₁ + d • v₂) = 0 := by
        rw [← hBcomb, hcd', hcomm, hv2, map_neg, ← hcd', neg_add_cancel]
      rwa [show (c • v₁ - d • v₂) + (c • v₁ + d • v₂) = (2 * c) • v₁ + (0 : ZMod p) • v₂ by
        rw [zero_smul, add_zero, two_mul, add_smul]; abel] at this
    exact ⟨d, by
      rw [← hcd', (mul_eq_zero.mp (hli (2 * c) 0 hzero).1).resolve_left h2, zero_smul, zero_add]⟩

private lemma exists_non_eigenvector {p : ℕ} (hp : p.Prime) (A : Plane p ≃+ Plane p)
    (hns : ¬ ∃ d : ZMod p, ∀ v, A v = d • v) : ∃ v : Plane p, ∀ c : ZMod p, A v ≠ c • v := by
  by_contra h; push Not at h
  obtain ⟨c₁, hc₁⟩ := h (1, 0); obtain ⟨c₂, hc₂⟩ := h (0, 1); obtain ⟨c₃, hc₃⟩ := h (1, 1)
  have hsum : c₃ • ((1 : ZMod p), (1 : ZMod p)) = c₁ • (1, 0) + c₂ • (0, 1) := by
    rw [← hc₃, show ((1 : ZMod p), (1 : ZMod p)) = (1, 0) + (0, 1) by ext <;> simp,
      map_add, hc₁, hc₂]
  have h1 : c₃ = c₁ := by simpa using congrArg Prod.fst hsum
  have h2 : c₃ = c₂ := by simpa using congrArg Prod.snd hsum
  refine hns ⟨c₃, fun ⟨x, y⟩ ↦ ?_⟩
  conv_lhs => rw [show (x, y) = x • ((1 : ZMod p), (0 : ZMod p)) + y • ((0 : ZMod p), (1 : ZMod p))
    by ext <;> simp]
  rw [map_add, addEquiv_zmodProd_smul hp A, addEquiv_zmodProd_smul hp A, hc₁, hc₂, ← h1, ← h2]
  ext <;> simp [mul_comm]

private lemma eigen_sq_eq {p : ℕ} (hp : p.Prime) {A : Plane p ≃+ Plane p} {v : Plane p}
    {c r : ZMod p} (hv : v ≠ 0) (hA : A v = c • v) (hAA : A (A v) = r • v) : c ^ 2 = r := by
  have h1 : A (A v) = c ^ 2 • v := by rw [hA, addEquiv_zmodProd_smul hp A, hA, smul_smul, sq]
  exact sub_eq_zero.mp ((zmodProd_smul_eq_zero hp
    (by rw [sub_smul, ← h1, ← hAA, sub_self])).resolve_right hv)

end PlaneLinearAlgebra

/-! ### Step 3c: Actions on $(\mathbb{Z}/p\mathbb{Z})^2$ by $V_4$ and $C_4$ -/

section ElementaryAbelianBase
open Multiplicative (ofAdd toAdd)

private abbrev V4Disj (p : ℕ) (ψ : V4 →* MulAut (MPlane p)) : Prop :=
  Nonempty (MPlane p ⋊[ψ] V4 ≃* IiamsG6 p) ∨ Nonempty (MPlane p ⋊[ψ] V4 ≃* IiamsG7 p) ∨
    Nonempty (MPlane p ⋊[ψ] V4 ≃* IiamsG8 p) ∨ Nonempty (MPlane p ⋊[ψ] V4 ≃* IiamsG9 p)

private lemma classify_plane_v4_diag_base {p : ℕ} (ψ : V4 →* MulAut (MPlane p)) (a₂ b₂ : ZMod p)
    (ha₂ : a₂ = 1 ∨ a₂ = -1) (hb₂ : b₂ = 1 ∨ b₂ = -1)
    (h10 : ∀ u, ψ (ofAdd (1, 0)) (ofAdd u) = ofAdd u)
    (h01 : ∀ u, ψ (ofAdd (0, 1)) (ofAdd u) = ofAdd (a₂ * u.1, b₂ * u.2)) : V4Disj p ψ := by
  rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
  · left; refine ⟨sdpTrivialEquiv fun r x ↦ ?_⟩
    obtain ⟨v, rfl⟩ := ofAdd.surjective x
    rcases hr : toAdd r with ⟨c, d⟩; rw [← ofAdd_toAdd r, hr, v4_hom_eval]
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> simp [h10, h01]
  · right; left; let cp : Plane p ≃+ Plane p := AddEquiv.prodComm
    exact ⟨(sdpTransport ψ (AddEquiv.toMultiplicative cp) (MulEquiv.refl _)).trans (sdpG7Equiv p _
      (fun _ ↦ by rw [conjAction_apply]; simp [cp, h10])
      (fun _ ↦ by rw [conjAction_apply]; simp [cp, h01]))⟩
  · right; left; exact ⟨sdpG7Equiv p ψ h10 (fun _ ↦ by simp [h01])⟩
  · right; right; left
    exact ⟨sdpNegEquivDih ψ (MulEquiv.ext fun _ ↦ h10 _) (MulEquiv.ext fun x ↦ by
      obtain ⟨v, rfl⟩ := ofAdd.surjective x; rw [h01]; simp; rfl)⟩

private lemma classify_plane_v4_diag {p : ℕ} (ψ : V4 →* MulAut (MPlane p)) (a₁ b₁ a₂ b₂ : ZMod p)
    (ha₁ : a₁ = 1 ∨ a₁ = -1) (hb₁ : b₁ = 1 ∨ b₁ = -1)
    (ha₂ : a₂ = 1 ∨ a₂ = -1) (hb₂ : b₂ = 1 ∨ b₂ = -1)
    (h10 : ∀ u, ψ (ofAdd (1, 0)) (ofAdd u) = ofAdd (a₁ * u.1, b₁ * u.2))
    (h01 : ∀ u, ψ (ofAdd (0, 1)) (ofAdd u) = ofAdd (a₂ * u.1, b₂ * u.2)) : V4Disj p ψ := by
  have hviaH (eH : V4 ≃* V4) (c d : ZMod p) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
      (h1 : ∀ u, ψ (eH.symm (ofAdd (1, 0))) (ofAdd u) = ofAdd u)
      (h2 : ∀ u, ψ (eH.symm (ofAdd (0, 1))) (ofAdd u) = ofAdd (c * u.1, d * u.2)) :
      V4Disj p ψ := by
    let χ := conjAction ψ (MulEquiv.refl _) eH
    have lift {X : Type} [Group X] (h : Nonempty (MPlane p ⋊[χ] V4 ≃* X)) :
        Nonempty (MPlane p ⋊[ψ] V4 ≃* X) :=
      h.elim fun e ↦ ⟨(sdpTransport ψ (MulEquiv.refl _) eH).trans e⟩
    rcases classify_plane_v4_diag_base χ c d hc hd (fun u ↦ by rw [conjAction_apply]; exact h1 u)
      (fun u ↦ by rw [conjAction_apply]; exact h2 u) with h | h | h | h <;>
      simp only [V4Disj, lift h, true_or, or_true]
  have h9 (eN : Plane p ≃+ Plane p) (eH : V4 ≃* V4)
      (h1 : ∀ u, eN (toAdd (ψ (eH.symm (ofAdd (1, 0))) (ofAdd (eN.symm u)))) = (-u.1, u.2))
      (h2 : ∀ u, eN (toAdd (ψ (eH.symm (ofAdd (0, 1))) (ofAdd (eN.symm u)))) = (u.1, -u.2)) :
      V4Disj p ψ :=
    Or.inr <| Or.inr <| Or.inr ⟨(sdpTransport ψ (AddEquiv.toMultiplicative eN) eH).trans
      (sdpG9Equiv p _ (fun u ↦ by rw [conjAction_apply]; exact congrArg ofAdd (h1 u))
        (fun u ↦ by rw [conjAction_apply]; exact congrArg ofAdd (h2 u)))⟩
  let cp : Plane p ≃+ Plane p := AddEquiv.prodComm; let idP : Plane p ≃+ Plane p := AddEquiv.refl _
  have h11 (u : Plane p) : ψ (ofAdd (1, 1)) (ofAdd u) = ofAdd (a₁ * (a₂ * u.1), b₁ * (b₂ * u.2)) :=
    by rw [ofAdd_one_one_zmod2, map_mul, MulAut.mul_apply, h01, h10]
  have hswap (h : a₂ = 1 ∧ b₂ = 1) : V4Disj p ψ := hviaH kleinSwap a₁ b₁ ha₁ hb₁
    (fun _ ↦ by change ψ (ofAdd (0, 1)) _ = _; simp [h01, h.1, h.2]) h10
  have hshear (h : a₁ = a₂ ∧ b₁ = b₂) : V4Disj p ψ := hviaH kleinShear a₂ b₂ ha₂ hb₂
    (fun _ ↦ by change ψ (ofAdd (1, 1)) _ = _
                rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> simp [h11, h.1,
                  h.2]) h01
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · exact classify_plane_v4_diag_base ψ a₂ b₂ ha₂ hb₂ (fun _ ↦ by simp [h10]) h01
  · rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
    · exact hswap ⟨rfl, rfl⟩
    · exact hshear ⟨rfl, rfl⟩
    · exact h9 cp (MulEquiv.refl _) (fun _ ↦ by simp [cp, h10]) (fun _ ↦ by simp [cp, h01])
    · exact h9 idP kleinMix2 (fun _ ↦ by simp [idP, kleinMix2, mkKleinAut, h11])
        (fun _ ↦ by simp [idP, kleinMix2, mkKleinAut, h10])
  · rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
    · exact hswap ⟨rfl, rfl⟩
    · exact h9 idP (MulEquiv.refl _) (fun _ ↦ by simp [idP, h10]) (fun _ ↦ by simp [idP, h01])
    · exact hshear ⟨rfl, rfl⟩
    · exact h9 cp kleinMix2 (fun _ ↦ by simp [cp, kleinMix2, mkKleinAut, h11])
        (fun _ ↦ by simp [cp, kleinMix2, mkKleinAut, h10])
  · rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
    · exact hswap ⟨rfl, rfl⟩
    · exact h9 cp kleinMix (fun _ ↦ by simp [cp, kleinMix, mkKleinAut, h01])
        (fun _ ↦ by simp [cp, kleinMix, mkKleinAut, h11])
    · exact h9 idP kleinMix (fun _ ↦ by simp [idP, kleinMix, mkKleinAut, h01])
        (fun _ ↦ by simp [idP, kleinMix, mkKleinAut, h11])
    · exact hshear ⟨rfl, rfl⟩

private lemma classify_plane_v4 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : V4 →* MulAut (MPlane p)) : V4Disj p φ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let S₁ : Plane p ≃+ Plane p := AddEquiv.toMultiplicative.symm (φ (ofAdd (1, 0)))
  let S₂ : Plane p ≃+ Plane p := AddEquiv.toMultiplicative.symm (φ (ofAdd (0, 1)))
  have hinv (u : V4) (hu : u ^ 2 = 1) (v : Plane p) :
      (AddEquiv.toMultiplicative.symm (φ u)) ((AddEquiv.toMultiplicative.symm (φ u)) v) = v := by
    simpa [pow_two] using congrArg toAdd
      (DFunLike.congr_fun (by rw [← map_pow, hu, map_one] : (φ u) ^ 2 = 1) (ofAdd v))
  have hS₁_inv := hinv (ofAdd (1, 0)) (by rw [← ofAdd_nsmul]; decide)
  have hS₂_inv := hinv (ofAdd (0, 1)) (by rw [← ofAdd_nsmul]; decide)
  have hcomm (v : Plane p) : S₁ (S₂ v) = S₂ (S₁ v) := by
    simpa [S₁, S₂] using congrArg toAdd (DFunLike.congr_fun
      (by rw [← map_mul, mul_comm, map_mul] :
        φ (ofAdd (1, 0)) * φ (ofAdd (0, 1)) = φ (ofAdd (0, 1)) * φ (ofAdd (1, 0))) (ofAdd v))
  have hvia (T : Plane p ≃+ Plane p) (a₁ b₁ a₂ b₂ : ZMod p) (ha₁ : a₁ = 1 ∨ a₁ = -1)
      (hb₁ : b₁ = 1 ∨ b₁ = -1) (ha₂ : a₂ = 1 ∨ a₂ = -1) (hb₂ : b₂ = 1 ∨ b₂ = -1)
      (hT₁ : ∀ u, S₁ (T u) = T (a₁ * u.1, b₁ * u.2))
      (hT₂ : ∀ u, S₂ (T u) = T (a₂ * u.1, b₂ * u.2)) : V4Disj p φ := by
    let ψ := conjAction φ (AddEquiv.toMultiplicative T.symm) (MulEquiv.refl _)
    have lift {X : Type} [Group X] (h : Nonempty (MPlane p ⋊[ψ] V4 ≃* X)) :
        Nonempty (MPlane p ⋊[φ] V4 ≃* X) :=
      h.elim fun e ↦ ⟨(sdpTransport φ (AddEquiv.toMultiplicative T.symm) (MulEquiv.refl _)).trans e⟩
    rcases classify_plane_v4_diag ψ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
        (fun u ↦ by rw [conjAction_apply]; change ofAdd (T.symm (S₁ (T u))) = _
                    rw [hT₁, AddEquiv.symm_apply_apply])
        (fun u ↦ by rw [conjAction_apply]; change ofAdd (T.symm (S₂ (T u))) = _
                    rw [hT₂, AddEquiv.symm_apply_apply]) with h | h | h | h <;>
      simp only [V4Disj, lift h, true_or, or_true]
  have hscalar (s : ZMod p) (hs : s = 1 ∨ s = -1) (hS₁ : ∀ v, S₁ v = s • v) : V4Disj p φ := by
    rcases involution_trichotomy hp hp2 S₂ hS₂_inv with h2pos | h2neg | ⟨w₁, w₂, hw1, hw2, hwli⟩
    · exact hvia (AddEquiv.refl _) s s 1 1 hs hs (Or.inl rfl) (Or.inl rfl)
        (fun _ ↦ by simp [hS₁]; rfl) (fun _ ↦ by simp [h2pos])
    · exact hvia (AddEquiv.refl _) s s (-1) (-1) hs hs (Or.inr rfl) (Or.inr rfl)
        (fun _ ↦ by simp [hS₁]; rfl) (fun _ ↦ by simp [h2neg]; rfl)
    · exact hvia (basisAddEquiv hp w₁ w₂ hwli) s s 1 (-1) hs hs (Or.inl rfl) (Or.inr rfl)
        (fun _ ↦ by simp [basisAddEquiv_apply, hS₁, smul_add, smul_smul])
        (fun _ ↦ by simp [basisAddEquiv_apply, map_add, addEquiv_zmodProd_smul hp S₂, hw1, hw2])
  rcases involution_trichotomy hp hp2 S₁ hS₁_inv with h1pos | h1neg | ⟨v₁, v₂, hv1, hv2, hli⟩
  · exact hscalar 1 (Or.inl rfl) (fun _ ↦ by simp [h1pos])
  · exact hscalar (-1) (Or.inr rfl) (fun _ ↦ by simp [h1neg])
  · obtain ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ := commuting_preserve_eigenspace hp hp2 S₁ S₂ hcomm hv1 hv2 hli
    have hv1_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (hli 1 0 (by simp [h])).1
    have hv2_ne : v₂ ≠ 0 := fun h ↦ one_ne_zero (hli 0 1 (by simp [h])).2
    exact hvia (basisAddEquiv hp v₁ v₂ hli) 1 (-1) a d (Or.inl rfl) (Or.inr rfl)
      (zmod_field_sq_eq_one hp a (eigen_sq_eq hp hv1_ne ha (by simpa [S₂] using hS₂_inv v₁)))
      (zmod_field_sq_eq_one hp d (eigen_sq_eq hp hv2_ne hd (by simpa [S₂] using hS₂_inv v₂)))
      (fun _ ↦ by simp [basisAddEquiv_apply, map_add, addEquiv_zmodProd_smul hp S₁, hv1, hv2])
      (fun u ↦ by
        simp only [basisAddEquiv_apply, map_add, addEquiv_zmodProd_smul hp S₂, ha, hd, smul_smul]
        rw [mul_comm u.1 a, mul_comm u.2 d])

private lemma classify_plane_c4 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (φ : C4 →* MulAut (MPlane p)) :
    Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG10 p) ∨ Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG11 p) ∨
      Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG12 p) ∨ Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG13 p) ∨
      (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG14 p f)) ∨
      (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG15 p f)) ∨
      (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (MPlane p ⋊[φ] C4 ≃* IiamsG16 p f)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA, rfl⟩ := zmodFourActionOfHom φ
  let B : Plane p ≃+ Plane p := A.trans A
  rcases involution_trichotomy hp hp2 B hA with hBpos | hBneg | ⟨v₁, v₂, hv1, hv2, hli⟩
  · rcases involution_trichotomy hp hp2 A hBpos with hApos | hAneg | ⟨w₁, w₂, hw1, hw2, hwli⟩
    · left; refine ⟨sdpTrivialEquiv fun _ _ ↦ ?_⟩
      have hAid : A = AddEquiv.refl _ := AddEquiv.ext hApos
      have htriv : zmodFourAction A hA = 1 :=
        monoidHom_ext_zmod (by rw [zmodFourAction_ofAdd_one, hAid]; exact MulEquiv.ext fun _ ↦ rfl)
      rw [htriv]; rfl
    · right; right; left
      have hAeq : A = AddEquiv.neg (Plane p) := AddEquiv.ext hAneg; subst hAeq
      exact ⟨MulEquiv.refl _⟩
    · right; left
      exact ⟨(sdpC4Conj A (iiamsG11Aut p) hA (iiamsG11Aut_iter_four p)
        (basisAddEquiv hp w₁ w₂ hwli) fun _ ↦ by
          simp [basisAddEquiv_apply, map_add, addEquiv_zmodProd_smul hp A, hw1, hw2]).trans
        (iiamsG11MulEquiv hp).symm⟩
  · by_cases hsc : ∃ d : ZMod p, ∀ v, A v = d • v
    · obtain ⟨d, hd⟩ := hsc
      have hf := mod_sq_add_one
        (eigen_sq_eq hp (by simp) (hd (1, 0)) (by simpa [B] using hBneg (1, 0)))
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨d.val, hf,
        ⟨(sdpC4Conj A (iiamsG16Aut p d.val hf) hA (iiamsG16Aut_iter_four p d.val hf)
          (AddEquiv.refl _) fun v ↦ by ext <;> simp [hd, iiamsG16Aut_apply]).trans
          (iiamsG16MulEquiv hp hf).symm⟩⟩
    · obtain ⟨v₁, hv₁⟩ := exists_non_eigenvector hp A hsc
      let v₂ := -(A v₁); have hv1_ne : v₁ ≠ 0 := fun h ↦ hv₁ 0 (by simp [h])
      have hli (a b : ZMod p) (hab : a • v₁ + b • v₂ = 0) : a = 0 ∧ b = 0 := by
        have hb : b = 0 := by
          by_contra hbne
          have h1 : b • A v₁ = a • v₁ :=
            (sub_eq_zero.mp (by simpa [v₂, smul_neg, sub_eq_add_neg] using hab)).symm
          exact hv₁ (b⁻¹ * a) (by
            rw [← one_smul (ZMod p) (A v₁), ← inv_mul_cancel₀ hbne, mul_smul, h1, smul_smul])
        rw [hb, zero_smul, add_zero] at hab
        exact ⟨(zmodProd_smul_eq_zero hp hab).resolve_right hv1_ne, hb⟩
      have hAv2 : A v₂ = v₁ := by
        change A (-(A v₁)) = v₁; rw [map_neg]; change -(B v₁) = v₁; rw [hBneg, neg_neg]
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨(sdpC4Conj A (iiamsG13Aut p) hA
        (iiamsG13Aut_iter_four p) (basisAddEquiv hp v₁ v₂ hli) fun _ ↦ by
          simp only [basisAddEquiv_apply, iiamsG13Aut_apply, map_add, addEquiv_zmodProd_smul hp A,
            show A v₁ = -v₂ by simp [v₂], hAv2, neg_smul, smul_neg]; abel).trans
        (iiamsG13MulEquiv hp).symm⟩
  · obtain ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ :=
      commuting_preserve_eigenspace hp hp2 B A (fun _ ↦ rfl) hv1 hv2 hli
    have hv1_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (hli 1 0 (by simp [h])).1
    have hv2_ne : v₂ ≠ 0 := fun h ↦ one_ne_zero (hli 0 1 (by simp [h])).2
    have ha2 : a ^ 2 = 1 := eigen_sq_eq hp hv1_ne ha (by simpa [B] using hv1)
    have hf := mod_sq_add_one (eigen_sq_eq hp hv2_ne hd (by simpa [B] using hv2))
    rcases zmod_field_sq_eq_one hp a ha2 with rfl | rfl
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d.val, hf,
        ⟨(sdpC4Conj A (iiamsG14Aut p d.val hf) hA (iiamsG14Aut_iter_four p d.val hf)
          (basisAddEquiv hp v₁ v₂ hli) fun _ ↦ by
            simp only [basisAddEquiv_apply, iiamsG14Aut_apply, map_add,
              addEquiv_zmodProd_smul hp A, ha, hd, one_smul, ZMod.natCast_zmod_val, smul_smul]
            rw [mul_comm]).trans (iiamsG14MulEquiv hp hf).symm⟩⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d.val, hf,
        ⟨(sdpC4Conj A (iiamsG15Aut p d.val hf) hA (iiamsG15Aut_iter_four p d.val hf)
          (basisAddEquiv hp v₁ v₂ hli) fun _ ↦ by
            simp only [basisAddEquiv_apply, iiamsG15Aut_apply, map_add,
              addEquiv_zmodProd_smul hp A, ha, hd, neg_smul, smul_neg, ZMod.natCast_zmod_val,
              smul_smul]; rw [mul_one, mul_comm]).trans (iiamsG15MulEquiv hp hf).symm⟩⟩

end ElementaryAbelianBase

/-! ### Main classification theorem -/

/-- Classification of all finite groups of order $4p^2$ ($p \ge 5$ prime) into the 16 canonical
isomorphism classes $G_1, \dots, G_{16}$. -/
theorem classify_group_four_mul_prime_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {G : Type u} [Group G] [Fintype G] (hcard : Fintype.card G = 4 * p ^ 2) :
    Nonempty (G ≃* IiamsG1 p) ∨ Nonempty (G ≃* IiamsG2 p) ∨ Nonempty (G ≃* IiamsG3 p) ∨
    (∃ f : ℕ, (f ^ 2 + 1) % (p ^ 2) = 0 ∧ Nonempty (G ≃* IiamsG4 p f)) ∨
    Nonempty (G ≃* IiamsG5 p) ∨ Nonempty (G ≃* IiamsG6 p) ∨ Nonempty (G ≃* IiamsG7 p) ∨
    Nonempty (G ≃* IiamsG8 p) ∨ Nonempty (G ≃* IiamsG9 p) ∨ Nonempty (G ≃* IiamsG10 p) ∨
    Nonempty (G ≃* IiamsG11 p) ∨ Nonempty (G ≃* IiamsG12 p) ∨ Nonempty (G ≃* IiamsG13 p) ∨
    (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG14 p f)) ∨
    (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG15 p f)) ∨
    (∃ f : ℕ, (f ^ 2 + 1) % p = 0 ∧ Nonempty (G ≃* IiamsG16 p f)) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨P, Q, hPcard, hQcard, φ₀, ⟨e₀⟩⟩ := sylow_semidirect_four_mul_prime_sq hp hp5 hcard
  have lift {N H X : Type} [Group N] [Group H] [Group X] (eP : P ≃* N) (eQ : Q ≃* H)
      (h : Nonempty (N ⋊[conjAction φ₀ eP eQ] H ≃* X)) : Nonempty (G ≃* X) :=
    h.elim fun e ↦ ⟨(e₀.trans (sdpTransport φ₀ eP eQ)).trans e⟩
  have liftE {N H : Type} [Group N] [Group H] (eP : P ≃* N) (eQ : Q ≃* H)
      {X : ℕ → Type} [∀ f, Group (X f)] {Q' : ℕ → Prop}
      (h : ∃ f, Q' f ∧ Nonempty (N ⋊[conjAction φ₀ eP eQ] H ≃* X f)) :
      ∃ f, Q' f ∧ Nonempty (G ≃* X f) := h.elim fun f ⟨hf, e⟩ ↦ ⟨f, hf, lift eP eQ e⟩
  rcases classify_prime_sq hp hPcard with hP | hP <;>
    rcases classify_prime_sq Nat.prime_two (by simpa using hQcard) with hQ | hQ
  all_goals obtain ⟨eP⟩ := hP; obtain ⟨eQ⟩ := hQ
  · let eQ4 : Q ≃* C4 := eQ
    rcases classify_cyclic_c4 hp hp2 (conjAction φ₀ eP eQ4) with h | h | h <;>
      first | simp only [lift eP eQ4 h, true_or, or_true]
            | simp only [liftE eP eQ4 h, true_or, or_true]
  · rcases classify_cyclic_v4 hp hp2 (conjAction φ₀ eP eQ) with h | h <;>
      simp only [lift eP eQ h, true_or, or_true]
  · let eQ4 : Q ≃* C4 := eQ
    rcases classify_plane_c4 hp hp2 (conjAction φ₀ eP eQ4) with h | h | h | h | h | h | h <;>
      first | simp only [lift eP eQ4 h, true_or, or_true]
            | simp only [liftE eP eQ4 h, true_or, or_true]
  · rcases classify_plane_v4 hp hp2 (conjAction φ₀ eP eQ) with h | h | h | h <;>
      simp only [lift eP eQ h, true_or, or_true]

end PresentedGroup
