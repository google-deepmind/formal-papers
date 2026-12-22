module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Full Group C*-Algebras and Surjective Universality of $C^*(\mathbb{F})$

This module constructs the complex group $*$-algebra `GroupAlgebra Γ` ($\mathbb{C}[\Gamma]$) and
the full (universal) group C*-algebra `GroupCStarAlgebra Γ` ($C^*(\Gamma)$) of an arbitrary
group `Γ`, proves its universal property with respect to unitary representations in unital
C*-algebras, proves unconditional nontriviality of $C^*(\Gamma)$, establishes that any unital
$*$-homomorphism between unital C*-algebras with dense range is surjective, and deduces the
surjective universality of $C^*(\mathbb{F})$ for the countably generated free group
$\mathbb{F} = \mathrm{FreeGroup}(\mathbb{N})$.

## Main declarations

- `CStarAlgebra.GroupAlgebra`: the complex group $*$-algebra $\mathbb{C}[\Gamma]$ with
  involution $(\sum_g c_g g)^* = \sum_g \overline{c_g} g^{-1}$, $\ell^1$-norm `l1Norm`,
  unitary embedding `GroupAlgebra.ofGroup`, and universal property `GroupAlgebra.lift`
- `CStarAlgebra.IsCStarSeminorm`: predicate characterizing C*-seminorms on a complex $*$-algebra
- `CStarAlgebra.fullGroupCStarSeminorm`: maximal C*-seminorm on `GroupAlgebra Γ`
- `CStarAlgebra.fullGroupCStarKernel`: two-sided kernel ideal of `fullGroupCStarSeminorm`
- `CStarAlgebra.SeparatedGroupAlgebra`: separated quotient of `GroupAlgebra Γ` modulo the kernel
- `CStarAlgebra.GroupCStarAlgebra`: full group C*-algebra $C^*(\Gamma)$ with `CStarAlgebra`,
  unconditional `Nontrivial`, `ofGroup`, `ofGroupAlgebra`, `denseRange_ofGroupAlgebra`, `lift`,
  `hom_ext`, `map`, and `mapEquiv`
- `CStarAlgebra.surjective_of_denseRange_starAlgHom`: every unital $*$-algebra homomorphism
  between unital C*-algebras with dense range is surjective
- `CStarAlgebra.CountableFreeGroup`: countably generated free group $\mathrm{FreeGroup}(\mathbb{N})$
- `CStarAlgebra.GroupCStarAlgebra.instSeparableSpace`: separability of $C^*(\Gamma)$ for
  countable $\Gamma$
- `CStarAlgebra.exists_surjective_starAlgHom_from_countableFreeGroup`: surjective universality
  of $C^*(\mathbb{F})$ for separable unital C*-algebras
-/

@[expose] public noncomputable section

namespace CStarAlgebra

section GroupAlgebra

/-- The complex group $*$-algebra $\mathbb{C}[\Gamma]$ of a group `Γ`, defined as a type synonym
for `MonoidAlgebra ℂ Γ` to avoid orphan global `StarRing` instances on `MonoidAlgebra`. -/
def GroupAlgebra (Γ : Type*) : Type _ :=
  MonoidAlgebra ℂ Γ

namespace GroupAlgebra

variable {Γ : Type*}

/-- The coefficient of `g : Γ` in `f : GroupAlgebra Γ`. -/
def coeff (f : GroupAlgebra Γ) (g : Γ) : ℂ := MonoidAlgebra.coeff f g

/-- The finite support of `f : GroupAlgebra Γ`. -/
def support (f : GroupAlgebra Γ) : Finset Γ := (MonoidAlgebra.coeff f).support

/-- The monomial `c • g` in `GroupAlgebra Γ`. -/
def single (g : Γ) (c : ℂ) : GroupAlgebra Γ := MonoidAlgebra.single g c

@[ext]
lemma ext {f₁ f₂ : GroupAlgebra Γ} (h : ∀ g : Γ, f₁.coeff g = f₂.coeff g) : f₁ = f₂ :=
  MonoidAlgebra.ext (Finsupp.ext h)

@[simp] lemma coeff_single_self (g : Γ) (c : ℂ) : coeff (single g c) g = c := by
  classical
  change (MonoidAlgebra.single g c).coeff g = c
  simp [MonoidAlgebra.coeff_single]

lemma coeff_single_ne {g h : Γ} (hne : g ≠ h) (c : ℂ) : coeff (single g c) h = 0 := by
  classical
  change (MonoidAlgebra.single g c).coeff h = 0
  simp [MonoidAlgebra.coeff_single, hne]

/-- The $\ell^1$-norm on `GroupAlgebra Γ`, defined by $\sum_{g \in \mathrm{supp}(f)} \|f_g\|$. -/
def l1Norm (f : GroupAlgebra Γ) : ℝ :=
  ∑ g ∈ f.support, ‖f.coeff g‖

lemma l1Norm_nonneg (f : GroupAlgebra Γ) : 0 ≤ f.l1Norm :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

section Group

variable [Group Γ]

/-- Ring structure on `GroupAlgebra Γ` inherited from `MonoidAlgebra ℂ Γ`. -/
instance instRing : Ring (GroupAlgebra Γ) :=
  inferInstanceAs (Ring (MonoidAlgebra ℂ Γ))

/-- Complex algebra structure on `GroupAlgebra Γ`. -/
instance instAlgebra : Algebra ℂ (GroupAlgebra Γ) :=
  inferInstanceAs (Algebra ℂ (MonoidAlgebra ℂ Γ))

@[simp] lemma coeff_zero (g : Γ) : coeff (0 : GroupAlgebra Γ) g = 0 :=
  congrArg (fun u : Γ →₀ ℂ ↦ u g) MonoidAlgebra.coeff_zero

@[simp] lemma coeff_add (f₁ f₂ : GroupAlgebra Γ) (g : Γ) :
    coeff (f₁ + f₂) g = coeff f₁ g + coeff f₂ g :=
  congrArg (fun u : Γ →₀ ℂ ↦ u g) (MonoidAlgebra.coeff_add f₁ f₂)

@[simp] lemma coeff_smul (c : ℂ) (f : GroupAlgebra Γ) (g : Γ) : coeff (c • f) g = c * coeff f g :=
  congrArg (fun u : Γ →₀ ℂ ↦ u g) (MonoidAlgebra.coeff_smul c f)

@[simp] lemma single_zero (g : Γ) : single g 0 = 0 := MonoidAlgebra.single_zero g

lemma single_add (g : Γ) (c₁ c₂ : ℂ) : single g (c₁ + c₂) = single g c₁ + single g c₂ :=
  MonoidAlgebra.single_add g c₁ c₂

@[simp] lemma smul_single (c₁ c₂ : ℂ) (g : Γ) : c₁ • single g c₂ = single g (c₁ * c₂) :=
  MonoidAlgebra.smul_single c₁ g c₂

@[simp] lemma single_mul_single (g₁ g₂ : Γ) (c₁ c₂ : ℂ) :
    single g₁ c₁ * single g₂ c₂ = single (g₁ * g₂) (c₁ * c₂) :=
  MonoidAlgebra.single_mul_single g₁ g₂ c₁ c₂

lemma one_def : (1 : GroupAlgebra Γ) = single 1 1 := MonoidAlgebra.one_def

/-- Linear induction principle on `GroupAlgebra Γ`. -/
lemma induction_linear {P : GroupAlgebra Γ → Prop} (f : GroupAlgebra Γ)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (single_case : ∀ (g : Γ) (c : ℂ), P (single g c)) : P f :=
  MonoidAlgebra.induction_linear f zero add single_case

/-- The involution on `GroupAlgebra Γ`, sending $\sum_g c_g g$ to $\sum_g \overline{c_g} g^{-1}$. -/
instance instStar : Star (GroupAlgebra Γ) where
  star f := MonoidAlgebra.ofCoeff
    (Finsupp.equivMapDomain (Equiv.inv Γ) ((MonoidAlgebra.coeff f).mapRange star (star_zero ℂ)))

@[simp] lemma coeff_star (f : GroupAlgebra Γ) (g : Γ) : (star f).coeff g = star (f.coeff g⁻¹) := by
  change (Finsupp.equivMapDomain (Equiv.inv Γ)
    ((MonoidAlgebra.coeff f).mapRange star (star_zero ℂ))) g = _
  simp [Finsupp.equivMapDomain_apply, coeff]

@[simp]
lemma star_single (g : Γ) (c : ℂ) : star (single g c) = single g⁻¹ (star c) := by
  ext h
  rw [coeff_star]
  by_cases hgh : g = h⁻¹
  · subst hgh; simp
  · have hne : g⁻¹ ≠ h := fun h' ↦ hgh (by simp [← h'])
    rw [coeff_single_ne hgh, coeff_single_ne hne, star_zero]

/-- The complex group algebra `GroupAlgebra Γ` is a $*$-ring. -/
instance instStarRing : StarRing (GroupAlgebra Γ) where
  star_involutive f := by ext g; simp
  star_add f₁ f₂ := by ext g; simp
  star_mul f₁ f₂ := by
    have hzero : star (0 : GroupAlgebra Γ) = 0 := by ext g; simp
    have hadd : ∀ x y : GroupAlgebra Γ, star (x + y) = star x + star y := fun x y ↦ by ext g; simp
    induction f₁ using induction_linear with
    | zero => simp [hzero]
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, hadd, hadd, mul_add, hx₁, hx₂]
    | single_case g₁ c₁ =>
      induction f₂ using induction_linear with
      | zero => simp [hzero]
      | add y₁ y₂ hy₁ hy₂ => rw [mul_add, hadd, hadd, add_mul, hy₁, hy₂]
      | single_case g₂ c₂ => simp [single_mul_single, mul_inv_rev, mul_comm]

/-- The complex group algebra `GroupAlgebra Γ` is a complex $*$-module. -/
instance instStarModule : StarModule ℂ (GroupAlgebra Γ) where
  star_smul c f := by ext g; simp

@[simp]
lemma single_one_mem_unitary (g : Γ) : single g 1 ∈ unitary (GroupAlgebra Γ) := by
  rw [Unitary.mem_iff]; simp [one_def]

variable (Γ) in
/-- The canonical unitary representation embedding `Γ` into `unitary (GroupAlgebra Γ)`. -/
def ofGroup : Γ →* unitary (GroupAlgebra Γ) where
  toFun g := ⟨single g 1, single_one_mem_unitary g⟩
  map_one' := by ext; simp [one_def]
  map_mul' g h := by ext; simp [single_mul_single]

@[simp]
lemma coe_ofGroup (g : Γ) : (ofGroup Γ g : GroupAlgebra Γ) = single g 1 := rfl

/-- Every element `f : GroupAlgebra Γ` is the finite sum of `f.coeff g • single g 1` over its
support. -/
lemma eq_sum_support_smul_single_one (f : GroupAlgebra Γ) :
    f = ∑ g ∈ f.support, f.coeff g • single g 1 := by
  have h1 : f = ∑ g ∈ f.support, single g (f.coeff g) :=
    (MonoidAlgebra.sum_coeff_single f).symm
  conv_lhs => rw [h1]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [smul_single, mul_one]

end Group

section Lift

variable [Group Γ]

variable {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]

/-- Two unital $*$-algebra homomorphisms from `GroupAlgebra Γ` are equal if they agree on
`single g 1` for all `g : Γ`. -/
@[ext]
lemma hom_ext {φ ψ : GroupAlgebra Γ →⋆ₐ[ℂ] A}
    (h : ∀ g : Γ, φ (single g 1) = ψ (single g 1)) : φ = ψ := by
  ext x
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single_case g c => rw [← mul_one c, ← smul_single, map_smul, map_smul, h g]

variable [StarModule ℂ A]

/-- Universal property of `GroupAlgebra Γ`: unitary representations `Γ →* unitary A` correspond
bijectively to unital $*$-algebra homomorphisms `GroupAlgebra Γ →⋆ₐ[ℂ] A`. -/
def lift : (Γ →* unitary A) ≃ (GroupAlgebra Γ →⋆ₐ[ℂ] A) where
  toFun ρ :=
    let φ : GroupAlgebra Γ →ₐ[ℂ] A :=
      MonoidAlgebra.lift ℂ A Γ ((Submonoid.subtype (unitary A)).comp ρ)
    { φ with
      map_star' := fun f ↦ by
        induction f using induction_linear with
        | zero => simp
        | add x y hx hy =>
          change φ (star (x + y)) = star (φ (x + y))
          rw [star_add, map_add, map_add, star_add]
          exact congrArg₂ (· + ·) hx hy
        | single_case g c =>
          rw [star_single]
          change MonoidAlgebra.lift ℂ A Γ ((Submonoid.subtype (unitary A)).comp ρ)
              (MonoidAlgebra.single g⁻¹ (star c)) =
            star (MonoidAlgebra.lift ℂ A Γ ((Submonoid.subtype (unitary A)).comp ρ)
              (MonoidAlgebra.single g c))
          simp only [MonoidAlgebra.lift_single, MonoidHom.comp_apply, Submonoid.coe_subtype,
            map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_smul] }
  invFun φ := (Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom.comp (ofGroup Γ)
  left_inv ρ := by
    ext g
    change MonoidAlgebra.lift ℂ A Γ ((Submonoid.subtype (unitary A)).comp ρ)
      (MonoidAlgebra.single g 1) = ρ g
    simp
  right_inv φ := by
    ext g
    change MonoidAlgebra.lift ℂ A Γ
      ((Submonoid.subtype (unitary A)).comp
        ((Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom.comp (ofGroup Γ)))
      (MonoidAlgebra.single g 1) = φ (single g 1)
    simp [coe_ofGroup]

@[simp]
lemma lift_single (ρ : Γ →* unitary A) (g : Γ) (c : ℂ) :
    lift ρ (single g c) = c • (ρ g : A) := by
  change MonoidAlgebra.lift ℂ A Γ ((Submonoid.subtype (unitary A)).comp ρ)
    (MonoidAlgebra.single g c) = c • (ρ g : A)
  simp

lemma lift_ofGroup (ρ : Γ →* unitary A) (g : Γ) :
    lift ρ (ofGroup Γ g : GroupAlgebra Γ) = ρ g := by
  simp [coe_ofGroup]

@[simp]
lemma lift_symm_apply (φ : GroupAlgebra Γ →⋆ₐ[ℂ] A) (g : Γ) :
    (lift.symm φ g : A) = φ (single g 1) := rfl

end Lift

end GroupAlgebra

end GroupAlgebra


section CStarSeminorm

/-- A function `p : R → ℝ` on a complex $*$-algebra `R` is a C*-seminorm if it is a
submultiplicative algebra seminorm satisfying `p (star x) = p x` and `p (star x * x) = p x ^ 2`. -/
def IsCStarSeminorm {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] (p : R → ℝ) : Prop :=
  p 0 = 0 ∧ (∀ x, 0 ≤ p x) ∧ (∀ x y, p (x + y) ≤ p x + p y) ∧
    (∀ (c : ℂ) (x : R), p (c • x) = ‖c‖ * p x) ∧ (∀ x y, p (x * y) ≤ p x * p y) ∧
    (∀ x, p (star x) = p x) ∧ ∀ x, p (star x * x) = p x ^ 2

@[simp]
lemma isCStarSeminorm_iff {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {p : R → ℝ} :
    IsCStarSeminorm p ↔
      p 0 = 0 ∧ (∀ x, 0 ≤ p x) ∧ (∀ x y, p (x + y) ≤ p x + p y) ∧
        (∀ (c : ℂ) (x : R), p (c • x) = ‖c‖ * p x) ∧ (∀ x y, p (x * y) ≤ p x * p y) ∧
        (∀ x, p (star x) = p x) ∧ ∀ x, p (star x * x) = p x ^ 2 := Iff.rfl

namespace IsCStarSeminorm

variable {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {p : R → ℝ}

lemma map_zero (hp : IsCStarSeminorm p) : p 0 = 0 := hp.1

lemma nonneg (hp : IsCStarSeminorm p) (x : R) : 0 ≤ p x := hp.2.1 x

lemma add_le (hp : IsCStarSeminorm p) (x y : R) : p (x + y) ≤ p x + p y := hp.2.2.1 x y

lemma smul (hp : IsCStarSeminorm p) (c : ℂ) (x : R) : p (c • x) = ‖c‖ * p x := hp.2.2.2.1 c x

lemma mul_le (hp : IsCStarSeminorm p) (x y : R) : p (x * y) ≤ p x * p y := hp.2.2.2.2.1 x y

lemma map_star (hp : IsCStarSeminorm p) (x : R) : p (star x) = p x := hp.2.2.2.2.2.1 x

lemma star_mul_self (hp : IsCStarSeminorm p) (x : R) : p (star x * x) = p x ^ 2 :=
  hp.2.2.2.2.2.2 x

lemma neg (hp : IsCStarSeminorm p) (x : R) : p (-x) = p x := by
  rw [← neg_one_smul ℂ x, hp.smul, norm_neg, norm_one, one_mul]

lemma finset_sum_le {ι : Type*} (hp : IsCStarSeminorm p) (s : Finset ι) (f : ι → R) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hp.add_le _ _).trans (add_le_add_right ih _)

/-- The identically zero function is a C*-seminorm. -/
lemma zero : IsCStarSeminorm (fun _ : R ↦ (0 : ℝ)) :=
  ⟨rfl, fun _ ↦ le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ ↦ rfl, fun _ ↦ by simp⟩

/-- The norm on any unital C*-algebra is a C*-seminorm. -/
lemma norm {A : Type*} [CStarAlgebra A] : IsCStarSeminorm (Norm.norm : A → ℝ) :=
  ⟨norm_zero, norm_nonneg, norm_add_le, norm_smul, norm_mul_le, norm_star,
    fun x ↦ by rw [CStarRing.norm_star_mul_self, sq]⟩

/-- Pulling back a C*-seminorm along a unital $*$-algebra homomorphism yields a C*-seminorm. -/
lemma comp [Ring S] [StarRing S] [Algebra ℂ S] {q : S → ℝ} (hq : IsCStarSeminorm q)
    (φ : R →⋆ₐ[ℂ] S) : IsCStarSeminorm (fun x ↦ q (φ x)) := by
  refine ⟨by simp [hq.map_zero], fun x ↦ hq.nonneg (φ x), fun x y ↦ ?_, fun c x ↦ ?_,
    fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [map_add] using hq.add_le (φ x) (φ y)
  · simpa only [map_smul] using hq.smul c (φ x)
  · simpa only [map_mul] using hq.mul_le (φ x) (φ y)
  · simpa only [StarHomClass.map_star] using hq.map_star (φ x)
  · simpa only [map_mul, StarHomClass.map_star] using hq.star_mul_self (φ x)

/-- Pulling back the norm of a unital C*-algebra along a unital $*$-algebra homomorphism yields
a C*-seminorm. -/
lemma comp_norm {A : Type*} [CStarAlgebra A] (φ : R →⋆ₐ[ℂ] A) :
    IsCStarSeminorm (fun x ↦ ‖φ x‖) :=
  IsCStarSeminorm.norm.comp φ

/-- Non-tautology witness: the constant function `1` on `ℂ` is not a C*-seminorm. -/
lemma not_const_one : ¬ IsCStarSeminorm (fun _ : ℂ ↦ (1 : ℝ)) := by
  intro h; have h0 := h.map_zero; norm_num at h0

lemma map_one_le_one (hp : IsCStarSeminorm p) : p 1 ≤ 1 := by
  have h1 : p 1 ^ 2 = p 1 := by simpa using (hp.star_mul_self 1).symm
  nlinarith [hp.nonneg 1]

lemma le_one_of_mem_unitary (hp : IsCStarSeminorm p) {u : R} (hu : u ∈ unitary R) : p u ≤ 1 := by
  have hu1 : p u ^ 2 ≤ 1 := by
    rw [← hp.star_mul_self u, (Unitary.mem_iff.mp hu).1]
    exact hp.map_one_le_one
  nlinarith [hp.nonneg u]

/-- Every C*-seminorm on `GroupAlgebra Γ` is bounded above by the $\ell^1$-norm. -/
lemma le_l1Norm {Γ : Type*} [Group Γ] {p : GroupAlgebra Γ → ℝ} (hp : IsCStarSeminorm p)
    (f : GroupAlgebra Γ) : p f ≤ f.l1Norm := by
  conv_lhs => rw [GroupAlgebra.eq_sum_support_smul_single_one f]
  refine (hp.finset_sum_le _ _).trans ?_
  rw [GroupAlgebra.l1Norm]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [hp.smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (hp.le_one_of_mem_unitary (GroupAlgebra.single_one_mem_unitary g))

end IsCStarSeminorm

section FullSeminorm

variable {Γ : Type*} [Group Γ]

/-- The maximal (universal) C*-seminorm on `GroupAlgebra Γ`, defined as the supremum of all
C*-seminorms on `GroupAlgebra Γ`. -/
def fullGroupCStarSeminorm (f : GroupAlgebra Γ) : ℝ :=
  sSup { r : ℝ | ∃ p : GroupAlgebra Γ → ℝ, IsCStarSeminorm p ∧ r = p f }

private lemma nonempty_cstarSeminormSet (f : GroupAlgebra Γ) :
    { r : ℝ | ∃ p : GroupAlgebra Γ → ℝ, IsCStarSeminorm p ∧ r = p f }.Nonempty :=
  ⟨0, fun _ ↦ 0, IsCStarSeminorm.zero, rfl⟩

private lemma bddAbove_cstarSeminormSet (f : GroupAlgebra Γ) :
    BddAbove { r : ℝ | ∃ p : GroupAlgebra Γ → ℝ, IsCStarSeminorm p ∧ r = p f } :=
  ⟨f.l1Norm, fun _ ⟨_, hp, hr⟩ ↦ hr ▸ hp.le_l1Norm f⟩

/-- Any C*-seminorm on `GroupAlgebra Γ` is bounded above by `fullGroupCStarSeminorm`. -/
lemma IsCStarSeminorm.le_fullGroupCStarSeminorm {p : GroupAlgebra Γ → ℝ}
    (hp : IsCStarSeminorm p) (f : GroupAlgebra Γ) : p f ≤ fullGroupCStarSeminorm f :=
  le_csSup (bddAbove_cstarSeminormSet f) ⟨p, hp, rfl⟩

lemma fullGroupCStarSeminorm_le_iff (f : GroupAlgebra Γ) {M : ℝ} :
    fullGroupCStarSeminorm f ≤ M ↔ ∀ p : GroupAlgebra Γ → ℝ, IsCStarSeminorm p → p f ≤ M := by
  rw [fullGroupCStarSeminorm,
    csSup_le_iff (bddAbove_cstarSeminormSet f) (nonempty_cstarSeminormSet f)]
  exact ⟨fun h p hp ↦ h (p f) ⟨p, hp, rfl⟩, fun h r ⟨p, hp, hr⟩ ↦ hr ▸ h p hp⟩

lemma fullGroupCStarSeminorm_le_l1Norm (f : GroupAlgebra Γ) : fullGroupCStarSeminorm f ≤ f.l1Norm :=
  (fullGroupCStarSeminorm_le_iff f).mpr fun _ hp ↦ hp.le_l1Norm f

@[simp] lemma fullGroupCStarSeminorm_zero : fullGroupCStarSeminorm (0 : GroupAlgebra Γ) = 0 :=
  le_antisymm ((fullGroupCStarSeminorm_le_iff 0).mpr fun _ hp ↦ hp.map_zero.le)
    (IsCStarSeminorm.zero.le_fullGroupCStarSeminorm 0)

lemma fullGroupCStarSeminorm_nonneg (f : GroupAlgebra Γ) : 0 ≤ fullGroupCStarSeminorm f :=
  IsCStarSeminorm.zero.le_fullGroupCStarSeminorm f

lemma fullGroupCStarSeminorm_add_le (f₁ f₂ : GroupAlgebra Γ) :
    fullGroupCStarSeminorm (f₁ + f₂) ≤ fullGroupCStarSeminorm f₁ + fullGroupCStarSeminorm f₂ :=
  (fullGroupCStarSeminorm_le_iff _).mpr fun _ hp ↦ (hp.add_le f₁ f₂).trans
    (add_le_add (hp.le_fullGroupCStarSeminorm f₁) (hp.le_fullGroupCStarSeminorm f₂))

lemma fullGroupCStarSeminorm_smul (c : ℂ) (f : GroupAlgebra Γ) :
    fullGroupCStarSeminorm (c • f) = ‖c‖ * fullGroupCStarSeminorm f := by
  obtain (rfl | hc) := eq_or_ne c 0
  · simp
  apply le_antisymm
  · exact (fullGroupCStarSeminorm_le_iff _).mpr fun p hp ↦
      (hp.smul c f).le.trans (mul_le_mul_of_nonneg_left (hp.le_fullGroupCStarSeminorm f)
        (norm_nonneg c))
  · have hle : fullGroupCStarSeminorm f ≤ ‖c⁻¹‖ * fullGroupCStarSeminorm (c • f) := by
      refine (fullGroupCStarSeminorm_le_iff _).mpr fun p hp ↦ ?_
      have hsmul := hp.smul c⁻¹ (c • f)
      rw [inv_smul_smul₀ hc] at hsmul
      exact hsmul.le.trans (mul_le_mul_of_nonneg_left (hp.le_fullGroupCStarSeminorm _)
        (norm_nonneg _))
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * fullGroupCStarSeminorm f ≤ ‖c‖ * (‖c⁻¹‖ * fullGroupCStarSeminorm (c • f)) :=
        mul_le_mul_of_nonneg_left hle hpos.le
      _ = fullGroupCStarSeminorm (c • f) := by
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

lemma fullGroupCStarSeminorm_mul_le (f₁ f₂ : GroupAlgebra Γ) :
    fullGroupCStarSeminorm (f₁ * f₂) ≤ fullGroupCStarSeminorm f₁ * fullGroupCStarSeminorm f₂ :=
  (fullGroupCStarSeminorm_le_iff _).mpr fun _ hp ↦ (hp.mul_le f₁ f₂).trans
    (mul_le_mul (hp.le_fullGroupCStarSeminorm f₁) (hp.le_fullGroupCStarSeminorm f₂)
      (hp.nonneg f₂) (fullGroupCStarSeminorm_nonneg f₁))

@[simp] lemma fullGroupCStarSeminorm_star (f : GroupAlgebra Γ) :
    fullGroupCStarSeminorm (star f) = fullGroupCStarSeminorm f :=
  le_antisymm
    ((fullGroupCStarSeminorm_le_iff _).mpr fun _ hp ↦
      (hp.map_star f).le.trans (hp.le_fullGroupCStarSeminorm f))
    (by
      conv_lhs => rw [← star_star f]
      exact (fullGroupCStarSeminorm_le_iff _).mpr fun _ hp ↦
        (hp.map_star (star f)).le.trans (hp.le_fullGroupCStarSeminorm (star f)))

@[simp] lemma fullGroupCStarSeminorm_star_mul_self (f : GroupAlgebra Γ) :
    fullGroupCStarSeminorm (star f * f) = fullGroupCStarSeminorm f ^ 2 := by
  apply le_antisymm
  · exact (fullGroupCStarSeminorm_mul_le (star f) f).trans_eq
      (by rw [fullGroupCStarSeminorm_star, sq])
  · have hle : fullGroupCStarSeminorm f ≤ Real.sqrt (fullGroupCStarSeminorm (star f * f)) := by
      refine (fullGroupCStarSeminorm_le_iff _).mpr fun p hp ↦ ?_
      rw [← Real.sqrt_sq (hp.nonneg f), ← hp.star_mul_self f]
      exact Real.sqrt_le_sqrt (hp.le_fullGroupCStarSeminorm (star f * f))
    have hsq := mul_self_le_mul_self (fullGroupCStarSeminorm_nonneg f) hle
    rwa [← sq, Real.mul_self_sqrt (fullGroupCStarSeminorm_nonneg (star f * f))] at hsq

/-- `fullGroupCStarSeminorm` is itself a C*-seminorm on `GroupAlgebra Γ`. -/
lemma isCStarSeminorm_fullGroupCStarSeminorm :
    IsCStarSeminorm (fullGroupCStarSeminorm (Γ := Γ)) :=
  ⟨fullGroupCStarSeminorm_zero, fullGroupCStarSeminorm_nonneg, fullGroupCStarSeminorm_add_le,
    fullGroupCStarSeminorm_smul, fullGroupCStarSeminorm_mul_le, fullGroupCStarSeminorm_star,
    fullGroupCStarSeminorm_star_mul_self⟩

end FullSeminorm

end CStarSeminorm


section PreAndFullGroupCStar

/-- Type synonym for `GroupAlgebra Γ` equipped with the maximal C*-seminorm
`fullGroupCStarSeminorm`, prior to taking the separated Hausdorff completion
`GroupCStarAlgebra Γ`. -/
def PreGroupCStarAlgebra (Γ : Type*) : Type _ :=
  GroupAlgebra Γ

namespace PreGroupCStarAlgebra

variable {Γ : Type*} [Group Γ]

/-- Ring structure on `PreGroupCStarAlgebra Γ`. -/
instance instRing : Ring (PreGroupCStarAlgebra Γ) := inferInstanceAs (Ring (GroupAlgebra Γ))

/-- Complex algebra structure on `PreGroupCStarAlgebra Γ`. -/
instance instAlgebra : Algebra ℂ (PreGroupCStarAlgebra Γ) :=
  inferInstanceAs (Algebra ℂ (GroupAlgebra Γ))

/-- $*$-ring structure on `PreGroupCStarAlgebra Γ`. -/
instance instStarRing : StarRing (PreGroupCStarAlgebra Γ) :=
  inferInstanceAs (StarRing (GroupAlgebra Γ))

/-- Complex $*$-module structure on `PreGroupCStarAlgebra Γ`. -/
instance instStarModule : StarModule ℂ (PreGroupCStarAlgebra Γ) :=
  inferInstanceAs (StarModule ℂ (GroupAlgebra Γ))

/-- Seminormed additive group structure on `PreGroupCStarAlgebra Γ`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (PreGroupCStarAlgebra Γ) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fullGroupCStarSeminorm
      map_zero' := fullGroupCStarSeminorm_zero
      add_le' := fullGroupCStarSeminorm_add_le
      neg' := isCStarSeminorm_fullGroupCStarSeminorm.neg }

/-- Seminormed ring structure on `PreGroupCStarAlgebra Γ`. -/
instance instSeminormedRing : SeminormedRing (PreGroupCStarAlgebra Γ) where
  __ := instSeminormedAddCommGroup
  __ := instRing
  norm_mul_le := fullGroupCStarSeminorm_mul_le

/-- Normed complex vector space structure on `PreGroupCStarAlgebra Γ`. -/
instance instNormedSpace : NormedSpace ℂ (PreGroupCStarAlgebra Γ) where
  norm_smul_le c f := (fullGroupCStarSeminorm_smul c f).le

/-- Normed complex algebra structure on `PreGroupCStarAlgebra Γ`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (PreGroupCStarAlgebra Γ) where
  __ := instAlgebra
  __ := instNormedSpace

/-- Normed $*$-group structure on `PreGroupCStarAlgebra Γ`. -/
instance instNormedStarGroup : NormedStarGroup (PreGroupCStarAlgebra Γ) where
  norm_star_le f := (fullGroupCStarSeminorm_star f).le

/-- Identification of `GroupAlgebra Γ` with `PreGroupCStarAlgebra Γ` as a $*$-algebra. -/
def ofGroupAlgebra : GroupAlgebra Γ ≃⋆ₐ[ℂ] PreGroupCStarAlgebra Γ :=
  StarAlgEquiv.refl ℂ (GroupAlgebra Γ)

lemma norm_def (f : PreGroupCStarAlgebra Γ) : ‖f‖ = fullGroupCStarSeminorm f := rfl

@[simp] lemma norm_star_mul_self (f : PreGroupCStarAlgebra Γ) : ‖star f * f‖ = ‖f‖ * ‖f‖ := by
  rw [norm_def, norm_def, ← sq]; exact fullGroupCStarSeminorm_star_mul_self f

lemma norm_apply_le {A : Type*} [CStarAlgebra A] (φ : PreGroupCStarAlgebra Γ →⋆ₐ[ℂ] A)
    (f : PreGroupCStarAlgebra Γ) : ‖φ f‖ ≤ ‖f‖ :=
  (IsCStarSeminorm.comp_norm φ).le_fullGroupCStarSeminorm f

lemma continuous_starAlgHom {A : Type*} [CStarAlgebra A]
    (φ : PreGroupCStarAlgebra Γ →⋆ₐ[ℂ] A) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 (by simpa only [one_mul] using norm_apply_le φ)

end PreGroupCStarAlgebra

/-- The separated quotient of `GroupAlgebra Γ` modulo the kernel ideal of
`fullGroupCStarSeminorm`. -/
abbrev SeparatedGroupAlgebra (Γ : Type*) [Group Γ] : Type _ :=
  SeparationQuotient (PreGroupCStarAlgebra Γ)

/-- The full (universal) group C*-algebra $C^*(\Gamma)$ of a group `Γ`, constructed as the
separated Hausdorff completion of `PreGroupCStarAlgebra Γ`. -/
def GroupCStarAlgebra (Γ : Type*) [Group Γ] : Type _ :=
  UniformSpace.Completion (PreGroupCStarAlgebra Γ)

namespace GroupCStarAlgebra

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- Normed ring structure on `GroupCStarAlgebra Γ`. -/
instance instNormedRing : NormedRing (GroupCStarAlgebra Γ) :=
  inferInstanceAs (NormedRing (UniformSpace.Completion (PreGroupCStarAlgebra Γ)))

/-- Completeness of `GroupCStarAlgebra Γ`. -/
instance instCompleteSpace : CompleteSpace (GroupCStarAlgebra Γ) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (PreGroupCStarAlgebra Γ)))

/-- Complex algebra structure on `GroupCStarAlgebra Γ`. -/
instance instAlgebra : Algebra ℂ (GroupCStarAlgebra Γ) :=
  inferInstanceAs (Algebra ℂ (UniformSpace.Completion (PreGroupCStarAlgebra Γ)))

/-- Normed complex vector space structure on `GroupCStarAlgebra Γ`. -/
instance instNormedSpace : NormedSpace ℂ (GroupCStarAlgebra Γ) :=
  inferInstanceAs (NormedSpace ℂ (UniformSpace.Completion (PreGroupCStarAlgebra Γ)))

/-- Normed complex algebra structure on `GroupCStarAlgebra Γ`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (GroupCStarAlgebra Γ) where
  __ := instAlgebra
  __ := instNormedSpace

/-- Involution on `GroupCStarAlgebra Γ` extending `star` on `PreGroupCStarAlgebra Γ`. -/
instance instStar : Star (GroupCStarAlgebra Γ) where
  star := UniformSpace.Completion.map (star : PreGroupCStarAlgebra Γ → PreGroupCStarAlgebra Γ)

/-- Continuity of `star` on `GroupCStarAlgebra Γ`. -/
instance instContinuousStar : ContinuousStar (GroupCStarAlgebra Γ) where
  continuous_star := UniformSpace.Completion.continuous_map

/-- Canonical algebra homomorphism from `PreGroupCStarAlgebra Γ` into `GroupCStarAlgebra Γ`. -/
def coePre : PreGroupCStarAlgebra Γ →ₐ[ℂ] GroupCStarAlgebra Γ where
  __ := (UniformSpace.Completion.coeRingHom :
    PreGroupCStarAlgebra Γ →+* UniformSpace.Completion (PreGroupCStarAlgebra Γ))
  commutes' _ := rfl

lemma denseRange_coePre : DenseRange (coePre (Γ := Γ)) :=
  UniformSpace.Completion.denseRange_coe (α := PreGroupCStarAlgebra Γ)

lemma coePre_star (f : PreGroupCStarAlgebra Γ) : coePre (star f) = star (coePre f) :=
  (UniformSpace.Completion.map_coe star_isometry.uniformContinuous f).symm

lemma norm_coePre (f : PreGroupCStarAlgebra Γ) : ‖coePre f‖ = ‖f‖ :=
  UniformSpace.Completion.norm_coe f

/-- $*$-ring structure on `GroupCStarAlgebra Γ`. -/
instance instStarRing : StarRing (GroupCStarAlgebra Γ) where
  star_involutive x :=
    denseRange_coePre.induction_on x (isClosed_eq (by fun_prop) continuous_id) fun a ↦ by
      rw [← coePre_star, ← coePre_star, star_star]
  star_mul x y :=
    denseRange_coePre.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦
      denseRange_coePre.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by
        rw [← map_mul, ← coePre_star, star_mul, map_mul, coePre_star, coePre_star]
  star_add x y :=
    denseRange_coePre.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦
      denseRange_coePre.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by
        rw [← map_add, ← coePre_star, star_add, map_add, coePre_star, coePre_star]

/-- Complex $*$-module structure on `GroupCStarAlgebra Γ`. -/
instance instStarModule : StarModule ℂ (GroupCStarAlgebra Γ) where
  star_smul c x :=
    denseRange_coePre.induction_on x
      (isClosed_eq (continuous_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star))
      fun a ↦ by rw [← map_smul, ← coePre_star, star_smul, map_smul, coePre_star]

/-- C*-ring structure on `GroupCStarAlgebra Γ`. -/
instance instCStarRing : CStarRing (GroupCStarAlgebra Γ) where
  norm_mul_self_le x :=
    denseRange_coePre.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun a ↦ by
      rw [← coePre_star, ← map_mul, norm_coePre, norm_coePre,
        PreGroupCStarAlgebra.norm_star_mul_self]

/-- The full group C*-algebra `GroupCStarAlgebra Γ` is a unital C*-algebra. -/
instance instCStarAlgebra : CStarAlgebra (GroupCStarAlgebra Γ) where

variable (Γ) in
/-- The canonical unital $*$-algebra homomorphism from `GroupAlgebra Γ` into
`GroupCStarAlgebra Γ`. -/
def ofGroupAlgebra : GroupAlgebra Γ →⋆ₐ[ℂ] GroupCStarAlgebra Γ :=
  { (coePre (Γ := Γ)).comp PreGroupCStarAlgebra.ofGroupAlgebra.toStarAlgHom.toAlgHom with
    map_star' := fun f ↦ coePre_star (PreGroupCStarAlgebra.ofGroupAlgebra f) }

/-- The norm of `ofGroupAlgebra Γ f` in `GroupCStarAlgebra Γ` equals `fullGroupCStarSeminorm f`. -/
lemma norm_ofGroupAlgebra (f : GroupAlgebra Γ) :
    ‖ofGroupAlgebra Γ f‖ = fullGroupCStarSeminorm f :=
  norm_coePre (PreGroupCStarAlgebra.ofGroupAlgebra f)

/-- The range of `ofGroupAlgebra Γ` is dense in `GroupCStarAlgebra Γ`. -/
lemma denseRange_ofGroupAlgebra : DenseRange (ofGroupAlgebra Γ) :=
  denseRange_coePre

variable (Γ) in
/-- The canonical unitary representation `Γ →* unitary (GroupCStarAlgebra Γ)`. -/
def ofGroup : Γ →* unitary (GroupCStarAlgebra Γ) :=
  (Unitary.map (StarMonoidHom.ofClass (ofGroupAlgebra Γ))).toMonoidHom.comp
    (GroupAlgebra.ofGroup Γ)

lemma coe_ofGroup (g : Γ) :
    (ofGroup Γ g : GroupCStarAlgebra Γ) = ofGroupAlgebra Γ (GroupAlgebra.single g 1) := rfl

section UniversalProperty

variable {A : Type*} [CStarAlgebra A]

open scoped CStarAlgebra

/-- Two unital $*$-algebra homomorphisms from `GroupCStarAlgebra Γ` to a unital C*-algebra `A`
are equal if they agree on `ofGroupAlgebra Γ`. -/
lemma hom_ext_ofGroupAlgebra {φ ψ : GroupCStarAlgebra Γ →⋆ₐ[ℂ] A}
    (h : φ.comp (ofGroupAlgebra Γ) = ψ.comp (ofGroupAlgebra Γ)) : φ = ψ :=
  DFunLike.ext' <|
    DenseRange.equalizer denseRange_ofGroupAlgebra (by fun_prop) (by fun_prop)
      (congr_arg DFunLike.coe h)

/-- Two unital $*$-algebra homomorphisms from `GroupCStarAlgebra Γ` to a unital C*-algebra `A`
are equal if and only if they agree on `ofGroup Γ g` for all `g : Γ`. -/
@[ext]
lemma hom_ext {φ ψ : GroupCStarAlgebra Γ →⋆ₐ[ℂ] A}
    (h : ∀ g : Γ, φ (ofGroup Γ g) = ψ (ofGroup Γ g)) : φ = ψ := by
  apply hom_ext_ofGroupAlgebra
  ext g
  exact h g

/-- Extension of a unital $*$-algebra homomorphism `PreGroupCStarAlgebra Γ →⋆ₐ[ℂ] A` to
`GroupCStarAlgebra Γ →⋆ₐ[ℂ] A`. -/
def extensionStarAlgHom (φ : PreGroupCStarAlgebra Γ →⋆ₐ[ℂ] A) :
    GroupCStarAlgebra Γ →⋆ₐ[ℂ] A where
  __ := UniformSpace.Completion.extensionHom φ.toRingHom
    (PreGroupCStarAlgebra.continuous_starAlgHom φ)
  commutes' c := by
    change UniformSpace.Completion.extensionHom φ.toRingHom
      (PreGroupCStarAlgebra.continuous_starAlgHom φ)
      (algebraMap ℂ (PreGroupCStarAlgebra Γ) c) = algebraMap ℂ A c
    rw [UniformSpace.Completion.extensionHom_coe]
    exact φ.commutes c
  map_star' x := by
    let g : GroupCStarAlgebra Γ → A :=
      UniformSpace.Completion.extensionHom φ.toRingHom
        (PreGroupCStarAlgebra.continuous_starAlgHom φ)
    have hcont : Continuous g := UniformSpace.Completion.continuous_extension
    have hcoe (b : PreGroupCStarAlgebra Γ) : g (coePre b) = φ b :=
      UniformSpace.Completion.extensionHom_coe φ.toRingHom
        (PreGroupCStarAlgebra.continuous_starAlgHom φ) b
    refine denseRange_coePre.induction_on x
      (isClosed_eq (hcont.comp continuous_star) (continuous_star.comp hcont)) fun a ↦ ?_
    change g (star (coePre a)) = star (g (coePre a))
    rw [← coePre_star, hcoe, hcoe, map_star]

@[simp] lemma extensionStarAlgHom_coePre (φ : PreGroupCStarAlgebra Γ →⋆ₐ[ℂ] A)
    (a : PreGroupCStarAlgebra Γ) : extensionStarAlgHom φ (coePre a) = φ a :=
  UniformSpace.Completion.extensionHom_coe φ.toRingHom
    (PreGroupCStarAlgebra.continuous_starAlgHom φ) a

/-- Universal property of `GroupCStarAlgebra Γ`: unitary representations `Γ →* unitary A` in a
unital C*-algebra `A` correspond bijectively to unital $*$-algebra homomorphisms
`GroupCStarAlgebra Γ →⋆ₐ[ℂ] A`. -/
def lift : (Γ →* unitary A) ≃ (GroupCStarAlgebra Γ →⋆ₐ[ℂ] A) where
  toFun ρ := extensionStarAlgHom
    ((GroupAlgebra.lift ρ).comp PreGroupCStarAlgebra.ofGroupAlgebra.symm.toStarAlgHom)
  invFun π := (Unitary.map (StarMonoidHom.ofClass π)).toMonoidHom.comp (ofGroup Γ)
  left_inv ρ := by
    ext g
    change extensionStarAlgHom _ (coePre (PreGroupCStarAlgebra.ofGroupAlgebra
      (GroupAlgebra.single g 1))) = (ρ g : A)
    rw [extensionStarAlgHom_coePre]; simp
  right_inv π := by
    ext g
    change extensionStarAlgHom _ (coePre (PreGroupCStarAlgebra.ofGroupAlgebra
      (GroupAlgebra.single g 1))) = π (ofGroup Γ g)
    rw [extensionStarAlgHom_coePre]; simp [coe_ofGroup]

@[simp] lemma lift_ofGroup (ρ : Γ →* unitary A) (g : Γ) : lift ρ (ofGroup Γ g) = ρ g :=
  congr_arg Subtype.val (DFunLike.congr_fun (lift.symm_apply_apply ρ) g)

@[simp] lemma lift_ofGroupAlgebra (ρ : Γ →* unitary A) (f : GroupAlgebra Γ) :
    lift ρ (ofGroupAlgebra Γ f) = GroupAlgebra.lift ρ f :=
  extensionStarAlgHom_coePre _ (PreGroupCStarAlgebra.ofGroupAlgebra f)

@[simp] lemma lift_symm_apply (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] A) (g : Γ) :
    (lift.symm π g : A) = π (ofGroup Γ g) := rfl

end UniversalProperty

/-- Unconditional non-vacuity: the full group C*-algebra `GroupCStarAlgebra Γ` of every group `Γ`
is nontrivial, witnessed by the trivial unitary representation `Γ →* unitary ℂ`. -/
instance instNontrivial : Nontrivial (GroupCStarAlgebra Γ) := by
  refine nontrivial_of_ne (0 : GroupCStarAlgebra Γ) 1 fun h01 ↦ ?_
  have hmap := congrArg (lift (1 : Γ →* unitary ℂ)) h01
  simp only [map_zero, map_one] at hmap
  exact zero_ne_one hmap

/-- Functoriality of `GroupCStarAlgebra`: a group homomorphism `f : Γ →* Δ` induces a unital
$*$-algebra homomorphism `GroupCStarAlgebra Γ →⋆ₐ[ℂ] GroupCStarAlgebra Δ`. -/
def map (f : Γ →* Δ) : GroupCStarAlgebra Γ →⋆ₐ[ℂ] GroupCStarAlgebra Δ :=
  lift ((ofGroup Δ).comp f)

@[simp] lemma map_ofGroup (f : Γ →* Δ) (g : Γ) : map f (ofGroup Γ g) = ofGroup Δ (f g) := by
  simp [map]

@[simp] lemma map_id : map (MonoidHom.id Γ) = StarAlgHom.id ℂ (GroupCStarAlgebra Γ) := by
  ext g; simp

lemma map_comp {Ξ : Type*} [Group Ξ] (g : Δ →* Ξ) (f : Γ →* Δ) :
    map (g.comp f) = (map g).comp (map f) := by ext x; simp

/-- A group isomorphism `e : Γ ≃* Δ` induces a $*$-algebra isomorphism
`GroupCStarAlgebra Γ ≃⋆ₐ[ℂ] GroupCStarAlgebra Δ`. -/
def mapEquiv (e : Γ ≃* Δ) : GroupCStarAlgebra Γ ≃⋆ₐ[ℂ] GroupCStarAlgebra Δ :=
  StarAlgEquiv.ofStarAlgHom (map e.toMonoidHom) (map e.symm.toMonoidHom)
    (by ext g; simp) (by ext g; simp)

@[simp] lemma mapEquiv_apply (e : Γ ≃* Δ) (x : GroupCStarAlgebra Γ) :
    mapEquiv e x = map e.toMonoidHom x := rfl

@[simp] lemma mapEquiv_symm (e : Γ ≃* Δ) : (mapEquiv e).symm = mapEquiv e.symm := rfl

end GroupCStarAlgebra

variable (Γ : Type*) [Group Γ] in
/-- The two-sided kernel ideal of `fullGroupCStarSeminorm` in `GroupAlgebra Γ`, coinciding with
the kernel of `GroupCStarAlgebra.ofGroupAlgebra Γ`. -/
def fullGroupCStarKernel : TwoSidedIdeal (GroupAlgebra Γ) :=
  TwoSidedIdeal.ker (GroupCStarAlgebra.ofGroupAlgebra Γ)

@[simp]
lemma mem_fullGroupCStarKernel {Γ : Type*} [Group Γ] (f : GroupAlgebra Γ) :
    f ∈ fullGroupCStarKernel Γ ↔ fullGroupCStarSeminorm f = 0 := by
  rw [fullGroupCStarKernel, TwoSidedIdeal.mem_ker, ← norm_eq_zero,
    GroupCStarAlgebra.norm_ofGroupAlgebra]

end PreAndFullGroupCStar


section ClosedRangeAndSurjectiveUniversality

open TopologicalSpace

section SurjectiveOfDenseRange

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Every unital $*$-algebra homomorphism between unital C*-algebras with dense range is
surjective (equivalently, $*$-homomorphisms between unital C*-algebras have closed range). -/
theorem surjective_of_denseRange_starAlgHom (φ : A →⋆ₐ[ℂ] B) (hφ : DenseRange φ) :
    Function.Surjective φ :=
  StarAlgHom.surjective_of_denseRange hφ

end SurjectiveOfDenseRange

/-- The free group $\mathbb{F} = \mathrm{FreeGroup}(\mathbb{N})$ on countably many generators. -/
abbrev CountableFreeGroup : Type := FreeGroup ℕ

/-- When `Γ` is countable, `PreGroupCStarAlgebra Γ` is separable. -/
instance PreGroupCStarAlgebra.instSeparableSpace {Γ : Type*} [Group Γ] [Countable Γ] :
    SeparableSpace (PreGroupCStarAlgebra Γ) := by
  let combo (s : Finset Γ) (c : s → ℂ) : PreGroupCStarAlgebra Γ :=
    ∑ g ∈ s.attach, c g • ofGroupAlgebra (GroupAlgebra.single g.val 1)
  have huniv : (Set.univ : Set (PreGroupCStarAlgebra Γ)) = ⋃ s : Finset Γ, Set.range (combo s) :=
    (Set.eq_univ_of_forall fun f ↦ by
      rw [Set.mem_iUnion]
      refine ⟨(ofGroupAlgebra.symm f).support, fun g ↦ (ofGroupAlgebra.symm f).coeff g.val, ?_⟩
      simp only [combo, Finset.sum_attach (ofGroupAlgebra.symm f).support
        (fun g ↦ (ofGroupAlgebra.symm f).coeff g • ofGroupAlgebra (GroupAlgebra.single g 1))]
      exact (GroupAlgebra.eq_sum_support_smul_single_one (ofGroupAlgebra.symm f)).symm).symm
  rw [← isSeparable_univ_iff, huniv]
  exact IsSeparable.iUnion fun s ↦ isSeparable_range (by fun_prop)

/-- When `Γ` is a countable group, `GroupCStarAlgebra Γ` is separable. -/
instance GroupCStarAlgebra.instSeparableSpace {Γ : Type*} [Group Γ] [Countable Γ] :
    SeparableSpace (GroupCStarAlgebra Γ) :=
  UniformSpace.Completion.denseRange_coe.separableSpace
    (UniformSpace.Completion.continuous_coe (PreGroupCStarAlgebra Γ))

/-- The full group C*-algebra $C^*(\mathbb{F})$ of `CountableFreeGroup` is separable. -/
instance GroupCStarAlgebra.instSeparableSpaceCountableFreeGroup :
    SeparableSpace (GroupCStarAlgebra CountableFreeGroup) :=
  have : Countable CountableFreeGroup := inferInstanceAs (Countable (Quot _))
  instSeparableSpace

/-- **Surjective universality of $C^*(\mathbb{F})$**: for every separable unital C*-algebra `A`,
there exists a surjective unital $*$-algebra homomorphism
`GroupCStarAlgebra CountableFreeGroup →⋆ₐ[ℂ] A`. -/
theorem exists_surjective_starAlgHom_from_countableFreeGroup
    (A : Type*) [CStarAlgebra A] [SeparableSpace A] :
    ∃ π : GroupCStarAlgebra CountableFreeGroup →⋆ₐ[ℂ] A, Function.Surjective π := by
  have : SeparableSpace (unitary A) :=
    (IsSeparable.of_separableSpace (unitary A : Set A)).separableSpace
  let π : GroupCStarAlgebra CountableFreeGroup →⋆ₐ[ℂ] A :=
    GroupCStarAlgebra.lift (FreeGroup.lift (denseSeq (unitary A)))
  refine ⟨π, StarAlgHom.surjective_of_denseRange ?_⟩
  intro x
  obtain ⟨v, c, rfl, -⟩ := CStarAlgebra.exists_sum_four_unitary x
  have hunit : ∀ i : Fin 4, ∃ u : ℕ → GroupCStarAlgebra CountableFreeGroup,
      Filter.Tendsto (fun k ↦ π (u k)) Filter.atTop (nhds (v i : A)) := by
    intro i
    obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp
      (denseRange_denseSeq (unitary A) (v i))
    choose n hn using fun k ↦ (hseq.1 k)
    refine ⟨fun k ↦ GroupCStarAlgebra.ofGroup CountableFreeGroup (FreeGroup.of (n k)), ?_⟩
    refine ((continuous_subtypeVal.tendsto (v i)).comp hseq.2).congr fun k ↦ ?_
    simp [Function.comp_apply, ← hn k, π]
  choose u hu using hunit
  have hlim : Filter.Tendsto (fun k ↦ ∑ i : Fin 4, c i • π (u i k)) Filter.atTop
      (nhds (∑ i : Fin 4, c i • (v i : A))) := by
    simp only [Fin.sum_univ_four]
    exact ((((hu 0).const_smul (c 0)).add ((hu 1).const_smul (c 1))).add
      ((hu 2).const_smul (c 2))).add ((hu 3).const_smul (c 3))
  have hsum : Filter.Tendsto (fun k ↦ π (∑ i : Fin 4, c i • u i k)) Filter.atTop
      (nhds (∑ i : Fin 4, c i • (v i : A))) :=
    hlim.congr fun k ↦ by simp [map_sum, map_smul]
  exact mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun k ↦ ⟨_, rfl⟩)

end ClosedRangeAndSurjectiveUniversality

end CStarAlgebra
