module

public import PaperLib.Algebra.LeftBrace.YangBaxter
public import PaperLib.Algebra.Quandle.Basic

import Mathlib.Tactic.Abel

/-!
# Crossing Yang--Baxter Solutions, Rack and Quandle $2$-Cohomology, and Central Extensions

Yang--Baxter characterization of shelves, racks, and quandles via crossing braidings
$(x, y) \mapsto (x \triangleright y, x)$, rack and quandle $2$-cohomology with abelian group
coefficients, abelian central extensions $S \times_\phi A$, gauge equivalence modulo
$2$-coboundaries, and the explicit $R_4$ quandle $2$-cocycle witnessing
$H^2_{\mathrm{Q}}(R_4, \mathbb{Z}/2\mathbb{Z}) \ne 0$.

## Main declarations

- `YangBaxter.crossingBraiding`, `YangBaxter.isYBESolution_crossingBraiding_iff`,
  `YangBaxter.isNondegenerateYBESolution_crossingBraiding_iff`, `Shelf.braiding`,
  `Rack.braidingEquiv`, `Rack.isNondegenerateYBESolution_braiding`,
  `Shelf.isInvolutiveYBESolution_braiding_iff`, `Rack.braiding_diag_eq_iff`,
  `Quandle.braiding_diag`, `Quandle.not_isInvolutiveYBESolution_braiding_dihedral_three`: crossing
  braidings and Yang--Baxter characterizations.
- `Shelf.IsRackTwoCocycle`, `Shelf.IsQuandleTwoCocycle`, `Shelf.twoCoboundary`,
  `Shelf.twoCoboundaryAddHom`, `Shelf.IsTwoCoboundary`, `Shelf.rackTwoCocycleSubgroup`,
  `Shelf.quandleTwoCocycleSubgroup`, `Shelf.twoCoboundarySubgroup`, `Rack.RackH2`,
  `Rack.rackH2Class`, `Quandle.QuandleH2`, `Quandle.quandleH2Class`: $2$-cocycles, $2$-coboundaries,
  and second cohomology groups.
- `Shelf.CocycleExt`, `Shelf.CocycleExt.equivProd`, `Shelf.CocycleExt.act`,
  `Shelf.CocycleExt.invAct`, `Shelf.CocycleExt.self_distrib_iff_isRackTwoCocycle`,
  `Shelf.CocycleExt.fix_iff_diag_eq_zero`, `Shelf.CocycleExt.fstHom`,
  `Shelf.CocycleExt.gaugeEquiv`, `Shelf.CocycleExt.gaugeShelfEquiv`,
  `Shelf.CocycleExt.zeroEquivProdTrivial`, `Shelf.CocycleExt.gaugeEquiv_map_act_iff`,
  `Shelf.CocycleExt.exists_gaugeEquiv_zero_iff`: abelian central extensions and gauge equivalence.
- `Quandle.dihedralFourCocycle`, `Quandle.isQuandleTwoCocycle_dihedralFourCocycle`,
  `Quandle.not_isTwoCoboundary_dihedralFourCocycle`, `Quandle.instNontrivialQuandleH2DihedralFour`:
  non-coboundary $2$-cocycle on $R_4$ witnessing
  $H^2_{\mathrm{Q}}(R_4, \mathbb{Z}/2\mathbb{Z}) \ne 0$.

## References

* Valeriy Bardakov, Mahender Singh, *A Wells type exact sequence for non-degenerate unitary
  solutions of the Yang--Baxter equation*, arXiv:2102.12709 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Quandles

namespace YangBaxter

variable {X : Type*}

/-- For a binary operation $\mathrm{op} : X \to X \to X$, `YangBaxter.crossingBraiding op` is the
crossing map $c_{\mathrm{op}}(x, y) = (\mathrm{op}(x, y), x)$ on $X \times X$. -/
def crossingBraiding (op : X → X → X) (p : X × X) : X × X := (op p.1 p.2, p.1)

/-- Definitional equality for `YangBaxter.crossingBraiding`. -/
lemma crossingBraiding_def (op : X → X → X) (p : X × X) :
    crossingBraiding op p = (op p.1 p.2, p.1) := rfl

/-- Evaluation of `YangBaxter.crossingBraiding op` on `(x, y)`. -/
@[simp, grind =] lemma crossingBraiding_apply (op : X → X → X) (x y : X) :
    crossingBraiding op (x, y) = (op x y, x) := rfl

/-- The left component map $\lambda_x$ of `YangBaxter.crossingBraiding op` is `op x`. -/
@[simp, grind =] theorem ybeLeft_crossingBraiding (op : X → X → X) (x : X) :
    ybeLeft (crossingBraiding op) x = op x := by ext y; simp [ybeLeft_apply]

/-- The right component map $\rho_y$ of `YangBaxter.crossingBraiding op` is `id`. -/
@[simp, grind =] theorem ybeRight_crossingBraiding (op : X → X → X) (y : X) :
    ybeRight (crossingBraiding op) y = id := by ext x; simp [ybeRight_apply]

/-- The crossing map $(x, y) \mapsto (\mathrm{op}(x, y), x)$ is a set-theoretic solution of the
Yang--Baxter equation if and only if $\mathrm{op}$ is left self-distributive. -/
theorem isYBESolution_crossingBraiding_iff (op : X → X → X) :
    IsYBESolution (crossingBraiding op) ↔ ∀ x y z : X, op x (op y z) = op (op x y) (op x z) := by
  rw [isYBESolution_iff_forall]
  exact ⟨fun h x y z ↦ (congr_arg Prod.fst (h x y z)).symm, fun h x y z ↦ by simp [h x y z]⟩

/-- The crossing map $(x, y) \mapsto (\mathrm{op}(x, y), x)$ is a non-degenerate set-theoretic
solution of the Yang--Baxter equation if and only if $\mathrm{op}$ is left self-distributive and
every left translation $y \mapsto \mathrm{op}(x, y)$ is bijective. -/
theorem isNondegenerateYBESolution_crossingBraiding_iff (op : X → X → X) :
    IsNondegenerateYBESolution (crossingBraiding op) ↔
      (∀ x y z : X, op x (op y z) = op (op x y) (op x z)) ∧ ∀ x : X, Function.Bijective (op x) := by
  rw [isNondegenerateYBESolution_iff, isYBESolution_crossingBraiding_iff]
  simp [Function.bijective_id]

end YangBaxter

namespace Shelf

variable (S : Type*) [Shelf S]

/-- The crossing braiding $c_\triangleright : S \times S \to S \times S$ of a shelf $S$, sending
$(x, y)$ to $(x \triangleright y, x)$. -/
def braiding : S × S → S × S := YangBaxter.crossingBraiding Shelf.act

/-- Definitional equality for `Shelf.braiding`. -/
lemma braiding_def : braiding S = YangBaxter.crossingBraiding Shelf.act := rfl

/-- Evaluation of `Shelf.braiding S` on `(x, y)`. -/
@[simp, grind =] lemma braiding_apply (x y : S) : braiding S (x, y) = (x ◃ y, x) := rfl

/-- For every shelf $S$, the crossing braiding `Shelf.braiding S` is a set-theoretic solution of
the Yang--Baxter equation. -/
theorem isYBESolution_braiding : YangBaxter.IsYBESolution (braiding S) :=
  (YangBaxter.isYBESolution_crossingBraiding_iff Shelf.act).mpr fun _ _ _ ↦ Shelf.self_distrib

/-- For a shelf $S$, `Shelf.braiding S` is an involutive Yang--Baxter solution if and only if $S$
is trivial ($x \triangleright y = y$ for all $x, y \in S$). -/
theorem isInvolutiveYBESolution_braiding_iff :
    YangBaxter.IsInvolutiveYBESolution (braiding S) ↔ ∀ x y : S, x ◃ y = y := by
  rw [YangBaxter.isInvolutiveYBESolution_iff]
  refine ⟨fun h x y ↦ congr_arg Prod.snd (h.2 (x, y)), fun h ↦ ⟨isYBESolution_braiding S, ?_⟩⟩
  rintro ⟨x, y⟩; simp [h]

/-- The crossing braiding of a shelf $S$ equals `Prod.swap` if and only if $S$ is trivial
($x \triangleright y = y$ for all $x, y \in S$). -/
theorem braiding_eq_swap_iff : braiding S = Prod.swap ↔ ∀ x y : S, x ◃ y = y :=
  ⟨fun h x y ↦ congr_arg Prod.fst (congr_fun h (x, y)), fun h ↦ by ext ⟨x, y⟩ <;> simp [h]⟩

end Shelf

namespace Rack

variable (R : Type*) [Rack R]

/-- For a rack $R$, the crossing braiding $(x, y) \mapsto (x \triangleright y, x)$ packaged as a
self-equivalence of $R \times R$ with inverse $(u, v) \mapsto (v, v \triangleright^{-1} u)$. -/
def braidingEquiv : R × R ≃ R × R where
  toFun p := (p.1 ◃ p.2, p.1)
  invFun p := (p.2, p.2 ◃⁻¹ p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Evaluation of `Rack.braidingEquiv R` on `p`. -/
@[simp, grind =] lemma braidingEquiv_apply (p : R × R) : braidingEquiv R p = (p.1 ◃ p.2, p.1) := rfl

/-- Evaluation of `(Rack.braidingEquiv R).symm` on `p`. -/
@[simp, grind =]
lemma braidingEquiv_symm_apply (p : R × R) : (braidingEquiv R).symm p = (p.2, p.2 ◃⁻¹ p.1) := rfl

/-- Coercion of `Rack.braidingEquiv R` to a function coincides with `Shelf.braiding R`. -/
@[simp, grind =]
theorem coe_braidingEquiv_eq_braiding : ⇑(braidingEquiv R) = Shelf.braiding R := rfl

/-- For every rack $R$, the crossing braiding `Shelf.braiding R` is bijective on $R \times R$. -/
theorem bijective_braiding : Function.Bijective (Shelf.braiding R) := (braidingEquiv R).bijective

/-- For every rack $R$, the crossing braiding `Shelf.braiding R` is a non-degenerate set-theoretic
solution of the Yang--Baxter equation. -/
theorem isNondegenerateYBESolution_braiding :
    YangBaxter.IsNondegenerateYBESolution (Shelf.braiding R) :=
  (YangBaxter.isNondegenerateYBESolution_crossingBraiding_iff Shelf.act).mpr
    ⟨fun _ _ _ ↦ Shelf.self_distrib, fun x ↦ (Rack.act' x).bijective⟩

/-- On a rack $R$, every diagonal pair $(x, x)$ is fixed by `Shelf.braiding R` if and only if
$x \triangleright x = x$ for all $x \in R$. -/
theorem braiding_diag_eq_iff :
    (∀ x : R, Shelf.braiding R (x, x) = (x, x)) ↔ ∀ x : R, x ◃ x = x := by simp

end Rack

namespace Quandle

/-- On any quandle $Q$, the crossing braiding fixes every diagonal pair $(x, x)$. -/
@[grind =]
theorem braiding_diag (Q : Type*) [Quandle Q] (x : Q) : Shelf.braiding Q (x, x) = (x, x) := by simp

/-- For every $n \in \mathbb{N}$, the crossing braiding on `Quandle.Dihedral n` is a non-degenerate
set-theoretic solution of the Yang--Baxter equation. -/
theorem isNondegenerateYBESolution_braiding_dihedral (n : ℕ) :
    YangBaxter.IsNondegenerateYBESolution (Shelf.braiding (Dihedral n)) :=
  Rack.isNondegenerateYBESolution_braiding (Dihedral n)

/-- On the three-element dihedral quandle $R_3$, the crossing braiding is not involutive because
$0 \triangleright 1 = 2 \ne 1$. -/
theorem not_isInvolutiveYBESolution_braiding_dihedral_three :
    ¬ YangBaxter.IsInvolutiveYBESolution (Shelf.braiding (Dihedral 3)) := by
  rw [Shelf.isInvolutiveYBESolution_braiding_iff]
  intro h
  have h01 := congr_arg Dihedral.toZMod (h (Dihedral.ofZMod 0) (Dihedral.ofZMod 1))
  simp only [Dihedral.ofZMod_act, Dihedral.toZMod_ofZMod] at h01
  revert h01; decide

/-- Explicit witness of a nontrivial quandle whose crossing braiding is a non-degenerate
set-theoretic Yang--Baxter solution that is not involutive. -/
theorem exists_nontrivial_nondegenerate_not_involutive_braiding :
    ∃ (Q : Type) (instQ : Quandle Q),
      Nontrivial Q ∧
        YangBaxter.IsNondegenerateYBESolution (@Shelf.braiding Q instQ.toShelf) ∧
        ¬ YangBaxter.IsInvolutiveYBESolution (@Shelf.braiding Q instQ.toShelf) :=
  ⟨Dihedral 3, inferInstance, inferInstance,
    isNondegenerateYBESolution_braiding_dihedral 3,
    not_isInvolutiveYBESolution_braiding_dihedral_three⟩

end Quandle

namespace Shelf

section RackTwoCocycle

variable {S A : Type*} [Shelf S] [AddCommMonoid A]

/-- A function $\phi : S \times S \to A$ from a shelf $S$ to an additive commutative monoid $A$ is
a **rack $2$-cocycle** if $\phi(x, y \triangleright z) + \phi(y, z) =
\phi(x \triangleright y, x \triangleright z) + \phi(x, z)$ for all $x, y, z \in S$. -/
def IsRackTwoCocycle (φ : S × S → A) : Prop :=
  ∀ x y z : S, φ (x, y ◃ z) + φ (y, z) = φ (x ◃ y, x ◃ z) + φ (x, z)

/-- Characterization of `Shelf.IsRackTwoCocycle φ` as the rack $2$-cocycle identity. -/
@[simp, grind =] lemma isRackTwoCocycle_iff (φ : S × S → A) :
    IsRackTwoCocycle φ ↔ ∀ x y z : S, φ (x, y ◃ z) + φ (y, z) = φ (x ◃ y, x ◃ z) + φ (x, z) :=
  Iff.rfl

/-- A function $\phi : S \times S \to A$ is a **quandle $2$-cocycle** if it is a rack $2$-cocycle
satisfying the diagonal normalization $\phi(x, x) = 0$ for all $x \in S$. -/
def IsQuandleTwoCocycle (φ : S × S → A) : Prop := IsRackTwoCocycle φ ∧ ∀ x : S, φ (x, x) = 0

/-- Characterization of `Shelf.IsQuandleTwoCocycle φ` via cocycle and diagonal vanishing. -/
@[simp, grind =] lemma isQuandleTwoCocycle_iff (φ : S × S → A) :
    IsQuandleTwoCocycle φ ↔ IsRackTwoCocycle φ ∧ ∀ x : S, φ (x, x) = 0 := Iff.rfl

/-- The zero map $0 : S \times S \to A$ is a rack $2$-cocycle. -/
theorem isRackTwoCocycle_zero : IsRackTwoCocycle (0 : S × S → A) := fun _ _ _ ↦ by simp

/-- The zero map $0 : S \times S \to A$ is a quandle $2$-cocycle. -/
theorem isQuandleTwoCocycle_zero : IsQuandleTwoCocycle (0 : S × S → A) :=
  ⟨isRackTwoCocycle_zero, fun _ ↦ rfl⟩

/-- Pointwise sum of two rack $2$-cocycles is a rack $2$-cocycle. -/
theorem IsRackTwoCocycle.add {φ₁ φ₂ : S × S → A}
    (h₁ : IsRackTwoCocycle φ₁) (h₂ : IsRackTwoCocycle φ₂) : IsRackTwoCocycle (φ₁ + φ₂) := by
  intro x y z; simp only [Pi.add_apply]
  calc
    (φ₁ (x, y ◃ z) + φ₂ (x, y ◃ z)) + (φ₁ (y, z) + φ₂ (y, z))
      = (φ₁ (x, y ◃ z) + φ₁ (y, z)) + (φ₂ (x, y ◃ z) + φ₂ (y, z)) := add_add_add_comm _ _ _ _
    _ = (φ₁ (x ◃ y, x ◃ z) + φ₁ (x, z)) + (φ₂ (x ◃ y, x ◃ z) + φ₂ (x, z)) := by
      rw [h₁ x y z, h₂ x y z]
    _ = (φ₁ (x ◃ y, x ◃ z) + φ₂ (x ◃ y, x ◃ z)) + (φ₁ (x, z) + φ₂ (x, z)) :=
      add_add_add_comm _ _ _ _

/-- Pointwise sum of two quandle $2$-cocycles is a quandle $2$-cocycle. -/
theorem IsQuandleTwoCocycle.add {φ₁ φ₂ : S × S → A}
    (h₁ : IsQuandleTwoCocycle φ₁) (h₂ : IsQuandleTwoCocycle φ₂) : IsQuandleTwoCocycle (φ₁ + φ₂) :=
  ⟨h₁.1.add h₂.1, fun x ↦ by simp [h₁.2 x, h₂.2 x]⟩

/-- Every constant map $(x, y) \mapsto c$ on a shelf $S$ is a rack $2$-cocycle. -/
theorem isRackTwoCocycle_const (c : A) : IsRackTwoCocycle (fun _ : S × S ↦ c) := fun _ _ _ ↦ rfl

/-- Typeclass wrapper asserting that $\phi : S \times S \to A$ is a rack $2$-cocycle, enabling
typeclass synthesis of central extension `Shelf` and `Rack` structures on `Shelf.CocycleExt φ`. -/
class RackTwoCocycle (φ : S × S → A) : Prop where
  /-- The rack $2$-cocycle condition on $\phi$. -/
  cocycle : IsRackTwoCocycle φ

/-- Typeclass wrapper asserting that $\phi : S \times S \to A$ is a quandle $2$-cocycle, enabling
typeclass synthesis of the central extension `Quandle` structure on `Shelf.CocycleExt φ`. -/
class QuandleTwoCocycle (φ : S × S → A) : Prop extends RackTwoCocycle φ where
  /-- Diagonal normalization $\phi(x, x) = 0$. -/
  diag_zero : ∀ x : S, φ (x, x) = 0

/-- The zero $2$-cochain carries a canonical `Shelf.QuandleTwoCocycle` instance. -/
instance instQuandleTwoCocycleZero : QuandleTwoCocycle (0 : S × S → A) where
  cocycle := isRackTwoCocycle_zero
  diag_zero _ := rfl

end RackTwoCocycle

section CoboundariesAndSubgroups

variable {S A : Type*} [Shelf S] [AddCommGroup A]

/-- Pointwise negation of a rack $2$-cocycle is a rack $2$-cocycle. -/
theorem IsRackTwoCocycle.neg {φ : S × S → A} (h : IsRackTwoCocycle φ) : IsRackTwoCocycle (-φ) := by
  intro x y z; simp only [Pi.neg_apply]
  calc
    -φ (x, y ◃ z) + -φ (y, z) = -(φ (x, y ◃ z) + φ (y, z)) := by abel
    _ = -(φ (x ◃ y, x ◃ z) + φ (x, z)) := by rw [h x y z]
    _ = -φ (x ◃ y, x ◃ z) + -φ (x, z) := by abel

/-- Pointwise negation of a quandle $2$-cocycle is a quandle $2$-cocycle. -/
theorem IsQuandleTwoCocycle.neg {φ : S × S → A} (h : IsQuandleTwoCocycle φ) :
    IsQuandleTwoCocycle (-φ) := ⟨h.1.neg, fun x ↦ by simp [h.2 x]⟩

/-- The $2$-coboundary $\delta\gamma : S \times S \to A$ of a $1$-cochain $\gamma : S \to A$,
defined by $(\delta\gamma)(x, y) = \gamma(x \triangleright y) - \gamma(y)$. -/
def twoCoboundary (γ : S → A) (p : S × S) : A := γ (p.1 ◃ p.2) - γ p.2

/-- Definitional equality for `Shelf.twoCoboundary`. -/
lemma twoCoboundary_def (γ : S → A) (p : S × S) : twoCoboundary γ p = γ (p.1 ◃ p.2) - γ p.2 := rfl

/-- Evaluation of `Shelf.twoCoboundary γ` on `(x, y)`. -/
@[simp, grind =]
lemma twoCoboundary_apply (γ : S → A) (x y : S) : twoCoboundary γ (x, y) = γ (x ◃ y) - γ y := rfl

variable (S A) in
/-- The coboundary operator $\delta : (S \to A) \to+ (S \times S \to A)$ sending $\gamma$ to
`Shelf.twoCoboundary γ` as an additive group homomorphism. -/
def twoCoboundaryAddHom : (S → A) →+ (S × S → A) where
  toFun := twoCoboundary
  map_zero' := by ext ⟨x, y⟩; simp
  map_add' γ₁ γ₂ := by ext ⟨x, y⟩; simp; abel

/-- Evaluation of `Shelf.twoCoboundaryAddHom S A` at `γ`. -/
@[simp, grind =]
lemma twoCoboundaryAddHom_apply (γ : S → A) : twoCoboundaryAddHom S A γ = twoCoboundary γ := rfl

/-- A $2$-cochain $\phi : S \times S \to A$ is a **$2$-coboundary** if $\phi = \delta\gamma$ for
some $1$-cochain $\gamma : S \to A$. -/
def IsTwoCoboundary (φ : S × S → A) : Prop := ∃ γ : S → A, twoCoboundary γ = φ

/-- Characterization of `Shelf.IsTwoCoboundary φ` as existence of a primitive $1$-cochain. -/
@[simp, grind =]
lemma isTwoCoboundary_iff (φ : S × S → A) : IsTwoCoboundary φ ↔ ∃ γ : S → A, twoCoboundary γ = φ :=
  Iff.rfl

/-- Every $2$-coboundary $\delta\gamma$ on a shelf $S$ is a rack $2$-cocycle. -/
theorem isRackTwoCocycle_twoCoboundary (γ : S → A) : IsRackTwoCocycle (twoCoboundary γ) := by
  intro x y z; simp only [twoCoboundary_apply]; rw [Shelf.self_distrib]; abel

/-- Any $2$-cochain satisfying `Shelf.IsTwoCoboundary` is a rack $2$-cocycle. -/
theorem IsTwoCoboundary.isRackTwoCocycle {φ : S × S → A} (h : IsTwoCoboundary φ) :
    IsRackTwoCocycle φ := by obtain ⟨γ, rfl⟩ := h; exact isRackTwoCocycle_twoCoboundary γ

/-- Instance witnessing that `Shelf.twoCoboundary γ` is a rack $2$-cocycle. -/
instance instRackTwoCocycleTwoCoboundary (γ : S → A) : RackTwoCocycle (twoCoboundary γ) where
  cocycle := isRackTwoCocycle_twoCoboundary γ

variable (S A) in
/-- The additive subgroup $Z^2_{\mathrm{R}}(S, A) \le (S \times S \to A)$ of rack $2$-cocycles on
$S$ with coefficients in $A$. -/
def rackTwoCocycleSubgroup : AddSubgroup (S × S → A) where
  carrier := {φ | IsRackTwoCocycle φ}
  zero_mem' := isRackTwoCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg

/-- Membership in `Shelf.rackTwoCocycleSubgroup S A` is `Shelf.IsRackTwoCocycle`. -/
@[simp, grind =] lemma mem_rackTwoCocycleSubgroup_iff {φ : S × S → A} :
    φ ∈ rackTwoCocycleSubgroup S A ↔ IsRackTwoCocycle φ := Iff.rfl

/-- Every element of `Shelf.rackTwoCocycleSubgroup S A` carries a `Shelf.RackTwoCocycle`
instance. -/
instance instRackTwoCocycleElem (φ : rackTwoCocycleSubgroup S A) : RackTwoCocycle φ.val where
  cocycle := φ.property

variable (S A) in
/-- The additive subgroup $Z^2_{\mathrm{Q}}(S, A) \le (S \times S \to A)$ of quandle $2$-cocycles
on $S$ with coefficients in $A$. -/
def quandleTwoCocycleSubgroup : AddSubgroup (S × S → A) where
  carrier := {φ | IsQuandleTwoCocycle φ}
  zero_mem' := isQuandleTwoCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg

/-- Membership in `Shelf.quandleTwoCocycleSubgroup S A` is `Shelf.IsQuandleTwoCocycle`. -/
@[simp, grind =] lemma mem_quandleTwoCocycleSubgroup_iff {φ : S × S → A} :
    φ ∈ quandleTwoCocycleSubgroup S A ↔ IsQuandleTwoCocycle φ := Iff.rfl

/-- Every element of `Shelf.quandleTwoCocycleSubgroup S A` carries a `Shelf.QuandleTwoCocycle`
instance. -/
instance instQuandleTwoCocycleElem
    (φ : quandleTwoCocycleSubgroup S A) : QuandleTwoCocycle φ.val where
  cocycle := φ.property.1
  diag_zero := φ.property.2

variable (S A) in
/-- The additive subgroup $B^2_{\mathrm{R}}(S, A) \le (S \times S \to A)$ of $2$-coboundaries on
$S$ with coefficients in $A$, defined as the range of `Shelf.twoCoboundaryAddHom S A`. -/
def twoCoboundarySubgroup : AddSubgroup (S × S → A) := (twoCoboundaryAddHom S A).range

/-- Definitional equality for `Shelf.twoCoboundarySubgroup`. -/
lemma twoCoboundarySubgroup_def : twoCoboundarySubgroup S A = (twoCoboundaryAddHom S A).range := rfl

/-- Membership in `Shelf.twoCoboundarySubgroup S A` is `Shelf.IsTwoCoboundary`. -/
@[simp, grind =] lemma mem_twoCoboundarySubgroup_iff {φ : S × S → A} :
    φ ∈ twoCoboundarySubgroup S A ↔ IsTwoCoboundary φ := Iff.rfl

/-- Inclusion $Z^2_{\mathrm{Q}}(S, A) \le Z^2_{\mathrm{R}}(S, A)$ of quandle $2$-cocycles into rack
$2$-cocycles. -/
theorem quandleTwoCocycleSubgroup_le_rackTwoCocycleSubgroup :
    quandleTwoCocycleSubgroup S A ≤ rackTwoCocycleSubgroup S A := fun _ h ↦ h.1

/-- Inclusion $B^2_{\mathrm{R}}(S, A) \le Z^2_{\mathrm{R}}(S, A)$ of $2$-coboundaries into rack
$2$-cocycles. -/
theorem twoCoboundarySubgroup_le_rackTwoCocycleSubgroup :
    twoCoboundarySubgroup S A ≤ rackTwoCocycleSubgroup S A :=
  fun _ h ↦ IsTwoCoboundary.isRackTwoCocycle h

end CoboundariesAndSubgroups

end Shelf

namespace Rack

variable (S A : Type*) [Shelf S] [AddCommGroup A]

/-- The subgroup of $2$-coboundaries viewed inside $Z^2_{\mathrm{R}}(S, A)$. -/
def rackCoboundarySubgroup : AddSubgroup (Shelf.rackTwoCocycleSubgroup S A) :=
  (Shelf.twoCoboundarySubgroup S A).comap (Shelf.rackTwoCocycleSubgroup S A).subtype

/-- Membership in `Rack.rackCoboundarySubgroup S A` is `Shelf.IsTwoCoboundary φ.1`. -/
@[simp, grind =] lemma mem_rackCoboundarySubgroup_iff {φ : Shelf.rackTwoCocycleSubgroup S A} :
    φ ∈ rackCoboundarySubgroup S A ↔ Shelf.IsTwoCoboundary φ.val := Iff.rfl

/-- The **second rack cohomology group** $H^2_{\mathrm{R}}(S, A) =
Z^2_{\mathrm{R}}(S, A) / B^2_{\mathrm{R}}(S, A)$ of a shelf $S$ with coefficients in $A$. -/
def RackH2 : Type _ := Shelf.rackTwoCocycleSubgroup S A ⧸ rackCoboundarySubgroup S A

/-- Definitional equality for `Rack.RackH2`. -/
lemma rackH2_def : RackH2 S A = (Shelf.rackTwoCocycleSubgroup S A ⧸ rackCoboundarySubgroup S A) :=
  rfl

/-- Canonical abelian group structure on `Rack.RackH2 S A`. -/
instance instAddCommGroupRackH2 : AddCommGroup (RackH2 S A) :=
  QuotientAddGroup.Quotient.addCommGroup (rackCoboundarySubgroup S A)

/-- The canonical cohomology class homomorphism
$Z^2_{\mathrm{R}}(S, A) \to+ H^2_{\mathrm{R}}(S, A)$. -/
def rackH2Class : Shelf.rackTwoCocycleSubgroup S A →+ RackH2 S A :=
  QuotientAddGroup.mk' (rackCoboundarySubgroup S A)

/-- Definitional equality for `Rack.rackH2Class`. -/
lemma rackH2Class_def : rackH2Class S A = QuotientAddGroup.mk' (rackCoboundarySubgroup S A) := rfl

/-- The cohomology class of a rack $2$-cocycle $\phi \in Z^2_{\mathrm{R}}(S, A)$ vanishes in
$H^2_{\mathrm{R}}(S, A)$ if and only if $\phi$ is a $2$-coboundary. -/
@[simp, grind =]
theorem rackH2Class_eq_zero_iff_isTwoCoboundary (φ : Shelf.rackTwoCocycleSubgroup S A) :
    rackH2Class S A φ = 0 ↔ Shelf.IsTwoCoboundary φ.val := QuotientAddGroup.eq_zero_iff φ

end Rack

namespace Quandle

section QuandleCohomology

variable {Q A : Type*} [Quandle Q] [AddCommGroup A]

/-- On a quandle $Q$, every $2$-coboundary $\delta\gamma$ vanishes on the diagonal:
$(\delta\gamma)(x, x) = 0$. -/
@[grind =]
theorem twoCoboundary_diag (γ : Q → A) (x : Q) : Shelf.twoCoboundary γ (x, x) = 0 := by simp

/-- On a quandle $Q$, every $2$-coboundary $\delta\gamma$ is a quandle $2$-cocycle. -/
theorem isQuandleTwoCocycle_twoCoboundary (γ : Q → A) :
    Shelf.IsQuandleTwoCocycle (Shelf.twoCoboundary γ) :=
  ⟨Shelf.isRackTwoCocycle_twoCoboundary γ, twoCoboundary_diag γ⟩

/-- On a quandle $Q$, every $2$-cochain satisfying `Shelf.IsTwoCoboundary` is a quandle
$2$-cocycle. -/
theorem IsTwoCoboundary.isQuandleTwoCocycle {φ : Q × Q → A} (h : Shelf.IsTwoCoboundary φ) :
    Shelf.IsQuandleTwoCocycle φ :=
  h.rec fun γ hγ ↦ hγ ▸ isQuandleTwoCocycle_twoCoboundary γ

/-- Instance witnessing that `Shelf.twoCoboundary γ` on a quandle $Q$ is a quandle $2$-cocycle. -/
instance instQuandleTwoCocycleTwoCoboundary (γ : Q → A) :
    Shelf.QuandleTwoCocycle (Shelf.twoCoboundary γ) where
  cocycle := Shelf.isRackTwoCocycle_twoCoboundary γ
  diag_zero := twoCoboundary_diag γ

/-- On any quandle $Q$, $B^2_{\mathrm{R}}(Q, A) \le Z^2_{\mathrm{Q}}(Q, A)$. -/
theorem twoCoboundarySubgroup_le_quandleTwoCocycleSubgroup :
    Shelf.twoCoboundarySubgroup Q A ≤ Shelf.quandleTwoCocycleSubgroup Q A :=
  fun _ h ↦ IsTwoCoboundary.isQuandleTwoCocycle h

variable (Q A) in
/-- The subgroup of $2$-coboundaries viewed inside $Z^2_{\mathrm{Q}}(Q, A)$. -/
def quandleCoboundarySubgroup : AddSubgroup (Shelf.quandleTwoCocycleSubgroup Q A) :=
  (Shelf.twoCoboundarySubgroup Q A).comap (Shelf.quandleTwoCocycleSubgroup Q A).subtype

/-- Membership in `Quandle.quandleCoboundarySubgroup Q A` is `Shelf.IsTwoCoboundary φ.1`. -/
@[simp, grind =] lemma mem_quandleCoboundarySubgroup_iff {φ : Shelf.quandleTwoCocycleSubgroup Q A} :
    φ ∈ quandleCoboundarySubgroup Q A ↔ Shelf.IsTwoCoboundary φ.val := Iff.rfl

variable (Q A) in
/-- The **second quandle cohomology group** $H^2_{\mathrm{Q}}(Q, A) =
Z^2_{\mathrm{Q}}(Q, A) / B^2_{\mathrm{R}}(Q, A)$ of a quandle $Q$ with coefficients in $A$. -/
def QuandleH2 : Type _ := Shelf.quandleTwoCocycleSubgroup Q A ⧸ quandleCoboundarySubgroup Q A

variable (Q A) in
/-- Definitional equality for `Quandle.QuandleH2`. -/
lemma quandleH2_def :
    QuandleH2 Q A = (Shelf.quandleTwoCocycleSubgroup Q A ⧸ quandleCoboundarySubgroup Q A) := rfl

/-- Canonical abelian group structure on `Quandle.QuandleH2 Q A`. -/
instance instAddCommGroupQuandleH2 : AddCommGroup (QuandleH2 Q A) :=
  QuotientAddGroup.Quotient.addCommGroup (quandleCoboundarySubgroup Q A)

variable (Q A) in
/-- The canonical cohomology class homomorphism
$Z^2_{\mathrm{Q}}(Q, A) \to+ H^2_{\mathrm{Q}}(Q, A)$. -/
def quandleH2Class : Shelf.quandleTwoCocycleSubgroup Q A →+ QuandleH2 Q A :=
  QuotientAddGroup.mk' (quandleCoboundarySubgroup Q A)

variable (Q A) in
/-- Definitional equality for `Quandle.quandleH2Class`. -/
lemma quandleH2Class_def :
    quandleH2Class Q A = QuotientAddGroup.mk' (quandleCoboundarySubgroup Q A) := rfl

/-- The cohomology class of a quandle $2$-cocycle $\phi \in Z^2_{\mathrm{Q}}(Q, A)$ vanishes in
$H^2_{\mathrm{Q}}(Q, A)$ if and only if $\phi$ is a $2$-coboundary. -/
@[simp, grind =]
theorem quandleH2Class_eq_zero_iff_isTwoCoboundary (φ : Shelf.quandleTwoCocycleSubgroup Q A) :
    quandleH2Class Q A φ = 0 ↔ Shelf.IsTwoCoboundary φ.val := QuotientAddGroup.eq_zero_iff φ

end QuandleCohomology

end Quandle

namespace Shelf

/-- The abelian cocycle extension carrier $S \times_\phi A$ associated to a $2$-cochain
$\phi : S \times S \to A$, consisting of pairs $(x, a) \in S \times A$ equipped with the
$\phi$-twisted action $(x, a) \triangleright_\phi (y, b) = (x \triangleright y, b + \phi(x, y))$. -/
@[ext]
structure CocycleExt {S A : Type*} (φ : S × S → A) where
  /-- Base coordinate in $S$. -/
  base : S
  /-- Fiber coordinate in $A$. -/
  fiber : A

namespace CocycleExt

section CarrierAPI

variable {S A : Type*} (φ : S × S → A)

/-- Canonical bijection between `Shelf.CocycleExt φ` and the Cartesian product $S \times A$. -/
def equivProd : CocycleExt φ ≃ S × A where
  toFun p := (p.base, p.fiber)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Shelf.CocycleExt.equivProd φ` on `p`. -/
@[simp, grind =] lemma equivProd_apply (p : CocycleExt φ) : equivProd φ p = (p.base, p.fiber) := rfl

/-- Evaluation of `(Shelf.CocycleExt.equivProd φ).symm` on `p`. -/
@[simp, grind =] lemma equivProd_symm_apply (p : S × A) : (equivProd φ).symm p = ⟨p.1, p.2⟩ := rfl

/-- `Shelf.CocycleExt φ` is nontrivial whenever $S$ is nontrivial and $A$ is nonempty. -/
instance instNontrivial [Nontrivial S] [Nonempty A] : Nontrivial (CocycleExt φ) :=
  (equivProd φ).nontrivial

end CarrierAPI

section GaugeBijection

variable {S A : Type*} [AddCommGroup A]

/-- The gauge bijection $\Gamma_\gamma : S \times_{\phi_1} A \simeq S \times_{\phi_2} A$ associated
to a $1$-cochain $\gamma : S \to A$, sending $(x, a)$ to $(x, a - \gamma(x))$ with inverse
$(x, a) \mapsto (x, a + \gamma(x))$. -/
def gaugeEquiv {φ₁ φ₂ : S × S → A} (γ : S → A) : CocycleExt φ₁ ≃ CocycleExt φ₂ where
  toFun p := ⟨p.base, p.fiber - γ p.base⟩
  invFun p := ⟨p.base, p.fiber + γ p.base⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Base coordinate of `Shelf.CocycleExt.gaugeEquiv γ p`. -/
@[simp, grind =] lemma gaugeEquiv_base {φ₁ φ₂ : S × S → A} (γ : S → A) (p : CocycleExt φ₁) :
    (gaugeEquiv (φ₂ := φ₂) γ p).base = p.base := rfl

/-- Fiber coordinate of `Shelf.CocycleExt.gaugeEquiv γ p`. -/
@[simp, grind =] lemma gaugeEquiv_fiber {φ₁ φ₂ : S × S → A} (γ : S → A) (p : CocycleExt φ₁) :
    (gaugeEquiv (φ₂ := φ₂) γ p).fiber = p.fiber - γ p.base := rfl

/-- Evaluation of `(Shelf.CocycleExt.gaugeEquiv γ).symm` on `p`. -/
@[simp, grind =] lemma gaugeEquiv_symm_apply {φ₁ φ₂ : S × S → A} (γ : S → A) (p : CocycleExt φ₂) :
    (gaugeEquiv (φ₁ := φ₁) γ).symm p = ⟨p.base, p.fiber + γ p.base⟩ := rfl

end GaugeBijection

section TwistedShelf

variable {S A : Type*} [Shelf S] [AddCommGroup A]

/-- The $\phi$-twisted forward action $(x, a) \triangleright_\phi (y, b) =
(x \triangleright y, b + \phi(x, y))$ on `Shelf.CocycleExt φ`. -/
def act {φ : S × S → A} (p q : CocycleExt φ) : CocycleExt φ :=
  ⟨p.base ◃ q.base, q.fiber + φ (p.base, q.base)⟩

/-- Definitional equality for `Shelf.CocycleExt.act`. -/
lemma act_def {φ : S × S → A} (p q : CocycleExt φ) :
    act p q = ⟨p.base ◃ q.base, q.fiber + φ (p.base, q.base)⟩ := rfl

/-- Base coordinate of the twisted action `Shelf.CocycleExt.act p q`. -/
@[simp, grind =]
lemma act_base {φ : S × S → A} (p q : CocycleExt φ) : (act p q).base = p.base ◃ q.base := rfl

/-- Fiber coordinate of the twisted action `Shelf.CocycleExt.act p q`. -/
@[simp, grind =] lemma act_fiber {φ : S × S → A} (p q : CocycleExt φ) :
    (act p q).fiber = q.fiber + φ (p.base, q.base) := rfl

/-- For an arbitrary $2$-cochain $\phi : S \times S \to A$ on a shelf $S$ with coefficients in an
abelian group $A$, the twisted operation `Shelf.CocycleExt.act` is left self-distributive on
`Shelf.CocycleExt φ` if and only if $\phi$ is a rack $2$-cocycle. -/
theorem self_distrib_iff_isRackTwoCocycle (φ : S × S → A) :
    (∀ p q r : CocycleExt φ, act p (act q r) = act (act p q) (act p r)) ↔ IsRackTwoCocycle φ := by
  constructor
  · intro h x y z
    have hxyz := congr_arg CocycleExt.fiber (h ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩)
    simp only [act_base, act_fiber, zero_add] at hxyz
    rw [add_comm (φ (x, y ◃ z)), hxyz, add_comm]
  · intro h p q r
    ext
    · exact Shelf.self_distrib
    · simp only [act_base, act_fiber]
      calc
        r.fiber + φ (q.base, r.base) + φ (p.base, q.base ◃ r.base)
          = r.fiber + (φ (p.base, q.base ◃ r.base) + φ (q.base, r.base)) := by abel
        _ = r.fiber + (φ (p.base ◃ q.base, p.base ◃ r.base) + φ (p.base, r.base)) := by
          rw [h p.base q.base r.base]
        _ = r.fiber + φ (p.base, r.base) + φ (p.base ◃ q.base, p.base ◃ r.base) := by abel

/-- Canonical `Shelf` structure on `Shelf.CocycleExt φ` for any rack $2$-cocycle $\phi$. -/
instance instShelf (φ : S × S → A) [RackTwoCocycle φ] : Shelf (CocycleExt φ) where
  act := act
  self_distrib {p q r} := (self_distrib_iff_isRackTwoCocycle φ).mpr RackTwoCocycle.cocycle p q r

/-- Base coordinate of `p ◃ q` in `Shelf.CocycleExt φ`. -/
@[simp, grind =] lemma shelf_act_base {φ : S × S → A} [RackTwoCocycle φ] (p q : CocycleExt φ) :
    (p ◃ q).base = p.base ◃ q.base := rfl

/-- Fiber coordinate of `p ◃ q` in `Shelf.CocycleExt φ`. -/
@[simp, grind =] lemma shelf_act_fiber {φ : S × S → A} [RackTwoCocycle φ] (p q : CocycleExt φ) :
    (p ◃ q).fiber = q.fiber + φ (p.base, q.base) := rfl

/-- The first projection $\pi_1 : S \times_\phi A \to S$ as a shelf homomorphism. -/
def fstHom (φ : S × S → A) [RackTwoCocycle φ] : CocycleExt φ →◃ S where
  toFun := CocycleExt.base
  map_act' := rfl

/-- Evaluation of `Shelf.CocycleExt.fstHom φ` on `p`. -/
@[simp, grind =]
lemma fstHom_apply {φ : S × S → A} [RackTwoCocycle φ] (p : CocycleExt φ) : fstHom φ p = p.base :=
  rfl

/-- The first projection `Shelf.CocycleExt.fstHom φ : S \times_\phi A \to◃ S` is surjective. -/
theorem surjective_fstHom (φ : S × S → A) [RackTwoCocycle φ] : Function.Surjective (fstHom φ) :=
  fun x ↦ ⟨⟨x, 0⟩, rfl⟩

/-- The gauge bijection $\Gamma_\gamma : S \times_{\phi_1} A \to S \times_{\phi_2} A$ intertwines
the twisted operations $\triangleright_{\phi_1}$ and $\triangleright_{\phi_2}$ if and only if
$\phi_1 - \phi_2 = \delta\gamma$. -/
theorem gaugeEquiv_map_act_iff {φ₁ φ₂ : S × S → A} (γ : S → A) :
    (∀ p q : CocycleExt φ₁,
        gaugeEquiv (φ₂ := φ₂) γ (act p q) =
          act (gaugeEquiv (φ₂ := φ₂) γ p) (gaugeEquiv (φ₂ := φ₂) γ q)) ↔
      φ₁ - φ₂ = twoCoboundary γ := by
  constructor
  · intro h
    ext ⟨x, y⟩
    have hxy := congr_arg CocycleExt.fiber (h ⟨x, 0⟩ ⟨y, 0⟩)
    simp only [act_base, act_fiber, gaugeEquiv_base, gaugeEquiv_fiber, zero_add, zero_sub] at hxy
    exact eq_of_sub_eq_zero (by
      calc
        φ₁ (x, y) - φ₂ (x, y) - (γ (x ◃ y) - γ y)
          = (φ₁ (x, y) - γ (x ◃ y)) - (-γ y + φ₂ (x, y)) := by abel
        _ = 0 := sub_eq_zero.mpr hxy)
  · intro h p q
    have hxy := congr_fun h (p.base, q.base)
    simp only [Pi.sub_apply, twoCoboundary_apply] at hxy
    ext
    · rfl
    · simp only [act_base, act_fiber, gaugeEquiv_base, gaugeEquiv_fiber]
      rw [eq_add_of_sub_eq hxy]; abel

/-- Under `[RackTwoCocycle φ₁]` and `[RackTwoCocycle φ₂]`, when $\phi_1 - \phi_2 = \delta\gamma$,
`Shelf.CocycleExt.gaugeEquiv γ` packaged as a shelf homomorphism
$S \times_{\phi_1} A \to◃ S \times_{\phi_2} A$. -/
def gaugeShelfHom {φ₁ φ₂ : S × S → A} [RackTwoCocycle φ₁] [RackTwoCocycle φ₂]
    (γ : S → A) (h : φ₁ - φ₂ = twoCoboundary γ) : CocycleExt φ₁ →◃ CocycleExt φ₂ where
  toFun := gaugeEquiv γ
  map_act' {p q} := (gaugeEquiv_map_act_iff γ).mpr h p q

/-- Evaluation of `Shelf.CocycleExt.gaugeShelfHom γ h` on `p`. -/
@[simp, grind =]
lemma gaugeShelfHom_apply {φ₁ φ₂ : S × S → A} [RackTwoCocycle φ₁] [RackTwoCocycle φ₂]
    (γ : S → A) (h : φ₁ - φ₂ = twoCoboundary γ) (p : CocycleExt φ₁) :
    gaugeShelfHom γ h p = gaugeEquiv γ p := rfl

/-- Under `[RackTwoCocycle φ₁]` and `[RackTwoCocycle φ₂]`, when $\phi_1 - \phi_2 = \delta\gamma$,
`Shelf.CocycleExt.gaugeEquiv γ` packaged as a shelf isomorphism
$S \times_{\phi_1} A \simeq_\triangleright S \times_{\phi_2} A$. -/
def gaugeShelfEquiv {φ₁ φ₂ : S × S → A} [RackTwoCocycle φ₁] [RackTwoCocycle φ₂]
    (γ : S → A) (h : φ₁ - φ₂ = twoCoboundary γ) : CocycleExt φ₁ ≃◃ CocycleExt φ₂ :=
  { gaugeEquiv γ with map_act' := fun {p q} ↦ (gaugeEquiv_map_act_iff γ).mpr h p q }

/-- Evaluation of `Shelf.CocycleExt.gaugeShelfEquiv γ h` on `p`. -/
@[simp, grind =]
lemma gaugeShelfEquiv_apply {φ₁ φ₂ : S × S → A} [RackTwoCocycle φ₁] [RackTwoCocycle φ₂]
    (γ : S → A) (h : φ₁ - φ₂ = twoCoboundary γ) (p : CocycleExt φ₁) :
    gaugeShelfEquiv γ h p = gaugeEquiv γ p := rfl

/-- Evaluation of `(Shelf.CocycleExt.gaugeShelfEquiv γ h).symm` on `p`. -/
@[simp, grind =]
lemma gaugeShelfEquiv_symm_apply {φ₁ φ₂ : S × S → A} [RackTwoCocycle φ₁] [RackTwoCocycle φ₂]
    (γ : S → A) (h : φ₁ - φ₂ = twoCoboundary γ) (p : CocycleExt φ₂) :
    (gaugeShelfEquiv γ h).symm p = (gaugeEquiv γ).symm p := rfl

variable (S A) in
/-- Canonical shelf isomorphism $S \times_0 A \simeq_\triangleright S \times \mathrm{Triv}(A)$
identifying the untwisted central extension with the direct product with `Shelf.Trivial A`. -/
def zeroEquivProdTrivial : CocycleExt (0 : S × S → A) ≃◃ S × Shelf.Trivial A where
  toFun p := (p.base, .ofVal p.fiber)
  invFun q := ⟨q.1, q.2.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' := by intro p q; ext <;> simp

/-- Evaluation of `Shelf.CocycleExt.zeroEquivProdTrivial S A` on `p`. -/
@[simp, grind =] lemma zeroEquivProdTrivial_apply (p : CocycleExt (0 : S × S → A)) :
    zeroEquivProdTrivial S A p = (p.base, .ofVal p.fiber) := rfl

/-- Evaluation of `(Shelf.CocycleExt.zeroEquivProdTrivial S A).symm` on `q`. -/
@[simp, grind =] lemma zeroEquivProdTrivial_symm_apply (q : S × Shelf.Trivial A) :
    (zeroEquivProdTrivial S A).symm q = ⟨q.1, q.2.val⟩ := rfl

/-- A $2$-cochain $\phi : S \times S \to A$ is a $2$-coboundary if and only if there exists a
$1$-cochain $\gamma : S \to A$ whose gauge bijection intertwines $S \times_\phi A$ with
$S \times_0 A$. -/
theorem exists_gaugeEquiv_zero_iff (φ : S × S → A) :
    IsTwoCoboundary φ ↔
      ∃ γ : S → A, ∀ p q : CocycleExt φ,
        gaugeEquiv (φ₂ := (0 : S × S → A)) γ (act p q) =
          act (gaugeEquiv (φ₂ := (0 : S × S → A)) γ p)
            (gaugeEquiv (φ₂ := (0 : S × S → A)) γ q) := by
  rw [isTwoCoboundary_iff]
  refine exists_congr fun γ ↦ ?_
  rw [gaugeEquiv_map_act_iff, sub_zero]
  exact eq_comm

end TwistedShelf

section TwistedRackAndQuandle

variable {R A : Type*} [Rack R] [AddCommGroup A]

/-- The $\phi$-twisted inverse action
$(x, a) \triangleright_\phi^{-1} (y, b) =
(x \triangleright^{-1} y, b - \phi(x, x \triangleright^{-1} y))$
on `Shelf.CocycleExt φ` over a rack $R$. -/
def invAct {φ : R × R → A} (p q : CocycleExt φ) : CocycleExt φ :=
  ⟨p.base ◃⁻¹ q.base, q.fiber - φ (p.base, p.base ◃⁻¹ q.base)⟩

/-- Definitional equality for `Shelf.CocycleExt.invAct`. -/
lemma invAct_def {φ : R × R → A} (p q : CocycleExt φ) :
    invAct p q = ⟨p.base ◃⁻¹ q.base, q.fiber - φ (p.base, p.base ◃⁻¹ q.base)⟩ := rfl

/-- Base coordinate of the twisted inverse action `Shelf.CocycleExt.invAct p q`. -/
@[simp, grind =]
lemma invAct_base {φ : R × R → A} (p q : CocycleExt φ) : (invAct p q).base = p.base ◃⁻¹ q.base :=
  rfl

/-- Fiber coordinate of the twisted inverse action `Shelf.CocycleExt.invAct p q`. -/
@[simp, grind =] lemma invAct_fiber {φ : R × R → A} (p q : CocycleExt φ) :
    (invAct p q).fiber = q.fiber - φ (p.base, p.base ◃⁻¹ q.base) := rfl

/-- `Shelf.CocycleExt.invAct p` is a left inverse to `Shelf.CocycleExt.act p`. -/
theorem leftInverse_invAct_act (φ : R × R → A) (p : CocycleExt φ) :
    Function.LeftInverse (invAct p) (act p) := fun q ↦ by ext <;> simp

/-- `Shelf.CocycleExt.invAct p` is a right inverse to `Shelf.CocycleExt.act p`. -/
theorem rightInverse_invAct_act (φ : R × R → A) (p : CocycleExt φ) :
    Function.RightInverse (invAct p) (act p) := fun q ↦ by ext <;> simp

/-- Canonical `Rack` structure on `Shelf.CocycleExt φ` over a rack $R$ for any rack $2$-cocycle
$\phi$. -/
instance instRack (φ : R × R → A) [RackTwoCocycle φ] : Rack (CocycleExt φ) where
  invAct := invAct
  left_inv := leftInverse_invAct_act φ
  right_inv := rightInverse_invAct_act φ

/-- Base coordinate of `p ◃⁻¹ q` in `Shelf.CocycleExt φ`. -/
@[simp, grind =] lemma rack_invAct_base {φ : R × R → A} [RackTwoCocycle φ] (p q : CocycleExt φ) :
    (p ◃⁻¹ q).base = p.base ◃⁻¹ q.base := rfl

/-- Fiber coordinate of `p ◃⁻¹ q` in `Shelf.CocycleExt φ`. -/
@[simp, grind =] lemma rack_invAct_fiber {φ : R × R → A} [RackTwoCocycle φ] (p q : CocycleExt φ) :
    (p ◃⁻¹ q).fiber = q.fiber - φ (p.base, p.base ◃⁻¹ q.base) := rfl

end TwistedRackAndQuandle

section TwistedQuandle

variable {Q A : Type*} [Quandle Q] [AddCommGroup A]

/-- Over a quandle $Q$, the twisted operation `Shelf.CocycleExt.act` is idempotent
($p \triangleright_\phi p = p$ for all $p \in Q \times_\phi A$) if and only if $\phi$ vanishes on
the diagonal ($\phi(x, x) = 0$ for all $x \in Q$). -/
theorem fix_iff_diag_eq_zero (φ : Q × Q → A) :
    (∀ p : CocycleExt φ, act p p = p) ↔ ∀ x : Q, φ (x, x) = 0 :=
  ⟨fun h x ↦ by simpa using congr_arg CocycleExt.fiber (h ⟨x, 0⟩),
    fun h p ↦ by ext <;> simp [h p.base]⟩

/-- Canonical `Quandle` structure on `Shelf.CocycleExt φ` over a quandle $Q$ for any quandle
$2$-cocycle $\phi$. -/
instance instQuandle (φ : Q × Q → A) [QuandleTwoCocycle φ] : Quandle (CocycleExt φ) where
  fix {p} := (fix_iff_diag_eq_zero φ).mpr QuandleTwoCocycle.diag_zero p

/-- Over a quandle $Q$, a rack extension $Q \times_\phi A$ ($\phi \in Z^2_{\mathrm{R}}(Q, A)$)
satisfies the quandle axiom $p \triangleright p = p$ for all $p$ if and only if $\phi$ is a quandle
$2$-cocycle ($\phi \in Z^2_{\mathrm{Q}}(Q, A)$). -/
theorem quandle_iff_isQuandleTwoCocycle (φ : Q × Q → A) [RackTwoCocycle φ] :
    (∀ p : CocycleExt φ, p ◃ p = p) ↔ IsQuandleTwoCocycle φ := by
  have hact : (∀ p : CocycleExt φ, p ◃ p = p) ↔ ∀ p : CocycleExt φ, act p p = p := Iff.rfl
  rw [hact, fix_iff_diag_eq_zero, isQuandleTwoCocycle_iff]
  exact ⟨fun h ↦ ⟨RackTwoCocycle.cocycle, h⟩, fun h ↦ h.2⟩

end TwistedQuandle

end CocycleExt

end Shelf

namespace Quandle

/-- The explicit $2$-cocycle $\phi_4 : R_4 \times R_4 \to \mathbb{Z}/2\mathbb{Z}$ on the
four-element dihedral quandle $R_4 = \mathbb{Z}/4\mathbb{Z}$, equal to $1$ when $y = 1$ and
$x \in \{0, 2\}$ and $0$ otherwise. -/
def dihedralFourCocycle (p : Dihedral 4 × Dihedral 4) : ZMod 2 :=
  if Dihedral.toZMod p.2 = 1 ∧
      (Dihedral.toZMod p.1 = 0 ∨ Dihedral.toZMod p.1 = 2) then 1 else 0

/-- Definitional equality for `Quandle.dihedralFourCocycle`. -/
lemma dihedralFourCocycle_def (p : Dihedral 4 × Dihedral 4) :
    dihedralFourCocycle p =
      if Dihedral.toZMod p.2 = 1 ∧
          (Dihedral.toZMod p.1 = 0 ∨ Dihedral.toZMod p.1 = 2) then 1 else 0 := rfl

/-- Evaluation of `Quandle.dihedralFourCocycle` on `Dihedral.ofZMod` inputs. -/
@[simp, grind =] lemma dihedralFourCocycle_ofZMod (x y : ZMod 4) :
    dihedralFourCocycle (Dihedral.ofZMod x, Dihedral.ofZMod y) =
      if y = 1 ∧ (x = 0 ∨ x = 2) then 1 else 0 := rfl

/-- `Quandle.dihedralFourCocycle` is a rack $2$-cocycle on $R_4$ with coefficients in
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem isRackTwoCocycle_dihedralFourCocycle :
    Shelf.IsRackTwoCocycle dihedralFourCocycle := by
  intro x y z
  obtain ⟨x, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective x
  obtain ⟨y, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective y
  obtain ⟨z, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective z
  simp only [Dihedral.equivZMod_symm_apply, Dihedral.ofZMod_act, dihedralFourCocycle_ofZMod]
  revert x y z; decide

/-- `Quandle.dihedralFourCocycle` vanishes on the diagonal of $R_4$. -/
@[simp, grind =]
theorem dihedralFourCocycle_diag (x : Dihedral 4) : dihedralFourCocycle (x, x) = 0 := by
  obtain ⟨x, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective x
  simp only [Dihedral.equivZMod_symm_apply, dihedralFourCocycle_ofZMod]; revert x; decide

/-- `Quandle.dihedralFourCocycle` is a quandle $2$-cocycle on $R_4$ with coefficients in
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem isQuandleTwoCocycle_dihedralFourCocycle :
    Shelf.IsQuandleTwoCocycle dihedralFourCocycle :=
  ⟨isRackTwoCocycle_dihedralFourCocycle, dihedralFourCocycle_diag⟩

/-- Canonical `Shelf.QuandleTwoCocycle` instance on `Quandle.dihedralFourCocycle`. -/
instance instQuandleTwoCocycleDihedralFourCocycle :
    Shelf.QuandleTwoCocycle dihedralFourCocycle where
  cocycle := isRackTwoCocycle_dihedralFourCocycle
  diag_zero := dihedralFourCocycle_diag

/-- `Quandle.dihedralFourCocycle` is **not** a $2$-coboundary: since $0 \triangleright 1 = 3$ and
$0 \triangleright 3 = 1$ in $R_4$, any coboundary $\delta\gamma$ satisfies
$(\delta\gamma)(0, 1) + (\delta\gamma)(0, 3) = 0$, whereas $\phi_4(0, 1) + \phi_4(0, 3) = 1 \ne 0$
in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem not_isTwoCoboundary_dihedralFourCocycle :
    ¬ Shelf.IsTwoCoboundary dihedralFourCocycle := by
  rintro ⟨γ, hγ⟩
  have h01 := congr_fun hγ (Dihedral.ofZMod 0, Dihedral.ofZMod 1)
  have h03 := congr_fun hγ (Dihedral.ofZMod 0, Dihedral.ofZMod 3)
  have he01 : Dihedral.ofZMod (0 : ZMod 4) ◃ Dihedral.ofZMod 1 = Dihedral.ofZMod 3 :=
    congr_arg Dihedral.ofZMod (by decide)
  have he03 : Dihedral.ofZMod (0 : ZMod 4) ◃ Dihedral.ofZMod 3 = Dihedral.ofZMod 1 :=
    congr_arg Dihedral.ofZMod (by decide)
  simp only [Shelf.twoCoboundary_apply, he01, he03, dihedralFourCocycle_ofZMod] at h01 h03
  have hsum :
      (γ (Dihedral.ofZMod 3) - γ (Dihedral.ofZMod 1)) +
        (γ (Dihedral.ofZMod 1) - γ (Dihedral.ofZMod 3)) = (0 : ZMod 2) := by abel
  rw [h01, h03] at hsum; revert hsum; decide

/-- `Quandle.dihedralFourCocycle` packaged inside
$Z^2_{\mathrm{Q}}(R_4, \mathbb{Z}/2\mathbb{Z})$. -/
def dihedralFourCocycleElem : Shelf.quandleTwoCocycleSubgroup (Dihedral 4) (ZMod 2) :=
  ⟨dihedralFourCocycle, isQuandleTwoCocycle_dihedralFourCocycle⟩

/-- The cohomology class $[\phi_4] \in H^2_{\mathrm{Q}}(R_4, \mathbb{Z}/2\mathbb{Z})$ is nonzero. -/
theorem quandleH2Class_dihedralFourCocycle_ne :
    quandleH2Class (Dihedral 4) (ZMod 2) dihedralFourCocycleElem ≠ 0 := by
  rw [Ne, quandleH2Class_eq_zero_iff_isTwoCoboundary]
  exact not_isTwoCoboundary_dihedralFourCocycle

/-- The second quandle cohomology group $H^2_{\mathrm{Q}}(R_4, \mathbb{Z}/2\mathbb{Z})$ of the
four-element dihedral quandle with $\mathbb{Z}/2\mathbb{Z}$ coefficients is nontrivial. -/
instance instNontrivialQuandleH2DihedralFour :
    Nontrivial (QuandleH2 (Dihedral 4) (ZMod 2)) :=
  ⟨⟨quandleH2Class (Dihedral 4) (ZMod 2) dihedralFourCocycleElem, 0,
    quandleH2Class_dihedralFourCocycle_ne⟩⟩

end Quandle

namespace Shelf

/-- Positive witness for `Shelf.IsRackTwoCocycle` on nontrivial carriers. -/
theorem exists_nontrivial_isRackTwoCocycle :
    ∃ (S A : Type) (instS : Shelf S) (instA : AddCommGroup A) (φ : S × S → A),
      Nontrivial S ∧ Nontrivial A ∧ @IsRackTwoCocycle S A instS instA.toAddCommMonoid φ :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨Quandle.Dihedral 4, ZMod 2, inferInstance, inferInstance, Quandle.dihedralFourCocycle,
    inferInstance, inferInstance, Quandle.isRackTwoCocycle_dihedralFourCocycle⟩

/-- Negative witness for `Shelf.IsRackTwoCocycle` on nontrivial carriers. -/
theorem exists_nontrivial_not_isRackTwoCocycle :
    ∃ (S A : Type) (instS : Shelf S) (instA : AddCommGroup A) (φ : S × S → A),
      Nontrivial S ∧ Nontrivial A ∧ ¬ @IsRackTwoCocycle S A instS instA.toAddCommMonoid φ := by
  refine ⟨Quandle.Dihedral 3, ZMod 2, inferInstance, inferInstance,
    fun p ↦ if Quandle.Dihedral.toZMod p.1 = 0 ∧
      Quandle.Dihedral.toZMod p.2 = 1 then 1 else 0,
    inferInstance, inferInstance, ?_⟩
  intro h
  have h01 := h (Quandle.Dihedral.ofZMod 1) (Quandle.Dihedral.ofZMod 0) (Quandle.Dihedral.ofZMod 1)
  have he01 : Quandle.Dihedral.ofZMod (0 : ZMod 3) ◃ Quandle.Dihedral.ofZMod 1 =
      Quandle.Dihedral.ofZMod 2 := rfl
  have he10 : Quandle.Dihedral.ofZMod (1 : ZMod 3) ◃ Quandle.Dihedral.ofZMod 0 =
      Quandle.Dihedral.ofZMod 2 := rfl
  have he11 : Quandle.Dihedral.ofZMod (1 : ZMod 3) ◃ Quandle.Dihedral.ofZMod 1 =
      Quandle.Dihedral.ofZMod 1 := rfl
  simp only [he01, he10, he11, Quandle.Dihedral.toZMod_ofZMod] at h01
  revert h01; decide

/-- Positive witness for `Shelf.IsQuandleTwoCocycle` on nontrivial carriers. -/
theorem exists_nontrivial_isQuandleTwoCocycle :
    ∃ (S A : Type) (instS : Shelf S) (instA : AddCommGroup A) (φ : S × S → A),
      Nontrivial S ∧ Nontrivial A ∧ @IsQuandleTwoCocycle S A instS instA.toAddCommMonoid φ :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨Quandle.Dihedral 4, ZMod 2, inferInstance, inferInstance, Quandle.dihedralFourCocycle,
    inferInstance, inferInstance, Quandle.isQuandleTwoCocycle_dihedralFourCocycle⟩

/-- Negative witness for `Shelf.IsQuandleTwoCocycle` (a rack $2$-cocycle failing diagonal
normalization) on nontrivial carriers. -/
theorem exists_nontrivial_not_isQuandleTwoCocycle :
    ∃ (S A : Type) (instS : Shelf S) (instA : AddCommGroup A) (φ : S × S → A),
      Nontrivial S ∧ Nontrivial A ∧
        @IsRackTwoCocycle S A instS instA.toAddCommMonoid φ ∧
        ¬ @IsQuandleTwoCocycle S A instS instA.toAddCommMonoid φ := by
  refine ⟨Quandle.Dihedral 3, ZMod 2, inferInstance, inferInstance, fun _ ↦ 1,
    inferInstance, inferInstance, isRackTwoCocycle_const 1, fun h ↦ ?_⟩
  exact one_ne_zero (h.2 (Quandle.Dihedral.ofZMod 0))

/-- Positive witness for a nonzero `Shelf.IsTwoCoboundary` on nontrivial carriers. -/
theorem exists_nontrivial_isTwoCoboundary :
    ∃ (S A : Type) (instS : Shelf S) (instA : AddCommGroup A) (φ : S × S → A),
      Nontrivial S ∧ Nontrivial A ∧ φ ≠ 0 ∧ @IsTwoCoboundary S A instS instA φ := by
  let γ : Quandle.Dihedral 3 → ZMod 2 :=
    fun x ↦ if Quandle.Dihedral.toZMod x = 1 then 1 else 0
  refine ⟨Quandle.Dihedral 3, ZMod 2, inferInstance, inferInstance, twoCoboundary γ,
    inferInstance, inferInstance, ?_, ⟨γ, rfl⟩⟩
  intro h0
  have eval01 := congr_fun h0 (Quandle.Dihedral.ofZMod 0, Quandle.Dihedral.ofZMod 1)
  have he01 : Quandle.Dihedral.ofZMod (0 : ZMod 3) ◃ Quandle.Dihedral.ofZMod 1 =
      Quandle.Dihedral.ofZMod 2 := rfl
  simp only [twoCoboundary_apply, he01, Pi.zero_apply, γ, Quandle.Dihedral.toZMod_ofZMod] at eval01
  revert eval01; decide

/-- Negative witness for `Shelf.IsTwoCoboundary` (a quandle $2$-cocycle that is not a
$2$-coboundary) on nontrivial carriers. -/
theorem exists_nontrivial_not_isTwoCoboundary :
    ∃ (S A : Type) (instS : Shelf S) (instA : AddCommGroup A) (φ : S × S → A),
      Nontrivial S ∧ Nontrivial A ∧
        @IsQuandleTwoCocycle S A instS instA.toAddCommMonoid φ ∧
        ¬ @IsTwoCoboundary S A instS instA φ :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨Quandle.Dihedral 4, ZMod 2, inferInstance, inferInstance, Quandle.dihedralFourCocycle,
    inferInstance, inferInstance, Quandle.isQuandleTwoCocycle_dihedralFourCocycle,
    Quandle.not_isTwoCoboundary_dihedralFourCocycle⟩

end Shelf

end
