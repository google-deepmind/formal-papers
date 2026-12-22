module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Projectivization of Semimodules over Commutative Semifields

This module develops the canonical projective space `Projectivization.SemifieldProjectivization R M`
associated to a semimodule `M` over a commutative semifield `R` (without requiring additive
inverses), together with the field-versus-zerosumfree dichotomy for commutative semifields and the
canonical equivalence bridging `Projectivization.SemifieldProjectivization K V` to Mathlib's
`Projectivization K V` (`ℙ K V`) when `K` is a field and `V` is an additive commutative group.

## Main declarations

* `Projectivization.SemifieldProjectivization.exists_add_eq_zero_or_isZeroSumFree`: every
  commutative semifield either contains an additive inverse of `1` (hence underlies a field) or is
  zero-sum-free.
* `Projectivization.SemifieldProjectivization.toFieldOfAddEqZero`,
  `Projectivization.SemifieldProjectivization.toAddCommGroupOfAddEqZero`: field and additive
  commutative group structures induced by an additive inverse of `1` in a commutative semifield.
* `Projectivization.SemifieldProjectivization.isZeroSumFree_maxTropical_withBot`,
  `Projectivization.SemifieldProjectivization.isZeroSumFree_minTropical_withTop`: tropical additive
  monoids over any linearly ordered type are zero-sum-free.
* `Projectivization.SemifieldProjectivization.setoid`,
  `Projectivization.SemifieldProjectivization`: quotient of `M \ {0}` by the action of `Rˣ`.
* `Projectivization.SemifieldProjectivization.mk`, `mk'`, `rep`, `mk_rep`, `mk_eq_mk_iff`,
  `mk_eq_mk_iff'`, `ind`, `lift`, `submodule`, `submodule_mk`, `submodule_injective`:
  fundamental quotient and rank-1 subsemimodule API.
* `Projectivization.SemifieldProjectivization.Collinear`, `collinear_mk_iff`, `IsCollineation`:
  collinearity via subsemimodule span inclusion and collineation bijections.
* `Projectivization.SemifieldProjectivization.map`, `semilinearMapEquiv`,
  `semilinearMapEquiv_smul_unit`, `semilinearMapEquiv_isCollineation`: maps and collineations
  induced by injective semilinear maps and semilinear equivalences.
* `Projectivization.SemifieldProjectivization.equivProjectivization`,
  `equivProjectivization_collinear_iff`, `equivProjectivization_semilinearMapEquiv`: canonical
  bridge to Mathlib's `ℙ K V` over a field.

## References

* Ayush Kumar Tewari, *Fundamental Theorem of Projective Geometry over Semirings*,
  arXiv:2108.01918 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Semifield dichotomy and tropical zero-sum-freeness -/

namespace SemifieldProjectivization

section Dichotomy

/-- Every commutative semifield either has an additive inverse of `1` (making it a field) or is
zero-sum-free (`a + b = 0 → a = 0 ∧ b = 0`). -/
theorem exists_add_eq_zero_or_isZeroSumFree (R : Type u) [Semifield R] :
    (∃ a : R, 1 + a = 0) ∨ IsZeroSumFree R := by
  by_cases h : ∃ a : R, 1 + a = 0
  · exact Or.inl h
  · right
    refine IsZeroSumFree.of_comm fun {x y} hxy ↦ ?_
    by_contra hx
    have hmul : x⁻¹ * (x + y) = 0 := by rw [hxy, mul_zero]
    rw [mul_add, inv_mul_cancel₀ hx] at hmul
    exact h ⟨x⁻¹ * y, hmul⟩

/-- Construct a `Field` structure on a commutative semifield `R` given `a : R` with `1 + a = 0`,
preserving the existing `CommSemiring` and `Semifield` operations definitionally. -/
@[expose, instance_reducible]
def toFieldOfAddEqZero {R : Type u} [Semifield R] {a : R} (ha : 1 + a = 0) : Field R where
  __ := ‹Semifield R›
  neg x := a * x
  sub x y := x + a * y
  sub_eq_add_neg _ _ := rfl
  zsmul n x := match n with
    | Int.ofNat k => k • x
    | Int.negSucc k => a * ((k + 1) • x)
  zsmul_zero' x := zero_nsmul x
  zsmul_succ' n x := succ_nsmul x n
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by
    calc a * x + x = (1 + a) * x := by rw [add_mul, one_mul, add_comm]
      _ = 0 := by rw [ha, zero_mul]
  qsmul := _
  qsmul_def _ _ := rfl

/-- Construct an `AddCommGroup` structure on a semimodule `M` over a commutative semifield `R`
given `a : R` with `1 + a = 0`, preserving `+` and `0` definitionally. -/
@[expose, instance_reducible]
def toAddCommGroupOfAddEqZero {R : Type u} {M : Type v} [Semifield R] [AddCommMonoid M]
    [Module R M] {a : R} (ha : 1 + a = 0) : AddCommGroup M where
  __ := ‹AddCommMonoid M›
  neg x := a • x
  sub x y := x + a • y
  sub_eq_add_neg _ _ := rfl
  zsmul n x := match n with
    | Int.ofNat k => k • x
    | Int.negSucc k => a • ((k + 1) • x)
  zsmul_zero' x := zero_nsmul x
  zsmul_succ' n x := succ_nsmul x n
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by
    calc a • x + x = (1 + a) • x := by rw [add_smul, one_smul, add_comm]
      _ = 0 := by rw [ha, zero_smul]

/-- The max-plus tropical additive monoid `MaxTropical (WithBot G)` over any linearly ordered type
`G` is zero-sum-free. -/
theorem isZeroSumFree_maxTropical_withBot (G : Type u) [LinearOrder G] :
    IsZeroSumFree (MaxTropical (WithBot G)) := by
  refine IsZeroSumFree.of_comm fun {a b} hab ↦ ?_
  have h0 : MaxTropical.untrop (a + b) = (⊥ : WithBot G) := by
    rw [hab]
    rfl
  rw [MaxTropical.untrop_add] at h0
  exact MaxTropical.untrop_injective (le_antisymm ((le_max_left _ _).trans h0.le) bot_le)

/-- The min-plus tropical additive monoid `MinTropical (WithTop G)` over any linearly ordered type
`G` is zero-sum-free. -/
theorem isZeroSumFree_minTropical_withTop (G : Type u) [LinearOrder G] :
    IsZeroSumFree (MinTropical (WithTop G)) :=
  IsZeroSumFree.of_comm fun hab ↦ (MinTropical.add_eq_zero_iff.mp hab).1

end Dichotomy

/-! ### Projectivization carrier over a commutative semifield -/

section Carrier

variable (R : Type u) (M : Type v) [Semifield R] [AddCommMonoid M] [Module R M]

/-- The scaling equivalence relation on nonzero vectors of an `R`-semimodule `M` over a commutative
semifield `R`: two nonzero vectors are equivalent if one is a unit scalar multiple of the other. -/
def setoid : Setoid { v : M // v ≠ 0 } where
  r v w := ∃ a : Rˣ, a • (w : M) = v
  iseqv :=
    ⟨fun v ↦ ⟨1, one_smul _ _⟩,
     fun ⟨a, ha⟩ ↦ ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩,
     fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [mul_smul, hb, ha]⟩⟩

end Carrier

end SemifieldProjectivization

/-- The projective space associated to a semimodule `M` over a commutative semifield `R`,
constructed as the quotient `(M \ {0}) / Rˣ` of nonzero vectors modulo nonzero scalar
multiplication. -/
def SemifieldProjectivization (R : Type u) (M : Type v) [Semifield R] [AddCommMonoid M]
    [Module R M] : Type v :=
  Quotient (SemifieldProjectivization.setoid R M)

namespace SemifieldProjectivization

section Constructors

/-- Construct a point of `SemifieldProjectivization R M` from a nonzero vector `v : M`. -/
def mk (R : Type u) [Semifield R] {M : Type v} [AddCommMonoid M] [Module R M]
    (v : M) (hv : v ≠ 0) : SemifieldProjectivization R M :=
  Quotient.mk'' ⟨v, hv⟩

/-- Construct a point of `SemifieldProjectivization R M` from a nonzero vector subtype element. -/
def mk' (R : Type u) [Semifield R] {M : Type v} [AddCommMonoid M] [Module R M]
    (v : { v : M // v ≠ 0 }) : SemifieldProjectivization R M :=
  Quotient.mk'' v

end Constructors

section Basic

variable {R : Type u} {M : Type v} [Semifield R] [AddCommMonoid M] [Module R M]

/-- Definitional relation `mk' R v = mk R v.1 v.2`. -/
theorem mk'_eq_mk (v : { v : M // v ≠ 0 }) : mk' R v = mk R v.val v.property := by rfl

/-- Choose a nonzero representative vector of a projective point `p`. -/
noncomputable def rep (p : SemifieldProjectivization R M) : M :=
  Quotient.out p |>.val

/-- The chosen representative `p.rep` of any projective point `p` is nonzero. -/
theorem rep_ne_zero (p : SemifieldProjectivization R M) : p.rep ≠ 0 :=
  (Quotient.out p).property

/-- Forming the projective point of `p.rep` recovers `p`. -/
@[simp]
theorem mk_rep (p : SemifieldProjectivization R M) : mk R p.rep p.rep_ne_zero = p := by
  exact Quotient.out_eq p

/-- Two nonzero vectors represent the same projective point if and only if they differ by a unit
scalar multiple. -/
theorem mk_eq_mk_iff (v w : M) (hv : v ≠ 0) (hw : w ≠ 0) :
    mk R v hv = mk R w hw ↔ ∃ a : Rˣ, a • w = v := by
  exact Quotient.eq''

/-- Two nonzero vectors represent the same projective point if and only if one is a scalar multiple
of the other. -/
theorem mk_eq_mk_iff' (v w : M) (hv : v ≠ 0) (hw : w ≠ 0) :
    mk R v hv = mk R w hw ↔ ∃ a : R, a • w = v := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨(a : R), ha⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hv ha.symm
  exact ⟨Units.mk0 a ha0, ha⟩

/-- Scaling a nonzero vector by a unit produces the same projective point. -/
@[simp]
theorem mk_units_smul (a : Rˣ) (v : M) (hv : v ≠ 0) :
    mk R (a • v) (by rw [Units.smul_def]; exact smul_ne_zero a.ne_zero hv) = mk R v hv :=
  (mk_eq_mk_iff _ _ _ _).2 ⟨a, rfl⟩

/-- Scaling a nonzero vector by a nonzero scalar produces the same projective point. -/
theorem mk_smul_of_ne_zero {a : R} (ha : a ≠ 0) (v : M) (hv : v ≠ 0) :
    mk R (a • v) (smul_ne_zero ha hv) = mk R v hv :=
  (mk_eq_mk_iff' _ _ _ _).2 ⟨a, rfl⟩

/-- There exists a unit scalar sending `v` to `(mk R v hv).rep`. -/
theorem exists_smul_eq_mk_rep (v : M) (hv : v ≠ 0) :
    ∃ a : Rˣ, a • v = (mk R v hv).rep := by
  have h : mk R (mk R v hv).rep (mk R v hv).rep_ne_zero = mk R v hv := mk_rep _
  exact (mk_eq_mk_iff _ _ _ _).1 h

/-- Induction principle on `SemifieldProjectivization R M`. -/
@[elab_as_elim]
theorem ind {P : SemifieldProjectivization R M → Prop}
    (h : ∀ (v : M) (hv : v ≠ 0), P (mk R v hv)) : ∀ p, P p := by
  intro p
  exact Quotient.inductionOn p fun ⟨v, hv⟩ ↦ h v hv

/-- Lift a scalar-invariant function on `{v : M // v ≠ 0}` to `SemifieldProjectivization R M`. -/
def lift {α : Type*} (f : { v : M // v ≠ 0 } → α)
    (hf : ∀ (a b : { v : M // v ≠ 0 }) (t : Rˣ), t • (b : M) = a → f a = f b)
    (p : SemifieldProjectivization R M) : α :=
  Quotient.liftOn' p f fun _ _ ⟨t, ht⟩ ↦ hf _ _ t ht

/-- Evaluation of `SemifieldProjectivization.lift` on `mk R v hv`. -/
@[simp]
theorem lift_mk {α : Type*} (f : { v : M // v ≠ 0 } → α)
    (hf : ∀ (a b : { v : M // v ≠ 0 }) (t : Rˣ), t • (b : M) = a → f a = f b)
    (v : M) (hv : v ≠ 0) :
    lift f hf (mk R v hv) = f ⟨v, hv⟩ := by rfl

/-- The rank-1 subsemimodule `R ∙ p.rep` spanned by a projective point `p`. -/
noncomputable def submodule (p : SemifieldProjectivization R M) : Submodule R M :=
  Submodule.span R {p.rep}

/-- Definitional unfolding of `SemifieldProjectivization.submodule`. -/
theorem submodule_eq (p : SemifieldProjectivization R M) :
    p.submodule = Submodule.span R {p.rep} := by rfl

/-- The subsemimodule associated to `mk R v hv` is `R ∙ v`. -/
@[simp]
theorem submodule_mk (v : M) (hv : v ≠ 0) :
    (mk R v hv).submodule = Submodule.span R {v} := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep (R := R) v hv
  rw [submodule_eq, ← ha]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, Units.smul_def]
    exact Submodule.smul_mem _ (a : R) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨((a⁻¹ : Rˣ) : R), by rw [← Units.smul_def, inv_smul_smul]⟩

/-- Membership of a vector in `(mk R v hv).submodule` means being a scalar multiple of `v`. -/
theorem mem_submodule_mk_iff (v w : M) (hv : v ≠ 0) :
    w ∈ (mk R v hv).submodule ↔ ∃ c : R, c • v = w := by
  rw [submodule_mk, Submodule.mem_span_singleton]

/-- Two projective points are equal if and only if they determine the same subsemimodule. -/
theorem submodule_injective :
    Function.Injective (submodule : SemifieldProjectivization R M → Submodule R M) := by
  intro p q hpq
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  rw [submodule_mk, submodule_mk] at hpq
  have hvmem : v ∈ Submodule.span R {w} := hpq ▸ Submodule.subset_span rfl
  rw [Submodule.mem_span_singleton] at hvmem
  exact (mk_eq_mk_iff' v w hv hw).2 hvmem

/-- Characterization of equality of projective points via their associated subsemimodules. -/
theorem eq_iff_submodule_eq {p q : SemifieldProjectivization R M} :
    p = q ↔ p.submodule = q.submodule :=
  submodule_injective.eq_iff.symm

end Basic

/-! ### Collinearity and collineations -/

section Collinear

variable {R : Type u} {S : Type*} {M : Type v} {N : Type w}
  [Semifield R] [Semifield S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]

/-- Three projective points `p₁, p₂, p₃` satisfy `Collinear p₁ p₂ p₃` if the subsemimodule
`p₁.submodule` lies inside the join `p₂.submodule ⊔ p₃.submodule`. -/
def Collinear (p₁ p₂ p₃ : SemifieldProjectivization R M) : Prop :=
  p₁.submodule ≤ p₂.submodule ⊔ p₃.submodule

/-- Definitional unfolding of `SemifieldProjectivization.Collinear`. -/
theorem collinear_def (p₁ p₂ p₃ : SemifieldProjectivization R M) :
    Collinear p₁ p₂ p₃ = (p₁.submodule ≤ p₂.submodule ⊔ p₃.submodule) := by rfl

/-- Characterization of `Collinear p₁ p₂ p₃` by subsemimodule inclusion. -/
@[simp, grind =]
theorem collinear_iff {p₁ p₂ p₃ : SemifieldProjectivization R M} :
    Collinear p₁ p₂ p₃ ↔ p₁.submodule ≤ p₂.submodule ⊔ p₃.submodule := by rfl

/-- Characterization of `Collinear` on representatives: `mk R u hu` lies in the join of
`mk R v hv` and `mk R w hw` if and only if `u = a • v + b • w` for some `a, b : R`. -/
theorem collinear_mk_iff {u v w : M} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Collinear (mk R u hu) (mk R v hv) (mk R w hw) ↔ ∃ a b : R, a • v + b • w = u := by
  rw [collinear_iff, submodule_mk, submodule_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a, b, hxy⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨a • v, Submodule.mem_span_singleton.2 ⟨a, rfl⟩,
      b • w, Submodule.mem_span_singleton.2 ⟨b, rfl⟩, hab⟩

/-- Symmetry of the second and third arguments of `Collinear`. -/
theorem collinear_swap {p₁ p₂ p₃ : SemifieldProjectivization R M} :
    Collinear p₁ p₂ p₃ ↔ Collinear p₁ p₃ p₂ := by
  simp only [collinear_iff, sup_comm]

/-- Any point `p` is collinear with `p` and any `q`. -/
theorem collinear_self_left (p q : SemifieldProjectivization R M) : Collinear p p q :=
  collinear_iff.2 le_sup_left

/-- Any point `p` is collinear with any `q` and `p`. -/
theorem collinear_self_right (p q : SemifieldProjectivization R M) : Collinear p q p :=
  collinear_iff.2 le_sup_right

/-- `Collinear p q q` holds if and only if `p = q`. -/
theorem collinear_self_iff {p q : SemifieldProjectivization R M} :
    Collinear p q q ↔ p = q := by
  induction p using ind with | h u hu =>
  induction q using ind with | h v hv =>
  rw [collinear_mk_iff, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a + b, by rw [add_smul, hab]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, 0, by rw [zero_smul, add_zero, ha]⟩

/-- A bijection `T : SemifieldProjectivization R M ≃ SemifieldProjectivization S N` is a
collineation if whenever three pairwise distinct points satisfy `Collinear p₁ p₂ p₃`, their images
satisfy `Collinear (T p₁) (T p₂) (T p₃)`. -/
def IsCollineation (T : SemifieldProjectivization R M ≃ SemifieldProjectivization S N) : Prop :=
  ∀ p₁ p₂ p₃ : SemifieldProjectivization R M,
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → Collinear p₁ p₂ p₃ → Collinear (T p₁) (T p₂) (T p₃)

/-- Definitional unfolding of `SemifieldProjectivization.IsCollineation`. -/
theorem isCollineation_def (T : SemifieldProjectivization R M ≃ SemifieldProjectivization S N) :
    IsCollineation T = ∀ p₁ p₂ p₃ : SemifieldProjectivization R M,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → Collinear p₁ p₂ p₃ → Collinear (T p₁) (T p₂) (T p₃) := by
  rfl

/-- Characterization of `SemifieldProjectivization.IsCollineation`. -/
@[simp, grind =]
theorem isCollineation_iff {T : SemifieldProjectivization R M ≃ SemifieldProjectivization S N} :
    IsCollineation T ↔ ∀ p₁ p₂ p₃ : SemifieldProjectivization R M,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → Collinear p₁ p₂ p₃ → Collinear (T p₁) (T p₂) (T p₃) := by
  rfl

/-- A collineation preserves `Collinear p₁ p₂ p₃` for all triples (including degenerate ones). -/
theorem IsCollineation.collinear_all
    {T : SemifieldProjectivization R M ≃ SemifieldProjectivization S N} (hT : IsCollineation T)
    {p₁ p₂ p₃ : SemifieldProjectivization R M} (hc : Collinear p₁ p₂ p₃) :
    Collinear (T p₁) (T p₂) (T p₃) := by
  by_cases h12 : p₁ = p₂
  · subst h12; exact collinear_self_left _ _
  by_cases h13 : p₁ = p₃
  · subst h13; exact collinear_self_right _ _
  by_cases h23 : p₂ = p₃
  · subst h23
    exact absurd (collinear_self_iff.1 hc) h12
  exact hT p₁ p₂ p₃ h12 h13 h23 hc

end Collinear

/-! ### Induced projective maps and semilinear equivalences -/

section Maps

variable {R : Type u} {S : Type*} {T : Type*} {M : Type v} {N : Type w} {P : Type*}
  [Semifield R] [Semifield S] [Semifield T]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [AddCommMonoid P] [Module T P]

/-- The projective map induced by an injective semilinear map `f : M →ₛₗ[σ] N`. -/
def map {σ : R →+* S} (f : M →ₛₗ[σ] N) (hf : Function.Injective f) :
    SemifieldProjectivization R M → SemifieldProjectivization S N :=
  lift
    (fun v ↦ mk S (f v.val) (by simpa only [map_zero] using hf.ne v.property))
    (fun a b t ht ↦ by
      refine (mk_eq_mk_iff' _ _ _ _).2 ⟨σ (t : R), ?_⟩
      rw [Units.smul_def] at ht
      rw [← f.map_smulₛₗ, ht])

/-- Evaluation of `SemifieldProjectivization.map` on `mk R v hv`. -/
@[simp]
theorem map_mk {σ : R →+* S} (f : M →ₛₗ[σ] N) (hf : Function.Injective f) (v : M) (hv : v ≠ 0) :
    map f hf (mk R v hv) = mk S (f v) (by simpa only [map_zero] using hf.ne hv) := by rfl

/-- The identity linear map induces the identity on `SemifieldProjectivization R M`. -/
@[simp]
theorem map_id :
    map (LinearMap.id : M →ₗ[R] M) Function.injective_id = id := by
  ext p
  induction p using ind with | h v hv =>
  rw [map_mk]
  rfl

/-- Functoriality of `SemifieldProjectivization.map` under composition. -/
theorem map_comp {σ : R →+* S} {τ : S →+* T} {γ : R →+* T} [RingHomCompTriple σ τ γ]
    (f : M →ₛₗ[σ] N) (hf : Function.Injective f) (g : N →ₛₗ[τ] P) (hg : Function.Injective g) :
    map (g.comp f) (hg.comp hf) = map g hg ∘ map f hf := by
  ext p
  induction p using ind with | h v hv =>
  simp only [Function.comp_apply, map_mk, LinearMap.comp_apply]

/-- The projective bijection induced by a semilinear equivalence `e : M ≃ₛₗ[σ] N`. -/
def semilinearMapEquiv {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : M ≃ₛₗ[σ] N) : SemifieldProjectivization R M ≃ SemifieldProjectivization S N where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using ind with | h v hv =>
    simp [map_mk]
  right_inv q := by
    induction q using ind with | h w hw =>
    simp [map_mk]

/-- Evaluating `semilinearMapEquiv e` applies `map e.toLinearMap e.injective`. -/
@[simp, grind =]
theorem semilinearMapEquiv_apply {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ]
    [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) (p : SemifieldProjectivization R M) :
    semilinearMapEquiv e p = map e.toLinearMap e.injective p := by rfl

/-- Evaluation of `semilinearMapEquiv e` on `mk R v hv`. -/
theorem semilinearMapEquiv_mk {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ]
    [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) (v : M) (hv : v ≠ 0) :
    semilinearMapEquiv e (mk R v hv) =
      mk S (e v) (by simpa only [map_zero] using e.injective.ne hv) := by
  rw [semilinearMapEquiv_apply, map_mk]
  rfl

/-- The inverse of `semilinearMapEquiv e` is `semilinearMapEquiv e.symm`. -/
@[simp]
theorem semilinearMapEquiv_symm {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ]
    [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) :
    (semilinearMapEquiv e).symm = semilinearMapEquiv e.symm := by rfl

/-- The identity linear equivalence induces the identity projective equivalence. -/
@[simp]
theorem semilinearMapEquiv_refl :
    semilinearMapEquiv (LinearEquiv.refl R M) = Equiv.refl (SemifieldProjectivization R M) := by
  ext p
  rw [semilinearMapEquiv_apply]
  exact congrFun map_id p

/-- Composition law for `semilinearMapEquiv`. -/
theorem semilinearMapEquiv_trans {σ₁₂ : R →+* S} {σ₂₁ : S →+* R} {σ₂₃ : S →+* T}
    {σ₃₂ : T →+* S} {σ₁₃ : R →+* T} {σ₃₁ : T →+* R} [RingHomInvPair σ₁₂ σ₂₁]
    [RingHomInvPair σ₂₁ σ₁₂] [RingHomInvPair σ₂₃ σ₃₂] [RingHomInvPair σ₃₂ σ₂₃]
    [RingHomInvPair σ₁₃ σ₃₁] [RingHomInvPair σ₃₁ σ₁₃] [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    [RingHomCompTriple σ₃₂ σ₂₁ σ₃₁] (e₁ : M ≃ₛₗ[σ₁₂] N) (e₂ : N ≃ₛₗ[σ₂₃] P) :
    semilinearMapEquiv (e₁.trans e₂) =
      (semilinearMapEquiv e₁).trans (semilinearMapEquiv e₂) := by
  ext p
  induction p using ind with | h v hv =>
  simp only [Equiv.trans_apply, semilinearMapEquiv_mk, LinearEquiv.trans_apply]

/-- Pre-composing a semilinear equivalence `e` with scalar multiplication by a nonzero element
`α : Rˣ` induces the same projective bijection. -/
theorem semilinearMapEquiv_smul_unit {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ]
    [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) (α : Rˣ) :
    semilinearMapEquiv ((LinearEquiv.smulOfUnit α (M := M)).trans e) =
      semilinearMapEquiv e := by
  ext p
  induction p using ind with | h v hv =>
  rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk]
  refine (mk_eq_mk_iff' _ _ _ _).2 ⟨σ (α : R), ?_⟩
  change σ (α : R) • e v = e ((α : R) • v)
  exact (e.map_smulₛₗ (α : R) v).symm

/-- Every semilinear equivalence induces a collineation of `SemifieldProjectivization`. -/
theorem semilinearMapEquiv_isCollineation {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ]
    [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) :
    IsCollineation (semilinearMapEquiv e) := by
  intro p₁ p₂ p₃ _ _ _ hc
  induction p₁ using ind with | h u hu =>
  induction p₂ using ind with | h v hv =>
  induction p₃ using ind with | h w hw =>
  rw [collinear_mk_iff] at hc
  rcases hc with ⟨a, b, hab⟩
  rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk, semilinearMapEquiv_mk, collinear_mk_iff]
  refine ⟨σ a, σ b, ?_⟩
  rw [← e.map_smulₛₗ, ← e.map_smulₛₗ, ← e.map_add, hab]

end Maps

/-! ### Canonical bridge to Mathlib's `Projectivization` over fields -/

section FieldBridge

variable {K : Type u} {L : Type*} {V : Type v} {W : Type w}
  [Field K] [Field L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- Canonical equivalence between `SemifieldProjectivization K V` and Mathlib's
`Projectivization K V` (`ℙ K V`) when `K` is a field and `V` is a `K`-vector space. -/
def equivProjectivization : SemifieldProjectivization K V ≃ ℙ K V where
  toFun := lift (fun v ↦ Projectivization.mk K v.val v.property)
    (fun a b t ht ↦ (Projectivization.mk_eq_mk_iff K a.val b.val a.property b.property).2 ⟨t, ht⟩)
  invFun := Projectivization.lift (fun v ↦ mk K v.val v.property)
    (fun a b t ht ↦ (mk_eq_mk_iff' a.val b.val a.property b.property).2 ⟨t, ht.symm⟩)
  left_inv p := by
    induction p using ind with | h v hv =>
    simp only [lift_mk, Projectivization.lift_mk]
  right_inv q := by
    induction q using Projectivization.ind with | h v hv =>
    simp only [Projectivization.lift_mk, lift_mk]

/-- Evaluation of `equivProjectivization` on `mk K v hv`. -/
@[simp]
theorem equivProjectivization_mk (v : V) (hv : v ≠ 0) :
    equivProjectivization (mk K v hv) = Projectivization.mk K v hv := by rfl

/-- Evaluation of `equivProjectivization.symm` on `Projectivization.mk K v hv`. -/
@[simp]
theorem equivProjectivization_symm_mk (v : V) (hv : v ≠ 0) :
    equivProjectivization.symm (Projectivization.mk K v hv) = mk K v hv := by rfl

/-- The bridge `equivProjectivization` preserves associated 1-dimensional subspaces. -/
theorem equivProjectivization_submodule (p : SemifieldProjectivization K V) :
    (equivProjectivization p).submodule = p.submodule := by
  induction p using ind with | h v hv =>
  rw [equivProjectivization_mk, Projectivization.submodule_mk, submodule_mk]

/-- Under `equivProjectivization`, `Collinear p₁ p₂ p₃` matches membership in
`Projectivization.joinLine`. -/
theorem equivProjectivization_collinear_iff (p₁ p₂ p₃ : SemifieldProjectivization K V) :
    Collinear p₁ p₂ p₃ ↔
      equivProjectivization p₁ ∈
        Projectivization.joinLine (equivProjectivization p₂) (equivProjectivization p₃) := by
  induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  induction p₃ using ind with | h v₃ hv₃ =>
  rw [collinear_iff, submodule_mk, submodule_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
    equivProjectivization_mk, equivProjectivization_mk, equivProjectivization_mk,
    ← Projectivization.Subspace.mem_submodule_iff _ hv₁, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk]

/-- The bridge `equivProjectivization` intertwines `semilinearMapEquiv` with
`Projectivization.semilinearMapEquiv`. -/
theorem equivProjectivization_semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W)
    (p : SemifieldProjectivization K V) :
    equivProjectivization (semilinearMapEquiv e p) =
      Projectivization.semilinearMapEquiv e (equivProjectivization p) := by
  induction p using ind with | h v hv =>
  rw [semilinearMapEquiv_mk, equivProjectivization_mk, equivProjectivization_mk,
    Projectivization.semilinearMapEquiv_mk]

end FieldBridge

/-! ### Non-vacuity witnesses over tropical and Boolean semifields -/

section Witnesses

/-- Inhabitation and nontriviality witness: the tropical projective plane over
`MaxTropical (WithBot ℝ)` has distinct points `e₀`, `e₁` with their sum strictly collinear with
them. -/
theorem exists_tropical_projective_plane_collinear_witness :
    let T := MaxTropical (WithBot ℝ)
    ∃ p₁ p₂ p₃ : SemifieldProjectivization T (Fin 3 → T),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ Collinear p₁ p₂ p₃ := by
  dsimp only
  let T := MaxTropical (WithBot ℝ)
  let e₀ : Fin 3 → T := ![1, 0, 0]
  let e₁ : Fin 3 → T := ![0, 1, 0]
  let e₀₁ : Fin 3 → T := ![1, 1, 0]
  have h0 : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h1 : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have h01 : e₀₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨mk T e₀₁ h01, mk T e₀ h0, mk T e₁ h1, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 h
    have h1eq := congrFun ha 1
    simp [e₀, e₀₁] at h1eq
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 h
    have h0eq := congrFun ha 0
    simp [e₁, e₀₁] at h0eq
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 h
    have h0eq := congrFun ha 0
    simp [e₀, e₁] at h0eq
  · rw [collinear_mk_iff]
    refine ⟨1, 1, ?_⟩
    ext i
    fin_cases i <;> simp [e₀, e₁, e₀₁]

/-- Non-collinearity witness: the third standard basis point of the tropical projective plane does
not lie in the join of the first two. -/
theorem exists_tropical_projective_plane_noncollinear_witness :
    let T := MaxTropical (WithBot ℝ)
    ∃ p₁ p₂ p₃ : SemifieldProjectivization T (Fin 3 → T),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ ¬ Collinear p₁ p₂ p₃ := by
  dsimp only
  let T := MaxTropical (WithBot ℝ)
  let e₀ : Fin 3 → T := ![1, 0, 0]
  let e₁ : Fin 3 → T := ![0, 1, 0]
  let e₂ : Fin 3 → T := ![0, 0, 1]
  have h0 : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h1 : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have h2 : e₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  refine ⟨mk T e₂ h2, mk T e₀ h0, mk T e₁ h1, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 h
    have h2eq := congrFun ha 2
    simp [e₀, e₂] at h2eq
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 h
    have h2eq := congrFun ha 2
    simp [e₁, e₂] at h2eq
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 h
    have h0eq := congrFun ha 0
    simp [e₀, e₁] at h0eq
  · rw [collinear_mk_iff]
    rintro ⟨a, b, hab⟩
    have h2eq := congrFun hab 2
    simp [e₀, e₁, e₂] at h2eq

end Witnesses

end SemifieldProjectivization

end Projectivization
