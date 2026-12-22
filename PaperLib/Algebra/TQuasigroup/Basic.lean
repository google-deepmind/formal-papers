module

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Left/Right Quasigroups, Birkhoff Equational Quasigroups, Medial Magmas, and T-Quasigroups

Foundational theory of left and right quasigroups, Birkhoff's six equational quasigroup
identities, medial and idempotent magmas/quasigroups, diagonal-division characterizations of left
and right identity elements, affine operations and T-quasigroups over abelian groups, the
Toyoda--Bruck mediality criterion, loop associativity of T-quasigroups, and `[Nontrivial]`
separating witnesses.

## Main declarations

- `AddEquiv.toAddEnd`, `AddEquiv.iterate_eq_end_pow`, `AddEquiv.toAddEnd_mul_symm`,
  `AddEquiv.symm_mul_toAddEnd`, `AddEquiv.iterate_comm_of_comm`, `AddEquiv.symm_comm_of_comm`:
  helper lemmas bridging additive automorphism iterations and `AddMonoid.End` powers.
- `Quasigroup.IsLeftQuasigroup`, `Quasigroup.IsRightQuasigroup`, `Quasigroup.isLeftQuasigroup`,
  `Quasigroup.isRightQuasigroup`, `Quasigroup.ofLeftRight`: left/right quasigroups and
  equivalence with `Quasigroup`.
- `Quasigroup.IsBirkhoffEquational`, `Quasigroup.isBirkhoffEquational`, `Quasigroup.ofBirkhoff`:
  Birkhoff's six equational quasigroup identities and equivalence with `Quasigroup`.
- `Quasigroup.IsMedial`, `Quasigroup.isMedial_prod`, `Quasigroup.IsIdempotent`,
  `Quasigroup.isIdempotent_prod`: mediality, idempotence, and preservation under direct products.
- `Quasigroup.hasLeftIdentity_iff_rdiv_diag_const`,
  `Quasigroup.hasRightIdentity_iff_ldiv_diag_const`, `Quasigroup.hasIdentity_iff_diag_const`:
  diagonal-division characterizations of left, right, and two-sided identity elements.
- `Quasigroup.IsAffineOp`, `Quasigroup.IsTQuasigroup`, `Quasigroup.ofIsAffineOp`,
  `Quasigroup.ofIsTQuasigroup`, `Quasigroup.isAffineOp_isMedial_iff`,
  `Quasigroup.isAffineOp_isIdempotent_iff`, `Quasigroup.isTQuasigroup_mul_assoc_of_hasIdentity`,
  `Quasigroup.isTQuasigroup_mul_assoc_of_loop`: affine operations, unbundled T-quasigroups,
  mediality, idempotence, and associativity of T-quasigroups with a two-sided identity.
- `TQuasigroup`, `TQuasigroup.of`, `TQuasigroup.equiv`, `TQuasigroup.card_tQuasigroup`,
  `TQuasigroup.instQuasigroup`, `TQuasigroup.isTQuasigroup_tQuasigroup`,
  `TQuasigroup.isMedial_tQuasigroup_iff`, `TQuasigroup.isMedial_tQuasigroup_iff_end`,
  `TQuasigroup.isIdempotent_tQuasigroup_iff`: bundled T-quasigroup carrier over an abelian group,
  its quasigroup structure, mediality criteria, and idempotence characterization.
- `TQuasigroup.exists_nontrivial_medial_tQuasigroup`,
  `TQuasigroup.exists_nontrivial_rightIdentity_not_leftIdentity`,
  `TQuasigroup.exists_nontrivial_nonMedial_tQuasigroup`,
  `TQuasigroup.exists_nontrivial_isIdempotent_tQuasigroup`,
  `Quasigroup.not_isTQuasigroup_commLoop6`: nontrivial separating witnesses.

## References

* V. A. Shcherbacov, *Schröder T-quasigroups*, arXiv:2206.12844 (2022) (source licensed under
  CC0 1.0).
-/

@[expose] public section

/-! ### Endomorphism and Iteration Bridges for Additive Automorphisms -/

namespace AddEquiv

section EndBridge

variable {Q : Type*} [AddZeroClass Q]

/-- View an additive automorphism `φ : Q ≃+ Q` as an element of the endomorphism monoid
`AddMonoid.End Q`. -/
def toAddEnd (φ : Q ≃+ Q) : AddMonoid.End Q :=
  (AddMonoid.End.equiv Q).symm φ.toAddMonoidHom

/-- Definitional unfolding of `AddEquiv.toAddEnd`. -/
theorem toAddEnd_def (φ : Q ≃+ Q) :
    φ.toAddEnd = (AddMonoid.End.equiv Q).symm φ.toAddMonoidHom :=
  rfl

@[simp, grind =]
theorem toAddEnd_apply (φ : Q ≃+ Q) (x : Q) : φ.toAddEnd x = φ x :=
  rfl

@[simp]
theorem toAddEnd_one : (AddEquiv.refl Q).toAddEnd = 1 :=
  rfl

@[simp]
theorem toAddEnd_trans (φ ψ : Q ≃+ Q) :
    (φ.trans ψ).toAddEnd = ψ.toAddEnd * φ.toAddEnd :=
  rfl

/-- Evaluating the `n`-th iterate of an additive automorphism `φ : Q ≃+ Q` agrees with
evaluating the `n`-th power of `φ.toAddEnd` in `AddMonoid.End Q`. -/
theorem iterate_eq_end_pow (φ : Q ≃+ Q) (n : ℕ) (x : Q) :
    (φ^[n]) x = (φ.toAddEnd ^ n) x := by
  rw [AddMonoid.End.coe_pow]
  rfl

/-- Right-inverse cancellation in `AddMonoid.End Q` for an additive automorphism `φ : Q ≃+ Q`. -/
@[simp]
theorem toAddEnd_mul_symm (φ : Q ≃+ Q) : φ.toAddEnd * φ.symm.toAddEnd = 1 := by
  ext x
  exact φ.apply_symm_apply x

/-- Left-inverse cancellation in `AddMonoid.End Q` for an additive automorphism `φ : Q ≃+ Q`. -/
@[simp]
theorem symm_mul_toAddEnd (φ : Q ≃+ Q) : φ.symm.toAddEnd * φ.toAddEnd = 1 := by
  ext x
  exact φ.symm_apply_apply x

/-- If two additive automorphisms `φ, ψ : Q ≃+ Q` commute pointwise, then all of their natural
number iterates commute pointwise. -/
theorem iterate_comm_of_comm {φ ψ : Q ≃+ Q} (h : ∀ x : Q, φ (ψ x) = ψ (φ x))
    (m n : ℕ) (x : Q) : (φ^[m]) ((ψ^[n]) x) = (ψ^[n]) ((φ^[m]) x) := by
  have hcomm : Commute φ.toAddEnd ψ.toAddEnd := by
    ext z
    exact h z
  rw [iterate_eq_end_pow, iterate_eq_end_pow]
  exact congrFun (congrArg DFunLike.coe (hcomm.pow_pow m n)) x

/-- If two additive automorphisms `φ, ψ : Q ≃+ Q` commute pointwise, then `φ.symm` commutes
pointwise with `ψ`. -/
theorem symm_comm_of_comm {φ ψ : Q ≃+ Q} (h : ∀ x : Q, φ (ψ x) = ψ (φ x)) (x : Q) :
    φ.symm (ψ x) = ψ (φ.symm x) := by
  apply φ.injective
  rw [φ.apply_symm_apply, h, φ.apply_symm_apply]

end EndBridge

end AddEquiv

/-! ### Left/Right Quasigroups and Birkhoff's Equational Identities -/

namespace Quasigroup

/-- A magma `(Q, *)` is a **left quasigroup** if every equation `a * x = b` has a unique
solution `x : Q`. -/
def IsLeftQuasigroup (Q : Type*) [Mul Q] : Prop :=
  ∀ a b : Q, ∃! x : Q, a * x = b

/-- Definitional unfolding of `Quasigroup.IsLeftQuasigroup`. -/
theorem isLeftQuasigroup_def (Q : Type*) [Mul Q] :
    IsLeftQuasigroup Q = (∀ a b : Q, ∃! x : Q, a * x = b) :=
  rfl

/-- A magma `(Q, *)` is a **right quasigroup** if every equation `y * a = b` has a unique
solution `y : Q`. -/
def IsRightQuasigroup (Q : Type*) [Mul Q] : Prop :=
  ∀ a b : Q, ∃! y : Q, y * a = b

/-- Definitional unfolding of `Quasigroup.IsRightQuasigroup`. -/
theorem isRightQuasigroup_def (Q : Type*) [Mul Q] :
    IsRightQuasigroup Q = (∀ a b : Q, ∃! y : Q, y * a = b) :=
  rfl

section LeftRight

variable {Q : Type*} [Mul Q]

/-- Equational characterization of `Quasigroup.IsLeftQuasigroup`. -/
@[simp, grind =]
theorem isLeftQuasigroup_iff :
    IsLeftQuasigroup Q ↔ ∀ a b : Q, ∃! x : Q, a * x = b :=
  Iff.rfl

/-- Equational characterization of `Quasigroup.IsRightQuasigroup`. -/
@[simp, grind =]
theorem isRightQuasigroup_iff :
    IsRightQuasigroup Q ↔ ∀ a b : Q, ∃! y : Q, y * a = b :=
  Iff.rfl

/-- Construct a `Quasigroup Q` sharing the existing `Mul Q` instance from proofs that `Q` is
both a left quasigroup and a right quasigroup. -/
@[instance_reducible]
noncomputable def ofLeftRight (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q) :
    Quasigroup Q where
  ldiv a b := (hL a b).choose
  rdiv b a := (hR a b).choose
  mul_ldiv_cancel a b := (hL a b).choose_spec.1
  ldiv_mul_cancel a b := ((hL a (a * b)).choose_spec.2 b rfl).symm
  rdiv_mul_cancel b a := (hR a b).choose_spec.1
  mul_rdiv_cancel a b := ((hR b (a * b)).choose_spec.2 a rfl).symm

/-- Specification of left division in `Quasigroup.ofLeftRight`: `a * ldiv a b = b`. -/
theorem ofLeftRight_ldiv_spec (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q) (a b : Q) :
    a * @Quasigroup.ldiv Q (ofLeftRight hL hR) a b = b :=
  (hL a b).choose_spec.1

/-- Uniqueness of left division in `Quasigroup.ofLeftRight`. -/
theorem ofLeftRight_ldiv_eq (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q)
    {a b z : Q} (hz : a * z = b) :
    @Quasigroup.ldiv Q (ofLeftRight hL hR) a b = z :=
  ((hL a b).choose_spec.2 z hz).symm

/-- Equivalence characterizing left division in `Quasigroup.ofLeftRight`. -/
theorem ofLeftRight_ldiv_eq_iff (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q)
    {a b z : Q} :
    @Quasigroup.ldiv Q (ofLeftRight hL hR) a b = z ↔ a * z = b :=
  ⟨fun h ↦ by rw [← h]; exact ofLeftRight_ldiv_spec hL hR a b, ofLeftRight_ldiv_eq hL hR⟩

/-- Specification of right division in `Quasigroup.ofLeftRight`: `rdiv b a * a = b`. -/
theorem ofLeftRight_rdiv_spec (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q) (a b : Q) :
    @Quasigroup.rdiv Q (ofLeftRight hL hR) b a * a = b :=
  (hR a b).choose_spec.1

/-- Uniqueness of right division in `Quasigroup.ofLeftRight`. -/
theorem ofLeftRight_rdiv_eq (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q)
    {a b z : Q} (hz : z * a = b) :
    @Quasigroup.rdiv Q (ofLeftRight hL hR) b a = z :=
  ((hR a b).choose_spec.2 z hz).symm

/-- Equivalence characterizing right division in `Quasigroup.ofLeftRight`. -/
theorem ofLeftRight_rdiv_eq_iff (hL : IsLeftQuasigroup Q) (hR : IsRightQuasigroup Q)
    {a b z : Q} :
    @Quasigroup.rdiv Q (ofLeftRight hL hR) b a = z ↔ z * a = b :=
  ⟨fun h ↦ by rw [← h]; exact ofLeftRight_rdiv_spec hL hR a b, ofLeftRight_rdiv_eq hL hR⟩

end LeftRight

/-- Every `Quasigroup` is a left quasigroup. -/
theorem isLeftQuasigroup {Q : Type*} [Quasigroup Q] : IsLeftQuasigroup Q :=
  fun a b ↦ ⟨ldiv a b, mul_ldiv_cancel a b, fun x hx ↦ by rw [← hx, ldiv_mul_cancel]⟩

/-- Every `Quasigroup` is a right quasigroup. -/
theorem isRightQuasigroup {Q : Type*} [Quasigroup Q] : IsRightQuasigroup Q :=
  fun a b ↦ ⟨rdiv b a, rdiv_mul_cancel b a, fun y hy ↦ by rw [← hy, mul_rdiv_cancel]⟩

/-- **Birkhoff's six equational quasigroup identities** on a magma `(Q, *)` equipped with
left and right division operations `ldiv` and `rdiv`. -/
def IsBirkhoffEquational (Q : Type*) [Mul Q] (ldiv rdiv : Q → Q → Q) : Prop :=
  (∀ x y : Q, x * ldiv x y = y) ∧
    (∀ x y : Q, rdiv y x * x = y) ∧
    (∀ x y : Q, ldiv x (x * y) = y) ∧
    (∀ x y : Q, rdiv (y * x) x = y) ∧
    (∀ x y : Q, rdiv x (ldiv y x) = y) ∧
    (∀ x y : Q, ldiv (rdiv x y) x = y)

/-- Definitional unfolding of `Quasigroup.IsBirkhoffEquational`. -/
theorem isBirkhoffEquational_def (Q : Type*) [Mul Q] (ldiv rdiv : Q → Q → Q) :
    IsBirkhoffEquational Q ldiv rdiv =
      ((∀ x y : Q, x * ldiv x y = y) ∧
        (∀ x y : Q, rdiv y x * x = y) ∧
        (∀ x y : Q, ldiv x (x * y) = y) ∧
        (∀ x y : Q, rdiv (y * x) x = y) ∧
        (∀ x y : Q, rdiv x (ldiv y x) = y) ∧
        (∀ x y : Q, ldiv (rdiv x y) x = y)) :=
  rfl

section Birkhoff

variable {Q : Type*} [Mul Q]

/-- Equational characterization of `Quasigroup.IsBirkhoffEquational`. -/
@[simp, grind =]
theorem isBirkhoffEquational_iff (ldiv rdiv : Q → Q → Q) :
    IsBirkhoffEquational Q ldiv rdiv ↔
      (∀ x y : Q, x * ldiv x y = y) ∧
        (∀ x y : Q, rdiv y x * x = y) ∧
        (∀ x y : Q, ldiv x (x * y) = y) ∧
        (∀ x y : Q, rdiv (y * x) x = y) ∧
        (∀ x y : Q, rdiv x (ldiv y x) = y) ∧
        (∀ x y : Q, ldiv (rdiv x y) x = y) :=
  Iff.rfl

/-- Construct a `Quasigroup Q` instance from operations `ldiv`, `rdiv` satisfying Birkhoff's
six equational identities, sharing the existing `Mul Q` instance. -/
@[instance_reducible]
def ofBirkhoff {ldiv rdiv : Q → Q → Q} (h : IsBirkhoffEquational Q ldiv rdiv) :
    Quasigroup Q where
  ldiv := ldiv
  rdiv := rdiv
  mul_ldiv_cancel := h.1
  ldiv_mul_cancel := h.2.2.1
  rdiv_mul_cancel x y := h.2.1 y x
  mul_rdiv_cancel x y := h.2.2.2.1 y x

@[simp]
theorem ofBirkhoff_ldiv {ldiv rdiv : Q → Q → Q} (h : IsBirkhoffEquational Q ldiv rdiv)
    (x y : Q) : @Quasigroup.ldiv Q (ofBirkhoff h) x y = ldiv x y :=
  rfl

@[simp]
theorem ofBirkhoff_rdiv {ldiv rdiv : Q → Q → Q} (h : IsBirkhoffEquational Q ldiv rdiv)
    (x y : Q) : @Quasigroup.rdiv Q (ofBirkhoff h) x y = rdiv x y :=
  rfl

end Birkhoff

/-- Every `Quasigroup` satisfies all six of Birkhoff's equational quasigroup identities. -/
theorem isBirkhoffEquational {Q : Type*} [Quasigroup Q] :
    IsBirkhoffEquational Q Quasigroup.ldiv Quasigroup.rdiv :=
  ⟨mul_ldiv_cancel, fun x y ↦ rdiv_mul_cancel y x, ldiv_mul_cancel,
    fun x y ↦ mul_rdiv_cancel y x,
    fun x y ↦ rdiv_eq_iff.mpr (mul_ldiv_cancel y x),
    fun x y ↦ ldiv_eq_iff.mpr (rdiv_mul_cancel x y)⟩

/-! ### Mediality, Idempotence, Products, and Diagonal Identity Characterizations -/

/-- A magma `(Q, *)` is **medial** (or entropic) if `(x * y) * (u * v) = (x * u) * (y * v)` for
all `x, y, u, v : Q`. -/
def IsMedial (Q : Type*) [Mul Q] : Prop :=
  ∀ x y u v : Q, (x * y) * (u * v) = (x * u) * (y * v)

/-- Definitional unfolding of `Quasigroup.IsMedial`. -/
theorem isMedial_def (Q : Type*) [Mul Q] :
    IsMedial Q = (∀ x y u v : Q, (x * y) * (u * v) = (x * u) * (y * v)) :=
  rfl

/-- A magma `(Q, *)` is **idempotent** if `x * x = x` for all `x : Q`. -/
def IsIdempotent (Q : Type*) [Mul Q] : Prop :=
  ∀ x : Q, x * x = x

/-- Definitional unfolding of `Quasigroup.IsIdempotent`. -/
theorem isIdempotent_def (Q : Type*) [Mul Q] :
    IsIdempotent Q = (∀ x : Q, x * x = x) :=
  rfl

section MedialIdempotent

variable {Q : Type*} [Mul Q]

/-- Equational characterization of `Quasigroup.IsMedial`. -/
@[simp, grind =]
theorem isMedial_iff :
    IsMedial Q ↔ ∀ x y u v : Q, (x * y) * (u * v) = (x * u) * (y * v) :=
  Iff.rfl

/-- Equational characterization of `Quasigroup.IsIdempotent`. -/
@[simp, grind =]
theorem isIdempotent_iff : IsIdempotent Q ↔ ∀ x : Q, x * x = x :=
  Iff.rfl

end MedialIdempotent

/-- The direct product of two medial magmas is medial. -/
theorem isMedial_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsMedial Q₁) (h₂ : IsMedial Q₂) : IsMedial (Q₁ × Q₂) :=
  fun x y u v ↦ Prod.ext (h₁ x.1 y.1 u.1 v.1) (h₂ x.2 y.2 u.2 v.2)

/-- The direct product of two idempotent magmas is idempotent. -/
theorem isIdempotent_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsIdempotent Q₁) (h₂ : IsIdempotent Q₂) : IsIdempotent (Q₁ × Q₂) :=
  fun x ↦ Prod.ext (h₁ x.1) (h₂ x.2)

section DiagonalIdentity

variable {Q : Type*} [Quasigroup Q] [Nonempty Q]

/-- A nonempty quasigroup `Q` admits a left identity element if and only if the right-division
diagonal `rdiv x x` is constant on `Q`. -/
theorem hasLeftIdentity_iff_rdiv_diag_const :
    (∃ e : Q, ∀ x : Q, e * x = x) ↔ ∀ x y : Q, Quasigroup.rdiv x x = Quasigroup.rdiv y y := by
  constructor
  · rintro ⟨e, he⟩ x y
    rw [rdiv_eq_iff.mpr (he x), rdiv_eq_iff.mpr (he y)]
  · intro h
    obtain ⟨y₀⟩ := ‹Nonempty Q›
    refine ⟨Quasigroup.rdiv y₀ y₀, fun x ↦ ?_⟩
    rw [h y₀ x, rdiv_mul_cancel]

/-- A nonempty quasigroup `Q` admits a right identity element if and only if the left-division
diagonal `ldiv x x` is constant on `Q`. -/
theorem hasRightIdentity_iff_ldiv_diag_const :
    (∃ e : Q, ∀ x : Q, x * e = x) ↔ ∀ x y : Q, Quasigroup.ldiv x x = Quasigroup.ldiv y y := by
  constructor
  · rintro ⟨e, he⟩ x y
    rw [ldiv_eq_iff.mpr (he x), ldiv_eq_iff.mpr (he y)]
  · intro h
    obtain ⟨y₀⟩ := ‹Nonempty Q›
    refine ⟨Quasigroup.ldiv y₀ y₀, fun x ↦ ?_⟩
    rw [h y₀ x, mul_ldiv_cancel]

/-- A nonempty quasigroup `Q` admits a two-sided identity element if and only if both
diagonal divisions `rdiv x x` and `ldiv x x` are constant on `Q`. -/
theorem hasIdentity_iff_diag_const :
    (∃ e : Q, (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * e = x)) ↔
      (∀ x y : Q, Quasigroup.rdiv x x = Quasigroup.rdiv y y) ∧
        (∀ x y : Q, Quasigroup.ldiv x x = Quasigroup.ldiv y y) := by
  constructor
  · rintro ⟨e, hl, hr⟩
    exact ⟨hasLeftIdentity_iff_rdiv_diag_const.mp ⟨e, hl⟩,
      hasRightIdentity_iff_ldiv_diag_const.mp ⟨e, hr⟩⟩
  · rintro ⟨hr, hl⟩
    obtain ⟨eL, heL⟩ := hasLeftIdentity_iff_rdiv_diag_const.mpr hr
    obtain ⟨eR, heR⟩ := hasRightIdentity_iff_ldiv_diag_const.mpr hl
    have heq : eL = eR := (heR eL).symm.trans (heL eR)
    exact ⟨eL, heL, heq ▸ heR⟩

end DiagonalIdentity

/-! ### Affine Operations and Unbundled T-Quasigroups -/

section AffinePredicates

/-- A multiplication on an additive commutative group `(Q, +)` is **affine** (of T-quasigroup form)
with automorphisms `φ, ψ : Q ≃+ Q` and shift `a : Q` if `x * y = φ x + ψ y + a` for all
`x, y : Q`. -/
def IsAffineOp {Q : Type*} [Mul Q] [AddCommGroup Q] (φ ψ : Q ≃+ Q) (a : Q) : Prop :=
  ∀ x y : Q, x * y = φ x + ψ y + a

/-- Definitional unfolding of `Quasigroup.IsAffineOp`. -/
theorem isAffineOp_def {Q : Type*} [Mul Q] [AddCommGroup Q] (φ ψ : Q ≃+ Q) (a : Q) :
    IsAffineOp φ ψ a = (∀ x y : Q, x * y = φ x + ψ y + a) :=
  rfl

/-- Equational characterization of `Quasigroup.IsAffineOp`. -/
@[simp, grind =]
theorem isAffineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q] (φ ψ : Q ≃+ Q) (a : Q) :
    IsAffineOp φ ψ a ↔ ∀ x y : Q, x * y = φ x + ψ y + a :=
  Iff.rfl

/-- A magma `(Q, *)` is a **T-quasigroup** if `Q` admits an abelian group structure `(Q, +)`,
automorphisms `φ, ψ ∈ Aut(Q, +)`, and an element `a : Q` such that `x * y = φ x + ψ y + a` for
all `x, y : Q`. -/
def IsTQuasigroup (Q : Type*) [Mul Q] : Prop :=
  ∃ (grp : AddCommGroup Q) (φ ψ : @AddEquiv Q Q grp.toAdd grp.toAdd) (a : Q),
    @IsAffineOp Q _ grp φ ψ a

/-- Definitional unfolding of `Quasigroup.IsTQuasigroup`. -/
theorem isTQuasigroup_def (Q : Type*) [Mul Q] :
    IsTQuasigroup Q =
      ∃ (grp : AddCommGroup Q) (φ ψ : @AddEquiv Q Q grp.toAdd grp.toAdd) (a : Q),
        @IsAffineOp Q _ grp φ ψ a :=
  rfl

/-- Equational characterization of `Quasigroup.IsTQuasigroup`. -/
@[simp, grind =]
theorem isTQuasigroup_iff {Q : Type*} [Mul Q] :
    IsTQuasigroup Q ↔
      ∃ (grp : AddCommGroup Q) (φ ψ : @AddEquiv Q Q grp.toAdd grp.toAdd) (a : Q),
        @IsAffineOp Q _ grp φ ψ a :=
  Iff.rfl

/-- Every affine operation `x * y = φ x + ψ y + a` on an abelian group is a left quasigroup. -/
theorem isAffineOp_isLeftQuasigroup {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} {a : Q} (h : IsAffineOp φ ψ a) : IsLeftQuasigroup Q := by
  rw [isAffineOp_iff] at h
  intro x b
  refine ⟨ψ.symm (b - φ x - a), ?_, ?_⟩
  · dsimp only
    rw [h, ψ.apply_symm_apply]
    abel
  · intro y hy
    apply ψ.injective
    rw [ψ.apply_symm_apply, ← hy, h]
    abel

/-- Every affine operation `x * y = φ x + ψ y + a` on an abelian group is a right quasigroup. -/
theorem isAffineOp_isRightQuasigroup {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} {a : Q} (h : IsAffineOp φ ψ a) : IsRightQuasigroup Q := by
  rw [isAffineOp_iff] at h
  intro y b
  refine ⟨φ.symm (b - ψ y - a), ?_, ?_⟩
  · dsimp only
    rw [h, φ.apply_symm_apply]
    abel
  · intro x hx
    apply φ.injective
    rw [φ.apply_symm_apply, ← hx, h]
    abel

/-- Explicit `Quasigroup Q` structure on a magma `(Q, *)` satisfying `IsAffineOp φ ψ a`, sharing
the existing `Mul Q` instance. -/
@[instance_reducible]
def ofIsAffineOp {Q : Type*} [Mul Q] [AddCommGroup Q] {φ ψ : Q ≃+ Q} {a : Q}
    (h : IsAffineOp φ ψ a) : Quasigroup Q where
  ldiv x z := ψ.symm (z - φ x - a)
  rdiv z y := φ.symm (z - ψ y - a)
  mul_ldiv_cancel x z := by
    rw [isAffineOp_iff] at h
    rw [h, ψ.apply_symm_apply]
    abel
  ldiv_mul_cancel x y := by
    rw [isAffineOp_iff] at h
    rw [h]
    have hsub : φ x + ψ y + a - φ x - a = ψ y := by abel
    rw [hsub, ψ.symm_apply_apply]
  rdiv_mul_cancel z y := by
    rw [isAffineOp_iff] at h
    rw [h, φ.apply_symm_apply]
    abel
  mul_rdiv_cancel x y := by
    rw [isAffineOp_iff] at h
    rw [h]
    have hsub : φ x + ψ y + a - ψ y - a = φ x := by abel
    rw [hsub, φ.symm_apply_apply]

@[simp]
theorem ofIsAffineOp_ldiv {Q : Type*} [Mul Q] [AddCommGroup Q] {φ ψ : Q ≃+ Q} {a : Q}
    (h : IsAffineOp φ ψ a) (x z : Q) :
    @Quasigroup.ldiv Q (ofIsAffineOp h) x z = ψ.symm (z - φ x - a) :=
  rfl

@[simp]
theorem ofIsAffineOp_rdiv {Q : Type*} [Mul Q] [AddCommGroup Q] {φ ψ : Q ≃+ Q} {a : Q}
    (h : IsAffineOp φ ψ a) (z y : Q) :
    @Quasigroup.rdiv Q (ofIsAffineOp h) z y = φ.symm (z - ψ y - a) :=
  rfl

/-- Every unbundled T-quasigroup is a left quasigroup. -/
theorem isTQuasigroup_isLeftQuasigroup {Q : Type*} [Mul Q] (h : IsTQuasigroup Q) :
    IsLeftQuasigroup Q := by
  obtain ⟨grp, φ, ψ, a, ha⟩ := h
  let _ := grp
  exact isAffineOp_isLeftQuasigroup ha

/-- Every unbundled T-quasigroup is a right quasigroup. -/
theorem isTQuasigroup_isRightQuasigroup {Q : Type*} [Mul Q] (h : IsTQuasigroup Q) :
    IsRightQuasigroup Q := by
  obtain ⟨grp, φ, ψ, a, ha⟩ := h
  let _ := grp
  exact isAffineOp_isRightQuasigroup ha

/-- Every unbundled T-quasigroup `(Q, *)` carries a `Quasigroup Q` structure sharing `Mul Q`. -/
@[instance_reducible]
noncomputable def ofIsTQuasigroup {Q : Type*} [Mul Q] (h : IsTQuasigroup Q) : Quasigroup Q :=
  ofLeftRight (isTQuasigroup_isLeftQuasigroup h) (isTQuasigroup_isRightQuasigroup h)

/-- Toyoda--Bruck mediality criterion for an unbundled affine operation: `(Q, *)` is medial if
and only if `φ` and `ψ` commute pointwise. -/
theorem isAffineOp_isMedial_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} {a : Q} (h : IsAffineOp φ ψ a) :
    IsMedial Q ↔ ∀ x : Q, φ (ψ x) = ψ (φ x) := by
  rw [isAffineOp_iff] at h
  constructor
  · intro hmed x
    have h0 := hmed 0 x 0 0
    simp only [h, map_add, map_zero, zero_add, add_zero] at h0
    have h1 : φ (ψ x) + (φ a + ψ a + a) = ψ (φ x) + (φ a + ψ a + a) := by
      calc φ (ψ x) + (φ a + ψ a + a) = φ (ψ x + a) + ψ a + a := by
            rw [map_add]; abel
        _ = φ a + ψ (φ x + a) + a := by simpa only [map_add] using h0
        _ = ψ (φ x) + (φ a + ψ a + a) := by rw [map_add]; abel
    exact add_right_cancel h1
  · intro hcomm x y u v
    simp only [h, map_add, hcomm]
    abel

/-- Characterization of idempotence for an unbundled affine operation. -/
theorem isAffineOp_isIdempotent_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} {a : Q} (h : IsAffineOp φ ψ a) :
    IsIdempotent Q ↔ a = 0 ∧ ∀ x : Q, φ x + ψ x = x := by
  rw [isAffineOp_iff] at h
  constructor
  · intro hid
    have ha : a = 0 := by
      have h0 := hid 0
      rw [h, map_zero, map_zero, zero_add, zero_add] at h0
      exact h0
    refine ⟨ha, fun x ↦ ?_⟩
    have hx := hid x
    rw [h, ha, add_zero] at hx
    exact hx
  · rintro ⟨rfl, hsum⟩ x
    rw [h, add_zero, hsum]

/-- Every T-quasigroup that admits a two-sided identity element is associative. -/
theorem isTQuasigroup_mul_assoc_of_hasIdentity {Q : Type*} [Mul Q]
    (hT : IsTQuasigroup Q) (he : ∃ e : Q, (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * e = x)) :
    ∀ x y z : Q, (x * y) * z = x * (y * z) := by
  obtain ⟨grp, φ, ψ, a, h⟩ := hT
  rw [isAffineOp_iff] at h
  obtain ⟨e, heL, heR⟩ := he
  let _ := grp
  have hφe : φ e = -a := by
    have h0 := heL 0
    rw [h, map_zero, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hψe : ψ e = -a := by
    have h0 := heR 0
    rw [h, map_zero, zero_add] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hψ : ∀ x : Q, ψ x = x := fun x ↦ by
    have hx := heL x
    rw [h, hφe] at hx
    calc ψ x = -a + ψ x + a := by abel
      _ = x := hx
  have hφ : ∀ x : Q, φ x = x := fun x ↦ by
    have hx := heR x
    rw [h, hψe] at hx
    calc φ x = φ x + -a + a := by abel
      _ = x := hx
  intro x y z
  simp only [h, hφ, hψ]
  abel

/-- Every loop satisfying `Quasigroup.IsTQuasigroup` has associative multiplication. -/
theorem isTQuasigroup_mul_assoc_of_loop {L : Type*} [Loop L] (hT : IsTQuasigroup L) :
    ∀ x y z : L, (x * y) * z = x * (y * z) :=
  isTQuasigroup_mul_assoc_of_hasIdentity hT ⟨1, one_mul, mul_one⟩

end AffinePredicates

end Quasigroup

/-! ### Bundled T-Quasigroup Carrier -/

/-- The T-quasigroup `TQuasigroup φ ψ a` associated with an additive commutative group `(Q, +)`,
additive automorphisms `φ, ψ : Q ≃+ Q`, and a shift `a : Q`, with multiplication
`x * y = φ x + ψ y + a`. -/
@[ext]
structure TQuasigroup {Q : Type*} [AddCommGroup Q] (φ ψ : Q ≃+ Q) (a : Q) where
  /-- Underlying element of the additive commutative group `Q`. -/
  val : Q

namespace TQuasigroup

section Carrier

variable {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} {a : Q}

/-- Canonical constructor embedding `Q` into `TQuasigroup φ ψ a`. -/
def of (x : Q) : TQuasigroup φ ψ a :=
  ⟨x⟩

@[simp, grind =]
theorem val_of (q : Q) : (of (φ := φ) (ψ := ψ) (a := a) q).val = q :=
  rfl

@[simp, grind =]
theorem of_val (x : TQuasigroup φ ψ a) : of x.val = x :=
  rfl

variable (φ ψ a) in
/-- Canonical bijection between `TQuasigroup φ ψ a` and `Q`. -/
def equiv : TQuasigroup φ ψ a ≃ Q where
  toFun x := x.val
  invFun q := of q
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply (x : TQuasigroup φ ψ a) : equiv φ ψ a x = x.val :=
  rfl

@[simp, grind =]
theorem equiv_symm_apply (q : Q) : (equiv φ ψ a).symm q = of q :=
  rfl

/-- `TQuasigroup φ ψ a` is nonempty (inhabited by `of 0`). -/
instance instInhabited : Inhabited (TQuasigroup φ ψ a) :=
  ⟨of 0⟩

/-- `TQuasigroup φ ψ a` is nontrivial whenever `Q` is nontrivial. -/
instance instNontrivial [Nontrivial Q] : Nontrivial (TQuasigroup φ ψ a) :=
  (equiv φ ψ a).symm.injective.nontrivial

/-- `TQuasigroup φ ψ a` is finite whenever `Q` is finite. -/
instance instFinite [Finite Q] : Finite (TQuasigroup φ ψ a) :=
  Finite.of_equiv Q (equiv φ ψ a).symm

/-- `TQuasigroup φ ψ a` inherits `Fintype` from `Q`. -/
instance instFintype [Fintype Q] : Fintype (TQuasigroup φ ψ a) :=
  Fintype.ofEquiv Q (equiv φ ψ a).symm

/-- `TQuasigroup φ ψ a` inherits `DecidableEq` from `Q`. -/
instance instDecidableEq [DecidableEq Q] : DecidableEq (TQuasigroup φ ψ a) :=
  (equiv φ ψ a).decidableEq

/-- Cardinality of a finite `TQuasigroup φ ψ a` equals the cardinality of `Q`. -/
@[simp]
theorem card_tQuasigroup [Fintype Q] :
    Fintype.card (TQuasigroup φ ψ a) = Fintype.card Q :=
  Fintype.card_congr (equiv φ ψ a)

/-- Canonical `Quasigroup` structure on `TQuasigroup φ ψ a`, with multiplication
`x * y = φ x + ψ y + a` and explicit left and right divisions. -/
instance instQuasigroup : Quasigroup (TQuasigroup φ ψ a) where
  mul x y := ⟨φ x.val + ψ y.val + a⟩
  ldiv x z := ⟨ψ.symm (z.val - φ x.val - a)⟩
  rdiv z y := ⟨φ.symm (z.val - ψ y.val - a)⟩
  mul_ldiv_cancel x z := by
    apply TQuasigroup.ext
    change φ x.val + ψ (ψ.symm (z.val - φ x.val - a)) + a = z.val
    rw [ψ.apply_symm_apply]
    abel
  ldiv_mul_cancel x y := by
    apply TQuasigroup.ext
    change ψ.symm (φ x.val + ψ y.val + a - φ x.val - a) = y.val
    have hsub : φ x.val + ψ y.val + a - φ x.val - a = ψ y.val := by abel
    rw [hsub, ψ.symm_apply_apply]
  rdiv_mul_cancel z y := by
    apply TQuasigroup.ext
    change φ (φ.symm (z.val - ψ y.val - a)) + ψ y.val + a = z.val
    rw [φ.apply_symm_apply]
    abel
  mul_rdiv_cancel x y := by
    apply TQuasigroup.ext
    change φ.symm (φ x.val + ψ y.val + a - ψ y.val - a) = x.val
    have hsub : φ x.val + ψ y.val + a - ψ y.val - a = φ x.val := by abel
    rw [hsub, φ.symm_apply_apply]

@[simp, grind =]
theorem val_mul (x y : TQuasigroup φ ψ a) : (x * y).val = φ x.val + ψ y.val + a :=
  rfl

@[simp, grind =]
theorem val_ldiv (x z : TQuasigroup φ ψ a) :
    (Quasigroup.ldiv x z).val = ψ.symm (z.val - φ x.val - a) :=
  rfl

@[simp, grind =]
theorem val_rdiv (z y : TQuasigroup φ ψ a) :
    (Quasigroup.rdiv z y).val = φ.symm (z.val - ψ y.val - a) :=
  rfl

/-- Every bundled `TQuasigroup φ ψ a` satisfies the unbundled predicate
`Quasigroup.IsTQuasigroup`. -/
theorem isTQuasigroup_tQuasigroup : Quasigroup.IsTQuasigroup (TQuasigroup φ ψ a) := by
  let e := equiv φ ψ a
  let grp : AddCommGroup (TQuasigroup φ ψ a) := e.addCommGroup
  let _ := grp
  let φ' : @AddEquiv (TQuasigroup φ ψ a) (TQuasigroup φ ψ a) grp.toAdd grp.toAdd :=
    { toEquiv := (e.trans φ.toEquiv).trans e.symm
      map_add' := fun x y ↦ by
        apply TQuasigroup.ext
        change φ (x.val + y.val) = φ x.val + φ y.val
        exact φ.map_add x.val y.val }
  let ψ' : @AddEquiv (TQuasigroup φ ψ a) (TQuasigroup φ ψ a) grp.toAdd grp.toAdd :=
    { toEquiv := (e.trans ψ.toEquiv).trans e.symm
      map_add' := fun x y ↦ by
        apply TQuasigroup.ext
        change ψ (x.val + y.val) = ψ x.val + ψ y.val
        exact ψ.map_add x.val y.val }
  refine ⟨grp, φ', ψ', of a, fun x y ↦ TQuasigroup.ext ?_⟩
  change φ x.val + ψ y.val + a = φ x.val + ψ y.val + a
  rfl

/-- **Toyoda--Bruck mediality criterion for `TQuasigroup φ ψ a`**: `TQuasigroup φ ψ a` is medial
if and only if `φ` and `ψ` commute pointwise (independently of `a`). -/
theorem isMedial_tQuasigroup_iff :
    Quasigroup.IsMedial (TQuasigroup φ ψ a) ↔ ∀ x : Q, φ (ψ x) = ψ (φ x) := by
  constructor
  · intro hmed x
    have h0 := congrArg TQuasigroup.val (hmed (of 0) (of x) (of 0) (of 0))
    simp only [val_mul, val_of, map_zero, zero_add, add_zero] at h0
    have h1 : φ (ψ x) + (φ a + ψ a + a) = ψ (φ x) + (φ a + ψ a + a) := by
      calc φ (ψ x) + (φ a + ψ a + a) = φ (ψ x + a) + ψ a + a := by
            rw [map_add]; abel
        _ = φ a + ψ (φ x + a) + a := h0
        _ = ψ (φ x) + (φ a + ψ a + a) := by rw [map_add]; abel
    exact add_right_cancel h1
  · intro hcomm x y u v
    apply TQuasigroup.ext
    simp only [val_mul, map_add, hcomm]
    abel

/-- Endomorphism-ring formulation of the Toyoda--Bruck mediality criterion: `TQuasigroup φ ψ a`
is medial if and only if `φ.toAddEnd` and `ψ.toAddEnd` commute in `AddMonoid.End Q`. -/
theorem isMedial_tQuasigroup_iff_end :
    Quasigroup.IsMedial (TQuasigroup φ ψ a) ↔
      φ.toAddEnd * ψ.toAddEnd = ψ.toAddEnd * φ.toAddEnd := by
  rw [isMedial_tQuasigroup_iff]
  constructor
  · intro h
    ext x
    exact h x
  · intro h x
    exact DFunLike.congr_fun h x

/-- Characterization of idempotence for `TQuasigroup φ ψ a`: multiplication is idempotent if
and only if `a = 0` and `φ x + ψ x = x` for all `x : Q`. -/
theorem isIdempotent_tQuasigroup_iff :
    Quasigroup.IsIdempotent (TQuasigroup φ ψ a) ↔ a = 0 ∧ ∀ x : Q, φ x + ψ x = x := by
  constructor
  · intro hid
    have ha : a = 0 := by
      have h0 := congrArg TQuasigroup.val (hid (of 0))
      simpa only [val_mul, val_of, map_zero, zero_add] using h0
    refine ⟨ha, fun x ↦ ?_⟩
    have hx := congrArg TQuasigroup.val (hid (of x))
    simpa only [val_mul, val_of, ha, add_zero] using hx
  · rintro ⟨rfl, hsum⟩ x
    apply TQuasigroup.ext
    simp only [val_mul, add_zero, hsum]

end Carrier

/-! ### `[Nontrivial]` Separating Witnesses -/

section Witnesses

private def zmod3MulTwoEquiv : ZMod 3 ≃+ ZMod 3 where
  toFun y := 2 * y
  invFun y := 2 * y
  left_inv y := by
    dsimp only
    rw [← mul_assoc]
    have h4 : (2 * 2 : ZMod 3) = 1 := by decide
    rw [h4, one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc]
    have h4 : (2 * 2 : ZMod 3) = 1 := by decide
    rw [h4, one_mul]
  map_add' := mul_add 2

private def kleinSwapEquiv : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def kleinShearEquiv : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 p.2) rfl
  map_add' p q := Prod.ext (by dsimp only [Prod.fst_add, Prod.snd_add]; abel) rfl

/-- Positive witness: `TQuasigroup (AddEquiv.refl (ZMod 3)) zmod3MulTwoEquiv 0` (multiplication
`x + 2 * y` on `ZMod 3`) is a nontrivial medial T-quasigroup. -/
theorem exists_nontrivial_medial_tQuasigroup :
    ∃ (Q : Type) (_ : Quasigroup Q),
      Nontrivial Q ∧ Quasigroup.IsTQuasigroup Q ∧ Quasigroup.IsMedial Q :=
  ⟨TQuasigroup (AddEquiv.refl (ZMod 3)) zmod3MulTwoEquiv 0, inferInstance, inferInstance,
    isTQuasigroup_tQuasigroup, isMedial_tQuasigroup_iff.mpr fun _ ↦ rfl⟩

/-- Separating witness on `TQuasigroup (AddEquiv.refl (ZMod 3)) zmod3MulTwoEquiv 0`: it is a
nontrivial medial T-quasigroup admitting a right identity (`0`) with no left identity and
non-associative multiplication. -/
theorem exists_nontrivial_rightIdentity_not_leftIdentity :
    ∃ (Q : Type) (_ : Quasigroup Q),
      Nontrivial Q ∧ Quasigroup.IsTQuasigroup Q ∧ Quasigroup.IsMedial Q ∧
        (∃ e : Q, ∀ x : Q, x * e = x) ∧ ¬ (∃ e : Q, ∀ x : Q, e * x = x) ∧
        ¬ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  refine ⟨TQuasigroup (AddEquiv.refl (ZMod 3)) zmod3MulTwoEquiv 0, inferInstance, inferInstance,
    isTQuasigroup_tQuasigroup, isMedial_tQuasigroup_iff.mpr fun _ ↦ rfl, ?_, ?_, ?_⟩
  · refine ⟨of 0, fun x ↦ TQuasigroup.ext ?_⟩
    change x.val + 2 * (0 : ZMod 3) + 0 = x.val
    simp
  · rintro ⟨e, he⟩
    have h0 := congrArg TQuasigroup.val (he (of 0))
    change e.val + 2 * (0 : ZMod 3) + 0 = 0 at h0
    have he0 : e.val = 0 := by simpa using h0
    have h1 := congrArg TQuasigroup.val (he (of 1))
    change e.val + 2 * (1 : ZMod 3) + 0 = 1 at h1
    rw [he0] at h1
    revert h1
    decide
  · intro hassoc
    have h001 := congrArg TQuasigroup.val (hassoc (of 0) (of 0) (of 1))
    revert h001
    decide

/-- Positive witness: `TQuasigroup kleinSwapEquiv kleinShearEquiv 0` on `ZMod 2 × ZMod 2` is a
nontrivial T-quasigroup that is not medial. -/
theorem exists_nontrivial_nonMedial_tQuasigroup :
    ∃ (Q : Type) (_ : Quasigroup Q),
      Nontrivial Q ∧ Quasigroup.IsTQuasigroup Q ∧ ¬ Quasigroup.IsMedial Q := by
  refine ⟨TQuasigroup kleinSwapEquiv kleinShearEquiv 0, inferInstance, inferInstance,
    isTQuasigroup_tQuasigroup, ?_⟩
  rw [isMedial_tQuasigroup_iff]
  intro h
  have h10 := congrArg Prod.fst (h (1, 0))
  change (0 : ZMod 2) = 1 at h10
  exact zero_ne_one h10

/-- Positive witness: `TQuasigroup zmod3MulTwoEquiv zmod3MulTwoEquiv 0` (multiplication
`2 * x + 2 * y` on `ZMod 3`) is a nontrivial idempotent medial T-quasigroup. -/
theorem exists_nontrivial_isIdempotent_tQuasigroup :
    ∃ (Q : Type) (_ : Quasigroup Q),
      Nontrivial Q ∧ Quasigroup.IsTQuasigroup Q ∧
        Quasigroup.IsMedial Q ∧ Quasigroup.IsIdempotent Q := by
  refine ⟨TQuasigroup zmod3MulTwoEquiv zmod3MulTwoEquiv 0, inferInstance, inferInstance,
    isTQuasigroup_tQuasigroup, isMedial_tQuasigroup_iff.mpr fun _ ↦ rfl, ?_⟩
  rw [isIdempotent_tQuasigroup_iff]
  refine ⟨rfl, fun x ↦ ?_⟩
  change 2 * x + 2 * x = x
  have h4 : (2 : ZMod 3) + 2 = 1 := by decide
  rw [← add_mul, h4, one_mul]

end Witnesses

end TQuasigroup

namespace Quasigroup

/-- Negative witness: the 6-element non-associative commutative loop `Loop.CommLoop6` is not a
T-quasigroup (since any T-quasigroup with a two-sided identity is associative). -/
theorem not_isTQuasigroup_commLoop6 : ¬ IsTQuasigroup Loop.CommLoop6 := by
  intro hT
  exact Loop.CommLoop6.not_mul_assoc (isTQuasigroup_mul_assoc_of_loop hT)

end Quasigroup
