module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Commuting, Proper, Improper, and Standard Linear Maps on Associative Algebras

This module develops the general algebraic theory of commuting linear maps on (not necessarily
unital) associative algebras over a commutative ring $R$, together with transport along non-unital
algebra equivalences (`NonUnitalAlgEquiv`) and Cheung's forced-unitization reduction.

Given an associative $R$-algebra $A$ equipped with the commutator Lie bracket $[x, y] = xy - yx$,
an $R$-linear endomorphism $\theta : A \to A$ is:
- *commuting* (`PaperLib.LinearMap.IsCommutingMap`) if $[\theta(x), x] = 0$ for all $x \in A$;
- *proper* (`PaperLib.LinearMap.IsProperCommutingMap`) if $\theta(x) = z x + \mu(x)$ for some
  central element $z \in Z(A)$ and some central-valued $R$-linear map $\mu : A \to Z(A)$;
- *improper* (`PaperLib.LinearMap.IsImproperCommutingMap`) if $\theta$ is commuting but not
  proper;
- *standard* (`PaperLib.LinearMap.IsStandardCommutingMap`) if $\theta(x) = c \cdot x + z x + \mu(x)$
  for some scalar $c \in R$, some $z \in Z(A)$, and some central-valued $R$-linear map $\mu$.

Polarization shows that $[\theta(x), y] = [x, \theta(y)]$ holds in arbitrary characteristic for
every commuting map $\theta$, while its converse holds whenever $2 \in R^\times$ (permitting
commuting-map verification on spanning sets and module bases) and fails in characteristic $2$.
On unital $R$-algebras, standard and proper commuting maps coincide. For any non-unital $R$-algebra
$A$, the center of the forced unitization $R \oplus A$ (`Unitization R A`) consists precisely of
pairs whose $A$-component lies in $Z(A)$, and every commuting map on $A$ is standard if and only if
every commuting map on `Unitization R A` is proper.

## Main definitions

- `PaperLib.LinearMap.IsCommutingMap`, `PaperLib.LinearMap.commutingMapSubmodule`: commuting
  $R$-linear endomorphisms of $A$ and the $R$-submodule they form.
- `PaperLib.LinearMap.IsProperCommutingMap`, `PaperLib.LinearMap.IsImproperCommutingMap`,
  `PaperLib.LinearMap.IsStandardCommutingMap`: proper, improper, and standard commuting maps.
- `PaperLib.NonUnitalAlgEquiv.conjLinearMap`: conjugation of linear endomorphisms along a
  non-unital algebra equivalence $A \simeq B$.
- `PaperLib.Matrix.topRowSubalgebra`, `PaperLib.Matrix.topRowLinearEquiv`,
  `PaperLib.Matrix.topRowBasis`, `PaperLib.Matrix.charTwoCounterexampleMap`: the $2$-dimensional
  non-unital subalgebra of $M_2(R)$ with zero bottom row and its characteristic-$2$ test map.

## Main results

- `PaperLib.LinearMap.IsCommutingMap.add_lie_eq_zero`,
  `PaperLib.LinearMap.IsCommutingMap.lie_eq`: characteristic-free polarization identities.
- `PaperLib.LinearMap.isCommutingMap_iff_forall_mem_lie_eq`,
  `PaperLib.Module.Basis.isCommutingMap_iff`: spanning-set and basis characterizations when $2$ is
  invertible.
- `PaperLib.LinearMap.isStandardCommutingMap_iff_isProperCommutingMap`: coincidence of standard
  and proper commuting maps on unital algebras.
- `PaperLib.NonUnitalAlgEquiv.isCommutingMap_conjLinearMap_iff`,
  `PaperLib.NonUnitalAlgEquiv.isProperCommutingMap_conjLinearMap_iff`,
  `PaperLib.NonUnitalAlgEquiv.isStandardCommutingMap_conjLinearMap_iff`: transport of commuting,
  proper, improper, and standard maps along non-unital algebra equivalences.
- `PaperLib.Unitization.mem_center_iff`,
  `PaperLib.Unitization.forall_isStandardCommutingMap_iff_unitization_isProper`,
  `PaperLib.Unitization.not_exists_nonStandard_iff_unitization_not_exists_improper`:
  characterization of $Z(R \oplus A)$ and Cheung's forced-unitization reduction.
- `PaperLib.Matrix.charTwoCounterexampleMap_lie_topRowBasis_and_not_isCommutingMap`,
  `PaperLib.Matrix.isStandardCommutingMap_and_isImproperCommutingMap_id_topRowSubalgebra_rat`:
  sharpness witnesses showing the necessity of $2 \neq 0$ for the basis criterion over
  $\mathbb{Z}/2\mathbb{Z}$ and the separation of standard and proper maps over $\mathbb{Q}$.

## References

- E. C. Posner, *Derivations in prime rings*, Proc. Amer. Math. Soc. **8** (1957), 1093–1100.
- M. Brešar, *Centralizing mappings and derivations in prime rings*, J. Algebra **156** (1993),
  385–394, DOI `10.1006/jabr.1993.1080`.
- W. S. Cheung, *Commuting maps of triangular algebras*, J. London Math. Soc. (2) **63** (2001),
  117–127, DOI `10.1112/s0024610700001642`.
- M. Brešar, *Commuting maps: a survey*, Taiwanese J. Math. **8** (2004), 361–397,
  DOI `10.11650/twjm/1500407660`.
* Hongyu Jia, Zhankui Xiao, *Commuting maps of inflated algebras*, arXiv:2605.12849 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace PaperLib

/-! ### Commuting, proper, improper, and standard linear maps -/

namespace LinearMap

section Basic

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- An `R`-linear endomorphism `θ : A →ₗ[R] A` of a (not necessarily unital) associative ring `A`
is a *commuting map* if `⁅θ x, x⁆ = 0` (equivalently, `θ x * x = x * θ x`) for every `x : A`. -/
@[expose]
def IsCommutingMap (θ : A →ₗ[R] A) : Prop := ∀ x : A, ⁅θ x, x⁆ = 0

/-- Definitional unfolding of `PaperLib.LinearMap.IsCommutingMap`. -/
theorem isCommutingMap_def (θ : A →ₗ[R] A) : IsCommutingMap θ ↔ ∀ x : A, ⁅θ x, x⁆ = 0 := Iff.rfl

/-- An `R`-linear map `θ` is commuting if and only if `θ x` commutes with `x` for all `x : A`. -/
theorem isCommutingMap_iff_commute {θ : A →ₗ[R] A} :
    IsCommutingMap θ ↔ ∀ x : A, Commute (θ x) x := by
  simp_rw [isCommutingMap_def, commute_iff_lie_eq]

/-- A commuting map satisfies `⁅θ x, x⁆ = 0` at every element `x`. -/
theorem IsCommutingMap.lie_self {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) (x : A) : ⁅θ x, x⁆ = 0 :=
  hθ x

/-- For a commuting map `θ`, `θ x` commutes multiplicatively with `x`. -/
theorem IsCommutingMap.commute {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) (x : A) :
    Commute (θ x) x :=
  commute_iff_lie_eq.mpr (hθ x)

/-- For a commuting map `θ`, `θ x * x = x * θ x` for every `x : A`. -/
theorem IsCommutingMap.mul_self_eq {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) (x : A) :
    θ x * x = x * θ x :=
  (hθ.commute x).eq

/-- Linearization identity for a commuting map (valid in arbitrary characteristic):
`⁅θ x, y⁆ + ⁅θ y, x⁆ = 0` for all `x, y : A`. -/
theorem IsCommutingMap.add_lie_eq_zero {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) (x y : A) :
    ⁅θ x, y⁆ + ⁅θ y, x⁆ = 0 := by
  have hxy := hθ (x + y)
  have hx := hθ x
  have hy := hθ y
  simp only [map_add, Ring.lie_def, add_mul, mul_add] at hxy
  rw [Ring.lie_def] at hx hy ⊢
  rw [Ring.lie_def]
  have hcalc :
      (θ x * y - y * θ x) + (θ y * x - x * θ y) =
        ((θ x * x + θ y * x + (θ x * y + θ y * y)) -
          (x * θ x + y * θ x + (x * θ y + y * θ y))) -
          (θ x * x - x * θ x) - (θ y * y - y * θ y) := by
    abel
  rw [hcalc, hxy, hx, hy, sub_zero, sub_zero]

/-- Skew-symmetry of `θ` with respect to the commutator bracket (valid in arbitrary
characteristic): `⁅θ x, y⁆ = ⁅x, θ y⁆` for all `x, y : A`. -/
theorem IsCommutingMap.lie_eq {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) (x y : A) :
    ⁅θ x, y⁆ = ⁅x, θ y⁆ := by
  have h := hθ.add_lie_eq_zero x y
  rw [Ring.lie_def, Ring.lie_def] at h ⊢
  have hcalc : (θ x * y - y * θ x) - (x * θ y - θ y * x) =
      (θ x * y - y * θ x) + (θ y * x - x * θ y) := by
    abel
  exact sub_eq_zero.mp (hcalc.trans h)

/-- When `2` is invertible in `R`, an `R`-linear map `θ` is commuting if and only if
`⁅θ x, y⁆ = ⁅x, θ y⁆` for all `x, y : A`. -/
theorem isCommutingMap_iff_forall_lie_eq (h2 : IsUnit (2 : R)) {θ : A →ₗ[R] A} :
    IsCommutingMap θ ↔ ∀ x y : A, ⁅θ x, y⁆ = ⁅x, θ y⁆ := by
  refine ⟨fun hθ x y ↦ hθ.lie_eq x y, fun h x ↦ ?_⟩
  have hxx := h x x
  have htwo : (2 : R) • ⁅θ x, x⁆ = 0 := by
    rw [two_smul]
    have hneg : ⁅x, θ x⁆ = -⁅θ x, x⁆ := by
      simp only [Ring.lie_def, neg_sub]
    conv_lhs => rhs; rw [hxx, hneg]
    exact add_neg_cancel _
  rcases h2 with ⟨u, hu⟩
  rw [← hu] at htwo
  simpa using congrArg ((↑u⁻¹ : R) • ·) htwo

/-- The zero `R`-linear map is a commuting map. -/
@[simp, grind .]
theorem isCommutingMap_zero : IsCommutingMap (0 : A →ₗ[R] A) := fun _ ↦ by simp [Ring.lie_def]

/-- The identity `R`-linear map is a commuting map. -/
@[simp, grind .]
theorem isCommutingMap_id : IsCommutingMap (_root_.LinearMap.id : A →ₗ[R] A) :=
  fun _ ↦ by simp [Ring.lie_def]

/-- The sum of two commuting maps is a commuting map. -/
theorem IsCommutingMap.add {θ₁ θ₂ : A →ₗ[R] A}
    (h₁ : IsCommutingMap θ₁) (h₂ : IsCommutingMap θ₂) :
    IsCommutingMap (θ₁ + θ₂) := by
  intro x
  have hcalc : ⁅(θ₁ + θ₂) x, x⁆ = ⁅θ₁ x, x⁆ + ⁅θ₂ x, x⁆ := by
    simp only [_root_.LinearMap.add_apply, Ring.lie_def, add_mul, mul_add]
    abel
  rw [hcalc, h₁ x, h₂ x, add_zero]

/-- The negation of a commuting map is a commuting map. -/
theorem IsCommutingMap.neg {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) :
    IsCommutingMap (-θ) := by
  intro x
  have hcalc : ⁅(-θ) x, x⁆ = -⁅θ x, x⁆ := by
    simp only [_root_.LinearMap.neg_apply, Ring.lie_def, neg_mul, mul_neg]
    abel
  rw [hcalc, hθ x, neg_zero]

/-- The difference of two commuting maps is a commuting map. -/
theorem IsCommutingMap.sub {θ₁ θ₂ : A →ₗ[R] A}
    (h₁ : IsCommutingMap θ₁) (h₂ : IsCommutingMap θ₂) :
    IsCommutingMap (θ₁ - θ₂) :=
  sub_eq_add_neg θ₁ θ₂ ▸ h₁.add h₂.neg

end Basic

section NonUnitalAlgebra

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

private lemma lie_add_left (a₁ a₂ b : A) : ⁅a₁ + a₂, b⁆ = ⁅a₁, b⁆ + ⁅a₂, b⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private lemma lie_add_right (a b₁ b₂ : A) : ⁅a, b₁ + b₂⁆ = ⁅a, b₁⁆ + ⁅a, b₂⁆ := by
  simp only [Ring.lie_def, mul_add, add_mul]
  abel

private lemma lie_smul_left (r : R) (a b : A) : ⁅r • a, b⁆ = r • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma lie_smul_right (r : R) (a b : A) : ⁅a, r • b⁆ = r • ⁅a, b⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Scalar multiples of commuting maps on a non-unital `R`-algebra are commuting maps. -/
theorem IsCommutingMap.smul {θ : A →ₗ[R] A} (hθ : IsCommutingMap θ) (c : R) :
    IsCommutingMap (c • θ) := by
  intro x
  rw [_root_.LinearMap.smul_apply, lie_smul_left, hθ x, smul_zero]

/-- When `2` is invertible in `R` and `s` spans `A` as an `R`-module, an `R`-linear map `θ` is
commuting if and only if `⁅θ x, y⁆ = ⁅x, θ y⁆` for all `x, y ∈ s`. -/
theorem isCommutingMap_iff_forall_mem_lie_eq (h2 : IsUnit (2 : R)) {s : Set A}
    (hs : Submodule.span R s = ⊤) {θ : A →ₗ[R] A} :
    IsCommutingMap θ ↔ ∀ x ∈ s, ∀ y ∈ s, ⁅θ x, y⁆ = ⁅x, θ y⁆ := by
  refine ⟨fun hθ x _ y _ ↦ hθ.lie_eq x y, fun h ↦ (isCommutingMap_iff_forall_lie_eq h2).mpr ?_⟩
  have h_right : ∀ x ∈ s, ∀ y : A, ⁅θ x, y⁆ = ⁅x, θ y⁆ := by
    intro x hx y
    have hy : y ∈ Submodule.span R s := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => exact h x hx z hz
    | zero => simp [Ring.lie_def]
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [lie_add_right, ih₁, ih₂, map_add, lie_add_right]
    | smul r y₀ _ ih =>
      rw [lie_smul_right, ih, map_smul, lie_smul_right]
  intro x y
  have hx : x ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz => exact h_right z hz y
  | zero => simp [Ring.lie_def]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [map_add, lie_add_left, ih₁, ih₂, lie_add_left]
  | smul r x₀ _ ih =>
    rw [map_smul, lie_smul_left, ih, lie_smul_left]

/-- Every central-valued `R`-linear map on `A` is a commuting map. -/
theorem isCommutingMap_of_forall_mem_center {θ : A →ₗ[R] A}
    (hμ : ∀ x : A, θ x ∈ NonUnitalSubalgebra.center R A) :
    IsCommutingMap θ := by
  intro x
  rw [Ring.lie_def, sub_eq_zero]
  exact (NonUnitalSubalgebra.mem_center_iff.mp (hμ x) x).symm

/-- Left multiplication by any central element `z ∈ Z(A)` is a commuting `R`-linear map. -/
theorem isCommutingMap_mulLeft_of_mem_center {z : A}
    (hz : z ∈ NonUnitalSubalgebra.center R A) :
    IsCommutingMap (_root_.LinearMap.mulLeft R z) := by
  intro x
  rw [_root_.LinearMap.mulLeft_apply, Ring.lie_def, mul_assoc, ← mul_assoc x z x,
    NonUnitalSubalgebra.mem_center_iff.mp hz x, mul_assoc, sub_self]

variable (R A) in
/-- The `R`-submodule of commuting `R`-linear endomorphisms of a non-unital `R`-algebra `A`. -/
@[expose]
def commutingMapSubmodule : Submodule R (A →ₗ[R] A) where
  carrier := {θ | IsCommutingMap θ}
  zero_mem' := isCommutingMap_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hθ := hθ.smul c

variable (R A) in
/-- Definitional carrier characterization of `PaperLib.LinearMap.commutingMapSubmodule`. -/
theorem commutingMapSubmodule_def :
    (commutingMapSubmodule R A : Set (A →ₗ[R] A)) = {θ | IsCommutingMap θ} := rfl

/-- Membership in `PaperLib.LinearMap.commutingMapSubmodule R A` is
`PaperLib.LinearMap.IsCommutingMap`. -/
@[simp, grind =]
theorem mem_commutingMapSubmodule_iff {θ : A →ₗ[R] A} :
    θ ∈ commutingMapSubmodule R A ↔ IsCommutingMap θ :=
  Iff.rfl

/-- An `R`-linear map `θ : A →ₗ[R] A` is a *proper commuting map* if there exist a central element
`z ∈ Z(A)` and a central-valued `R`-linear map `μ : A →ₗ[R] A` such that `θ x = z * x + μ x` for
all `x : A`. -/
@[expose]
def IsProperCommutingMap (θ : A →ₗ[R] A) : Prop :=
  ∃ z ∈ NonUnitalSubalgebra.center R A, ∃ μ : A →ₗ[R] A,
    (∀ x : A, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x : A, θ x = z * x + μ x

/-- Definitional unfolding of `PaperLib.LinearMap.IsProperCommutingMap`. -/
theorem isProperCommutingMap_def (θ : A →ₗ[R] A) :
    IsProperCommutingMap θ ↔
      ∃ z ∈ NonUnitalSubalgebra.center R A, ∃ μ : A →ₗ[R] A,
        (∀ x : A, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x : A, θ x = z * x + μ x :=
  Iff.rfl

/-- Every proper commuting map is a commuting map. -/
theorem IsProperCommutingMap.isCommutingMap {θ : A →ₗ[R] A} (hθ : IsProperCommutingMap θ) :
    IsCommutingMap θ := by
  rcases hθ with ⟨z, hz, μ, hμ, hθ_eq⟩
  have hEq : θ = _root_.LinearMap.mulLeft R z + μ := _root_.LinearMap.ext hθ_eq
  rw [hEq]
  exact (isCommutingMap_mulLeft_of_mem_center hz).add (isCommutingMap_of_forall_mem_center hμ)

/-- The zero linear map is a proper commuting map. -/
@[simp, grind .]
theorem isProperCommutingMap_zero : IsProperCommutingMap (0 : A →ₗ[R] A) :=
  ⟨0, zero_mem _, 0, fun _ ↦ zero_mem _, fun _ ↦ by simp⟩

/-- Proper commuting maps are closed under addition. -/
theorem IsProperCommutingMap.add {θ₁ θ₂ : A →ₗ[R] A}
    (h₁ : IsProperCommutingMap θ₁) (h₂ : IsProperCommutingMap θ₂) :
    IsProperCommutingMap (θ₁ + θ₂) := by
  rcases h₁ with ⟨z₁, hz₁, μ₁, hμ₁, h₁_eq⟩
  rcases h₂ with ⟨z₂, hz₂, μ₂, hμ₂, h₂_eq⟩
  refine ⟨z₁ + z₂, add_mem hz₁ hz₂, μ₁ + μ₂, fun x ↦ add_mem (hμ₁ x) (hμ₂ x), fun x ↦ ?_⟩
  simp only [_root_.LinearMap.add_apply, h₁_eq x, h₂_eq x, add_mul]
  abel

/-- Proper commuting maps are closed under negation. -/
theorem IsProperCommutingMap.neg {θ : A →ₗ[R] A} (hθ : IsProperCommutingMap θ) :
    IsProperCommutingMap (-θ) := by
  rcases hθ with ⟨z, hz, μ, hμ, hθ_eq⟩
  refine ⟨-z, neg_mem hz, -μ, fun x ↦ neg_mem (hμ x), fun x ↦ ?_⟩
  simp only [_root_.LinearMap.neg_apply, hθ_eq x, neg_mul]
  abel

/-- Proper commuting maps are closed under subtraction. -/
theorem IsProperCommutingMap.sub {θ₁ θ₂ : A →ₗ[R] A}
    (h₁ : IsProperCommutingMap θ₁) (h₂ : IsProperCommutingMap θ₂) :
    IsProperCommutingMap (θ₁ - θ₂) :=
  sub_eq_add_neg θ₁ θ₂ ▸ h₁.add h₂.neg

/-- Proper commuting maps are closed under scalar multiplication. -/
theorem IsProperCommutingMap.smul {θ : A →ₗ[R] A} (hθ : IsProperCommutingMap θ) (c : R) :
    IsProperCommutingMap (c • θ) := by
  rcases hθ with ⟨z, hz, μ, hμ, hθ_eq⟩
  refine ⟨c • z, SMulMemClass.smul_mem c hz, c • μ,
    fun x ↦ SMulMemClass.smul_mem c (hμ x), fun x ↦ ?_⟩
  simp [hθ_eq x, smul_mul_assoc, smul_add]

/-- Every central-valued `R`-linear map is a proper commuting map. -/
theorem isProperCommutingMap_of_forall_mem_center {θ : A →ₗ[R] A}
    (hμ : ∀ x : A, θ x ∈ NonUnitalSubalgebra.center R A) :
    IsProperCommutingMap θ :=
  ⟨0, zero_mem _, θ, hμ, fun _ ↦ by simp⟩

/-- Left multiplication by a central element `z ∈ Z(A)` is a proper commuting map. -/
theorem isProperCommutingMap_mulLeft_of_mem_center {z : A}
    (hz : z ∈ NonUnitalSubalgebra.center R A) :
    IsProperCommutingMap (_root_.LinearMap.mulLeft R z) :=
  ⟨z, hz, 0, fun _ ↦ zero_mem _, fun _ ↦ by simp⟩

/-- An `R`-linear map `θ : A →ₗ[R] A` is an *improper commuting map* if it is commuting but not
proper. -/
@[expose]
def IsImproperCommutingMap (θ : A →ₗ[R] A) : Prop :=
  IsCommutingMap θ ∧ ¬ IsProperCommutingMap θ

/-- Definitional unfolding of `PaperLib.LinearMap.IsImproperCommutingMap`. -/
theorem isImproperCommutingMap_def (θ : A →ₗ[R] A) :
    IsImproperCommutingMap θ ↔ IsCommutingMap θ ∧ ¬ IsProperCommutingMap θ := Iff.rfl

/-- Characterization of `PaperLib.LinearMap.IsImproperCommutingMap` as commuting and not proper. -/
@[grind =]
theorem isImproperCommutingMap_iff {θ : A →ₗ[R] A} :
    IsImproperCommutingMap θ ↔ IsCommutingMap θ ∧ ¬ IsProperCommutingMap θ := Iff.rfl

/-- An `R`-linear map `θ : A →ₗ[R] A` on a (possibly non-unital) `R`-algebra `A` is a *standard
commuting map* if `θ x = c • x + z * x + μ x` for some scalar `c : R`, some central element
`z ∈ Z(A)`, and some central-valued `R`-linear map `μ : A →ₗ[R] A`. -/
@[expose]
def IsStandardCommutingMap (θ : A →ₗ[R] A) : Prop :=
  ∃ c : R, ∃ z ∈ NonUnitalSubalgebra.center R A, ∃ μ : A →ₗ[R] A,
    (∀ x : A, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x : A, θ x = c • x + z * x + μ x

/-- Definitional unfolding of `PaperLib.LinearMap.IsStandardCommutingMap`. -/
theorem isStandardCommutingMap_def (θ : A →ₗ[R] A) :
    IsStandardCommutingMap θ ↔
      ∃ c : R, ∃ z ∈ NonUnitalSubalgebra.center R A, ∃ μ : A →ₗ[R] A,
        (∀ x : A, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x : A, θ x = c • x + z * x + μ x :=
  Iff.rfl

/-- Every standard commuting map is a commuting map. -/
theorem IsStandardCommutingMap.isCommutingMap {θ : A →ₗ[R] A} (hθ : IsStandardCommutingMap θ) :
    IsCommutingMap θ := by
  rcases hθ with ⟨c, z, hz, μ, hμ, hθ_eq⟩
  have hEq : θ = c • _root_.LinearMap.id + _root_.LinearMap.mulLeft R z + μ := by
    ext x
    exact hθ_eq x
  rw [hEq]
  exact ((isCommutingMap_id.smul c).add (isCommutingMap_mulLeft_of_mem_center hz)).add
    (isCommutingMap_of_forall_mem_center hμ)

/-- Every proper commuting map is a standard commuting map (with scalar component `c = 0`). -/
theorem IsProperCommutingMap.isStandardCommutingMap {θ : A →ₗ[R] A}
    (hθ : IsProperCommutingMap θ) :
    IsStandardCommutingMap θ := by
  rcases hθ with ⟨z, hz, μ, hμ, hθ_eq⟩
  refine ⟨0, z, hz, μ, hμ, fun x ↦ ?_⟩
  simp [hθ_eq x]

/-- The zero linear map is a standard commuting map. -/
@[simp, grind .]
theorem isStandardCommutingMap_zero : IsStandardCommutingMap (0 : A →ₗ[R] A) :=
  isProperCommutingMap_zero.isStandardCommutingMap

/-- The identity linear map is always a standard commuting map (with `c = 1`, `z = 0`, `μ = 0`). -/
@[simp, grind .]
theorem isStandardCommutingMap_id : IsStandardCommutingMap (_root_.LinearMap.id : A →ₗ[R] A) :=
  ⟨1, 0, zero_mem _, 0, fun _ ↦ zero_mem _, fun _ ↦ by simp⟩

/-- Standard commuting maps are closed under addition. -/
theorem IsStandardCommutingMap.add {θ₁ θ₂ : A →ₗ[R] A}
    (h₁ : IsStandardCommutingMap θ₁) (h₂ : IsStandardCommutingMap θ₂) :
    IsStandardCommutingMap (θ₁ + θ₂) := by
  rcases h₁ with ⟨c₁, z₁, hz₁, μ₁, hμ₁, h₁_eq⟩
  rcases h₂ with ⟨c₂, z₂, hz₂, μ₂, hμ₂, h₂_eq⟩
  refine ⟨c₁ + c₂, z₁ + z₂, add_mem hz₁ hz₂, μ₁ + μ₂,
    fun x ↦ add_mem (hμ₁ x) (hμ₂ x), fun x ↦ ?_⟩
  simp only [_root_.LinearMap.add_apply, h₁_eq x, h₂_eq x, add_smul, add_mul]
  abel

/-- Standard commuting maps are closed under negation. -/
theorem IsStandardCommutingMap.neg {θ : A →ₗ[R] A} (hθ : IsStandardCommutingMap θ) :
    IsStandardCommutingMap (-θ) := by
  rcases hθ with ⟨c, z, hz, μ, hμ, hθ_eq⟩
  refine ⟨-c, -z, neg_mem hz, -μ, fun x ↦ neg_mem (hμ x), fun x ↦ ?_⟩
  simp only [_root_.LinearMap.neg_apply, hθ_eq x, neg_smul, neg_mul]
  abel

/-- Standard commuting maps are closed under subtraction. -/
theorem IsStandardCommutingMap.sub {θ₁ θ₂ : A →ₗ[R] A}
    (h₁ : IsStandardCommutingMap θ₁) (h₂ : IsStandardCommutingMap θ₂) :
    IsStandardCommutingMap (θ₁ - θ₂) :=
  sub_eq_add_neg θ₁ θ₂ ▸ h₁.add h₂.neg

/-- Standard commuting maps are closed under scalar multiplication. -/
theorem IsStandardCommutingMap.smul {θ : A →ₗ[R] A} (hθ : IsStandardCommutingMap θ) (r : R) :
    IsStandardCommutingMap (r • θ) := by
  rcases hθ with ⟨c, z, hz, μ, hμ, hθ_eq⟩
  refine ⟨r * c, r • z, SMulMemClass.smul_mem r hz, r • μ,
    fun x ↦ SMulMemClass.smul_mem r (hμ x), fun x ↦ ?_⟩
  simp [hθ_eq x, mul_smul, smul_mul_assoc, smul_add]

/-- Every central-valued `R`-linear map is a standard commuting map. -/
theorem isStandardCommutingMap_of_forall_mem_center {θ : A →ₗ[R] A}
    (hμ : ∀ x : A, θ x ∈ NonUnitalSubalgebra.center R A) :
    IsStandardCommutingMap θ :=
  (isProperCommutingMap_of_forall_mem_center hμ).isStandardCommutingMap

/-- Any `R`-linear map of the form `θ x = c • x + μ x` with `μ` central-valued is a standard
commuting map (with central multiplier `z = 0`). -/
theorem IsStandardCommutingMap.of_smul_add_central {θ : A →ₗ[R] A} (c : R) (μ : A →ₗ[R] A)
    (hμ : ∀ x : A, μ x ∈ NonUnitalSubalgebra.center R A)
    (hθ : ∀ x : A, θ x = c • x + μ x) :
    IsStandardCommutingMap θ :=
  ⟨c, 0, zero_mem _, μ, hμ, fun x ↦ by simp [hθ x]⟩

end NonUnitalAlgebra
end LinearMap

namespace Module
namespace Basis
/-- Over a field `K` of characteristic not `2`, a `K`-linear map `θ` on an associative `K`-algebra
`A` with basis `b` is commuting if and only if `⁅θ (b i), b j⁆ = ⁅b i, θ (b j)⁆` for all basis
indices `i, j`. -/
theorem isCommutingMap_iff {ι K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : _root_.Module.Basis ι K A) {θ : A →ₗ[K] A} :
    LinearMap.IsCommutingMap θ ↔ ∀ i j : ι, ⁅θ (b i), b j⁆ = ⁅b i, θ (b j)⁆ := by
  have h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))
  rw [LinearMap.isCommutingMap_iff_forall_mem_lie_eq h2 b.span_eq]
  simp
end Basis
end Module

namespace LinearMap
section UnitalAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- On a unital `R`-algebra `A`, the identity linear map is a proper commuting map. -/
@[simp, grind .]
theorem isProperCommutingMap_id : IsProperCommutingMap (_root_.LinearMap.id : A →ₗ[R] A) := by
  refine ⟨1, ?_, 0, fun _ ↦ zero_mem _, fun _ ↦ by simp⟩
  rw [NonUnitalSubalgebra.mem_center_iff]
  intro b
  simp

/-- On a unital `R`-algebra `A`, standard commuting maps and proper commuting maps coincide. -/
@[simp, grind =]
theorem isStandardCommutingMap_iff_isProperCommutingMap {θ : A →ₗ[R] A} :
    IsStandardCommutingMap θ ↔ IsProperCommutingMap θ := by
  refine ⟨?_, IsProperCommutingMap.isStandardCommutingMap⟩
  rintro ⟨c, z, hz, μ, hμ, hθ_eq⟩
  have hc : algebraMap R A c ∈ NonUnitalSubalgebra.center R A := by
    rw [NonUnitalSubalgebra.mem_center_iff]
    exact fun b ↦ (Algebra.commutes c b).symm
  refine ⟨algebraMap R A c + z, add_mem hc hz, μ, hμ, fun x ↦ ?_⟩
  rw [hθ_eq x, add_mul, Algebra.smul_def]

/-- On a unital `R`-algebra `A`, `PaperLib.LinearMap.IsProperCommutingMap` can equivalently be
stated using the unital center `Subalgebra.center R A`. -/
theorem isProperCommutingMap_iff_subalgebra_center {θ : A →ₗ[R] A} :
    IsProperCommutingMap θ ↔
      ∃ z ∈ Subalgebra.center R A, ∃ μ : A →ₗ[R] A,
        (∀ x : A, μ x ∈ Subalgebra.center R A) ∧ ∀ x : A, θ x = z * x + μ x := by
  simp_rw [isProperCommutingMap_def, NonUnitalSubalgebra.mem_center_iff, Subalgebra.mem_center_iff]

end UnitalAlgebra

end LinearMap

/-! ### Transport along `NonUnitalAlgEquiv` -/

namespace NonUnitalAlgEquiv

section Conj

variable {R A B C : Type*} [Semiring R]
  [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]
  [NonUnitalNonAssocSemiring C] [Module R C]

/-- Conjugate an `R`-linear endomorphism `θ : A →ₗ[R] A` along a non-unital `R`-algebra equivalence
`e : A ≃ₙₐ[R] B`, sending `x : B` to `e (θ (e.symm x))`. -/
@[expose]
def conjLinearMap (e : A ≃ₙₐ[R] B) (θ : A →ₗ[R] A) : B →ₗ[R] B where
  toFun x := e (θ (e.symm x))
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- Definitional unfolding of `PaperLib.NonUnitalAlgEquiv.conjLinearMap`. -/
theorem conjLinearMap_def (e : A ≃ₙₐ[R] B) (θ : A →ₗ[R] A) :
    conjLinearMap e θ =
      { toFun := fun x ↦ e (θ (e.symm x))
        map_add' := (conjLinearMap e θ).map_add'
        map_smul' := (conjLinearMap e θ).map_smul' } :=
  rfl

/-- Pointwise evaluation of `PaperLib.NonUnitalAlgEquiv.conjLinearMap`. -/
@[simp, grind =]
theorem conjLinearMap_apply (e : A ≃ₙₐ[R] B) (θ : A →ₗ[R] A) (x : B) :
    conjLinearMap e θ x = e (θ (e.symm x)) :=
  rfl

/-- Conjugating by the identity non-unital algebra equivalence acts trivially. -/
@[simp, grind =]
theorem conjLinearMap_refl (θ : A →ₗ[R] A) :
    conjLinearMap (_root_.NonUnitalAlgEquiv.refl R A) θ = θ :=
  _root_.LinearMap.ext fun _ ↦ rfl

/-- Conjugating along a composite equivalence `e₁.trans e₂` equals iterating
`PaperLib.NonUnitalAlgEquiv.conjLinearMap`. -/
theorem conjLinearMap_trans (e₁ : A ≃ₙₐ[R] B) (e₂ : B ≃ₙₐ[R] C) (θ : A →ₗ[R] A) :
    conjLinearMap (e₁.trans e₂) θ = conjLinearMap e₂ (conjLinearMap e₁ θ) :=
  _root_.LinearMap.ext fun _ ↦ rfl

/-- Conjugating by `e` and then by `e.symm` recovers the original linear map `θ`. -/
@[simp, grind =]
theorem conjLinearMap_symm_conjLinearMap (e : A ≃ₙₐ[R] B) (θ : A →ₗ[R] A) :
    conjLinearMap e.symm (conjLinearMap e θ) = θ :=
  _root_.LinearMap.ext fun _ ↦ by simp

end Conj

section TransportCommuting

variable {R A B : Type*} [CommRing R]
  [NonUnitalRing A] [Module R A]
  [NonUnitalRing B] [Module R B]

private lemma map_lie_eq (e : A ≃ₙₐ[R] B) (x y : A) : e ⁅x, y⁆ = ⁅e x, e y⁆ := by
  simp [Ring.lie_def, map_sub, map_mul]

private lemma isCommutingMap_conjLinearMap (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A}
    (hθ : LinearMap.IsCommutingMap θ) : LinearMap.IsCommutingMap (conjLinearMap e θ) := by
  intro y
  calc
    ⁅conjLinearMap e θ y, y⁆ = ⁅e (θ (e.symm y)), e (e.symm y)⁆ := by simp
    _ = e ⁅θ (e.symm y), e.symm y⁆ := (map_lie_eq e _ _).symm
    _ = 0 := by rw [hθ (e.symm y), map_zero]

/-- Conjugation along a non-unital algebra equivalence preserves
`PaperLib.LinearMap.IsCommutingMap`. -/
@[simp, grind =]
theorem isCommutingMap_conjLinearMap_iff (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A} :
    LinearMap.IsCommutingMap (conjLinearMap e θ) ↔ LinearMap.IsCommutingMap θ :=
  ⟨fun h ↦ conjLinearMap_symm_conjLinearMap e θ ▸ isCommutingMap_conjLinearMap e.symm h,
    isCommutingMap_conjLinearMap e⟩

end TransportCommuting

section TransportAlgebra

variable {R A B : Type*} [CommRing R]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

private lemma mem_center_map (e : A ≃ₙₐ[R] B) {a : A}
    (ha : a ∈ NonUnitalSubalgebra.center R A) :
    e a ∈ NonUnitalSubalgebra.center R B := by
  rw [NonUnitalSubalgebra.mem_center_iff] at ha ⊢
  intro b
  calc
    b * e a = e (e.symm b) * e a := by simp
    _ = e (e.symm b * a) := (map_mul e _ _).symm
    _ = e (a * e.symm b) := by rw [ha (e.symm b)]
    _ = e a * b := by simp [map_mul]

private lemma isProperCommutingMap_conjLinearMap (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A}
    (hθ : LinearMap.IsProperCommutingMap θ) :
    LinearMap.IsProperCommutingMap (conjLinearMap e θ) := by
  rcases hθ with ⟨z, hz, μ, hμ, hθ_eq⟩
  refine ⟨e z, mem_center_map e hz, conjLinearMap e μ,
    fun y ↦ mem_center_map e (hμ (e.symm y)), fun y ↦ ?_⟩
  simp [hθ_eq (e.symm y), map_add, map_mul]

/-- Conjugation along a non-unital algebra equivalence preserves
`PaperLib.LinearMap.IsProperCommutingMap`. -/
@[simp, grind =]
theorem isProperCommutingMap_conjLinearMap_iff (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A} :
    LinearMap.IsProperCommutingMap (conjLinearMap e θ) ↔ LinearMap.IsProperCommutingMap θ :=
  ⟨fun h ↦ conjLinearMap_symm_conjLinearMap e θ ▸ isProperCommutingMap_conjLinearMap e.symm h,
    isProperCommutingMap_conjLinearMap e⟩

/-- Conjugation along a non-unital algebra equivalence preserves
`PaperLib.LinearMap.IsImproperCommutingMap`. -/
@[grind =]
theorem isImproperCommutingMap_conjLinearMap_iff (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A} :
    LinearMap.IsImproperCommutingMap (conjLinearMap e θ) ↔ LinearMap.IsImproperCommutingMap θ := by
  rw [LinearMap.isImproperCommutingMap_iff, LinearMap.isImproperCommutingMap_iff,
    isCommutingMap_conjLinearMap_iff, isProperCommutingMap_conjLinearMap_iff]

private lemma isStandardCommutingMap_conjLinearMap (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A}
    (hθ : LinearMap.IsStandardCommutingMap θ) :
    LinearMap.IsStandardCommutingMap (conjLinearMap e θ) := by
  rcases hθ with ⟨c, z, hz, μ, hμ, hθ_eq⟩
  refine ⟨c, e z, mem_center_map e hz, conjLinearMap e μ,
    fun y ↦ mem_center_map e (hμ (e.symm y)), fun y ↦ ?_⟩
  simp [hθ_eq (e.symm y), map_add, map_smul, map_mul]

/-- Conjugation along a non-unital algebra equivalence preserves
`PaperLib.LinearMap.IsStandardCommutingMap`. -/
@[simp, grind =]
theorem isStandardCommutingMap_conjLinearMap_iff (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A} :
    LinearMap.IsStandardCommutingMap (conjLinearMap e θ) ↔ LinearMap.IsStandardCommutingMap θ :=
  ⟨fun h ↦ conjLinearMap_symm_conjLinearMap e θ ▸ isStandardCommutingMap_conjLinearMap e.symm h,
    isStandardCommutingMap_conjLinearMap e⟩

/-- Every commuting map on `A` is standard if and only if every commuting map on an isomorphic
non-unital algebra `B` is standard. -/
theorem forall_isStandardCommutingMap_iff (e : A ≃ₙₐ[R] B) :
    (∀ θ : A →ₗ[R] A, LinearMap.IsCommutingMap θ → LinearMap.IsStandardCommutingMap θ) ↔
      (∀ θ : B →ₗ[R] B, LinearMap.IsCommutingMap θ → LinearMap.IsStandardCommutingMap θ) := by
  constructor
  · intro hA θ hθ
    have hA_symm := hA (conjLinearMap e.symm θ) ((isCommutingMap_conjLinearMap_iff e.symm).mpr hθ)
    simpa using (isStandardCommutingMap_conjLinearMap_iff e).mpr hA_symm
  · intro hB θ hθ
    have hB_e := hB (conjLinearMap e θ) ((isCommutingMap_conjLinearMap_iff e).mpr hθ)
    exact (isStandardCommutingMap_conjLinearMap_iff e).mp hB_e

/-- Every commuting map on `A` is proper if and only if every commuting map on an isomorphic
non-unital algebra `B` is proper. -/
theorem forall_isProperCommutingMap_iff (e : A ≃ₙₐ[R] B) :
    (∀ θ : A →ₗ[R] A, LinearMap.IsCommutingMap θ → LinearMap.IsProperCommutingMap θ) ↔
      (∀ θ : B →ₗ[R] B, LinearMap.IsCommutingMap θ → LinearMap.IsProperCommutingMap θ) := by
  constructor
  · intro hA θ hθ
    have hA_symm := hA (conjLinearMap e.symm θ) ((isCommutingMap_conjLinearMap_iff e.symm).mpr hθ)
    simpa using (isProperCommutingMap_conjLinearMap_iff e).mpr hA_symm
  · intro hB θ hθ
    have hB_e := hB (conjLinearMap e θ) ((isCommutingMap_conjLinearMap_iff e).mpr hθ)
    exact (isProperCommutingMap_conjLinearMap_iff e).mp hB_e

end TransportAlgebra

end NonUnitalAlgEquiv

/-! ### Center of `Unitization R A` and Cheung's unitization reduction -/

namespace Unitization

open _root_.Unitization

variable {R A : Type*} [CommRing R] [NonUnitalRing A]

private lemma snd_sub (u v : _root_.Unitization R A) : (u - v).snd = u.snd - v.snd :=
  rfl

variable [Module R A]

private lemma lie_eq_inr_lie_snd (u v : _root_.Unitization R A) :
    ⁅u, v⁆ = ((⁅u.snd, v.snd⁆ : A) : _root_.Unitization R A) := by
  ext
  · simp [Ring.lie_def, mul_comm]
  · simp only [Ring.lie_def, snd_sub, snd_mul, snd_inr]
    abel

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- An element `x` of the forced unitization `Unitization R A` lies in its center if and only if
its `A`-component `x.snd` lies in `NonUnitalSubalgebra.center R A`. -/
theorem mem_center_iff {x : _root_.Unitization R A} :
    x ∈ Subalgebra.center R (_root_.Unitization R A) ↔
      x.snd ∈ NonUnitalSubalgebra.center R A := by
  rw [Subalgebra.mem_center_iff, NonUnitalSubalgebra.mem_center_iff]
  constructor
  · intro hx b
    simpa using congrArg (sndHom R R A) (hx (b : _root_.Unitization R A))
  · intro hx y
    ext
    · exact mul_comm y.fst x.fst
    · simp only [snd_mul, hx y.snd]
      abel

/-- Cheung's unitization reduction: every commuting `R`-linear map on a non-unital `R`-algebra `A`
is standard if and only if every commuting `R`-linear map on `Unitization R A` is proper. -/
theorem forall_isStandardCommutingMap_iff_unitization_isProper :
    (∀ θ : A →ₗ[R] A, LinearMap.IsCommutingMap θ → LinearMap.IsStandardCommutingMap θ) ↔
      (∀ Φ : _root_.Unitization R A →ₗ[R] _root_.Unitization R A,
        LinearMap.IsCommutingMap Φ → LinearMap.IsProperCommutingMap Φ) := by
  constructor
  · intro hA Φ hΦ
    let z₀ : A := (Φ 1).snd
    have hz₀ : z₀ ∈ NonUnitalSubalgebra.center R A := by
      rw [NonUnitalSubalgebra.mem_center_iff]
      intro a
      have h1 := congrArg (sndHom R R A) (hΦ.lie_eq 1 (a : _root_.Unitization R A))
      rw [lie_eq_inr_lie_snd, sndHom_apply, snd_inr, snd_inr] at h1
      have h1_rhs : sndHom R R A ⁅(1 : _root_.Unitization R A),
          Φ (a : _root_.Unitization R A)⁆ = 0 := by
        simp [Ring.lie_def]
      rw [h1_rhs, Ring.lie_def] at h1
      exact (sub_eq_zero.mp h1).symm
    let θ : A →ₗ[R] A := (sndHom R R A).comp (Φ.comp (inrHom R R A))
    have hθ : LinearMap.IsCommutingMap θ := by
      intro a
      have ha := congrArg (sndHom R R A) (hΦ (a : _root_.Unitization R A))
      simpa [θ, lie_eq_inr_lie_snd] using ha
    rcases hA θ hθ with ⟨c, z, hz, μ, hμ, hθ_eq⟩
    let w : _root_.Unitization R A := inl c + (z : _root_.Unitization R A)
    have hw : w ∈ Subalgebra.center R (_root_.Unitization R A) := by
      rw [mem_center_iff]
      simpa [w] using hz
    let Μ : _root_.Unitization R A →ₗ[R] _root_.Unitization R A :=
      Φ - _root_.LinearMap.mulLeft R w
    refine LinearMap.isProperCommutingMap_iff_subalgebra_center.mpr
      ⟨w, hw, Μ, fun x ↦ ?_, fun x ↦ by simp [Μ]⟩
    rw [mem_center_iff]
    have hx_decomp : Φ x = x.fst • Φ 1 + Φ (x.snd : _root_.Unitization R A) := by
      conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
      have hinl : (inl x.fst : _root_.Unitization R A) = x.fst • (1 : _root_.Unitization R A) := by
        rw [← inl_one A, ← inl_smul, smul_eq_mul, mul_one]
      rw [hinl, map_add, map_smul]
    have hsnd : (Μ x).snd = x.fst • z₀ - x.fst • z + μ x.snd := by
      have hΦ_snd : (Φ x).snd = x.fst • z₀ + (c • x.snd + z * x.snd + μ x.snd) := by
        rw [hx_decomp, snd_add, snd_smul]
        exact congrArg (x.fst • z₀ + ·) (hθ_eq x.snd)
      have hw_snd : (w * x).snd = c • x.snd + x.fst • z + z * x.snd := by
        simp [w]
      change (Φ x - w * x).snd = _
      rw [snd_sub, hΦ_snd, hw_snd]
      abel
    rw [hsnd]
    exact add_mem
      (sub_mem (SMulMemClass.smul_mem x.fst hz₀) (SMulMemClass.smul_mem x.fst hz))
      (hμ x.snd)
  · intro hU θ hθ
    let Φ : _root_.Unitization R A →ₗ[R] _root_.Unitization R A :=
      (inrHom R R A).comp (θ.comp (sndHom R R A))
    have hΦ : LinearMap.IsCommutingMap Φ := by
      intro x
      rw [lie_eq_inr_lie_snd]
      simp [Φ, hθ x.snd]
    rcases LinearMap.isProperCommutingMap_iff_subalgebra_center.mp (hU Φ hΦ) with
      ⟨w, hw, Μ, hΜ, hΦ_eq⟩
    have hw' : w.snd ∈ NonUnitalSubalgebra.center R A := mem_center_iff.mp hw
    let μ : A →ₗ[R] A := (sndHom R R A).comp (Μ.comp (inrHom R R A))
    have hμ : ∀ a : A, μ a ∈ NonUnitalSubalgebra.center R A :=
      fun a ↦ mem_center_iff.mp (hΜ (a : _root_.Unitization R A))
    refine ⟨w.fst, w.snd, hw', μ, hμ, fun a ↦ ?_⟩
    have ha := congrArg (sndHom R R A) (hΦ_eq (a : _root_.Unitization R A))
    simpa [Φ, μ] using ha

/-- Negated existential form of Cheung's unitization reduction: `A` admits no non-standard
commuting `R`-linear map if and only if `Unitization R A` admits no improper commuting `R`-linear
map. -/
theorem not_exists_nonStandard_iff_unitization_not_exists_improper :
    (¬ ∃ θ : A →ₗ[R] A, LinearMap.IsCommutingMap θ ∧ ¬ LinearMap.IsStandardCommutingMap θ) ↔
      (¬ ∃ Φ : _root_.Unitization R A →ₗ[R] _root_.Unitization R A,
        LinearMap.IsImproperCommutingMap Φ) := by
  simp only [LinearMap.isImproperCommutingMap_iff, not_exists, not_and, Classical.not_not]
  exact forall_isStandardCommutingMap_iff_unitization_isProper

end Unitization

/-! ### Concrete `[Nontrivial]` benchmark and sharpness witnesses -/

namespace Matrix

open _root_.Matrix

section TopRow

variable {R : Type*} [CommRing R]

variable (R) in
/-- The $2$-dimensional non-unital $R$-subalgebra of `Matrix (Fin 2) (Fin 2) R` consisting of
$2 \times 2$ matrices with zero bottom row (spanned by the matrix units $e_{00}$ and $e_{01}$). -/
@[expose]
def topRowSubalgebra : NonUnitalSubalgebra R (_root_.Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | ∀ j : Fin 2, M 1 j = 0}
  mul_mem' {M N} hM _ j := by
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, hM 0, hM 1]
  zero_mem' _ := rfl
  add_mem' {M N} hM hN j := by simp [hM j, hN j]
  smul_mem' r {M} hM j := by simp [hM j]

variable (R) in
/-- Definitional carrier characterization of `PaperLib.Matrix.topRowSubalgebra`. -/
theorem topRowSubalgebra_def :
    (topRowSubalgebra R : Set (_root_.Matrix (Fin 2) (Fin 2) R)) =
      {M | ∀ j : Fin 2, M 1 j = 0} := rfl

/-- Membership in `PaperLib.Matrix.topRowSubalgebra R` holds iff the bottom row vanishes. -/
@[grind =]
theorem mem_topRowSubalgebra_iff {M : _root_.Matrix (Fin 2) (Fin 2) R} :
    M ∈ topRowSubalgebra R ↔ ∀ j : Fin 2, M 1 j = 0 := Iff.rfl

variable (R) in
/-- Over any nontrivial commutative ring `R`, `PaperLib.Matrix.topRowSubalgebra R` is
nontrivial. -/
instance instNontrivialTopRowSubalgebra [Nontrivial R] : Nontrivial (topRowSubalgebra R) := by
  refine ⟨⟨⟨_root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, fun j ↦ by simp⟩, 0, ?_⟩⟩
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp at h00

variable (R) in
/-- The `R`-linear equivalence identifying `PaperLib.Matrix.topRowSubalgebra R` with its top row
`Fin 2 → R`. -/
@[expose]
def topRowLinearEquiv : topRowSubalgebra R ≃ₗ[R] (Fin 2 → R) where
  toFun M j := M.val 0 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨_root_.Matrix.of fun i j ↦ if i = 0 then v j else 0, fun j ↦ by simp⟩
  left_inv M := by
    ext i j; fin_cases i
    · simp
    · simpa using (M.property j).symm
  right_inv v := by ext j; simp

variable (R) in
/-- Definitional unfolding of `PaperLib.Matrix.topRowLinearEquiv`. -/
theorem topRowLinearEquiv_def :
    topRowLinearEquiv R =
      { toFun := fun M j ↦ M.val 0 j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ ⟨_root_.Matrix.of fun i j ↦ if i = 0 then v j else 0, fun j ↦ by simp⟩
        left_inv := (topRowLinearEquiv R).left_inv
        right_inv := (topRowLinearEquiv R).right_inv } := rfl

/-- Forward evaluation of `PaperLib.Matrix.topRowLinearEquiv`. -/
@[simp, grind =]
theorem topRowLinearEquiv_apply (M : topRowSubalgebra R) (j : Fin 2) :
    topRowLinearEquiv R M j = M.val 0 j := rfl

/-- Inverse evaluation of `PaperLib.Matrix.topRowLinearEquiv`. -/
@[simp, grind =]
theorem topRowLinearEquiv_symm_apply (v : Fin 2 → R) (i j : Fin 2) :
    ((topRowLinearEquiv R).symm v : _root_.Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then v j else 0 := rfl

variable (R) in
/-- The canonical $2$-element `R`-basis $(e_{00}, e_{01})$ of
`PaperLib.Matrix.topRowSubalgebra R`. -/
noncomputable def topRowBasis : _root_.Module.Basis (Fin 2) R (topRowSubalgebra R) :=
  (Pi.basisFun R (Fin 2)).map (topRowLinearEquiv R).symm

variable (R) in
/-- Definitional unfolding of `PaperLib.Matrix.topRowBasis`. -/
theorem topRowBasis_def :
    topRowBasis R = (Pi.basisFun R (Fin 2)).map (topRowLinearEquiv R).symm := by rfl

/-- Entrywise formula for the basis elements `e_{0k}` of `PaperLib.Matrix.topRowSubalgebra R`. -/
@[simp, grind =]
theorem topRowBasis_apply (k i j : Fin 2) :
    (topRowBasis R k : _root_.Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = k then 1 else 0) else 0 := by
  simp [topRowBasis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private lemma mul_val_zero_apply (M N : topRowSubalgebra R) (j : Fin 2) :
    (M * N : topRowSubalgebra R).val 0 j = M.val 0 0 * N.val 0 j := by
  change (M.val * N.val) 0 j = _
  simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, N.property j]

variable (R) in
/-- The center of `PaperLib.Matrix.topRowSubalgebra R` is trivial (`⊥`) over every commutative
ring `R`. -/
@[simp, grind =]
theorem center_topRowSubalgebra :
    NonUnitalSubalgebra.center R (topRowSubalgebra R) = ⊥ := by
  ext Z
  rw [NonUnitalAlgebra.mem_bot, NonUnitalSubalgebra.mem_center_iff]
  constructor
  · intro hZ
    have h0 : Z.val 0 1 = 0 := by
      have h := congrArg (fun X : topRowSubalgebra R ↦ X.val 0 1) (hZ (topRowBasis R 0))
      rw [mul_val_zero_apply, mul_val_zero_apply] at h
      simpa using h
    have h1 : Z.val 0 0 = 0 := by
      have h := congrArg (fun X : topRowSubalgebra R ↦ X.val 0 1) (hZ (topRowBasis R 1))
      rw [mul_val_zero_apply, mul_val_zero_apply] at h
      simpa using h.symm
    apply (topRowLinearEquiv R).injective
    ext j
    fin_cases j
    · simpa using h1
    · simpa using h0
  · rintro rfl b
    simp

end TopRow

section Witnesses

/-- Concrete `ZMod 2`-linear map on `PaperLib.Matrix.topRowSubalgebra (ZMod 2)` sending
`e_{00} ↦ e_{01}` and `e_{01} ↦ 0`. -/
def charTwoCounterexampleMap :
    topRowSubalgebra (ZMod 2) →ₗ[ZMod 2] topRowSubalgebra (ZMod 2) :=
  ((topRowLinearEquiv (ZMod 2)).symm.toLinearMap.comp
    (_root_.LinearMap.single (ZMod 2) (fun _ : Fin 2 ↦ ZMod 2) 1)).comp
    ((_root_.LinearMap.proj 0).comp (topRowLinearEquiv (ZMod 2)).toLinearMap)

/-- Definitional unfolding of `PaperLib.Matrix.charTwoCounterexampleMap`. -/
theorem charTwoCounterexampleMap_def :
    charTwoCounterexampleMap =
      ((topRowLinearEquiv (ZMod 2)).symm.toLinearMap.comp
        (_root_.LinearMap.single (ZMod 2) (fun _ : Fin 2 ↦ ZMod 2) 1)).comp
        ((_root_.LinearMap.proj 0).comp (topRowLinearEquiv (ZMod 2)).toLinearMap) := by
  rfl

/-- On `PaperLib.Matrix.topRowBasis (ZMod 2) 0` (`e_{00}`),
`PaperLib.Matrix.charTwoCounterexampleMap` evaluates to `e_{01}`. -/
@[simp, grind =]
theorem charTwoCounterexampleMap_topRowBasis_zero :
    charTwoCounterexampleMap (topRowBasis (ZMod 2) 0) = topRowBasis (ZMod 2) 1 := by
  apply (topRowLinearEquiv (ZMod 2)).injective
  ext j
  fin_cases j <;> simp [charTwoCounterexampleMap]

/-- On `PaperLib.Matrix.topRowBasis (ZMod 2) 1` (`e_{01}`),
`PaperLib.Matrix.charTwoCounterexampleMap` evaluates to `0`. -/
@[simp, grind =]
theorem charTwoCounterexampleMap_topRowBasis_one :
    charTwoCounterexampleMap (topRowBasis (ZMod 2) 1) = 0 := by
  apply (topRowLinearEquiv (ZMod 2)).injective
  ext j
  fin_cases j <;> simp [charTwoCounterexampleMap]

/-- Characteristic-$2$ sharpness witness for `PaperLib.Module.Basis.isCommutingMap_iff` and
`PaperLib.LinearMap.isCommutingMap_iff_forall_lie_eq`: on the $2$-dimensional non-unital
`ZMod 2`-algebra `PaperLib.Matrix.topRowSubalgebra (ZMod 2)` with basis
`b = PaperLib.Matrix.topRowBasis (ZMod 2)`, the linear map
`θ = PaperLib.Matrix.charTwoCounterexampleMap` satisfies `⁅θ (b i), b j⁆ = ⁅b i, θ (b j)⁆` for
all `i, j`, yet `θ` is *not* a commuting map (`⁅θ (b 0), b 0⁆ = b 1 ≠ 0`). -/
theorem charTwoCounterexampleMap_lie_topRowBasis_and_not_isCommutingMap :
    (∀ i j : Fin 2,
      ⁅charTwoCounterexampleMap (topRowBasis (ZMod 2) i), topRowBasis (ZMod 2) j⁆ =
        ⁅topRowBasis (ZMod 2) i, charTwoCounterexampleMap (topRowBasis (ZMod 2) j)⁆) ∧
      ¬ LinearMap.IsCommutingMap charTwoCounterexampleMap := by
  have hlie10 : ⁅topRowBasis (ZMod 2) 1, topRowBasis (ZMod 2) 0⁆ = topRowBasis (ZMod 2) 1 := by
    apply (topRowLinearEquiv (ZMod 2)).injective; ext j
    change ((topRowBasis (ZMod 2) 1 * topRowBasis (ZMod 2) 0).val -
      (topRowBasis (ZMod 2) 0 * topRowBasis (ZMod 2) 1).val) 0 j = _
    rw [_root_.Matrix.sub_apply, mul_val_zero_apply, mul_val_zero_apply]; fin_cases j <;> simp
  have hlie01 : ⁅topRowBasis (ZMod 2) 0, topRowBasis (ZMod 2) 1⁆ = topRowBasis (ZMod 2) 1 := by
    apply (topRowLinearEquiv (ZMod 2)).injective; ext j
    change ((topRowBasis (ZMod 2) 0 * topRowBasis (ZMod 2) 1).val -
      (topRowBasis (ZMod 2) 1 * topRowBasis (ZMod 2) 0).val) 0 j = _
    rw [_root_.Matrix.sub_apply, mul_val_zero_apply, mul_val_zero_apply]; fin_cases j <;> simp
  refine ⟨fun i j ↦ ?_, fun hcomm ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hlie10, hlie01, Ring.lie_def]
  · have h0 := hcomm (topRowBasis (ZMod 2) 0)
    rw [charTwoCounterexampleMap_topRowBasis_zero, hlie10] at h0
    have h01 := congrArg (fun X : topRowSubalgebra (ZMod 2) ↦ X.val 0 1) h0
    simp at h01

/-- Concrete improper standard commuting map witness over `ℚ`: on the nontrivial non-unital
`ℚ`-algebra `PaperLib.Matrix.topRowSubalgebra ℚ`, the identity map `LinearMap.id` is a standard
commuting map that is improper (`¬ PaperLib.LinearMap.IsProperCommutingMap`), separating
`PaperLib.LinearMap.IsStandardCommutingMap` from `PaperLib.LinearMap.IsProperCommutingMap` in the
non-unital setting. -/
theorem isStandardCommutingMap_and_isImproperCommutingMap_id_topRowSubalgebra_rat :
    LinearMap.IsStandardCommutingMap
        (_root_.LinearMap.id : topRowSubalgebra ℚ →ₗ[ℚ] topRowSubalgebra ℚ) ∧
      LinearMap.IsImproperCommutingMap
        (_root_.LinearMap.id : topRowSubalgebra ℚ →ₗ[ℚ] topRowSubalgebra ℚ) := by
  refine ⟨LinearMap.isStandardCommutingMap_id, LinearMap.isCommutingMap_id, ?_⟩
  rintro ⟨z, hz, μ, hμ, hid_eq⟩
  rw [center_topRowSubalgebra, NonUnitalAlgebra.mem_bot] at hz
  have hμ0 : μ (topRowBasis ℚ 0) = 0 := by
    have hmem := hμ (topRowBasis ℚ 0)
    rwa [center_topRowSubalgebra, NonUnitalAlgebra.mem_bot] at hmem
  have hb0 := hid_eq (topRowBasis ℚ 0)
  rw [hz, zero_mul, zero_add, hμ0, _root_.LinearMap.id_apply] at hb0
  have h00 := congrArg (fun X : topRowSubalgebra ℚ ↦ X.val 0 0) hb0
  simp at h00

end Witnesses

end Matrix

end PaperLib
