module

public import PaperLib.Analysis.VonNeumannAlgebra.CuculescuMaximal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Exact Factorization, Logmodularity, Weak Factorization, and Two-Step Schur–Cholesky

This module develops the general theory of relative invertibility $\mathcal{A}^{-1}$, exact
factorization, logmodularity, and weak factorization in unital $C^*$-algebras and concrete von
Neumann algebras, including isomorphism and unitary-conjugation invariance, polar-unitary and
adjoint characterizations, uniqueness up to diagonal unitaries, the Bhat–Kumar upgrade from weak to
exact factorization for invariant-projection subalgebras of finite von Neumann algebras (with
unilateral-shift sharpness on $\ell^2(\mathbb{N})$), and unconditional two-step Schur–Cholesky
factorization in arbitrary von Neumann algebras.

## Main declarations

* `CStarAlgebra.invIn`, `CStarAlgebra.HasFactorization`, `CStarAlgebra.IsLogmodular`,
  `CStarAlgebra.HasWeakFactorization`: relative invertibility $\mathcal{A}^{-1}$, exact
  factorization, logmodularity, and weak factorization in unital $C^*$-algebras.
* `CStarAlgebra.HasFactorization.isLogmodular`, `CStarAlgebra.hasFactorization_univ`,
  `CStarAlgebra.hasWeakFactorization_univ`, `CStarAlgebra.not_isLogmodular_empty`,
  `CStarAlgebra.not_isLogmodular_singleton_zero`,
  `CStarAlgebra.not_hasWeakFactorization_singleton_zero`: monotonicity and `[Nontrivial]`
  positive/negative witnesses.
* `CStarAlgebra.StarAlgEquiv.invIn_image`, `CStarAlgebra.StarAlgEquiv.hasFactorization_image_iff`,
  `CStarAlgebra.StarAlgEquiv.isLogmodular_image_iff`,
  `CStarAlgebra.StarAlgEquiv.hasWeakFactorization_image_iff`: invariance
  under unital $*$-algebra equivalences.
* `CStarAlgebra.hasFactorization_iff_exists_unitary_mul`, `CStarAlgebra.hasFactorization_star_iff`,
  `CStarAlgebra.tendsto_mul_star_self_one_of_tendsto_star_mul_self_one`,
  `CStarAlgebra.isLogmodular_star_iff`, `CStarAlgebra.unitary_diag_of_star_mul_self_eq`:
  polar-unitary equivalences, adjoint symmetry, and uniqueness up to diagonal unitaries.
* `VonNeumannAlgebra.invProjAlg`,
  `VonNeumannAlgebra.hasFactorization_invProjAlg_of_hasWeakFactorization`,
  `VonNeumannAlgebra.exists_isometry_mul_star_ne_one_lp_nat`: invariant-projection subalgebras,
  finite weak-to-exact upgrade, and unilateral-shift sharpness on $\ell^2(\mathbb{N})$.
* `VonNeumannAlgebra.hasFactorization_invProjAlg_singleton`,
  `VonNeumannAlgebra.isLogmodular_invProjAlg_singleton`: unconditional two-step Schur–Cholesky
  factorization in arbitrary concrete von Neumann algebras.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal Pointwise Ring

namespace CStarAlgebra

section Definitions

variable {M : Type*}

/-- Given a subset `A` of a monoid `M`, `invIn A` is the relative invertible set
$\mathcal{A}^{-1} = \{a \in \mathcal{A} : \exists b \in \mathcal{A},\, a b = 1 \wedge b a = 1\}$. -/
def invIn [Monoid M] (A : Set M) : Set M :=
  {a ∈ A | ∃ b ∈ A, a * b = 1 ∧ b * a = 1}

theorem invIn_def [Monoid M] (A : Set M) :
    invIn A = {a ∈ A | ∃ b ∈ A, a * b = 1 ∧ b * a = 1} := rfl

@[simp, grind =]
theorem mem_invIn_iff [Monoid M] {A : Set M} {a : M} :
    a ∈ invIn A ↔ a ∈ A ∧ ∃ b ∈ A, a * b = 1 ∧ b * a = 1 := Iff.rfl

theorem isUnit_of_mem_invIn [Monoid M] {A : Set M} {a : M} (ha : a ∈ invIn A) : IsUnit a :=
  let ⟨b, _, hab, hba⟩ := ha.2; isUnit_iff_exists.mpr ⟨b, hab, hba⟩

theorem mem_invIn_iff_isUnit_and_ringInverse_mem [Ring M] {A : Set M} {a : M} :
    a ∈ invIn A ↔ a ∈ A ∧ IsUnit a ∧ a⁻¹ʳ ∈ A := by
  refine ⟨fun ⟨ha, b, hb, hab, hba⟩ ↦ ?_, fun ⟨ha, hu, hinv⟩ ↦ ?_⟩
  · let u : Mˣ := ⟨a, b, hab, hba⟩
    have hu_coe : (u : M) = a := rfl
    exact ⟨ha, u.isUnit, by rw [← hu_coe, Ring.inverse_unit]; exact hb⟩
  · rcases hu with ⟨u, rfl⟩
    rw [Ring.inverse_unit] at hinv
    exact ⟨ha, ↑u⁻¹, hinv, u.mul_inv, u.inv_mul⟩

theorem ringInverse_mem_invIn [Ring M] {A : Set M} {a : M} (ha : a ∈ invIn A) :
    a⁻¹ʳ ∈ invIn A := by
  obtain ⟨haA, ⟨u, rfl⟩, hinv⟩ := mem_invIn_iff_isUnit_and_ringInverse_mem.mp ha
  rw [Ring.inverse_unit] at hinv ⊢
  exact ⟨hinv, u, haA, u.inv_mul, u.mul_inv⟩

theorem mul_mem_invIn [Monoid M] {A : Set M} (hA : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    {a b : M} (ha : a ∈ invIn A) (hb : b ∈ invIn A) : a * b ∈ invIn A := by
  rcases ha with ⟨ha, a', ha', haa', ha'a⟩
  rcases hb with ⟨hb, b', hb', hbb', hb'b⟩
  refine ⟨hA a ha b hb, b' * a', hA b' hb' a' ha', ?_, ?_⟩
  · calc a * b * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
      _ = 1 := by rw [hbb', mul_one, haa']
  · calc b' * a' * (a * b) = b' * (a' * a) * b := by simp only [mul_assoc]
      _ = 1 := by rw [ha'a, mul_one, hb'b]

@[gcongr]
theorem invIn_mono [Monoid M] {A B : Set M} (h : A ⊆ B) : invIn A ⊆ invIn B :=
  fun _ ⟨ha, b, hb, hab, hba⟩ ↦ ⟨h ha, b, h hb, hab, hba⟩

@[simp]
theorem invIn_star [Monoid M] [StarMul M] (A : Set M) : invIn (star A) = star (invIn A) := by
  ext a
  simp only [mem_invIn_iff, Set.mem_star]
  refine ⟨fun ⟨ha, b, hb, hab, hba⟩ ↦ ⟨ha, star b, hb, ?_, ?_⟩,
    fun ⟨ha, b, hb, hab, hba⟩ ↦ ⟨ha, star b, by simpa using hb, ?_, ?_⟩⟩
  · rw [← star_mul, hba, star_one]
  · rw [← star_mul, hab, star_one]
  · exact star_injective (by rw [star_mul, star_star, hba, star_one])
  · exact star_injective (by rw [star_mul, star_star, hab, star_one])

/-- A subset `A` of an ordered monoid `M` with `0` and `star` **has factorization** in `M` if
every strictly positive $x \in M_+^{-1}$ factors as $a^* a = x$ with $a \in \mathcal{A}^{-1}$. -/
def HasFactorization [LE M] [Monoid M] [Zero M] [Star M] (A : Set M) : Prop :=
  ∀ x : M, IsStrictlyPositive x → ∃ a ∈ invIn A, star a * a = x

theorem hasFactorization_def [LE M] [Monoid M] [Zero M] [Star M] (A : Set M) :
    HasFactorization A = ∀ x : M, IsStrictlyPositive x → ∃ a ∈ invIn A, star a * a = x := rfl

@[simp, grind =]
theorem hasFactorization_iff [LE M] [Monoid M] [Zero M] [Star M] {A : Set M} :
    HasFactorization A ↔ ∀ x : M, IsStrictlyPositive x → ∃ a ∈ invIn A, star a * a = x := Iff.rfl

/-- A subset `A` of a normed ring `M` with order and `star` is **logmodular** in `M` if for every
strictly positive $x \in M_+^{-1}$ and $\varepsilon > 0$ there exists $a \in \mathcal{A}^{-1}$
with $\|a^* a - x\| < \varepsilon$. -/
def IsLogmodular [SeminormedRing M] [LE M] [Star M] (A : Set M) : Prop :=
  ∀ x : M, IsStrictlyPositive x → ∀ ε : ℝ, 0 < ε → ∃ a ∈ invIn A, ‖star a * a - x‖ < ε

theorem isLogmodular_def [SeminormedRing M] [LE M] [Star M] (A : Set M) :
    IsLogmodular A =
      ∀ x : M, IsStrictlyPositive x → ∀ ε : ℝ, 0 < ε → ∃ a ∈ invIn A, ‖star a * a - x‖ < ε := rfl

@[simp, grind =]
theorem isLogmodular_iff [SeminormedRing M] [LE M] [Star M] {A : Set M} :
    IsLogmodular A ↔
      ∀ x : M, IsStrictlyPositive x → ∀ ε : ℝ, 0 < ε → ∃ a ∈ invIn A, ‖star a * a - x‖ < ε :=
  Iff.rfl

/-- Closure characterization of logmodularity: `A` is logmodular iff every strictly positive
element lies in `closure {star a * a | a ∈ invIn A}`. -/
theorem isLogmodular_iff_subset_closure [SeminormedRing M] [LE M] [Star M] {A : Set M} :
    IsLogmodular A ↔ {x : M | IsStrictlyPositive x} ⊆ closure {star a * a | a ∈ invIn A} := by
  simp only [isLogmodular_iff, Set.subset_def, Set.mem_ofPred_eq, Metric.mem_closure_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, hnorm⟩
    exact ⟨star a * a, ⟨a, ha, rfl⟩, by rwa [dist_eq_norm, norm_sub_rev]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hdist⟩
    exact ⟨a, ha, by rwa [dist_eq_norm, norm_sub_rev] at hdist⟩

/-- A subset `A` of an ordered type `M` with `*`, `0`, and `star` has the **weak factorization
property** in `M` if every nonnegative element $x \ge 0$ factors as $a^* a = x$ with $a \in A$. -/
def HasWeakFactorization [LE M] [Mul M] [Zero M] [Star M] (A : Set M) : Prop :=
  ∀ x : M, 0 ≤ x → ∃ a ∈ A, star a * a = x

theorem hasWeakFactorization_def [LE M] [Mul M] [Zero M] [Star M] (A : Set M) :
    HasWeakFactorization A = ∀ x : M, 0 ≤ x → ∃ a ∈ A, star a * a = x := rfl

@[simp, grind =]
theorem hasWeakFactorization_iff [LE M] [Mul M] [Zero M] [Star M] {A : Set M} :
    HasWeakFactorization A ↔ ∀ x : M, 0 ≤ x → ∃ a ∈ A, star a * a = x := Iff.rfl

/-- Exact factorization implies logmodularity. -/
theorem HasFactorization.isLogmodular [SeminormedRing M] [LE M] [Star M] {A : Set M}
    (hA : HasFactorization A) : IsLogmodular A := fun x hx ε hε ↦ by
  obtain ⟨a, ha, rfl⟩ := hA x hx
  exact ⟨a, ha, by simpa using hε⟩

theorem HasFactorization.mono [LE M] [Monoid M] [Zero M] [Star M] {A B : Set M}
    (hA : HasFactorization A) (hAB : A ⊆ B) : HasFactorization B :=
  fun x hx ↦ let ⟨a, ha, hax⟩ := hA x hx; ⟨a, invIn_mono hAB ha, hax⟩

theorem IsLogmodular.mono [SeminormedRing M] [LE M] [Star M] {A B : Set M}
    (hA : IsLogmodular A) (hAB : A ⊆ B) : IsLogmodular B :=
  fun x hx ε hε ↦ let ⟨a, ha, hax⟩ := hA x hx ε hε; ⟨a, invIn_mono hAB ha, hax⟩

theorem HasWeakFactorization.mono [LE M] [Mul M] [Zero M] [Star M] {A B : Set M}
    (hA : HasWeakFactorization A) (hAB : A ⊆ B) : HasWeakFactorization B :=
  fun x hx ↦ let ⟨a, ha, hax⟩ := hA x hx; ⟨a, hAB ha, hax⟩

end Definitions

section Calculus

variable {M N : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

/-- In any unital $C^*$-algebra `M`, `Set.univ` has exact factorization. -/
theorem hasFactorization_univ : HasFactorization (Set.univ : Set M) := fun x hx ↦ by
  obtain ⟨u, hu, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hx
  rcases hu with ⟨v, rfl⟩
  exact ⟨v, ⟨ trivial, ↑v⁻¹, trivial, v.mul_inv, v.inv_mul ⟩, rfl⟩

/-- In any unital $C^*$-algebra `M`, `Set.univ` has the weak factorization property. -/
theorem hasWeakFactorization_univ : HasWeakFactorization (Set.univ : Set M) := fun x hx ↦
  ⟨CFC.sqrt x, trivial, by rw [(CFC.sqrt_nonneg x).star_eq, CFC.sqrt_mul_sqrt_self x hx]⟩

/-- The empty set is never logmodular in a unital $C^*$-algebra. -/
theorem not_isLogmodular_empty : ¬ IsLogmodular (∅ : Set M) := fun h ↦ by
  obtain ⟨a, ha, -⟩ := h 1 isStrictlyPositive_one 1 one_pos
  exact ha.1

/-- In any nontrivial unital $C^*$-algebra, `{0}` is not logmodular (and hence fails exact
factorization). -/
theorem not_isLogmodular_singleton_zero [Nontrivial M] : ¬ IsLogmodular ({0} : Set M) := fun h ↦ by
  obtain ⟨a, ⟨rfl, b, _, hab, -⟩, -⟩ := h 1 isStrictlyPositive_one (1 / 2) (by positivity)
  rw [zero_mul] at hab
  exact zero_ne_one hab

/-- In any nontrivial unital $C^*$-algebra, `{0}` fails the weak factorization property. -/
theorem not_hasWeakFactorization_singleton_zero [Nontrivial M] :
    ¬ HasWeakFactorization ({0} : Set M) := fun h ↦ by
  obtain ⟨a, ha, h1⟩ := h 1 zero_le_one
  rw [Set.mem_singleton_iff.mp ha, star_zero, zero_mul] at h1
  exact zero_ne_one h1

end Calculus

section StarAlgEquivInvariance

variable {M N : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

private lemma starAlgEquiv_map_nonneg (e : M ≃⋆ₐ[ℂ] N) {x : M} (hx : 0 ≤ x) : 0 ≤ e x := by
  have hsq : x = star (CFC.sqrt x) * CFC.sqrt x := by
    rw [(CFC.sqrt_nonneg x).star_eq, CFC.sqrt_mul_sqrt_self x hx]
  rw [hsq, map_mul, map_star]
  exact star_mul_self_nonneg (e (CFC.sqrt x))

omit [PartialOrder M] [StarOrderedRing M] [PartialOrder N] [StarOrderedRing N] in
theorem StarAlgEquiv.invIn_image (e : M ≃⋆ₐ[ℂ] N) (A : Set M) :
    CStarAlgebra.invIn (e '' A) = e '' CStarAlgebra.invIn A := by
  ext y
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, hba⟩
    refine ⟨a, ⟨ha, b, hb, ?_, ?_⟩, rfl⟩
    · exact EquivLike.injective e (by rw [map_mul, map_one, hab])
    · exact EquivLike.injective e (by rw [map_mul, map_one, hba])
  · rintro ⟨a, ⟨ha, b, hb, hab, hba⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, by rw [← map_mul, hab, map_one],
      by rw [← map_mul, hba, map_one]⟩

/-- Unital $*$-isomorphisms preserve exact factorization. -/
theorem StarAlgEquiv.hasFactorization_image_iff (e : M ≃⋆ₐ[ℂ] N) {A : Set M} :
    CStarAlgebra.HasFactorization (e '' A) ↔ CStarAlgebra.HasFactorization A := by
  constructor
  · intro h x hx
    have hex : IsStrictlyPositive (e x) := by
      rw [IsStrictlyPositive.iff_of_unital] at hx ⊢
      exact ⟨starAlgEquiv_map_nonneg e hx.1, hx.2.map e⟩
    obtain ⟨_, hy_inv, hy_eq⟩ := h (e x) hex
    rw [StarAlgEquiv.invIn_image] at hy_inv
    rcases hy_inv with ⟨a, ha, rfl⟩
    exact ⟨a, ha, EquivLike.injective e (by rw [map_mul, map_star, hy_eq])⟩
  · intro h y hy
    have hx : IsStrictlyPositive (e.symm y) := by
      rw [IsStrictlyPositive.iff_of_unital] at hy ⊢
      exact ⟨starAlgEquiv_map_nonneg e.symm hy.1, hy.2.map e.symm⟩
    obtain ⟨a, ha, hax⟩ := h (e.symm y) hx
    refine ⟨e a, ?_, by simpa [map_mul, map_star] using congrArg e hax⟩
    rw [StarAlgEquiv.invIn_image]
    exact ⟨a, ha, rfl⟩

/-- Unital $*$-isomorphisms preserve logmodularity. -/
theorem StarAlgEquiv.isLogmodular_image_iff (e : M ≃⋆ₐ[ℂ] N) {A : Set M} :
    CStarAlgebra.IsLogmodular (e '' A) ↔ CStarAlgebra.IsLogmodular A := by
  constructor
  · intro h x hx ε hε
    have hex : IsStrictlyPositive (e x) := by
      rw [IsStrictlyPositive.iff_of_unital] at hx ⊢
      exact ⟨starAlgEquiv_map_nonneg e hx.1, hx.2.map e⟩
    obtain ⟨_, hy_inv, hy_lt⟩ := h (e x) hex ε hε
    rw [StarAlgEquiv.invIn_image] at hy_inv
    rcases hy_inv with ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hnorm := _root_.StarAlgEquiv.norm_map e (star a * a - x)
    rw [map_sub, map_mul, map_star] at hnorm
    exact hnorm.symm.trans_lt hy_lt
  · intro h y hy ε hε
    have hx : IsStrictlyPositive (e.symm y) := by
      rw [IsStrictlyPositive.iff_of_unital] at hy ⊢
      exact ⟨starAlgEquiv_map_nonneg e.symm hy.1, hy.2.map e.symm⟩
    obtain ⟨a, ha, ha_lt⟩ := h (e.symm y) hx ε hε
    refine ⟨e a, by rw [StarAlgEquiv.invIn_image]; exact ⟨a, ha, rfl⟩, ?_⟩
    have hnorm := _root_.StarAlgEquiv.norm_map e (star a * a - e.symm y)
    rw [map_sub, map_mul, map_star, _root_.StarAlgEquiv.apply_symm_apply] at hnorm
    exact hnorm.trans_lt ha_lt

/-- Unital $*$-isomorphisms preserve the weak factorization property. -/
theorem StarAlgEquiv.hasWeakFactorization_image_iff (e : M ≃⋆ₐ[ℂ] N) {A : Set M} :
    CStarAlgebra.HasWeakFactorization (e '' A) ↔ CStarAlgebra.HasWeakFactorization A := by
  constructor
  · intro h x hx
    obtain ⟨_, ⟨a, ha, rfl⟩, hy⟩ := h (e x) (starAlgEquiv_map_nonneg e hx)
    exact ⟨a, ha, EquivLike.injective e (by rw [map_mul, map_star, hy])⟩
  · intro h y hy
    obtain ⟨a, ha, hax⟩ := h (e.symm y) (starAlgEquiv_map_nonneg e.symm hy)
    exact ⟨e a, ⟨a, ha, rfl⟩, by simpa [map_mul, map_star] using congrArg e hax⟩

end StarAlgEquivInvariance

section PolarAndUniqueness

variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]

/-- Polar-unitary characterization of exact factorization: `A` has factorization in `M` iff for
every invertible `g : M`, there exists `u ∈ unitary M` such that `u * g ∈ invIn A`. -/
theorem hasFactorization_iff_exists_unitary_mul {A : Set M} :
    HasFactorization A ↔ ∀ g : M, IsUnit g → ∃ u : unitary M, (u : M) * g ∈ invIn A := by
  constructor
  · intro hA g hg
    rcases hg with ⟨v, rfl⟩
    have hx : IsStrictlyPositive (star (v : M) * v) :=
      IsStrictlyPositive.iff_of_unital.mpr ⟨star_mul_self_nonneg _, v.isUnit.star.mul v.isUnit⟩
    obtain ⟨a, ha, hax⟩ := hA (star (v : M) * v) hx
    let u₀ : M := a * ↑v⁻¹
    have hu_left : star u₀ * u₀ = 1 := by
      dsimp [u₀]
      calc star (a * ↑v⁻¹) * (a * ↑v⁻¹)
          = star (↑v⁻¹ : M) * (star a * a) * ↑v⁻¹ := by rw [star_mul]; simp only [mul_assoc]
        _ = star (↑v⁻¹ : M) * star (v : M) * (v * ↑v⁻¹) := by rw [hax]; simp only [mul_assoc]
        _ = 1 := by rw [v.mul_inv, mul_one, ← star_mul, v.mul_inv, star_one]
    obtain ⟨ua, rfl⟩ := isUnit_of_mem_invIn ha
    let w : Mˣ := ua * v⁻¹
    have hw_coe : (w : M) = u₀ := rfl
    have hu_right : u₀ * star u₀ = 1 := by
      have hmid : u₀ * star u₀ = (w : M) * (star u₀ * u₀) * ↑w⁻¹ := by
        calc u₀ * star u₀ = u₀ * star u₀ * ((w : M) * ↑w⁻¹) := by rw [w.mul_inv, mul_one]
          _ = u₀ * (star u₀ * u₀) * ↑w⁻¹ := by rw [← hw_coe]; simp only [mul_assoc]
          _ = (w : M) * (star u₀ * u₀) * ↑w⁻¹ := by rw [hw_coe]
      rw [hmid, hu_left, mul_one, w.mul_inv]
    refine ⟨⟨u₀, Unitary.mem_iff.mpr ⟨hu_left, hu_right⟩⟩, ?_⟩
    simpa [u₀, mul_assoc] using ha
  · intro h x hx
    have hs : IsStrictlyPositive (CFC.sqrt x) := IsStrictlyPositive.sqrt x hx
    obtain ⟨u, hu⟩ := h (CFC.sqrt x) (IsStrictlyPositive.iff_of_unital.mp hs).2
    refine ⟨(u : M) * CFC.sqrt x, hu, ?_⟩
    calc star ((u : M) * CFC.sqrt x) * ((u : M) * CFC.sqrt x)
        = star (CFC.sqrt x) * (star (u : M) * u) * CFC.sqrt x := by
          rw [star_mul]; simp only [mul_assoc]
      _ = CFC.sqrt x * CFC.sqrt x := by
          rw [(Unitary.mem_iff.mp u.property).1, mul_one, (CFC.sqrt_nonneg x).star_eq]
      _ = x := CFC.sqrt_mul_sqrt_self x (IsStrictlyPositive.iff_of_unital.mp hx).1

/-- Exact factorization is symmetric under taking the adjoint set `star A`. -/
theorem hasFactorization_star_iff {A : Set M} :
    HasFactorization (star A) ↔ HasFactorization A := by
  suffices h : ∀ B : Set M, HasFactorization B → HasFactorization (star B) from
    ⟨fun hs ↦ star_star A ▸ h (star A) hs, h A⟩
  intro B hB
  rw [hasFactorization_iff_exists_unitary_mul] at hB ⊢
  intro g hg
  rcases hg with ⟨v, rfl⟩
  have hvs : IsUnit (star (↑v⁻¹ : M)) := v⁻¹.isUnit.star
  obtain ⟨u, hu⟩ := hB (star (↑v⁻¹ : M)) hvs
  have hinv := ringInverse_mem_invIn hu
  refine ⟨u, ?_⟩
  rw [invIn_star, Set.mem_star]
  obtain ⟨w, hw⟩ := isUnit_of_mem_invIn hu
  have hprod : ((u : M) * star (↑v⁻¹ : M)) * star ((u : M) * v) = 1 := by
    calc ((u : M) * star (↑v⁻¹ : M)) * star ((u : M) * v)
        = (u : M) * star (↑v⁻¹ : M) * (star (v : M) * star (u : M)) := by rw [star_mul]
      _ = (u : M) * (star (v * ↑v⁻¹ : M)) * star (u : M) := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [v.mul_inv, star_one, mul_one, (Unitary.mem_iff.mp u.property).2]
  have heq : star ((u : M) * v) = ((u : M) * star (↑v⁻¹ : M))⁻¹ʳ := by
    rw [← hw, Ring.inverse_unit]
    exact Units.inv_eq_of_mul_eq_one_right (hw ▸ hprod) |>.symm
  rwa [star_mul, ← star_mul, heq]

omit [PartialOrder M] [StarOrderedRing M] in
/-- **Asymptotic unitary lemma**: if a sequence `c : ℕ → M` of invertible elements satisfies
`star (c n) * c n → 1` in norm, then `c n * star (c n) → 1` in norm and `‖(c n)⁻¹ʳ‖` is
eventually bounded by `2`. -/
theorem tendsto_mul_star_self_one_of_tendsto_star_mul_self_one {c : ℕ → M}
    (hc : ∀ n, IsUnit (c n))
    (hlim : Tendsto (fun n ↦ star (c n) * c n) atTop (𝓝 (1 : M))) :
    Tendsto (fun n ↦ c n * star (c n)) atTop (𝓝 (1 : M)) ∧
      ∀ᶠ n in atTop, ‖(c n)⁻¹ʳ‖ ≤ 2 := by
  have hev : ∀ᶠ n in atTop, ‖(1 : M) - star (c n) * c n‖ < (1 / 2 : ℝ) := by
    have h0 : Tendsto (fun n ↦ ‖(1 : M) - star (c n) * c n‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := (1 : M))).sub hlim).norm
    exact h0.eventually (gt_mem_nhds (by positivity))
  have hnorm_c : ∀ᶠ n in atTop, ‖c n‖ ≤ 2 := by
    filter_upwards [hev] with n hn
    have hsq : ‖c n‖ ^ 2 < 2 := by
      have h1 : ‖star (c n) * c n‖ ≤ ‖(1 : M)‖ + ‖star (c n) * c n - 1‖ := by
        simpa using norm_add_le (1 : M) (star (c n) * c n - 1)
      have h11 : ‖(1 : M)‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial M with _ | _
        · rw [Subsingleton.elim (1 : M) 0, norm_zero]; exact zero_le_one
        · exact norm_one.le
      rw [CStarRing.norm_star_mul_self, ← sq, norm_sub_rev] at h1
      linarith
    nlinarith [norm_nonneg (c n)]
  have hinv_bound : ∀ᶠ n in atTop, ‖(c n)⁻¹ʳ‖ ≤ 2 := by
    have h_inv : Tendsto (fun n ↦ (star (c n) * c n)⁻¹ʳ) atTop (𝓝 ((1 : M)⁻¹ʳ)) :=
      (NormedRing.inverse_continuousAt (1 : Mˣ)).tendsto.comp hlim
    have h_norm : Tendsto (fun n ↦ √‖(star (c n) * c n)⁻¹ʳ‖) atTop (𝓝 √‖(1 : M)⁻¹ʳ‖) :=
      (Real.continuous_sqrt.tendsto _).comp h_inv.norm
    have h1_le : √‖(1 : M)⁻¹ʳ‖ < 2 := by
      rw [Ring.inverse_one]
      rcases subsingleton_or_nontrivial M with _ | _
      · rw [Subsingleton.elim (1 : M) 0, norm_zero, Real.sqrt_zero]; positivity
      · rw [norm_one, Real.sqrt_one]; norm_num
    filter_upwards [h_norm.eventually (gt_mem_nhds h1_le)] with n hn
    have hcn := hc n
    have hle : ‖(c n)⁻¹ʳ‖ ≤ √‖(star (c n) * c n)⁻¹ʳ‖ := by
      rw [Ring.inverse_mul (.inr hcn), Ring.inverse_star, CStarRing.norm_self_mul_star, ← sq,
        Real.sqrt_sq (norm_nonneg _)]
    exact hle.trans hn.le
  refine ⟨?_, hinv_bound⟩
  have hzero : Tendsto (fun n ↦ ‖c n * star (c n) - 1‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (show Tendsto (fun n ↦ 4 * ‖star (c n) * c n - 1‖) atTop (𝓝 0) by
        simpa using ((hlim.sub_const 1).norm.const_mul 4))
    filter_upwards [hnorm_c, hinv_bound] with n hcn hcinv
    rcases hc n with ⟨u, hu⟩
    have hid : c n * star (c n) - 1 = c n * (star (c n) * c n - 1) * (c n)⁻¹ʳ := by
      rw [← hu, Ring.inverse_unit, mul_sub, mul_one, sub_mul]
      have h1 : (u : M) * (star (u : M) * u) * ↑u⁻¹ - (u : M) * ↑u⁻¹ =
          (u : M) * star (u : M) - 1 := by
        calc (u : M) * (star (u : M) * u) * ↑u⁻¹ - (u : M) * ↑u⁻¹
            = (u : M) * star (u : M) * (u * ↑u⁻¹) - (u : M) * ↑u⁻¹ := by simp only [mul_assoc]
          _ = (u : M) * star (u : M) - 1 := by rw [u.mul_inv, mul_one]
      exact h1.symm
    rw [hid]
    calc ‖c n * (star (c n) * c n - 1) * (c n)⁻¹ʳ‖
        ≤ ‖c n‖ * ‖star (c n) * c n - 1‖ * ‖(c n)⁻¹ʳ‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr; exact norm_mul_le _ _
      _ ≤ 2 * ‖star (c n) * c n - 1‖ * 2 := by gcongr
      _ = 4 * ‖star (c n) * c n - 1‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hzero

/-- Logmodularity is symmetric under taking the adjoint set `star A`. -/
theorem isLogmodular_star_iff {A : Set M} :
    IsLogmodular (star A) ↔ IsLogmodular A := by
  suffices h : ∀ B : Set M, IsLogmodular B → IsLogmodular (star B) from
    ⟨fun hs ↦ star_star A ▸ h (star A) hs, h A⟩
  intro B hB x hx ε hε
  have hxinv : IsStrictlyPositive (x⁻¹ʳ) := IsStrictlyPositive.ringInverse hx
  have hs : IsStrictlyPositive (CFC.sqrt x) := IsStrictlyPositive.sqrt x hx
  have hsq_unit : IsUnit (CFC.sqrt x) := (IsStrictlyPositive.iff_of_unital.mp hs).2
  have choose_seq : ∀ n : ℕ, ∃ a ∈ invIn B, ‖star a * a - x⁻¹ʳ‖ < (1 / ((n : ℝ) + 1)) :=
    fun n ↦ hB (x⁻¹ʳ) hxinv (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha hdist using choose_seq
  have hlim_a : Tendsto (fun n ↦ star (a n) * a n) atTop (𝓝 (x⁻¹ʳ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → M := fun n ↦ a n * CFC.sqrt x
  have hc_unit : ∀ n, IsUnit (c n) := fun n ↦ (isUnit_of_mem_invIn (ha n)).mul hsq_unit
  have hc_star : Tendsto (fun n ↦ star (c n) * c n) atTop (𝓝 (1 : M)) := by
    have h1 : (fun n ↦ star (c n) * c n) =
        fun n ↦ CFC.sqrt x * (star (a n) * a n) * CFC.sqrt x := by
      ext n; dsimp [c]; rw [star_mul, (CFC.sqrt_nonneg x).star_eq]; simp only [mul_assoc]
    have htarget : CFC.sqrt x * x⁻¹ʳ * CFC.sqrt x = 1 := by
      rcases (IsStrictlyPositive.iff_of_unital.mp hx).2 with ⟨ux, hux⟩
      have hsq_eq : CFC.sqrt x * CFC.sqrt x = ux :=
        (CFC.sqrt_mul_sqrt_self x (IsStrictlyPositive.iff_of_unital.mp hx).1).trans hux.symm
      have hxinv_eq : x⁻¹ʳ = (↑ux⁻¹ : M) := by rw [← hux, Ring.inverse_unit]
      have hcomm : Commute (CFC.sqrt x) (↑ux⁻¹ : M) := by
        apply Commute.units_inv_right
        change CFC.sqrt x * (ux : M) = (ux : M) * CFC.sqrt x
        rw [← hsq_eq, mul_assoc]
      rw [hxinv_eq, mul_assoc, ← hcomm.eq, ← mul_assoc, hsq_eq, ux.mul_inv]
    rw [h1, ← htarget]
    exact ((hlim_a.const_mul (CFC.sqrt x)).mul_const (CFC.sqrt x))
  obtain ⟨hlim_cc, hinv_c⟩ := tendsto_mul_star_self_one_of_tendsto_star_mul_self_one hc_unit hc_star
  let b : ℕ → M := fun n ↦ star ((a n)⁻¹ʳ)
  have hb_mem : ∀ n, b n ∈ invIn (star B) := fun n ↦ by
    rw [invIn_star, Set.mem_star, star_star]
    exact ringInverse_mem_invIn (ha n)
  have hb_bound : ∀ᶠ n in atTop, ‖b n‖ ≤ 2 * ‖CFC.sqrt x‖ := by
    filter_upwards [hinv_c] with n hn
    rcases isUnit_of_mem_invIn (ha n) with ⟨ua, hua⟩
    rcases hsq_unit with ⟨us, hus⟩
    have hainv : (a n)⁻¹ʳ = CFC.sqrt x * (c n)⁻¹ʳ := by
      dsimp [c]
      rw [← hua, ← hus, show (ua : M) * us = ↑(ua * us) from rfl, Ring.inverse_unit,
        Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← mul_assoc, us.mul_inv, one_mul]
    dsimp only [b]
    rw [norm_star, hainv]
    exact (norm_mul_le _ _).trans (by rw [mul_comm]; gcongr)
  have hlim_b : Tendsto (fun n ↦ ‖star (b n) * b n - x‖) atTop (𝓝 0) := by
    have hzero := (tendsto_iff_norm_sub_tendsto_zero.mp hlim_cc).const_mul ((2 * ‖CFC.sqrt x‖) ^ 2)
    rw [mul_zero] at hzero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [hb_bound] with n hbn
    rcases isUnit_of_mem_invIn (ha n) with ⟨ua, hua⟩
    have hcc : c n * star (c n) = (ua : M) * x * star (ua : M) := by
      dsimp [c]
      rw [← hua, star_mul, (CFC.sqrt_nonneg x).star_eq]
      calc (ua : M) * CFC.sqrt x * (CFC.sqrt x * star (ua : M))
          = (ua : M) * (CFC.sqrt x * CFC.sqrt x) * star (ua : M) := by simp only [mul_assoc]
        _ = (ua : M) * x * star (ua : M) := by
          rw [CFC.sqrt_mul_sqrt_self x (IsStrictlyPositive.iff_of_unital.mp hx).1]
    have hid : x - star (b n) * b n =
        star (b n) * (c n * star (c n) - 1) * b n := by
      dsimp [b]
      rw [← hua, Ring.inverse_unit, star_star, hcc, mul_sub, mul_one, sub_mul]
      have h1 : (↑ua⁻¹ : M) * ((ua : M) * x * star (ua : M)) * star (↑ua⁻¹ : M) = x := by
        calc (↑ua⁻¹ : M) * ((ua : M) * x * star (ua : M)) * star (↑ua⁻¹ : M)
            = (↑ua⁻¹ * ua : M) * x * (star (ua : M) * star (↑ua⁻¹ : M)) := by simp only [mul_assoc]
          _ = x := by rw [ua.inv_mul, one_mul, ← star_mul, ua.inv_mul, star_one, mul_one]
      rw [h1]
    rw [norm_sub_rev, hid]
    calc ‖star (b n) * (c n * star (c n) - 1) * b n‖
        ≤ ‖star (b n)‖ * ‖c n * star (c n) - 1‖ * ‖b n‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr; exact norm_mul_le _ _
      _ = (‖b n‖ * ‖b n‖) * ‖c n * star (c n) - 1‖ := by rw [norm_star]; ring
      _ ≤ ((2 * ‖CFC.sqrt x‖) * (2 * ‖CFC.sqrt x‖)) * ‖c n * star (c n) - 1‖ := by
          gcongr
      _ = (2 * ‖CFC.sqrt x‖) ^ 2 * ‖c n * star (c n) - 1‖ := by ring
  obtain ⟨n, hn⟩ := (hlim_b.eventually (gt_mem_nhds hε)).exists
  exact ⟨b n, hb_mem n, hn⟩

omit [PartialOrder M] [StarOrderedRing M] in
/-- **Uniqueness of Cholesky/Arveson factorization up to diagonal unitary**: if `A` is a
multiplicatively closed subset containing `b₁, b₂ ∈ invIn A` with `star b₁ * b₁ = star b₂ * b₂`,
then `u = b₂ * b₁⁻¹ʳ` belongs to `A ∩ star A ∩ unitary M` and satisfies `u * b₁ = b₂`. -/
theorem unitary_diag_of_star_mul_self_eq {A : Set M}
    (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) {b₁ b₂ : M}
    (hb₁ : b₁ ∈ invIn A) (hb₂ : b₂ ∈ invIn A) (heq : star b₁ * b₁ = star b₂ * b₂) :
    ∃ u : unitary M, (u : M) ∈ A ∧ star (u : M) ∈ A ∧ (u : M) * b₁ = b₂ := by
  have hb₁_inv := ringInverse_mem_invIn hb₁
  have hu_mem : b₂ * b₁⁻¹ʳ ∈ invIn A := mul_mem_invIn hmul hb₂ hb₁_inv
  rcases isUnit_of_mem_invIn hb₁ with ⟨u₁, rfl⟩
  rcases isUnit_of_mem_invIn hb₂ with ⟨u₂, rfl⟩
  let u₀ : M := (u₂ : M) * ↑u₁⁻¹
  have hu₀_eq : u₀ = (u₂ : M) * ((u₁ : M)⁻¹ʳ) := by rw [Ring.inverse_unit]
  have hleft : star u₀ * u₀ = 1 := by
    dsimp [u₀]
    calc star ((u₂ : M) * ↑u₁⁻¹) * ((u₂ : M) * ↑u₁⁻¹)
        = star (↑u₁⁻¹ : M) * (star (u₂ : M) * u₂) * ↑u₁⁻¹ := by
          rw [star_mul]; simp only [mul_assoc]
      _ = star (↑u₁⁻¹ : M) * star (u₁ : M) * (u₁ * ↑u₁⁻¹) := by
          rw [← heq]; simp only [mul_assoc]
      _ = 1 := by rw [u₁.mul_inv, mul_one, ← star_mul, u₁.mul_inv, star_one]
  let w : Mˣ := u₂ * u₁⁻¹
  have hright : u₀ * star u₀ = 1 := by
    calc u₀ * star u₀ = u₀ * star u₀ * ((w : M) * ↑w⁻¹) := by rw [w.mul_inv, mul_one]
      _ = (w : M) * (star u₀ * u₀) * ↑w⁻¹ := by
        change u₀ * star u₀ * (u₀ * ↑w⁻¹) = u₀ * (star u₀ * u₀) * ↑w⁻¹
        simp only [mul_assoc]
      _ = 1 := by rw [hleft, mul_one, w.mul_inv]
  have hstar_eq : star u₀ = (u₁ : M) * ↑u₂⁻¹ := by
    have hinv : star u₀ * (w : M) = 1 := hleft
    have hwinv : (↑w⁻¹ : M) = (u₁ : M) * ↑u₂⁻¹ := by simp [w]
    exact (Units.inv_eq_of_mul_eq_one_left hinv).symm.trans hwinv
  have hu₂_inv : (↑u₂⁻¹ : M) ∈ A := by
    simpa [Ring.inverse_unit] using (ringInverse_mem_invIn hb₂).1
  refine ⟨⟨u₀, Unitary.mem_iff.mpr ⟨hleft, hright⟩⟩,
    by change u₀ ∈ A; rw [hu₀_eq]; exact hu_mem.1, ?_, ?_⟩
  · rw [hstar_eq]
    exact hmul _ hb₁.1 _ hu₂_inv
  · dsimp [u₀]
    rw [mul_assoc, u₁.inv_mul, mul_one]

end PolarAndUniqueness

end CStarAlgebra

namespace VonNeumannAlgebra

section FiniteWeakToExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unital subalgebra $\mathrm{Alg}_M(\mathcal{E}) = \{a \in M : \forall p \in \mathcal{E},\,
\mathrm{IsStarProjection}(p) \implies (1 - p) a p = 0\}$ of elements in `M` leaving every
$*$-projection in `E` invariant. -/
def invProjAlg (M : VonNeumannAlgebra H) (E : Set M) : Subalgebra ℂ M where
  carrier := {a : M | ∀ p ∈ E, IsStarProjection p → (1 - p) * a * p = 0}
  mul_mem' {a b} ha hb p hp hsp := by
    have hbp : b * p = p * b * p := by
      have h := hb p hp hsp; rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h; exact h
    calc (1 - p) * (a * b) * p = (1 - p) * a * (b * p) := by simp only [mul_assoc]
      _ = (1 - p) * a * (p * b * p) := by rw [hbp]
      _ = ((1 - p) * a * p) * b * p := by simp only [mul_assoc]
      _ = 0 := by rw [ha p hp hsp, zero_mul, zero_mul]
  one_mem' p _ hsp := by rw [mul_one, sub_mul, one_mul, hsp.isIdempotentElem.eq, sub_self]
  add_mem' {a b} ha hb p hp hsp := by
    rw [mul_add, add_mul, ha p hp hsp, hb p hp hsp, add_zero]
  zero_mem' p _ _ := by simp
  algebraMap_mem' c p _ hsp := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      sub_mul, one_mul, hsp.isIdempotentElem.eq, sub_self, smul_zero]

theorem invProjAlg_def (M : VonNeumannAlgebra H) (E : Set M) :
    (M.invProjAlg E : Set M) = {a : M | ∀ p ∈ E, IsStarProjection p → (1 - p) * a * p = 0} := rfl

@[simp, grind =]
theorem mem_invProjAlg_iff {M : VonNeumannAlgebra H} {E : Set M} {a : M} :
    a ∈ M.invProjAlg E ↔ ∀ p ∈ E, IsStarProjection p → (1 - p) * a * p = 0 := Iff.rfl

/-- In any unital $C^*$-algebra admitting a faithful tracial state `τ`, every isometry `w`
(`star w * w = 1`) is unitary (`w ∈ unitary A`). -/
theorem unitary_of_star_mul_self_eq_one_of_isTracialState {A : Type*} [CStarAlgebra A]
    [PartialOrder A] {τ : A →ₚ[ℂ] ℂ}
    (htr : τ.IsTracialState) (hfaith : τ.IsFaithful) {w : A} (hw : star w * w = 1) :
    w ∈ unitary A := by
  rw [Unitary.mem_iff]; refine ⟨hw, ?_⟩
  let q : A := 1 - w * star w
  have hq_sa : IsSelfAdjoint q := by rw [IsSelfAdjoint, star_sub, star_one, star_mul, star_star]
  have hq_idem : q * q = q := by
    dsimp [q]; rw [show (1 - w * star w) * (1 - w * star w) =
      1 - w * star w - w * star w + w * (star w * w) * star w by noncomm_ring, hw, mul_one]; abel
  have hτq : τ (star q * q) = 0 := by
    rw [hq_sa.star_eq, hq_idem]; dsimp [q]; rw [map_sub, htr.map_mul_comm w (star w), hw, sub_self]
  exact (sub_eq_zero.mp (hfaith q hτq)).symm

/-- If `x` is strictly positive in a unital $C^*$-algebra and `p` is a $*$-projection, then
`p * x * p + (1 - p)` is strictly positive. -/
theorem isStrictlyPositive_proj_conj_add_compl {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x p : A} (hx : IsStrictlyPositive x)
    (hp : IsStarProjection p) : IsStrictlyPositive (p * x * p + (1 - p)) := by
  have hxinv : IsStrictlyPositive (x⁻¹ʳ) := IsStrictlyPositive.ringInverse hx
  let C : ℝ := ‖x⁻¹ʳ‖ + 1
  have hC : 0 < C := by positivity
  have hle_inv : x⁻¹ʳ ≤ (C : ℝ) • (1 : A) := by
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim x⁻¹ʳ ((C : ℝ) • (1 : A))]
    · rw [← Algebra.algebraMap_eq_smul_one]
      refine le_algebraMap_of_spectrum_le (fun t ht ↦ ?_) hxinv.isSelfAdjoint
      exact (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (by linarith))
  have hC_inv : ((C : ℝ) • (1 : A))⁻¹ʳ = (C⁻¹ : ℝ) • (1 : A) := by
    let uC : Aˣ := ⟨(C : ℝ) • 1, (C⁻¹ : ℝ) • 1,
      by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hC.ne', one_smul],
      by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hC.ne', one_smul]⟩
    exact Ring.inverse_unit uC
  have hxx : (x⁻¹ʳ)⁻¹ʳ = x := by
    rcases (IsStrictlyPositive.iff_of_unital.mp hx).2 with ⟨ux, rfl⟩
    rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  have hlower_x : (C⁻¹ : ℝ) • (1 : A) ≤ x := by
    simpa only [hC_inv, hxx] using CStarAlgebra.ringInverse_le_ringInverse hle_inv hxinv
  let δ : ℝ := min C⁻¹ 1
  have hδ : 0 < δ := lt_min (inv_pos.mpr hC) one_pos
  have hδ_x : (δ : ℝ) • (1 : A) ≤ x :=
    (smul_le_smul_of_nonneg_right (min_le_left _ _) zero_le_one).trans hlower_x
  have hp1 : (δ : ℝ) • p ≤ p * x * p := by
    have h0 : 0 ≤ x - (δ : ℝ) • (1 : A) := sub_nonneg.mpr hδ_x
    let s : A := CFC.sqrt (x - (δ : ℝ) • (1 : A))
    have hs : star s * s = x - (δ : ℝ) • (1 : A) := by
      rw [(CFC.sqrt_nonneg _).star_eq, CFC.sqrt_mul_sqrt_self _ h0]
    have heq : star (s * p) * (s * p) = p * x * p - (δ : ℝ) • p := by
      calc star (s * p) * (s * p) = p * (star s * s) * p := by
            rw [star_mul, hp.isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = p * x * p - (δ : ℝ) • p := by
            rw [hs, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
              hp.isIdempotentElem.eq]
    exact sub_nonneg.mp (heq ▸ star_mul_self_nonneg (s * p))
  have hq_nn : 0 ≤ (1 : A) - p := by
    have hsq : star ((1 : A) - p) * (1 - p) = 1 - p := by
      rw [star_sub, star_one, hp.isSelfAdjoint.star_eq]
      rw [show (1 - p) * (1 - p) = 1 - p - p + p * p by noncomm_ring, hp.isIdempotentElem.eq]; abel
    exact hsq ▸ star_mul_self_nonneg (1 - p)
  have hp2 : (δ : ℝ) • ((1 : A) - p) ≤ 1 - p := by
    simpa using smul_le_smul_of_nonneg_right (min_le_right C⁻¹ 1) hq_nn
  have hsum : (δ : ℝ) • (1 : A) ≤ p * x * p + (1 - p) := by
    simpa only [← smul_add, add_sub_cancel] using add_le_add hp1 hp2
  have hδ_sp : IsStrictlyPositive ((δ : ℝ) • (1 : A)) := by
    rw [IsStrictlyPositive.iff_of_unital]
    exact ⟨smul_nonneg hδ.le zero_le_one, isUnit_iff_exists.mpr ⟨(δ⁻¹ : ℝ) • 1,
      by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hδ.ne', one_smul],
      by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hδ.ne', one_smul]⟩⟩
  exact hδ_sp.of_le hsum

/-- **Bhat–Kumar weak-to-exact factorization theorem** for invariant-projection subalgebras of
finite von Neumann algebras: if `M` admits a faithful tracial state `τ` and a subset
`A ⊆ invProjAlg M E` has the weak factorization property in `M`, then `invProjAlg M E` has exact
factorization in `M`. -/
theorem hasFactorization_invProjAlg_of_hasWeakFactorization {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (htr : τ.IsTracialState) (hfaith : τ.IsFaithful) {E A : Set M}
    (hAE : A ⊆ (M.invProjAlg E : Set M)) (hwfp : CStarAlgebra.HasWeakFactorization A) :
    CStarAlgebra.HasFactorization (M.invProjAlg E : Set M) := by
  intro x hx
  have hx0 : 0 ≤ x := (IsStrictlyPositive.iff_of_unital.mp hx).1
  obtain ⟨a, haA, hax⟩ := hwfp x hx0
  have haE : a ∈ M.invProjAlg E := hAE haA
  have hs_pos : IsStrictlyPositive (CFC.sqrt x) := IsStrictlyPositive.sqrt x hx
  rcases (IsStrictlyPositive.iff_of_unital.mp hs_pos).2 with ⟨us, hus⟩
  let w : M := a * ↑us⁻¹
  have hw_iso : star w * w = 1 := by
    dsimp [w]
    calc star (a * ↑us⁻¹) * (a * ↑us⁻¹)
        = star (↑us⁻¹ : M) * (star a * a) * ↑us⁻¹ := by rw [star_mul]; simp only [mul_assoc]
      _ = star (↑us⁻¹ : M) * (CFC.sqrt x * CFC.sqrt x) * ↑us⁻¹ := by
          rw [hax, CFC.sqrt_mul_sqrt_self x hx0]
      _ = star (↑us⁻¹ : M) * star (us : M) * ((us : M) * ↑us⁻¹) := by
          rw [← hus, show star (us : M) = us from hus ▸ (CFC.sqrt_nonneg x).star_eq]
          simp only [mul_assoc]
      _ = 1 := by rw [us.mul_inv, mul_one, ← star_mul, us.mul_inv, star_one]
  have hw_unit : w ∈ unitary M :=
    unitary_of_star_mul_self_eq_one_of_isTracialState htr hfaith hw_iso
  let uw : Mˣ := Unitary.toUnits ⟨w, hw_unit⟩
  let ua : Mˣ := uw * us
  have hua_coe : (ua : M) = a := by
    rw [Units.val_mul, show (uw : M) = w from rfl]
    dsimp [w]
    rw [mul_assoc, us.inv_mul, mul_one]
  refine ⟨a, ⟨haE, ↑ua⁻¹, ?_, hua_coe ▸ ua.mul_inv, hua_coe ▸ ua.inv_mul⟩, hax⟩
  change (↑ua⁻¹ : M) ∈ M.invProjAlg E
  rw [mem_invProjAlg_iff]
  intro p hp hsp
  have hap : (1 - p) * a * p = 0 := haE p hp hsp
  let c : M := p * x * p + (1 - p)
  have hc_sp : IsStrictlyPositive c := isStrictlyPositive_proj_conj_add_compl hx hsp
  rcases (IsStrictlyPositive.iff_of_unital.mp hc_sp).2 with ⟨uc, huc⟩
  have hpp_left : ∀ z : M, p * (p * z) = p * z := fun z ↦ by
    rw [← mul_assoc, hsp.isIdempotentElem.eq]
  have hc_comm : Commute c p := by
    rw [Commute, SemiconjBy]
    dsimp [c]
    have h1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hsp.isIdempotentElem.eq, sub_self]
    have h2 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hsp.isIdempotentElem.eq, sub_self]
    rw [add_mul, mul_add, h1, h2, add_zero, add_zero]
    simp only [mul_assoc, hsp.isIdempotentElem.eq, hpp_left]
  have hcinv_comm : Commute (↑uc⁻¹ : M) p :=
    (Commute.units_inv_left (huc.symm ▸ hc_comm))
  have hpxp : p * x * p = c * p := by
    dsimp [c]
    rw [add_mul, sub_mul, one_mul, hsp.isIdempotentElem.eq, sub_self, add_zero,
      mul_assoc (p * x) p p, hsp.isIdempotentElem.eq]
  let r : M := a * p * ↑uc⁻¹ * p * star a
  have hr_sa : IsSelfAdjoint r := by
    dsimp [r]
    have hcinv_sa : IsSelfAdjoint (↑uc⁻¹ : M) := by
      have h := (IsStrictlyPositive.ringInverse hc_sp).isSelfAdjoint
      rwa [← huc, Ring.inverse_unit] at h
    rw [IsSelfAdjoint]
    simp only [star_mul, star_star, hsp.isSelfAdjoint.star_eq, hcinv_sa.star_eq, mul_assoc]
  have hmid_p : p * ↑uc⁻¹ * p * (p * x * p) = p := by
    calc p * ↑uc⁻¹ * p * (p * x * p)
        = p * ↑uc⁻¹ * (p * (c * p)) := by rw [hpxp]; simp only [mul_assoc]
      _ = p * (↑uc⁻¹ * c) * p := by
          rw [← mul_assoc p c p, ← hc_comm.eq, mul_assoc c p p, hsp.isIdempotentElem.eq]
          simp only [mul_assoc]
      _ = p := by rw [← huc, uc.inv_mul, mul_one, hsp.isIdempotentElem.eq]
  have hr_idem : r * r = r := by
    dsimp [r]
    calc a * p * ↑uc⁻¹ * p * star a * (a * p * ↑uc⁻¹ * p * star a)
        = a * (p * ↑uc⁻¹ * p * (p * (star a * a) * p)) * ↑uc⁻¹ * p * star a := by
          simp only [mul_assoc, hpp_left]
      _ = a * p * ↑uc⁻¹ * p * star a := by rw [hax, hmid_p]
  have hpr : (1 - p) * r = 0 := by
    dsimp [r]
    calc (1 - p) * (a * p * ↑uc⁻¹ * p * star a)
        = ((1 - p) * a * p) * ↑uc⁻¹ * p * star a := by simp only [mul_assoc]
      _ = 0 := by rw [hap, zero_mul, zero_mul, zero_mul]
  have hdiff_sa : IsSelfAdjoint (p - r) := hsp.isSelfAdjoint.sub hr_sa
  have hdiff_idem : (p - r) * (p - r) = p - r := by
    have hpr' : p * r = r := by
      have h := hpr; rw [sub_mul, one_mul, sub_eq_zero] at h; exact h.symm
    have hrp' : r * p = r := by
      have h := congrArg star hpr'
      rwa [star_mul, hsp.isSelfAdjoint.star_eq, hr_sa.star_eq] at h
    calc (p - r) * (p - r) = p * p - p * r - r * p + r * r := by noncomm_ring
      _ = p - r := by rw [hsp.isIdempotentElem.eq, hpr', hrp', hr_idem]; abel
  have hτ_r : τ r = τ p := by
    dsimp [r]
    calc τ (a * p * ↑uc⁻¹ * p * star a)
        = τ (star a * (a * p * ↑uc⁻¹ * p)) := by
          rw [← htr.map_mul_comm (a * p * ↑uc⁻¹ * p) (star a)]
      _ = τ (p * ↑uc⁻¹ * p * (p * x * p)) := by
          have hcyc := htr.map_mul_comm (star a * a * p) (↑uc⁻¹ * p)
          have h1 : star a * (a * p * ↑uc⁻¹ * p) = (star a * a * p) * (↑uc⁻¹ * p) := by
            simp only [mul_assoc]
          have h2 : (↑uc⁻¹ * p) * (star a * a * p) = p * ↑uc⁻¹ * p * (p * x * p) := by
            rw [← hcinv_comm.eq, hax]
            simp only [mul_assoc, hpp_left]
          rw [h1, hcyc, h2]
      _ = τ p := by rw [hmid_p]
  have hτ_diff : τ (star (p - r) * (p - r)) = 0 := by
    rw [hdiff_sa.star_eq, hdiff_idem, map_sub, hτ_r, sub_self]
  have hr_eq_p : r = p := (sub_eq_zero.mp (hfaith (p - r) hτ_diff)).symm
  calc (1 - p) * (↑ua⁻¹ : M) * p
      = (1 - p) * (↑ua⁻¹ : M) * (a * p * ↑uc⁻¹ * p * star a) :=
        congrArg ((1 - p) * (↑ua⁻¹ : M) * ·) hr_eq_p.symm
    _ = (1 - p) * ((↑ua⁻¹ : M) * a) * p * ↑uc⁻¹ * p * star a := by simp only [mul_assoc]
    _ = ((1 - p) * p) * ↑uc⁻¹ * p * star a := by rw [← hua_coe, ua.inv_mul, mul_one]
    _ = 0 := by
      rw [sub_mul, one_mul, hsp.isIdempotentElem.eq, sub_self, zero_mul, zero_mul, zero_mul]

/-- **Unilateral shift sharpness on $\ell^2(\mathbb{N})$**: without a faithful finite trace, an
isometry `s` in $\mathcal{B}(\ell^2(\mathbb{N}))$ can satisfy `star s * s = 1` with
`s * star s ≠ 1`. -/
theorem exists_isometry_mul_star_ne_one_lp_nat :
    ∃ s : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      star s * s = 1 ∧ s * star s ≠ 1 := by
  let shiftFun (f : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ :=
    fun n ↦ match n with | 0 => 0 | k + 1 => f k
  have hshift_mem (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (shiftFun f) 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp, ← summable_nat_add_iff 1]
    exact (lp.memℓp f).summable hp
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨shiftFun f, hshift_mem f⟩
      map_add' := fun f g ↦ by
        ext (_ | k)
        · change shiftFun (f + g) 0 = (⟨shiftFun f, _⟩ + ⟨shiftFun g, _⟩ : lp _ 2) 0
          rw [FunLike.coe_add]; simp [shiftFun]
        · change shiftFun (f + g) (k + 1) = (⟨shiftFun f, _⟩ + ⟨shiftFun g, _⟩ : lp _ 2) (k + 1)
          rw [FunLike.coe_add]; simp [shiftFun]
      map_smul' := fun c f ↦ by
        ext (_ | k)
        · change shiftFun (c • f) 0 = (c • ⟨shiftFun f, _⟩ : lp _ 2) 0
          rw [FunLike.coe_smul]; simp [shiftFun]
        · change shiftFun (c • f) (k + 1) = (c • ⟨shiftFun f, _⟩ : lp _ 2) (k + 1)
          rw [FunLike.coe_smul]; simp [shiftFun]
      norm_map' := fun f ↦ by
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        let g : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨shiftFun f, hshift_mem f⟩
        change ‖g‖ = ‖f‖
        have hsq : ‖g‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [lp.norm_rpow_eq_tsum hp g, lp.norm_rpow_eq_tsum hp f,
            ((lp.memℓp g).summable hp).tsum_eq_zero_add]
          have hg0 : ‖g 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by rw [h2]; simp [g, shiftFun]
          rw [hg0, zero_add]
          rfl
        rw [h2] at hsq
        exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp (by simpa using hsq) }
  refine ⟨S.toContinuousLinearMap, ?_, ?_⟩
  · ext f : 1
    apply ext_inner_right ℂ; intro g
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self]
    exact S.inner_map_map f g
  · intro h
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) (DFunLike.congr_fun h e₀)
    have h1 : (S.toContinuousLinearMap * star S.toContinuousLinearMap) e₀ 0 = 0 := rfl
    have h2 : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) e₀ 0 = 1 := by
      simp [e₀]
    rw [h1, h2] at h0
    exact zero_ne_one h0

end FiniteWeakToExact


section SchurCholesky

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Two-step Schur–Cholesky exact factorization** in an arbitrary concrete von Neumann algebra
`M` (requiring no trace or type hypothesis): for every `p : M`, the invariant-projection algebra
`M.invProjAlg {p}` has exact factorization in `M`. -/
theorem hasFactorization_invProjAlg_singleton (M : VonNeumannAlgebra H) (p : M) :
    CStarAlgebra.HasFactorization (M.invProjAlg {p} : Set M) := by
  by_cases hsp : IsStarProjection p
  · intro x hx
    let q : M := 1 - p
    have hqp : q * p = 0 := by dsimp [q]; rw [sub_mul, one_mul, hsp.isIdempotentElem.eq, sub_self]
    have hpq : p * q = 0 := by dsimp [q]; rw [mul_sub, mul_one, hsp.isIdempotentElem.eq, sub_self]
    have hq_sa : IsSelfAdjoint q := by
      dsimp [q]; rw [IsSelfAdjoint, star_sub, star_one, hsp.isSelfAdjoint.star_eq]
    have hpp_left : ∀ z : M, p * (p * z) = p * z := fun z ↦ by
      rw [← mul_assoc, hsp.isIdempotentElem.eq]
    let c : M := p * x * p + q
    have hc_sp : IsStrictlyPositive c := isStrictlyPositive_proj_conj_add_compl hx hsp
    rcases (IsStrictlyPositive.iff_of_unital.mp hc_sp).2 with ⟨uc, huc⟩
    have hc_comm : Commute c p := by
      rw [Commute, SemiconjBy]; dsimp [c]
      rw [add_mul, mul_add, hqp, hpq, add_zero, add_zero]
      simp only [mul_assoc, hsp.isIdempotentElem.eq, hpp_left]
    let k : M := p * ↑uc⁻¹ * p
    have hpxp_k : (p * x * p) * k = p := by
      have hcp : p * x * p = p * c := by
        dsimp [c]; rw [mul_add, hpq, add_zero, ← mul_assoc p (p * x) p, hpp_left]
      dsimp [k]
      calc (p * x * p) * (p * ↑uc⁻¹ * p) = p * c * (p * (↑uc⁻¹ * p)) := by
            rw [hcp]; simp only [mul_assoc]
        _ = p * (c * ↑uc⁻¹) * p := by
          rw [← mul_assoc (p * c) p _, mul_assoc p c p, hc_comm.eq, ← mul_assoc p p c,
            hsp.isIdempotentElem.eq]; simp only [mul_assoc]
        _ = p := by rw [← huc, uc.mul_inv, mul_one, hsp.isIdempotentElem.eq]
    let n : M := k * x * q
    have hn_sq : n * n = 0 := by
      dsimp [n, k]
      calc p * ↑uc⁻¹ * p * x * q * (p * ↑uc⁻¹ * p * x * q)
          = p * ↑uc⁻¹ * p * x * (q * p) * ↑uc⁻¹ * p * x * q := by simp only [mul_assoc]
        _ = 0 := by rw [hqp]; simp
    let u : M := 1 + n; let v : M := 1 - n
    have huv : u * v = 1 := by
      dsimp [u, v]; rw [show (1 + n) * (1 - n) = 1 - n * n by noncomm_ring, hn_sq, sub_zero]
    have hvu : v * u = 1 := by
      dsimp [u, v]; rw [show (1 - n) * (1 + n) = 1 - n * n by noncomm_ring, hn_sq, sub_zero]
    have hqn : q * n = 0 := by
      dsimp [n, k]
      rw [show q * (p * ↑uc⁻¹ * p * x * q) = (q * p) * ↑uc⁻¹ * p * x * q by simp only [mul_assoc],
        hqp]; simp
    have hnp : n * p = 0 := by dsimp [n]; rw [mul_assoc (k * x) q p, hqp, mul_zero]
    have hu_inv : u ∈ CStarAlgebra.invIn (M.invProjAlg {p} : Set M) := by
      refine ⟨?_, v, ?_, huv, hvu⟩ <;> intro p' hp' _ <;> rw [Set.mem_singleton_iff.mp hp']
      · dsimp [u]; rw [mul_add, mul_one, add_mul, hqp, zero_add, hqn, zero_mul]
      · dsimp [v]; rw [mul_sub, mul_one, sub_mul, hqp, zero_sub, hqn, zero_mul, neg_zero]
    let d : M := star v * x * v
    have hd_sp : IsStrictlyPositive d := by
      obtain ⟨ux, hux_u, hux_eq⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hx
      refine CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr
        ⟨ux * v, hux_u.mul (isUnit_iff_exists.mpr ⟨u, hvu, huv⟩), ?_⟩
      dsimp [d]; rw [hux_eq, star_mul]; simp only [mul_assoc]
    have hvp : v * p = p := by dsimp [v]; rw [sub_mul, one_mul, hnp, sub_zero]
    have hpsv : p * star v = p := by
      have h := congrArg star hvp; rwa [star_mul, hsp.isSelfAdjoint.star_eq] at h
    have hpdq : p * d * q = 0 := by
      have hqq : q * q = q := by
        dsimp [q]; rw [show (1 - p) * (1 - p) = 1 - p - p + p * p by noncomm_ring,
          hsp.isIdempotentElem.eq]; abel
      have hvq : v * q = q - n := by dsimp [v, n]; rw [sub_mul, one_mul, mul_assoc (k * x) q q, hqq]
      calc p * (star v * x * v) * q = (p * star v) * x * (v * q) := by simp only [mul_assoc]
        _ = p * x * q - ((p * x * p) * k) * x * q := by
            rw [hpsv, hvq]; dsimp [k, n]; rw [mul_sub]; simp only [mul_assoc, hpp_left]
        _ = 0 := by rw [hpxp_k, sub_self]
    have hqdp : q * d * p = 0 := by
      have h := congrArg star hpdq
      rwa [star_zero, star_mul, star_mul, hq_sa.star_eq, hd_sp.isSelfAdjoint.star_eq,
        hsp.isSelfAdjoint.star_eq, mul_assoc] at h
    have hd_comm : Commute d p := by
      rw [Commute, SemiconjBy]
      have h1 : p + q = 1 := by dsimp [q]; abel
      calc d * p = (p + q) * d * p := by rw [h1, one_mul]
        _ = p * d * p + p * d * q := by rw [add_mul, add_mul, hqdp, hpdq]
        _ = p * d := by rw [← mul_add, mul_assoc, h1, mul_one]
    let s : M := CFC.sqrt d
    rcases (IsStrictlyPositive.iff_of_unital.mp (IsStrictlyPositive.sqrt d hd_sp)).2 with ⟨us, hus⟩
    have hs_comm : Commute s p := by
      dsimp [s]
      rw [CFC.sqrt]
      exact hd_comm.cfcₙ_nnreal NNReal.sqrt
    have hsinv_comm : Commute (↑us⁻¹ : M) p := Commute.units_inv_left (hus.symm ▸ hs_comm)
    have hs_inv : s ∈ CStarAlgebra.invIn (M.invProjAlg {p} : Set M) := by
      refine ⟨?_, ↑us⁻¹, ?_, by dsimp [s]; rw [← hus]; exact us.mul_inv,
        by dsimp [s]; rw [← hus]; exact us.inv_mul⟩ <;> intro p' hp' _
      · rw [Set.mem_singleton_iff.mp hp', mul_assoc, hs_comm.eq, ← mul_assoc, hqp, zero_mul]
      · rw [Set.mem_singleton_iff.mp hp', mul_assoc, hsinv_comm.eq, ← mul_assoc, hqp, zero_mul]
    refine ⟨s * u, CStarAlgebra.mul_mem_invIn (fun _ hx _ hy ↦ (M.invProjAlg {p}).mul_mem hx hy)
      hs_inv hu_inv, ?_⟩
    calc star (s * u) * (s * u) = star u * (star s * s) * u := by
          rw [star_mul]; simp only [mul_assoc]
      _ = star (v * u) * x * (v * u) := by
          dsimp [s]
          rw [(CFC.sqrt_nonneg d).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self d hd_sp.nonneg,
            star_mul]
          dsimp [d]; simp only [mul_assoc]
      _ = x := by rw [hvu, star_one, one_mul, mul_one]
  · have huniv : (M.invProjAlg {p} : Set M) = Set.univ := by
      ext a; simp only [SetLike.mem_coe, mem_invProjAlg_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]; rintro _ rfl hp'; exact (hsp hp').elim
    rw [huniv]; exact CStarAlgebra.hasFactorization_univ

/-- Every single-projection nest subalgebra `M.invProjAlg {p}` of a concrete von Neumann algebra `M`
is logmodular in `M`. -/
theorem isLogmodular_invProjAlg_singleton (M : VonNeumannAlgebra H) (p : M) :
    CStarAlgebra.IsLogmodular (M.invProjAlg {p} : Set M) :=
  (M.hasFactorization_invProjAlg_singleton p).isLogmodular

end SchurCholesky

end VonNeumannAlgebra
