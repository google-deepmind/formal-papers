module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Unitary Projective Representations, Heisenberg Multipliers, and Topological Schur's Lemma

Foundational operator-theoretic and harmonic-analytic theory of unitary projective representations
of groups on complex Hilbert spaces, supporting quantum harmonic analysis on locally compact
abelian phase spaces.

For a monoid (or group) $G$ and a complex Hilbert space $H$, a normalized unitary projective
representation $U : G \to \mathcal{U}(H)$ with multiplier $m : G \times G \to \mathbb{T}$ satisfies
$U_1 = \mathrm{id}_H$ and $U_x U_y = m(x, y) U_{xy}$. On a nontrivial Hilbert space, associativity
of operator multiplication forces the normalized $2$-cocycle equations on $m$, and strong
continuity of $x \mapsto U_x \psi$ implies automatic joint continuity of $m$ on any topological
monoid with continuous multiplication.

When $G$ is a topological abelian group, the skew-symmetric commutator quotient
$\sigma(x, y) = m(x, y) / m(y, x)$ is a continuous symplectic bicharacter inducing a continuous
homomorphism $G \to \widehat{G}$ into the Pontryagin dual. When this map is a homeomorphism, $m$ is
a **Heisenberg multiplier**, yielding a topological group isomorphism $G \simeq \widehat{G}$ and
transporting the projective representation to $\widehat{G}$.

We also prove **Topological Schur's Lemma** via the continuous functional calculus on $H \to_L H$:
if $U$ is topologically irreducible (admitting no nontrivial proper closed $U$-invariant subspaces),
every self-adjoint operator commuting with all $U_x$ is a real scalar multiple of the identity, and
every bounded linear operator commuting with all $U_x$ of a unitary projective group representation
is a unique complex scalar multiple of the identity. Finally, we establish basic properties of
integrable and square-integrable projective representations, including the implication from
integrability to square-integrability for strongly continuous unitary projective representations.

## Main declarations

* `TauCeti.IsUnitaryProjectiveRep`, `TauCeti.IsContUnitaryProjectiveRep`: normalized unitary and
  strongly continuous unitary projective representations $U : G \to (H \to_L H)$ with multiplier
  $m : G \to G \to \mathbb{T}$, together with adjoint, norm, isometric-equivalence, $2$-cocycle,
  and automatic multiplier-continuity properties (`IsUnitaryProjectiveRep.cocycle`,
  `IsUnitaryProjectiveRep.star_eq_inv`, `IsContUnitaryProjectiveRep.continuous_uncurry_multiplier`).
* `TauCeti.symplecticBicharacter`, `TauCeti.IsContUnitaryProjectiveRep.symplecticHom`,
  `TauCeti.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier`,
  `TauCeti.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.symplecticEquiv`,
  `TauCeti.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.dualOp`,
  `TauCeti.IsEvenMultiplier`: symplectic bicharacter $\sigma(x, y) = m(x, y)/m(y, x)$, induced
  Pontryagin-dual homomorphism $G \to \widehat{G}$, Heisenberg multiplier predicate, topological
  group isomorphism $G \simeq \widehat{G}$, dual unitary operators $U_\xi$, and even multipliers.
* `TauCeti.IsTopIrreducible`,
  `TauCeti.IsTopIrreducible.exists_real_eq_smul_id_of_isSelfAdjoint`,
  `TauCeti.IsTopIrreducible.existsUnique_eq_smul_id`: topological irreducibility and Topological
  Schur's Lemma for self-adjoint and general commuting bounded operators.
* `TauCeti.IsSquareIntegrableProjRep`, `TauCeti.IsIntegrableProjRep`,
  `TauCeti.IsIntegrableProjRep.isSquareIntegrableProjRep`: square-integrable and integrable
  projective representations and the $L^1 \implies L^2$ matrix-coefficient implication.
* `TauCeti.isContUnitaryProjectiveRep_punit_complex`,
  `TauCeti.isHeisenbergMultiplier_punit_complex`,
  `TauCeti.isTopIrreducible_punit_complex`,
  `TauCeti.isIntegrableProjRep_punit_complex`,
  `TauCeti.isSquareIntegrableProjRep_punit_complex`: concrete sanity witnesses on $G = \{1\}$ and
  $H = \mathbb{C}$.

## References

* Anaté K. Lakmon, Yaogan Mensah, *On quantum Sobolev spaces consisting of Hilbert-Schmidt
  operators*, arXiv:2509.16575 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace QuantumHarmonic

private theorem exists_unit_vector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] : ∃ e : H, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
    inv_mul_cancel₀ hnorm]

/-! ### Unitary Projective Representations -/

section UnitaryProjectiveRep

variable {G H : Type*} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A normalized **unitary projective representation** of a monoid `G` on a complex Hilbert space
`H` with circle-valued multiplier `m : G → G → Circle`: each `U x` is unitary, `U 1 = 1`, and
`U x * U y = (m x y : ℂ) • U (x * y)` for all `x y : G`. -/
structure IsUnitaryProjectiveRep (U : G → H →L[ℂ] H) (m : G → G → Circle) : Prop where
  /-- Every action operator `U x` belongs to the unitary submonoid of `H →L[ℂ] H`. -/
  unitary_mem (x : G) : U x ∈ unitary (H →L[ℂ] H)
  /-- Normalization at the identity element: `U 1 = 1`. -/
  map_one : U 1 = 1
  /-- Multiplicativity up to the circle-valued multiplier `m`. -/
  map_mul_eq (x y : G) : U x * U y = (m x y : ℂ) • U (x * y)

/-- Unfolding equivalence for `IsUnitaryProjectiveRep`. -/
@[grind =]
theorem isUnitaryProjectiveRep_iff {U : G → H →L[ℂ] H} {m : G → G → Circle} :
    IsUnitaryProjectiveRep U m ↔
      (∀ x : G, U x ∈ unitary (H →L[ℂ] H)) ∧
        U 1 = 1 ∧
        ∀ x y : G, U x * U y = (m x y : ℂ) • U (x * y) :=
  ⟨fun h ↦ ⟨h.unitary_mem, h.map_one, h.map_mul_eq⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Pointwise evaluation of `U x (U y v) = (m x y : ℂ) • U (x * y) v`. -/
theorem map_mul_apply (hU : IsUnitaryProjectiveRep U m) (x y : G) (v : H) :
    U x (U y v) = (m x y : ℂ) • U (x * y) v := by
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hU.map_mul_eq x y) v

/-- Pointwise evaluation at `1`: `U 1 v = v`. -/
theorem map_one_apply (hU : IsUnitaryProjectiveRep U m) (v : H) : U 1 v = v := by
  simpa using DFunLike.congr_fun hU.map_one v

/-- Right-inverse identity `U x * star (U x) = 1` for each operator of a unitary projective
representation. -/
theorem comp_star_self (hU : IsUnitaryProjectiveRep U m) (x : G) :
    U x * star (U x) = 1 :=
  Unitary.mul_star_self_of_mem (hU.unitary_mem x)

/-- Left-inverse identity `star (U x) * U x = 1` for each operator of a unitary projective
representation. -/
theorem star_comp_self (hU : IsUnitaryProjectiveRep U m) (x : G) :
    star (U x) * U x = 1 :=
  Unitary.star_mul_self_of_mem (hU.unitary_mem x)

/-- Every operator `U x` preserves the inner product on `H`. -/
theorem inner_map_map (hU : IsUnitaryProjectiveRep U m) (x : G) (u v : H) :
    ⟪U x u, U x v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (U x).inner_map_map_of_mem_unitary (hU.unitary_mem x) u v

/-- Every operator `U x` preserves norms on `H`. -/
theorem norm_map (hU : IsUnitaryProjectiveRep U m) (x : G) (v : H) :
    ‖U x v‖ = ‖v‖ :=
  (U x).norm_map_of_mem_unitary (hU.unitary_mem x) v

/-- Every operator `U x` has operator norm at most `1`. -/
theorem opNorm_le_one (hU : IsUnitaryProjectiveRep U m) (x : G) : ‖U x‖ ≤ 1 :=
  (U x).opNorm_le_bound zero_le_one fun v ↦ by rw [hU.norm_map, one_mul]

/-- On a nontrivial Hilbert space, every operator `U x` has operator norm equal to `1`. -/
theorem opNorm_eq_one [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) : ‖U x‖ = 1 := by
  refine le_antisymm (hU.opNorm_le_one x) ?_
  obtain ⟨v, hv⟩ := exists_unit_vector (H := H)
  calc
    (1 : ℝ) = ‖U x v‖ := by rw [hU.norm_map, hv]
    _ ≤ ‖U x‖ * ‖v‖ := (U x).le_opNorm v
    _ = ‖U x‖ := by rw [hv, mul_one]

/-- On a nontrivial Hilbert space, every operator `U x` is nonzero. -/
theorem ne_zero [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) : U x ≠ 0 := by
  intro h0
  have h1 := hU.opNorm_eq_one x
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Each operator `U x` bundled as a linear isometric equivalence `H ≃ₗᵢ[ℂ] H`. -/
def toLinearIsometryEquiv (hU : IsUnitaryProjectiveRep U m) (x : G) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨U x, hU.unitary_mem x⟩

/-- Definitional unfolding of `toLinearIsometryEquiv`. -/
theorem toLinearIsometryEquiv_def (hU : IsUnitaryProjectiveRep U m) (x : G) :
    hU.toLinearIsometryEquiv x = Unitary.linearIsometryEquiv ⟨U x, hU.unitary_mem x⟩ := by rfl

/-- Coercion of `hU.toLinearIsometryEquiv x` to `H →L[ℂ] H` recovers `U x`. -/
@[simp]
theorem coe_toLinearIsometryEquiv (hU : IsUnitaryProjectiveRep U m) (x : G) :
    (hU.toLinearIsometryEquiv x : H →L[ℂ] H) = U x := by rfl

/-- Evaluation of `hU.toLinearIsometryEquiv x` at `v` equals `U x v`. -/
@[simp, grind =]
theorem toLinearIsometryEquiv_apply (hU : IsUnitaryProjectiveRep U m) (x : G) (v : H) :
    hU.toLinearIsometryEquiv x v = U x v := by rfl

/-- Evaluation of `(hU.toLinearIsometryEquiv x).symm` at `v` equals `star (U x) v`. -/
@[simp, grind =]
theorem toLinearIsometryEquiv_symm_apply (hU : IsUnitaryProjectiveRep U m) (x : G) (v : H) :
    (hU.toLinearIsometryEquiv x).symm v = star (U x) v := by rfl

/-- Left normalization of the multiplier on a nontrivial Hilbert space: `m 1 x = 1`. -/
theorem m_one_left [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) : m 1 x = 1 := by
  have heq := hU.map_mul_eq 1 x
  rw [hU.map_one, one_mul, one_mul] at heq
  exact Circle.ext (smul_left_injective ℂ (hU.ne_zero x) (by simpa using heq.symm))

/-- Right normalization of the multiplier on a nontrivial Hilbert space: `m x 1 = 1`. -/
theorem m_one_right [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) : m x 1 = 1 := by
  have heq := hU.map_mul_eq x 1
  rw [hU.map_one, mul_one, mul_one] at heq
  exact Circle.ext (smul_left_injective ℂ (hU.ne_zero x) (by simpa using heq.symm))

/-- Multiplicative $2$-cocycle identity for the multiplier `m` on a nontrivial Hilbert space:
`m x y * m (x * y) z = m x (y * z) * m y z`. -/
theorem cocycle [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x y z : G) :
    m x y * m (x * y) z = m x (y * z) * m y z := by
  have hassoc : (U x * U y) * U z = U x * (U y * U z) := mul_assoc (U x) (U y) (U z)
  rw [hU.map_mul_eq x y, smul_mul_assoc, hU.map_mul_eq (x * y) z, smul_smul,
    hU.map_mul_eq y z, mul_smul_comm, hU.map_mul_eq x (y * z), smul_smul, ← mul_assoc x y z]
    at hassoc
  have hscalar : (m x y : ℂ) * (m (x * y) z : ℂ) = (m y z : ℂ) * (m x (y * z) : ℂ) :=
    smul_left_injective ℂ (hU.ne_zero (x * y * z)) hassoc
  apply Circle.ext
  simpa [Circle.coe_mul, mul_comm] using hscalar

end IsUnitaryProjectiveRep

end UnitaryProjectiveRep

section UnitaryProjectiveGroupRep

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Adjoint-inverse formula for a unitary projective group representation:
`star (U x) = star (m x x⁻¹ : ℂ) • U x⁻¹`. -/
theorem star_eq_inv (hU : IsUnitaryProjectiveRep U m) (x : G) :
    star (U x) = star (m x x⁻¹ : ℂ) • U x⁻¹ := by
  have hmul : U x * U x⁻¹ = (m x x⁻¹ : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hU.map_mul_eq x x⁻¹, mul_inv_cancel, hU.map_one]
  have hinv : U x⁻¹ = (m x x⁻¹ : ℂ) • star (U x) := by
    calc
      U x⁻¹ = 1 * U x⁻¹ := (one_mul _).symm
      _ = (star (U x) * U x) * U x⁻¹ := by rw [hU.star_comp_self x]
      _ = star (U x) * (U x * U x⁻¹) := mul_assoc _ _ _
      _ = star (U x) * ((m x x⁻¹ : ℂ) • (1 : H →L[ℂ] H)) := by rw [hmul]
      _ = (m x x⁻¹ : ℂ) • star (U x) := by rw [mul_smul_comm, mul_one]
  have hunit : star (m x x⁻¹ : ℂ) * (m x x⁻¹ : ℂ) = 1 := by
    rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  rw [hinv, smul_smul, hunit, one_smul]

/-- Symmetry of inverse-pair multiplier values on a nontrivial Hilbert space:
`m x x⁻¹ = m x⁻¹ x`. -/
theorem m_inv_symm [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) :
    m x x⁻¹ = m x⁻¹ x := by
  have h := hU.cocycle x x⁻¹ x
  simpa [hU.m_one_left, hU.m_one_right] using h

end IsUnitaryProjectiveRep

end UnitaryProjectiveGroupRep

/-! ### Strongly Continuous Unitary Projective Representations -/

section ContUnitaryProjectiveRep

variable {G H : Type*} [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A **strongly continuous unitary projective representation** of a topological monoid `G` on a
complex Hilbert space `H` with multiplier `m : G → G → Circle`: a unitary projective representation
such that every orbit map `x ↦ U x ψ` is continuous. -/
structure IsContUnitaryProjectiveRep (U : G → H →L[ℂ] H) (m : G → G → Circle) : Prop extends
    IsUnitaryProjectiveRep U m where
  /-- Strong-operator continuity: for each vector `ψ : H`, `x ↦ U x ψ` is continuous. -/
  continuous_apply (ψ : H) : Continuous fun x ↦ U x ψ

/-- Unfolding equivalence for `IsContUnitaryProjectiveRep`. -/
@[grind =]
theorem isContUnitaryProjectiveRep_iff {U : G → H →L[ℂ] H} {m : G → G → Circle} :
    IsContUnitaryProjectiveRep U m ↔
      IsUnitaryProjectiveRep U m ∧ ∀ ψ : H, Continuous fun x ↦ U x ψ :=
  ⟨fun h ↦ ⟨h.toIsUnitaryProjectiveRep, h.continuous_apply⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsContUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Joint continuity of the iterated action `(x, y) ↦ U x (U y ψ)` on `G × G`, proved via
unitarity `‖U x v‖ = ‖v‖` and strong continuity of `U`. -/
theorem continuous_mul_apply (hU : IsContUnitaryProjectiveRep U m) (ψ : H) :
    Continuous fun p : G × G ↦ U p.1 (U p.2 ψ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hy : ∀ᶠ p : G × G in 𝓝 (x₀, y₀), ‖U p.2 ψ - U y₀ ψ‖ < ε / 2 := by
    have hc : Continuous fun p : G × G ↦ ‖U p.2 ψ - U y₀ ψ‖ :=
      (((hU.continuous_apply ψ).comp continuous_snd).sub continuous_const).norm
    exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hε2))
  have hx : ∀ᶠ p : G × G in 𝓝 (x₀, y₀), ‖U p.1 (U y₀ ψ) - U x₀ (U y₀ ψ)‖ < ε / 2 := by
    have hc : Continuous fun p : G × G ↦ ‖U p.1 (U y₀ ψ) - U x₀ (U y₀ ψ)‖ :=
      (((hU.continuous_apply (U y₀ ψ)).comp continuous_fst).sub continuous_const).norm
    exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hε2))
  filter_upwards [hy, hx] with p hpy hpx
  rw [dist_eq_norm]
  have hdecomp :
      U p.1 (U p.2 ψ) - U x₀ (U y₀ ψ) =
        U p.1 (U p.2 ψ - U y₀ ψ) + (U p.1 (U y₀ ψ) - U x₀ (U y₀ ψ)) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hdecomp]
  calc
    ‖U p.1 (U p.2 ψ - U y₀ ψ) + (U p.1 (U y₀ ψ) - U x₀ (U y₀ ψ))‖
        ≤ ‖U p.1 (U p.2 ψ - U y₀ ψ)‖ + ‖U p.1 (U y₀ ψ) - U x₀ (U y₀ ψ)‖ := norm_add_le _ _
    _ = ‖U p.2 ψ - U y₀ ψ‖ + ‖U p.1 (U y₀ ψ) - U x₀ (U y₀ ψ)‖ := by rw [hU.norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hpy hpx
    _ = ε := add_halves ε

/-- Continuity of left matrix coefficients `x ↦ ⟪U x φ, ψ⟫_ℂ`. -/
theorem continuous_inner_map (hU : IsContUnitaryProjectiveRep U m) (φ ψ : H) :
    Continuous fun x ↦ ⟪U x φ, ψ⟫_ℂ :=
  (hU.continuous_apply φ).inner continuous_const

/-- Continuity of right matrix coefficients `x ↦ ⟪φ, U x ψ⟫_ℂ`. -/
theorem continuous_inner_map_right (hU : IsContUnitaryProjectiveRep U m) (φ ψ : H) :
    Continuous fun x ↦ ⟪φ, U x ψ⟫_ℂ :=
  continuous_const.inner (hU.continuous_apply ψ)

/-- **Automatic joint continuity of the multiplier**: on a topological monoid `G` with continuous
multiplication (in particular any topological group) and a nontrivial Hilbert space `H`, the
multiplier `(x, y) ↦ m x y` of any strongly continuous unitary projective representation is
jointly continuous on `G × G`. -/
theorem continuous_uncurry_multiplier [ContinuousMul G] [Nontrivial H]
    (hU : IsContUnitaryProjectiveRep U m) : Continuous (Function.uncurry m) := by
  obtain ⟨e, he⟩ := exists_unit_vector (H := H)
  have heq : ∀ p : G × G, ⟪U (p.1 * p.2) e, U p.1 (U p.2 e)⟫_ℂ = (m p.1 p.2 : ℂ) := by
    rintro ⟨x, y⟩
    simp only [hU.map_mul_apply, inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, hU.norm_map, he]
    simp
  have hc : Continuous fun p : G × G ↦ ⟪U (p.1 * p.2) e, U p.1 (U p.2 e)⟫_ℂ :=
    ((hU.continuous_apply e).comp continuous_mul).inner (hU.continuous_mul_apply e)
  exact (hc.subtype_mk fun p ↦ (heq p).symm ▸ (m p.1 p.2).property).congr fun ⟨x, y⟩ ↦
    Circle.ext (heq (x, y))

end IsContUnitaryProjectiveRep

end ContUnitaryProjectiveRep

/-! ### Symplectic Bicharacters, Heisenberg Multipliers, and Even Multipliers -/

section SymplecticBicharacterDefs

/-- The **symplectic bicharacter** (commutator quotient) `σ(x, y) = m x y / m y x` attached to a
circle-valued function `m : G → G → Circle`. -/
def symplecticBicharacter {G : Type*} (m : G → G → Circle) (x y : G) : Circle :=
  m x y / m y x

/-- Definitional unfolding of `symplecticBicharacter`. -/
theorem symplecticBicharacter_def {G : Type*} (m : G → G → Circle) (x y : G) :
    symplecticBicharacter m x y = m x y / m y x := by rfl

/-- Evaluation formula for `symplecticBicharacter`. -/
@[simp, grind =]
theorem symplecticBicharacter_apply {G : Type*} (m : G → G → Circle) (x y : G) :
    symplecticBicharacter m x y = m x y / m y x := by rfl

/-- Diagonal normalization `symplecticBicharacter m x x = 1`. -/
theorem symplecticBicharacter_self {G : Type*} (m : G → G → Circle) (x : G) :
    symplecticBicharacter m x x = 1 := div_self' (m x x)

/-- Skew-symmetry `symplecticBicharacter m y x = (symplecticBicharacter m x y)⁻¹`. -/
theorem symplecticBicharacter_swap {G : Type*} (m : G → G → Circle) (x y : G) :
    symplecticBicharacter m y x = (symplecticBicharacter m x y)⁻¹ := (inv_div (m x y) (m y x)).symm

/-- Predicate stating that a multiplier `m : G → G → Circle` is **even** under group inversion:
`m x y = m x⁻¹ y⁻¹` for all `x y : G`. -/
def IsEvenMultiplier {G : Type*} [Inv G] (m : G → G → Circle) : Prop :=
  ∀ x y : G, m x y = m x⁻¹ y⁻¹

/-- Definitional unfolding of `IsEvenMultiplier`. -/
theorem isEvenMultiplier_def {G : Type*} [Inv G] (m : G → G → Circle) :
    IsEvenMultiplier m = ∀ x y : G, m x y = m x⁻¹ y⁻¹ := by rfl

/-- Unfolding equivalence for `IsEvenMultiplier`. -/
@[simp, grind =]
theorem isEvenMultiplier_iff {G : Type*} [Inv G] {m : G → G → Circle} :
    IsEvenMultiplier m ↔ ∀ x y : G, m x y = m x⁻¹ y⁻¹ := by rfl

end SymplecticBicharacterDefs

section SymplecticBicharacterCommGroup

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace IsUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Weyl commutation relation on an abelian group:
`U x * U y = (symplecticBicharacter m x y : ℂ) • (U y * U x)`. -/
theorem comm_eq_symplecticBicharacter (hU : IsUnitaryProjectiveRep U m) (x y : G) :
    U x * U y = (symplecticBicharacter m x y : ℂ) • (U y * U x) := by
  rw [hU.map_mul_eq x y, hU.map_mul_eq y x, mul_comm y x, smul_smul, symplecticBicharacter_apply,
    Circle.coe_div, div_mul_cancel₀ _ (Circle.coe_ne_zero (m y x))]

/-- Pointwise Weyl commutation relation on an abelian group:
`U x (U y v) = (symplecticBicharacter m x y : ℂ) • U y (U x v)`. -/
theorem comm_eq_symplecticBicharacter_apply (hU : IsUnitaryProjectiveRep U m) (x y : G) (v : H) :
    U x (U y v) = (symplecticBicharacter m x y : ℂ) • U y (U x v) := by
  simpa [mul_apply_eq_comp] using
    DFunLike.congr_fun (hU.comm_eq_symplecticBicharacter x y) v

/-- Right multiplicativity of the symplectic bicharacter on an abelian group:
`symplecticBicharacter m x (y * z) = symplecticBicharacter m x y * symplecticBicharacter m x z`. -/
theorem symplecticBicharacter_mul_right [Nontrivial H] (hU : IsUnitaryProjectiveRep U m)
    (x y z : G) :
    symplecticBicharacter m x (y * z) =
      symplecticBicharacter m x y * symplecticBicharacter m x z := by
  have h1 := hU.cocycle x y z
  have h2 := hU.cocycle y z x
  have h3 := hU.cocycle y x z
  rw [mul_comm x y] at h1
  rw [mul_comm z x] at h2
  have key :
      (m x (y * z) * m y z) * (m y x * m (y * x) z) * m z x =
        m x y * m x z * m (y * x) z * (m y (x * z) * m z x) := by
    rw [h1.symm, h3]
    simp only [mul_comm, mul_left_comm]
  rw [← h2] at key
  have hprod : m x (y * z) * (m y x * m z x) = (m x y * m x z) * m (y * z) x := by
    refine mul_right_cancel (b := m y z * m (y * x) z) ?_
    calc
      (m x (y * z) * (m y x * m z x)) * (m y z * m (y * x) z)
          = (m x (y * z) * m y z) * (m y x * m (y * x) z) * m z x := by
            simp only [mul_comm, mul_left_comm]
      _ = m x y * m x z * m (y * x) z * (m y z * m (y * z) x) := key
      _ = ((m x y * m x z) * m (y * z) x) * (m y z * m (y * x) z) := by
            simp only [mul_comm, mul_left_comm]
  rw [symplecticBicharacter_apply, symplecticBicharacter_apply, symplecticBicharacter_apply,
    div_mul_div_comm]
  calc
    m x (y * z) / m (y * z) x
        = m x (y * z) * (m y x * m z x) * (m y x * m z x)⁻¹ * (m (y * z) x)⁻¹ := by
          rw [mul_inv_cancel_right, div_eq_mul_inv]
    _ = (m x y * m x z) * m (y * z) x * (m (y * z) x)⁻¹ * (m y x * m z x)⁻¹ := by
          rw [hprod, mul_right_comm]
    _ = (m x y * m x z) / (m y x * m z x) := by
          rw [mul_inv_cancel_right, div_eq_mul_inv]

/-- Left multiplicativity of the symplectic bicharacter on an abelian group:
`symplecticBicharacter m (x * y) z = symplecticBicharacter m x z * symplecticBicharacter m y z`. -/
theorem symplecticBicharacter_mul_left [Nontrivial H] (hU : IsUnitaryProjectiveRep U m)
    (x y z : G) :
    symplecticBicharacter m (x * y) z =
      symplecticBicharacter m x z * symplecticBicharacter m y z := by
  rw [symplecticBicharacter_swap, hU.symplecticBicharacter_mul_right, mul_inv,
    ← symplecticBicharacter_swap, ← symplecticBicharacter_swap]

/-- Left identity law for the symplectic bicharacter: `symplecticBicharacter m 1 x = 1`. -/
theorem symplecticBicharacter_one_left [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) :
    symplecticBicharacter m 1 x = 1 := by
  simp [hU.m_one_left, hU.m_one_right]

/-- Right identity law for the symplectic bicharacter: `symplecticBicharacter m x 1 = 1`. -/
theorem symplecticBicharacter_one_right [Nontrivial H] (hU : IsUnitaryProjectiveRep U m) (x : G) :
    symplecticBicharacter m x 1 = 1 := by
  simp [hU.m_one_left, hU.m_one_right]

/-- Right inversion law for the symplectic bicharacter:
`symplecticBicharacter m x y⁻¹ = (symplecticBicharacter m x y)⁻¹`. -/
theorem symplecticBicharacter_inv_right [Nontrivial H] (hU : IsUnitaryProjectiveRep U m)
    (x y : G) :
    symplecticBicharacter m x y⁻¹ = (symplecticBicharacter m x y)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← hU.symplecticBicharacter_mul_right, inv_mul_cancel, hU.symplecticBicharacter_one_right]

/-- Left inversion law for the symplectic bicharacter:
`symplecticBicharacter m x⁻¹ y = (symplecticBicharacter m x y)⁻¹`. -/
theorem symplecticBicharacter_inv_left [Nontrivial H] (hU : IsUnitaryProjectiveRep U m)
    (x y : G) :
    symplecticBicharacter m x⁻¹ y = (symplecticBicharacter m x y)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← hU.symplecticBicharacter_mul_left, inv_mul_cancel, hU.symplecticBicharacter_one_left]

end IsUnitaryProjectiveRep

end SymplecticBicharacterCommGroup

section HeisenbergMultiplier

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

namespace IsContUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Joint continuity of `symplecticBicharacter m` on `G × G` for a strongly continuous unitary
projective representation on a nontrivial Hilbert space. -/
theorem continuous_uncurry_symplecticBicharacter (hU : IsContUnitaryProjectiveRep U m) :
    Continuous (Function.uncurry (symplecticBicharacter m)) :=
  hU.continuous_uncurry_multiplier.div'
    (hU.continuous_uncurry_multiplier.comp continuous_swap)

/-- The continuous group homomorphism `G →ₜ* PontryaginDual G` induced by the symplectic
bicharacter `x ↦ (y ↦ symplecticBicharacter m x y)`. -/
noncomputable def symplecticHom (hU : IsContUnitaryProjectiveRep U m) :
    G →ₜ* PontryaginDual G where
  toFun x :=
    { toFun := fun y ↦ symplecticBicharacter m x y
      map_one' := hU.symplecticBicharacter_one_right x
      map_mul' := hU.symplecticBicharacter_mul_right x
      continuous_toFun :=
        hU.continuous_uncurry_symplecticBicharacter.comp (continuous_const.prodMk continuous_id) }
  map_one' := PontryaginDual.ext fun y ↦ hU.symplecticBicharacter_one_left y
  map_mul' x₁ x₂ := PontryaginDual.ext fun y ↦ hU.symplecticBicharacter_mul_left x₁ x₂ y
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry _
      hU.continuous_uncurry_symplecticBicharacter

/-- Pointwise character evaluation of `hU.symplecticHom`. -/
@[simp]
theorem symplecticHom_apply_apply (hU : IsContUnitaryProjectiveRep U m) (x y : G) :
    hU.symplecticHom x y = symplecticBicharacter m x y := by rfl

/-- A multiplier `m` of a strongly continuous unitary projective representation `U` on an abelian
topological group `G` is a **Heisenberg multiplier** when `hU.symplecticHom` is a homeomorphism. -/
def IsHeisenbergMultiplier (hU : IsContUnitaryProjectiveRep U m) : Prop :=
  IsHomeomorph hU.symplecticHom

/-- Definitional unfolding of `IsHeisenbergMultiplier`. -/
theorem isHeisenbergMultiplier_def (hU : IsContUnitaryProjectiveRep U m) :
    hU.IsHeisenbergMultiplier = IsHomeomorph hU.symplecticHom := by rfl

/-- Unfolding equivalence for `IsHeisenbergMultiplier`. -/
@[simp, grind =]
theorem isHeisenbergMultiplier_iff (hU : IsContUnitaryProjectiveRep U m) :
    hU.IsHeisenbergMultiplier ↔ IsHomeomorph hU.symplecticHom := by rfl

/-- Criterion for `IsHeisenbergMultiplier` from an explicit `e : G ≃ₜ* PontryaginDual G` agreeing
pointwise with `symplecticBicharacter m`. -/
theorem isHeisenbergMultiplier_of_continuousMulEquiv (hU : IsContUnitaryProjectiveRep U m)
    (e : G ≃ₜ* PontryaginDual G) (he : ∀ x y : G, e x y = symplecticBicharacter m x y) :
    hU.IsHeisenbergMultiplier := by
  rw [isHeisenbergMultiplier_iff]
  have hfun : (hU.symplecticHom : G → PontryaginDual G) = e :=
    funext fun x ↦ PontryaginDual.ext fun y ↦ (he x y).symm
  exact hfun ▸ e.toHomeomorph.isHomeomorph

namespace IsHeisenbergMultiplier

/-- Topological group isomorphism `G ≃ₜ* PontryaginDual G` induced by a Heisenberg multiplier. -/
def symplecticEquiv {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) : G ≃ₜ* PontryaginDual G :=
  let hm' : IsHomeomorph hU.symplecticHom := hm
  let e₀ : G ≃ₜ PontryaginDual G := hm'.homeomorph hU.symplecticHom
  let e₁ : G ≃* PontryaginDual G := MulEquiv.ofBijective hU.symplecticHom hm'.bijective
  { e₁ with
    continuous_toFun := map_continuous hU.symplecticHom
    continuous_invFun := e₀.continuous_symm.congr fun ξ ↦
      hm'.bijective.injective ((e₀.apply_symm_apply ξ).trans (e₁.apply_symm_apply ξ).symm) }

/-- Pointwise agreement of `hm.symplecticEquiv` with `hU.symplecticHom`. -/
theorem symplecticEquiv_apply_eq_symplecticHom {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (x : G) : hm.symplecticEquiv x = hU.symplecticHom x := by rfl

/-- Character evaluation of `hm.symplecticEquiv`. -/
@[simp]
theorem symplecticEquiv_apply_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (x y : G) :
    hm.symplecticEquiv x y = symplecticBicharacter m x y := by rfl

/-- Right-inverse identity `hU.symplecticHom (hm.symplecticEquiv.symm ξ) = ξ`. -/
@[simp]
theorem symplecticHom_symplecticEquiv_symm {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) :
    hU.symplecticHom (hm.symplecticEquiv.symm ξ) = ξ := hm.symplecticEquiv.apply_symm_apply ξ

/-- Left-inverse identity `hm.symplecticEquiv.symm (hU.symplecticHom x) = x`. -/
@[simp]
theorem symplecticEquiv_symm_symplecticHom {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (x : G) :
    hm.symplecticEquiv.symm (hU.symplecticHom x) = x := hm.symplecticEquiv.symm_apply_apply x

/-- Evaluating `symplecticBicharacter m` at `hm.symplecticEquiv.symm ξ` recovers `ξ`. -/
theorem symplecticBicharacter_symplecticEquiv_symm {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) (y : G) :
    symplecticBicharacter m (hm.symplecticEquiv.symm ξ) y = ξ y :=
  DFunLike.congr_fun (hm.symplecticHom_symplecticEquiv_symm ξ) y

/-- Unitary operator `U_ξ := U (hm.symplecticEquiv.symm ξ)` indexed by `ξ : PontryaginDual G`. -/
def dualOp {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) : H →L[ℂ] H := U (hm.symplecticEquiv.symm ξ)

/-- Definitional unfolding of `dualOp`. -/
theorem dualOp_def {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) : hm.dualOp ξ = U (hm.symplecticEquiv.symm ξ) := by rfl

/-- Evaluating `hm.dualOp` at `hm.symplecticEquiv x` recovers `U x`. -/
@[simp]
theorem dualOp_symplecticEquiv {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (x : G) : hm.dualOp (hm.symplecticEquiv x) = U x := by
  rw [dualOp_def, ContinuousMulEquiv.symm_apply_apply]

/-- Evaluating `hm.dualOp` at `hU.symplecticHom x` recovers `U x`. -/
@[simp]
theorem dualOp_symplecticHom {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (x : G) : hm.dualOp (hU.symplecticHom x) = U x := by
  rw [dualOp_def, symplecticEquiv_symm_symplecticHom]

/-- Normalization of `hm.dualOp` at the trivial character: `hm.dualOp 1 = 1`. -/
@[simp]
theorem dualOp_one {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier) :
    hm.dualOp 1 = 1 := by
  rw [dualOp_def, map_one, hU.map_one]

/-- Every dual operator `hm.dualOp ξ` is unitary. -/
theorem dualOp_mem_unitary {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) : hm.dualOp ξ ∈ unitary (H →L[ℂ] H) :=
  hU.unitary_mem (hm.symplecticEquiv.symm ξ)

/-- Strong-operator continuity of `ξ ↦ hm.dualOp ξ ψ` on `PontryaginDual G`. -/
theorem continuous_dualOp_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ψ : H) : Continuous fun ξ ↦ hm.dualOp ξ ψ :=
  (hU.continuous_apply ψ).comp (map_continuous hm.symplecticEquiv.symm)

/-- Every dual operator `hm.dualOp ξ` preserves norms on `H`. -/
@[simp]
theorem norm_dualOp_apply {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) (v : H) : ‖hm.dualOp ξ v‖ = ‖v‖ :=
  hU.norm_map (hm.symplecticEquiv.symm ξ) v

/-- Every dual operator `hm.dualOp ξ` preserves inner products on `H`. -/
theorem inner_dualOp_dualOp {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) (u v : H) : ⟪hm.dualOp ξ u, hm.dualOp ξ v⟫_ℂ = ⟪u, v⟫_ℂ :=
  hU.inner_map_map (hm.symplecticEquiv.symm ξ) u v

/-- Every dual operator `hm.dualOp ξ` has operator norm at most `1`. -/
theorem opNorm_dualOp_le_one {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) : ‖hm.dualOp ξ‖ ≤ 1 :=
  hU.opNorm_le_one (hm.symplecticEquiv.symm ξ)

/-- Every dual operator `hm.dualOp ξ` has operator norm equal to `1`. -/
theorem opNorm_dualOp_eq_one {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) : ‖hm.dualOp ξ‖ = 1 :=
  hU.opNorm_eq_one (hm.symplecticEquiv.symm ξ)

end IsHeisenbergMultiplier

end IsContUnitaryProjectiveRep

end HeisenbergMultiplier

/-! ### Topological Irreducibility and Topological Schur's Lemma -/

section TopologicalIrreducibility

variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family of bounded operators `U : G → H →L[ℂ] H` on a complex inner product space `H` is
**topologically irreducible** when `H` is nontrivial and the only closed `U`-invariant
`ℂ`-submodules of `H` are `⊥` and `⊤`. -/
def IsTopIrreducible (U : G → H →L[ℂ] H) : Prop :=
  Nontrivial H ∧
    ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ x : G, ∀ v ∈ K, U x v ∈ K) → K = ⊥ ∨ K = ⊤

/-- Definitional unfolding of `IsTopIrreducible`. -/
theorem isTopIrreducible_def (U : G → H →L[ℂ] H) :
    IsTopIrreducible U =
      (Nontrivial H ∧
        ∀ K : Submodule ℂ H,
          IsClosed (K : Set H) → (∀ x : G, ∀ v ∈ K, U x v ∈ K) → K = ⊥ ∨ K = ⊤) := by rfl

/-- Unfolding equivalence for `IsTopIrreducible`. -/
@[simp, grind =]
theorem isTopIrreducible_iff {U : G → H →L[ℂ] H} :
    IsTopIrreducible U ↔
      Nontrivial H ∧
        ∀ K : Submodule ℂ H,
          IsClosed (K : Set H) → (∀ x : G, ∀ v ∈ K, U x v ∈ K) → K = ⊥ ∨ K = ⊤ := by rfl

namespace IsTopIrreducible

/-- A topologically irreducible operator family acts on a nontrivial space. -/
theorem nontrivial {U : G → H →L[ℂ] H} (hirr : IsTopIrreducible U) : Nontrivial H :=
  hirr.1

/-- Closed `U`-invariant submodules under a topologically irreducible family are `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top {U : G → H →L[ℂ] H} (hirr : IsTopIrreducible U) {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) (hinv : ∀ x : G, ∀ v ∈ K, U x v ∈ K) :
    K = ⊥ ∨ K = ⊤ :=
  hirr.2 K hK hinv

private theorem eq_zero_or_eq_zero_of_mul_eq_zero {U : G → H →L[ℂ] H} (hirr : IsTopIrreducible U)
    {B C : H →L[ℂ] H} (hcomm : ∀ x : G, Commute (U x) B) (hCB : C * B = 0) :
    B = 0 ∨ C = 0 := by
  let M : Submodule ℂ H := LinearMap.range (B : H →ₗ[ℂ] H)
  let K : Submodule ℂ H := M.topologicalClosure
  have hK_closed : IsClosed (K : Set H) := M.isClosed_topologicalClosure
  have hK_inv : ∀ x : G, ∀ v ∈ K, U x v ∈ K := by
    intro x
    have hM_sub : (M : Set H) ⊆ (U x) ⁻¹' (K : Set H) := by
      rintro _ ⟨w, rfl⟩
      have hcomm_w : U x (B w) = B (U x w) := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hcomm x).eq w
      change U x (B w) ∈ K
      rw [hcomm_w]
      exact M.le_topologicalClosure ⟨U x w, rfl⟩
    exact fun _ hv ↦ closure_minimal hM_sub (hK_closed.preimage (U x).continuous) hv
  rcases hirr.eq_bot_or_eq_top hK_closed hK_inv with hbot | htop
  · refine Or.inl (ContinuousLinearMap.ext fun w ↦ ?_)
    have hw : B w ∈ K := M.le_topologicalClosure ⟨w, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hw
  · refine Or.inr (ContinuousLinearMap.ext fun w ↦ ?_)
    have hker_sub : (M : Set H) ⊆ C ⁻¹' ({0} : Set H) := by
      rintro _ ⟨u, rfl⟩
      change C (B u) = 0
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hCB u
    have hcl_sub : (K : Set H) ⊆ C ⁻¹' ({0} : Set H) :=
      closure_minimal hker_sub (isClosed_singleton.preimage C.continuous)
    exact hcl_sub (htop ▸ trivial)

/-- **Topological Schur's Lemma (self-adjoint case)**: if `U : G → H →L[ℂ] H` is topologically
irreducible on a complex Hilbert space `H` and `A : H →L[ℂ] H` is self-adjoint and commutes with
every `U x`, then `A = (r : ℂ) • ContinuousLinearMap.id ℂ H` for some `r : ℝ`. -/
theorem exists_real_eq_smul_id_of_isSelfAdjoint [CompleteSpace H] {U : G → H →L[ℂ] H}
    (hirr : IsTopIrreducible U) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomm : ∀ x : G, Commute (U x) A) :
    ∃ r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ H := by
  have : Nontrivial H := hirr.nontrivial
  obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  have hsingle : ∀ s ∈ spectrum ℝ A, s = r := by
    intro s hs
    by_contra hne
    have hlt_sep : ∀ {a b : ℝ}, a ∈ spectrum ℝ A → b ∈ spectrum ℝ A → a < b → False := by
      intro a b ha hb hab
      let mid : ℝ := (a + b) / 2
      let f : ℝ → ℝ := fun t ↦ max 0 (mid - t)
      let g : ℝ → ℝ := fun t ↦ max 0 (t - mid)
      have hf_cont : Continuous f := continuous_const.max (continuous_const.sub continuous_id)
      have hg_cont : Continuous g := continuous_const.max (continuous_id.sub continuous_const)
      have hgf_pt : ∀ t : ℝ, g t * f t = 0 := fun t ↦ by
        rcases le_total t mid with hle | hge
        · rw [show g t = 0 from max_eq_left (sub_nonpos.mpr hle), zero_mul]
        · rw [show f t = 0 from max_eq_left (sub_nonpos.mpr hge), mul_zero]
      have hprod : cfc g A * cfc f A = 0 := by
        rw [← cfc_mul g f A hg_cont.continuousOn hf_cont.continuousOn]
        rw [show cfc (fun t : ℝ ↦ g t * f t) A = cfc (fun _ : ℝ ↦ (0 : ℝ)) A from
          cfc_congr fun t _ ↦ hgf_pt t, cfc_const_zero]
      have hcomm_f : ∀ x : G, Commute (U x) (cfc f A) :=
        fun x ↦ ((hcomm x).symm.cfc_real f).symm
      rcases hirr.eq_zero_or_eq_zero_of_mul_eq_zero hcomm_f hprod with hf0 | hg0
      · rw [← cfc_const_zero (R := ℝ) (a := A)] at hf0
        have heq := (cfc_eq_cfc_iff_eqOn hA hf_cont.continuousOn continuousOn_const).mp hf0 ha
        exact (lt_max_of_lt_right (by dsimp [mid]; linarith) : 0 < f a).ne' heq
      · rw [← cfc_const_zero (R := ℝ) (a := A)] at hg0
        have heq := (cfc_eq_cfc_iff_eqOn hA hg_cont.continuousOn continuousOn_const).mp hg0 hb
        exact (lt_max_of_lt_right (by dsimp [mid]; linarith) : 0 < g b).ne' heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_sep hs hr hlt
    · exact hlt_sep hr hs hgt
  refine ⟨r, ?_⟩
  have hA_eq : A = algebraMap ℝ (H →L[ℂ] H) r := by
    calc
      A = cfc (fun t : ℝ ↦ t) A := (cfc_id' ℝ A hA).symm
      _ = cfc (fun _ : ℝ ↦ r) A := cfc_congr fun t ht ↦ hsingle t ht
      _ = algebraMap ℝ (H →L[ℂ] H) r := cfc_const r A hA
  rw [hA_eq, Algebra.algebraMap_eq_smul_one]
  rfl

/-- **Topological Schur's Lemma**: if `U : G → H →L[ℂ] H` is a topologically irreducible unitary
projective representation of a group `G` on a complex Hilbert space `H` and `T : H →L[ℂ] H`
commutes with every `U x`, then `T` is a unique complex scalar multiple of the identity operator. -/
theorem existsUnique_eq_smul_id [Group G] [CompleteSpace H] {U : G → H →L[ℂ] H}
    {m : G → G → Circle} (hU : IsUnitaryProjectiveRep U m) (hirr : IsTopIrreducible U)
    {T : H →L[ℂ] H} (hcomm : ∀ x : G, Commute (U x) T) :
    ∃! c : ℂ, T = c • ContinuousLinearMap.id ℂ H := by
  have : Nontrivial H := hirr.nontrivial
  have hcomm_star : ∀ x : G, Commute (U x) (star T) := by
    intro x
    have hinv := congrArg star (hcomm x⁻¹).eq
    simp only [star_mul, hU.star_eq_inv x⁻¹, inv_inv, smul_mul_assoc, mul_smul_comm] at hinv
    have hne : star (m x⁻¹ x : ℂ) ≠ 0 := star_ne_zero.mpr (Circle.coe_ne_zero (m x⁻¹ x))
    exact Commute.symm (smul_right_inj hne |>.mp hinv)
  let A₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (T + star T)
  let A₂ : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (T - star T)
  have hA₁ : IsSelfAdjoint A₁ := by
    dsimp [IsSelfAdjoint, A₁]
    rw [star_smul, star_add, star_star, add_comm]
    simp
  have hA₂ : IsSelfAdjoint A₂ := by
    dsimp [IsSelfAdjoint, A₂]
    rw [star_smul, star_sub, star_star]
    have hI : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by simp
    rw [hI, ← neg_sub, smul_neg, ← neg_smul, ← neg_mul]
  have hcomm₁ : ∀ x : G, Commute (U x) A₁ :=
    fun x ↦ ((hcomm x).add_right (hcomm_star x)).smul_right _
  have hcomm₂ : ∀ x : G, Commute (U x) A₂ :=
    fun x ↦ ((hcomm x).sub_right (hcomm_star x)).smul_right _
  obtain ⟨r₁, hr₁⟩ := hirr.exists_real_eq_smul_id_of_isSelfAdjoint hA₁ hcomm₁
  obtain ⟨r₂, hr₂⟩ := hirr.exists_real_eq_smul_id_of_isSelfAdjoint hA₂ hcomm₂
  have hdecomp : T = A₁ + Complex.I • A₂ := by
    dsimp [A₁, A₂]
    rw [smul_smul, smul_add, smul_sub]
    have hcoeff : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc
        Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(2⁻¹ : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = (2⁻¹ : ℂ) := by ring
    rw [hcoeff]
    ext v
    simp only [add_apply, sub_apply, smul_apply]
    module
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_, ?_⟩
  · rw [hdecomp, hr₁, hr₂, smul_smul, ← add_smul]
  · intro c hc
    have hid_ne : (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) ≠ 0 := one_ne_zero
    refine smul_left_injective ℂ hid_ne ?_
    dsimp only
    rw [← hc, hdecomp, hr₁, hr₂, smul_smul, ← add_smul]

end IsTopIrreducible

end TopologicalIrreducibility

/-! ### Square-Integrable and Integrable Projective Representations -/

section SquareIntegrableAndIntegrable

variable {G H : Type*} [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family of operators `U : G → H →L[ℂ] H` is **square-integrable** with respect to a measure
`μ` on `G` when there exist nonzero vectors `φ ψ : H` whose matrix coefficient
`x ↦ ⟪U x φ, ψ⟫_ℂ` belongs to `L²(G, μ)`. -/
def IsSquareIntegrableProjRep (U : G → H →L[ℂ] H) (μ : Measure G) : Prop :=
  ∃ φ ψ : H, φ ≠ 0 ∧ ψ ≠ 0 ∧ MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ

/-- Definitional unfolding of `IsSquareIntegrableProjRep`. -/
theorem isSquareIntegrableProjRep_def (U : G → H →L[ℂ] H) (μ : Measure G) :
    IsSquareIntegrableProjRep U μ =
      ∃ φ ψ : H, φ ≠ 0 ∧ ψ ≠ 0 ∧ MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ := by rfl

/-- Unfolding equivalence for `IsSquareIntegrableProjRep`. -/
@[simp, grind =]
theorem isSquareIntegrableProjRep_iff {U : G → H →L[ℂ] H} {μ : Measure G} :
    IsSquareIntegrableProjRep U μ ↔
      ∃ φ ψ : H, φ ≠ 0 ∧ ψ ≠ 0 ∧ MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ := by rfl

/-- `MemLp` equivalence between the conjugate matrix coefficients `x ↦ ⟪ψ, U x φ⟫_ℂ` and
`x ↦ ⟪U x φ, ψ⟫_ℂ`. -/
theorem memLp_inner_map_right_iff {U : G → H →L[ℂ] H} {μ : Measure G} {p : ℝ≥0∞} (φ ψ : H) :
    MemLp (fun x ↦ ⟪ψ, U x φ⟫_ℂ) p μ ↔ MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) p μ := by
  have hstar : (fun x ↦ ⟪ψ, U x φ⟫_ℂ) = star fun x ↦ ⟪U x φ, ψ⟫_ℂ :=
    funext fun _ ↦ by simp [RCLike.star_def]
  exact ⟨fun h ↦ by simpa [hstar, star_star] using h.star, fun h ↦ by simpa [hstar] using h.star⟩

/-- Characterization of `IsSquareIntegrableProjRep` using `x ↦ ⟪ψ, U x φ⟫_ℂ`. -/
theorem isSquareIntegrableProjRep_iff_inner_right {U : G → H →L[ℂ] H} {μ : Measure G} :
    IsSquareIntegrableProjRep U μ ↔
      ∃ φ ψ : H, φ ≠ 0 ∧ ψ ≠ 0 ∧ MemLp (fun x ↦ ⟪ψ, U x φ⟫_ℂ) 2 μ := by
  simp_rw [isSquareIntegrableProjRep_iff, memLp_inner_map_right_iff]

/-- A family of operators `U : G → H →L[ℂ] H` is **integrable** with respect to `μ` when there
exists a nonzero vector `ψ : H` whose diagonal matrix coefficient `x ↦ ⟪U x ψ, ψ⟫_ℂ` is in `L¹`. -/
def IsIntegrableProjRep (U : G → H →L[ℂ] H) (μ : Measure G) : Prop :=
  ∃ ψ : H, ψ ≠ 0 ∧ Integrable (fun x ↦ ⟪U x ψ, ψ⟫_ℂ) μ

/-- Definitional unfolding of `IsIntegrableProjRep`. -/
theorem isIntegrableProjRep_def (U : G → H →L[ℂ] H) (μ : Measure G) :
    IsIntegrableProjRep U μ = ∃ ψ : H, ψ ≠ 0 ∧ Integrable (fun x ↦ ⟪U x ψ, ψ⟫_ℂ) μ := by rfl

/-- Unfolding equivalence for `IsIntegrableProjRep`. -/
@[simp, grind =]
theorem isIntegrableProjRep_iff {U : G → H →L[ℂ] H} {μ : Measure G} :
    IsIntegrableProjRep U μ ↔ ∃ ψ : H, ψ ≠ 0 ∧ Integrable (fun x ↦ ⟪U x ψ, ψ⟫_ℂ) μ := by rfl

/-- Characterization of `IsIntegrableProjRep` using `x ↦ ⟪ψ, U x ψ⟫_ℂ`. -/
theorem isIntegrableProjRep_iff_inner_right {U : G → H →L[ℂ] H} {μ : Measure G} :
    IsIntegrableProjRep U μ ↔ ∃ ψ : H, ψ ≠ 0 ∧ Integrable (fun x ↦ ⟪ψ, U x ψ⟫_ℂ) μ := by
  simp_rw [isIntegrableProjRep_iff, ← memLp_one_iff_integrable, memLp_inner_map_right_iff]

end SquareIntegrableAndIntegrable

section IntegrableImpliesSquareIntegrable

variable {G H : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strong measurability of matrix coefficients `x ↦ ⟪U x φ, ψ⟫_ℂ` for a strongly continuous
unitary projective representation when open sets are measurable. -/
theorem IsContUnitaryProjectiveRep.stronglyMeasurable_inner_map {U : G → H →L[ℂ] H}
    {m : G → G → Circle} (hU : IsContUnitaryProjectiveRep U m) (φ ψ : H) :
    StronglyMeasurable fun x ↦ ⟪U x φ, ψ⟫_ℂ :=
  (hU.continuous_inner_map φ ψ).stronglyMeasurable

/-- Every integrable strongly continuous unitary projective representation is square-integrable,
since `‖⟪U x ψ, ψ⟫_ℂ‖ ≤ ‖ψ‖ ^ 2` bounds `‖⟪U x ψ, ψ⟫_ℂ‖ ^ 2` by `‖ψ‖ ^ 2 * ‖⟪U x ψ, ψ⟫_ℂ‖`. -/
theorem IsIntegrableProjRep.isSquareIntegrableProjRep {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {μ : Measure G} (hU : IsContUnitaryProjectiveRep U m) (hint : IsIntegrableProjRep U μ) :
    IsSquareIntegrableProjRep U μ := by
  obtain ⟨ψ, hψ, hint_ψ⟩ := hint
  refine ⟨ψ, ψ, hψ, hψ, ?_⟩
  have hsm : StronglyMeasurable fun x ↦ ⟪U x ψ, ψ⟫_ℂ := hU.stronglyMeasurable_inner_map ψ ψ
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  refine (hint_ψ.norm.const_mul (‖ψ‖ ^ 2)).mono' (hsm.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  have hbdd : ‖⟪U x ψ, ψ⟫_ℂ‖ ≤ ‖ψ‖ ^ 2 := by
    calc
      ‖⟪U x ψ, ψ⟫_ℂ‖ ≤ ‖U x ψ‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [hU.norm_map]
      _ = ‖ψ‖ ^ 2 := (sq ‖ψ‖).symm
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hbdd (norm_nonneg _)

end IntegrableImpliesSquareIntegrable

/-! ### Concrete Sanity Witnesses on `PUnit` and `ℂ` -/

section SanityWitnesses

/-- The trivial unitary projective representation of `PUnit` on `ℂ` with trivial multiplier `1` is
strongly continuous. -/
theorem isContUnitaryProjectiveRep_punit_complex :
    IsContUnitaryProjectiveRep (fun _ : PUnit ↦ ContinuousLinearMap.id ℂ ℂ)
      (fun _ _ : PUnit ↦ (1 : Circle)) where
  unitary_mem _ := ContinuousLinearMap.id_mem_unitary
  map_one := rfl
  map_mul_eq _ _ := by ext; simp
  continuous_apply _ := continuous_const

/-- The trivial multiplier on `PUnit` is an even multiplier. -/
theorem isEvenMultiplier_punit :
    IsEvenMultiplier (fun _ _ : PUnit ↦ (1 : Circle)) :=
  fun _ _ ↦ rfl

/-- The trivial multiplier on `PUnit` is a Heisenberg multiplier for the identity representation on
`ℂ`. -/
theorem isHeisenbergMultiplier_punit_complex :
    isContUnitaryProjectiveRep_punit_complex.IsHeisenbergMultiplier := by
  rw [IsContUnitaryProjectiveRep.isHeisenbergMultiplier_iff]
  let e : PUnit ≃ₜ PontryaginDual PUnit :=
    { toFun := isContUnitaryProjectiveRep_punit_complex.symplecticHom
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun x ↦ Subsingleton.elim _ x
      right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ by
        cases x
        simpa using (map_one χ).symm
      continuous_toFun := map_continuous _
      continuous_invFun := continuous_const }
  exact e.isHomeomorph

/-- The identity representation of `PUnit` on the `1`-dimensional Hilbert space `ℂ` is
topologically irreducible. -/
theorem isTopIrreducible_punit_complex :
    IsTopIrreducible (fun _ : PUnit ↦ ContinuousLinearMap.id ℂ ℂ) := by
  refine ⟨inferInstance, fun K _ _ ↦ ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun w ↦ ?_)
    obtain ⟨z, hzK, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hw : (w * z⁻¹) • z = w := by
      rw [smul_eq_mul, inv_mul_cancel_right₀ hzne]
    exact hw ▸ K.smul_mem (w * z⁻¹) hzK

/-- The identity representation of `PUnit` on `ℂ` is integrable with respect to counting measure. -/
theorem isIntegrableProjRep_punit_complex :
    IsIntegrableProjRep (fun _ : PUnit ↦ ContinuousLinearMap.id ℂ ℂ)
      (Measure.count : Measure PUnit) :=
  ⟨(1 : ℂ), one_ne_zero, Integrable.of_finite⟩

/-- The identity representation of `PUnit` on `ℂ` is square-integrable with respect to counting
measure. -/
theorem isSquareIntegrableProjRep_punit_complex :
    IsSquareIntegrableProjRep (fun _ : PUnit ↦ ContinuousLinearMap.id ℂ ℂ)
      (Measure.count : Measure PUnit) :=
  isIntegrableProjRep_punit_complex.isSquareIntegrableProjRep
    isContUnitaryProjectiveRep_punit_complex

end SanityWitnesses

end QuantumHarmonic
