module

public import PaperLib.Algebra.Octonion.CayleyDickson
public import PaperLib.Analysis.Octonion.Automorphism
public import Mathlib.Algebra.Ring.Aut
public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Analysis.CayleyDickson.Quaternion
public import TauCeti.Analysis.Quaternion.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Compact Octonion Automorphisms $G_2$, Cayley--Dickson Frames, and Transitivity

Compact exceptional group $G_2 = \mathrm{Aut}(\mathbb{O})$ realized canonically as
`RingAut TauCeti.DivisionOctonionReal`, delegating automatic real-linearity, metric/cross-product
preservation, Cayley--Dickson doubling rules, and frame transitivity to
`PaperLib.Analysis.Octonion.Automorphism` (`DivisionOctonionReal.AlgAut.ofRingEquiv`,
`TauCeti.CayleyDickson.*`, and `DivisionOctonionReal.cayleyDoublingAut`), together with quaternion
basis sum identities in `namespace Quaternion`.

## Main declarations

- **Automatic $\mathbb{R}$-linearity & isometries (`namespace TauCeti.DivisionOctonionReal`)**:
  `forall_mul_comm_iff`, `map_smul_one`, `map_smul_real`, `map_re`, `map_trace`, `map_star`,
  `map_normSq`, `map_norm`, `map_inner`, `map_cross`, `map_imaginary`, `map_mem_imaginary_iff`,
  `toLinearIsometryEquiv`, `imaginaryIsometry`, `imaginaryIsometry_injective`.
- **Cayley--Dickson frames & doubling rules (`namespace TauCeti.DivisionOctonionReal`)**:
  `stdI`, `stdJ`, `stdK`, `stdL`, `inl_eq_sum`, `IsOrthonormalImagPair`, `IsCayleyDicksonTriple`,
  `isCayleyDicksonTriple_std`, `quatSubspace`, `quatEmbed`, `quatLinearIsometry`,
  `finrank_quatSubspace`, `quatEmbed_mul_perp`, `perp_mul_quatEmbed_mul_quatEmbed`,
  `quatEmbed_mul_perp_mul_quatEmbed`, `quatEmbed_mul_quatEmbed_mul_perp`,
  `quatEmbed_mul_perp_mul_quatEmbed_mul_perp`,
  `IsCayleyDicksonTriple.quatEmbed_mul_quatEmbed_mul_l`,
  `IsCayleyDicksonTriple.quatEmbed_mul_l_mul_quatEmbed`,
  `IsCayleyDicksonTriple.quatEmbed_mul_l_mul_quatEmbed_mul_l`.
- **Quaternion frame sums (`namespace Quaternion`)**:
  `quatImagBasis`, `quatBasis`, `quatBasis_eq_orthonormalBasisOneIJK`,
  `sum_quatImagBasis_mul_mul`, `sum_quatBasis_mul_mul_star`, `sum_star_quatBasis_mul_mul_star`,
  `sum_star_quatBasis_mul_mul`.
- **Frame automorphisms & transitivity (`namespace TauCeti.DivisionOctonionReal`)**:
  `frameEquiv`, `eq_of_map_stdTriple`, `eq_of_map_triple`, `exists_aut_map_triple`,
  `existsUnique_aut_map_triple`, `exists_cdTriple_of_orthonormal_pair`,
  `exists_aut_map_orthonormal_pair`, `exists_orthonormal_pair_of_unit_imaginary`,
  `exists_aut_map_unit_imaginary`.

## References

* Sergey Grigorian, *The two-step spectral locus of the octonionic structure operator*,
  arXiv:2610.26613 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion InnerProductSpace

namespace Quaternion

/-! ### Standard quaternion basis sum identities -/

/-- Standard imaginary quaternion basis `(i, j, k)`. -/
def quatImagBasis : Fin 3 → ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Standard quaternion basis `(1, i, j, k)`. -/
def quatBasis : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Definitional unfolding of `quatImagBasis`. -/
theorem quatImagBasis_def :
    quatImagBasis = ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] := by rfl

/-- Definitional unfolding of `quatBasis`. -/
theorem quatBasis_def : quatBasis = ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] := by rfl

/-- `quatBasis` agrees with `Quaternion.orthonormalBasisOneIJK`. -/
theorem quatBasis_eq_orthonormalBasisOneIJK :
    quatBasis = (Quaternion.orthonormalBasisOneIJK : Fin 4 → ℍ[ℝ]) :=
  Quaternion.coe_orthonormalBasisOneIJK.symm

/-- `quatImagBasis j` is the `j.succ` element of `Quaternion.orthonormalBasisOneIJK`. -/
theorem quatImagBasis_eq_orthonormalBasisOneIJK (j : Fin 3) :
    quatImagBasis j = Quaternion.orthonormalBasisOneIJK j.succ := by
  fin_cases j <;> simp [quatImagBasis_def, Quaternion.coe_orthonormalBasisOneIJK]

/-- Quaternion basis sum identity 1: `∑ j, ρ_j * r * ρ_j = -r - 2 * star r`. -/
theorem sum_quatImagBasis_mul_mul (r : ℍ[ℝ]) :
    ∑ j : Fin 3, quatImagBasis j * r * quatImagBasis j = -r - 2 * star r := by
  have h2 : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by rfl
  ext <;> simp [Fin.sum_univ_three, quatImagBasis_def, h2] <;> ring

/-- Quaternion basis sum identity 2: `∑ k, ρ_k * r * star ρ_k = (4 * r.re : ℍ[ℝ])`. -/
theorem sum_quatBasis_mul_mul_star (r : ℍ[ℝ]) :
    ∑ k : Fin 4, quatBasis k * r * star (quatBasis k) = ((4 * r.re : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [Fin.sum_univ_four, quatBasis_def]; ring

/-- Quaternion basis sum identity 3: `∑ k, star ρ_k * r * star ρ_k = -2 * star r`. -/
theorem sum_star_quatBasis_mul_mul_star (r : ℍ[ℝ]) :
    ∑ k : Fin 4, star (quatBasis k) * r * star (quatBasis k) = -2 * star r := by
  have h2 : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by rfl
  ext <;> simp [Fin.sum_univ_four, quatBasis_def, h2] <;> ring

/-- Quaternion basis sum identity 4: `∑ k, star ρ_k * r * ρ_k = (4 * r.re : ℍ[ℝ])`. -/
theorem sum_star_quatBasis_mul_mul (r : ℍ[ℝ]) :
    ∑ k : Fin 4, star (quatBasis k) * r * quatBasis k = ((4 * r.re : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [Fin.sum_univ_four, quatBasis_def]; ring

end Quaternion

namespace TauCeti.DivisionOctonionReal

open TauCeti CayleyDickson DivisionOctonionReal

/-! ### 1. Standard Cayley--Dickson units and center characterization -/

section StandardUnits

/-- The standard quaternion imaginary unit `i = ⟨⟨0, 1, 0, 0⟩, 0⟩` in `DivisionOctonionReal`. -/
def stdI : DivisionOctonionReal := CayleyDickson.inl ⟨0, 1, 0, 0⟩

/-- The standard quaternion imaginary unit `j = ⟨⟨0, 0, 1, 0⟩, 0⟩` in `DivisionOctonionReal`. -/
def stdJ : DivisionOctonionReal := CayleyDickson.inl ⟨0, 0, 1, 0⟩

/-- The standard quaternion imaginary unit `k = ⟨⟨0, 0, 0, 1⟩, 0⟩` in `DivisionOctonionReal`. -/
def stdK : DivisionOctonionReal := CayleyDickson.inl ⟨0, 0, 0, 1⟩

/-- The standard Cayley--Dickson doubling unit `ℓ = ⟨0, 1⟩` in `DivisionOctonionReal`. -/
def stdL : DivisionOctonionReal := CayleyDickson.doublingUnit ℍ[ℝ]

/-- Definitional unfolding of `stdI`. -/
theorem stdI_def : stdI = CayleyDickson.inl ⟨0, 1, 0, 0⟩ := by rfl

/-- Definitional unfolding of `stdJ`. -/
theorem stdJ_def : stdJ = CayleyDickson.inl ⟨0, 0, 1, 0⟩ := by rfl

/-- Definitional unfolding of `stdK`. -/
theorem stdK_def : stdK = CayleyDickson.inl ⟨0, 0, 0, 1⟩ := by rfl

/-- Definitional unfolding of `stdL`. -/
theorem stdL_def : stdL = CayleyDickson.doublingUnit ℍ[ℝ] := by rfl

/-- Product relation `stdI * stdJ = stdK`. -/
@[simp, grind =] theorem stdI_mul_stdJ : stdI * stdJ = stdK := by
  ext <;> simp [stdI_def, stdJ_def, stdK_def]

/-- Product relation `stdK * stdL = ⟨0, ⟨0, 0, 0, 1⟩⟩`. -/
@[simp, grind =] theorem stdK_mul_stdL : stdK * stdL = ⟨0, ⟨0, 0, 0, 1⟩⟩ := by
  ext <;> simp [stdK_def, stdL_def]

/-- Expansion of `CayleyDickson.inl a` in the standard frame `(1, stdI, stdJ, stdK)`. -/
theorem inl_eq_sum (a : ℍ[ℝ]) :
    CayleyDickson.inl a =
      a.re • (1 : DivisionOctonionReal) + a.imI • stdI + a.imJ • stdJ + a.imK • stdK := by
  ext <;> simp [stdI_def, stdJ_def, stdK_def]

/-- An octonion commutes with every octonion if and only if it is a real scalar multiple of `1`. -/
theorem forall_mul_comm_iff {x : DivisionOctonionReal} :
    (∀ y : DivisionOctonionReal, x * y = y * x) ↔
      ∃ r : ℝ, x = r • (1 : DivisionOctonionReal) := by
  refine ⟨fun h ↦ ⟨x.fst.re, ?_⟩, fun ⟨r, hr⟩ y ↦ by
    rw [hr, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]⟩
  have hL := congrArg (fun z : DivisionOctonionReal ↦
    (z.fst.imI, z.fst.imJ, z.fst.imK, z.snd.imI, z.snd.imJ, z.snd.imK)) (h stdL)
  have hI := congrArg (fun z : DivisionOctonionReal ↦ z.snd.imI) (h stdI)
  simp [stdL_def, stdI_def] at hL hI
  ext <;> simp <;> linarith

end StandardUnits

/-! ### 2. Automatic real-linearity and metric/cross-product preservation of $G_2$ -/

section AutomaticLinearity

variable (g : RingAut DivisionOctonionReal)

/-- Every ring automorphism of `DivisionOctonionReal` is automatically `ℝ`-linear. -/
theorem map_smul_real (r : ℝ) (x : DivisionOctonionReal) : g (r • x) = r • g x :=
  (AlgAut.ofRingEquiv g).map_smul r x

/-- Every ring automorphism of `DivisionOctonionReal` preserves real scalars `r • 1`. -/
theorem map_smul_one (r : ℝ) :
    g (r • (1 : DivisionOctonionReal)) = r • (1 : DivisionOctonionReal) := by
  rw [map_smul_real, map_one]

/-- Every ring automorphism of `DivisionOctonionReal` preserves `CayleyDickson.trace`. -/
theorem map_trace (x : DivisionOctonionReal) :
    CayleyDickson.trace (g x) = CayleyDickson.trace x :=
  (AlgAut.ofRingEquiv g).map_trace x

/-- Every ring automorphism of `DivisionOctonionReal` preserves `CayleyDickson.normSq`. -/
theorem map_normSq (x : DivisionOctonionReal) :
    CayleyDickson.normSq (g x) = CayleyDickson.normSq x :=
  (AlgAut.ofRingEquiv g).map_normSq x

/-- Every ring automorphism of `DivisionOctonionReal` preserves the real part. -/
theorem map_re (x : DivisionOctonionReal) : (g x).fst.re = x.fst.re :=
  (AlgAut.ofRingEquiv g).map_re x

/-- Every ring automorphism of `DivisionOctonionReal` commutes with octonion conjugation `star`. -/
theorem map_star (x : DivisionOctonionReal) : g (star x) = star (g x) :=
  (AlgAut.ofRingEquiv g).map_star x

/-- Every ring automorphism of `DivisionOctonionReal` preserves the Euclidean norm. -/
theorem map_norm (x : DivisionOctonionReal) : ‖g x‖ = ‖x‖ :=
  (AlgAut.ofRingEquiv g).norm_map x

/-- Every ring automorphism of `DivisionOctonionReal` preserves the real inner product. -/
theorem map_inner (x y : DivisionOctonionReal) : ⟪g x, g y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (AlgAut.ofRingEquiv g).inner_map x y

/-- Every ring automorphism of `DivisionOctonionReal` preserves the 7-dimensional cross product. -/
theorem map_cross (x y : DivisionOctonionReal) :
    g (CayleyDickson.cross x y) = CayleyDickson.cross (g x) (g y) :=
  (AlgAut.ofRingEquiv g).map_cross x y

/-- Every ring automorphism preserves membership in `CayleyDickson.imaginary ℝ`. -/
theorem map_imaginary (x : DivisionOctonionReal) :
    x ∈ CayleyDickson.imaginary ℝ ↔ g x ∈ CayleyDickson.imaginary ℝ :=
  ((AlgAut.ofRingEquiv g).map_mem_imaginary x).symm

/-- Reversed direction of `map_imaginary`. -/
theorem map_mem_imaginary_iff (x : DivisionOctonionReal) :
    g x ∈ CayleyDickson.imaginary ℝ ↔ x ∈ CayleyDickson.imaginary ℝ :=
  (AlgAut.ofRingEquiv g).map_mem_imaginary x

/-- Linear isometry equivalence on `DivisionOctonionReal` induced by `g : RingAut`. -/
noncomputable def toLinearIsometryEquiv : DivisionOctonionReal ≃ₗᵢ[ℝ] DivisionOctonionReal :=
  (AlgAut.ofRingEquiv g).toLinearIsometryEquiv

/-- Pointwise evaluation of `toLinearIsometryEquiv`. -/
@[simp, grind =] theorem toLinearIsometryEquiv_apply (x : DivisionOctonionReal) :
    toLinearIsometryEquiv g x = g x := by rfl

/-- Pointwise evaluation of `(toLinearIsometryEquiv g).symm`. -/
@[simp, grind =] theorem toLinearIsometryEquiv_symm_apply (x : DivisionOctonionReal) :
    (toLinearIsometryEquiv g).symm x = g.symm x := by rfl

/-- `toLinearIsometryEquiv` sends `1` to `LinearIsometryEquiv.refl`. -/
@[simp, grind =] theorem toLinearIsometryEquiv_one :
    toLinearIsometryEquiv (1 : RingAut DivisionOctonionReal) =
      LinearIsometryEquiv.refl ℝ DivisionOctonionReal :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `toLinearIsometryEquiv` respects composition of automorphisms. -/
theorem toLinearIsometryEquiv_mul (g h : RingAut DivisionOctonionReal) :
    toLinearIsometryEquiv (g * h) =
      (toLinearIsometryEquiv h).trans (toLinearIsometryEquiv g) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `toLinearIsometryEquiv` sends `g⁻¹` to `(toLinearIsometryEquiv g).symm`. -/
@[simp, grind =] theorem toLinearIsometryEquiv_inv :
    toLinearIsometryEquiv g⁻¹ = (toLinearIsometryEquiv g).symm :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Pointwise evaluation of `(toLinearIsometryEquiv g).toLinearEquiv.symm`. -/
theorem toLinearIsometryEquiv_toLinearEquiv_symm (x : DivisionOctonionReal) :
    (toLinearIsometryEquiv g).toLinearEquiv.symm x = g.symm x := by rfl

/-- Linear isometry equivalence on `CayleyDickson.imaginary ℝ` induced by `g : RingAut`. -/
noncomputable def imaginaryIsometry :
    ↥(CayleyDickson.imaginary ℝ) ≃ₗᵢ[ℝ] ↥(CayleyDickson.imaginary ℝ) :=
  (AlgAut.ofRingEquiv g).restrictImag

/-- Underlying value of `imaginaryIsometry g x`. -/
@[simp, grind =] theorem imaginaryIsometry_apply (x : CayleyDickson.imaginary ℝ) :
    (imaginaryIsometry g x).val = g x.val := by rfl

/-- Underlying value of `(imaginaryIsometry g).symm x`. -/
@[simp, grind =] theorem imaginaryIsometry_symm_apply (x : CayleyDickson.imaginary ℝ) :
    ((imaginaryIsometry g).symm x).val = g.symm x.val := by rfl

/-- `imaginaryIsometry` sends `1` to `LinearIsometryEquiv.refl`. -/
@[simp, grind =] theorem imaginaryIsometry_one :
    imaginaryIsometry (1 : RingAut DivisionOctonionReal) =
      LinearIsometryEquiv.refl ℝ ↥(CayleyDickson.imaginary ℝ) :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext rfl

/-- `imaginaryIsometry` respects composition of automorphisms. -/
theorem imaginaryIsometry_mul (g h : RingAut DivisionOctonionReal) :
    imaginaryIsometry (g * h) = (imaginaryIsometry h).trans (imaginaryIsometry g) :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext rfl

/-- `imaginaryIsometry` sends `g⁻¹` to `(imaginaryIsometry g).symm`. -/
@[simp, grind =] theorem imaginaryIsometry_inv :
    imaginaryIsometry g⁻¹ = (imaginaryIsometry g).symm :=
  LinearIsometryEquiv.ext fun _ ↦ Subtype.ext rfl

/-- The action of `RingAut DivisionOctonionReal` on `CayleyDickson.imaginary ℝ` is faithful. -/
theorem imaginaryIsometry_injective : Function.Injective imaginaryIsometry := by
  intro g₁ g₂ h
  have halg : AlgAut.ofRingEquiv g₁ = AlgAut.ofRingEquiv g₂ := AlgAut.restrictImag_injective h
  ext1 x
  exact congrArg (fun f : AlgAut ↦ f x) halg

end AutomaticLinearity

/-! ### 3. Imaginary identities, Cayley--Dickson triples, and doubling rules -/

section ImaginaryIdentities

/-- An octonion is imaginary if and only if it is orthogonal to `1`. -/
theorem mem_imaginary_iff_inner_one {x : DivisionOctonionReal} :
    x ∈ CayleyDickson.imaginary ℝ ↔ ⟪x, 1⟫_ℝ = 0 := by
  rw [CayleyDickson.mem_imaginary_iff_re, CayleyDickson.real_inner_eq_re_mul_star]; simp

/-- A unit imaginary octonion squares to `-1`. -/
theorem mul_self_eq_neg_one {x : DivisionOctonionReal} (hx : x ∈ CayleyDickson.imaginary ℝ)
    (hnorm : ‖x‖ = 1) : x * x = -1 := by
  rw [CayleyDickson.mul_self_of_mem_imaginary hx, hnorm]; simp

/-- The product of two orthogonal imaginary octonions is imaginary. -/
theorem mul_mem_imaginary_of_inner_eq_zero {x y : DivisionOctonionReal}
    (hx : x ∈ CayleyDickson.imaginary ℝ) (hy : y ∈ CayleyDickson.imaginary ℝ)
    (hxy : ⟪x, y⟫_ℝ = 0) : x * y ∈ CayleyDickson.imaginary ℝ := by
  rw [CayleyDickson.mul_eq_cross_of_inner_eq_zero hx hy hxy]
  exact CayleyDickson.cross_mem_imaginary x y

end ImaginaryIdentities

section CayleyDicksonFrames

/-- An orthonormal pair `(u, v)` of imaginary octonions. -/
def IsOrthonormalImagPair (u v : DivisionOctonionReal) : Prop :=
  u ∈ CayleyDickson.imaginary ℝ ∧ v ∈ CayleyDickson.imaginary ℝ ∧
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0

/-- Definitional unfolding of `IsOrthonormalImagPair`. -/
theorem isOrthonormalImagPair_def (u v : DivisionOctonionReal) :
    IsOrthonormalImagPair u v ↔
      u ∈ CayleyDickson.imaginary ℝ ∧ v ∈ CayleyDickson.imaginary ℝ ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 := by rfl

/-- A **Cayley--Dickson triple** `(u, v, l)` in `DivisionOctonionReal`: three mutually orthogonal
unit imaginary octonions such that `l` is also orthogonal to `u * v`. -/
def IsCayleyDicksonTriple (u v l : DivisionOctonionReal) : Prop :=
  u ∈ CayleyDickson.imaginary ℝ ∧ v ∈ CayleyDickson.imaginary ℝ ∧
  l ∈ CayleyDickson.imaginary ℝ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖l‖ = 1 ∧
  ⟪u, v⟫_ℝ = 0 ∧ ⟪u, l⟫_ℝ = 0 ∧ ⟪v, l⟫_ℝ = 0 ∧ ⟪u * v, l⟫_ℝ = 0

/-- Definitional unfolding of `IsCayleyDicksonTriple`. -/
theorem isCayleyDicksonTriple_def (u v l : DivisionOctonionReal) :
    IsCayleyDicksonTriple u v l ↔
      u ∈ CayleyDickson.imaginary ℝ ∧ v ∈ CayleyDickson.imaginary ℝ ∧
      l ∈ CayleyDickson.imaginary ℝ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖l‖ = 1 ∧
      ⟪u, v⟫_ℝ = 0 ∧ ⟪u, l⟫_ℝ = 0 ∧ ⟪v, l⟫_ℝ = 0 ∧ ⟪u * v, l⟫_ℝ = 0 := by rfl

/-- The first two elements of a Cayley--Dickson triple form an orthonormal imaginary pair. -/
theorem IsCayleyDicksonTriple.isOrthonormalImagPair {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : IsOrthonormalImagPair u v :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The standard triple `(stdI, stdJ, stdL)` is a Cayley--Dickson triple. -/
theorem isCayleyDicksonTriple_std : IsCayleyDicksonTriple stdI stdJ stdL := by
  refine ⟨by simp [stdI_def, CayleyDickson.mem_imaginary],
    by simp [stdJ_def, CayleyDickson.mem_imaginary],
    by simp [stdL_def, CayleyDickson.mem_imaginary],
    by rw [CayleyDickson.norm_eq_sqrt_normSq]; simp [stdI_def, normSq_def, Quaternion.normSq_def'],
    by rw [CayleyDickson.norm_eq_sqrt_normSq]; simp [stdJ_def, normSq_def, Quaternion.normSq_def'],
    by rw [CayleyDickson.norm_eq_sqrt_normSq]; simp [stdL_def, normSq_def, Quaternion.normSq_def'],
    by rw [CayleyDickson.real_inner_eq_re_mul_star]; simp [stdI_def, stdJ_def],
    by rw [CayleyDickson.real_inner_eq_re_mul_star]; simp [stdI_def, stdL_def],
    by rw [CayleyDickson.real_inner_eq_re_mul_star]; simp [stdJ_def, stdL_def],
    by rw [stdI_mul_stdJ, CayleyDickson.real_inner_eq_re_mul_star]; simp [stdK_def, stdL_def]⟩

/-- Automorphisms of `DivisionOctonionReal` preserve Cayley--Dickson triples. -/
theorem IsCayleyDicksonTriple.map {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) (g : RingAut DivisionOctonionReal) :
    IsCayleyDicksonTriple (g u) (g v) (g l) := by
  rcases h with ⟨hu, hv, hl, hnu, hnv, hnl, huv, hul, hvl, huvl⟩
  exact ⟨(map_imaginary g u).mp hu, (map_imaginary g v).mp hv, (map_imaginary g l).mp hl,
    by rw [map_norm, hnu], by rw [map_norm, hnv], by rw [map_norm, hnl],
    by rw [map_inner, huv], by rw [map_inner, hul], by rw [map_inner, hvl],
    by rw [← map_mul, map_inner, huvl]⟩

private def quatMap (u v : DivisionOctonionReal) : ℍ[ℝ] →ₗ[ℝ] DivisionOctonionReal where
  toFun q := q.re • (1 : DivisionOctonionReal) + q.imI • u + q.imJ • v + q.imK • (u * v)
  map_add' p q := by
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      add_smul]; abel
  map_smul' r q := by
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- The quaternionic subspace spanned by `{1, u, v, u * v}`. -/
def quatSubspace (u v : DivisionOctonionReal) : Submodule ℝ DivisionOctonionReal :=
  LinearMap.range (quatMap u v)

section QuatEmbed

variable {u v : DivisionOctonionReal}

private theorem pair_mul_table (h : IsOrthonormalImagPair u v) :
    u * u = -1 ∧ v * v = -1 ∧ (u * v) * (u * v) = -1 ∧
    v * u = -(u * v) ∧ u * (u * v) = -v ∧ (u * v) * u = v ∧
    (u * v) * v = -u ∧ v * (u * v) = u ∧
    u * v ∈ CayleyDickson.imaginary ℝ ∧ ‖u * v‖ = 1 ∧
    ⟪u * v, u⟫_ℝ = 0 ∧ ⟪u * v, v⟫_ℝ = 0 := by
  have hu := h.1; have hv := h.2.1; have hnu := h.2.2.1; have hnv := h.2.2.2.1
  have huv := h.2.2.2.2; have hu2 := mul_self_eq_neg_one hu hnu
  have hv2 := mul_self_eq_neg_one hv hnv; have hw_im := mul_mem_imaginary_of_inner_eq_zero hu hv huv
  have hnw : ‖u * v‖ = 1 := by rw [norm_mul, hnu, hnv, mul_one]
  have huw : u * (u * v) = -v := by rw [← CayleyDickson.left_alternative, hu2, neg_one_mul]
  have hwv : (u * v) * v = -u := by rw [CayleyDickson.right_alternative, hv2, mul_neg_one]
  have hw_u : ⟪u * v, u⟫_ℝ = 0 := by
    rw [CayleyDickson.mul_eq_cross_of_inner_eq_zero hu hv huv]
    exact CayleyDickson.inner_cross_self_left u v
  have hw_v : ⟪u * v, v⟫_ℝ = 0 := by
    rw [CayleyDickson.mul_eq_cross_of_inner_eq_zero hu hv huv]
    exact CayleyDickson.inner_cross_self_right u v
  have hvu : v * u = -(u * v) :=
    CayleyDickson.mul_eq_neg_mul_swap_of_inner_eq_zero hv hu (by rw [real_inner_comm, huv])
  have hwu : (u * v) * u = v := by
    rw [CayleyDickson.mul_eq_neg_mul_swap_of_inner_eq_zero hw_im hu hw_u, huw, neg_neg]
  have hvw : v * (u * v) = u := by
    rw [CayleyDickson.mul_eq_neg_mul_swap_of_inner_eq_zero hv hw_im
      (by rw [real_inner_comm, hw_v]), hwv, neg_neg]
  exact ⟨hu2, hv2, mul_self_eq_neg_one hw_im hnw, hvu, huw, hwu, hwv, hvw, hw_im, hnw, hw_u, hw_v⟩

/-- The unital quaternion algebra embedding `ℍ[ℝ] →+* DivisionOctonionReal` associated to an
orthonormal pair `(u, v)` of imaginary octonions, sending `1, i, j, k` to `1, u, v, u * v`. -/
def quatEmbed (h : IsOrthonormalImagPair u v) : ℍ[ℝ] →+* DivisionOctonionReal where
  toFun := quatMap u v; map_one' := by simp [quatMap]
  map_zero' := map_zero (quatMap u v); map_add' := map_add (quatMap u v)
  map_mul' p q := by
    obtain ⟨hu2, hv2, hw2, hvu, huw, hwu, hwv, hvw, _⟩ := pair_mul_table h
    simp only [quatMap, LinearMap.coe_mk, AddHom.coe_mk, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hu2, hv2, hw2, hvu, huw, hwu, hwv, hvw, smul_neg]
    module

/-- Pointwise evaluation of `quatEmbed`. -/
@[grind =] theorem quatEmbed_apply (h : IsOrthonormalImagPair u v) (q : ℍ[ℝ]) :
    quatEmbed h q = q.re • (1 : DivisionOctonionReal) + q.imI • u + q.imJ • v +
      q.imK • (u * v) := by rfl

/-- `quatEmbed h` is `ℝ`-linear. -/
@[simp, grind =] theorem quatEmbed_map_smul (h : IsOrthonormalImagPair u v) (r : ℝ) (q : ℍ[ℝ]) :
    quatEmbed h (r • q) = r • quatEmbed h q := map_smul (quatMap u v) r q

/-- `quatEmbed h` commutes with `star`. -/
@[simp, grind =] theorem quatEmbed_map_star (h : IsOrthonormalImagPair u v) (q : ℍ[ℝ]) :
    quatEmbed h (star q) = star (quatEmbed h q) := by
  have hw_im := (pair_mul_table h).2.2.2.2.2.2.2.2.1
  simp only [quatEmbed_apply, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, star_add, CayleyDickson.star_smul, star_one,
    CayleyDickson.mem_imaginary_iff_star_eq_neg.mp h.1,
    CayleyDickson.mem_imaginary_iff_star_eq_neg.mp h.2.1,
    CayleyDickson.mem_imaginary_iff_star_eq_neg.mp hw_im, neg_smul, smul_neg]

/-- `quatEmbed h` preserves the real inner product. -/
@[simp, grind =] theorem quatEmbed_inner (h : IsOrthonormalImagPair u v) (p q : ℍ[ℝ]) :
    ⟪quatEmbed h p, quatEmbed h q⟫_ℝ = ⟪p, q⟫_ℝ := by
  obtain ⟨_, _, _, _, _, _, _, _, hw_im, hnw, hwu, hwv⟩ := pair_mul_table h
  have hu1 := mem_imaginary_iff_inner_one.mp h.1; have hv1 := mem_imaginary_iff_inner_one.mp h.2.1
  have hw1 := mem_imaginary_iff_inner_one.mp hw_im
  have h1u : ⟪(1 : DivisionOctonionReal), u⟫_ℝ = 0 := by rw [real_inner_comm, hu1]
  have h1v : ⟪(1 : DivisionOctonionReal), v⟫_ℝ = 0 := by rw [real_inner_comm, hv1]
  have h1w : ⟪(1 : DivisionOctonionReal), u * v⟫_ℝ = 0 := by rw [real_inner_comm, hw1]
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, h.2.2.2.2]
  have huw : ⟪u, u * v⟫_ℝ = 0 := by rw [real_inner_comm, hwu]
  have hvw : ⟪v, u * v⟫_ℝ = 0 := by rw [real_inner_comm, hwv]
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.2.2.1, one_pow]
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.2.2.2.1, one_pow]
  have hww : ⟪u * v, u * v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnw, one_pow]
  have h11 : ⟪(1 : DivisionOctonionReal), 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_one, one_pow]
  simp only [quatEmbed_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h11, huu, hvv, hww, hu1, hv1, hw1, h1u, h1v, h1w, h.2.2.2.2, hvu, hwu,
    huw, hwv, hvw, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]; ring

/-- `quatEmbed h` preserves the Euclidean norm. -/
@[simp, grind =] theorem quatEmbed_norm (h : IsOrthonormalImagPair u v) (q : ℍ[ℝ]) :
    ‖quatEmbed h q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, quatEmbed_inner]

/-- `quatEmbed h` bundled as an `ℝ`-linear isometry `ℍ[ℝ] →ₗᵢ[ℝ] DivisionOctonionReal`. -/
noncomputable def quatLinearIsometry (h : IsOrthonormalImagPair u v) :
    ℍ[ℝ] →ₗᵢ[ℝ] DivisionOctonionReal where
  toLinearMap := quatMap u v; norm_map' := quatEmbed_norm h

/-- Pointwise evaluation of `quatLinearIsometry`. -/
@[simp, grind =] theorem quatLinearIsometry_apply (h : IsOrthonormalImagPair u v) (q : ℍ[ℝ]) :
    quatLinearIsometry h q = quatEmbed h q := by rfl

/-- The quaternion subalgebra `quatSubspace u v` has real dimension `4`. -/
theorem finrank_quatSubspace (h : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (quatSubspace u v) = 4 := by
  have hrange : quatSubspace u v = LinearMap.range (quatLinearIsometry h).toLinearMap := by rfl
  rw [hrange, LinearMap.finrank_range_of_inj (quatLinearIsometry h).injective,
    Quaternion.finrank_eq_four]

/-- The quaternion embedding associated to a Cayley--Dickson triple `(u, v, l)`. -/
def IsCayleyDicksonTriple.quatEmbed {l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : ℍ[ℝ] →+* DivisionOctonionReal :=
  DivisionOctonionReal.quatEmbed h.isOrthonormalImagPair

/-- Membership of `ξ` in `(quatSubspace u v)ᗮ` unfolded into four orthogonality conditions. -/
theorem mem_quatSubspace_orthogonal_iff {ξ : DivisionOctonionReal} :
    ξ ∈ (quatSubspace u v)ᗮ ↔
      ξ ∈ CayleyDickson.imaginary ℝ ∧ ⟪u, ξ⟫_ℝ = 0 ∧ ⟪v, ξ⟫_ℝ = 0 ∧ ⟪u * v, ξ⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun ⟨hξ, huξ, hvξ, hwξ⟩ x ⟨q, hq⟩ ↦ ?_⟩
  · have h1 : ⟪(1 : DivisionOctonionReal), ξ⟫_ℝ = 0 := h 1 ⟨1, by simp [quatMap]⟩
    exact ⟨mem_imaginary_iff_inner_one.mpr (by rw [real_inner_comm, h1]),
      h u ⟨⟨0, 1, 0, 0⟩, by simp [quatMap]⟩, h v ⟨⟨0, 0, 1, 0⟩, by simp [quatMap]⟩,
      h (u * v) ⟨⟨0, 0, 0, 1⟩, by simp [quatMap]⟩⟩
  · subst hq
    have h1ξ : ⟪(1 : DivisionOctonionReal), ξ⟫_ℝ = 0 := by
      rw [real_inner_comm, ← mem_imaginary_iff_inner_one]; exact hξ
    simp only [quatMap, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, real_inner_smul_left,
      h1ξ, huξ, hvξ, hwξ, mul_zero, add_zero]

private theorem quatEmbed_mem_span (h : IsOrthonormalImagPair u v) (r : ℍ[ℝ]) :
    quatEmbed h r ∈ Submodule.span ℝ ({(1 : DivisionOctonionReal), u, v, u * v} : Set _) := by
  rw [quatEmbed_apply]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private theorem perp_cross_inner (h : IsOrthonormalImagPair u v) {ξ : DivisionOctonionReal}
    (hξ : ξ ∈ (quatSubspace u v)ᗮ) :
    ξ ∈ CayleyDickson.imaginary ℝ ∧ ⟪ξ, u⟫_ℝ = 0 ∧ ⟪ξ, v⟫_ℝ = 0 ∧
      ⟪ξ, CayleyDickson.cross u v⟫_ℝ = 0 := by
  obtain ⟨hξ_im, huξ, hvξ, huvξ⟩ := mem_quatSubspace_orthogonal_iff.mp hξ
  refine ⟨hξ_im, by rw [real_inner_comm, huξ], by rw [real_inner_comm, hvξ], ?_⟩
  rw [← CayleyDickson.mul_eq_cross_of_inner_eq_zero h.1 h.2.1 h.2.2.2.2, real_inner_comm, huvξ]

/-- Complement-product rule 1: `e(r) * ξ = ξ * e(star r)` for `ξ ∈ (quatSubspace u v)ᗮ`. -/
theorem quatEmbed_mul_perp (h : IsOrthonormalImagPair u v) {ξ : DivisionOctonionReal}
    (hξ : ξ ∈ (quatSubspace u v)ᗮ) (r : ℍ[ℝ]) :
    quatEmbed h r * ξ = ξ * quatEmbed h (star r) := by
  obtain ⟨hξ_im, hξu, hξv, hξuv⟩ := perp_cross_inner h hξ
  rw [quatEmbed_map_star]
  exact CayleyDickson.mul_eq_mul_star_of_mem_span_quat h.1 h.2.1 hξ_im h.2.2.2.2 hξu hξv hξuv
    (quatEmbed_mem_span h r)

/-- Complement-product rule 3: `(e(r) * ξ) * e(p) = e(r * star p) * ξ` for
`ξ ∈ (quatSubspace u v)ᗮ`. -/
theorem quatEmbed_mul_perp_mul_quatEmbed (h : IsOrthonormalImagPair u v)
    {ξ : DivisionOctonionReal} (hξ : ξ ∈ (quatSubspace u v)ᗮ) (r p : ℍ[ℝ]) :
    (quatEmbed h r * ξ) * quatEmbed h p = quatEmbed h (r * star p) * ξ := by
  obtain ⟨hξ_im, hξu, hξv, hξuv⟩ := perp_cross_inner h hξ
  rw [map_mul, quatEmbed_map_star]
  exact CayleyDickson.mul_mul_right_eq_mul_star_mul_of_mem_span_quat h.1 h.2.1 hξ_im h.2.2.2.2
    hξu hξv hξuv (quatEmbed_mem_span h r) (quatEmbed_mem_span h p)

/-- Complement-product rule 2: `(ξ * e(r)) * e(p) = ξ * e(p * r)` for `ξ ∈ (quatSubspace u v)ᗮ`. -/
theorem perp_mul_quatEmbed_mul_quatEmbed (h : IsOrthonormalImagPair u v)
    {ξ : DivisionOctonionReal} (hξ : ξ ∈ (quatSubspace u v)ᗮ) (r p : ℍ[ℝ]) :
    (ξ * quatEmbed h r) * quatEmbed h p = ξ * quatEmbed h (p * r) := by
  rw [← star_star r, ← quatEmbed_mul_perp h hξ (star r),
    quatEmbed_mul_perp_mul_quatEmbed h hξ (star r) p,
    quatEmbed_mul_perp h hξ (star r * star p), star_mul, star_star, star_star]

/-- Left-multiplication doubling rule on `(quatSubspace u v)ᗮ`:
`e(p) * (e(r) * ξ) = e(r * p) * ξ`. -/
theorem quatEmbed_mul_quatEmbed_mul_perp (h : IsOrthonormalImagPair u v)
    {ξ : DivisionOctonionReal} (hξ : ξ ∈ (quatSubspace u v)ᗮ) (p r : ℍ[ℝ]) :
    quatEmbed h p * (quatEmbed h r * ξ) = quatEmbed h (r * p) * ξ := by
  obtain ⟨hξ_im, hξu, hξv, hξuv⟩ := perp_cross_inner h hξ
  rw [map_mul]
  exact CayleyDickson.mul_mul_eq_mul_swap_mul_of_mem_span_quat h.1 h.2.1 hξ_im h.2.2.2.2
    hξu hξv hξuv (quatEmbed_mem_span h p) (quatEmbed_mem_span h r)

/-- Product of two complement elements along `ξ ∈ (quatSubspace u v)ᗮ`:
`(e(p) * ξ) * (e(s) * ξ) = -(‖ξ‖^2) • e(star s * p)`. -/
theorem quatEmbed_mul_perp_mul_quatEmbed_mul_perp (h : IsOrthonormalImagPair u v)
    {ξ : DivisionOctonionReal} (hξ : ξ ∈ (quatSubspace u v)ᗮ) (p s : ℍ[ℝ]) :
    (quatEmbed h p * ξ) * (quatEmbed h s * ξ) = -(‖ξ‖ ^ 2) • quatEmbed h (star s * p) := by
  obtain ⟨hξ_im, hξu, hξv, hξuv⟩ := perp_cross_inner h hξ
  rw [map_mul, quatEmbed_map_star, neg_smul]
  exact CayleyDickson.mul_mul_mul_eq_neg_norm_sq_smul_of_mem_span_quat h.1 h.2.1 hξ_im h.2.2.2.2
    hξu hξv hξuv (quatEmbed_mem_span h p) (quatEmbed_mem_span h s)

/-- The third vector `l` of a Cayley--Dickson triple lies in `(quatSubspace u v)ᗮ`. -/
theorem IsCayleyDicksonTriple.mem_quatSubspace_orthogonal {l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : l ∈ (quatSubspace u v)ᗮ :=
  mem_quatSubspace_orthogonal_iff.mpr
    ⟨h.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Cayley--Dickson doubling rule 1: `e(p) * (e(r) * l) = e(r * p) * l`. -/
theorem IsCayleyDicksonTriple.quatEmbed_mul_quatEmbed_mul_l {l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) (p r : ℍ[ℝ]) :
    h.quatEmbed p * (h.quatEmbed r * l) = h.quatEmbed (r * p) * l :=
  quatEmbed_mul_quatEmbed_mul_perp h.isOrthonormalImagPair h.mem_quatSubspace_orthogonal p r

/-- Cayley--Dickson doubling rule 2: `(e(r) * l) * e(p) = e(r * star p) * l`. -/
theorem IsCayleyDicksonTriple.quatEmbed_mul_l_mul_quatEmbed {l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) (r p : ℍ[ℝ]) :
    (h.quatEmbed r * l) * h.quatEmbed p = h.quatEmbed (r * star p) * l :=
  quatEmbed_mul_perp_mul_quatEmbed h.isOrthonormalImagPair h.mem_quatSubspace_orthogonal r p

/-- Cayley--Dickson doubling rule 3: `(e(p) * l) * (e(s) * l) = -e(star s * p)`. -/
theorem IsCayleyDicksonTriple.quatEmbed_mul_l_mul_quatEmbed_mul_l {l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) (p s : ℍ[ℝ]) :
    (h.quatEmbed p * l) * (h.quatEmbed s * l) = -h.quatEmbed (star s * p) := by
  rw [IsCayleyDicksonTriple.quatEmbed,
    quatEmbed_mul_perp_mul_quatEmbed_mul_perp h.isOrthonormalImagPair
      h.mem_quatSubspace_orthogonal p s, h.2.2.2.2.2.1, one_pow, neg_smul, one_smul]

end QuatEmbed

end CayleyDicksonFrames

/-! ### 4. Frame automorphisms, uniqueness, and transitivity of $G_2$ -/

section FrameTransitivity

private theorem triple_orth_quatSubalgebraImag {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) :
    (⟨l, h.2.2.1⟩ : CayleyDickson.imaginary ℝ) ∈
      (CayleyDickson.quatSubalgebraImag ⟨u, h.1⟩ ⟨v, h.2.1⟩)ᗮ := by
  rw [CayleyDickson.mem_orthogonal_quatSubalgebraImag_iff]
  refine ⟨by change ⟪l, u⟫_ℝ = 0; rw [real_inner_comm, h.2.2.2.2.2.2.2.1],
    by change ⟪l, v⟫_ℝ = 0; rw [real_inner_comm, h.2.2.2.2.2.2.2.2.1], ?_⟩
  change ⟪l, CayleyDickson.cross u v⟫_ℝ = 0
  rw [← CayleyDickson.mul_eq_cross_of_inner_eq_zero h.1 h.2.1 h.2.2.2.2.2.2.1,
    real_inner_comm, h.2.2.2.2.2.2.2.2.2]

/-- The unique octonion automorphism `frameEquiv h : RingAut DivisionOctonionReal` sending the
standard Cayley--Dickson triple `(stdI, stdJ, stdL)` to `(u, v, l)`. -/
noncomputable def frameEquiv {u v l : DivisionOctonionReal} (h : IsCayleyDicksonTriple u v l) :
    RingAut DivisionOctonionReal :=
  (DivisionOctonionReal.cayleyDoublingAut
    (u := ⟨u, h.1⟩) (v := ⟨v, h.2.1⟩) (ℓ := ⟨l, h.2.2.1⟩)
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.1
    (triple_orth_quatSubalgebraImag h)).toRingEquiv

/-- Explicit formula for `frameEquiv h` on `x : DivisionOctonionReal`. -/
theorem frameEquiv_apply {u v l : DivisionOctonionReal} (h : IsCayleyDicksonTriple u v l)
    (x : DivisionOctonionReal) :
    frameEquiv h x = h.quatEmbed x.fst + h.quatEmbed x.snd * l := by
  cases x; rfl

/-- `frameEquiv h` agrees with `h.quatEmbed` on the embedded quaternion algebra. -/
@[simp, grind =] theorem frameEquiv_inl {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) (p : ℍ[ℝ]) :
    frameEquiv h (CayleyDickson.inl p) = h.quatEmbed p := by simp [frameEquiv_apply]

/-- `frameEquiv h` sends `stdI` to `u`. -/
@[simp, grind =] theorem frameEquiv_stdI {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : frameEquiv h stdI = u := by
  simp [frameEquiv_apply, stdI_def, IsCayleyDicksonTriple.quatEmbed, quatEmbed_apply]

/-- `frameEquiv h` sends `stdJ` to `v`. -/
@[simp, grind =] theorem frameEquiv_stdJ {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : frameEquiv h stdJ = v := by
  simp [frameEquiv_apply, stdJ_def, IsCayleyDicksonTriple.quatEmbed, quatEmbed_apply]

/-- `frameEquiv h` sends `stdK` to `u * v`. -/
@[simp, grind =] theorem frameEquiv_stdK {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : frameEquiv h stdK = u * v := by
  simp [frameEquiv_apply, stdK_def, IsCayleyDicksonTriple.quatEmbed, quatEmbed_apply]

/-- `frameEquiv h` sends `stdL` to `l`. -/
@[simp, grind =] theorem frameEquiv_stdL {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : frameEquiv h stdL = l := by
  simp [frameEquiv_apply, stdL_def, IsCayleyDicksonTriple.quatEmbed, quatEmbed_apply]

/-- `(frameEquiv h).symm` sends `u` to `stdI`. -/
@[simp, grind =] theorem frameEquiv_symm_u {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : (frameEquiv h).symm u = stdI :=
  (frameEquiv h).symm_apply_eq.mpr (frameEquiv_stdI h).symm

/-- `(frameEquiv h).symm` sends `v` to `stdJ`. -/
@[simp, grind =] theorem frameEquiv_symm_v {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : (frameEquiv h).symm v = stdJ :=
  (frameEquiv h).symm_apply_eq.mpr (frameEquiv_stdJ h).symm

/-- `(frameEquiv h).symm` sends `l` to `stdL`. -/
@[simp, grind =] theorem frameEquiv_symm_l {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : (frameEquiv h).symm l = stdL :=
  (frameEquiv h).symm_apply_eq.mpr (frameEquiv_stdL h).symm

/-- Two octonion automorphisms that agree on `(stdI, stdJ, stdL)` are equal. -/
theorem eq_of_map_stdTriple {g₁ g₂ : RingAut DivisionOctonionReal}
    (hI : g₁ stdI = g₂ stdI) (hJ : g₁ stdJ = g₂ stdJ) (hL : g₁ stdL = g₂ stdL) : g₁ = g₂ := by
  have hK : g₁ stdK = g₂ stdK := by rw [← stdI_mul_stdJ, map_mul, map_mul, hI, hJ]
  have hinl : ∀ q : ℍ[ℝ], g₁ (CayleyDickson.inl q) = g₂ (CayleyDickson.inl q) := fun q ↦ by
    rw [inl_eq_sum]; simp only [map_add, map_smul_real, map_one, hI, hJ, hK]
  ext1 x
  rw [CayleyDickson.decomp_inl_doublingUnit x, ← stdL_def, map_add, map_add, map_mul, map_mul,
    hinl, hinl, hL]

/-- Two octonion automorphisms that agree on any Cayley--Dickson triple `(u, v, l)` are equal. -/
theorem eq_of_map_triple {u v l : DivisionOctonionReal} (h : IsCayleyDicksonTriple u v l)
    {g₁ g₂ : RingAut DivisionOctonionReal}
    (hu : g₁ u = g₂ u) (hv : g₁ v = g₂ v) (hl : g₁ l = g₂ l) : g₁ = g₂ :=
  mul_right_cancel (b := frameEquiv h) <|
    eq_of_map_stdTriple (by simp [hu]) (by simp [hv]) (by simp [hl])

/-- `frameEquiv` of the standard Cayley--Dickson triple is the identity automorphism. -/
@[simp, grind =] theorem frameEquiv_std : frameEquiv isCayleyDicksonTriple_std = 1 :=
  eq_of_map_stdTriple (by simp) (by simp) (by simp)

/-- **Transitivity of $G_2$ on Cayley--Dickson triples**: any two Cayley--Dickson triples are
related by an octonion automorphism. -/
theorem exists_aut_map_triple {u₁ v₁ l₁ u₂ v₂ l₂ : DivisionOctonionReal}
    (h₁ : IsCayleyDicksonTriple u₁ v₁ l₁) (h₂ : IsCayleyDicksonTriple u₂ v₂ l₂) :
    ∃ g : RingAut DivisionOctonionReal, g u₁ = u₂ ∧ g v₁ = v₂ ∧ g l₁ = l₂ := by
  obtain ⟨f, hfu, hfv, hfl⟩ := AlgAut.exists_map_cayleyTriple
    (u := ⟨u₁, h₁.1⟩) (v := ⟨v₁, h₁.2.1⟩) (ℓ := ⟨l₁, h₁.2.2.1⟩)
    (u' := ⟨u₂, h₂.1⟩) (v' := ⟨v₂, h₂.2.1⟩) (ℓ' := ⟨l₂, h₂.2.2.1⟩)
    h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2.2.1 h₁.2.2.2.2.2.1 (triple_orth_quatSubalgebraImag h₁)
    h₂.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2.2.1 h₂.2.2.2.2.2.1 (triple_orth_quatSubalgebraImag h₂)
  exact ⟨f.toRingEquiv, congrArg Subtype.val hfu, congrArg Subtype.val hfv,
    congrArg Subtype.val hfl⟩

/-- **Simple transitivity of $G_2$ on Cayley--Dickson triples**: any two Cayley--Dickson triples
are related by a unique octonion automorphism. -/
theorem existsUnique_aut_map_triple {u₁ v₁ l₁ u₂ v₂ l₂ : DivisionOctonionReal}
    (h₁ : IsCayleyDicksonTriple u₁ v₁ l₁) (h₂ : IsCayleyDicksonTriple u₂ v₂ l₂) :
    ∃! g : RingAut DivisionOctonionReal, g u₁ = u₂ ∧ g v₁ = v₂ ∧ g l₁ = l₂ := by
  obtain ⟨g, hgu, hgv, hgl⟩ := exists_aut_map_triple h₁ h₂
  exact ⟨g, ⟨hgu, hgv, hgl⟩, fun g' ⟨hgu', hgv', hgl'⟩ ↦
    eq_of_map_triple h₁ (hgu'.trans hgu.symm) (hgv'.trans hgv.symm) (hgl'.trans hgl.symm)⟩

private theorem exists_unit_mem_orthogonal {S : Submodule ℝ DivisionOctonionReal}
    (hS : Module.finrank ℝ S < 8) : ∃ w ∈ Sᗮ, ‖w‖ = 1 := by
  have hpos : 0 < Module.finrank ℝ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [DivisionOctonionReal.finrank_eq_eight] at hsum; omega
  have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : Sᗮ)
  have hnw : ‖w‖ ≠ 0 := (norm_pos_iff.mpr fun h0 ↦ hw0 (Subtype.ext h0)).ne'
  exact ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw, by simp [norm_smul, inv_mul_cancel₀ hnw]⟩

/-- Every orthonormal pair `(u, v)` of imaginary octonions extends to a Cayley--Dickson triple. -/
theorem exists_cdTriple_of_orthonormal_pair {u v : DivisionOctonionReal}
    (h : IsOrthonormalImagPair u v) : ∃ l : DivisionOctonionReal, IsCayleyDicksonTriple u v l := by
  obtain ⟨l, hl_mem, hnl⟩ := exists_unit_mem_orthogonal (by rw [finrank_quatSubspace h]; omega)
  obtain ⟨hl_im, hul, hvl, huvl⟩ := mem_quatSubspace_orthogonal_iff.mp hl_mem
  exact ⟨l, h.1, h.2.1, hl_im, h.2.2.1, h.2.2.2.1, hnl, h.2.2.2.2, hul, hvl, huvl⟩

/-- **Transitivity of $G_2$ on orthonormal imaginary pairs**. -/
theorem exists_aut_map_orthonormal_pair {u₁ v₁ u₂ v₂ : DivisionOctonionReal}
    (h₁ : IsOrthonormalImagPair u₁ v₁) (h₂ : IsOrthonormalImagPair u₂ v₂) :
    ∃ g : RingAut DivisionOctonionReal, g u₁ = u₂ ∧ g v₁ = v₂ := by
  obtain ⟨f, hfu, hfv⟩ := AlgAut.exists_map_pair_eq
    (a := ⟨u₁, h₁.1⟩) (b := ⟨v₁, h₁.2.1⟩) (a' := ⟨u₂, h₂.1⟩) (b' := ⟨v₂, h₂.2.1⟩)
    (by change ‖u₁‖ = ‖u₂‖; rw [h₁.2.2.1, h₂.2.2.1])
    (by change ‖v₁‖ = ‖v₂‖; rw [h₁.2.2.2.1, h₂.2.2.2.1])
    (by change ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ; rw [h₁.2.2.2.2, h₂.2.2.2.2])
  exact ⟨f.toRingEquiv, congrArg Subtype.val hfu, congrArg Subtype.val hfv⟩

/-- Every unit imaginary octonion extends to an orthonormal imaginary pair. -/
theorem exists_orthonormal_pair_of_unit_imaginary {n : DivisionOctonionReal}
    (hn : n ∈ CayleyDickson.imaginary ℝ) (hnorm : ‖n‖ = 1) :
    ∃ v : DivisionOctonionReal, IsOrthonormalImagPair n v := by
  classical
  let s : Finset DivisionOctonionReal := {1, n}
  have hle : Module.finrank ℝ (Submodule.span ℝ (s : Set DivisionOctonionReal)) < 8 :=
    Nat.lt_of_le_of_lt ((finrank_span_le_card (s : Set DivisionOctonionReal)).trans
      (by simpa [s] using Finset.card_insert_le (1 : DivisionOctonionReal) {n})) (by omega)
  obtain ⟨v, hv_mem, hnv⟩ := exists_unit_mem_orthogonal hle
  have hv1 : ⟪(1 : DivisionOctonionReal), v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv_mem 1 (Submodule.subset_span (by simp [s]))
  have hvn : ⟪n, v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv_mem n (Submodule.subset_span (by simp [s]))
  exact ⟨v, hn, mem_imaginary_iff_inner_one.mpr (by rw [real_inner_comm, hv1]), hnorm, hnv, hvn⟩

/-- **Transitivity of $G_2$ on the unit sphere $S^6 \subset \mathrm{Im}(\mathbb{O})$**. -/
theorem exists_aut_map_unit_imaginary {n₁ n₂ : DivisionOctonionReal}
    (hn₁ : n₁ ∈ CayleyDickson.imaginary ℝ) (hnorm₁ : ‖n₁‖ = 1)
    (hn₂ : n₂ ∈ CayleyDickson.imaginary ℝ) (hnorm₂ : ‖n₂‖ = 1) :
    ∃ g : RingAut DivisionOctonionReal, g n₁ = n₂ := by
  obtain ⟨f, hfn⟩ := AlgAut.exists_map_eq_of_norm_eq
    (a := ⟨n₁, hn₁⟩) (a' := ⟨n₂, hn₂⟩) (by change ‖n₁‖ = ‖n₂‖; rw [hnorm₁, hnorm₂])
  exact ⟨f.toRingEquiv, congrArg Subtype.val hfn⟩

end FrameTransitivity

end TauCeti.DivisionOctonionReal
