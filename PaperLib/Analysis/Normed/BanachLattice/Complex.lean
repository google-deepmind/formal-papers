module

public import PaperLib.Analysis.BanachLattice.LocallySolid.Basic
public import PaperLib.Analysis.Normed.BanachLattice.ContinuousMap
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Complex Banach Lattices, Lattice Modulus, and Canonical Instances

This module introduces `ComplexBanachLattice E`, formalizing a complex Banach space `E` equipped
with a real Banach lattice part `RealPart E`, canonical embedding and real-part projection, and the
canonical complex lattice modulus
$|z| = \sup_{\theta \in \mathbb{R}} (\cos \theta \cdot \mathrm{Re}\, z +
\sin \theta \cdot \mathrm{Im}\, z)$ satisfying $\||z|\| = \|z\|$.

1. **Core structure & real/imaginary splitting**: `ComplexBanachLattice`, `ComplexBanachLattice.im`,
   `ComplexBanachLattice.imCLM`, complex scalar actions on `re` and `im`, and unique real-imaginary
   decomposition (`re_eq_and_im_eq_iff`).
2. **Complex modulus calculus**: nonnegativity (`modulus_nonneg`), bounds on real/imaginary parts
   (`abs_re_le_modulus`, `abs_im_le_modulus`), subadditivity (`modulus_add_le`), absolute complex
   homogeneity (`modulus_smul`), Lipschitz continuity (`norm_modulus_sub_modulus_le`), solid norm
   monotonicity (`norm_le_of_modulus_le`), and completeness (`completeSpace`).
3. **Canonical instances**: `ℂ` (`RealPart := ℝ`), `C₀(Ω, E)`, `C(K, E)` for compact `K`, finite
   `Pi` products `∀ i, E i`, and finite `PiLp p E` spaces (`1 ≤ p`, covering `EuclideanSpace`).

## Main declarations

- `ComplexBanachLattice`, `ComplexBanachLattice.im`, `ComplexBanachLattice.imCLM`
- `ComplexBanachLattice.modulus_nonneg`, `ComplexBanachLattice.abs_re_le_modulus`,
  `ComplexBanachLattice.abs_im_le_modulus`, `ComplexBanachLattice.modulus_ofReal`,
  `ComplexBanachLattice.modulus_add_le`, `ComplexBanachLattice.modulus_smul`,
  `ComplexBanachLattice.norm_modulus_sub_modulus_le`, `ComplexBanachLattice.norm_le_of_modulus_le`,
  `ComplexBanachLattice.completeSpace`
- `Complex.instComplexBanachLattice`, `ZeroAtInftyContinuousMap.instComplexBanachLattice`,
  `ContinuousMap.instComplexBanachLattice`, `Pi.instComplexBanachLattice`,
  `PiLp.instComplexBanachLattice`

## References

* Tobi David Olabiyi, *Multiplication Operator Semigroups on Banach lattice valued continuous
  function spaces*, arXiv:2510.03607 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal ZeroAtInfty

universe u v

/-- A complex Banach lattice structure on a complex normed space `E`: a real Banach lattice
`RealPart` embedded isometrically via `ofReal : RealPart →ₗᵢ[ℝ] E` with continuous real-part
projection `re : E →L[ℝ] RealPart`, splitting every vector as `re z + i • im z`, together with a
lattice modulus `modulus : E → RealPart` realizing `sup_{θ ∈ ℝ} (cos θ • re z + sin θ • im z)`
and satisfying `‖modulus z‖ = ‖z‖`. -/
class ComplexBanachLattice (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The underlying real Banach lattice part of `E`. -/
  RealPart : Type u
  /-- Normed additive group structure on `RealPart`. -/
  normedAddCommGroupRealPart : NormedAddCommGroup RealPart
  /-- Real normed vector space structure on `RealPart`. -/
  normedSpaceRealPart : NormedSpace ℝ RealPart
  /-- Lattice structure on `RealPart`. -/
  latticeRealPart : Lattice RealPart
  /-- Translation-monotone addition on `RealPart`. -/
  isOrderedAddMonoidRealPart : IsOrderedAddMonoid RealPart
  /-- Positive scalar monotonicity on `RealPart`. -/
  posSMulMonoRealPart : PosSMulMono ℝ RealPart
  /-- Solid norm on `RealPart`. -/
  hasSolidNormRealPart : HasSolidNorm RealPart
  /-- Completeness of `RealPart`. -/
  completeSpaceRealPart : CompleteSpace RealPart
  /-- Canonical isometric real embedding `RealPart →ₗᵢ[ℝ] E`. -/
  ofReal : RealPart →ₗᵢ[ℝ] E
  /-- Continuous real-part projection `E →L[ℝ] RealPart`. -/
  re : E →L[ℝ] RealPart
  /-- `re` is left inverse to `ofReal`. -/
  re_ofReal : ∀ x : RealPart, re (ofReal x) = x
  /-- Purely imaginary vectors have zero real part. -/
  re_I_smul_ofReal : ∀ x : RealPart, re (Complex.I • ofReal x) = 0
  /-- Unique real-imaginary decomposition of every vector in `E`. -/
  re_add_I_smul_im :
    ∀ z : E, ofReal (re z) + Complex.I • ofReal (re (-Complex.I • z)) = z
  /-- Canonical complex lattice modulus `|z|`. -/
  modulus : E → RealPart
  /-- `modulus z` is the least upper bound of `{cos θ • re z + sin θ • im z | θ : ℝ}`. -/
  isLUB_modulus : ∀ z : E,
    IsLUB (Set.range fun θ : ℝ ↦ Real.cos θ • re z + Real.sin θ • re (-Complex.I • z))
      (modulus z)
  /-- Norm compatibility `‖modulus z‖ = ‖z‖`. -/
  norm_modulus : ∀ z : E, ‖modulus z‖ = ‖z‖

namespace ComplexBanachLattice

section RealPartInstances

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [c : ComplexBanachLattice E]

@[instance_reducible]
instance instNormedAddCommGroupRealPart : NormedAddCommGroup (RealPart E) :=
  c.normedAddCommGroupRealPart

@[instance_reducible]
instance instNormedSpaceRealPart : NormedSpace ℝ (RealPart E) :=
  c.normedSpaceRealPart

@[instance_reducible]
instance instLatticeRealPart : Lattice (RealPart E) :=
  c.latticeRealPart

instance instIsOrderedAddMonoidRealPart : IsOrderedAddMonoid (RealPart E) :=
  c.isOrderedAddMonoidRealPart

instance instPosSMulMonoRealPart : PosSMulMono ℝ (RealPart E) :=
  c.posSMulMonoRealPart

instance instHasSolidNormRealPart : HasSolidNorm (RealPart E) :=
  c.hasSolidNormRealPart

instance instCompleteSpaceRealPart : CompleteSpace (RealPart E) :=
  c.completeSpaceRealPart

end RealPartInstances

section ExplicitType

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- The imaginary-part projection bundled as a continuous `ℝ`-linear map `E →L[ℝ] RealPart E`. -/
@[expose]
noncomputable def imCLM : E →L[ℝ] RealPart E :=
  re.comp ((-Complex.I) • ContinuousLinearMap.id ℝ E)

lemma imCLM_def :
    imCLM E = re.comp ((-Complex.I) • ContinuousLinearMap.id ℝ E) := rfl

/-- `RealPart E` is a locally solid topological vector lattice. -/
theorem isLocallySolid_realPart : PaperLib.IsLocallySolid (RealPart E) :=
  PaperLib.IsLocallySolid.of_hasSolidNorm (RealPart E)

/-- `RealPart E` is a topological lattice. -/
theorem topologicalLattice_realPart : TopologicalLattice (RealPart E) :=
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  PaperLib.IsLocallySolid.toTopologicalLattice

/-- `RealPart E` is an Archimedean lattice-ordered group. -/
theorem isArchimedeanLatticeGroup_realPart : IsArchimedeanLatticeGroup (RealPart E) :=
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  PaperLib.IsLocallySolid.isArchimedeanLatticeGroup

/-- The positive cone `{x : RealPart E | 0 ≤ x}` is closed in `RealPart E`. -/
theorem isClosed_nonneg_realPart : IsClosed {x : RealPart E | 0 ≤ x} :=
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  PaperLib.IsLocallySolid.isClosed_nonneg

/-- `RealPart E` has an order-closed topology. -/
theorem orderClosedTopology_realPart : OrderClosedTopology (RealPart E) :=
  let : PaperLib.IsLocallySolid (RealPart E) := isLocallySolid_realPart E
  PaperLib.IsLocallySolid.orderClosedTopology

end ExplicitType

section BasicAPI

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- The imaginary part `im z := re (-I • z)` in `RealPart E`. -/
@[expose]
def im (z : E) : RealPart E := re (-Complex.I • z)

/-- Definitional unfolding of `ComplexBanachLattice.im`. -/
lemma im_def (z : E) : im z = re (-Complex.I • z) := rfl

@[simp, grind =]
theorem imCLM_apply (z : E) : imCLM E z = im z := rfl

@[simp, grind =]
theorem im_zero : im (0 : E) = 0 := by simp [im]

@[simp, grind =]
theorem im_add (z w : E) : im (z + w) = im z + im w := by
  simp [im, smul_add]

@[simp, grind =]
theorem im_sub (z w : E) : im (z - w) = im z - im w := by
  simp [im, smul_sub]

@[simp, grind =]
theorem im_neg (z : E) : im (-z) = -im z := by
  simp [im]

@[simp, grind =]
theorem im_smul_real (r : ℝ) (z : E) : im (r • z) = r • im z := by
  have hcomm : -Complex.I • (r • z) = r • (-Complex.I • z) := by
    rw [← Complex.coe_smul, smul_comm, Complex.coe_smul]
  simp [im, hcomm]

@[simp, grind =]
theorem im_ofReal (x : RealPart E) : im (ofReal x : E) = 0 := by
  simp only [im, neg_smul, map_neg]
  rw [re_I_smul_ofReal, neg_zero]

@[simp, grind =]
theorem re_ofReal' (x : RealPart E) : re (ofReal x : E) = x :=
  re_ofReal x

theorem ofReal_injective : Function.Injective (ofReal : RealPart E → E) :=
  (ofReal : RealPart E →ₗᵢ[ℝ] E).injective

@[simp]
theorem ofReal_re_add_I_smul_im (z : E) :
    (ofReal (re z) : E) + Complex.I • ofReal (im z) = z :=
  re_add_I_smul_im z

@[simp, grind =]
theorem re_I_smul (z : E) : re (Complex.I • z) = -im z := by
  have h : Complex.I • z = -(-Complex.I • z) := by rw [neg_smul, neg_neg]
  rw [h, map_neg, im_def]

@[simp, grind =]
theorem im_I_smul (z : E) : im (Complex.I • z) = re z := by
  simp [im, smul_smul]

theorem re_smul_complex (c : ℂ) (z : E) :
    re (c • z) = c.re • re z - c.im • im z := by
  have hc : c • z = c.re • z + c.im • (Complex.I • z) := by
    calc c • z = (↑c.re + c.im * Complex.I) • z := by rw [Complex.re_add_im]
      _ = (↑c.re : ℂ) • z + (↑c.im * Complex.I) • z := add_smul _ _ _
      _ = c.re • z + c.im • (Complex.I • z) := by
        rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [hc, map_add, map_smul, map_smul, re_I_smul, smul_neg, sub_eq_add_neg]

theorem im_smul_complex (c : ℂ) (z : E) :
    im (c • z) = c.re • im z + c.im • re z := by
  have hc : c • z = c.re • z + c.im • (Complex.I • z) := by
    calc c • z = (↑c.re + c.im * Complex.I) • z := by rw [Complex.re_add_im]
      _ = (↑c.re : ℂ) • z + (↑c.im * Complex.I) • z := add_smul _ _ _
      _ = c.re • z + c.im • (Complex.I • z) := by
        rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [hc, im_add, im_smul_real, im_smul_real, im_I_smul]

/-- Two vectors in `E` coincide if and only if their real and imaginary parts agree. -/
theorem re_eq_and_im_eq_iff {z w : E} : z = w ↔ re z = re w ∧ im z = im w := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hi⟩ ↦ ?_⟩
  rw [← ofReal_re_add_I_smul_im z, ← ofReal_re_add_I_smul_im w, hr, hi]

theorem re_ofReal_add_I_smul_ofReal (x y : RealPart E) :
    re (ofReal x + Complex.I • ofReal y : E) = x := by
  rw [map_add, re_ofReal', re_I_smul_ofReal, add_zero]

theorem im_ofReal_add_I_smul_ofReal (x y : RealPart E) :
    im (ofReal x + Complex.I • ofReal y : E) = y := by
  rw [im_add, im_ofReal, im_I_smul, re_ofReal', zero_add]

/-! ### Modulus Calculus -/

/-- Every linear combination `cos θ • re z + sin θ • im z` is bounded above by `modulus z`. -/
theorem cos_smul_re_add_sin_smul_im_le_modulus (z : E) (θ : ℝ) :
    Real.cos θ • re z + Real.sin θ • im z ≤ modulus z :=
  (isLUB_modulus z).1 ⟨θ, rfl⟩

/-- `modulus z ≤ b` iff `cos θ • re z + sin θ • im z ≤ b` for all `θ : ℝ`. -/
theorem modulus_le_iff {z : E} {b : RealPart E} :
    modulus z ≤ b ↔ ∀ θ : ℝ, Real.cos θ • re z + Real.sin θ • im z ≤ b :=
  ⟨fun h θ ↦ (cos_smul_re_add_sin_smul_im_le_modulus z θ).trans h,
   fun h ↦ (isLUB_modulus z).2 (Set.forall_mem_range.mpr h)⟩

theorem re_le_modulus (z : E) : re z ≤ modulus z := by
  simpa using cos_smul_re_add_sin_smul_im_le_modulus z 0

theorem neg_re_le_modulus (z : E) : -re z ≤ modulus z := by
  simpa using cos_smul_re_add_sin_smul_im_le_modulus z Real.pi

/-- The lattice modulus dominates `|re z|`. -/
theorem abs_re_le_modulus (z : E) : |re z| ≤ modulus z :=
  sup_le (re_le_modulus z) (neg_re_le_modulus z)

theorem im_le_modulus (z : E) : im z ≤ modulus z := by
  simpa using cos_smul_re_add_sin_smul_im_le_modulus z (Real.pi / 2)

theorem neg_im_le_modulus (z : E) : -im z ≤ modulus z := by
  simpa using cos_smul_re_add_sin_smul_im_le_modulus z (-(Real.pi / 2))

/-- The lattice modulus dominates `|im z|`. -/
theorem abs_im_le_modulus (z : E) : |im z| ≤ modulus z :=
  sup_le (im_le_modulus z) (neg_im_le_modulus z)

/-- The complex lattice modulus is always nonnegative. -/
theorem modulus_nonneg (z : E) : 0 ≤ modulus z :=
  (abs_nonneg (re z)).trans (abs_re_le_modulus z)

/-- Upper bound `modulus z ≤ |re z| + |im z|`. -/
theorem modulus_le_abs_re_add_abs_im (z : E) : modulus z ≤ |re z| + |im z| := by
  refine modulus_le_iff.mpr fun θ ↦ ?_
  have h1 : Real.cos θ • re z ≤ |re z| := by
    calc Real.cos θ • re z ≤ |Real.cos θ • re z| := le_abs_self _
      _ = |Real.cos θ| • |re z| := VectorLattice.abs_smul _ _
      _ ≤ (1 : ℝ) • |re z| :=
        smul_le_smul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _)
      _ = |re z| := one_smul _ _
  have h2 : Real.sin θ • im z ≤ |im z| := by
    calc Real.sin θ • im z ≤ |Real.sin θ • im z| := le_abs_self _
      _ = |Real.sin θ| • |im z| := VectorLattice.abs_smul _ _
      _ ≤ (1 : ℝ) • |im z| :=
        smul_le_smul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = |im z| := one_smul _ _
  exact add_le_add h1 h2

/-- On the real part, `modulus (ofReal x) = |x|`. -/
@[simp, grind =]
theorem modulus_ofReal (x : RealPart E) : modulus (ofReal x : E) = |x| := by
  refine le_antisymm ?_ (by simpa [re_ofReal'] using abs_re_le_modulus (ofReal x : E))
  simpa [re_ofReal', im_ofReal] using modulus_le_abs_re_add_abs_im (ofReal x : E)

@[simp, grind =]
theorem modulus_zero : modulus (0 : E) = 0 := by
  have h : (0 : E) = ofReal 0 := (map_zero _).symm
  rw [h, modulus_ofReal, abs_zero]

@[simp, grind =]
theorem modulus_eq_zero_iff {z : E} : modulus z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ modulus_zero⟩
  have hn : ‖z‖ = 0 := by rw [← norm_modulus z, h, norm_zero]
  exact norm_eq_zero.mp hn

/-- Negation invariance `modulus (-z) = modulus z`. -/
@[simp, grind =]
theorem modulus_neg (z : E) : modulus (-z) = modulus z := by
  refine le_antisymm ?_ ?_
  · refine modulus_le_iff.mpr fun θ ↦ ?_
    simpa [map_neg, im_neg, Real.cos_add_pi, Real.sin_add_pi, neg_smul] using
      cos_smul_re_add_sin_smul_im_le_modulus z (θ + Real.pi)
  · refine modulus_le_iff.mpr fun θ ↦ ?_
    simpa [map_neg, im_neg, Real.cos_add_pi, Real.sin_add_pi, neg_smul] using
      cos_smul_re_add_sin_smul_im_le_modulus (-z) (θ + Real.pi)

/-- Triangle inequality for the complex lattice modulus. -/
theorem modulus_add_le (z w : E) : modulus (z + w) ≤ modulus z + modulus w := by
  refine modulus_le_iff.mpr fun θ ↦ ?_
  rw [map_add, im_add, smul_add, smul_add, add_add_add_comm]
  exact add_le_add (cos_smul_re_add_sin_smul_im_le_modulus z θ)
    (cos_smul_re_add_sin_smul_im_le_modulus w θ)

/-- Complex absolute homogeneity `modulus (c • z) = ‖c‖ • modulus z`. -/
theorem modulus_smul (c : ℂ) (z : E) : modulus (c • z) = ‖c‖ • modulus z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hre : c.re = ‖c‖ * Real.cos (Complex.arg c) := (Complex.norm_mul_cos_arg c).symm
    have him : c.im = ‖c‖ * Real.sin (Complex.arg c) := (Complex.norm_mul_sin_arg c).symm
    have hid : ∀ θ : ℝ,
        Real.cos θ • re (c • z) + Real.sin θ • im (c • z) =
          ‖c‖ • (Real.cos (θ - Complex.arg c) • re z +
            Real.sin (θ - Complex.arg c) • im z) := fun θ ↦ by
      rw [re_smul_complex, im_smul_complex, hre, him, Real.cos_sub, Real.sin_sub]
      simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
      rw [show Real.cos θ * (‖c‖ * Real.cos c.arg) = ‖c‖ * (Real.cos θ * Real.cos c.arg) by ring,
        show Real.cos θ * (‖c‖ * Real.sin c.arg) = ‖c‖ * (Real.cos θ * Real.sin c.arg) by ring,
        show Real.sin θ * (‖c‖ * Real.cos c.arg) = ‖c‖ * (Real.sin θ * Real.cos c.arg) by ring,
        show Real.sin θ * (‖c‖ * Real.sin c.arg) = ‖c‖ * (Real.sin θ * Real.sin c.arg) by ring]
      abel
    refine le_antisymm ?_ ?_
    · refine modulus_le_iff.mpr fun θ ↦ ?_
      rw [hid θ]
      exact smul_le_smul_of_nonneg_left
        (cos_smul_re_add_sin_smul_im_le_modulus z (θ - Complex.arg c)) hc_pos.le
    · have hle : modulus z ≤ ‖c‖⁻¹ • modulus (c • z) := by
        refine modulus_le_iff.mpr fun θ ↦ ?_
        have hθ := hid (θ + Complex.arg c)
        rw [add_sub_cancel_right] at hθ
        have hbound : ‖c‖ • (Real.cos θ • re z + Real.sin θ • im z) ≤ modulus (c • z) := by
          rw [← hθ]
          exact cos_smul_re_add_sin_smul_im_le_modulus (c • z) (θ + Complex.arg c)
        have hscaled := smul_le_smul_of_nonneg_left hbound (inv_nonneg.mpr hc_pos.le)
        rwa [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hscaled
      have hmul := smul_le_smul_of_nonneg_left hle hc_pos.le
      rwa [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] at hmul

/-- Reverse triangle inequality `|modulus z - modulus w| ≤ modulus (z - w)`. -/
theorem abs_modulus_sub_modulus_le (z w : E) : |modulus z - modulus w| ≤ modulus (z - w) := by
  refine abs_le'.mpr ⟨?_, ?_⟩
  · have h : modulus z ≤ modulus w + modulus (z - w) := by
      simpa using modulus_add_le w (z - w)
    exact sub_le_iff_le_add'.mpr h
  · have h : modulus w ≤ modulus z + modulus (w - z) := by
      simpa using modulus_add_le z (w - z)
    rw [← modulus_neg (w - z), neg_sub] at h
    rw [neg_sub]
    exact sub_le_iff_le_add'.mpr h

/-- The modulus is 1-Lipschitz: `‖modulus z - modulus w‖ ≤ ‖z - w‖`. -/
theorem norm_modulus_sub_modulus_le (z w : E) : ‖modulus z - modulus w‖ ≤ ‖z - w‖ := by
  have h1 : ‖modulus z - modulus w‖ ≤ ‖modulus (z - w)‖ :=
    HasSolidNorm.solid
      ((abs_modulus_sub_modulus_le z w).trans_eq (abs_of_nonneg (modulus_nonneg _)).symm)
  simpa only [norm_modulus] using h1

/-- The complex lattice modulus `modulus : E → RealPart E` is continuous (1-Lipschitz). -/
theorem continuous_modulus : Continuous (modulus : E → RealPart E) :=
  continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {w} hw ↦ by
      rw [dist_eq_norm] at hw ⊢
      exact (norm_modulus_sub_modulus_le w z).trans_lt hw⟩

/-- Solid norm monotonicity: `modulus w ≤ modulus z → ‖w‖ ≤ ‖z‖`. -/
theorem norm_le_of_modulus_le {w z : E} (h : modulus w ≤ modulus z) : ‖w‖ ≤ ‖z‖ := by
  rw [← norm_modulus w, ← norm_modulus z]
  exact norm_le_norm_of_nonneg_of_le (modulus_nonneg w) h

/-- The real-part projection `re` is contractive (`‖re z‖ ≤ ‖z‖`). -/
theorem norm_re_le (z : E) : ‖re z‖ ≤ ‖z‖ := by
  rw [← norm_modulus z]
  have h : ‖|re z|‖ ≤ ‖modulus z‖ :=
    norm_le_norm_of_nonneg_of_le (abs_nonneg _) (abs_re_le_modulus z)
  rwa [norm_abs_eq_norm] at h

/-- The imaginary-part projection `im` is contractive (`‖im z‖ ≤ ‖z‖`). -/
theorem norm_im_le (z : E) : ‖im z‖ ≤ ‖z‖ := by
  rw [← norm_modulus z]
  have h : ‖|im z|‖ ≤ ‖modulus z‖ :=
    norm_le_norm_of_nonneg_of_le (abs_nonneg _) (abs_im_le_modulus z)
  rwa [norm_abs_eq_norm] at h

end BasicAPI

/-- Every complex Banach lattice is norm-complete (inherited from `CompleteSpace (RealPart E)`). -/
theorem completeSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ComplexBanachLattice E] : CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hre_c : CauchySeq fun n ↦ re (u n) := re.lipschitzWith.cauchySeq_comp hu
  have him_c : CauchySeq fun n ↦ im (u n) := (imCLM E).lipschitzWith.cauchySeq_comp hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hre_c
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete him_c
  refine ⟨ofReal x + Complex.I • ofReal y, ?_⟩
  have hx' : Tendsto (fun n ↦ (ofReal (re (u n)) : E)) atTop (𝓝 (ofReal x)) :=
    ofReal.continuous.continuousAt.tendsto.comp hx
  have hy' : Tendsto (fun n ↦ Complex.I • (ofReal (im (u n)) : E)) atTop
      (𝓝 (Complex.I • ofReal y)) :=
    ((ofReal.continuous.continuousAt.tendsto.comp hy).const_smul Complex.I)
  have hsum := hx'.add hy'
  simpa only [ofReal_re_add_I_smul_im] using hsum

end ComplexBanachLattice

/-! ### Canonical Instances -/

section Instances

open ComplexBanachLattice

/-- `ℂ` is a complex Banach lattice with `RealPart := ℝ` and `modulus z := ‖z‖`. -/
noncomputable instance Complex.instComplexBanachLattice : ComplexBanachLattice ℂ where
  RealPart := ℝ
  normedAddCommGroupRealPart := inferInstance
  normedSpaceRealPart := inferInstance
  latticeRealPart := inferInstance
  isOrderedAddMonoidRealPart := inferInstance
  posSMulMonoRealPart := inferInstance
  hasSolidNormRealPart := inferInstance
  completeSpaceRealPart := inferInstance
  ofReal :=
    { toFun := Complex.ofReal
      map_add' := Complex.ofReal_add
      map_smul' := fun r x ↦ by simp [Complex.real_smul]
      norm_map' := Complex.norm_real }
  re := Complex.reCLM
  re_ofReal x := Complex.ofReal_re x
  re_I_smul_ofReal x := by simp
  re_add_I_smul_im z := by apply Complex.ext <;> simp
  modulus z := ‖z‖
  isLUB_modulus z := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨θ, rfl⟩
      simp only [Complex.reCLM_apply, smul_eq_mul, neg_mul, Complex.neg_re,
        Complex.I_mul_re, neg_neg]
      rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
      have heq : Real.cos θ * (‖z‖ * Real.cos z.arg) + Real.sin θ * (‖z‖ * Real.sin z.arg) =
          ‖z‖ * Real.cos (θ - z.arg) := by
        rw [Real.cos_sub]; ring
      rw [heq]
      exact mul_le_of_le_one_right (norm_nonneg z) (Real.cos_le_one _)
    · intro b hb
      have hmem := hb ⟨Complex.arg z, rfl⟩
      simp only [Complex.reCLM_apply, smul_eq_mul, neg_mul, Complex.neg_re,
        Complex.I_mul_re, neg_neg] at hmem
      rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z] at hmem
      have heq : Real.cos z.arg * (‖z‖ * Real.cos z.arg) +
          Real.sin z.arg * (‖z‖ * Real.sin z.arg) = ‖z‖ := by
        have hsc : Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        calc Real.cos z.arg * (‖z‖ * Real.cos z.arg) + Real.sin z.arg * (‖z‖ * Real.sin z.arg)
            = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by ring
          _ = ‖z‖ := by rw [hsc, mul_one]
      exact heq ▸ hmem
  norm_modulus z := norm_norm z

namespace ZeroAtInftyContinuousMap

/-- `C₀(Ω, E)` is a complex Banach lattice whenever `E` is. -/
noncomputable instance instComplexBanachLattice {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E] :
    ComplexBanachLattice C₀(Ω, E) :=
  let : TopologicalLattice (RealPart E) := topologicalLattice_realPart E
  let reCLM : C₀(Ω, E) →L[ℝ] C₀(Ω, RealPart E) :=
    let L : C₀(Ω, E) →ₗ[ℝ] C₀(Ω, RealPart E) :=
      { toFun s :=
          { toFun x := re (s x)
            continuous_toFun := re.continuous.comp (map_continuous s)
            zero_at_infty' :=
              (re.continuous.tendsto' 0 0 (map_zero _)).comp (zero_at_infty s) }
        map_add' _ _ := by ext x; exact map_add re _ _
        map_smul' _ _ := by ext x; simp }
    L.mkContinuous 1 fun s ↦ (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ by
      rw [one_mul]
      exact (norm_re_le (s x)).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm s x)
  { RealPart := C₀(Ω, RealPart E)
    normedAddCommGroupRealPart := inferInstance
    normedSpaceRealPart := inferInstance
    latticeRealPart := inferInstance
    isOrderedAddMonoidRealPart := inferInstance
    posSMulMonoRealPart := inferInstance
    hasSolidNormRealPart := inferInstance
    completeSpaceRealPart := inferInstance
    ofReal :=
      { toFun := fun f ↦
          { toFun := fun x ↦ ofReal (f x)
            continuous_toFun := ofReal.continuous.comp (map_continuous f)
            zero_at_infty' :=
              (ofReal.continuous.tendsto' 0 0 (map_zero _)).comp (zero_at_infty f) }
        map_add' := fun f g ↦ by ext x; exact map_add ofReal (f x) (g x)
        map_smul' := fun r f ↦ by ext x; exact map_smul ofReal r (f x)
        norm_map' := fun f ↦ by
          simp only [ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
          congr 1 with x
          exact ofReal.norm_map (f x) }
    re := reCLM
    re_ofReal := fun f ↦ by ext x; exact re_ofReal (f x)
    re_I_smul_ofReal := fun f ↦ by ext x; exact re_I_smul_ofReal (f x)
    re_add_I_smul_im := fun s ↦ by
      ext x
      exact re_add_I_smul_im (s x)
    modulus := fun s ↦
      { toFun := fun x ↦ ComplexBanachLattice.modulus (s x)
        continuous_toFun := continuous_modulus.comp (map_continuous s)
        zero_at_infty' := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : (fun x ↦ ‖ComplexBanachLattice.modulus (s x)‖) = fun x ↦ ‖s x‖ :=
            funext fun x ↦ norm_modulus (s x)
          rw [hnorm, ← tendsto_zero_iff_norm_tendsto_zero]
          exact zero_at_infty s }
    isLUB_modulus := fun s ↦ by
      refine ⟨?_, fun b hb x ↦ ?_⟩
      · rintro _ ⟨θ, rfl⟩ x
        exact cos_smul_re_add_sin_smul_im_le_modulus (s x) θ
      · refine (isLUB_modulus (s x)).2 ?_
        rintro _ ⟨θ, rfl⟩
        exact ZeroAtInftyContinuousMap.le_def.mp (hb ⟨θ, rfl⟩) x
    norm_modulus := fun s ↦ by
      simp only [ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
      congr 1 with x
      exact norm_modulus (s x) }

@[simp, grind =]
theorem complex_ofReal_apply {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (f : C₀(Ω, RealPart E)) (x : Ω) :
    (ofReal f : C₀(Ω, E)) x = ofReal (f x) := rfl

@[simp, grind =]
theorem complex_re_apply {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (s : C₀(Ω, E)) (x : Ω) :
    DFunLike.coe (F := C₀(Ω, RealPart E)) (re s) x = re (s x) := rfl

@[simp, grind =]
theorem complex_im_apply {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (s : C₀(Ω, E)) (x : Ω) :
    DFunLike.coe (F := C₀(Ω, RealPart E)) (im s) x = im (s x) := rfl

@[simp, grind =]
theorem complex_modulus_apply {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (s : C₀(Ω, E)) (x : Ω) :
    DFunLike.coe (F := C₀(Ω, RealPart E)) (modulus s) x = modulus (s x) := rfl

end ZeroAtInftyContinuousMap

namespace ContinuousMap

/-- `C(K, E)` over a compact space `K` is a complex Banach lattice whenever `E` is. -/
noncomputable instance instComplexBanachLattice {K : Type v} {E : Type u} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E] :
    ComplexBanachLattice C(K, E) :=
  let : TopologicalLattice (RealPart E) := topologicalLattice_realPart E
  let reCLM : C(K, E) →L[ℝ] C(K, RealPart E) :=
    let L : C(K, E) →ₗ[ℝ] C(K, RealPart E) :=
      { toFun s := ⟨fun x ↦ re (s x), re.continuous.comp s.continuous⟩
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    L.mkContinuous 1 fun s ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      rw [one_mul]
      exact (norm_re_le (s x)).trans (s.norm_coe_le_norm x)
  { RealPart := C(K, RealPart E)
    normedAddCommGroupRealPart := inferInstance
    normedSpaceRealPart := inferInstance
    latticeRealPart := inferInstance
    isOrderedAddMonoidRealPart := inferInstance
    posSMulMonoRealPart :=
      { smul_le_smul_of_nonneg_left := fun _ hc _ _ hfg x ↦
          smul_le_smul_of_nonneg_left (hfg x) hc }
    hasSolidNormRealPart := inferInstance
    completeSpaceRealPart := inferInstance
    ofReal :=
      { toFun := fun f ↦ ⟨fun x ↦ ofReal (f x), ofReal.continuous.comp f.continuous⟩
        map_add' := fun f g ↦ by ext x; exact map_add ofReal (f x) (g x)
        map_smul' := fun r f ↦ by ext x; exact map_smul ofReal r (f x)
        norm_map' := fun f ↦ le_antisymm
          ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
            change ‖(ofReal (f x) : E)‖ ≤ ‖f‖
            rw [(ofReal : RealPart E →ₗᵢ[ℝ] E).norm_map]
            exact f.norm_coe_le_norm x)
          ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
            let g : C(K, E) := ⟨fun y ↦ ofReal (f y), ofReal.continuous.comp f.continuous⟩
            change ‖f x‖ ≤ ‖g‖
            rw [← (ofReal : RealPart E →ₗᵢ[ℝ] E).norm_map (f x)]
            exact g.norm_coe_le_norm x) }
    re := reCLM
    re_ofReal := fun f ↦ by ext x; exact re_ofReal (f x)
    re_I_smul_ofReal := fun f ↦ by ext x; exact re_I_smul_ofReal (f x)
    re_add_I_smul_im := fun s ↦ by ext x; exact re_add_I_smul_im (s x)
    modulus := fun s ↦
      ⟨fun x ↦ ComplexBanachLattice.modulus (s x), continuous_modulus.comp s.continuous⟩
    isLUB_modulus := fun s ↦ by
      refine ⟨?_, fun b hb x ↦ ?_⟩
      · rintro _ ⟨θ, rfl⟩ x
        exact cos_smul_re_add_sin_smul_im_le_modulus (s x) θ
      · refine (isLUB_modulus (s x)).2 ?_
        rintro _ ⟨θ, rfl⟩
        exact ContinuousMap.le_def.mp (hb ⟨θ, rfl⟩) x
    norm_modulus := fun s ↦ le_antisymm
      ((ContinuousMap.norm_le _ (norm_nonneg s)).mpr fun x ↦ by
        change ‖ComplexBanachLattice.modulus (s x)‖ ≤ ‖s‖
        rw [ComplexBanachLattice.norm_modulus]
        exact s.norm_coe_le_norm x)
      ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
        let ms : C(K, RealPart E) :=
          ⟨fun y ↦ ComplexBanachLattice.modulus (s y), continuous_modulus.comp s.continuous⟩
        change ‖s x‖ ≤ ‖ms‖
        rw [← ComplexBanachLattice.norm_modulus (s x)]
        exact ms.norm_coe_le_norm x) }

@[simp, grind =]
theorem complex_ofReal_apply {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (f : C(K, RealPart E)) (x : K) : (ofReal f : C(K, E)) x = ofReal (f x) := rfl

@[simp, grind =]
theorem complex_re_apply {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (s : C(K, E)) (x : K) :
    DFunLike.coe (F := C(K, RealPart E)) (re s) x = re (s x) := rfl

@[simp, grind =]
theorem complex_im_apply {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (s : C(K, E)) (x : K) :
    DFunLike.coe (F := C(K, RealPart E)) (im s) x = im (s x) := rfl

@[simp, grind =]
theorem complex_modulus_apply {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (s : C(K, E)) (x : K) :
    DFunLike.coe (F := C(K, RealPart E)) (ComplexBanachLattice.modulus s) x =
      ComplexBanachLattice.modulus (s x) := rfl

end ContinuousMap

namespace Pi

/-- Finite dependent product `∀ i, E i` of complex Banach lattices with the supremum norm. -/
noncomputable instance instComplexBanachLattice {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, ComplexBanachLattice (E i)] : ComplexBanachLattice (∀ i, E i) :=
  let reCLM : (∀ i, E i) →L[ℝ] (∀ i, RealPart (E i)) :=
    let L : (∀ i, E i) →ₗ[ℝ] (∀ i, RealPart (E i)) :=
      { toFun z i := re (z i)
        map_add' _ _ := funext fun _ ↦ map_add _ _ _
        map_smul' r z := funext fun i ↦ map_smul re r (z i) }
    L.mkContinuous 1 fun z ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      rw [one_mul]
      exact (norm_re_le (z i)).trans (norm_le_pi_norm z i)
  { RealPart := ∀ i, RealPart (E i)
    normedAddCommGroupRealPart := inferInstance
    normedSpaceRealPart := inferInstance
    latticeRealPart := inferInstance
    isOrderedAddMonoidRealPart := inferInstance
    posSMulMonoRealPart := inferInstance
    hasSolidNormRealPart := inferInstance
    completeSpaceRealPart := inferInstance
    ofReal :=
      { toFun := fun f i ↦ ofReal (f i)
        map_add' := fun f g ↦ funext fun i ↦ map_add ofReal (f i) (g i)
        map_smul' := fun r f ↦ funext fun i ↦ map_smul ofReal r (f i)
        norm_map' := fun f ↦ le_antisymm
          ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i ↦ by
            change ‖(ofReal (f i) : E i)‖ ≤ ‖f‖
            rw [ofReal.norm_map]
            exact norm_le_pi_norm f i)
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
            rw [← ofReal.norm_map]
            exact norm_le_pi_norm (fun j ↦ (ofReal (f j) : E j)) i) }
    re := reCLM
    re_ofReal := fun f ↦ funext fun i ↦ re_ofReal (f i)
    re_I_smul_ofReal := fun f ↦ funext fun i ↦ re_I_smul_ofReal (f i)
    re_add_I_smul_im := fun z ↦ funext fun i ↦ re_add_I_smul_im (z i)
    modulus := fun z i ↦ modulus (z i)
    isLUB_modulus := fun z ↦ by
      refine ⟨?_, fun b hb i ↦ ?_⟩
      · rintro _ ⟨θ, rfl⟩ i
        exact cos_smul_re_add_sin_smul_im_le_modulus (z i) θ
      · refine (isLUB_modulus (z i)).2 ?_
        rintro _ ⟨θ, rfl⟩
        exact hb ⟨θ, rfl⟩ i
    norm_modulus := fun z ↦ le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ by
        change ‖modulus (z i)‖ ≤ ‖z‖
        rw [norm_modulus]
        exact norm_le_pi_norm z i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        rw [← norm_modulus (z i)]
        exact norm_le_pi_norm (fun j ↦ modulus (z j)) i) }

@[simp, grind =]
theorem complex_ofReal_apply {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, ComplexBanachLattice (E i)] (f : ∀ i, RealPart (E i)) (i : ι) :
    (ofReal f : ∀ j, E j) i = ofReal (f i) := rfl

@[simp, grind =]
theorem complex_re_apply {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, ComplexBanachLattice (E i)] (z : ∀ i, E i) (i : ι) :
    (re z : ∀ j, RealPart (E j)) i = re (z i) := rfl

@[simp, grind =]
theorem complex_im_apply {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, ComplexBanachLattice (E i)] (z : ∀ i, E i) (i : ι) :
    (im z : ∀ j, RealPart (E j)) i = im (z i) := rfl

@[simp, grind =]
theorem complex_modulus_apply {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, ComplexBanachLattice (E i)] (z : ∀ i, E i) (i : ι) :
    (modulus z : ∀ j, RealPart (E j)) i = modulus (z i) := rfl

end Pi

namespace PiLp

/-- Finite `Lᵖ` product `PiLp p E` (`1 ≤ p`, including `EuclideanSpace ℂ ι`) of complex Banach
lattices. -/
noncomputable instance instComplexBanachLattice {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type v}
    {E : ι → Type u} [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, ComplexBanachLattice (E i)] : ComplexBanachLattice (PiLp p E) :=
  let reCLM : PiLp p E →L[ℝ] PiLp p (fun i ↦ RealPart (E i)) :=
    let L : PiLp p E →ₗ[ℝ] PiLp p (fun i ↦ RealPart (E i)) :=
      { toFun z := WithLp.toLp p fun i ↦ re (z i)
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    L.mkContinuous 1 fun z ↦ by
      rw [one_mul]
      exact PiLp.norm_mono fun i ↦ norm_re_le (z i)
  { RealPart := PiLp p (fun i ↦ RealPart (E i))
    normedAddCommGroupRealPart := inferInstance
    normedSpaceRealPart := inferInstance
    latticeRealPart := inferInstance
    isOrderedAddMonoidRealPart := inferInstance
    posSMulMonoRealPart := inferInstance
    hasSolidNormRealPart := inferInstance
    completeSpaceRealPart := inferInstance
    ofReal :=
      { toFun := fun f ↦ WithLp.toLp p fun i ↦ ofReal (f i)
        map_add' := fun f g ↦ by ext i; exact map_add ofReal (f i) (g i)
        map_smul' := fun r f ↦ by ext i; exact map_smul ofReal r (f i)
        norm_map' := fun f ↦ le_antisymm
          (PiLp.norm_mono fun i ↦ (ofReal.norm_map (f i)).le)
          (PiLp.norm_mono fun i ↦ (ofReal.norm_map (f i)).symm.le) }
    re := reCLM
    re_ofReal := fun f ↦ by ext i; exact re_ofReal (f i)
    re_I_smul_ofReal := fun f ↦ by ext i; exact re_I_smul_ofReal (f i)
    re_add_I_smul_im := fun z ↦ by ext i; exact re_add_I_smul_im (z i)
    modulus := fun z ↦ WithLp.toLp p fun i ↦ modulus (z i)
    isLUB_modulus := fun z ↦ by
      refine ⟨?_, fun b hb i ↦ ?_⟩
      · rintro _ ⟨θ, rfl⟩ i
        exact cos_smul_re_add_sin_smul_im_le_modulus (z i) θ
      · refine (isLUB_modulus (z i)).2 ?_
        rintro _ ⟨θ, rfl⟩
        exact hb ⟨θ, rfl⟩ i
    norm_modulus := fun z ↦ le_antisymm
      (PiLp.norm_mono fun i ↦ (norm_modulus (z i)).le)
      (PiLp.norm_mono fun i ↦ (norm_modulus (z i)).symm.le) }

@[simp, grind =]
theorem complex_ofReal_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, ComplexBanachLattice (E i)]
    (f : PiLp p (fun i ↦ RealPart (E i))) (i : ι) :
    (ofReal f : PiLp p E) i = ofReal (f i) := rfl

@[simp, grind =]
theorem complex_re_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, ComplexBanachLattice (E i)]
    (z : PiLp p E) (i : ι) :
    WithLp.ofLp (re z : PiLp p (fun j ↦ RealPart (E j))) i = re (z i) := rfl

@[simp, grind =]
theorem complex_im_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, ComplexBanachLattice (E i)]
    (z : PiLp p E) (i : ι) :
    WithLp.ofLp (im z : PiLp p (fun j ↦ RealPart (E j))) i = im (z i) := rfl

@[simp, grind =]
theorem complex_modulus_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type v} {E : ι → Type u} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, ComplexBanachLattice (E i)]
    (z : PiLp p E) (i : ι) :
    WithLp.ofLp (modulus z : PiLp p (fun j ↦ RealPart (E j))) i = modulus (z i) := rfl

end PiLp

end Instances
