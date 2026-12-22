module

public import PaperLib.NumberTheory.EpsteinZeta.Basic
public import PaperLib.NumberTheory.EpsteinZeta.RadialEnergy
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Countable
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Epstein Zeta Functions, Theta–Mellin Representation, and Planar Moment Bounds

This module develops the Epstein zeta function `ZLattice.epsteinZeta`, the lattice theta function
`ZLattice.latticeTheta`, their Mellin transform pairing, universal and planar moment-ratio
inequalities, the scale-invariant Epstein Lennard–Jones ratio, and Bétermin's spectral function:

1. **Lattice theta function** (`ZLattice.latticeTheta`): the Gaussian lattice sum
   `∑' q : L, Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * t)` on the positive imaginary ray `t > 0`,
   together with splitting off the origin (`latticeTheta_eq_one_add_latticeEnergy`), agreement with
   the real part of `TauCeti`'s `ZLattice.thetaSeries` at `i * t`
   (`latticeTheta_eq_re_thetaSeries`), isometric invariance (`IsIsometric.latticeTheta_eq`), strict
   positivity beyond `1` (`latticeTheta_gt_one`), and continuity on `(0, ∞)`
   (`continuousOn_latticeTheta`).
2. **Epstein zeta function** (`ZLattice.epsteinZeta`): the inverse-power lattice energy
   `latticeEnergy (fun r ↦ r ^ (-s)) L`, together with scaling laws (`epsteinZeta_smul`,
   `epsteinZeta_smul_of_pos`), isometric invariance (`IsIsometric.epsteinZeta_eq`), summability for
   `finrank ℝ E < s` (`summable_epsteinZeta`), positivity in positive dimension (`epsteinZeta_pos`),
   and strict scaling monotonicity (`strictAntiOn_epsteinZeta_smul`).
3. **Theta–Mellin representation** (`ZLattice.epsteinZeta_eq_mellin_theta`): for `finrank ℝ E < s`,
   `π ^ (-s / 2) * Γ(s / 2) * epsteinZeta L s` equals
   `∫ t in Set.Ioi 0, t ^ (s / 2 - 1) * (latticeTheta L t - 1)`.
4. **Universal and planar moment-ratio bounds**: universal `ℓᵖ` moment inequality
   `epsteinZeta L β ≤ epsteinZeta L s ^ (β / s)` for `finrank ℝ E < s ≤ β`
   (`ZLattice.epsteinZeta_rpow_le`), cusp lower bound on `planarParamLattice`
   (`ZLattice.two_mul_rpow_le_epsteinZeta_planarParamLattice`,
   `ZLattice.tendsto_epsteinZeta_planarParamLattice_atTop`), and uniform two-sided moment-ratio
   sandwich across all planar unit-covolume lattices (`ZLattice.exists_epsteinZeta_ratio_bounds`,
   `ZLattice.exists_epsteinZeta_ratio_bounds_of_finrank_eq_two`).
5. **Epstein Lennard–Jones ratio and Bétermin's spectral function** (`ZLattice.epsteinLJRatio`,
   `ZLattice.beterminH`): scale- and isometry-invariant Lennard–Jones ratio, Gamma recurrence form
   `beterminH_eq_gamma_add_one`, exact evaluations at `{3, 4, 5, 6, 7}`, and the six strict
   comparisons `H(α) < H(β)`.

## Main declarations

* `ZLattice.latticeTheta`: lattice theta function `∑' q : L, exp (-π ‖q‖² t)`.
* `ZLattice.epsteinZeta`: Epstein zeta function `∑' q ∈ L \ {0}, ‖q‖ ^ (-s)`.
* `ZLattice.epsteinZeta_eq_mellin_theta`: Theta–Mellin integral representation.
* `ZLattice.epsteinZeta_rpow_le`, `ZLattice.two_mul_rpow_le_epsteinZeta_planarParamLattice`,
  `ZLattice.exists_epsteinZeta_ratio_bounds`: universal and uniform planar moment-ratio bounds.
* `ZLattice.epsteinLJRatio`, `ZLattice.beterminH`: Epstein Lennard–Jones ratio and Bétermin's
  spectral function.

## References

* Laurent Bétermin, Manuel Friedrich, Ulisse Stefanelli, *Lattice ground states for
  Embedded-Atom Models in 2D and 3D*, arXiv:2101.05602 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Module Submodule Topology
open scoped Nat Pointwise Real

namespace ZLattice

open PaperLib.ZLattice

/-! ### Lattice theta function -/

section LatticeTheta

/-- The lattice theta function `Θ_L(i t) = ∑_{q ∈ L} exp (-π ‖q‖² t)` along the positive
imaginary ray `t > 0`. -/
noncomputable def latticeTheta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (t : ℝ) : ℝ :=
  ∑' q : L, Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * t)

/-- Definitional expansion of `ZLattice.latticeTheta`. -/
theorem latticeTheta_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (t : ℝ) :
    latticeTheta L t = ∑' q : L, Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * t) := rfl

/-- `ZLattice.latticeTheta` is always nonnegative. -/
theorem latticeTheta_nonneg {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (t : ℝ) :
    0 ≤ latticeTheta L t := tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The theta function of the trivial submodule `{0}` equals `1`. -/
@[simp]
theorem latticeTheta_bot {E : Type*} [NormedAddCommGroup E] (t : ℝ) :
    latticeTheta (⊥ : Submodule ℤ E) t = 1 := by
  let e : Unit ≃ (⊥ : Submodule ℤ E) :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  have h0 : (e () : E) = 0 := rfl
  rw [latticeTheta_def, ← e.tsum_eq]; simp [h0]

/-- Isometric lattices have equal theta functions at every parameter `t`. -/
theorem IsIsometric.latticeTheta_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) (t : ℝ) : latticeTheta L t = latticeTheta M t := by
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  let σ : L ≃ M :=
    ⟨fun q ↦ ⟨e q.val, (he q.val).mpr q.property⟩, fun p ↦ ⟨e.symm p.val, (he (e.symm p.val)).mp
        (by simp)⟩,
      fun q ↦ by ext; simp, fun p ↦ by ext; simp⟩
  rw [latticeTheta_def, latticeTheta_def, ← σ.tsum_eq]
  exact tsum_congr fun q ↦ by simp [σ, e.norm_map]

/-- For `t > 0`, `TauCeti`'s `ZLattice.thetaSeries` evaluated at `i * t` equals
`(latticeTheta L t : ℂ)`. -/
theorem thetaSeries_ofComplex_I_mul {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    {t : ℝ} (ht : 0 < t) :
    thetaSeries L (UpperHalfPlane.ofComplex (Complex.I * t)) = (latticeTheta L t : ℂ) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  rw [thetaSeries_apply, latticeTheta_def, Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ ?_
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, Complex.ofReal_exp, UpperHalfPlane.coe_mk]
  congr 1
  calc
    (Real.pi : ℂ) * Complex.I * ((‖(q : E)‖ ^ 2 : ℝ) : ℂ) * (Complex.I * (t : ℂ))
        = (Real.pi : ℂ) * (Complex.I * Complex.I) * ((‖(q : E)‖ : ℂ) ^ 2) * (t : ℂ) := by
          rw [Complex.ofReal_pow]; ring
    _ = ((-Real.pi * ‖(q : E)‖ ^ 2 * t : ℝ) : ℂ) := by
        rw [Complex.I_mul_I]; simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
        ring

/-- For `t > 0`, `latticeTheta L t` coincides with the real part of `TauCeti`'s
`ZLattice.thetaSeries` at `UpperHalfPlane.ofComplex (Complex.I * t)`. -/
theorem latticeTheta_eq_re_thetaSeries {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta L t = (thetaSeries L (UpperHalfPlane.ofComplex (Complex.I * t))).re := by
  rw [thetaSeries_ofComplex_I_mul L ht, Complex.ofReal_re]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `t > 0` and a discrete `ℤ`-submodule `L` of a finite-dimensional real normed space, the
theta series `q ↦ exp (-π ‖q‖² t)` is summable over `L`. -/
theorem summable_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L] {t : ℝ} (ht : 0 < t) :
    Summable fun q : L ↦ Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * t) := by
  refine (summable_exp_neg_mul_norm_add_sq L (c := Real.pi * t)
    (mul_pos Real.pi_pos ht) 0).congr fun q ↦ ?_
  rw [zero_add]; congr 1; ring

private lemma summable_latticeTheta_nonzero (L : Submodule ℤ E) [DiscreteTopology L]
    {t : ℝ} (ht : 0 < t) :
    Summable fun q : {q : L // q ≠ 0} ↦ Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t) :=
  (summable_latticeTheta L ht).subtype _

/-- For `t > 0` and a discrete `ℤ`-submodule `L` of a finite-dimensional real normed space,
splitting off `0 ∈ L` writes `latticeTheta L t = 1 + latticeEnergy (fun r ↦ exp (-π r² t)) L`. -/
theorem latticeTheta_eq_one_add_latticeEnergy (L : Submodule ℤ E) [DiscreteTopology L]
    {t : ℝ} (ht : 0 < t) :
    latticeTheta L t = 1 + latticeEnergy (fun r ↦ Real.exp (-Real.pi * r ^ 2 * t)) L := by
  classical
  rw [latticeTheta_def, latticeEnergy_def,
    ← (summable_latticeTheta L ht).sum_add_tsum_subtype_compl ({0} : Finset L)]
  simp only [Finset.sum_singleton, Submodule.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, Real.exp_zero]
  congr 1
  let e : {q : L // q ∉ ({0} : Finset L)} ≃ {q : L // q ≠ 0} :=
    Equiv.subtypeEquivRight fun q ↦ by simp
  exact e.tsum_eq fun q ↦ Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t)

/-- For `t > 0` and a discrete `ℤ`-submodule `L`, `1 ≤ latticeTheta L t`. -/
theorem one_le_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L] {t : ℝ} (ht : 0 < t) :
    1 ≤ latticeTheta L t := by
  rw [latticeTheta_eq_one_add_latticeEnergy L ht]
  linarith [latticeEnergy_nonneg (L := L) (ρ := fun r ↦ Real.exp (-Real.pi * r ^ 2 * t))
    fun _ _ ↦ (Real.exp_pos _).le]

/-- For `t > 0` and a nontrivial discrete `ℤ`-submodule `L`, `1 < latticeTheta L t`. -/
theorem latticeTheta_gt_one (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {t : ℝ} (ht : 0 < t) : 1 < latticeTheta L t := by
  rw [latticeTheta_eq_one_add_latticeEnergy L ht]
  have hpos : 0 < latticeEnergy (fun r ↦ Real.exp (-Real.pi * r ^ 2 * t)) L :=
    latticeEnergy_pos (fun _ _ ↦ Real.exp_pos _) (summable_latticeTheta_nonzero L ht)
  linarith

/-- For `t > 0`, a full discrete lattice `L` in a positive-dimensional space satisfies
`1 < latticeTheta L t`. -/
theorem IsZLattice.latticeTheta_gt_one {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : 0 < finrank ℝ E) {t : ℝ} (ht : 0 < t) : 1 < latticeTheta L t := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos ((ZLattice.rank ℝ L).symm ▸ hdim)
  exact _root_.ZLattice.latticeTheta_gt_one L ht

/-- For a discrete `ℤ`-submodule `L` of a finite-dimensional real normed space,
`t ↦ latticeTheta L t` is continuous on `(0, ∞)`. -/
theorem continuousOn_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L] :
    ContinuousOn (latticeTheta L) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  have hcont_S : ContinuousOn (latticeTheta L) (Set.Ioi (t₀ / 2)) := by
    refine continuousOn_tsum (fun q ↦ ((continuous_const.mul continuous_id).rexp).continuousOn)
      (summable_latticeTheta L (half_pos ht₀_pos)) fun q t ht ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith [ht.out, show 0 ≤ Real.pi * ‖(q : E)‖ ^ 2 by positivity]
  exact ((hcont_S.continuousAt (isOpen_Ioi.mem_nhds (half_lt_self ht₀_pos)))).continuousWithinAt

end FiniteDimensional

end LatticeTheta

/-! ### Epstein zeta function -/

section EpsteinZeta

/-- The Epstein zeta function `ζ_L(s) = ∑_{q ∈ L \ {0}} ‖q‖^(-s)` of a `ℤ`-submodule `L`. -/
noncomputable def epsteinZeta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (s : ℝ) : ℝ := latticeEnergy (fun r ↦ r ^ (-s)) L

/-- Definitional expansion of `ZLattice.epsteinZeta`. -/
theorem epsteinZeta_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (s : ℝ) :
    epsteinZeta L s = latticeEnergy (fun r ↦ r ^ (-s)) L := rfl

/-- Sum representation of `ZLattice.epsteinZeta`. -/
theorem epsteinZeta_eq_tsum {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (s : ℝ) :
    epsteinZeta L s = ∑' q : {q : L // q ≠ 0}, ‖(q.val : E)‖ ^ (-s) := by
  rw [epsteinZeta_def, latticeEnergy_def]

/-- `ZLattice.epsteinZeta` is always nonnegative. -/
theorem epsteinZeta_nonneg {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (s : ℝ) :
    0 ≤ epsteinZeta L s :=
  latticeEnergy_nonneg fun _ hr ↦ Real.rpow_nonneg hr.le _

/-- The Epstein zeta function of the trivial submodule `{0}` vanishes identically. -/
@[simp]
theorem epsteinZeta_bot {E : Type*} [NormedAddCommGroup E] (s : ℝ) :
    epsteinZeta (⊥ : Submodule ℤ E) s = 0 :=
  latticeEnergy_bot _

/-- Isometric lattices have equal Epstein zeta functions. -/
theorem IsIsometric.epsteinZeta_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (s : ℝ) :
    epsteinZeta L s = epsteinZeta M s :=
  ZLattice.IsIsometric.latticeEnergy_eq h (fun r ↦ r ^ (-s))

/-- Homogeneity of the Epstein zeta function under nonzero real scaling:
`epsteinZeta (c • L) s = |c| ^ (-s) * epsteinZeta L s`. -/
theorem epsteinZeta_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    epsteinZeta (c • L) s = |c| ^ (-s) * epsteinZeta L s := by
  rw [epsteinZeta_def, epsteinZeta_def, latticeEnergy_smul_lattice _ L hc,
    ← latticeEnergy_smul (|c| ^ (-s)) (fun r ↦ r ^ (-s)) L, latticeEnergy_def, latticeEnergy_def]
  refine tsum_congr fun q ↦ ?_
  rw [Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]

/-- Positively homogeneous scaling law for `ZLattice.epsteinZeta`:
for `0 < c`, `epsteinZeta (c • L) s = c ^ (-s) * epsteinZeta L s`. -/
theorem epsteinZeta_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    epsteinZeta (c • L) s = c ^ (-s) * epsteinZeta L s := by
  rw [epsteinZeta_smul L hc.ne' s, abs_of_pos hc]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma finrank_int_le_finrank_real (L : Submodule ℤ E) [DiscreteTopology L] :
    Module.finrank ℤ L ≤ finrank ℝ E := by
  let F := Submodule.span ℝ (L : Set E)
  let L₀ : Submodule ℤ F := L.comap (F.subtype.restrictScalars ℤ)
  have hLF : L ≤ F.restrictScalars ℤ := Submodule.subset_span
  let e : L₀ ≃ₗ[ℤ] L := Submodule.comapSubtypeEquivOfLe hLF
  have : DiscreteTopology L₀ := DiscreteTopology.of_continuous_injective
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _) e.injective
  have : FiniteDimensional ℝ F :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance : L.FG).span)
  have : IsZLattice ℝ L₀ := ⟨by
    rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype F)).eq_iff,
      Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : (F.subtype '' (L₀ : Set F)) = (L : Set E) := by
      ext x
      refine ⟨?_, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact hy
    rw [himg]⟩
  calc
    Module.finrank ℤ L = Module.finrank ℤ L₀ := e.finrank_eq.symm
    _ = finrank ℝ F := ZLattice.rank ℝ L₀
    _ ≤ finrank ℝ E := Submodule.finrank_le F

/-- For any discrete `ℤ`-submodule `L` of a finite-dimensional real normed space and any
`finrank ℝ E < s`, the defining series of `epsteinZeta L s` is summable. -/
theorem summable_epsteinZeta (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    Summable fun q : {q : L // q ≠ 0} ↦ ‖(q.val : E)‖ ^ (-s) :=
  (HasRadialDecay.rpow_neg hs).summable_latticeEnergy (finrank_int_le_finrank_real L)

/-- For a nontrivial discrete `ℤ`-submodule `L` and `finrank ℝ E < s`, `0 < epsteinZeta L s`. -/
theorem epsteinZeta_pos_of_nontrivial {L : Submodule ℤ E} [DiscreteTopology L] [Nontrivial L]
    {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    0 < epsteinZeta L s :=
  latticeEnergy_pos (fun _ hr ↦ Real.rpow_pos_of_pos hr _) (summable_epsteinZeta L hs)

/-- In positive ambient dimension, the Epstein zeta function of a full discrete lattice `L` is
strictly positive for every `finrank ℝ E < s`. -/
theorem epsteinZeta_pos {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : 0 < finrank ℝ E) {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    0 < epsteinZeta L s := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos ((ZLattice.rank ℝ L).symm ▸ hdim)
  exact epsteinZeta_pos_of_nontrivial hs

/-- For a nontrivial discrete `ℤ`-submodule `L` and `finrank ℝ E < s`, the scaled Epstein zeta
function `l ↦ epsteinZeta (l • L) s` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_epsteinZeta_smul_of_nontrivial {L : Submodule ℤ E} [DiscreteTopology L]
    [Nontrivial L] {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    StrictAntiOn (fun l : ℝ ↦ epsteinZeta (l • L) s) (Set.Ioi 0) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  refine strictAntiOn_latticeEnergy_smul (HasNonnegRadialDecay.rpow_neg hs) ?_
    (finrank_int_le_finrank_real L)
  intro r₁ hr₁ r₂ hr₂ hlt
  exact Real.rpow_lt_rpow_of_neg hr₁ hlt (neg_lt_zero.mpr hs_pos)

/-- For a full discrete lattice `L` in positive dimension and `finrank ℝ E < s`, the scaled
Epstein zeta function `l ↦ epsteinZeta (l • L) s` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_epsteinZeta_smul {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : 0 < finrank ℝ E) {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    StrictAntiOn (fun l : ℝ ↦ epsteinZeta (l • L) s) (Set.Ioi 0) := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos ((ZLattice.rank ℝ L).symm ▸ hdim)
  exact strictAntiOn_epsteinZeta_smul_of_nontrivial hs

end FiniteDimensional

end EpsteinZeta

/-! ### Theta–Mellin representation -/

section MellinTheta

private lemma integrableOn_mellin_term {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-a * t)) (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (s / 2 - 1)) (Set.Ioi (a * 0)) := by
    simpa [mul_zero] using Real.GammaIntegral_convergent (half_pos hs)
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (s / 2 - 1)) 0 ha).mpr h0
  refine IntegrableOn.congr_fun (hcomp.const_mul (a ^ (-(s / 2 - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow ha.le ht.out.le, neg_mul]
  calc
    a ^ (-(s / 2 - 1)) * (Real.exp (-(a * t)) * (a ^ (s / 2 - 1) * t ^ (s / 2 - 1)))
        = (a ^ (-(s / 2 - 1)) * a ^ (s / 2 - 1)) * (t ^ (s / 2 - 1) * Real.exp (-(a * t))) := by
          ring
    _ = t ^ (s / 2 - 1) * Real.exp (-(a * t)) := by
          rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma integral_mellin_term {E : Type*} [NormedAddCommGroup E] {q : E} (hq : q ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖q‖ ^ 2 * t) =
      Real.pi ^ (-s / 2) * Real.Gamma (s / 2) * ‖q‖ ^ (-s) := by
  have hr : 0 < Real.pi * ‖q‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hq))
  have h1 : (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖q‖ ^ 2 * t)) =
      fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-(Real.pi * ‖q‖ ^ 2 * t)) := by ext t; ring_nf
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hs) hr, one_div, _root_.mul_inv_rev,
    Real.mul_rpow (inv_nonneg.mpr (sq_nonneg ‖q‖)) (inv_nonneg.mpr Real.pi_pos.le),
    Real.inv_rpow (sq_nonneg ‖q‖), Real.inv_rpow Real.pi_pos.le,
    ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (sq_nonneg ‖q‖),
    ← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_mul (norm_nonneg q)]
  rw [show -(s / 2) = -s / 2 by ring, show (2 : ℕ) * (-s / 2) = -s by norm_num; ring]
  ring

private lemma integrableOn_mellin_nz {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E}
    {s : ℝ} (hs : 0 < s) (q : {q : L // q ≠ 0}) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t))
      (Set.Ioi 0) := by
  have hr : 0 < Real.pi * ‖(q.val : E)‖ ^ 2 :=
    mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0)))
  simpa [neg_mul, mul_assoc] using integrableOn_mellin_term hr hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma summable_norm_integral_mellin_nz (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    Summable fun q : {q : L // q ≠ 0} ↦
      ∫ t in Set.Ioi (0 : ℝ), ‖t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t)‖ := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  refine ((summable_epsteinZeta L hs).mul_left (Real.pi ^ (-s / 2) * Real.Gamma (s / 2))).congr
    fun q ↦ (Eq.symm ?_)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)]
  exact integral_mellin_term (fun h0 ↦ q.property (Subtype.ext h0)) hs_pos

private lemma tsum_mellin_nz_eq (L : Submodule ℤ E) [DiscreteTopology L] {s t : ℝ} (ht : 0 < t) :
    ∑' q : {q : L // q ≠ 0}, t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t) =
      t ^ (s / 2 - 1) * (latticeTheta L t - 1) := by
  have hle :
      (∑' q : {q : L // q ≠ 0}, Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t)) =
        latticeEnergy (fun r ↦ Real.exp (-Real.pi * r ^ 2 * t)) L :=
    (latticeEnergy_def (fun r ↦ Real.exp (-Real.pi * r ^ 2 * t)) L).symm
  rw [tsum_mul_left, hle, latticeTheta_eq_one_add_latticeEnergy L ht, add_sub_cancel_left]

/-- The Mellin integrand `t ↦ t ^ (s / 2 - 1) * (latticeTheta L t - 1)` is integrable on
`(0, ∞)` whenever `finrank ℝ E < s`. -/
theorem integrableOn_mellin_latticeTheta (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * (latticeTheta L t - 1)) (Set.Ioi 0) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  let : Countable L := Countable.of_moduleFinite (R := ℤ)
  let F : {q : L // q ≠ 0} → ℝ → ℝ := fun q t ↦
    t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t)
  have hF_int (q : {q : L // q ≠ 0}) : IntegrableOn (F q) (Set.Ioi 0) :=
    integrableOn_mellin_nz hs_pos q
  have htsum_enorm : ∑' q : {q : L // q ≠ 0}, ∫⁻ t in Set.Ioi (0 : ℝ), ‖F q t‖ₑ ≠ ⊤ := by
    have h_eq (q : {q : L // q ≠ 0}) :
        ∫⁻ t in Set.Ioi (0 : ℝ), ‖F q t‖ₑ = ‖∫ t in Set.Ioi (0 : ℝ), ‖F q t‖‖ₑ := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int q), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [h_eq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <|
      NNReal.summable_coe.1 (summable_norm_integral_mellin_nz L hs).abs
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (s / 2 - 1) * (latticeTheta L t - 1)) (volume.restrict (Set.Ioi 0)) :=
    ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      ((continuousOn_latticeTheta L).sub continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioi
  have hlint : ∫⁻ t in Set.Ioi (0 : ℝ), ∑' q : {q : L // q ≠ 0}, ‖F q t‖ₑ < ⊤ := by
    rw [lintegral_tsum fun q ↦ (hF_int q).1.eNorm]; exact lt_top_iff_ne_top.mpr htsum_enorm
  refine ⟨hmeas, lt_of_eq_of_lt (lintegral_congr_ae ?_) hlint⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hF_nn (q : {q : L // q ≠ 0}) : 0 ≤ F q t :=
    mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
  dsimp only
  rw [← tsum_mellin_nz_eq L ht_pos, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg hF_nn),
    ENNReal.ofReal_tsum_of_nonneg hF_nn ((summable_latticeTheta_nonzero L ht_pos).mul_left _)]
  exact tsum_congr fun q ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn q)]

/-- **Theta–Mellin Representation**: for every discrete `ℤ`-submodule `L` and `finrank ℝ E < s`,
`π ^ (-s / 2) * Γ(s / 2) * epsteinZeta L s` equals
`∫ t in Set.Ioi 0, t ^ (s / 2 - 1) * (latticeTheta L t - 1)`. -/
theorem epsteinZeta_eq_mellin_theta {L : Submodule ℤ E} [DiscreteTopology L]
    {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    Real.pi ^ (-s / 2) * Real.Gamma (s / 2) * epsteinZeta L s =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (latticeTheta L t - 1) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  let : Countable L := Countable.of_moduleFinite (R := ℤ)
  have h_swap := integral_tsum_of_summable_integral_norm
    (fun q ↦ integrableOn_mellin_nz hs_pos q) (summable_norm_integral_mellin_nz L hs)
  have hlhs : ∑' q : {q : L // q ≠ 0}, ∫ t in Set.Ioi (0 : ℝ),
      t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t) =
      Real.pi ^ (-s / 2) * Real.Gamma (s / 2) * epsteinZeta L s := by
    rw [epsteinZeta_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun q ↦ integral_mellin_term (fun h0 ↦ q.property (Subtype.ext h0)) hs_pos
  have hrhs : ∫ t in Set.Ioi (0 : ℝ), ∑' q : {q : L // q ≠ 0},
      t ^ (s / 2 - 1) * Real.exp (-Real.pi * ‖(q.val : E)‖ ^ 2 * t) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (s / 2 - 1) * (latticeTheta L t - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ tsum_mellin_nz_eq L ht
  rw [← hlhs, h_swap, hrhs]

end MellinTheta

/-! ### Universal and planar moment-ratio bounds -/

section MomentBounds

/-- **Universal `ℓᵖ`-moment inequality**: for any discrete `ℤ`-submodule `L` and exponents
`finrank ℝ E < s ≤ β`, `epsteinZeta L β ≤ epsteinZeta L s ^ (β / s)`. -/
theorem epsteinZeta_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {s β : ℝ} (hs : (finrank ℝ E : ℝ) < s) (hsβ : s ≤ β) :
    epsteinZeta L β ≤ epsteinZeta L s ^ (β / s) := by
  by_cases hnt : Nontrivial L
  · have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
    have hZs_pos : 0 < epsteinZeta L s := epsteinZeta_pos_of_nontrivial hs
    let a : {q : L // q ≠ 0} → ℝ := fun q ↦ ‖(q.val : E)‖ ^ (-s) / epsteinZeta L s
    have ha_le (q : {q : L // q ≠ 0}) : a q ^ (β / s) ≤ a q := by
      have hqE : (q.val : E) ≠ 0 := fun h0 ↦ q.property (Subtype.ext h0)
      have ha_pos : 0 < a q := div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hqE) _) hZs_pos
      have hle_sum : ‖(q.val : E)‖ ^ (-s) ≤ epsteinZeta L s := epsteinZeta_eq_tsum L s ▸
        (summable_epsteinZeta L hs).le_tsum q fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      simpa using Real.rpow_le_rpow_of_exponent_ge ha_pos ((div_le_one hZs_pos).mpr hle_sum)
        ((one_le_div hs_pos).mpr hsβ)
    have hap_eq : (fun q : {q : L // q ≠ 0} ↦ a q ^ (β / s)) =
        fun q : {q : L // q ≠ 0} ↦ ‖(q.val : E)‖ ^ (-β) / epsteinZeta L s ^ (β / s) := by
      ext q; dsimp [a]
      rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) hZs_pos.le,
        ← Real.rpow_mul (norm_nonneg _), neg_mul, mul_div_cancel₀ _ hs_pos.ne']
    have hratio : epsteinZeta L β / epsteinZeta L s ^ (β / s) =
        ∑' q : {q : L // q ≠ 0}, a q ^ (β / s) := by
      rw [epsteinZeta_eq_tsum, ← tsum_div_const, hap_eq]
    have ha_tsum : ∑' q : {q : L // q ≠ 0}, a q = 1 := by
      dsimp [a]; rw [tsum_div_const, ← epsteinZeta_eq_tsum, div_self hZs_pos.ne']
    refine (div_le_one (Real.rpow_pos_of_pos hZs_pos _)).mp ?_
    rw [hratio, ← ha_tsum]
    exact (hap_eq ▸ (summable_epsteinZeta L (hs.trans_le hsβ)).div_const _).tsum_le_tsum ha_le
      ((summable_epsteinZeta L hs).div_const _)
  · have : Subsingleton L := not_nontrivial_iff_subsingleton.mp hnt
    have : IsEmpty {q : L // q ≠ 0} := ⟨fun q ↦ q.property (Subsingleton.elim _ _)⟩
    rw [epsteinZeta_eq_tsum, epsteinZeta_eq_tsum, tsum_empty, tsum_empty]
    exact Real.rpow_nonneg le_rfl _

private noncomputable abbrev planarVec₀ (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(Real.sqrt y)⁻¹, 0]

private noncomputable abbrev planarVec₁ (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]

private lemma mem_span_pair_iff {E : Type*} [AddCommGroup E] (v₀ v₁ x : E) :
    x ∈ Submodule.span ℤ (Set.range ![v₀, v₁]) ↔ ∃ m n : ℤ, x = m • v₀ + n • v₁ := by
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext z; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      eq_comm]
  rw [hrange, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨m, n, h⟩ ↦ ⟨m, n, h.symm⟩⟩

private lemma planarVec_mem (x y : ℝ) :
    planarVec₀ y ∈ planarParamLattice x y ∧ planarVec₁ x y ∈ planarParamLattice x y := by
  rw [planarParamLattice_def]
  exact ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩

private noncomputable def planarParamEquiv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ℤ × ℤ ≃ planarParamLattice x y where
  toFun p := ⟨p.1 • planarVec₀ y + p.2 • planarVec₁ x y,
    add_mem (zsmul_mem (planarVec_mem x y).1 p.1) (zsmul_mem (planarVec_mem x y).2 p.2)⟩
  invFun q :=
    let h := (mem_span_pair_iff (planarVec₀ y) (planarVec₁ x y)
      (q : EuclideanSpace ℝ (Fin 2))).mp (by rw [← planarParamLattice_def]; exact q.property)
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  left_inv p := by
    dsimp only
    set h := (mem_span_pair_iff (planarVec₀ y) (planarVec₁ x y) _).mp (by
      rw [← planarParamLattice_def]
      exact add_mem (zsmul_mem (planarVec_mem x y).1 p.1) (zsmul_mem (planarVec_mem x y).2 p.2))
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hspec
    simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, zero_add] at h1
    have hn : Classical.choose (Classical.choose_spec h) = p.2 :=
      Int.cast_injective (α := ℝ) ((mul_right_cancel₀ hsy h1).symm)
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hspec
    simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, Matrix.cons_val_zero, hn] at h0
    exact Prod.ext (Int.cast_injective (α := ℝ)
      ((mul_right_cancel₀ (inv_ne_zero hsy) (by linarith)).symm)) hn
  right_inv q := Subtype.ext (Classical.choose_spec (Classical.choose_spec
    ((mem_span_pair_iff (planarVec₀ y) (planarVec₁ x y) _).mp
      (by rw [← planarParamLattice_def]; exact q.property)))).symm

private lemma planarParamEquiv_zero (x : ℝ) {y : ℝ} (hy : 0 < y) :
    planarParamEquiv x hy (0, 0) = 0 := Subtype.ext (by simp [planarParamEquiv])

private lemma planarParamEquiv_norm_sq (x : ℝ) {y : ℝ} (hy : 0 < y) (m n : ℤ) :
    ‖((planarParamEquiv x hy (m, n) : planarParamLattice x y) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ((m : ℝ) + n * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by
  dsimp [planarParamEquiv]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zsmul_eq_mul, mul_zero, zero_add]
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  calc
    ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹)) ^ 2 +
        ((n : ℝ) * Real.sqrt y) ^ 2
        = ((m : ℝ) + n * x) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ + (n : ℝ) ^ 2 * (Real.sqrt y) ^ 2 := by
          ring
    _ = ((m : ℝ) + n * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by rw [hsy, div_eq_mul_inv]

/-- **Cusp lower bound on `planarParamLattice`**: for every `x : ℝ`, `y > 0`, and `s > 2`,
`2 * y ^ (s / 2) ≤ epsteinZeta (planarParamLattice x y) s`. -/
theorem two_mul_rpow_le_epsteinZeta_planarParamLattice (x : ℝ) {y : ℝ} (hy : 0 < y)
    {s : ℝ} (hs : 2 < s) :
    2 * y ^ (s / 2) ≤ epsteinZeta (planarParamLattice x y) s := by
  have : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  let mkNZ (m : ℤ) (hm : m ≠ 0) : {q : planarParamLattice x y // q ≠ 0} :=
    ⟨planarParamEquiv x hy (m, 0), fun h0 ↦ hm <| congr_arg Prod.fst <|
      (planarParamEquiv x hy).injective (h0.trans (planarParamEquiv_zero x hy).symm)⟩
  let q₁ := mkNZ 1 one_ne_zero
  let q₂ := mkNZ (-1) (by norm_num)
  have hne : q₁ ≠ q₂ := fun h ↦ by
    have h' := congr_arg Prod.fst ((planarParamEquiv x hy).injective (congr_arg Subtype.val h))
    norm_num at h'
  have hnorm_eq (m : ℤ) (hm : m ^ 2 = 1) :
      ‖((planarParamEquiv x hy (m, 0) : planarParamLattice x y) :
          EuclideanSpace ℝ (Fin 2))‖ ^ (-s) = y ^ (s / 2) := by
    have hsq := planarParamEquiv_norm_sq x hy m 0
    have hm2 : (m : ℝ) ^ 2 = 1 := by exact_mod_cast hm
    rw [Int.cast_zero, zero_mul, add_zero, zero_pow two_ne_zero, zero_mul, add_zero, hm2,
      one_div] at hsq
    calc
      ‖((planarParamEquiv x hy (m, 0) : planarParamLattice x y) :
          EuclideanSpace ℝ (Fin 2))‖ ^ (-s)
          = (‖((planarParamEquiv x hy (m, 0) : planarParamLattice x y) :
              EuclideanSpace ℝ (Fin 2))‖ ^ (2 : ℕ)) ^ (-s / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      _ = y ^ (s / 2) := by
          rw [hsq, ← Real.rpow_neg_one, ← Real.rpow_mul hy.le, neg_one_mul, neg_div, neg_neg]
  have hsum_pair : ∑ q ∈ ({q₁, q₂} : Finset {q : planarParamLattice x y // q ≠ 0}),
      ‖(q.val : EuclideanSpace ℝ (Fin 2))‖ ^ (-s) ≤ epsteinZeta (planarParamLattice x y) s := by
    rw [epsteinZeta_eq_tsum]
    exact (summable_epsteinZeta (planarParamLattice x y) (by simpa using hs)).sum_le_tsum _
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Finset.sum_pair hne, hnorm_eq 1 rfl, hnorm_eq (-1) (by norm_num)] at hsum_pair
  linarith

/-- Uniform cusp divergence of `epsteinZeta (planarParamLattice x y) s` as `y → ∞` for `s > 2`. -/
theorem tendsto_epsteinZeta_planarParamLattice_atTop_uniform {s : ℝ} (hs : 2 < s) :
    ∀ M : ℝ, ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, M ≤ epsteinZeta (planarParamLattice x y) s := by
  intro M
  have htend : Tendsto (fun y : ℝ ↦ 2 * y ^ (s / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < s / 2)).const_mul_atTop two_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually_ge_atTop M] with y hy hM x
  exact hM.trans (two_mul_rpow_le_epsteinZeta_planarParamLattice x hy hs)

/-- Cusp divergence: for every `x : ℝ` and `s > 2`, `epsteinZeta (planarParamLattice x y) s → ∞`
as `y → ∞`. -/
theorem tendsto_epsteinZeta_planarParamLattice_atTop (x : ℝ) {s : ℝ} (hs : 2 < s) :
    Tendsto (fun y : ℝ ↦ epsteinZeta (planarParamLattice x y) s) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [tendsto_epsteinZeta_planarParamLattice_atTop_uniform hs M] with y hy
  exact hy x

private noncomputable def centerEquiv (x : ℝ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 - ⌊(p.2 : ℝ) * x + 1 / 2⌋, p.2)
  invFun p := (p.1 + ⌊(p.2 : ℝ) * x + 1 / 2⌋, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma centerEquiv_zero (x : ℝ) : centerEquiv x (0, 0) = (0, 0) := by
  ext <;> simp [centerEquiv, Int.floor_eq_iff]; norm_num

private noncomputable def intInd0 (k : ℤ) : ℝ := if k = 0 then 1 else 0

private noncomputable def intNZPow (p : ℝ) (k : ℤ) : ℝ := if k = 0 then 0 else |(k : ℝ)| ^ (-p)

private lemma intInd0_nonneg (k : ℤ) : 0 ≤ intInd0 k := by dsimp [intInd0]; split_ifs <;> norm_num

private lemma intNZPow_nonneg (p : ℝ) (k : ℤ) : 0 ≤ intNZPow p k := by
  dsimp [intNZPow]; split_ifs <;> positivity

private lemma summable_intInd0 : Summable intInd0 := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable

private lemma tsum_intInd0 : ∑' k : ℤ, intInd0 k = 1 := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).tsum_eq

private lemma summable_intNZPow {p : ℝ} (hp : 1 < p) : Summable (intNZPow p) :=
  (Real.summable_abs_int_rpow hp).of_nonneg_of_le (intNZPow_nonneg p)
    (fun _ ↦ by dsimp [intNZPow]; split_ifs <;> simp [Real.rpow_nonneg])

private noncomputable def intNZSum (p : ℝ) : ℝ := ∑' n : ℤ, intNZPow p n

private lemma intNZSum_nonneg (p : ℝ) : 0 ≤ intNZSum p := tsum_nonneg (intNZPow_nonneg p)

private noncomputable def planarUpperConst (γ : ℝ) : ℝ :=
  let y₀ : ℝ := Real.sqrt 3 / 2
  let u : ℝ := (1 + γ / 2) / 4
  let v : ℝ := (3 * γ / 2 - 1) / 4
  intNZSum γ * (1 + y₀ ^ (-γ)) +
    (4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * (intNZSum (2 * u) * intNZSum (2 * v))

private lemma planarUpperConst_pos {γ : ℝ} (hγ : 2 < γ) : 0 < planarUpperConst γ := by
  have h1 : 1 ≤ intNZSum γ := by
    have h1' : (1 : ℝ) = intNZPow γ 1 := by simp [intNZPow]
    exact h1' ▸ (summable_intNZPow (by linarith)).le_tsum 1 fun k _ ↦ intNZPow_nonneg γ k
  have h2 : 0 ≤ (4 : ℝ) ^ ((1 + γ / 2) / 4) * (Real.sqrt 3 / 2) ^
      ((1 + γ / 2) / 4 - (3 * γ / 2 - 1) / 4 - γ / 2) *
      (intNZSum (2 * ((1 + γ / 2) / 4)) * intNZSum (2 * ((3 * γ / 2 - 1) / 4))) :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (mul_nonneg (intNZSum_nonneg _) (intNZSum_nonneg _))
  dsimp [planarUpperConst]
  linarith [mul_pos (by linarith : 0 < intNZSum γ)
    (by positivity : 0 < 1 + (Real.sqrt 3 / 2) ^ (-γ))]

private lemma planarCenterTerm_le {x y γ : ℝ} (hy_pos : 0 < y)
    (hy₀_le : Real.sqrt 3 / 2 ≤ y) (hγ : 2 < γ) {m' n : ℤ} (hp_ne : (m', n) ≠ (0, 0)) :
    let y₀ : ℝ := Real.sqrt 3 / 2
    let u : ℝ := (1 + γ / 2) / 4
    let v : ℝ := (3 * γ / 2 - 1) / 4
    let r : ℝ := (n : ℝ) * x - ⌊(n : ℝ) * x + 1 / 2⌋
    (((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y) ^ (-γ / 2) ≤
      y ^ (γ / 2) * (intNZPow γ m' * intInd0 n) +
        (y₀ ^ (-γ) * y ^ (γ / 2)) * (intInd0 m' * intNZPow γ n) +
        ((4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2)) *
          (intNZPow (2 * u) m' * intNZPow (2 * v) n) := by
  intro y₀ u v r
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; positivity
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have huv : u + v = γ / 2 := by dsimp [u, v]; ring
  have hr_abs : |r| ≤ 1 / 2 := by
    have hfl : (⌊(n : ℝ) * x + 1 / 2⌋ : ℝ) ≤ (n : ℝ) * x + 1 / 2 := Int.floor_le _
    have hlt : (n : ℝ) * x + 1 / 2 < (⌊(n : ℝ) * x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hn1 (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ (-γ / 2) = a ^ (-γ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]; congr 1; norm_num; ring
  have ht1 : 0 ≤ y ^ (γ / 2) * (intNZPow γ m' * intInd0 n) :=
    mul_nonneg (Real.rpow_nonneg hy_pos.le _) (mul_nonneg (intNZPow_nonneg _ _) (intInd0_nonneg _))
  have ht2 : 0 ≤ (y₀ ^ (-γ) * y ^ (γ / 2)) * (intInd0 m' * intNZPow γ n) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hy₀_pos.le _) (Real.rpow_nonneg hy_pos.le _))
      (mul_nonneg (intInd0_nonneg _) (intNZPow_nonneg _ _))
  have ht3 : 0 ≤ ((4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2)) *
      (intNZPow (2 * u) m' * intNZPow (2 * v) n) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hy₀_pos.le _))
      (Real.rpow_nonneg hy_pos.le _)) (mul_nonneg (intNZPow_nonneg _ _) (intNZPow_nonneg _ _))
  by_cases hn : n = 0
  · have hm : m' ≠ 0 := fun hm0 ↦ hp_ne (by simp [hm0, hn])
    have hr0 : r = 0 := by simp [r, hn]; norm_num
    have hy_sq : y⁻¹ ^ (-γ / 2) = y ^ (γ / 2) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_mul hy_pos.le, neg_one_mul, neg_div, neg_neg]
    have hle : (((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y) ^ (-γ / 2) ≤
        y ^ (γ / 2) * (intNZPow γ m' * intInd0 n) := by
      rw [hn, hr0, Int.cast_zero, add_zero, zero_pow two_ne_zero, zero_mul, add_zero,
        ← sq_abs (m' : ℝ), div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr hy_pos.le),
        hn1 _ (abs_nonneg _), hy_sq]
      simp only [intNZPow, intInd0, hm, ↓reduceIte, mul_one]; rw [mul_comm]
    linarith
  · by_cases hm : m' = 0
    · have hn_pos : 0 < (n : ℝ) ^ 2 * y :=
        mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) hy_pos
      have hle1 : (((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y) ^ (-γ / 2) ≤
          ((n : ℝ) ^ 2 * y) ^ (-γ / 2) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (le_add_of_nonneg_left (by positivity)) (by linarith)
      have heq2 : ((n : ℝ) ^ 2 * y) ^ (-γ / 2) = |(n : ℝ)| ^ (-γ) * y ^ (-γ / 2) := by
        rw [← sq_abs (n : ℝ), Real.mul_rpow (sq_nonneg _) hy_pos.le, hn1 _ (abs_nonneg _)]
      have hy_pow : y ^ (-γ / 2) ≤ y₀ ^ (-γ) * y ^ (γ / 2) := by
        have hy_inv := Real.rpow_le_rpow_of_nonpos hy₀_pos hy₀_le (by linarith : -γ ≤ 0)
        calc
          y ^ (-γ / 2) = y ^ (-γ) * y ^ (γ / 2) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
          _ ≤ y₀ ^ (-γ) * y ^ (γ / 2) := by gcongr
      have hle : (((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y) ^ (-γ / 2) ≤
          (y₀ ^ (-γ) * y ^ (γ / 2)) * (intInd0 m' * intNZPow γ n) := by
        refine hle1.trans (heq2 ▸ ?_)
        simp only [intNZPow, intInd0, hm, hn, ↓reduceIte, one_mul]
        exact (mul_le_mul_of_nonneg_left hy_pow (by positivity)).trans_eq (by ring)
      linarith
    · have hm_abs : (1 : ℝ) ≤ |(m' : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hmr_sq : (m' : ℝ) ^ 2 / 4 ≤ ((m' : ℝ) + r) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity)
          (by linarith [abs_sub_abs_le_abs_add (m' : ℝ) r, hr_abs, hm_abs] :
            |(m' : ℝ)| / 2 ≤ |(m' : ℝ) + r|) 2
        norm_num [div_pow, sq_abs] at hsq; exact hsq
      set A : ℝ := (m' : ℝ) ^ 2 / (4 * y)
      set B : ℝ := (n : ℝ) ^ 2 * y
      have hA_pos : 0 < A := div_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm)) (by positivity)
      have hB_pos : 0 < B := mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) hy_pos
      have hAB_le : A + B ≤ ((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y := by
        have h1 : A ≤ ((m' : ℝ) + r) ^ 2 / y := by
          rw [show A = ((m' : ℝ) ^ 2 / 4) / y by dsimp [A]; ring]
          exact div_le_div_of_nonneg_right hmr_sq hy_pos.le
        linarith
      have h_step1 : (((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y) ^ (-γ / 2) ≤
          A ^ (-u) * B ^ (-v) := by
        rw [show -γ / 2 = (-u) + (-v) by linarith [huv]]
        have h1 := Real.rpow_le_rpow_of_nonpos (add_pos hA_pos hB_pos) hAB_le
          (by linarith : (-u) + (-v) ≤ 0)
        rw [Real.rpow_add (add_pos hA_pos hB_pos)] at h1
        exact h1.trans <| mul_le_mul
          (Real.rpow_le_rpow_of_nonpos hA_pos (le_add_of_nonneg_right hB_pos.le) (by linarith))
          (Real.rpow_le_rpow_of_nonpos hB_pos (le_add_of_nonneg_left hA_pos.le) (by linarith))
          (by positivity) (by positivity)
      have hA_eq : A ^ (-u) = |(m' : ℝ)| ^ (-(2 * u)) * (4 : ℝ) ^ u * y ^ u := by
        dsimp [A]
        rw [← sq_abs (m' : ℝ), div_eq_mul_inv,
          Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr (by positivity)),
          ← Real.rpow_natCast |(m' : ℝ)| 2, ← Real.rpow_mul (abs_nonneg _),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * y),
          neg_neg, Real.mul_rpow (by norm_num) hy_pos.le,
          show (2 : ℕ) * (-u) = -(2 * u) by push_cast; ring]; ring
      have hB_eq : B ^ (-v) = |(n : ℝ)| ^ (-(2 * v)) * y ^ (-v) := by
        dsimp [B]
        rw [← sq_abs (n : ℝ), Real.mul_rpow (sq_nonneg _) hy_pos.le,
          ← Real.rpow_natCast |(n : ℝ)| 2, ← Real.rpow_mul (abs_nonneg _),
          show (2 : ℕ) * (-v) = -(2 * v) by push_cast; ring]
      have hy_uv : y ^ u * y ^ (-v) ≤ y₀ ^ (u - v - γ / 2) * y ^ (γ / 2) := by
        have hy_le' := Real.rpow_le_rpow_of_nonpos hy₀_pos hy₀_le
          (by dsimp [u, v]; linarith : u - v - γ / 2 ≤ 0)
        calc
          y ^ u * y ^ (-v) = y ^ (u - v - γ / 2) * y ^ (γ / 2) := by
              rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; congr 1; ring
          _ ≤ y₀ ^ (u - v - γ / 2) * y ^ (γ / 2) := by gcongr
      have hle : (((m' : ℝ) + r) ^ 2 / y + (n : ℝ) ^ 2 * y) ^ (-γ / 2) ≤
          ((4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2)) *
            (intNZPow (2 * u) m' * intNZPow (2 * v) n) := by
        refine h_step1.trans ?_
        rw [hA_eq, hB_eq]
        simp only [intNZPow, hm, hn, ↓reduceIte]
        calc
          |(m' : ℝ)| ^ (-(2 * u)) * (4 : ℝ) ^ u * y ^ u * (|(n : ℝ)| ^ (-(2 * v)) * y ^ (-v))
              = (4 : ℝ) ^ u * (y ^ u * y ^ (-v)) *
                  (|(m' : ℝ)| ^ (-(2 * u)) * |(n : ℝ)| ^ (-(2 * v))) := by ring
          _ ≤ (4 : ℝ) ^ u * (y₀ ^ (u - v - γ / 2) * y ^ (γ / 2)) *
                  (|(m' : ℝ)| ^ (-(2 * u)) * |(n : ℝ)| ^ (-(2 * v))) := by gcongr
          _ = ((4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2)) *
                (|(m' : ℝ)| ^ (-(2 * u)) * |(n : ℝ)| ^ (-(2 * v))) := by ring
      linarith

private lemma tsum_prod_mul_const {f g : ℤ → ℝ} (c : ℝ) (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k) :
    Summable (fun p : ℤ × ℤ ↦ c * (f p.1 * g p.2)) ∧
      ∑' p : ℤ × ℤ, c * (f p.1 * g p.2) = c * ((∑' m, f m) * (∑' n, g n)) := by
  have hfn : Summable fun k ↦ ‖f k‖ := by simpa [Real.norm_of_nonneg (hf0 _)] using hf
  have hgn : Summable fun k ↦ ‖g k‖ := by simpa [Real.norm_of_nonneg (hg0 _)] using hg
  refine ⟨(summable_mul_of_summable_norm hfn hgn).mul_left c, ?_⟩
  rw [tsum_mul_left, tsum_mul_tsum_of_summable_norm hfn hgn]

private lemma epsteinZeta_planarParamLattice_le {x y γ : ℝ}
    (hp : (x, y) ∈ halfFundamentalDomain) (hγ : 2 < γ) :
    epsteinZeta (planarParamLattice x y) γ ≤ planarUpperConst γ * y ^ (γ / 2) := by
  have hy_pos : 0 < y := (mem_halfFundamentalDomain.mp hp).2.2.1
  have hy₀_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hy₀_le : Real.sqrt 3 / 2 ≤ y := sqrt_three_div_two_le_snd_of_mem_halfFundamentalDomain hp
  have : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy_pos
  let ψ : ℤ × ℤ ≃ planarParamLattice x y := (centerEquiv x).trans (planarParamEquiv x hy_pos)
  have hψ0 : ψ (0, 0) = 0 := by rw [Equiv.trans_apply, centerEquiv_zero, planarParamEquiv_zero]
  let e : {p : ℤ × ℤ // p ≠ (0, 0)} ≃ {q : planarParamLattice x y // q ≠ 0} :=
    ⟨fun p ↦ ⟨ψ p.val, fun h0 ↦ p.property (ψ.injective (h0.trans hψ0.symm))⟩,
     fun q ↦ ⟨ψ.symm q.val, fun h0 ↦ q.property (ψ.symm_apply_eq.mp h0 |>.trans hψ0)⟩,
     fun p ↦ by ext <;> simp, fun q ↦ by ext1; simp⟩
  let f : ℤ × ℤ → ℝ := fun p ↦
    let r : ℝ := (p.2 : ℝ) * x - ⌊(p.2 : ℝ) * x + 1 / 2⌋
    (((p.1 : ℝ) + r) ^ 2 / y + (p.2 : ℝ) ^ 2 * y) ^ (-γ / 2)
  have hf_eq_e (p : {p : ℤ × ℤ // p ≠ (0, 0)}) :
      ‖((e p).val : EuclideanSpace ℝ (Fin 2))‖ ^ (-γ) = f p.val := by
    have hnorm_pow : ‖((e p).val : EuclideanSpace ℝ (Fin 2))‖ ^ (-γ) =
        (‖((e p).val : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ (-γ / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hnorm_pow]
    change (‖((planarParamEquiv x hy_pos (p.val.1 - ⌊(p.val.2 : ℝ) * x + 1 / 2⌋, p.val.2) :
        planarParamLattice x y) : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ (-γ / 2) = f p.val
    rw [planarParamEquiv_norm_sq]; dsimp [f]; congr 2; push_cast; ring_nf
  have h_reidx : epsteinZeta (planarParamLattice x y) γ =
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, f p.val := by
    rw [epsteinZeta_eq_tsum, ← e.tsum_eq]; exact tsum_congr hf_eq_e
  have hf_sum : Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦ f p.val :=
    (e.summable_iff.mpr (summable_epsteinZeta (planarParamLattice x y) (by simpa using hγ))).congr
      hf_eq_e
  let y₀ : ℝ := Real.sqrt 3 / 2
  let u : ℝ := (1 + γ / 2) / 4
  let v : ℝ := (3 * γ / 2 - 1) / 4
  obtain ⟨hg₁_sum, hg₁_eq⟩ := tsum_prod_mul_const (y ^ (γ / 2)) (summable_intNZPow (by linarith))
    summable_intInd0 (intNZPow_nonneg γ) intInd0_nonneg
  obtain ⟨hg₂_sum, hg₂_eq⟩ := tsum_prod_mul_const (y₀ ^ (-γ) * y ^ (γ / 2)) summable_intInd0
    (summable_intNZPow (by linarith)) intInd0_nonneg (intNZPow_nonneg γ)
  obtain ⟨hg₃_sum, hg₃_eq⟩ := tsum_prod_mul_const
    ((4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2))
    (summable_intNZPow (p := 2 * u) (by dsimp [u]; linarith))
    (summable_intNZPow (p := 2 * v) (by dsimp [v]; linarith))
    (intNZPow_nonneg _) (intNZPow_nonneg _)
  let g : ℤ × ℤ → ℝ := fun p ↦ y ^ (γ / 2) * (intNZPow γ p.1 * intInd0 p.2) +
    (y₀ ^ (-γ) * y ^ (γ / 2)) * (intInd0 p.1 * intNZPow γ p.2) +
    ((4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2)) *
      (intNZPow (2 * u) p.1 * intNZPow (2 * v) p.2)
  have hg_sum : Summable g := (hg₁_sum.add hg₂_sum).add hg₃_sum
  have hg_nonneg (p : ℤ × ℤ) : 0 ≤ g p := add_nonneg (add_nonneg
      (mul_nonneg (Real.rpow_nonneg hy_pos.le _)
        (mul_nonneg (intNZPow_nonneg _ _) (intInd0_nonneg _)))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hy₀_pos.le _) (Real.rpow_nonneg hy_pos.le _))
        (mul_nonneg (intInd0_nonneg _) (intNZPow_nonneg _ _))))
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hy₀_pos.le _))
        (Real.rpow_nonneg hy_pos.le _)) (mul_nonneg (intNZPow_nonneg _ _) (intNZPow_nonneg _ _)))
  have hg_tsum : ∑' p : ℤ × ℤ, g p = planarUpperConst γ * y ^ (γ / 2) := by
    dsimp [g]
    rw [(hg₁_sum.add hg₂_sum).tsum_add hg₃_sum, hg₁_sum.tsum_add hg₂_sum, hg₁_eq, hg₂_eq, hg₃_eq,
      tsum_intInd0]
    change y ^ (γ / 2) * (intNZSum γ * 1) + y₀ ^ (-γ) * y ^ (γ / 2) * (1 * intNZSum γ) +
        (4 : ℝ) ^ u * y₀ ^ (u - v - γ / 2) * y ^ (γ / 2) *
          (intNZSum (2 * u) * intNZSum (2 * v)) = planarUpperConst γ * y ^ (γ / 2)
    dsimp [planarUpperConst]; ring
  rw [h_reidx, ← hg_tsum]
  exact (hf_sum.tsum_le_tsum (fun p ↦ planarCenterTerm_le hy_pos hy₀_le hγ p.property)
    (hg_sum.subtype _)).trans ((hg_sum.subtype _).tsum_le_tsum_of_inj Subtype.val
      Subtype.val_injective (fun _ _ ↦ hg_nonneg _) (fun _ ↦ le_rfl) hg_sum)

/-- **Uniform planar moment-ratio sandwich**: for all `s, β > 2`, there exist constants
`0 < c ≤ C` depending only on `s` and `β` such that every unit-covolume lattice `L` in
`EuclideanSpace ℝ (Fin 2)` satisfies `c ≤ epsteinZeta L β / epsteinZeta L s ^ (β / s) ≤ C`. -/
theorem exists_epsteinZeta_ratio_bounds {s β : ℝ} (hs : 2 < s) (hβ : 2 < β) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}, IsUnitCovolume L →
        c ≤ epsteinZeta L β / epsteinZeta L s ^ (β / s) ∧
          epsteinZeta L β / epsteinZeta L s ^ (β / s) ≤ C := by
  have hs_pos : 0 < s := by linarith
  have hdiv_nn : 0 ≤ β / s := (div_pos (by linarith) hs_pos).le
  have hMs_pos : 0 < planarUpperConst s := planarUpperConst_pos hs
  have hMβ_pos : 0 < planarUpperConst β := planarUpperConst_pos hβ
  have h2M (γ : ℝ) (hγ : 2 < γ) : 2 ≤ planarUpperConst γ := by
    simpa using (two_mul_rpow_le_epsteinZeta_planarParamLattice 0 (y := 1) one_pos hγ).trans
      (epsteinZeta_planarParamLattice_le zero_one_mem_halfFundamentalDomain hγ)
  refine ⟨2 / (planarUpperConst s) ^ (β / s), planarUpperConst β / (2 : ℝ) ^ (β / s),
    div_pos two_pos (Real.rpow_pos_of_pos hMs_pos _), ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_le_rpow zero_le_two (h2M s hs) hdiv_nn)).trans
      (div_le_div_of_nonneg_right (h2M β hβ) (Real.rpow_nonneg zero_le_two _))
  · intro L hL
    obtain ⟨x, y, hxy, hiso⟩ := exists_mem_halfFundamentalDomain_isIsometric L hL
    have hy_pos : 0 < y := (mem_halfFundamentalDomain.mp hxy).2.2.1
    rw [ZLattice.IsIsometric.epsteinZeta_eq hiso β, ZLattice.IsIsometric.epsteinZeta_eq hiso s]
    have hpow_lo : (2 : ℝ) ^ (β / s) * y ^ (β / 2) ≤
        epsteinZeta (planarParamLattice x y) s ^ (β / s) := by
      have h1 := Real.rpow_le_rpow (by positivity)
        (two_mul_rpow_le_epsteinZeta_planarParamLattice x hy_pos hs) hdiv_nn
      rwa [Real.mul_rpow zero_le_two (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le,
        show (s / 2) * (β / s) = β / 2 by field_simp [hs_pos.ne']] at h1
    have hpow_hi : epsteinZeta (planarParamLattice x y) s ^ (β / s) ≤
        (planarUpperConst s) ^ (β / s) * y ^ (β / 2) := by
      have h1 := Real.rpow_le_rpow (epsteinZeta_nonneg _ _)
        (epsteinZeta_planarParamLattice_le hxy hs) hdiv_nn
      rwa [Real.mul_rpow hMs_pos.le (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le,
        show (s / 2) * (β / s) = β / 2 by field_simp [hs_pos.ne']] at h1
    have hyβ_pos : 0 < y ^ (β / 2) := Real.rpow_pos_of_pos hy_pos _
    have hden_pos : 0 < epsteinZeta (planarParamLattice x y) s ^ (β / s) :=
      lt_of_lt_of_le (by positivity) hpow_lo
    exact ⟨calc
      2 / (planarUpperConst s) ^ (β / s)
          = (2 * y ^ (β / 2)) / ((planarUpperConst s) ^ (β / s) * y ^ (β / 2)) := by
            field_simp [hyβ_pos.ne']
      _ ≤ epsteinZeta (planarParamLattice x y) β /
            epsteinZeta (planarParamLattice x y) s ^ (β / s) :=
          div_le_div₀ (epsteinZeta_nonneg _ _)
            (two_mul_rpow_le_epsteinZeta_planarParamLattice x hy_pos hβ) hden_pos hpow_hi,
      calc
      epsteinZeta (planarParamLattice x y) β /
          epsteinZeta (planarParamLattice x y) s ^ (β / s)
          ≤ (planarUpperConst β * y ^ (β / 2)) / ((2 : ℝ) ^ (β / s) * y ^ (β / 2)) :=
          div_le_div₀ (by positivity) (epsteinZeta_planarParamLattice_le hxy hβ)
            (by positivity) hpow_lo
      _ = planarUpperConst β / (2 : ℝ) ^ (β / s) := by field_simp [hyβ_pos.ne']⟩

/-- **Uniform planar moment-ratio sandwich in any `2`-dimensional real inner product space**:
for any `E` with `finrank ℝ E = 2` and any `s, β > 2`, there exist constants `0 < c ≤ C` such
that `c ≤ epsteinZeta L β / epsteinZeta L s ^ (β / s) ≤ C` for all unit-covolume lattices
`L ⊆ E`. -/
theorem exists_epsteinZeta_ratio_bounds_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = 2) {s β : ℝ}
    (hs : 2 < s) (hβ : 2 < β) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ {L : Submodule ℤ E}, IsUnitCovolume L →
        c ≤ epsteinZeta L β / epsteinZeta L s ^ (β / s) ∧
          epsteinZeta L β / epsteinZeta L s ^ (β / s) ≤ C := by
  obtain ⟨c, C, hc, hcC, hbounds⟩ := exists_epsteinZeta_ratio_bounds hs hβ
  refine ⟨c, C, hc, hcC, fun {L} hL ↦ ?_⟩
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := b.repr
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
    ZLattice.comap ℝ L e.symm.toLinearEquiv.toLinearMap
  have hiso : IsIsometric L L' := (isIsometric_comap_self L e.symm).symm
  rw [ZLattice.IsIsometric.epsteinZeta_eq hiso β, ZLattice.IsIsometric.epsteinZeta_eq hiso s]
  exact hbounds (ZLattice.IsIsometric.isUnitCovolume hiso hL)

end MomentBounds

/-! ### Epstein Lennard–Jones ratio and Bétermin's spectral function -/

section LennardJonesBetermin

/-- The scale-invariant Epstein Lennard–Jones ratio `e^*(L) = ζ_L(α)^β / ζ_L(β)^α`. -/
noncomputable def epsteinLJRatio {E : Type*} [NormedAddCommGroup E] (α β : ℝ)
    (L : Submodule ℤ E) : ℝ :=
  epsteinZeta L α ^ β / epsteinZeta L β ^ α

/-- Definitional expansion of `ZLattice.epsteinLJRatio`. -/
theorem epsteinLJRatio_def {E : Type*} [NormedAddCommGroup E] (α β : ℝ)
    (L : Submodule ℤ E) :
    epsteinLJRatio α β L = epsteinZeta L α ^ β / epsteinZeta L β ^ α :=
  rfl

/-- `ZLattice.epsteinLJRatio` is always nonnegative. -/
theorem epsteinLJRatio_nonneg {E : Type*} [NormedAddCommGroup E] (α β : ℝ)
    (L : Submodule ℤ E) :
    0 ≤ epsteinLJRatio α β L :=
  div_nonneg (Real.rpow_nonneg (epsteinZeta_nonneg L α) _)
    (Real.rpow_nonneg (epsteinZeta_nonneg L β) _)

/-- Scale invariance of `ZLattice.epsteinLJRatio` under nonzero real dilations `c • L`. -/
@[simp]
theorem epsteinLJRatio_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    epsteinLJRatio α β (c • L) = epsteinLJRatio α β L := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hscale_ne : |c| ^ (-α * β) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  have hexp : (-β) * α = -α * β := by ring
  rw [epsteinLJRatio_def, epsteinLJRatio_def, epsteinZeta_smul L hc α, epsteinZeta_smul L hc β,
    Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (epsteinZeta_nonneg L α),
    Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (epsteinZeta_nonneg L β),
    ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hc_pos.le, hexp]
  exact mul_div_mul_left _ _ hscale_ne

/-- Isometric invariance of `ZLattice.epsteinLJRatio`. -/
theorem IsIsometric.epsteinLJRatio_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (α β : ℝ) :
    epsteinLJRatio α β L = epsteinLJRatio α β M := by
  rw [epsteinLJRatio_def, epsteinLJRatio_def, ZLattice.IsIsometric.epsteinZeta_eq h α,
    ZLattice.IsIsometric.epsteinZeta_eq h β]

/-- Strict positivity of `ZLattice.epsteinLJRatio` for full lattices in positive dimension
when `finrank ℝ E < α` and `finrank ℝ E < β`. -/
theorem epsteinLJRatio_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : 0 < finrank ℝ E) {α β : ℝ}
    (hα : (finrank ℝ E : ℝ) < α) (hβ : (finrank ℝ E : ℝ) < β) :
    0 < epsteinLJRatio α β L :=
  div_pos (Real.rpow_pos_of_pos (epsteinZeta_pos hdim hα) _)
    (Real.rpow_pos_of_pos (epsteinZeta_pos hdim hβ) _)

/-- Bétermin's spectral function `H(t) = (1 / 2) * π ^ (-t / 2) * Γ(t / 2) * t`. -/
noncomputable def beterminH (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.pi ^ (-t / 2) * Real.Gamma (t / 2) * t

/-- Definitional expansion of `ZLattice.beterminH`. -/
theorem beterminH_def (t : ℝ) :
    beterminH t = (1 / 2 : ℝ) * Real.pi ^ (-t / 2) * Real.Gamma (t / 2) * t :=
  rfl

/-- For `0 < t`, `beterminH t = π ^ (-t / 2) * Γ(t / 2 + 1)`. -/
theorem beterminH_eq_gamma_add_one {t : ℝ} (ht : 0 < t) :
    beterminH t = Real.pi ^ (-t / 2) * Real.Gamma (t / 2 + 1) := by
  rw [beterminH_def, Real.Gamma_add_one (half_pos ht).ne']
  ring

private lemma beterminH_two_mul_succ (m : ℕ) :
    beterminH (2 * ((m : ℝ) + 1)) = ((m + 1)! : ℝ) / Real.pi ^ (m + 1) := by
  have ht : 0 < 2 * ((m : ℝ) + 1) := by positivity
  rw [beterminH_eq_gamma_add_one ht]
  have hdiv : 2 * ((m : ℝ) + 1) / 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hdiv, Real.Gamma_nat_eq_factorial (m + 1)]
  have hneg : -(2 * ((m : ℝ) + 1)) / 2 = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hneg, Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast, inv_mul_eq_div]

private lemma beterminH_two_mul_add_one (k : ℕ) :
    beterminH (2 * (k : ℝ) + 1) =
      (((2 * k - 1 : ℕ)‼ * (2 * k + 1) : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) * Real.pi ^ k) := by
  have hdiv : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
  have hpow : Real.pi ^ (-(2 * (k : ℝ) + 1) / 2) * Real.sqrt Real.pi = (Real.pi ^ k)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos,
      show -(2 * (k : ℝ) + 1) / 2 + 1 / 2 = -(k : ℝ) by ring,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast]
  rw [beterminH_def, hdiv, Real.Gamma_nat_add_half k]
  calc
    (1 / 2 : ℝ) * Real.pi ^ (-(2 * (k : ℝ) + 1) / 2) *
        ((2 * k - 1 : ℕ)‼ * Real.sqrt Real.pi / 2 ^ k) * (2 * (k : ℝ) + 1)
        = (Real.pi ^ (-(2 * (k : ℝ) + 1) / 2) * Real.sqrt Real.pi) *
            ((2 * k - 1 : ℕ)‼ * (2 * (k : ℝ) + 1) / (2 * 2 ^ k)) := by ring
    _ = ((Real.pi ^ k)⁻¹) *
          ((((2 * k - 1 : ℕ)‼ * (2 * k + 1) : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
          push_cast; rw [hpow, pow_succ']
    _ = (((2 * k - 1 : ℕ)‼ * (2 * k + 1) : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) * Real.pi ^ k) := by
          rw [inv_mul_eq_div, div_div]

/-- Exact evaluation `beterminH 3 = 3 / (4 * π)`. -/
theorem beterminH_three : beterminH 3 = 3 / (4 * Real.pi) := by
  have h := beterminH_two_mul_add_one 1; norm_num [Nat.doubleFactorial] at h; exact h

/-- Exact evaluation `beterminH 4 = 2 / π²`. -/
theorem beterminH_four : beterminH 4 = 2 / Real.pi ^ 2 := by
  have h := beterminH_two_mul_succ 1; norm_num [Nat.factorial] at h; exact h

/-- Exact evaluation `beterminH 5 = 15 / (8 * π²)`. -/
theorem beterminH_five : beterminH 5 = 15 / (8 * Real.pi ^ 2) := by
  have h := beterminH_two_mul_add_one 2; norm_num [Nat.doubleFactorial] at h; exact h

/-- Exact evaluation `beterminH 6 = 6 / π³`. -/
theorem beterminH_six : beterminH 6 = 6 / Real.pi ^ 3 := by
  have h := beterminH_two_mul_succ 2; norm_num [Nat.factorial] at h; exact h

/-- Exact evaluation `beterminH 7 = 105 / (16 * π³)`. -/
theorem beterminH_seven : beterminH 7 = 105 / (16 * Real.pi ^ 3) := by
  have h := beterminH_two_mul_add_one 3; norm_num [Nat.doubleFactorial] at h; exact h

/-- Strict spectral comparison `beterminH 4 < beterminH 3`. -/
theorem beterminH_four_lt_three : beterminH 4 < beterminH 3 := by
  rw [beterminH_four, beterminH_three, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- Strict spectral comparison `beterminH 5 < beterminH 4`. -/
theorem beterminH_five_lt_four : beterminH 5 < beterminH 4 := by
  rw [beterminH_five, beterminH_four, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Strict spectral comparison `beterminH 5 < beterminH 3`. -/
theorem beterminH_five_lt_three : beterminH 5 < beterminH 3 :=
  beterminH_five_lt_four.trans beterminH_four_lt_three

/-- Strict spectral comparison `beterminH 6 < beterminH 4`. -/
theorem beterminH_six_lt_four : beterminH 6 < beterminH 4 := by
  rw [beterminH_six, beterminH_four, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three] : (6 : ℝ) < 2 * Real.pi)
    (sq_pos_of_pos Real.pi_pos)
  linarith

/-- Strict spectral comparison `beterminH 6 < beterminH 3`. -/
theorem beterminH_six_lt_three : beterminH 6 < beterminH 3 :=
  beterminH_six_lt_four.trans beterminH_four_lt_three

/-- Strict spectral comparison `beterminH 7 < beterminH 3`. -/
theorem beterminH_seven_lt_three : beterminH 7 < beterminH 3 := by
  rw [beterminH_seven, beterminH_three, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi2 : (35 : ℝ) < 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [Real.pi_pos]

end LennardJonesBetermin

end ZLattice

end
