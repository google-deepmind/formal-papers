module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Gleason Parts, Schwarz–Pick Distance Bounds, Hardy Boundary Values, and Boundary Characters

This module develops the Gelfand–Gleason metric geometry and boundary Hardy factorization theory of
the bounded holomorphic Banach algebra $H^\infty_b(\mathbb{D})$ (`Complex.HInftyBanachAlg` on
`Metric.ball (0 : ℂ) 1`),

1. **Gleason metric, Gleason parts, and the trivial Gleason locus** (`Complex.gleasonDist`,
   `Complex.InSameGleasonPart`, `Complex.trivialGleasonLocus`): the dual unit-ball distance
   $\rho_G(\varphi, \psi) = \sup_{\|f\| \le 1} \|\varphi(f) - \psi(f)\|$ on
   $\mathfrak{M}(H^\infty_b(\mathbb{D}))$, its unconditional metric laws (`0 ≤ ρ_G ≤ 2`, identity
   of indiscernibles, symmetry, triangle inequality), the Gleason-part relation
   $\rho_G(\varphi, \psi) < 2$, and the singleton-part locus $X_{\mathrm{triv}}$.
2. **Schwarz–Pick Gleason distance bound and boundary fiber separation**
   (`Complex.norm_sub_le_one_add_pseudoHyperbolicExpr`, `Complex.gleasonDist_evalCharacter_le`,
   `Complex.inSameGleasonPart_evalCharacter`, `Complex.evalCharacter_notMem_trivialGleasonLocus`,
   `Complex.exists_character_hInftyCoord_eq`, `Complex.exists_gleasonDist_eq_two`): the inequality
   $\|a - b\| \le 1 + \rho_{\mathrm{ph}}(a, b)$ on $\mathbb{D}$, Schwarz–Pick radial contraction
   giving $\rho_G(\delta_z, \delta_w) \le 1 + \rho_{\mathrm{ph}}(z, w) < 2$ so all interior point
   evaluations belong to a single non-trivial Gleason part outside $X_{\mathrm{triv}}$, and Krull
   maximal-ideal characters in the boundary fibers over $\pm 1$ at Gleason distance $2$.
3. **Radial Hardy boundary values, inner and outer elements, and finite Blaschke products**
   (`Complex.HasRadialBoundaryLimitAt`, `Complex.radialBoundaryValue`, `Complex.IsInnerElement`,
   `Complex.IsOuterElement`, `Complex.finiteBlaschkeHInfty`,
   `Complex.isInnerElement_finiteBlaschkeHInfty`, `Complex.isOuterElement_one_add_half_coord`):
   radial limits along $r \to 1^-$ at $r e^{2\pi i t}$ ($t \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$
   with normalized Haar probability measure `volume`), inner elements ($1$, unimodular constants,
   `hInftyCoord`, products, and all unit-disc finite Blaschke products, vs `0`), and outer elements
   (non-zero constants and $1 + z/2$ proved via Jensen's circle-average formula, vs `0` and
   `hInftyCoord`).
4. **Boundary ultrafilter characters**
   (`Complex.boundaryUltrafilterLimit`, `Complex.boundaryUltrafilterCharacter`,
   `Complex.exists_ultrafilter_le_ae_unitAddCircle`,
   `Complex.norm_boundaryUltrafilterCharacter_of_isInnerElement`): Gelfand characters induced by
   ultrafilters refining the co-null filter of $\mathbb{T}$ from a.e. radial boundary limits,
   together with unimodularity of inner elements on every boundary ultrafilter character.

## Main declarations

- `Complex.gleasonDist`, `Complex.InSameGleasonPart`, `Complex.trivialGleasonLocus`,
  `Complex.gleasonDist_nonneg`, `Complex.gleasonDist_le_two`, `Complex.gleasonDist_self`,
  `Complex.gleasonDist_comm`, `Complex.gleasonDist_triangle`, `Complex.gleasonDist_eq_zero_iff`.
- `Complex.norm_sub_le_one_add_pseudoHyperbolicExpr`, `Complex.gleasonDist_evalCharacter_le`,
  `Complex.gleasonDist_evalCharacter_lt_two`, `Complex.inSameGleasonPart_evalCharacter`,
  `Complex.evalCharacter_notMem_trivialGleasonLocus`,
  `Complex.not_isUnit_hInftyCoord_sub_of_norm_eq_one`, `Complex.exists_character_hInftyCoord_eq`,
  `Complex.exists_gleasonDist_eq_two`, `Complex.exists_not_inSameGleasonPart`.
- `Complex.HasRadialBoundaryLimitAt`, `Complex.radialBoundaryValue`, `Complex.IsInnerElement`,
  `Complex.IsOuterElement`, `Complex.finiteBlaschkeHInfty`,
  `Complex.isInnerElement_one`, `Complex.isInnerElement_algebraMap`,
  `Complex.isInnerElement_hInftyCoord`, `Complex.not_isInnerElement_zero`,
  `Complex.IsInnerElement.mul`, `Complex.isInnerElement_finiteBlaschkeHInfty`,
  `Complex.isOuterElement_algebraMap`, `Complex.isOuterElement_one`,
  `Complex.isOuterElement_one_add_half_coord`, `Complex.not_isOuterElement_zero`,
  `Complex.not_isOuterElement_hInftyCoord`, `Complex.isUnit_one_add_half_coord`.
- `Complex.exists_ultrafilter_le_ae_unitAddCircle`, `Complex.boundaryUltrafilterLimit`,
  `Complex.tendsto_boundaryUltrafilterLimit`, `Complex.norm_boundaryUltrafilterLimit_le`,
  `Complex.boundaryUltrafilterCharacter`,
  `Complex.norm_boundaryUltrafilterCharacter_of_isInnerElement`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory BoundedContinuousFunction WeakDual Ideal
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Gleason metric, Gleason parts, and the trivial Gleason locus -/

section GleasonMetricAndParts

/-- The *Gleason distance* $\rho_G(\varphi, \psi) := \sup_{\|f\| \le 1} \|\varphi(f) - \psi(f)\|$
between two Gelfand characters $\varphi, \psi \in \mathfrak{M}(H^\infty_b(B(0, 1)))$. -/
noncomputable def gleasonDist (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) : ℝ :=
  sSup {‖φ f - ψ f‖ | (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (_ : ‖f‖ ≤ 1)}

/-- Explicit supremum formula for `Complex.gleasonDist`. -/
theorem gleasonDist_def (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    gleasonDist φ ψ =
      sSup {‖φ f - ψ f‖ | (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (_ : ‖f‖ ≤ 1)} := rfl

/-- Two Gelfand characters $\varphi, \psi \in \mathfrak{M}(H^\infty_b(B(0, 1)))$ *belong to the
same Gleason part* if their Gleason distance satisfies $\rho_G(\varphi, \psi) < 2$. -/
def InSameGleasonPart (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) : Prop :=
  gleasonDist φ ψ < 2

/-- Explicit propositional formula for `Complex.InSameGleasonPart`. -/
theorem inSameGleasonPart_def (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    InSameGleasonPart φ ψ = (gleasonDist φ ψ < 2) := rfl

/-- Definitional characterization of `Complex.InSameGleasonPart`. -/
@[simp, grind =]
theorem inSameGleasonPart_iff {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))} :
    InSameGleasonPart φ ψ ↔ gleasonDist φ ψ < 2 := Iff.rfl

/-- The *trivial Gleason locus* $X_{\mathrm{triv}} \subseteq \mathfrak{M}(H^\infty_b(B(0, 1)))$
consisting of all characters whose Gleason part is a singleton. -/
def trivialGleasonLocus : Set (characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :=
  {φ | ∀ ψ, InSameGleasonPart φ ψ → ψ = φ}

/-- Explicit set-builder formula for `Complex.trivialGleasonLocus`. -/
theorem trivialGleasonLocus_def :
    trivialGleasonLocus =
      {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) |
        ∀ ψ, InSameGleasonPart φ ψ → ψ = φ} := rfl

/-- Membership characterization for `Complex.trivialGleasonLocus`. -/
@[simp, grind =]
theorem mem_trivialGleasonLocus_iff {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))} :
    φ ∈ trivialGleasonLocus ↔ ∀ ψ, InSameGleasonPart φ ψ → ψ = φ := Iff.rfl

private lemma bddAbove_gleasonDist_set
    (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    BddAbove {‖φ f - ψ f‖ | (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (_ : ‖f‖ ≤ 1)} := by
  refine ⟨2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  calc ‖φ f - ψ f‖ ≤ ‖φ f‖ + ‖ψ f‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_character_apply_le φ f) (norm_character_apply_le ψ f)
    _ ≤ 1 + 1 := add_le_add hf hf
    _ = 2 := one_add_one_eq_two

private lemma zero_mem_gleasonDist_set
    (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    (0 : ℝ) ∈ {‖φ f - ψ f‖ | (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (_ : ‖f‖ ≤ 1)} :=
  ⟨0, by simp, by simp⟩

private lemma nonempty_gleasonDist_set
    (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    {‖φ f - ψ f‖ | (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (_ : ‖f‖ ≤ 1)}.Nonempty :=
  ⟨0, zero_mem_gleasonDist_set φ ψ⟩

/-- Pointwise bound $\|\varphi(f) - \psi(f)\| \le \rho_G(\varphi, \psi)$ for every $f \in
H^\infty_b(B(0, 1))$ in the closed unit ball $\|f\| \le 1$. -/
theorem norm_sub_le_gleasonDist (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : ‖f‖ ≤ 1) :
    ‖φ f - ψ f‖ ≤ gleasonDist φ ψ :=
  le_csSup (bddAbove_gleasonDist_set φ ψ) ⟨f, hf, rfl⟩

/-- Scaling bound $\|\varphi(f) - \psi(f)\| \le \rho_G(\varphi, \psi) \|f\|$ for arbitrary
$f \in H^\infty_b(B(0, 1))$. -/
theorem norm_sub_le_gleasonDist_mul_norm
    (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖φ f - ψ f‖ ≤ gleasonDist φ ψ * ‖f‖ := by
  set M : ℝ := ‖f‖
  rcases eq_or_ne M 0 with hf0 | hf0
  · have hfn : ‖f‖ = 0 := hf0
    rw [hf0, mul_zero, norm_eq_zero.mp hfn, map_zero, map_zero, sub_self, norm_zero]
  · have hpos : 0 < M := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let g : HInftyBanachAlg (ball (0 : ℂ) 1) := ((M : ℂ)⁻¹) • f
    have hg_norm : ‖g‖ ≤ 1 := by
      change ‖((M : ℂ)⁻¹) • f‖ ≤ 1
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle := norm_sub_le_gleasonDist φ ψ hg_norm
    have hmap : ‖φ g - ψ g‖ = M⁻¹ * ‖φ f - ψ f‖ := by
      dsimp [g]
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, norm_inv,
        Complex.norm_of_nonneg hpos.le]
    rw [hmap, inv_mul_le_iff₀ hpos, mul_comm] at hle
    exact hle

/-- Nonnegativity $0 \le \rho_G(\varphi, \psi)$ of the Gleason distance. -/
theorem gleasonDist_nonneg (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    0 ≤ gleasonDist φ ψ :=
  le_csSup (bddAbove_gleasonDist_set φ ψ) (zero_mem_gleasonDist_set φ ψ)

/-- Universal upper bound $\rho_G(\varphi, \psi) \le 2$ on the Gleason distance. -/
theorem gleasonDist_le_two (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    gleasonDist φ ψ ≤ 2 := by
  refine csSup_le (nonempty_gleasonDist_set φ ψ) ?_
  rintro _ ⟨f, hf, rfl⟩
  calc ‖φ f - ψ f‖ ≤ ‖φ f‖ + ‖ψ f‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_character_apply_le φ f) (norm_character_apply_le ψ f)
    _ ≤ 1 + 1 := add_le_add hf hf
    _ = 2 := one_add_one_eq_two

/-- Self-distance vanishes: $\rho_G(\varphi, \varphi) = 0$. -/
@[simp]
theorem gleasonDist_self (φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    gleasonDist φ φ = 0 := by
  refine le_antisymm (csSup_le (nonempty_gleasonDist_set φ φ) ?_) (gleasonDist_nonneg φ φ)
  rintro _ ⟨f, _, rfl⟩
  simp

/-- Symmetry $\rho_G(\varphi, \psi) = \rho_G(\psi, \varphi)$ of the Gleason distance. -/
theorem gleasonDist_comm (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    gleasonDist φ ψ = gleasonDist ψ φ := by
  rw [gleasonDist_def, gleasonDist_def]
  congr 1
  ext x
  exact ⟨fun ⟨f, hf, hx⟩ ↦ ⟨f, hf, hx ▸ norm_sub_rev (ψ f) (φ f)⟩,
    fun ⟨f, hf, hx⟩ ↦ ⟨f, hf, hx ▸ norm_sub_rev (φ f) (ψ f)⟩⟩

/-- Triangle inequality $\rho_G(\varphi, \psi) \le \rho_G(\varphi, \chi) + \rho_G(\chi, \psi)$ for
the Gleason distance. -/
theorem gleasonDist_triangle (φ χ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    gleasonDist φ ψ ≤ gleasonDist φ χ + gleasonDist χ ψ := by
  refine csSup_le (nonempty_gleasonDist_set φ ψ) ?_
  rintro _ ⟨f, hf, rfl⟩
  calc ‖φ f - ψ f‖ = ‖(φ f - χ f) + (χ f - ψ f)‖ := by ring_nf
    _ ≤ ‖φ f - χ f‖ + ‖χ f - ψ f‖ := norm_add_le _ _
    _ ≤ gleasonDist φ χ + gleasonDist χ ψ :=
      add_le_add (norm_sub_le_gleasonDist φ χ hf) (norm_sub_le_gleasonDist χ ψ hf)

/-- Identity of indiscernibles: $\rho_G(\varphi, \psi) = 0$ if and only if $\varphi = \psi$. -/
@[simp]
theorem gleasonDist_eq_zero_iff {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))} :
    gleasonDist φ ψ = 0 ↔ φ = ψ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ gleasonDist_self φ⟩
  ext f
  have hle := norm_sub_le_gleasonDist_mul_norm φ ψ f
  rw [h0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Reflexivity of `Complex.InSameGleasonPart`. -/
theorem InSameGleasonPart.refl (φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :
    InSameGleasonPart φ φ := by
  rw [inSameGleasonPart_iff, gleasonDist_self]
  exact zero_lt_two

/-- Symmetry of `Complex.InSameGleasonPart`. -/
theorem InSameGleasonPart.symm {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (h : InSameGleasonPart φ ψ) : InSameGleasonPart ψ φ := by
  rwa [inSameGleasonPart_iff, gleasonDist_comm]

end GleasonMetricAndParts

/-! ### Schwarz–Pick Gleason distance bound and boundary character separation -/

section SchwarzPickAndBoundarySeparation

/-- Elementary disc inequality $\|a - b\| \le 1 + \rho_{\mathrm{ph}}(a, b)$ for all $a, b \in
\mathbb{C}$ with $\|a\| < 1$ and $\|b\| < 1$. -/
theorem norm_sub_le_one_add_pseudoHyperbolicExpr {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖a - b‖ ≤ 1 + TauCeti.pseudoHyperbolicExpr a b := by
  set x : ℝ := ‖a - b‖
  set y : ℝ := ‖1 - starRingEnd ℂ b * a‖
  have hy_pos : 0 < y :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ha.le hb
  have hx_lt_y : x < y :=
    TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one ha hb
  have hy_lt_two : y < 2 := by
    calc y ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ b * a‖ := norm_sub_le _ _
      _ = 1 + ‖b‖ * ‖a‖ := by rw [norm_one, norm_mul, norm_conj]
      _ < 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
  change x ≤ 1 + x / y
  rw [← sub_le_iff_le_add', le_div_iff₀ hy_pos]
  have hlt : (x - 1) * y < x := by
    rcases le_or_gt y 1 with hy1 | hy1
    · have h1 : x * (y - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by linarith)
      linarith
    · have h1 : x * (y - 1) < y * (y - 1) := mul_lt_mul_of_pos_right hx_lt_y (by linarith)
      nlinarith
  exact hlt.le

/-- Schwarz–Pick Gleason distance bound: for all interior points $z, w \in B(0, 1)$,
$\rho_G(\delta_z, \delta_w) \le 1 + \rho_{\mathrm{ph}}(z, w)$. -/
theorem gleasonDist_evalCharacter_le (z w : ball (0 : ℂ) 1) :
    gleasonDist (evalCharacter z) (evalCharacter w) ≤
      1 + TauCeti.pseudoHyperbolicExpr z.val w.val := by
  refine csSup_le (nonempty_gleasonDist_set _ _) ?_
  rintro _ ⟨f, hf, rfl⟩
  simp only [evalCharacter_apply]
  have hpoint : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(t : ℂ) * f.val z - (t : ℂ) * f.val w‖ ≤ 1 + TauCeti.pseudoHyperbolicExpr z.val w.val := by
    intro t ht
    let g : ℂ → ℂ := fun u ↦ (t : ℂ) * bcfZeroExtend f.val u
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
        (differentiableOn_const (t : ℂ)).mul f.property
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun u _ ↦ by
      rw [mem_ball_zero_iff]
      dsimp [g]
      rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
      calc t * ‖bcfZeroExtend f.val u‖ ≤ t * ‖f‖ :=
            mul_le_mul_of_nonneg_left (norm_bcfZeroExtend_le_norm f u) ht.1.le
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hf ht.1.le
        _ < 1 := by linarith [ht.2]
    have hgz : ‖g z.val‖ < 1 := mem_ball_zero_iff.mp (hg_maps z.property)
    have hgw : ‖g w.val‖ < 1 := mem_ball_zero_iff.mp (hg_maps w.property)
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps z.property w.property
    have hle : ‖g z.val - g w.val‖ ≤ 1 + TauCeti.pseudoHyperbolicExpr z.val w.val :=
      (norm_sub_le_one_add_pseudoHyperbolicExpr hgz hgw).trans (add_le_add_right hsp 1)
    simpa [g, bcfZeroExtend_of_mem f.val z.property, bcfZeroExtend_of_mem f.val w.property] using
        hle
  have hlim : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) * f.val z - (t : ℂ) * f.val w‖)
      (𝓝[<] (1 : ℝ)) (𝓝 ‖(1 : ℂ) * f.val z - (1 : ℂ) * f.val w‖) :=
    (Continuous.tendsto' (by fun_prop) 1 _ rfl).mono_left nhdsWithin_le_nhds
  rw [one_mul, one_mul] at hlim
  exact le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hpoint)

/-- Strict Gleason bound $\rho_G(\delta_z, \delta_w) < 2$ for all $z, w \in B(0, 1)$. -/
theorem gleasonDist_evalCharacter_lt_two (z w : ball (0 : ℂ) 1) :
    gleasonDist (evalCharacter z) (evalCharacter w) < 2 := by
  have hph := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball z.property w.property
  exact (gleasonDist_evalCharacter_le z w).trans_lt (by linarith)

/-- Every pair of interior point-evaluation characters $\delta_z, \delta_w$ ($z, w \in B(0, 1)$)
belongs to the same Gleason part. -/
theorem inSameGleasonPart_evalCharacter (z w : ball (0 : ℂ) 1) :
    InSameGleasonPart (evalCharacter z) (evalCharacter w) :=
  gleasonDist_evalCharacter_lt_two z w

/-- No interior point-evaluation character $\delta_z$ ($z \in B(0, 1)$) belongs to the trivial
Gleason locus $X_{\mathrm{triv}}$. -/
theorem evalCharacter_notMem_trivialGleasonLocus (z : ball (0 : ℂ) 1) :
    evalCharacter z ∉ trivialGleasonLocus := by
  intro hz
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let z₁ : ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num⟩
  have h0 : evalCharacter z₀ = evalCharacter z :=
    hz (evalCharacter z₀) (inSameGleasonPart_evalCharacter z z₀)
  have h1 : evalCharacter z₁ = evalCharacter z :=
    hz (evalCharacter z₁) (inSameGleasonPart_evalCharacter z z₁)
  have heq : evalCharacter z₀ hInftyCoord = evalCharacter z₁ hInftyCoord := by rw [h0, h1]
  simp only [evalCharacter_apply, coe_hInftyCoord_apply, z₀, z₁] at heq
  norm_num at heq

/-- For every unimodular boundary point $c \in \partial B(0, 1)$ ($\|c\| = 1$), the shifted
coordinate element $z_{\mathbb{D}} - c$ is not invertible in $H^\infty_b(B(0, 1))$. -/
theorem not_isUnit_hInftyCoord_sub_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    ¬ IsUnit (hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) := by
  rintro ⟨u, hu⟩
  let B := HInftyBanachAlg (ball (0 : ℂ) 1)
  let v : B := ↑(u⁻¹)
  have hv_nonneg : 0 ≤ ‖v‖ := norm_nonneg v
  let r : ℝ := 1 - (2 * (‖v‖ + 1))⁻¹
  have hr_lt : r < 1 := sub_lt_self 1 (by positivity)
  have hr_pos : 0 < r := by
    have hle : (2 * (‖v‖ + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by linarith)
    linarith
  have hz_mem : (r : ℂ) * c ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hc, mul_one, Complex.norm_of_nonneg hr_pos.le]
    exact hr_lt
  let z : ball (0 : ℂ) 1 := ⟨(r : ℂ) * c, hz_mem⟩
  have hmul : (u : B).val z * v.val z = 1 := congrArg (fun f : B ↦ f.val z) (Units.mul_inv u)
  have hval : (u : B).val z = (r : ℂ) * c - c := by
    simpa [z, Algebra.algebraMap_eq_smul_one] using congrArg (fun f : B ↦ f.val z) hu
  have hnorm_eq : ‖(r : ℂ) * c - c‖ * ‖v.val z‖ = 1 := by
    rw [← norm_mul, ← hval, hmul, norm_one]
  have hdiff : ‖(r : ℂ) * c - c‖ = (2 * (‖v‖ + 1))⁻¹ := by
    have hrc : (r : ℂ) * c - c = -(((2 * (‖v‖ + 1))⁻¹ : ℝ) : ℂ) * c := by
      dsimp [r]; push_cast; ring
    rw [hrc, norm_mul, hc, mul_one, norm_neg, Complex.norm_of_nonneg (by positivity)]
  have hlt_one : ‖(r : ℂ) * c - c‖ * ‖v.val z‖ < 1 := by
    rw [hdiff]
    calc (2 * (‖v‖ + 1))⁻¹ * ‖v.val z‖
        ≤ (2 * (‖v‖ + 1))⁻¹ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm v.val z)
            (by positivity)
      _ < (2 * (‖v‖ + 1))⁻¹ * (2 * (‖v‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  linarith

/-- Non-emptiness of every boundary fiber: for each $c \in \partial B(0, 1)$ ($\|c\| = 1$), Krull's
maximal-ideal theorem produces a Gelfand character $\varphi \in \mathfrak{M}(H^\infty_b(B(0, 1)))$
with $\varphi(z_{\mathbb{D}}) = c$. -/
theorem exists_character_hInftyCoord_eq {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)), φ hInftyCoord = c := by
  let a := hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c
  have hnot_top : Ideal.span ({a} : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_hInftyCoord_sub_of_norm_eq_one hc
  obtain ⟨M, _, hsub⟩ := (Ideal.span ({a} : Set _)).exists_le_maximal hnot_top
  refine ⟨M.toCharacterSpace, ?_⟩
  have hzero : M.toCharacterSpace a = 0 :=
    M.toCharacterSpace_apply_eq_zero_of_mem (hsub (Ideal.subset_span (Set.mem_singleton a)))
  dsimp [a] at hzero
  rwa [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hzero

/-- Boundary characters in the fibers over $+1$ and $-1$ lie at maximal Gleason distance $2$ and
therefore belong to distinct Gleason parts. -/
theorem exists_gleasonDist_eq_two :
    ∃ φ₁ φ₂ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)),
      φ₁ hInftyCoord = 1 ∧ φ₂ hInftyCoord = -1 ∧
      gleasonDist φ₁ φ₂ = 2 ∧ ¬ InSameGleasonPart φ₁ φ₂ := by
  obtain ⟨φ₁, hφ₁⟩ := exists_character_hInftyCoord_eq (c := 1) norm_one
  obtain ⟨φ₂, hφ₂⟩ := exists_character_hInftyCoord_eq (c := -1) (by rw [norm_neg, norm_one])
  have hdist : gleasonDist φ₁ φ₂ = 2 := by
    refine le_antisymm (gleasonDist_le_two φ₁ φ₂) ?_
    have hle := norm_sub_le_gleasonDist φ₁ φ₂ norm_hInftyCoord.le
    rwa [hφ₁, hφ₂, sub_neg_eq_add, one_add_one_eq_two, Complex.norm_ofNat] at hle
  refine ⟨φ₁, φ₂, hφ₁, hφ₂, hdist, ?_⟩
  rw [inSameGleasonPart_iff, hdist]
  exact lt_irrefl 2

/-- Negative non-tautology witness for `Complex.InSameGleasonPart`: there exist characters in
$\mathfrak{M}(H^\infty_b(B(0, 1)))$ that do not belong to the same Gleason part. -/
theorem exists_not_inSameGleasonPart :
    ∃ φ₁ φ₂ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)), ¬ InSameGleasonPart φ₁ φ₂ := by
  obtain ⟨φ₁, φ₂, _, _, _, hnot⟩ := exists_gleasonDist_eq_two
  exact ⟨φ₁, φ₂, hnot⟩

end SchwarzPickAndBoundarySeparation

/-! ### Radial Hardy boundary values, inner and outer elements, and finite Blaschke products -/

section RadialBoundaryInnerAndOuter

/-- An element $f \in H^\infty_b(B(0, 1))$ *has radial boundary limit $L \in \mathbb{C}$* at
$t \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) if $f(r e^{2\pi i t}) \to L$ as
$r \to 1^-$. -/
def HasRadialBoundaryLimitAt
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (t : UnitAddCircle) (L : ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
    (𝓝[<] (1 : ℝ)) (𝓝 L)

/-- Explicit propositional formula for `Complex.HasRadialBoundaryLimitAt`. -/
theorem hasRadialBoundaryLimitAt_def
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (t : UnitAddCircle) (L : ℂ) :
    HasRadialBoundaryLimitAt f t L =
      Tendsto (fun r : ℝ ↦ bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := rfl

/-- Definitional characterization of `Complex.HasRadialBoundaryLimitAt`. -/
@[simp, grind =]
theorem hasRadialBoundaryLimitAt_iff
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L : ℂ} :
    HasRadialBoundaryLimitAt f t L ↔
      Tendsto (fun r : ℝ ↦ bcfZeroExtend f.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := Iff.rfl

/-- Canonical radial boundary value $f^*(t) := \lim_{r \to 1^-} f(r e^{2\pi i t})$ of
$f \in H^\infty_b(B(0, 1))$ at $t \in \mathbb{T}$ (returning `0` if no radial limit exists). -/
noncomputable def radialBoundaryValue
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (t : UnitAddCircle) : ℂ :=
  by classical exact if h : ∃ L : ℂ, HasRadialBoundaryLimitAt f t L then h.choose else 0

/-- Explicit formula for `Complex.radialBoundaryValue`. -/
theorem radialBoundaryValue_def (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (t : UnitAddCircle) :
    radialBoundaryValue f t =
      by classical exact if h : ∃ L : ℂ, HasRadialBoundaryLimitAt f t L then h.choose else 0 := rfl

private lemma radial_point_mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : UnitAddCircle) :
    (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1.le]
  exact hr.2

/-- Uniqueness of two radial boundary limits at the same boundary angle $t \in \mathbb{T}$. -/
theorem HasRadialBoundaryLimitAt.unique
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L₁ L₂ : ℂ}
    (h₁ : HasRadialBoundaryLimitAt f t L₁) (h₂ : HasRadialBoundaryLimitAt f t L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Uniqueness of radial boundary limits: if `HasRadialBoundaryLimitAt f t L` holds, then
`radialBoundaryValue f t = L`. -/
theorem HasRadialBoundaryLimitAt.radialBoundaryValue_eq
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L : ℂ}
    (h : HasRadialBoundaryLimitAt f t L) : radialBoundaryValue f t = L := by
  classical
  have hex : ∃ L' : ℂ, HasRadialBoundaryLimitAt f t L' := ⟨L, h⟩
  rw [radialBoundaryValue_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- If $f$ has no radial boundary limit at $t \in \mathbb{T}$, `radialBoundaryValue f t`
vanishes. -/
theorem radialBoundaryValue_of_not_exists
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle}
    (h : ¬ ∃ L : ℂ, HasRadialBoundaryLimitAt f t L) : radialBoundaryValue f t = 0 := by
  classical rw [radialBoundaryValue_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Pointwise norm contraction $\|f^*(t)\| \le \|f\|$ for the radial boundary value at every
$t \in \mathbb{T}$. -/
theorem norm_radialBoundaryValue_le_norm (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (t : UnitAddCircle) : ‖radialBoundaryValue f t‖ ≤ ‖f‖ := by
  by_cases hex : ∃ L : ℂ, HasRadialBoundaryLimitAt f t L
  · rcases hex with ⟨L, hL⟩
    rw [hL.radialBoundaryValue_eq]
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hL)
      (Eventually.of_forall fun _ ↦ norm_bcfZeroExtend_le_norm f _)
  · rw [radialBoundaryValue_of_not_exists hex, norm_zero]
    exact norm_nonneg f

/-- Every constant element $\mathrm{algebraMap}\, c \in H^\infty_b(B(0, 1))$ has radial boundary
limit $c$ everywhere on $\mathbb{T}$. -/
theorem hasRadialBoundaryLimitAt_algebraMap (c : ℂ) (t : UnitAddCircle) :
    HasRadialBoundaryLimitAt (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) t c := by
  rw [hasRadialBoundaryLimitAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [bcfZeroExtend_of_mem _ (radial_point_mem_ball hr t)]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Radial boundary value of a constant element $\mathrm{algebraMap}\, c \in H^\infty_b(B(0, 1))$
at $t \in \mathbb{T}$. -/
@[simp, grind =]
theorem radialBoundaryValue_algebraMap (c : ℂ) (t : UnitAddCircle) :
    radialBoundaryValue (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) t = c :=
  (hasRadialBoundaryLimitAt_algebraMap c t).radialBoundaryValue_eq

/-- Radial boundary limit of `1` at every $t \in \mathbb{T}$. -/
theorem hasRadialBoundaryLimitAt_one (t : UnitAddCircle) :
    HasRadialBoundaryLimitAt (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) t 1 := by
  simpa using hasRadialBoundaryLimitAt_algebraMap 1 t

/-- Radial boundary value of the unit element `1` at $t \in \mathbb{T}$. -/
@[simp, grind =]
theorem radialBoundaryValue_one (t : UnitAddCircle) :
    radialBoundaryValue (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) t = 1 :=
  (hasRadialBoundaryLimitAt_one t).radialBoundaryValue_eq

/-- Radial boundary value of the zero element `0` at $t \in \mathbb{T}$. -/
@[simp, grind =]
theorem radialBoundaryValue_zero (t : UnitAddCircle) :
    radialBoundaryValue (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) t = 0 := by
  simpa using radialBoundaryValue_algebraMap 0 t

/-- If $F : \mathbb{C} \to \mathbb{C}$ is bounded holomorphic on $B(0, 1)$ and continuous at the
boundary point $e^{2\pi i t}$, then `toHInftyBanachAlg hF` has radial boundary limit
$F(e^{2\pi i t})$ at $t \in \mathbb{T}$. -/
theorem hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F)
    {t : UnitAddCircle} (hcont : ContinuousAt F (AddCircle.toCircle t : ℂ)) :
    HasRadialBoundaryLimitAt (toHInftyBanachAlg hF) t (F (AddCircle.toCircle t : ℂ)) := by
  rw [hasRadialBoundaryLimitAt_iff]
  have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (AddCircle.toCircle t : ℂ)) := by
    have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ)) := by fun_prop
    exact (hc.tendsto' 1 (AddCircle.toCircle t : ℂ) (by simp)).mono_left nhdsWithin_le_nhds
  refine (hcont.tendsto.comp hpath).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [Function.comp_apply, bcfZeroExtend_of_mem _ (radial_point_mem_ball hr t),
    coe_toHInftyBanachAlg_apply]

/-- The coordinate element `hInftyCoord` has radial boundary limit $e^{2\pi i t}$ at every
$t \in \mathbb{T}$. -/
theorem hasRadialBoundaryLimitAt_hInftyCoord (t : UnitAddCircle) :
    HasRadialBoundaryLimitAt hInftyCoord t (AddCircle.toCircle t : ℂ) :=
  hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt isBoundedHolomorphicOn_id_ball
    continuousAt_id

/-- Radial boundary value of `Complex.hInftyCoord` at $t \in \mathbb{T}$. -/
@[simp, grind =]
theorem radialBoundaryValue_hInftyCoord (t : UnitAddCircle) :
    radialBoundaryValue hInftyCoord t = (AddCircle.toCircle t : ℂ) :=
  (hasRadialBoundaryLimitAt_hInftyCoord t).radialBoundaryValue_eq

/-- Sum rule for `Complex.HasRadialBoundaryLimitAt`. -/
theorem HasRadialBoundaryLimitAt.add
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L₁ L₂ : ℂ}
    (hf : HasRadialBoundaryLimitAt f t L₁) (hg : HasRadialBoundaryLimitAt g t L₂) :
    HasRadialBoundaryLimitAt (f + g) t (L₁ + L₂) := by
  rw [hasRadialBoundaryLimitAt_iff] at hf hg ⊢
  refine (hf.add hg).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (bcfZeroExtend_add_of_mem f g (radial_point_mem_ball hr t)).symm

/-- Scalar multiplication rule for `Complex.HasRadialBoundaryLimitAt`. -/
theorem HasRadialBoundaryLimitAt.smul (c : ℂ)
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L : ℂ}
    (hf : HasRadialBoundaryLimitAt f t L) : HasRadialBoundaryLimitAt (c • f) t (c * L) := by
  rw [hasRadialBoundaryLimitAt_iff] at hf ⊢
  refine (hf.const_mul c).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (bcfZeroExtend_smul_of_mem c f (radial_point_mem_ball hr t)).symm

/-- Product rule for `Complex.HasRadialBoundaryLimitAt`. -/
theorem HasRadialBoundaryLimitAt.mul
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L₁ L₂ : ℂ}
    (hf : HasRadialBoundaryLimitAt f t L₁) (hg : HasRadialBoundaryLimitAt g t L₂) :
    HasRadialBoundaryLimitAt (f * g) t (L₁ * L₂) := by
  rw [hasRadialBoundaryLimitAt_iff] at hf hg ⊢
  refine (hf.mul hg).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (bcfZeroExtend_mul_of_mem f g (radial_point_mem_ball hr t)).symm

/-- An element $B \in H^\infty_b(B(0, 1))$ is *inner* if $\|B\| \le 1$ and for almost every
$t \in \mathbb{T}$ (with respect to normalized Haar probability measure `volume`), $B$ admits a
unimodular radial boundary limit ($\|B^*(t)\| = 1$). -/
def IsInnerElement (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ‖B‖ ≤ 1 ∧ ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt B t L ∧ ‖L‖ = 1

/-- Explicit propositional formula for `Complex.IsInnerElement`. -/
theorem isInnerElement_def (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsInnerElement B =
      (‖B‖ ≤ 1 ∧
        ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt B t L ∧ ‖L‖ = 1) := rfl

/-- Definitional characterization of `Complex.IsInnerElement`. -/
@[simp, grind =]
theorem isInnerElement_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsInnerElement B ↔
      ‖B‖ ≤ 1 ∧
        ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt B t L ∧ ‖L‖ = 1 := Iff.rfl

/-- Every inner element satisfies $\|B\| \le 1$. -/
theorem IsInnerElement.norm_le_one {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsInnerElement B) : ‖B‖ ≤ 1 := hB.1

/-- Every inner element has exact supremum norm $\|B\| = 1$. -/
theorem IsInnerElement.norm_eq_one {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsInnerElement B) : ‖B‖ = 1 := by
  refine le_antisymm hB.1 ?_
  obtain ⟨t, L, hL, hnorm⟩ := hB.2.exists
  calc (1 : ℝ) = ‖L‖ := hnorm.symm
    _ = ‖radialBoundaryValue B t‖ := by rw [hL.radialBoundaryValue_eq]
    _ ≤ ‖B‖ := norm_radialBoundaryValue_le_norm B t

/-- Every unimodular constant $c \in \mathbb{C}$ ($\|c\| = 1$) gives an inner element in
$H^\infty_b(B(0, 1))$. -/
theorem isInnerElement_algebraMap {c : ℂ} (hc : ‖c‖ = 1) :
    IsInnerElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) := by
  refine ⟨?_, Eventually.of_forall fun t ↦ ⟨c, hasRadialBoundaryLimitAt_algebraMap c t, hc⟩⟩
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, hc, one_mul, norm_one_hInftyBanachAlg_ball]

/-- The multiplicative unit `1` is an inner element of $H^\infty_b(B(0, 1))$. -/
theorem isInnerElement_one : IsInnerElement (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  simpa using isInnerElement_algebraMap (c := 1) norm_one

/-- The coordinate element `hInftyCoord` ($z \mapsto z$) is an inner element of
$H^\infty_b(B(0, 1))$. -/
theorem isInnerElement_hInftyCoord : IsInnerElement hInftyCoord :=
  ⟨norm_hInftyCoord.le, Eventually.of_forall fun t ↦
    ⟨(AddCircle.toCircle t : ℂ), hasRadialBoundaryLimitAt_hInftyCoord t, Circle.norm_coe _⟩⟩

/-- Negative non-tautology witness: the zero element `0` is not inner in $H^\infty_b(B(0, 1))$. -/
theorem not_isInnerElement_zero : ¬ IsInnerElement (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  intro h0
  have h1 := h0.norm_eq_one
  rw [norm_zero] at h1
  exact zero_ne_one h1

/-- Inner elements of $H^\infty_b(B(0, 1))$ are closed under multiplication. -/
theorem IsInnerElement.mul {B₁ B₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h₁ : IsInnerElement B₁) (h₂ : IsInnerElement B₂) : IsInnerElement (B₁ * B₂) := by
  refine ⟨(norm_mul_le B₁ B₂).trans (by nlinarith [h₁.1, h₂.1, norm_nonneg B₂]), ?_⟩
  filter_upwards [h₁.2, h₂.2] with t ⟨L₁, hL₁, hn₁⟩ ⟨L₂, hL₂, hn₂⟩
  exact ⟨L₁ * L₂, hL₁.mul hL₂, by rw [norm_mul, hn₁, hn₂, one_mul]⟩

/-- Every finite Blaschke product `Complex.blaschkeProduct u A` with zeros in $B(0, 1)$ satisfies
`IsBoundedHolomorphicOn` on $B(0, 1)$. -/
theorem isBoundedHolomorphicOn_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (blaschkeProduct u A) :=
  ⟨differentiableOn_blaschkeProduct_ball u (isUnitDiscBlaschkeZeros_iff.mpr hA), 1, zero_le_one,
    fun _ hz ↦ norm_blaschkeProduct_le_one u (isUnitDiscBlaschkeZeros_iff.mpr hA) hz⟩

/-- Bundled finite Blaschke product in $H^\infty_b(B(0, 1))$ associated to $u \in S^1$ and a
multiset $A$ of zeros in $B(0, 1)$. -/
noncomputable def finiteBlaschkeHInfty (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg (isBoundedHolomorphicOn_blaschkeProduct u hA)

/-- Explicit definition of `Complex.finiteBlaschkeHInfty`. -/
theorem finiteBlaschkeHInfty_def (u : Circle) {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1) :
    finiteBlaschkeHInfty u hA =
      toHInftyBanachAlg (isBoundedHolomorphicOn_blaschkeProduct u hA) := rfl

/-- Pointwise evaluation of `Complex.finiteBlaschkeHInfty` on $B(0, 1)$. -/
@[simp, grind =]
theorem coe_finiteBlaschkeHInfty_apply (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) (z : ball (0 : ℂ) 1) :
    (finiteBlaschkeHInfty u hA).val z = blaschkeProduct u A z.val := rfl

/-- Every bundled finite Blaschke product in $H^\infty_b(B(0, 1))$ is an inner element. -/
theorem isInnerElement_finiteBlaschkeHInfty (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) : IsInnerElement (finiteBlaschkeHInfty u hA) := by
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  refine ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦
    norm_blaschkeProduct_le_one u hA' z.property, Eventually.of_forall fun t ↦ ?_⟩
  have hmem : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hsph : (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hcont : ContinuousAt (blaschkeProduct u A) (AddCircle.toCircle t : ℂ) :=
    (analyticOnNhd_blaschkeProduct_closedBall u hA' _ hmem).continuousAt
  exact ⟨blaschkeProduct u A (AddCircle.toCircle t : ℂ),
    hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
      (isBoundedHolomorphicOn_blaschkeProduct u hA) hcont,
    norm_blaschkeProduct_eq_one u hA' hsph⟩

/-- An element $v \in H^\infty_b(B(0, 1))$ is *outer* if $v(z) \ne 0$ for every $z \in B(0, 1)$,
$v$ has non-zero radial boundary limits a.e. on $\mathbb{T}$, $\log \|v^*\|$ is integrable with
respect to normalized Haar probability measure `volume` on $\mathbb{T}$, and Jensen's extremal
mean-value identity $\log \|v(0)\| = \int_{\mathbb{T}} \log \|v^*(t)\|\, d\mu_{\mathbb{T}}(t)$
holds. -/
def IsOuterElement (v : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  (∀ z : ball (0 : ℂ) 1, v.val z ≠ 0) ∧
    (∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt v t L) ∧
    (∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue v t ≠ 0) ∧
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) volume ∧
    Real.log ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue v t‖ ∂volume

/-- Explicit propositional formula for `Complex.IsOuterElement`. -/
theorem isOuterElement_def (v : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsOuterElement v =
      ((∀ z : ball (0 : ℂ) 1, v.val z ≠ 0) ∧
        (∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt v t L) ∧
        (∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue v t ≠ 0) ∧
        Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) volume ∧
        Real.log ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
          ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue v t‖ ∂volume) := rfl

/-- Definitional characterization of `Complex.IsOuterElement`. -/
@[simp, grind =]
theorem isOuterElement_iff {v : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsOuterElement v ↔
      (∀ z : ball (0 : ℂ) 1, v.val z ≠ 0) ∧
        (∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt v t L) ∧
        (∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue v t ≠ 0) ∧
        Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) volume ∧
        Real.log ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
          ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue v t‖ ∂volume := Iff.rfl

/-- Every outer element is nowhere vanishing on the open unit disc $B(0, 1)$. -/
theorem IsOuterElement.apply_ne_zero {v : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv : IsOuterElement v) (z : ball (0 : ℂ) 1) : v.val z ≠ 0 := hv.1 z

/-- Negative non-tautology witness: the zero element `0` is not outer in $H^\infty_b(B(0, 1))$. -/
theorem not_isOuterElement_zero : ¬ IsOuterElement (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  fun h0 ↦ h0.apply_ne_zero ⟨0, mem_ball_self zero_lt_one⟩ rfl

/-- Negative non-tautology witness: the coordinate element `hInftyCoord` ($z \mapsto z$) is inner
yet not outer because it vanishes at $0 \in B(0, 1)$. -/
theorem not_isOuterElement_hInftyCoord : ¬ IsOuterElement hInftyCoord :=
  fun hz ↦ hz.apply_ne_zero ⟨0, mem_ball_self zero_lt_one⟩ rfl

/-- Every non-zero constant $\mathrm{algebraMap}\, c$ ($c \ne 0$) is an outer element of
$H^\infty_b(B(0, 1))$. -/
theorem isOuterElement_algebraMap {c : ℂ} (hc : c ≠ 0) :
    IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) := by
  refine ⟨fun z ↦ by simpa [Algebra.algebraMap_eq_smul_one] using hc,
    Eventually.of_forall fun t ↦ ⟨c, hasRadialBoundaryLimitAt_algebraMap c t⟩,
    Eventually.of_forall fun t ↦ by rw [radialBoundaryValue_algebraMap]; exact hc,
    by simp only [radialBoundaryValue_algebraMap]; exact integrable_const _, ?_⟩
  have hfun : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue
      (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c) t‖) =
      fun _ ↦ Real.log ‖c‖ := funext fun t ↦ by rw [radialBoundaryValue_algebraMap]
  rw [hfun, integral_const, probReal_univ, one_smul]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The multiplicative unit `1` is an outer element of $H^\infty_b(B(0, 1))$. -/
theorem isOuterElement_one : IsOuterElement (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  simpa using isOuterElement_algebraMap one_ne_zero

/-- The element $1 + \frac{1}{2} z_{\mathbb{D}}$ is invertible in $H^\infty_b(B(0, 1))$. -/
theorem isUnit_one_add_half_coord : IsUnit (1 + (1 / 2 : ℂ) • hInftyCoord) := by
  have hnorm : ‖-((1 / 2 : ℂ) • hInftyCoord)‖ < 1 := by
    rw [norm_neg, norm_smul, norm_hInftyCoord, mul_one, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have hu := isUnit_one_sub_of_norm_lt_one hnorm
  rwa [sub_neg_eq_add] at hu

/-- Non-constant positive witness: the disc unit $1 + \frac{1}{2} z_{\mathbb{D}} \in
H^\infty_b(B(0, 1))$ is an outer element (proved unconditionally via Jensen's circle-average
formula for $z \mapsto 1 + z / 2$ on $\overline{B}(0, 1)$). -/
theorem isOuterElement_one_add_half_coord :
    IsOuterElement (1 + (1 / 2 : ℂ) • hInftyCoord) := by
  let v : HInftyBanachAlg (ball (0 : ℂ) 1) := 1 + (1 / 2 : ℂ) • hInftyCoord
  let g : ℂ → ℂ := fun z ↦ 1 + (1 / 2 : ℂ) * z
  have hg_ne : ∀ z ∈ closedBall (0 : ℂ) |1|, g z ≠ 0 := fun z hz h0 ↦ by
    rw [abs_one, mem_closedBall_zero_iff] at hz
    have hnorm : ‖(1 / 2 : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]; linarith
    have h1 : (1 : ℝ) ≤ ‖g z‖ + ‖(1 / 2 : ℂ) * z‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖g z - (1 / 2 : ℂ) * z‖ := by congr 1; dsimp [g]; ring
        _ ≤ ‖g z‖ + ‖(1 / 2 : ℂ) * z‖ := norm_sub_le _ _
    rw [h0, norm_zero, zero_add] at h1
    linarith
  have hrad : ∀ t : UnitAddCircle, HasRadialBoundaryLimitAt v t (g (AddCircle.toCircle t : ℂ)) :=
    fun t ↦ (hasRadialBoundaryLimitAt_one t).add
      ((hasRadialBoundaryLimitAt_hInftyCoord t).smul (1 / 2 : ℂ))
  have hrad_val : ∀ t : UnitAddCircle, radialBoundaryValue v t = g (AddCircle.toCircle t : ℂ) :=
    fun t ↦ (hrad t).radialBoundaryValue_eq
  have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) |1|) := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have havg : Real.circleAverage (fun x ↦ Real.log ‖g x‖) 0 1 = 0 := by
    rw [hg_an.circleAverage_log_norm_of_ne_zero hg_ne]
    simp [g]
  let h : UnitAddCircle → ℝ := fun t ↦ Real.log ‖g (AddCircle.toCircle t : ℂ)‖
  have hcont_h : Continuous h := by
    refine Continuous.log (continuous_norm.comp (by dsimp [g]; fun_prop)) fun t ↦ ?_
    exact norm_ne_zero_iff.mpr (hg_ne _ (by rw [abs_one, mem_closedBall_zero_iff, Circle.norm_coe]))
  have hint_eq : ∫ b : UnitAddCircle, h b = Real.circleAverage (fun x ↦ Real.log ‖g x‖) 0 1 := by
    rw [← UnitAddCircle.intervalIntegral_preimage 0 h, zero_add]
    have hsub : ∀ a : ℝ, h (a : UnitAddCircle) =
        Real.log ‖g (circleMap 0 1 (2 * Real.pi * a))‖ := fun a ↦ by
      dsimp [h]
      rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circleMap_zero,
        Complex.ofReal_one, one_mul]
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖g (circleMap 0 1 θ)‖)
        Real.two_pi_pos.ne', mul_zero, mul_one, Real.circleAverage_def, smul_eq_mul]
  have hfun_eq : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) = h :=
    funext fun t ↦ by dsimp [h]; rw [hrad_val]
  refine ⟨fun z ↦ ?_, Eventually.of_forall fun t ↦ ⟨_, hrad t⟩,
    Eventually.of_forall fun t ↦ ?_, ?_, ?_⟩
  · have hvz : v.val z = g z.val := by simp [v, g]
    rw [hvz]
    exact hg_ne z.val (by rw [abs_one]; exact ball_subset_closedBall z.property)
  · rw [hrad_val]
    exact hg_ne _ (by rw [abs_one, mem_closedBall_zero_iff, Circle.norm_coe])
  · rw [hfun_eq]
    exact hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  · rw [hfun_eq]
    have hv0 : v.val ⟨0, mem_ball_self zero_lt_one⟩ = 1 := by simp [v]
    rw [hv0, norm_one, Real.log_one]
    exact (hint_eq.trans havg).symm

end RadialBoundaryInnerAndOuter

/-! ### Boundary ultrafilter characters -/

section BoundaryUltrafilters


/-- Unconditional existence of an ultrafilter $\mathcal{U}$ on $\mathbb{T}$ (`UnitAddCircle`)
refining the co-null (`ae volume`) filter of normalized Haar probability measure. -/
theorem exists_ultrafilter_le_ae_unitAddCircle :
    ∃ U : Ultrafilter UnitAddCircle, (U : Filter UnitAddCircle) ≤ ae volume :=
  ⟨Ultrafilter.of (ae (volume : Measure UnitAddCircle)), Ultrafilter.of_le _⟩

/-- Ultrafilter limit $\lim_{t \to \mathcal{U}} f^*(t)$ of the radial boundary values of
$f \in H^\infty_b(B(0, 1))$ along an ultrafilter $\mathcal{U}$ on $\mathbb{T}$. -/
noncomputable def boundaryUltrafilterLimit
    (U : Ultrafilter UnitAddCircle) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : ℂ :=
  limUnder (U : Filter UnitAddCircle) (radialBoundaryValue f)

/-- Explicit formula for `Complex.boundaryUltrafilterLimit`. -/
theorem boundaryUltrafilterLimit_def
    (U : Ultrafilter UnitAddCircle) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    boundaryUltrafilterLimit U f = limUnder (U : Filter UnitAddCircle) (radialBoundaryValue f) :=
  rfl

/-- Compactness of $\overline{B}(0, \|f\|) \subseteq \mathbb{C}$ guarantees that
`radialBoundaryValue f` converges along every ultrafilter $\mathcal{U}$ on $\mathbb{T}$ to
`boundaryUltrafilterLimit U f`. -/
theorem tendsto_boundaryUltrafilterLimit
    (U : Ultrafilter UnitAddCircle) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Tendsto (radialBoundaryValue f) (U : Filter UnitAddCircle)
      (𝓝 (boundaryUltrafilterLimit U f)) := by
  have hmem : closedBall (0 : ℂ) ‖f‖ ∈
      Filter.map (radialBoundaryValue f) (U : Filter UnitAddCircle) := by
    rw [Filter.mem_map]
    refine Filter.univ_mem' fun t ↦ ?_
    change radialBoundaryValue f t ∈ closedBall (0 : ℂ) ‖f‖
    rw [mem_closedBall_zero_iff]
    exact norm_radialBoundaryValue_le_norm f t
  have hcomp : IsCompact (closedBall (0 : ℂ) ‖f‖) := ProperSpace.isCompact_closedBall 0 ‖f‖
  obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds (U.map (radialBoundaryValue f))
    (Filter.le_principal_iff.mpr hmem)
  have htend : Tendsto (radialBoundaryValue f) (U : Filter UnitAddCircle) (𝓝 z) := hz
  rwa [boundaryUltrafilterLimit_def, htend.limUnder_eq]

/-- Pointwise norm contraction $\|\lim_{\mathcal{U}} f^*\| \le \|f\|$ for
`Complex.boundaryUltrafilterLimit`. -/
theorem norm_boundaryUltrafilterLimit_le
    (U : Ultrafilter UnitAddCircle) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖boundaryUltrafilterLimit U f‖ ≤ ‖f‖ :=
  le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (tendsto_boundaryUltrafilterLimit U f))
    (Eventually.of_forall fun t ↦ norm_radialBoundaryValue_le_norm f t)

/-- Given a.e. radial boundary limits on $H^\infty_b(B(0, 1))$, every ultrafilter $\mathcal{U}$
on $\mathbb{T}$ refining `ae volume` induces a Gelfand character
$\varphi_{\mathcal{U}} \in \mathfrak{M}(H^\infty_b(B(0, 1)))$ taking each $f$ to
$\lim_{t \to \mathcal{U}} f^*(t)$. -/
noncomputable def boundaryUltrafilterCharacter
    (hfatou : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L)
    (U : Ultrafilter UnitAddCircle)
    (hU : (U : Filter UnitAddCircle) ≤ ae volume) :
    characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  have hadd : ∀ f g : HInftyBanachAlg (ball (0 : ℂ) 1),
      boundaryUltrafilterLimit U (f + g) =
        boundaryUltrafilterLimit U f + boundaryUltrafilterLimit U g := fun f g ↦ by
    have hae : ∀ᵐ t : UnitAddCircle ∂volume,
        radialBoundaryValue (f + g) t = radialBoundaryValue f t + radialBoundaryValue g t := by
      filter_upwards [hfatou f, hfatou g] with t ⟨Lf, hLf⟩ ⟨Lg, hLg⟩
      rw [(hLf.add hLg).radialBoundaryValue_eq, hLf.radialBoundaryValue_eq,
        hLg.radialBoundaryValue_eq]
    exact tendsto_nhds_unique (tendsto_boundaryUltrafilterLimit U (f + g))
      (((tendsto_boundaryUltrafilterLimit U f).add (tendsto_boundaryUltrafilterLimit U g)).congr'
        (Filter.eventually_of_mem (hU hae) fun _ h ↦ h.symm))
  have hsmul : ∀ (c : ℂ) (f : HInftyBanachAlg (ball (0 : ℂ) 1)),
      boundaryUltrafilterLimit U (c • f) = c • boundaryUltrafilterLimit U f := fun c f ↦ by
    have hae : ∀ᵐ t : UnitAddCircle ∂volume,
        radialBoundaryValue (c • f) t = c * radialBoundaryValue f t := by
      filter_upwards [hfatou f] with t ⟨Lf, hLf⟩
      rw [(hLf.smul c).radialBoundaryValue_eq, hLf.radialBoundaryValue_eq]
    simpa only [smul_eq_mul] using tendsto_nhds_unique (tendsto_boundaryUltrafilterLimit U (c • f))
      (((tendsto_boundaryUltrafilterLimit U f).const_mul c).congr'
        (Filter.eventually_of_mem (hU hae) fun _ h ↦ h.symm))
  have hmul : ∀ f g : HInftyBanachAlg (ball (0 : ℂ) 1),
      boundaryUltrafilterLimit U (f * g) =
        boundaryUltrafilterLimit U f * boundaryUltrafilterLimit U g := fun f g ↦ by
    have hae : ∀ᵐ t : UnitAddCircle ∂volume,
        radialBoundaryValue (f * g) t = radialBoundaryValue f t * radialBoundaryValue g t := by
      filter_upwards [hfatou f, hfatou g] with t ⟨Lf, hLf⟩ ⟨Lg, hLg⟩
      rw [(hLf.mul hLg).radialBoundaryValue_eq, hLf.radialBoundaryValue_eq,
        hLg.radialBoundaryValue_eq]
    exact tendsto_nhds_unique (tendsto_boundaryUltrafilterLimit U (f * g))
      (((tendsto_boundaryUltrafilterLimit U f).mul (tendsto_boundaryUltrafilterLimit U g)).congr'
        (Filter.eventually_of_mem (hU hae) fun _ h ↦ h.symm))
  have hone : boundaryUltrafilterLimit U 1 = 1 := by
    have hlim : Tendsto (radialBoundaryValue (1 : HInftyBanachAlg (ball (0 : ℂ) 1)))
        (U : Filter UnitAddCircle) (𝓝 1) := by
      rw [funext radialBoundaryValue_one]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_boundaryUltrafilterLimit U 1) hlim
  let Llin : HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] ℂ :=
    { toFun := boundaryUltrafilterLimit U, map_add' := hadd, map_smul' := hsmul }
  refine ⟨Llin.mkContinuous 1 fun f ↦ by simpa [Llin] using norm_boundaryUltrafilterLimit_le U f,
    ?_⟩
  rw [CharacterSpace.eq_set_map_one_map_mul]
  exact ⟨hone, hmul⟩

/-- Evaluating `Complex.boundaryUltrafilterCharacter` at $f \in H^\infty_b(B(0, 1))$ yields
`Complex.boundaryUltrafilterLimit U f`. -/
@[simp, grind =]
theorem boundaryUltrafilterCharacter_apply
    (hfatou : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L)
    (U : Ultrafilter UnitAddCircle)
    (hU : (U : Filter UnitAddCircle) ≤ ae volume) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    boundaryUltrafilterCharacter hfatou U hU f = boundaryUltrafilterLimit U f := rfl

/-- Explicit underlying function formula for `Complex.boundaryUltrafilterCharacter`. -/
theorem boundaryUltrafilterCharacter_def
    (hfatou : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L)
    (U : Ultrafilter UnitAddCircle)
    (hU : (U : Filter UnitAddCircle) ≤ ae volume) :
    (boundaryUltrafilterCharacter hfatou U hU :
      HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ) = boundaryUltrafilterLimit U := rfl

/-- Every inner element is unimodular on every boundary ultrafilter character:
$\|\varphi_{\mathcal{U}}(B)\| = 1$. -/
theorem norm_boundaryUltrafilterCharacter_of_isInnerElement
    (hfatou : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L)
    (U : Ultrafilter UnitAddCircle)
    (hU : (U : Filter UnitAddCircle) ≤ ae volume)
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B) :
    ‖boundaryUltrafilterCharacter hfatou U hU B‖ = 1 := by
  rw [boundaryUltrafilterCharacter_apply]
  have hae : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue B t‖ = 1 := by
    filter_upwards [hB.2] with t ⟨L, hL, hn⟩
    rwa [hL.radialBoundaryValue_eq]
  have hnorm_tend :=
    continuous_norm.continuousAt.tendsto.comp (tendsto_boundaryUltrafilterLimit U B)
  exact tendsto_nhds_unique hnorm_tend
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem (hU hae) fun _ h ↦ h.symm))

end BoundaryUltrafilters

end Complex

end
