module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Siegel Domain, Hermitian Pairing, and Siegel Heisenberg Group

This module constructs the algebraic and affine foundation of the Siegel domain model of complex
hyperbolic space over a complex inner product space $E$: the signature-$(1, n)$ Hermitian pairing
`ComplexHyperbolic.siegelForm`, the open Siegel domain and its finite ideal boundary, Cayley
unit-ball coordinates and identities, and the Siegel Heisenberg group
`ComplexHyperbolic.SiegelHeisenberg` together with its linear lift and simply transitive boundary
action.

## Main declarations

- `ComplexHyperbolic.siegelForm`, `ComplexHyperbolic.siegelQuad`, `ComplexHyperbolic.siegelLift`,
  `ComplexHyperbolic.horosphereHeight`, `ComplexHyperbolic.siegelDomain`,
  `ComplexHyperbolic.siegelFiniteBoundary`, `ComplexHyperbolic.cayleyFirst`,
  `ComplexHyperbolic.cayleyHoriz`
- `ComplexHyperbolic.neg_siegelForm_siegelLift_eq_cayley`,
  `ComplexHyperbolic.one_sub_norm_cayley_sq`, `ComplexHyperbolic.one_sub_norm_cayley_sq_pos`
- `ComplexHyperbolic.SiegelHeisenberg`, `ComplexHyperbolic.SiegelHeisenberg.instGroup`,
  `ComplexHyperbolic.SiegelHeisenberg.verticalSubgroup`,
  `ComplexHyperbolic.SiegelHeisenberg.dilation`,
  `ComplexHyperbolic.SiegelHeisenberg.mem_center_iff`,
  `ComplexHyperbolic.SiegelHeisenberg.liftMap`,
  `ComplexHyperbolic.SiegelHeisenberg.siegelForm_liftMap`
- `ComplexHyperbolic.horosphereHeight_smul`,
  `ComplexHyperbolic.existsUnique_smul_eq_of_horosphereHeight_eq`,
  `ComplexHyperbolic.existsUnique_smul_eq_of_mem_siegelFiniteBoundary`,
  `ComplexHyperbolic.boundaryEquiv`, `ComplexHyperbolic.boundaryEquiv_smul`
-/

public section

open scoped ComplexConjugate InnerProductSpace commutatorElement

namespace ComplexHyperbolic

@[simp] private lemma ofReal_sq_re (r : ℝ) : ((r : ℂ) ^ 2).re = r ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

@[simp] private lemma ofReal_sq_im (r : ℝ) : ((r : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

section Form

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Signature-$(1, n)$ Siegel Hermitian pairing on $\mathbb{C} \times E \times \mathbb{C}$. -/
noncomputable def siegelForm (Z Z' : ℂ × E × ℂ) : ℂ :=
  -(star Z.1 * Z'.2.2 + star Z.2.2 * Z'.1) + ⟪Z.2.1, Z'.2.1⟫_ℂ

theorem siegelForm_def (Z Z' : ℂ × E × ℂ) :
    siegelForm Z Z' = -(star Z.1 * Z'.2.2 + star Z.2.2 * Z'.1) + ⟪Z.2.1, Z'.2.1⟫_ℂ := (rfl)

@[simp, grind =] theorem siegelForm_mk (z₀ : ℂ) (w : E) (z₁ z₀' : ℂ) (w' : E) (z₁' : ℂ) :
    siegelForm (z₀, w, z₁) (z₀', w', z₁') = -(star z₀ * z₁' + star z₁ * z₀') + ⟪w, w'⟫_ℂ := (rfl)

/-- Conjugate symmetry of `siegelForm`: $\Phi(Z', Z) = \overline{\Phi(Z, Z')}$. -/
theorem siegelForm_conj_symm (Z Z' : ℂ × E × ℂ) : siegelForm Z' Z = star (siegelForm Z Z') := by
  have h1 := inner_conj_symm (𝕜 := ℂ) Z'.2.1 Z.2.1
  simp only [siegelForm_def, star_add, star_neg, star_mul, star_star]
  simp only [Complex.star_def] at h1 ⊢; rw [h1]; ring

/-- Symmetry of the norm of `siegelForm`: $\|\Phi(Z', Z)\| = \|\Phi(Z, Z')\|$. -/
theorem norm_siegelForm_comm (Z Z' : ℂ × E × ℂ) : ‖siegelForm Z' Z‖ = ‖siegelForm Z Z'‖ :=
  by rw [siegelForm_conj_symm, norm_star]

@[simp] theorem siegelForm_add_left (Z₁ Z₂ Z' : ℂ × E × ℂ) :
    siegelForm (Z₁ + Z₂) Z' = siegelForm Z₁ Z' + siegelForm Z₂ Z' := by
  simp only [siegelForm_def, Prod.fst_add, Prod.snd_add, star_add, inner_add_left]; ring

@[simp] theorem siegelForm_add_right (Z Z₁' Z₂' : ℂ × E × ℂ) :
    siegelForm Z (Z₁' + Z₂') = siegelForm Z Z₁' + siegelForm Z Z₂' := by
  simp only [siegelForm_def, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

/-- Conjugate-linearity of `siegelForm` in its first argument. -/
@[simp] theorem siegelForm_smul_left (c : ℂ) (Z Z' : ℂ × E × ℂ) :
    siegelForm (c • Z) Z' = star c * siegelForm Z Z' := by
  simp only [siegelForm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul,
    inner_smul_left, Complex.star_def]; ring

/-- $\mathbb{C}$-linearity of `siegelForm` in its second argument. -/
@[simp] theorem siegelForm_smul_right (c : ℂ) (Z Z' : ℂ × E × ℂ) :
    siegelForm Z (c • Z') = c * siegelForm Z Z' := by
  simp only [siegelForm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right]; ring

/-- Real Hermitian quadratic form $q(Z) = \mathrm{Re}\,\Phi(Z, Z)$ associated with `siegelForm`. -/
noncomputable def siegelQuad (Z : ℂ × E × ℂ) : ℝ := (siegelForm Z Z).re

theorem siegelQuad_def (Z : ℂ × E × ℂ) : siegelQuad Z = (siegelForm Z Z).re := (rfl)

/-- Formula $q(z_0, w, z_\infty) = -2\,\mathrm{Re}(\overline{z_0} z_\infty) + \|w\|^2$. -/
theorem siegelQuad_eq (Z : ℂ × E × ℂ) :
    siegelQuad Z = -2 * (star Z.1 * Z.2.2).re + ‖Z.2.1‖ ^ 2 := by
  rw [siegelQuad_def, siegelForm_def, Complex.add_re, Complex.neg_re, Complex.add_re,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ofReal_sq_re, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring

/-- Diagonal evaluation of `siegelForm` is real and equals `(siegelQuad Z : ℂ)`. -/
theorem siegelForm_self_eq_ofReal_siegelQuad (Z : ℂ × E × ℂ) :
    siegelForm Z Z = (siegelQuad Z : ℂ) := by
  have h := congrArg Complex.im (siegelForm_conj_symm Z Z)
  simp only [Complex.star_def, Complex.conj_im] at h
  exact Complex.ext (by simp [siegelQuad_def]) (by simp only [Complex.ofReal_im]; linarith)

end Form

section Domain

/-- Affine homogeneous lift $\iota(z_0, w) = (z_0, w, 1)$. -/
def siegelLift {E : Type*} (p : ℂ × E) : ℂ × E × ℂ := (p.1, p.2, 1)

theorem siegelLift_def {E : Type*} (p : ℂ × E) : siegelLift p = (p.1, p.2, 1) := (rfl)

@[simp] theorem siegelLift_fst {E : Type*} (p : ℂ × E) : (siegelLift p).1 = p.1 := (rfl)

@[simp] theorem siegelLift_horiz {E : Type*} (p : ℂ × E) : (siegelLift p).2.1 = p.2 := (rfl)

@[simp] theorem siegelLift_last {E : Type*} (p : ℂ × E) : (siegelLift p).2.2 = 1 := (rfl)

/-- Horospherical height $h(z_0, w) = 2\,\mathrm{Re}(z_0) - \|w\|^2$ on $\mathbb{C} \times E$. -/
noncomputable def horosphereHeight {E : Type*} [SeminormedAddCommGroup E] (p : ℂ × E) : ℝ :=
  2 * p.1.re - ‖p.2‖ ^ 2

theorem horosphereHeight_def {E : Type*} [SeminormedAddCommGroup E] (p : ℂ × E) :
    horosphereHeight p = 2 * p.1.re - ‖p.2‖ ^ 2 := (rfl)

@[simp, grind =] theorem horosphereHeight_mk {E : Type*} [SeminormedAddCommGroup E] (z₀ : ℂ)
    (w : E) : horosphereHeight (z₀, w) = 2 * z₀.re - ‖w‖ ^ 2 := (rfl)

/-- Open Siegel domain $\{p \in \mathbb{C} \times E \mid \|p_2\|^2 < 2\,\mathrm{Re}(p_1)\}$. -/
def siegelDomain (E : Type*) [SeminormedAddCommGroup E] : Set (ℂ × E) :=
  {p | ‖p.2‖ ^ 2 < 2 * p.1.re}

theorem siegelDomain_def (E : Type*) [SeminormedAddCommGroup E] :
    siegelDomain E = {p | ‖p.2‖ ^ 2 < 2 * p.1.re} := (rfl)

@[simp, grind =] theorem mem_siegelDomain_iff {E : Type*} [SeminormedAddCommGroup E] {p : ℂ × E} :
    p ∈ siegelDomain E ↔ ‖p.2‖ ^ 2 < 2 * p.1.re := Iff.rfl

/-- Membership in `siegelDomain E` is equivalent to strict positivity of `horosphereHeight`. -/
theorem mem_siegelDomain_iff_horosphereHeight_pos {E : Type*} [SeminormedAddCommGroup E]
    {p : ℂ × E} : p ∈ siegelDomain E ↔ 0 < horosphereHeight p := by
  rw [mem_siegelDomain_iff, horosphereHeight_def, sub_pos]

/-- The canonical basepoint $(1/2, 0)$ belongs to `siegelDomain E`. -/
theorem origin_mem_siegelDomain {E : Type*} [SeminormedAddCommGroup E] :
    ((1 / 2 : ℂ), (0 : E)) ∈ siegelDomain E := by simp [mem_siegelDomain_iff]

/-- Every point $p \in \mathcal{S}(E)$ satisfies $p_1 + 1/2 \ne 0$. -/
theorem fst_add_half_ne_zero_of_mem_siegelDomain {E : Type*} [SeminormedAddCommGroup E]
    {p : ℂ × E} (hp : p ∈ siegelDomain E) : p.1 + 1 / 2 ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0
  rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at hre
  linarith [mem_siegelDomain_iff.mp hp, sq_nonneg ‖p.2‖]

/-- Finite ideal boundary $\{p \in \mathbb{C} \times E \mid 2\,\mathrm{Re}(p_1) = \|p_2\|^2\}$. -/
def siegelFiniteBoundary (E : Type*) [SeminormedAddCommGroup E] : Set (ℂ × E) :=
  {p | 2 * p.1.re = ‖p.2‖ ^ 2}

theorem siegelFiniteBoundary_def (E : Type*) [SeminormedAddCommGroup E] :
    siegelFiniteBoundary E = {p | 2 * p.1.re = ‖p.2‖ ^ 2} := (rfl)

@[simp, grind =] theorem mem_siegelFiniteBoundary_iff {E : Type*} [SeminormedAddCommGroup E]
    {p : ℂ × E} : p ∈ siegelFiniteBoundary E ↔ 2 * p.1.re = ‖p.2‖ ^ 2 := Iff.rfl

/-- Membership in `siegelFiniteBoundary E` is equivalent to vanishing of `horosphereHeight`. -/
theorem mem_siegelFiniteBoundary_iff_horosphereHeight_eq_zero {E : Type*}
    [SeminormedAddCommGroup E] {p : ℂ × E} :
    p ∈ siegelFiniteBoundary E ↔ horosphereHeight p = 0 := by
  rw [mem_siegelFiniteBoundary_iff, horosphereHeight_def, sub_eq_zero]

/-- First Cayley unit-ball coordinate $u_0(p) = (p_1 - 1/2) / (p_1 + 1/2)$. -/
noncomputable def cayleyFirst {E : Type*} (p : ℂ × E) : ℂ := (p.1 - 1 / 2) / (p.1 + 1 / 2)

theorem cayleyFirst_def {E : Type*} (p : ℂ × E) :
    cayleyFirst p = (p.1 - 1 / 2) / (p.1 + 1 / 2) := (rfl)

/-- Horizontal Cayley unit-ball coordinate $u_{\mathrm{h}}(p) = (p_1 + 1/2)^{-1} p_2$. -/
noncomputable def cayleyHoriz {E : Type*} [SMul ℂ E] (p : ℂ × E) : E := (p.1 + 1 / 2)⁻¹ • p.2

theorem cayleyHoriz_def {E : Type*} [SMul ℂ E] (p : ℂ × E) :
    cayleyHoriz p = (p.1 + 1 / 2)⁻¹ • p.2 := (rfl)

end Domain

section CayleyIdentities

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Evaluation of `siegelForm` on affine homogeneous lifts:
$\Phi(\iota(p), \iota(q)) = -(\overline{p_1} + q_1) + \langle p_2, q_2 \rangle_{\mathbb{C}}$. -/
theorem siegelForm_siegelLift (p q : ℂ × E) :
    siegelForm (siegelLift p) (siegelLift q) = -(star p.1 + q.1) + ⟪p.2, q.2⟫_ℂ := by
  simp [siegelForm_def, siegelLift_def]

/-- On `siegelLift`, $q(\iota(p)) = -h(p)$. -/
@[simp] theorem siegelQuad_siegelLift (p : ℂ × E) :
    siegelQuad (siegelLift p) = -horosphereHeight p := by
  rw [siegelQuad_eq, siegelLift_def, horosphereHeight_def]
  simp only [mul_one, Complex.star_def, Complex.conj_re]; ring

/-- Polarized Cayley ball identity for `siegelForm` on `siegelDomain E`. -/
theorem neg_siegelForm_siegelLift_eq_cayley {p q : ℂ × E}
    (hp : p ∈ siegelDomain E) (hq : q ∈ siegelDomain E) :
    -siegelForm (siegelLift p) (siegelLift q) = (star p.1 + 1 / 2) * (q.1 + 1 / 2) *
      (1 - star (cayleyFirst p) * cayleyFirst q - ⟪cayleyHoriz p, cayleyHoriz q⟫_ℂ) := by
  have hp0 := fst_add_half_ne_zero_of_mem_siegelDomain hp
  have hsh : star (p.1 + 1 / 2) = star p.1 + 1 / 2 := by simp
  set A : ℂ := (star p.1 + 1 / 2) * (q.1 + 1 / 2)
  have hA : A ≠ 0 := mul_ne_zero (hsh ▸ star_ne_zero.mpr hp0)
    (fst_add_half_ne_zero_of_mem_siegelDomain hq)
  rw [siegelForm_siegelLift, show star (cayleyFirst p) * cayleyFirst q =
        ((star p.1 - 1 / 2) * (q.1 - 1 / 2)) / A by
        rw [cayleyFirst_def, cayleyFirst_def, star_div₀,
          show star (p.1 - 1 / 2) = star p.1 - 1 / 2 by simp, hsh, div_mul_div_comm],
      show ⟪cayleyHoriz p, cayleyHoriz q⟫_ℂ = A⁻¹ * ⟪p.2, q.2⟫_ℂ by
        rw [cayleyHoriz_def, cayleyHoriz_def, inner_smul_left, inner_smul_right,
          ← Complex.star_def, star_inv₀, hsh, ← mul_assoc, ← mul_inv]]
  calc -(-(star p.1 + q.1) + ⟪p.2, q.2⟫_ℂ)
    _ = A - A * (((star p.1 - 1 / 2) * (q.1 - 1 / 2)) / A) - (A * A⁻¹) * ⟪p.2, q.2⟫_ℂ := by
        rw [mul_div_cancel₀ _ hA, mul_inv_cancel₀ hA, one_mul]; dsimp only [A]; ring
    _ = A * (1 - ((star p.1 - 1 / 2) * (q.1 - 1 / 2)) / A - A⁻¹ * ⟪p.2, q.2⟫_ℂ) := by ring

/-- Cayley norm identity $1 - |u_0(p)|^2 - \|u_{\mathrm{h}}(p)\|^2 = h(p) / |p_1 + 1/2|^2$. -/
theorem one_sub_norm_cayley_sq {p : ℂ × E} (hp : p ∈ siegelDomain E) :
    1 - ‖cayleyFirst p‖ ^ 2 - ‖cayleyHoriz p‖ ^ 2 = horosphereHeight p / ‖p.1 + 1 / 2‖ ^ 2 := by
  have hne : ‖p.1 + 1 / 2‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (fst_add_half_ne_zero_of_mem_siegelDomain hp))).ne'
  have hdiff : ‖p.1 + 1 / 2‖ ^ 2 - ‖p.1 - 1 / 2‖ ^ 2 = 2 * p.1.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]; norm_num; ring
  rw [cayleyFirst_def, cayleyHoriz_def, norm_div, norm_smul, norm_inv, div_pow, mul_pow, inv_pow,
    horosphereHeight_def, inv_mul_eq_div, ← div_self hne, ← sub_div, ← sub_div, hdiff]

/-- Strict positivity $1 - |u_0(p)|^2 - \|u_{\mathrm{h}}(p)\|^2 > 0$ on `siegelDomain E`. -/
theorem one_sub_norm_cayley_sq_pos {p : ℂ × E} (hp : p ∈ siegelDomain E) :
    0 < 1 - ‖cayleyFirst p‖ ^ 2 - ‖cayleyHoriz p‖ ^ 2 := by
  rw [one_sub_norm_cayley_sq hp]
  exact div_pos (mem_siegelDomain_iff_horosphereHeight_pos.mp hp)
    (sq_pos_of_pos (norm_pos_iff.mpr (fst_add_half_ne_zero_of_mem_siegelDomain hp)))

end CayleyIdentities

/-- The Siegel Heisenberg group $\mathfrak{N}(E) = E \times \mathbb{R}$ with group law
$(w_1, t_1) \cdot (w_2, t_2) = (w_1 + w_2, t_1 + t_2 + \mathrm{Im}\langle w_1, w_2 \rangle)$. -/
@[ext] structure SiegelHeisenberg (E : Type*) where
  /-- Horizontal translation component $w \in E$. -/
  horiz : E
  /-- Vertical central real component $t \in \mathbb{R}$. -/
  vert : ℝ

namespace SiegelHeisenberg

section ZeroNeg

/-- Identity element $(0, 0)$ of `SiegelHeisenberg E`. -/
instance instOne {E : Type*} [Zero E] : One (SiegelHeisenberg E) := ⟨⟨0, 0⟩⟩

theorem one_def {E : Type*} [Zero E] : (1 : SiegelHeisenberg E) = ⟨0, 0⟩ := (rfl)

@[simp, grind =] theorem horiz_one {E : Type*} [Zero E] : (1 : SiegelHeisenberg E).horiz = 0 :=
  (rfl)

@[simp, grind =] theorem vert_one {E : Type*} [Zero E] : (1 : SiegelHeisenberg E).vert = 0 := (rfl)

/-- Group inversion $(w, t)^{-1} = (-w, -t)$ on `SiegelHeisenberg E`. -/
instance instInv {E : Type*} [Neg E] : Inv (SiegelHeisenberg E) := ⟨fun ζ ↦ ⟨-ζ.horiz, -ζ.vert⟩⟩

theorem inv_def {E : Type*} [Neg E] (ζ : SiegelHeisenberg E) : ζ⁻¹ = ⟨-ζ.horiz, -ζ.vert⟩ := (rfl)

@[simp, grind =] theorem horiz_inv {E : Type*} [Neg E] (ζ : SiegelHeisenberg E) :
    ζ⁻¹.horiz = -ζ.horiz := (rfl)

@[simp, grind =] theorem vert_inv {E : Type*} [Neg E] (ζ : SiegelHeisenberg E) :
    ζ⁻¹.vert = -ζ.vert := (rfl)

end ZeroNeg

section GroupStructure

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Heisenberg multiplication on `SiegelHeisenberg E`. -/
noncomputable instance instMul : Mul (SiegelHeisenberg E) :=
  ⟨fun ζ₁ ζ₂ ↦ ⟨ζ₁.horiz + ζ₂.horiz, ζ₁.vert + ζ₂.vert + (⟪ζ₁.horiz, ζ₂.horiz⟫_ℂ).im⟩⟩

theorem mul_def (ζ₁ ζ₂ : SiegelHeisenberg E) :
    ζ₁ * ζ₂ = ⟨ζ₁.horiz + ζ₂.horiz, ζ₁.vert + ζ₂.vert + (⟪ζ₁.horiz, ζ₂.horiz⟫_ℂ).im⟩ := (rfl)

@[simp, grind =] theorem horiz_mul (ζ₁ ζ₂ : SiegelHeisenberg E) :
    (ζ₁ * ζ₂).horiz = ζ₁.horiz + ζ₂.horiz := (rfl)

@[simp, grind =] theorem vert_mul (ζ₁ ζ₂ : SiegelHeisenberg E) :
    (ζ₁ * ζ₂).vert = ζ₁.vert + ζ₂.vert + (⟪ζ₁.horiz, ζ₂.horiz⟫_ℂ).im := (rfl)

/-- Group structure on `SiegelHeisenberg E`. -/
noncomputable instance instGroup : Group (SiegelHeisenberg E) where
  mul_assoc a b c := SiegelHeisenberg.ext (add_assoc a.horiz b.horiz c.horiz)
    (by simp only [vert_mul, horiz_mul, inner_add_left, inner_add_right, Complex.add_im]; ring)
  one_mul a := SiegelHeisenberg.ext (zero_add _) (by simp)
  mul_one a := SiegelHeisenberg.ext (add_zero _) (by simp)
  inv_mul_cancel a := SiegelHeisenberg.ext (neg_add_cancel a.horiz) (by simp)

/-- Commutator formula $[a, b] = (0, 2\,\mathrm{Im}\langle w_a, w_b \rangle_{\mathbb{C}})$. -/
theorem commutatorElement_def (a b : SiegelHeisenberg E) :
    ⁅a, b⁆ = ⟨0, 2 * (⟪a.horiz, b.horiz⟫_ℂ).im⟩ := by
  rw [_root_.commutatorElement_def]
  exact SiegelHeisenberg.ext (by simp only [horiz_mul, horiz_inv]; abel)
    (by simp only [vert_mul, horiz_mul, vert_inv, horiz_inv, inner_add_left, inner_neg_left,
          inner_neg_right, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.add_im,
          Complex.neg_im, ofReal_sq_im, ← inner_conj_symm (𝕜 := ℂ) b.horiz a.horiz,
          Complex.conj_im]; ring)

@[simp, grind =] theorem horiz_commutatorElement (a b : SiegelHeisenberg E) : (⁅a, b⁆).horiz = 0 :=
  by rw [commutatorElement_def]

@[simp, grind =] theorem vert_commutatorElement (a b : SiegelHeisenberg E) :
    (⁅a, b⁆).vert = 2 * (⟪a.horiz, b.horiz⟫_ℂ).im := by rw [commutatorElement_def]

variable (E) in
/-- Vertical subgroup $\mathfrak{Z}(E) = \{(0, t) \in \mathfrak{N}(E) \mid t \in \mathbb{R}\}$. -/
def verticalSubgroup : Subgroup (SiegelHeisenberg E) where
  carrier := {ζ | ζ.horiz = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change (a * b).horiz = 0; rw [horiz_mul, ha, hb, add_zero]
  inv_mem' {a} ha := by change a⁻¹.horiz = 0; rw [horiz_inv, ha, neg_zero]

variable (E) in
theorem verticalSubgroup_def :
    (verticalSubgroup E : Set (SiegelHeisenberg E)) = {ζ | ζ.horiz = 0} := (rfl)

@[simp, grind =] theorem mem_verticalSubgroup_iff {ζ : SiegelHeisenberg E} :
    ζ ∈ verticalSubgroup E ↔ ζ.horiz = 0 := Iff.rfl

/-- Every element of `verticalSubgroup E` lies in the center of `SiegelHeisenberg E`. -/
theorem verticalSubgroup_le_center :
    verticalSubgroup E ≤ Subgroup.center (SiegelHeisenberg E) := fun ζ hζ ↦
  Subgroup.mem_center_iff.mpr fun g ↦ SiegelHeisenberg.ext
    (by simp [mem_verticalSubgroup_iff.mp hζ])
    (by simp only [vert_mul, mem_verticalSubgroup_iff.mp hζ, inner_zero_right, inner_zero_left,
          Complex.zero_im, add_zero]; ring)

/-- Dilation homomorphism $\delta : \mathbb{R}^\times \to \mathrm{Aut}(\mathfrak{N}(E))$. -/
noncomputable def dilation : ℝˣ →* MulAut (SiegelHeisenberg E) where
  toFun r :=
    { toFun := fun ζ ↦ ⟨(r : ℝ) • ζ.horiz, (r : ℝ) ^ 2 * ζ.vert⟩
      invFun := fun ζ ↦ ⟨((r⁻¹ : ℝˣ) : ℝ) • ζ.horiz, ((r⁻¹ : ℝˣ) : ℝ) ^ 2 * ζ.vert⟩
      left_inv := fun ζ ↦ SiegelHeisenberg.ext (by simp [smul_smul])
        (by dsimp only; rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul])
      right_inv := fun ζ ↦ SiegelHeisenberg.ext (by simp [smul_smul])
        (by dsimp only; rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul])
      map_mul' := fun ζ₁ ζ₂ ↦ SiegelHeisenberg.ext (smul_add (r : ℝ) ζ₁.horiz ζ₂.horiz) (by
        simp only [vert_mul]
        rw [← algebraMap_smul ℂ (r : ℝ) ζ₁.horiz, ← algebraMap_smul ℂ (r : ℝ) ζ₂.horiz]
        change (r : ℝ) ^ 2 * _ = _ + (⟪((r : ℝ) : ℂ) • ζ₁.horiz, ((r : ℝ) : ℂ) • ζ₂.horiz⟫_ℂ).im
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, ← sq, Complex.im_ofReal_mul]; ring) }
  map_one' := MulEquiv.ext fun ζ ↦ SiegelHeisenberg.ext (one_smul _ _) (by simp)
  map_mul' r₁ r₂ := MulEquiv.ext fun ζ ↦ SiegelHeisenberg.ext (mul_smul _ _ _)
    (by simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, Units.val_mul]; ring)

theorem dilation_apply (r : ℝˣ) (ζ : SiegelHeisenberg E) :
    dilation r ζ = ⟨(r : ℝ) • ζ.horiz, (r : ℝ) ^ 2 * ζ.vert⟩ := (rfl)

@[simp, grind =] theorem horiz_dilation (r : ℝˣ) (ζ : SiegelHeisenberg E) :
    (dilation r ζ).horiz = (r : ℝ) • ζ.horiz := (rfl)

@[simp, grind =] theorem vert_dilation (r : ℝˣ) (ζ : SiegelHeisenberg E) :
    (dilation r ζ).vert = (r : ℝ) ^ 2 * ζ.vert := (rfl)

end GroupStructure

section CenterAndNoncommutativity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- $\zeta \in \mathfrak{N}(E)$ belongs to $Z(\mathfrak{N}(E))$ iff $\zeta_{\mathrm{horiz}} = 0$. -/
@[simp, grind =] theorem mem_center_iff {ζ : SiegelHeisenberg E} :
    ζ ∈ Subgroup.center (SiegelHeisenberg E) ↔ ζ.horiz = 0 := by
  refine ⟨fun hζ ↦ ?_, fun h0 ↦ verticalSubgroup_le_center h0⟩
  have hv := congrArg vert (Subgroup.mem_center_iff.mp hζ ⟨Complex.I • ζ.horiz, 0⟩)
  simp only [vert_mul, zero_add, add_zero, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.conj_I, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, ofReal_sq_re, ofReal_sq_im] at hv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- Non-commutativity witness on `SiegelHeisenberg ℂ`: $[(1, 0), (i, 0)] = (0, 2) \ne (0, 0)$. -/
theorem commutatorElement_one_I_ne_one :
    ⁅(⟨1, 0⟩ : SiegelHeisenberg ℂ), (⟨Complex.I, 0⟩ : SiegelHeisenberg ℂ)⁆ ≠ 1 := by
  intro h; have hv := congrArg vert h; rw [vert_commutatorElement, vert_one] at hv
  have hinner : (⟪(1 : ℂ), Complex.I⟫_ℂ).im = 1 := by simp
  linarith

/-- Whenever $E$ is nontrivial, `SiegelHeisenberg E` is non-abelian. -/
theorem exists_mul_ne_mul [Nontrivial E] : ∃ a b : SiegelHeisenberg E, a * b ≠ b * a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨⟨v, 0⟩, ⟨Complex.I • v, 0⟩, fun h ↦ hv ?_⟩
  have hv_im := congrArg vert (commutatorElement_eq_one_iff_mul_comm.mpr h :
    ⁅(⟨v, 0⟩ : SiegelHeisenberg E), (⟨Complex.I • v, 0⟩ : SiegelHeisenberg E)⁆ = 1)
  simp only [vert_commutatorElement, vert_one, inner_smul_right, inner_self_eq_norm_sq_to_K,
    Complex.coe_algebraMap, Complex.mul_im, Complex.I_re, Complex.I_im, ofReal_sq_re,
    ofReal_sq_im] at hv_im
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

end CenterAndNoncommutativity

section LiftMap

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Homogeneous $\mathbb{C}$-linear lift $T_\zeta$ on $\mathbb{C} \times E \times \mathbb{C}$. -/
noncomputable def liftMap (ζ : SiegelHeisenberg E) : (ℂ × E × ℂ) →ₗ[ℂ] (ℂ × E × ℂ) where
  toFun Z := (Z.1 + ⟪ζ.horiz, Z.2.1⟫_ℂ +
    ((1 / 2 : ℂ) * (‖ζ.horiz‖ : ℂ) ^ 2 + Complex.I * (ζ.vert : ℂ)) * Z.2.2,
    Z.2.1 + Z.2.2 • ζ.horiz, Z.2.2)
  map_add' Z Z' := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (Prod.ext (by simp only [Prod.snd_add, Prod.fst_add, add_smul]; abel) rfl)
  map_smul' c Z := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right,
          RingHom.id_apply]; ring)
    (Prod.ext (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply,
                    smul_add, mul_smul]) rfl)

theorem liftMap_apply (ζ : SiegelHeisenberg E) (Z : ℂ × E × ℂ) :
    liftMap ζ Z = (Z.1 + ⟪ζ.horiz, Z.2.1⟫_ℂ +
      ((1 / 2 : ℂ) * (‖ζ.horiz‖ : ℂ) ^ 2 + Complex.I * (ζ.vert : ℂ)) * Z.2.2,
      Z.2.1 + Z.2.2 • ζ.horiz, Z.2.2) := (rfl)

@[simp] theorem liftMap_one : liftMap (1 : SiegelHeisenberg E) = LinearMap.id :=
  LinearMap.ext fun Z ↦ Prod.ext (by simp [liftMap_apply]) (Prod.ext (by simp [liftMap_apply]) rfl)

/-- Multiplicativity $T_{\zeta_1 \zeta_2} = T_{\zeta_1} \circ T_{\zeta_2}$ of `liftMap`. -/
theorem liftMap_mul (ζ₁ ζ₂ : SiegelHeisenberg E) :
    liftMap (ζ₁ * ζ₂) = (liftMap ζ₁).comp (liftMap ζ₂) := by
  refine LinearMap.ext fun Z ↦ Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [liftMap_apply, LinearMap.comp_apply, horiz_mul, vert_mul, inner_add_left,
      inner_add_right, inner_smul_right, Complex.ofReal_add]
    rw [show (‖ζ₁.horiz + ζ₂.horiz‖ : ℂ) ^ 2 = (‖ζ₁.horiz‖ : ℂ) ^ 2 + (‖ζ₂.horiz‖ : ℂ) ^ 2 +
          ⟪ζ₁.horiz, ζ₂.horiz⟫_ℂ + ⟪ζ₂.horiz, ζ₁.horiz⟫_ℂ from Complex.ext
        (by have hns := norm_add_sq (𝕜 := ℂ) ζ₁.horiz ζ₂.horiz
            simp only [RCLike.re_to_complex] at hns
            simp only [Complex.add_re, ofReal_sq_re,
              ← inner_conj_symm (𝕜 := ℂ) ζ₂.horiz ζ₁.horiz, Complex.conj_re, hns]; ring)
        (by simp only [Complex.add_im, ofReal_sq_im, ← inner_conj_symm (𝕜 := ℂ) ζ₂.horiz ζ₁.horiz,
              Complex.conj_im]; ring),
      mul_add Complex.I, mul_add Complex.I,
      show Complex.I * ((⟪ζ₁.horiz, ζ₂.horiz⟫_ℂ).im : ℂ) =
          (1 / 2 : ℂ) * (⟪ζ₁.horiz, ζ₂.horiz⟫_ℂ - ⟪ζ₂.horiz, ζ₁.horiz⟫_ℂ) from Complex.ext
        (by simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.sub_re, ← inner_conj_symm (𝕜 := ℂ) ζ₂.horiz ζ₁.horiz,
              Complex.conj_re]; norm_num)
        (by simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.sub_im, ← inner_conj_symm (𝕜 := ℂ) ζ₂.horiz ζ₁.horiz,
              Complex.conj_im]
            norm_num; ring)]
    ring
  · simp only [liftMap_apply, LinearMap.comp_apply, horiz_mul, smul_add]; abel

/-- `liftMap ζ` preserves `siegelForm` on $\mathbb{C} \times E \times \mathbb{C}$. -/
@[simp] theorem siegelForm_liftMap (ζ : SiegelHeisenberg E) (Z Z' : ℂ × E × ℂ) :
    siegelForm (liftMap ζ Z) (liftMap ζ Z') = siegelForm Z Z' := by
  rw [siegelForm_def, siegelForm_def, liftMap_apply, liftMap_apply]
  simp only [Complex.star_def, map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]; ring

end LiftMap

end SiegelHeisenberg

section AmbientAction

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Horospherical translation action of `SiegelHeisenberg E` on $\mathbb{C} \times E$. -/
noncomputable instance instSMulAmbient : SMul (SiegelHeisenberg E) (ℂ × E) :=
  ⟨fun ζ p ↦ (p.1 + ⟪ζ.horiz, p.2⟫_ℂ + (1 / 2 : ℂ) * (‖ζ.horiz‖ : ℂ) ^ 2 +
    Complex.I * (ζ.vert : ℂ), p.2 + ζ.horiz)⟩

theorem smul_ambient_def (ζ : SiegelHeisenberg E) (p : ℂ × E) :
    ζ • p = (p.1 + ⟪ζ.horiz, p.2⟫_ℂ + (1 / 2 : ℂ) * (‖ζ.horiz‖ : ℂ) ^ 2 +
      Complex.I * (ζ.vert : ℂ), p.2 + ζ.horiz) := (rfl)

@[simp, grind =] theorem fst_smul_ambient (ζ : SiegelHeisenberg E) (p : ℂ × E) :
    (ζ • p).1 = p.1 + ⟪ζ.horiz, p.2⟫_ℂ + (1 / 2 : ℂ) * (‖ζ.horiz‖ : ℂ) ^ 2 +
      Complex.I * (ζ.vert : ℂ) := (rfl)

@[simp, grind =] theorem snd_smul_ambient (ζ : SiegelHeisenberg E) (p : ℂ × E) :
    (ζ • p).2 = p.2 + ζ.horiz := (rfl)

private lemma siegelLift_smul (ζ : SiegelHeisenberg E) (p : ℂ × E) :
    siegelLift (ζ • p) = SiegelHeisenberg.liftMap ζ (siegelLift p) :=
  Prod.ext (by simp only [siegelLift_def, fst_smul_ambient, SiegelHeisenberg.liftMap_apply]; ring)
    (Prod.ext (by simp [siegelLift_def, SiegelHeisenberg.liftMap_apply]) rfl)

/-- `MulAction` of `SiegelHeisenberg E` on $\mathbb{C} \times E$. -/
noncomputable instance instMulActionAmbient : MulAction (SiegelHeisenberg E) (ℂ × E) where
  one_smul p := by
    have h := siegelLift_smul (1 : SiegelHeisenberg E) p
    rw [SiegelHeisenberg.liftMap_one, LinearMap.id_apply] at h
    exact Prod.ext (congrArg (fun Z : ℂ × E × ℂ ↦ Z.1) h)
      (congrArg (fun Z : ℂ × E × ℂ ↦ Z.2.1) h)
  mul_smul ζ₁ ζ₂ p := by
    have h := siegelLift_smul (ζ₁ * ζ₂) p
    rw [SiegelHeisenberg.liftMap_mul, LinearMap.comp_apply, ← siegelLift_smul,
      ← siegelLift_smul] at h
    exact Prod.ext (congrArg (fun Z : ℂ × E × ℂ ↦ Z.1) h)
      (congrArg (fun Z : ℂ × E × ℂ ↦ Z.2.1) h)

/-- The action of `SiegelHeisenberg E` preserves `siegelForm` on affine lifts. -/
@[simp] theorem siegelForm_siegelLift_smul (ζ : SiegelHeisenberg E) (p q : ℂ × E) :
    siegelForm (siegelLift (ζ • p)) (siegelLift (ζ • q)) =
      siegelForm (siegelLift p) (siegelLift q) := by
  rw [siegelLift_smul, siegelLift_smul, SiegelHeisenberg.siegelForm_liftMap]

/-- The action of `SiegelHeisenberg E` on $\mathbb{C} \times E$ preserves `horosphereHeight`. -/
@[simp, grind =] theorem horosphereHeight_smul (ζ : SiegelHeisenberg E) (p : ℂ × E) :
    horosphereHeight (ζ • p) = horosphereHeight p := by
  have h := congrArg Complex.re (siegelForm_siegelLift_smul ζ p p)
  rw [← siegelQuad_def, ← siegelQuad_def, siegelQuad_siegelLift, siegelQuad_siegelLift] at h
  linarith

/-- The action of `SiegelHeisenberg E` preserves `siegelDomain E`. -/
theorem smul_mem_siegelDomain_iff {p : ℂ × E} (ζ : SiegelHeisenberg E) :
    ζ • p ∈ siegelDomain E ↔ p ∈ siegelDomain E := by
  rw [mem_siegelDomain_iff_horosphereHeight_pos, mem_siegelDomain_iff_horosphereHeight_pos,
    horosphereHeight_smul]

/-- The action of `SiegelHeisenberg E` preserves `siegelFiniteBoundary E`. -/
theorem smul_mem_siegelFiniteBoundary_iff {p : ℂ × E} (ζ : SiegelHeisenberg E) :
    ζ • p ∈ siegelFiniteBoundary E ↔ p ∈ siegelFiniteBoundary E := by
  rw [mem_siegelFiniteBoundary_iff_horosphereHeight_eq_zero,
    mem_siegelFiniteBoundary_iff_horosphereHeight_eq_zero, horosphereHeight_smul]

/-- `SiegelHeisenberg E` acts simply transitively on each level set of `horosphereHeight`. -/
theorem existsUnique_smul_eq_of_horosphereHeight_eq {p q : ℂ × E}
    (h : horosphereHeight p = horosphereHeight q) : ∃! ζ : SiegelHeisenberg E, ζ • p = q := by
  set ζ₀ : SiegelHeisenberg E := ⟨q.2 - p.2, q.1.im - p.1.im - (⟪q.2 - p.2, p.2⟫_ℂ).im⟩
  have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  refine ⟨ζ₀, ?_, fun ζ hζ ↦ ?_⟩
  · have hsnd : (ζ₀ • p).2 = q.2 := by simp [ζ₀]
    have hhh := (horosphereHeight_smul ζ₀ p).trans h
    rw [horosphereHeight_def, horosphereHeight_def, hsnd] at hhh
    refine Prod.ext (Complex.ext (by linarith) ?_) hsnd
    simp only [fst_smul_ambient, ζ₀, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, ofReal_sq_im, hhalf_im]; linarith
  · have hhoriz : ζ.horiz = q.2 - p.2 := eq_sub_of_add_eq' (congrArg Prod.snd hζ)
    have hfst_im : (ζ • p).1.im = q.1.im := congrArg (fun x : ℂ × E ↦ x.1.im) hζ
    simp only [fst_smul_ambient, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, ofReal_sq_im, hhalf_im] at hfst_im
    rw [hhoriz] at hfst_im; exact SiegelHeisenberg.ext hhoriz (by dsimp only [ζ₀]; linarith)

/-- Simple transitivity of `SiegelHeisenberg E` on `siegelFiniteBoundary E`. -/
theorem existsUnique_smul_eq_of_mem_siegelFiniteBoundary {p q : ℂ × E}
    (hp : p ∈ siegelFiniteBoundary E) (hq : q ∈ siegelFiniteBoundary E) :
    ∃! ζ : SiegelHeisenberg E, ζ • p = q :=
  existsUnique_smul_eq_of_horosphereHeight_eq
    ((mem_siegelFiniteBoundary_iff_horosphereHeight_eq_zero.mp hp).trans
      (mem_siegelFiniteBoundary_iff_horosphereHeight_eq_zero.mp hq).symm)

/-- Induced `MulAction` of `SiegelHeisenberg E` on `↥(siegelFiniteBoundary E)`. -/
noncomputable instance instMulActionBoundary :
    MulAction (SiegelHeisenberg E) ↥(siegelFiniteBoundary E) where
  smul ζ x := ⟨ζ • x.val, (smul_mem_siegelFiniteBoundary_iff ζ).mpr x.property⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul ζ₁ ζ₂ x := Subtype.ext (mul_smul ζ₁ ζ₂ x.val)

@[simp, grind =] theorem coe_smul_boundary (ζ : SiegelHeisenberg E)
    (x : ↥(siegelFiniteBoundary E)) :
    ((ζ • x : ↥(siegelFiniteBoundary E)) : ℂ × E) = ζ • (x : ℂ × E) := (rfl)

/-- Equivariant bijection $\mathfrak{N}(E) \simeq \partial_{\mathrm{fin}}\mathcal{S}(E)$ given by
$(w, t) \mapsto (\tfrac{1}{2}\|w\|^2 + i t, w)$. -/
noncomputable def boundaryEquiv : SiegelHeisenberg E ≃ ↥(siegelFiniteBoundary E) where
  toFun ζ := ⟨ζ • (0 : ℂ × E), by rw [smul_mem_siegelFiniteBoundary_iff]; simp⟩
  invFun x := ⟨x.val.2, x.val.1.im⟩
  left_inv ζ := SiegelHeisenberg.ext (by simp) (by simp)
  right_inv x := Subtype.ext <| Prod.ext
    (Complex.ext (by
      have hx := mem_siegelFiniteBoundary_iff.mp x.property
      simp only [fst_smul_ambient, Prod.fst_zero, Prod.snd_zero, inner_zero_right, zero_add,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, ofReal_sq_re, ofReal_sq_im]; norm_num; linarith) (by simp)) (by simp)

@[simp, grind =] theorem boundaryEquiv_apply_coe (ζ : SiegelHeisenberg E) :
    (boundaryEquiv ζ : ℂ × E) =
      ((1 / 2 : ℂ) * (‖ζ.horiz‖ : ℂ) ^ 2 + Complex.I * (ζ.vert : ℂ), ζ.horiz) := by
  change ζ • (0 : ℂ × E) = _; simp [smul_ambient_def]

@[simp, grind =] theorem boundaryEquiv_symm_apply (x : ↥(siegelFiniteBoundary E)) :
    boundaryEquiv.symm x = ⟨x.val.2, x.val.1.im⟩ := (rfl)

/-- Left-multiplication equivariance of `boundaryEquiv`. -/
@[simp, grind =] theorem boundaryEquiv_smul (ζ₁ ζ₂ : SiegelHeisenberg E) :
    boundaryEquiv (ζ₁ * ζ₂) = ζ₁ • boundaryEquiv ζ₂ := Subtype.ext (mul_smul ζ₁ ζ₂ (0 : ℂ × E))

end AmbientAction

end ComplexHyperbolic
