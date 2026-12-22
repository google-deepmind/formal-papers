module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Level-Two Congruence Subgroups and Fundamental Domains

This module develops the holomorphic Möbius action of $\mathrm{GL}_2(\mathbb{Z})$ on
$\mathbb{C} \setminus \mathbb{R}$, the level-two congruence subgroups $\Gamma_\theta$ and
$\Gamma(2)$ with their explicit coset decompositions and indices, and the three explicit
fundamental domains $\mathcal{F}_1 = \mathcal{D}$, $\mathcal{F}_3$, and $\mathcal{F}_6$ together
with their boundary-gluing quotients identifying them with the upper-half-plane orbit spaces of
$\mathrm{SL}_2(\mathbb{Z})$, $\Gamma_\theta$, and $\Gamma(2)$.

## Main declarations

- **Non-real Möbius action & orbit reduction**: `ModularGroup.glMoebiusNonReal`,
  `ModularGroup.instMulActionGLNonReal`, `ModularGroup.coe_toGL_smul_nonReal`,
  `ModularGroup.diagOneNegOneGL`, `ModularGroup.upperHalfPlaneOrbitEquivNonRealOrbit`,
  `ModularGroup.upperHalfPlaneOrbitEquivNonRealOrbitTop`.
- **Theta subgroup & principal level-two subgroup**: `ModularGroup.GammaTheta`,
  `ModularGroup.lowerShearTwo`, `ModularGroup.Gamma_two_le_GammaTheta`,
  `ModularGroup.isCongruenceSubgroup_GammaTheta`, `ModularGroup.map_modTwo_surjective`,
  `ModularGroup.GammaTheta_left_coset_decomp`, `ModularGroup.gammaThetaQuotientEquivFinThree`,
  `ModularGroup.Gamma_two_in_GammaTheta_coset_decomp`,
  `ModularGroup.gammaTwoSubgroupOfGammaThetaEquivFinTwo`,
  `ModularGroup.gammaTwoQuotientEquivFinSix`, `ModularGroup.index_GammaTheta`,
  `ModularGroup.relIndex_Gamma_two_GammaTheta`, `ModularGroup.index_Gamma_two`,
  `ModularGroup.natCard_SL2_ZMod_two`.
- **Fundamental domain $\mathcal{F}_1 = \mathcal{D}$**: `ModularGroup.fdOneRel`,
  `ModularGroup.fdOneSetoid`, `ModularGroup.fdOneRel_iff_orbit`,
  `ModularGroup.fdOneQuotientEquiv`.
- **Fundamental domain $\mathcal{F}_3$ for $\Gamma_\theta$**: `ModularGroup.fdThree`,
  `ModularGroup.exists_smul_mem_fdThree`, `ModularGroup.one_le_normSq_denom_of_mem_fdThree`,
  `ModularGroup.cases_of_mem_fdThree_smul_mem_fdThree`, `ModularGroup.fdThreeRel`,
  `ModularGroup.fdThree_orbit_iff`, `ModularGroup.fdThreeSetoid`,
  `ModularGroup.fdThreeQuotientEquiv`.
- **Fundamental domain $\mathcal{F}_6$ for $\Gamma(2)$**: `ModularGroup.fdSix`,
  `ModularGroup.S_smul_mem_fdSix_of_mem_fdThree`,
  `ModularGroup.mem_fdSix_iff_mem_fdThree_or_S_smul`, `ModularGroup.exists_smul_mem_fdSix`,
  `ModularGroup.cases_of_mem_fdSix_smul_mem_fdSix`, `ModularGroup.fdSixRel`,
  `ModularGroup.fdSix_orbit_iff`, `ModularGroup.fdSixSetoid`,
  `ModularGroup.fdSixQuotientEquiv`.

## References

* Nicolas Hasse, Ross Ogilvie, Martin U. Schmidt, *A New Invariant for Doubly Periodic Solutions
  of the Sinh-Gordon Equation*, arXiv:2610.39935 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix hiding mul_inv_rev zpow_neg zpow_neg_one zpow_add
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Modular

namespace ModularGroup

/-! ### Holomorphic Möbius Action on `ℂ \ ℝ` and Orbit Reduction -/

section NonRealMoebius

/-- Holomorphic Möbius transformation of `g : GL (Fin 2) R` on a non-real complex number
`z ∈ ℂ \ ℝ`, sending `z ↦ (a z + b) / (c z + d)` without complex conjugation. -/
noncomputable def glMoebiusNonReal {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : GL (Fin 2) R) (z : {z : ℂ // z.im ≠ 0}) : {z : ℂ // z.im ≠ 0} :=
  let gR : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g
  ⟨UpperHalfPlane.num gR z.val / UpperHalfPlane.denom gR z.val, by
    rw [UpperHalfPlane.moebius_im]
    exact div_ne_zero (mul_ne_zero gR.det.ne_zero z.property)
      (UpperHalfPlane.normSq_denom_ne_zero gR z.property)⟩

theorem glMoebiusNonReal_def {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : GL (Fin 2) R) (z : {z : ℂ // z.im ≠ 0}) :
    (glMoebiusNonReal g z).val =
      UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g) z.val /
        UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g) z.val := rfl

/-- The holomorphic Möbius action of `GL (Fin 2) R` on `{z : ℂ // z.im ≠ 0}` for any commutative
ring `R` equipped with an `ℝ`-algebra structure. -/
noncomputable instance instMulActionGLNonReal {R : Type*} [CommRing R] [Algebra R ℝ] :
    MulAction (GL (Fin 2) R) {z : ℂ // z.im ≠ 0} where
  smul := glMoebiusNonReal
  one_smul z := by
    ext
    change UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) 1) z.val /
      UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) 1) z.val = z.val
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  mul_smul g h z := by
    set gR : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g with hgR
    set hR : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (algebraMap R ℝ) h with hhR
    have hd_h := UpperHalfPlane.denom_ne_zero_of_im hR z.property
    have hd_g := UpperHalfPlane.denom_ne_zero_of_im gR (glMoebiusNonReal h z).property
    have hd_gh := UpperHalfPlane.denom_ne_zero_of_im (gR * hR) z.property
    ext
    change UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) (g * h)) z.val /
        UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) (g * h)) z.val =
      UpperHalfPlane.num gR (glMoebiusNonReal h z).val /
        UpperHalfPlane.denom gR (glMoebiusNonReal h z).val
    rw [map_mul, ← hgR, ← hhR, div_eq_div_iff hd_gh hd_g, glMoebiusNonReal_def, ← hhR]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul] at hd_h ⊢
    field_simp [hd_h]; ring

@[simp, grind =]
theorem coe_gl_smul_nonReal {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : GL (Fin 2) R) (z : {z : ℂ // z.im ≠ 0}) :
    (g • z).val =
      UpperHalfPlane.num (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g) z.val /
        UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g) z.val := rfl

/-- Imaginary part under the holomorphic Möbius action on `{z : ℂ // z.im ≠ 0}`. -/
theorem im_gl_smul_nonReal {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : GL (Fin 2) R) (z : {z : ℂ // z.im ≠ 0}) :
    (g • z).val.im = algebraMap R ℝ g.det.val * z.val.im /
      Complex.normSq (UpperHalfPlane.denom
        (Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g) z.val) := by
  rw [coe_gl_smul_nonReal, UpperHalfPlane.moebius_im]; congr 2
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply]
  exact (RingHom.map_det (algebraMap R ℝ) g.val).symm

@[simp]
theorem neg_gl_smul_nonReal {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : GL (Fin 2) R) (z : {z : ℂ // z.im ≠ 0}) : (-g) • z = g • z := by
  ext; simp only [coe_gl_smul_nonReal]
  have hneg : Matrix.GeneralLinearGroup.map (algebraMap R ℝ) (-g) =
      -(Matrix.GeneralLinearGroup.map (algebraMap R ℝ) g) := by ext i j; simp
  rw [hneg, UpperHalfPlane.num_neg, UpperHalfPlane.denom_neg, neg_div_neg_eq]

theorem coe_toGL_smul_nonReal {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : SL(2, R)) (τ : ℍ) :
    (g.toGL • (⟨(τ : ℂ), τ.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0})).val = (g • τ : ℍ) := by
  rw [coe_gl_smul_nonReal, UpperHalfPlane.coe_specialLinearGroup_apply]; rfl

/-- The reflection matrix `diag(1, -1)` in `GL(2, ℤ)`, acting on `ℂ \ ℝ` by `z ↦ -z`. -/
def diagOneNegOneGL : GL (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => (1 : ℤ) | 1, 1 => -1 | _, _ => 0
  inv := Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => (1 : ℤ) | 1, 1 => -1 | _, _ => 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem diagOneNegOneGL_apply (i j : Fin 2) :
    diagOneNegOneGL.val i j = match i, j with | 0, 0 => (1 : ℤ) | 1, 1 => -1 | _, _ => 0 := rfl

@[simp]
theorem det_diagOneNegOneGL : diagOneNegOneGL.det = -1 := by
  ext; rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; norm_num

theorem coe_diagOneNegOneGL_smul_nonReal (z : {z : ℂ // z.im ≠ 0}) :
    (diagOneNegOneGL • z).val = -z.val := by
  rw [coe_gl_smul_nonReal]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, div_neg]

/-- Positive witness: `diag(1, -1)` sends `i ∈ ℍ` to `-i` in the lower half-plane. -/
theorem diagOneNegOneGL_smul_I_im_neg :
    (diagOneNegOneGL • (⟨Complex.I, by simp⟩ : {z : ℂ // z.im ≠ 0})).val.im < 0 := by
  rw [coe_diagOneNegOneGL_smul_nonReal]; norm_num

/-- Negative witness: the image of `SL(2, ℤ)` in `GL(2, ℤ)` contains no `det = -1` matrix. -/
theorem not_exists_det_neg_one_toGL_range :
    ¬ ∃ g ∈ (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).range, g.det = -1 := by
  rintro ⟨_, ⟨γ, rfl⟩, hdet⟩
  have h1 : (γ.toGL.det : ℤ) = 1 := by simp
  have h2 : (γ.toGL.det : ℤ) = -1 := congrArg Units.val hdet
  omega

/-- Canonical bijection reducing `G`-orbits on `ℂ \ ℝ` to `(G ∩ SL(2, ℤ))`-orbits on `ℍ` whenever
`G ≤ GL(2, ℤ)` contains a matrix of determinant `-1`. -/
noncomputable def upperHalfPlaneOrbitEquivNonRealOrbit
    (G : Subgroup (GL (Fin 2) ℤ)) (hneg : ∃ g ∈ G, g.det = -1) :
    MulAction.orbitRel.Quotient (G.comap Matrix.SpecialLinearGroup.toGL) ℍ ≃
      MulAction.orbitRel.Quotient G {z : ℂ // z.im ≠ 0} :=
  let toFun : MulAction.orbitRel.Quotient (G.comap Matrix.SpecialLinearGroup.toGL) ℍ →
      MulAction.orbitRel.Quotient G {z : ℂ // z.im ≠ 0} :=
    Quotient.lift
      (fun τ : ℍ ↦ Quotient.mk'' (⟨(τ : ℂ), τ.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0}))
      fun τ₁ τ₂ h ↦ by
        obtain ⟨⟨γ, hγ⟩, hγτ⟩ := MulAction.orbitRel_apply.mp h
        change γ • τ₂ = τ₁ at hγτ
        refine Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨γ.toGL, hγ⟩, ?_⟩)
        ext
        change (γ.toGL • (⟨(τ₂ : ℂ), τ₂.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0})).val = (τ₁ : ℂ)
        rw [coe_toGL_smul_nonReal]; exact congrArg UpperHalfPlane.coe hγτ
  Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | h τ₁ =>
    induction q₂ using Quotient.inductionOn with | h τ₂ =>
    obtain ⟨⟨g, hg⟩, hgz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    change g • (⟨(τ₂ : ℂ), τ₂.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0}) = ⟨(τ₁ : ℂ), τ₁.im_ne_zero⟩ at hgz
    have him_eq : τ₁.im = (g • (⟨(τ₂ : ℂ), τ₂.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0})).val.im :=
      (congrArg (fun u : {z : ℂ // z.im ≠ 0} ↦ u.val.im) hgz).symm
    rw [im_gl_smul_nonReal] at him_eq
    have hdet_pos : (0 : ℝ) < (g.det.val : ℝ) := by
      have hden := UpperHalfPlane.normSq_denom_pos
        (Matrix.GeneralLinearGroup.map (algebraMap ℤ ℝ) g) τ₂.im_ne_zero
      have hmul : 0 < (g.det.val : ℝ) * τ₂.im := by
        have h1 := τ₁.im_pos; rw [him_eq, lt_div_iff₀ hden] at h1; simpa using h1
      exact pos_of_mul_pos_left hmul τ₂.im_pos.le
    have hdet_one : g.val.det = 1 :=
      (Int.units_eq_one_or g.det).elim (congrArg Units.val) fun h1 ↦ by
        have hval : g.det.val = -1 := congrArg Units.val h1
        rw [hval] at hdet_pos; norm_num at hdet_pos
    let γ : SL(2, ℤ) := ⟨g.val, hdet_one⟩
    have hγ_toGL : γ.toGL = g := by ext i j; rfl
    refine Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨γ, by simpa [hγ_toGL] using hg⟩, ?_⟩)
    ext; change ((γ • τ₂ : ℍ) : ℂ) = (τ₁ : ℂ)
    rw [← coe_toGL_smul_nonReal, hγ_toGL]; exact congrArg Subtype.val hgz,
   fun q ↦ Quotient.inductionOn q fun z ↦ by
    rcases lt_or_gt_of_ne z.property with hneg_im | hpos_im
    · obtain ⟨g₀, hg₀, hdet⟩ := hneg
      have him_pos : 0 < (g₀ • z).val.im := by
        rw [im_gl_smul_nonReal, hdet]
        simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul]
        exact div_pos (neg_pos.mpr hneg_im) (UpperHalfPlane.normSq_denom_pos _ z.property)
      exact ⟨Quotient.mk'' ⟨(g₀ • z).val, him_pos⟩,
        Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨g₀, hg₀⟩, rfl⟩)⟩
    · exact ⟨Quotient.mk'' ⟨z.val, hpos_im⟩, rfl⟩⟩

@[simp]
theorem upperHalfPlaneOrbitEquivNonRealOrbit_mk
    (G : Subgroup (GL (Fin 2) ℤ)) (hneg : ∃ g ∈ G, g.det = -1) (τ : ℍ) :
    upperHalfPlaneOrbitEquivNonRealOrbit G hneg (Quotient.mk'' τ) =
      Quotient.mk'' ⟨(τ : ℂ), τ.im_ne_zero⟩ := rfl

/-- Inverse evaluation of `upperHalfPlaneOrbitEquivNonRealOrbit` on points in `ℍ`. -/
theorem upperHalfPlaneOrbitEquivNonRealOrbit_symm_mk_of_im_pos
    (G : Subgroup (GL (Fin 2) ℤ)) (hneg : ∃ g ∈ G, g.det = -1)
    {z : {z : ℂ // z.im ≠ 0}} (hz : 0 < z.val.im) :
    (upperHalfPlaneOrbitEquivNonRealOrbit G hneg).symm (Quotient.mk'' z) =
      Quotient.mk'' ⟨z.val, hz⟩ :=
  (upperHalfPlaneOrbitEquivNonRealOrbit G hneg).symm_apply_eq.mpr rfl

/-- Inverse evaluation of `upperHalfPlaneOrbitEquivNonRealOrbit` on lower-half-plane points via any
`det = -1` element `g₀ ∈ G`. -/
theorem upperHalfPlaneOrbitEquivNonRealOrbit_symm_mk_of_im_neg
    (G : Subgroup (GL (Fin 2) ℤ)) (hneg : ∃ g ∈ G, g.det = -1)
    {g₀ : GL (Fin 2) ℤ} (hg₀ : g₀ ∈ G) (hdet : g₀.det = -1)
    {z : {z : ℂ // z.im ≠ 0}} (hz : z.val.im < 0) :
    (upperHalfPlaneOrbitEquivNonRealOrbit G hneg).symm (Quotient.mk'' z) =
      Quotient.mk'' ⟨(g₀ • z).val, by
        rw [im_gl_smul_nonReal, hdet]
        simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul]
        exact div_pos (neg_pos.mpr hz) (UpperHalfPlane.normSq_denom_pos _ z.property)⟩ := by
  refine (upperHalfPlaneOrbitEquivNonRealOrbit G hneg).symm_apply_eq.mpr ?_
  rw [upperHalfPlaneOrbitEquivNonRealOrbit_mk]
  exact Quotient.sound' (MulAction.orbitRel_apply.mpr
    ⟨⟨g₀⁻¹, inv_mem hg₀⟩, by change g₀⁻¹ • (g₀ • z) = z; rw [inv_smul_smul]⟩)

/-- Full-group specialization: canonical bijection `(ℍ / SL(2, ℤ)) ≃ ((ℂ \ ℝ) / GL(2, ℤ))`. -/
noncomputable def upperHalfPlaneOrbitEquivNonRealOrbitTop :
    MulAction.orbitRel.Quotient SL(2, ℤ) ℍ ≃
      MulAction.orbitRel.Quotient (GL (Fin 2) ℤ) {z : ℂ // z.im ≠ 0} :=
  let toFun : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ →
      MulAction.orbitRel.Quotient (GL (Fin 2) ℤ) {z : ℂ // z.im ≠ 0} :=
    Quotient.lift
      (fun τ : ℍ ↦ Quotient.mk'' (⟨(τ : ℂ), τ.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0}))
      fun τ₁ τ₂ h ↦ by
        obtain ⟨γ, hγτ⟩ := MulAction.orbitRel_apply.mp h
        change γ • τ₂ = τ₁ at hγτ
        refine Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨γ.toGL, ?_⟩)
        ext
        change (γ.toGL • (⟨(τ₂ : ℂ), τ₂.im_ne_zero⟩ : {z : ℂ // z.im ≠ 0})).val = (τ₁ : ℂ)
        rw [coe_toGL_smul_nonReal]; exact congrArg UpperHalfPlane.coe hγτ
  Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ by
    let e := upperHalfPlaneOrbitEquivNonRealOrbit ⊤ ⟨diagOneNegOneGL, trivial, det_diagOneNegOneGL⟩
    induction q₁ using Quotient.inductionOn with | h τ₁ =>
    induction q₂ using Quotient.inductionOn with | h τ₂ =>
    have hq' : e (Quotient.mk'' τ₁) = e (Quotient.mk'' τ₂) := by
      obtain ⟨g, hgz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨g, trivial⟩, hgz⟩)
    obtain ⟨⟨γ, _⟩, hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' (e.injective hq'))
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨γ, hγ⟩),
   fun q ↦ Quotient.inductionOn q fun z ↦ by
    let e := upperHalfPlaneOrbitEquivNonRealOrbit ⊤ ⟨diagOneNegOneGL, trivial, det_diagOneNegOneGL⟩
    obtain ⟨p, hp⟩ := e.surjective (Quotient.mk'' z)
    induction p using Quotient.inductionOn with | h τ =>
    obtain ⟨⟨g, _⟩, hgz⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hp)
    exact ⟨Quotient.mk'' τ, Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨g, hgz⟩)⟩⟩

@[simp]
theorem upperHalfPlaneOrbitEquivNonRealOrbitTop_mk (τ : ℍ) :
    upperHalfPlaneOrbitEquivNonRealOrbitTop (Quotient.mk'' τ) =
      Quotient.mk'' ⟨(τ : ℂ), τ.im_ne_zero⟩ := rfl

end NonRealMoebius

/-! ### Level-Two Congruence Subgroups `GammaTheta` and `Gamma 2` -/

section LevelTwoSubgroups

private abbrev modTwoHom : SL(2, ℤ) →* SL(2, ZMod 2) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact .inl rfl; exact .inr rfl]

private lemma zmod2_mul_eq_one {a b : ZMod 2} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

private lemma modTwo_eq_one_or_S_iff (g : SL(2, ℤ)) :
    (modTwoHom g = 1 ∨ modTwoHom g = modTwoHom S) ↔
      (2 ∣ g 0 0 ∧ 2 ∣ g 1 1) ∨ (2 ∣ g 0 1 ∧ 2 ∣ g 1 0) := by
  have hdvd (n : ℤ) : (n : ZMod 2) = 0 ↔ 2 ∣ n := ZMod.intCast_zmod_eq_zero_iff_dvd n 2
  constructor
  · rintro (h | h)
    · have h01 : (g 0 1 : ZMod 2) = 0 := by
        simpa [modTwoHom] using congrFun (congrFun (congrArg Subtype.val h) 0) 1
      have h10 : (g 1 0 : ZMod 2) = 0 := by
        simpa [modTwoHom] using congrFun (congrFun (congrArg Subtype.val h) 1) 0
      exact .inr ⟨(hdvd _).mp h01, (hdvd _).mp h10⟩
    · have h00 : (g 0 0 : ZMod 2) = 0 := by
        simpa [modTwoHom, coe_S] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
      have h11 : (g 1 1 : ZMod 2) = 0 := by
        simpa [modTwoHom, coe_S] using congrFun (congrFun (congrArg Subtype.val h) 1) 1
      exact .inl ⟨(hdvd _).mp h00, (hdvd _).mp h11⟩
  · have hdet : (g 0 0 : ZMod 2) * (g 1 1 : ZMod 2) - (g 0 1 : ZMod 2) * (g 1 0 : ZMod 2) = 1 := by
      have hg := congrArg (Int.cast (R := ZMod 2)) g.det_coe
      rw [Matrix.det_fin_two] at hg; simpa using hg
    rintro (⟨h00, h11⟩ | ⟨h01, h10⟩)
    · right
      have ha : (g 0 0 : ZMod 2) = 0 := (hdvd _).mpr h00
      have hd : (g 1 1 : ZMod 2) = 0 := (hdvd _).mpr h11
      obtain ⟨hb, hc⟩ := zmod2_mul_eq_one (by
        rwa [ha, hd, zero_mul, zero_sub, ZMod.neg_eq_self_mod_two] at hdet)
      ext i j; fin_cases i <;> fin_cases j <;> simp [modTwoHom, coe_S, ha, hb, hc, hd]
    · left
      have hb : (g 0 1 : ZMod 2) = 0 := (hdvd _).mpr h01
      have hc : (g 1 0 : ZMod 2) = 0 := (hdvd _).mpr h10
      obtain ⟨ha, hd⟩ := zmod2_mul_eq_one (by simpa [hb, hc] using hdet)
      ext i j; fin_cases i <;> fin_cases j <;> simp [modTwoHom, ha, hb, hc, hd]

private lemma modTwoHom_S_sq : modTwoHom S * modTwoHom S = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [modTwoHom, coe_S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma modTwoHom_T_sq : modTwoHom T * modTwoHom T = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [modTwoHom, coe_mul, SL_reduction_mod_hom_val, SpecialLinearGroup.coe_one, coe_T,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply]; decide)

/-- The theta subgroup `Γ_θ ≤ SL(2, ℤ)` consisting of matrices congruent to either `I` or `S`
modulo `2`, equivalently matrices with both diagonal entries even or both off-diagonal entries
even. -/
def GammaTheta : Subgroup SL(2, ℤ) where
  carrier := {g : SL(2, ℤ) | (2 ∣ g 0 0 ∧ 2 ∣ g 1 1) ∨ (2 ∣ g 0 1 ∧ 2 ∣ g 1 0)}
  one_mem' := by right; simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, ← modTwo_eq_one_or_S_iff] at ha hb ⊢; rw [map_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, modTwoHom_S_sq]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, ← modTwo_eq_one_or_S_iff] at ha ⊢; rw [map_inv]
    rcases ha with ha | ha <;> simp [ha, inv_eq_of_mul_eq_one_right modTwoHom_S_sq]

/-- Explicit carrier definition of `ModularGroup.GammaTheta`. -/
theorem GammaTheta_def :
    (GammaTheta : Set SL(2, ℤ)) =
      {g : SL(2, ℤ) | (2 ∣ g 0 0 ∧ 2 ∣ g 1 1) ∨ (2 ∣ g 0 1 ∧ 2 ∣ g 1 0)} := rfl

/-- Membership characterization for `ModularGroup.GammaTheta`. -/
@[simp, grind =]
theorem mem_GammaTheta_iff {g : SL(2, ℤ)} :
    g ∈ GammaTheta ↔ (2 ∣ g 0 0 ∧ 2 ∣ g 1 1) ∨ (2 ∣ g 0 1 ∧ 2 ∣ g 1 0) := Iff.rfl

/-- Modulo-`2` characterization of `ModularGroup.GammaTheta`. -/
theorem mem_GammaTheta_iff_modTwo {g : SL(2, ℤ)} :
    g ∈ GammaTheta ↔
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g = 1 ∨
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g =
          Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) S :=
  (modTwo_eq_one_or_S_iff g).symm

theorem neg_mem_GammaTheta_iff {g : SL(2, ℤ)} : -g ∈ GammaTheta ↔ g ∈ GammaTheta := by
  simp [mem_GammaTheta_iff]

/-- The principal congruence subgroup `Γ(2)` is contained in `Γ_θ`. -/
theorem Gamma_two_le_GammaTheta : CongruenceSubgroup.Gamma 2 ≤ GammaTheta :=
  fun _ hg ↦ mem_GammaTheta_iff_modTwo.mpr (.inl (CongruenceSubgroup.Gamma_mem'.mp hg))

/-- `GammaTheta` is a congruence subgroup of level `2`. -/
theorem isCongruenceSubgroup_GammaTheta : CongruenceSubgroup.IsCongruenceSubgroup GammaTheta :=
  ⟨2, by decide, Gamma_two_le_GammaTheta⟩

/-- `S ∈ Γ_θ` (positive witness). -/
theorem S_mem_GammaTheta : S ∈ GammaTheta := by left; simp [coe_S]

/-- `T ^ 2 ∈ Γ(2)`. -/
private lemma T_sq_mem_Gamma_two : T ^ (2 : ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl

/-- `T ^ 2 ∈ Γ_θ`. -/
theorem T_sq_mem_GammaTheta : T ^ (2 : ℤ) ∈ GammaTheta :=
  Gamma_two_le_GammaTheta T_sq_mem_Gamma_two

/-- `T ∉ Γ_θ` (negative witness). -/
theorem T_notMem_GammaTheta : T ∉ GammaTheta := by simp [mem_GammaTheta_iff, coe_T]

/-- `S ∉ Γ(2)` (negative witness). -/
theorem S_notMem_Gamma_two : S ∉ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]; simp [coe_S]

/-- The lower-triangular level-two shear `[[1, 0], [2, 1]] ∈ Γ(2)`. -/
def lowerShearTwo : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℤ) | 1, 0 => 2 | 1, 1 => 1 | _, _ => 0,
    by rw [Matrix.det_fin_two]; norm_num⟩

@[simp]
theorem coe_lowerShearTwo (i j : Fin 2) :
    lowerShearTwo i j = match i, j with
      | 0, 0 => (1 : ℤ) | 1, 0 => 2 | 1, 1 => 1 | _, _ => 0 := rfl

/-- `lowerShearTwo = S * T ^ (-2) * S⁻¹`. -/
theorem lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv : lowerShearTwo = S * T ^ (-2 : ℤ) * S⁻¹ := by
  ext i j; rw [S_inv, coe_mul, coe_mul, coe_neg, coe_S, coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `lowerShearTwo⁻¹ = S * T ^ 2 * S⁻¹`. -/
theorem lowerShearTwo_inv_eq_S_mul_T_zpow_mul_S_inv :
    lowerShearTwo⁻¹ = S * T ^ (2 : ℤ) * S⁻¹ := by
  simpa [mul_assoc, zpow_neg] using congrArg Inv.inv lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv

theorem lowerShearTwo_mem_Gamma_two : lowerShearTwo ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [coe_lowerShearTwo, Int.cast_one, Int.cast_zero, Int.cast_ofNat, true_and, and_true]
  decide

theorem lowerShearTwo_mem_GammaTheta : lowerShearTwo ∈ GammaTheta :=
  Gamma_two_le_GammaTheta lowerShearTwo_mem_Gamma_two

private lemma modTwo_cases (A : SL(2, ZMod 2)) :
    A = modTwoHom 1 ∨ A = modTwoHom S ∨ A = modTwoHom T ∨
      A = modTwoHom (T * S) ∨ A = modTwoHom (S * T) ∨ A = modTwoHom (T * S * T) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.det_coe; rwa [Matrix.det_fin_two] at h
  have close (g : SL(2, ℤ)) (h00 : A 0 0 = modTwoHom g 0 0) (h01 : A 0 1 = modTwoHom g 0 1)
      (h10 : A 1 0 = modTwoHom g 1 0) (h11 : A 1 1 = modTwoHom g 1 1) : A = modTwoHom g := by
    ext i j; fin_cases i <;> fin_cases j <;> assumption
  rcases zmod2_eq_zero_or_one (A 0 0) with ha | ha
  · rw [ha, zero_mul, zero_sub, ZMod.neg_eq_self_mod_two] at hdet
    obtain ⟨hb, hc⟩ := zmod2_mul_eq_one hdet
    rcases zmod2_eq_zero_or_one (A 1 1) with hd | hd
    · exact .inr (.inl (close S (by simp [modTwoHom, coe_S, ha]) (by simp [modTwoHom, coe_S, hb])
        (by simp [modTwoHom, coe_S, hc]) (by simp [modTwoHom, coe_S, hd])))
    · exact .inr (.inr (.inr (.inr (.inl (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [modTwoHom, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd])))))
  · rcases zmod2_eq_zero_or_one (A 1 1) with hd | hd
    · rw [hd, mul_zero, zero_sub, ZMod.neg_eq_self_mod_two] at hdet
      obtain ⟨hb, hc⟩ := zmod2_mul_eq_one hdet
      exact .inr (.inr (.inr (.inl (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [modTwoHom, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]))))
    · rcases zmod2_eq_zero_or_one (A 0 1) with hb | hb <;>
        rcases zmod2_eq_zero_or_one (A 1 0) with hc | hc
      · exact .inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [modTwoHom, ha, hb, hc, hd])
      · refine .inr (.inr (.inr (.inr (.inr ?_))))
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ha, hb, hc, hd, modTwoHom, map_mul,
            coe_mul, SL_reduction_mod_hom_val, coe_T, coe_S, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; decide)
      · exact .inr (.inr (.inl (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [modTwoHom, coe_T, ha, hb, hc, hd])))
      · exfalso; rw [ha, hb, hc, hd] at hdet; revert hdet; decide

/-- The reduction homomorphism `SL(2, ℤ) → SL(2, ZMod 2)` is surjective. -/
theorem map_modTwo_surjective :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) : SL(2, ℤ) → SL(2, ZMod 2)) :=
  fun A ↦ by
    rcases modTwo_cases A with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨S, rfl⟩
    · exact ⟨T, rfl⟩
    · exact ⟨T * S, rfl⟩
    · exact ⟨S * T, rfl⟩
    · exact ⟨T * S * T, rfl⟩

/-- Explicit left coset decomposition of `SL(2, ℤ)` modulo `GammaTheta` with representatives
`1`, `T`, and `S * T`. -/
theorem GammaTheta_left_coset_decomp (g : SL(2, ℤ)) :
    g ∈ GammaTheta ∨ T⁻¹ * g ∈ GammaTheta ∨ (S * T)⁻¹ * g ∈ GammaTheta := by
  have hT_inv : (modTwoHom T)⁻¹ = modTwoHom T := inv_eq_of_mul_eq_one_right modTwoHom_T_sq
  have hS_inv : (modTwoHom S)⁻¹ = modTwoHom S := inv_eq_of_mul_eq_one_right modTwoHom_S_sq
  rcases modTwo_cases (modTwoHom g) with h | h | h | h | h | h
  · exact .inl (mem_GammaTheta_iff_modTwo.mpr (.inl (by simpa using h)))
  · exact .inl (mem_GammaTheta_iff_modTwo.mpr (.inr h))
  · exact .inr (.inl (mem_GammaTheta_iff_modTwo.mpr (.inl (by
      rw [map_mul, map_inv, h, hT_inv, modTwoHom_T_sq]))))
  · exact .inr (.inl (mem_GammaTheta_iff_modTwo.mpr (.inr (by
      rw [map_mul, map_inv, h, hT_inv, map_mul, ← mul_assoc, modTwoHom_T_sq, one_mul]))))
  · exact .inr (.inr (mem_GammaTheta_iff_modTwo.mpr (.inl (by
      rw [map_mul, map_inv, h, inv_mul_cancel]))))
  · refine .inr (.inr (mem_GammaTheta_iff_modTwo.mpr (.inr ?_)))
    rw [map_mul, map_inv, h, map_mul, mul_inv_rev, hT_inv, hS_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [modTwoHom, map_mul, coe_mul, SL_reduction_mod_hom_val, coe_T, coe_S,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; decide)

/-- Explicit bijection between the left coset space `SL(2, ℤ) ⧸ GammaTheta` and `Fin 3`. -/
noncomputable def gammaThetaQuotientEquivFinThree : SL(2, ℤ) ⧸ GammaTheta ≃ Fin 3 :=
  let rep : Fin 3 → SL(2, ℤ) := ![1, T, S * T]
  (Equiv.ofBijective (fun i : Fin 3 ↦ (rep i : SL(2, ℤ) ⧸ GammaTheta)) ⟨by
    intro i j hij; rw [QuotientGroup.eq] at hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso; change (rep _)⁻¹ * rep _ ∈ GammaTheta at hij
      dsimp [rep] at hij; rw [mem_GammaTheta_iff] at hij
      norm_num [S_inv, coe_T, coe_T_inv, coe_S, Matrix.mul_apply, Fin.sum_univ_two] at hij,
  fun q ↦ Quotient.inductionOn q fun g ↦ by
    rcases GammaTheta_left_coset_decomp g with h | h | h
    · exact ⟨0, QuotientGroup.eq.mpr (by
        change (1 : SL(2, ℤ))⁻¹ * g ∈ GammaTheta; rwa [inv_one, one_mul])⟩
    · exact ⟨1, QuotientGroup.eq.mpr h⟩
    · exact ⟨2, QuotientGroup.eq.mpr h⟩⟩).symm

/-- `GammaTheta` has index `3` in `SL(2, ℤ)`. -/
@[simp]
theorem index_GammaTheta : GammaTheta.index = 3 := by
  rw [Subgroup.index, Nat.card_congr gammaThetaQuotientEquivFinThree, Nat.card_fin]

/-- Explicit coset decomposition of `GammaTheta` modulo `CongruenceSubgroup.Gamma 2`: every
`γ ∈ Γ_θ` satisfies either `γ ∈ Γ(2)` or `S * γ ∈ Γ(2)`. -/
theorem Gamma_two_in_GammaTheta_coset_decomp {g : SL(2, ℤ)} (hg : g ∈ GammaTheta) :
    g ∈ CongruenceSubgroup.Gamma 2 ∨ S * g ∈ CongruenceSubgroup.Gamma 2 :=
  (mem_GammaTheta_iff_modTwo.mp hg).elim (fun h ↦ .inl (CongruenceSubgroup.Gamma_mem'.mpr h))
    (fun h ↦ .inr (by rw [CongruenceSubgroup.Gamma_mem', map_mul, h, modTwoHom_S_sq]))

/-- Explicit bijection between `GammaTheta ⧸ (CongruenceSubgroup.Gamma 2).subgroupOf GammaTheta`
and `Fin 2`. -/
noncomputable def gammaTwoSubgroupOfGammaThetaEquivFinTwo :
    GammaTheta ⧸ (CongruenceSubgroup.Gamma 2).subgroupOf GammaTheta ≃ Fin 2 :=
  let rep : Fin 2 → GammaTheta := ![1, ⟨S, S_mem_GammaTheta⟩]
  (Equiv.ofBijective (fun i : Fin 2 ↦ (rep i :
      GammaTheta ⧸ (CongruenceSubgroup.Gamma 2).subgroupOf GammaTheta)) ⟨by
    intro i j hij; rw [QuotientGroup.eq] at hij
    fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd (by simp [rep, Subgroup.mem_subgroupOf] at hij) S_notMem_Gamma_two
    · have hSinv : S⁻¹ ∈ CongruenceSubgroup.Gamma 2 := by
        simp [rep, Subgroup.mem_subgroupOf] at hij
      exact absurd (inv_inv S ▸ inv_mem hSinv) S_notMem_Gamma_two,
  fun q ↦ Quotient.inductionOn q fun g ↦ by
    rcases Gamma_two_in_GammaTheta_coset_decomp g.property with h | h
    · exact ⟨0, QuotientGroup.eq.mpr (by
        change (1 : GammaTheta)⁻¹ * g ∈ (CongruenceSubgroup.Gamma 2).subgroupOf GammaTheta
        simpa [Subgroup.mem_subgroupOf] using h)⟩
    · refine ⟨1, QuotientGroup.eq.mpr ?_⟩
      change (⟨S, S_mem_GammaTheta⟩ : GammaTheta)⁻¹ * g ∈
        (CongruenceSubgroup.Gamma 2).subgroupOf GammaTheta
      rw [Subgroup.mem_subgroupOf]; change S⁻¹ * g.val ∈ CongruenceSubgroup.Gamma 2
      rw [S_inv, neg_mul, neg_eq_neg_one_mul]
      have hneg : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
        rw [CongruenceSubgroup.Gamma_mem]; simp [show (-1 : ZMod 2) = 1 by decide]
      exact mul_mem hneg h⟩).symm

/-- The relative index `[Γ_θ : Γ(2)]` equals `2`. -/
@[simp]
theorem relIndex_Gamma_two_GammaTheta : (CongruenceSubgroup.Gamma 2).relIndex GammaTheta = 2 := by
  rw [Subgroup.relIndex, Subgroup.index,
    Nat.card_congr gammaTwoSubgroupOfGammaThetaEquivFinTwo, Nat.card_fin]

/-- The subgroup index of `Γ(2)` inside `Γ_θ` equals `2`. -/
@[simp]
theorem index_Gamma_two_subgroupOf_GammaTheta :
    ((CongruenceSubgroup.Gamma 2).subgroupOf GammaTheta).index = 2 :=
  relIndex_Gamma_two_GammaTheta

/-- Explicit bijection between the left coset space `SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 2` and
`Fin 6`. -/
noncomputable def gammaTwoQuotientEquivFinSix :
    SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 2 ≃ Fin 6 :=
  let rep : Fin 6 → SL(2, ℤ) := ![1, S, T, T * S, S * T, T * S * T]
  (Equiv.ofBijective (fun i : Fin 6 ↦ (rep i : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 2)) ⟨by
    intro i j hij; rw [QuotientGroup.eq] at hij
    have heq : modTwoHom (rep i) = modTwoHom (rep j) := by
      have h1 : modTwoHom ((rep i)⁻¹ * rep j) = 1 := CongruenceSubgroup.Gamma_mem'.mp hij
      rwa [map_mul, map_inv, inv_mul_eq_one] at h1
    have h4 : ∀ a b : SL(2, ℤ), modTwoHom a = modTwoHom b →
        ((a 0 0 : ZMod 2), (a 0 1 : ZMod 2), (a 1 0 : ZMod 2), (a 1 1 : ZMod 2)) =
        ((b 0 0 : ZMod 2), (b 0 1 : ZMod 2), (b 1 0 : ZMod 2), (b 1 1 : ZMod 2)) :=
      fun _ _ h ↦ congrArg (fun M : SL(2, ZMod 2) ↦ (M 0 0, M 0 1, M 1 0, M 1 1)) h
    have h' := h4 _ _ heq
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso; dsimp [rep] at h'
      norm_num [coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two] at h',
  fun q ↦ Quotient.inductionOn q fun g ↦ by
    have mk_rep (i : Fin 6) (hi : modTwoHom g = modTwoHom (rep i)) :
        (rep i : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 2) = (g : SL(2, ℤ) ⧸ _) :=
      QuotientGroup.eq.mpr (CongruenceSubgroup.Gamma_mem'.mpr
        (by rw [map_mul, map_inv, inv_mul_eq_one]; exact hi.symm))
    rcases modTwo_cases (modTwoHom g) with h | h | h | h | h | h
    · exact ⟨0, mk_rep 0 h⟩
    · exact ⟨1, mk_rep 1 h⟩
    · exact ⟨2, mk_rep 2 h⟩
    · exact ⟨3, mk_rep 3 h⟩
    · exact ⟨4, mk_rep 4 h⟩
    · exact ⟨5, mk_rep 5 h⟩⟩).symm

/-- The principal congruence subgroup `Γ(2)` has index `6` in `SL(2, ℤ)`. -/
@[simp]
theorem index_Gamma_two : (CongruenceSubgroup.Gamma 2).index = 6 := by
  rw [Subgroup.index, Nat.card_congr gammaTwoQuotientEquivFinSix, Nat.card_fin]

/-- `SL(2, ZMod 2)` has cardinality `6`. -/
theorem natCard_SL2_ZMod_two : Nat.card SL(2, ZMod 2) = 6 := by
  have e : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 2 ≃ SL(2, ZMod 2) :=
    (QuotientGroup.quotientKerEquivOfSurjective modTwoHom map_modTwo_surjective).toEquiv
  rw [← Nat.card_congr e, ← Subgroup.index, index_Gamma_two]

end LevelTwoSubgroups

/-! ### Fundamental Domain `fd` (`\mathcal{F}_1`) and Boundary-Gluing Quotient -/

section DomainOne

private lemma re_S_smul (z : ℍ) : (S • z).re = -z.re / Complex.normSq (z : ℂ) := by
  rw [modular_S_smul, ← coe_re, coe_mk, Complex.inv_re, Complex.neg_re, Complex.normSq_neg, coe_re]

private lemma normSq_S_smul (z : ℍ) :
    Complex.normSq ((S • z : ℍ) : ℂ) = (Complex.normSq (z : ℂ))⁻¹ := by
  rw [modular_S_smul, coe_mk, map_inv₀, Complex.normSq_neg]

private lemma S_mul_S : S * S = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma S_smul_S_smul (z : ℍ) : S • (S • z) = z := by
  rw [← mul_smul, S_mul_S, SL_neg_smul, one_smul]

private lemma eq_smul_of_eq_or_neg {g M : SL(2, ℤ)} {z w : ℍ}
    (h : g = M ∨ g = -M) (hg : g • z = w) : M • z = w :=
  h.elim (fun e ↦ e ▸ hg) (fun e ↦ by simpa [e] using hg)

private lemma S_smul_ρ_eq_T_smul_ρ : S • ρ = T • ρ := by
  rw [UpperHalfPlane.ext_iff, modular_S_smul, modular_T_smul, coe_mk, coe_vadd]
  rw [← mul_one (-(ρ : ℂ))⁻¹, inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr ρ.ne_zero)]
  have hρ := ρ_sq
  grind [Complex.ofReal_one]

/-- Explicit boundary-gluing relation on the standard fundamental domain `𝒟 = ModularGroup.fd`,
identifying the vertical edges `Re z = ±1/2` by `T` and the unit arc `|z|^2 = 1` by `S`. -/
def fdOneRel (z w : 𝒟) : Prop :=
  z.val = w.val ∨ (z.val.re = -1 / 2 ∧ w.val = T • z.val) ∨
    (z.val.re = 1 / 2 ∧ w.val = T⁻¹ • z.val) ∨ (Complex.normSq (z.val : ℂ) = 1 ∧ w.val = S • z.val)

theorem fdOneRel_def (z w : 𝒟) :
    fdOneRel z w ↔ z.val = w.val ∨ (z.val.re = -1 / 2 ∧ w.val = T • z.val) ∨
      (z.val.re = 1 / 2 ∧ w.val = T⁻¹ • z.val) ∨ (Complex.normSq (z.val : ℂ) = 1 ∧
        w.val = S • z.val) :=
  Iff.rfl

/-- Two points of `ModularGroup.fd` lie in the same `SL(2, ℤ)`-orbit if and only if they are
related by `ModularGroup.fdOneRel`. -/
theorem fdOneRel_iff_orbit {z w : 𝒟} : fdOneRel z w ↔ ∃ g : SL(2, ℤ), g • z.val = w.val := by
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
    · exact ⟨1, by simpa using h⟩
    · exact ⟨T, h.symm⟩
    · exact ⟨T⁻¹, h.symm⟩
    · exact ⟨S, h.symm⟩
  · rintro ⟨g, hg⟩
    have hρ_re : (ρ : ℍ).re = -1 / 2 := by norm_num [ρ]
    have hTρ : (1 : ℝ) +ᵥ ρ = T • ρ := (modular_T_smul ρ).symm
    have hTρ_re : ((1 : ℝ) +ᵥ ρ : ℍ).re = 1 / 2 := by rw [vadd_re]; norm_num [ρ]
    have hTS : (T * S) • ((1 : ℝ) +ᵥ ρ) = (1 : ℝ) +ᵥ ρ := by
      rw [hTρ, mul_smul]; conv_lhs => rw [← S_smul_ρ_eq_T_smul_ρ, S_smul_S_smul]
    have hSTinv : (S * T⁻¹) • ((1 : ℝ) +ᵥ ρ) = (1 : ℝ) +ᵥ ρ := by
      rw [hTρ, mul_smul, inv_smul_smul, S_smul_ρ_eq_T_smul_ρ]
    have hST : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)
    have hTinvS : (T⁻¹ * S) • ρ = ρ := stabilizer_ρ.mpr (by simp)
    rcases cases_of_mem_fd_smul_mem_fd z.property (hg ▸ w.property) with h1 | ⟨h1, hre⟩ | ⟨h1,
      hre⟩ |
        ⟨h1, hnorm⟩ | ⟨h1, hz⟩ | ⟨h1, hz⟩ | ⟨h1, hz⟩ | ⟨h1, hz⟩ | ⟨h1, hz⟩ | ⟨h1, hz⟩
    · exact .inl (by simpa using eq_smul_of_eq_or_neg h1 hg)
    · exact .inr (.inl ⟨hre, (eq_smul_of_eq_or_neg h1 hg).symm⟩)
    · exact .inr (.inr (.inl ⟨hre, (eq_smul_of_eq_or_neg h1 hg).symm⟩))
    · exact .inr (.inr (.inr ⟨by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow],
        (eq_smul_of_eq_or_neg h1 hg).symm⟩))
    · exact .inl (by rw [hz]; exact hTS.symm.trans (hz ▸ eq_smul_of_eq_or_neg h1 hg))
    · refine .inr (.inr (.inl ⟨hz ▸ hTρ_re, ?_⟩))
      rw [← eq_smul_of_eq_or_neg h1 hg, hz, mul_assoc, mul_smul, hSTinv]
    · exact .inl (by rw [hz]; exact hSTinv.symm.trans (hz ▸ eq_smul_of_eq_or_neg h1 hg))
    · exact .inl (by rw [hz]; exact hST.symm.trans (hz ▸ eq_smul_of_eq_or_neg h1 hg))
    · refine .inr (.inl ⟨hz ▸ hρ_re, ?_⟩)
      rw [← eq_smul_of_eq_or_neg h1 hg, hz, mul_assoc, mul_smul, hST]
    · exact .inl (by rw [hz]; exact hTinvS.symm.trans (hz ▸ eq_smul_of_eq_or_neg h1 hg))

/-- Boundary-gluing setoid on the standard fundamental domain `ModularGroup.fd`. -/
def fdOneSetoid : Setoid 𝒟 where
  r := fdOneRel
  iseqv := ⟨fun _ ↦ .inl rfl,
    fun h ↦ let ⟨g, hg⟩ := fdOneRel_iff_orbit.mp h
      fdOneRel_iff_orbit.mpr ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun h₁ h₂ ↦ let ⟨g₁, hg₁⟩ := fdOneRel_iff_orbit.mp h₁
      let ⟨g₂, hg₂⟩ := fdOneRel_iff_orbit.mp h₂
      fdOneRel_iff_orbit.mpr ⟨g₂ * g₁, by rw [mul_smul, hg₁, hg₂]⟩⟩

@[simp, grind =]
theorem fdOneSetoid_iff {z w : 𝒟} : fdOneSetoid.r z w ↔ fdOneRel z w := Iff.rfl

/-- Canonical bijection identifying the boundary-glued standard fundamental domain
`Quotient fdOneSetoid` with the orbit space `SL(2, ℤ) \ ℍ`. -/
noncomputable def fdOneQuotientEquiv :
    Quotient fdOneSetoid ≃ MulAction.orbitRel.Quotient SL(2, ℤ) ℍ :=
  let toFun : Quotient fdOneSetoid → MulAction.orbitRel.Quotient SL(2, ℤ) ℍ :=
    Quotient.lift (fun z : 𝒟 ↦ Quotient.mk'' z.val) fun z w h ↦ by
      obtain ⟨g, hg⟩ := fdOneRel_iff_orbit.mp h
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr
        ⟨g⁻¹, by change g⁻¹ • w.val = z.val; rw [← hg, inv_smul_smul]⟩)
  Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | h z =>
    induction q₂ using Quotient.inductionOn with | h w =>
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    change g • w.val = z.val at hg
    exact Quotient.sound' (fdOneRel_iff_orbit.mpr ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩),
   fun q ↦ Quotient.inductionOn q fun z ↦ by
     obtain ⟨g, hg⟩ := exists_smul_mem_fd z
     exact ⟨Quotient.mk'' ⟨g • z, hg⟩, Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)⟩⟩

@[simp]
theorem fdOneQuotientEquiv_mk (z : 𝒟) :
    fdOneQuotientEquiv (Quotient.mk'' z) = Quotient.mk'' z.val := rfl

/-- Positive witness for `fdOneSetoid`: `ρ` and `T • ρ` are glued on the boundary of `𝒟`. -/
theorem fdOneRel_ρ_T_ρ :
    fdOneRel ⟨ρ, ρ_mem_fd⟩ ⟨T • ρ, by
      refine ⟨?_, by rw [re_T_smul]; norm_num [ρ]⟩
      rw [modular_T_smul, coe_vadd, Complex.normSq_apply]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add,
        ρ, coe_mk]
      nlinarith⟩ :=
  .inr (.inl ⟨by norm_num [ρ], rfl⟩)

/-- Negative witness for `fdOneSetoid`: `i` and `ρ` lie in distinct `SL(2, ℤ)`-orbits. -/
theorem not_fdOneRel_I_ρ : ¬ fdOneRel ⟨UpperHalfPlane.I, I_mem_fd⟩ ⟨ρ, ρ_mem_fd⟩ := by
  rintro (h | ⟨hre, -⟩ | ⟨hre, -⟩ | ⟨-, hS⟩)
  · have hre := congrArg UpperHalfPlane.re h; norm_num [ρ] at hre
  · norm_num at hre
  · norm_num at hre
  · rw [stabilizer_I.mpr (by simp)] at hS
    have hre := congrArg UpperHalfPlane.re hS; norm_num [ρ] at hre

end DomainOne

/-! ### Fundamental Domain `fdThree` (`\mathcal{F}_3`) for `GammaTheta` -/

section DomainThree

/-- The closed fundamental domain
`ℱ₃ = {z ∈ ℍ : 1 ≤ |z|² ∧ |Re z| ≤ 1}` for the theta subgroup `GammaTheta`. -/
def fdThree : Set ℍ := {z : ℍ | 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ 1}

theorem fdThree_def : fdThree = {z : ℍ | 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ 1} := rfl

@[simp, grind =]
theorem mem_fdThree_iff {z : ℍ} : z ∈ fdThree ↔ 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ 1 := Iff.rfl

theorem mem_fdThree_iff' {z : ℍ} :
    z ∈ fdThree ↔ 1 ≤ Complex.normSq (z : ℂ) ∧ -1 ≤ z.re ∧ z.re ≤ 1 := by
  rw [mem_fdThree_iff, abs_le]

/-- The standard fundamental domain `𝒟` is contained in `fdThree`. -/
theorem fd_subset_fdThree : 𝒟 ⊆ fdThree := fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (by norm_num)⟩

/-- Positive witness: `i ∈ fdThree`. -/
theorem I_mem_fdThree : UpperHalfPlane.I ∈ fdThree := fd_subset_fdThree I_mem_fd

/-- Positive witness separating `fdThree` from `fd`: `1 + i ∈ fdThree \ fd`. -/
theorem one_add_I_mem_fdThree :
    UpperHalfPlane.mk (1 + Complex.I) (by simp) ∈ fdThree ∧
      UpperHalfPlane.mk (1 + Complex.I) (by simp) ∉ 𝒟 := by
  refine ⟨by simp [mem_fdThree_iff, Complex.normSq_apply], fun h ↦ ?_⟩
  have h2 := h.2; norm_num at h2

/-- Negative witness: `i / 2 ∉ fdThree`. -/
theorem half_I_notMem_fdThree : UpperHalfPlane.mk (Complex.I / 2) (by norm_num) ∉ fdThree := by
  intro h; have h1 := h.1; norm_num [Complex.normSq_apply] at h1

private lemma T_zpow_smul_mem_fdThree_of_mem_fd {w : ℍ} {s : ℤ} (hw : w ∈ 𝒟)
    (hs : s = 1 ∨ s = -1) (hsign : (s : ℝ) * w.re ≤ 0) : T ^ s • w ∈ fdThree := by
  rw [mem_fdThree_iff']
  have hnorm : 1 ≤ w.re * w.re + w.im * w.im := by simpa [Complex.normSq_apply] using hw.1
  have habs := abs_le.mp hw.2
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_T_zpow_smul_eq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im, add_zero,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rcases hs with rfl | rfl <;> push_cast at hsign ⊢ <;> nlinarith
  · rw [re_T_zpow_smul]; rcases hs with rfl | rfl <;> push_cast at hsign ⊢ <;> linarith
  · rw [re_T_zpow_smul]; rcases hs with rfl | rfl <;> push_cast at hsign ⊢ <;> linarith

private lemma T_zpow_S_smul_mem_fdThree_of_mem_fd {w : ℍ} {s : ℤ} (hw : w ∈ 𝒟)
    (hs : s = 1 ∨ s = -1) (hsign : 0 ≤ (s : ℝ) * w.re) : (T ^ s * S) • w ∈ fdThree := by
  rw [mul_smul, mem_fdThree_iff']
  have hpos : 0 < Complex.normSq (w : ℂ) := by linarith [hw.1]
  have habs := abs_le.mp hw.2
  have hSre : (S • w).re = -w.re / Complex.normSq (w : ℂ) := re_S_smul w
  have hSn : (S • w).re * (S • w).re + (S • w).im * (S • w).im = (Complex.normSq (w : ℂ))⁻¹ := by
    simpa [Complex.normSq_apply] using normSq_S_smul w
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hre_div : |(w.re / Complex.normSq (w : ℂ))| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; nlinarith [hw.1, hw.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_T_zpow_smul_eq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im, add_zero,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    have hcalc : ((S • w).re + (s : ℝ)) * ((S • w).re + (s : ℝ)) + (S • w).im * (S • w).im =
        1 + (1 - 2 * (s : ℝ) * w.re) / Complex.normSq (w : ℂ) := by
      have h1 : ((S • w).re + (s : ℝ)) * ((S • w).re + (s : ℝ)) + (S • w).im * (S • w).im =
          (s : ℝ) ^ 2 + 2 * (s : ℝ) * (S • w).re +
            ((S • w).re * (S • w).re + (S • w).im * (S • w).im) := by ring
      rw [h1, hs2, hSn, hSre]; field_simp [hpos.ne']; ring
    rw [hcalc]
    have hnum : 0 ≤ 1 - 2 * (s : ℝ) * w.re := by rcases hs with rfl | rfl <;> push_cast <;> linarith
    linarith [div_nonneg hnum hpos.le]
  · rw [re_T_zpow_smul, hSre, neg_div]
    rcases hs with rfl | rfl
    · push_cast at hsign ⊢; linarith [abs_le.mp hre_div]
    · push_cast at hsign ⊢
      have hwn : 0 ≤ -w.re / Complex.normSq (w : ℂ) := div_nonneg (by linarith) hpos.le
      rw [neg_div] at hwn; linarith [abs_le.mp hre_div]
  · rw [re_T_zpow_smul, hSre, neg_div]
    rcases hs with rfl | rfl
    · push_cast at hsign ⊢
      have hwp : 0 ≤ w.re / Complex.normSq (w : ℂ) := div_nonneg (by linarith) hpos.le
      linarith [abs_le.mp hre_div]
    · push_cast at hsign ⊢; linarith [abs_le.mp hre_div]

/-- Every point of `ℍ` can be moved into `fdThree` by an element of `GammaTheta`. -/
theorem exists_smul_mem_fdThree (z : ℍ) : ∃ γ ∈ GammaTheta, γ • z ∈ fdThree := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  rcases GammaTheta_left_coset_decomp g with h1 | h2 | h3
  · exact ⟨g, h1, fd_subset_fdThree hg⟩
  · rcases le_total (g • z).re 0 with hre | hre
    · have hTg : T * g ∈ GammaTheta := by
        have hEq : T * g = T ^ (2 : ℤ) * (T⁻¹ * g) := by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, mul_assoc]; simp
        exact hEq ▸ mul_mem T_sq_mem_GammaTheta h2
      exact ⟨T * g, hTg, by
        simpa [mul_smul] using T_zpow_smul_mem_fdThree_of_mem_fd hg (.inl rfl) (by simpa)⟩
    · exact ⟨T⁻¹ * g, h2, by
        simpa [mul_smul] using T_zpow_smul_mem_fdThree_of_mem_fd hg (.inr rfl) (by simpa)⟩
  · have hTinvSg : T⁻¹ * S * g ∈ GammaTheta := by
      have hEq : T⁻¹ * S * g = -((S * T)⁻¹ * g) := by
        rw [mul_inv_rev, S_inv, mul_neg, neg_mul, neg_neg, mul_assoc]
      exact hEq ▸ neg_mem_GammaTheta_iff.mpr h3
    rcases le_total (g • z).re 0 with hre | hre
    · exact ⟨T⁻¹ * S * g, hTinvSg, by
        simpa [mul_smul] using
          T_zpow_S_smul_mem_fdThree_of_mem_fd hg (.inr rfl) (by simpa using hre)⟩
    · have hTSg : T * S * g ∈ GammaTheta := by
        have hEq : T * S * g = T ^ (2 : ℤ) * (T⁻¹ * S * g) := by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, mul_assoc]; simp [mul_assoc]
        exact hEq ▸ mul_mem T_sq_mem_GammaTheta hTinvSg
      exact ⟨T * S * g, hTSg, by
        simpa [mul_smul] using
          T_zpow_S_smul_mem_fdThree_of_mem_fd hg (.inl rfl) (by simpa using hre)⟩

private lemma one_le_sq_abs_sub_abs_of_mem_GammaTheta {γ : SL(2, ℤ)} (hγ : γ ∈ GammaTheta) :
    (1 : ℤ) ≤ (|γ 1 0| - |γ 1 1|) ^ 2 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe; rwa [Matrix.det_fin_two] at h
  have hne : |γ 1 0| - |γ 1 1| ≠ 0 := fun h0 ↦ by
    have habs : |γ 1 0| = |γ 1 1| := sub_eq_zero.mp h0
    rcases hγ with ⟨ha, hd⟩ | ⟨-, hc⟩
    · have hc2 : 2 ∣ γ 1 0 :=
        (abs_eq_abs.mp habs).elim (fun h ↦ h ▸ hd) (fun h ↦ h ▸ dvd_neg.mpr hd)
      have h2 := dvd_sub (dvd_mul_of_dvd_left ha (γ 1 1)) (dvd_mul_of_dvd_right hc2 (γ 0 1))
      rw [hdet] at h2; omega
    · have hd2 : 2 ∣ γ 1 1 :=
        (abs_eq_abs.mp habs.symm).elim (fun h ↦ h ▸ hc) (fun h ↦ h ▸ dvd_neg.mpr hc)
      have h2 := dvd_sub (dvd_mul_of_dvd_right hd2 (γ 0 0)) (dvd_mul_of_dvd_right hc (γ 0 1))
      rw [hdet] at h2; omega
  have h1 : (1 : ℤ) ≤ |(|γ 1 0| - |γ 1 1|)| := Int.one_le_abs hne
  nlinarith [sq_abs (|γ 1 0| - |γ 1 1|)]

private lemma normSq_denom_decomp (γ : SL(2, ℤ)) (z : ℍ) :
    Complex.normSq (denom γ z) = (|(γ 1 0 : ℝ)| - |(γ 1 1 : ℝ)|) ^ 2 +
      (γ 1 0 : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) +
      2 * (|(γ 1 0 : ℝ)| * |(γ 1 1 : ℝ)| + (γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re) := by
  have h1 : Complex.normSq (denom γ z) =
      ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) ^ 2 + ((γ 1 0 : ℝ) * z.im) ^ 2 := by
    rw [denom_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]; ring
  rw [h1, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  nlinarith [sq_abs (γ 1 0 : ℝ), sq_abs (γ 1 1 : ℝ)]

private lemma normSq_denom_terms_nonneg {γ : SL(2, ℤ)} (hγ : γ ∈ GammaTheta)
    {z : ℍ} (hz : z ∈ fdThree) :
    (1 : ℝ) ≤ (|(γ 1 0 : ℝ)| - |(γ 1 1 : ℝ)|) ^ 2 ∧
      0 ≤ (γ 1 0 : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) ∧
      0 ≤ |(γ 1 0 : ℝ)| * |(γ 1 1 : ℝ)| + (γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re := by
  refine ⟨by exact_mod_cast one_le_sq_abs_sub_abs_of_mem_GammaTheta hγ,
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.1), ?_⟩
  have hmul : |(γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re| ≤ |(γ 1 0 : ℝ)| * |(γ 1 1 : ℝ)| := by
    rw [abs_mul, abs_mul]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hz.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  linarith [neg_abs_le ((γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re)]

/-- For every `z ∈ fdThree` and `γ ∈ GammaTheta`, `|γ₁₀ z + γ₁₁|² ≥ 1`. -/
theorem one_le_normSq_denom_of_mem_fdThree {γ : SL(2, ℤ)} (hγ : γ ∈ GammaTheta)
    {z : ℍ} (hz : z ∈ fdThree) : 1 ≤ Complex.normSq (denom γ z) := by
  obtain ⟨h1, h2, h3⟩ := normSq_denom_terms_nonneg hγ hz; linarith [normSq_denom_decomp γ z]

/-- Every point of `fdThree` maximizes imaginary part over its `GammaTheta`-orbit. -/
theorem im_smul_le_im_of_mem_fdThree {γ : SL(2, ℤ)} (hγ : γ ∈ GammaTheta)
    {z : ℍ} (hz : z ∈ fdThree) : (γ • z).im ≤ z.im := by
  rw [im_smul_eq_div_normSq]
  exact div_le_self z.im_pos.le (one_le_normSq_denom_of_mem_fdThree hγ hz)

private lemma cases_fdThree_neg_symm {γ : SL(2, ℤ)} {z : ℍ}
    (h : (-γ = 1 ∨ -γ = -1) ∨ ((-γ = T ^ (2 : ℤ) ∨ -γ = -(T ^ (2 : ℤ))) ∧ z.re = -1) ∨
      ((-γ = T ^ (-2 : ℤ) ∨ -γ = -(T ^ (-2 : ℤ))) ∧ z.re = 1) ∨
      ((-γ = S ∨ -γ = -S) ∧ Complex.normSq (z : ℂ) = 1)) :
    (γ = 1 ∨ γ = -1) ∨ ((γ = T ^ (2 : ℤ) ∨ γ = -(T ^ (2 : ℤ))) ∧ z.re = -1) ∨
      ((γ = T ^ (-2 : ℤ) ∨ γ = -(T ^ (-2 : ℤ))) ∧ z.re = 1) ∨
      ((γ = S ∨ γ = -S) ∧ Complex.normSq (z : ℂ) = 1) := by
  have flip (M : SL(2, ℤ)) (hm : -γ = M ∨ -γ = -M) : γ = M ∨ γ = -M :=
    hm.elim (fun h ↦ .inr (neg_eq_iff_eq_neg.mp h)) (fun h ↦ .inl (neg_inj.mp h))
  rcases h with h | ⟨h, hre⟩ | ⟨h, hre⟩ | ⟨h, hn⟩
  · exact .inl (flip 1 h)
  · exact .inr (.inl ⟨flip _ h, hre⟩)
  · exact .inr (.inr (.inl ⟨flip _ h, hre⟩))
  · exact .inr (.inr (.inr ⟨flip _ h, hn⟩))

/-- Complete matrix classification of `γ ∈ GammaTheta` sending a point `z ∈ fdThree` back into
`fdThree`. -/
theorem cases_of_mem_fdThree_smul_mem_fdThree {γ : SL(2, ℤ)} (hγ : γ ∈ GammaTheta)
    {z : ℍ} (hz : z ∈ fdThree) (hgz : γ • z ∈ fdThree) :
    (γ = 1 ∨ γ = -1) ∨
      ((γ = T ^ (2 : ℤ) ∨ γ = -(T ^ (2 : ℤ))) ∧ z.re = -1) ∨
      ((γ = T ^ (-2 : ℤ) ∨ γ = -(T ^ (-2 : ℤ))) ∧ z.re = 1) ∨
      ((γ = S ∨ γ = -S) ∧ Complex.normSq (z : ℂ) = 1) := by
  have him_eq : (γ • z).im = z.im := le_antisymm (im_smul_le_im_of_mem_fdThree hγ hz)
    (by simpa [inv_smul_smul] using im_smul_le_im_of_mem_fdThree (inv_mem hγ) hgz)
  have hden_eq : Complex.normSq (denom γ z) = 1 := by
    rw [im_smul_eq_div_normSq, div_eq_iff (normSq_denom_pos γ z.im_ne_zero).ne'] at him_eq
    exact (mul_left_cancel₀ z.im_ne_zero (by linarith : z.im * 1 = _)).symm
  obtain ⟨hpar, ht2, ht3⟩ := normSq_denom_terms_nonneg hγ hz
  have hdecomp := normSq_denom_decomp γ z
  have hpar_eq : (|(γ 1 0 : ℝ)| - |(γ 1 1 : ℝ)|) ^ 2 = 1 := by linarith
  have ht2_eq : (γ 1 0 : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) = 0 := by linarith
  have ht3_eq : |(γ 1 0 : ℝ)| * |(γ 1 1 : ℝ)| + (γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re = 0 := by linarith
  by_cases hc : γ 1 0 = 0
  · have hstep {M : SL(2, ℤ)} (hM : M ∈ GammaTheta) (hMz : M • z ∈ fdThree)
        (hMc : M 1 0 = 0) (hMa : M 0 0 = 1) :
        (M = 1 ∨ M = -1) ∨ ((M = T ^ (2 : ℤ) ∨ M = -(T ^ (2 : ℤ))) ∧ z.re = -1) ∨
          ((M = T ^ (-2 : ℤ) ∨ M = -(T ^ (-2 : ℤ))) ∧ z.re = 1) ∨
          ((M = S ∨ M = -S) ∧ Complex.normSq (z : ℂ) = 1) := by
      have hMd : M 1 1 = 1 := by
        have hd := M.det_coe; rw [Matrix.det_fin_two, hMa, hMc] at hd; omega
      have ⟨k, hk⟩ : 2 ∣ M 0 1 := hM.elim (fun ⟨ha, _⟩ ↦ by rw [hMa] at ha; omega) And.left
      have hM_eq : M = T ^ (2 * k) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, hMa, hMc, hMd, hk]
      have hre_gz : (M • z).re = z.re + (2 * k : ℤ) := by rw [hM_eq, re_T_zpow_smul]
      have h1R : (-2 : ℝ) ≤ (2 * k : ℤ) := by linarith [(abs_le.mp hMz.2).1, (abs_le.mp hz.2).2]
      have h2R : (2 * k : ℤ) ≤ (2 : ℝ) := by linarith [(abs_le.mp hMz.2).2, (abs_le.mp hz.2).1]
      have h1 : (-2 : ℤ) ≤ 2 * k := by exact_mod_cast h1R
      have h2 : 2 * k ≤ (2 : ℤ) := by exact_mod_cast h2R
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = -1) with rfl | rfl | rfl
      · exact .inl (.inl (by simpa using hM_eq))
      · refine .inr (.inl ⟨.inl (by simpa using hM_eq), ?_⟩)
        rw [show (2 * (1 : ℤ) : ℤ) = 2 from rfl] at hre_gz; push_cast at hre_gz
        linarith [(abs_le.mp hMz.2).2, (abs_le.mp hz.2).1]
      · refine .inr (.inr (.inl ⟨.inl (by simpa using hM_eq), ?_⟩))
        rw [show (2 * (-1 : ℤ) : ℤ) = -2 from rfl] at hre_gz; push_cast at hre_gz
        linarith [(abs_le.mp hMz.2).1, (abs_le.mp hz.2).2]
    have hdet : γ 0 0 * γ 1 1 = 1 := by
      have hd := γ.det_coe; rw [Matrix.det_fin_two, hc] at hd; omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hstep hγ hgz hc ha
    · exact cases_fdThree_neg_symm (hstep (neg_mem_GammaTheta_iff.mpr hγ)
        (by simpa using hgz) (by simp [hc]) (by simp [ha]))
  · have hcR : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hnorm : Complex.normSq (z : ℂ) = 1 :=
      (mul_eq_zero.mp ht2_eq).elim (fun h0 ↦ absurd (sq_eq_zero_iff.mp h0) hcR)
        (fun _ ↦ by linarith)
    have habs_lt : |z.re| < 1 := by
      have hns : z.re * z.re + z.im * z.im = 1 := by simpa [Complex.normSq_apply] using hnorm
      have hsq : z.re ^ 2 < 1 ^ 2 := by nlinarith [mul_pos z.im_pos z.im_pos]
      simpa [abs_one] using sq_lt_sq.mp hsq
    have hd : γ 1 1 = 0 := by
      by_contra hd0
      have hpos_cd : 0 < |(γ 1 0 : ℝ)| * |(γ 1 1 : ℝ)| :=
        mul_pos (abs_pos.mpr hcR) (abs_pos.mpr (Int.cast_ne_zero.mpr hd0))
      have hstrict : |(γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re| < |(γ 1 0 : ℝ)| * |(γ 1 1 : ℝ)| := by
        rw [abs_mul, abs_mul]
        simpa [mul_one] using mul_lt_mul_of_pos_left habs_lt hpos_cd
      linarith [neg_abs_le ((γ 1 0 : ℝ) * (γ 1 1 : ℝ) * z.re)]
    have hc_abs : |γ 1 0| = 1 := by
      have h1 : (γ 1 0 : ℝ) ^ 2 = 1 := by simpa [hd, sq_abs] using hpar_eq
      have h1Z : γ 1 0 ^ 2 = 1 := by exact_mod_cast h1
      have h2 : |γ 1 0| ^ 2 = 1 ^ 2 := by simpa [sq_abs] using h1Z
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h2
    have hstep {M : SL(2, ℤ)} (hM : M ∈ GammaTheta) (hMz : M • z ∈ fdThree)
        (hMc : M 1 0 = 1) (hMd : M 1 1 = 0) : M = S := by
      have hMb : M 0 1 = -1 := by
        have hdet := M.det_coe; rw [Matrix.det_fin_two, hMc, hMd] at hdet; omega
      have ⟨k, hk⟩ : 2 ∣ M 0 0 := hM.elim And.left (fun ⟨_, hc2⟩ ↦ by rw [hMc] at hc2; omega)
      have hM_eq : M = T ^ (2 * k) * S := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, coe_S, hk, hMb, hMc, hMd]
      have hre_gz : (M • z).re = -z.re + (2 * k : ℤ) := by
        rw [hM_eq, mul_smul, re_T_zpow_smul, re_S_smul, hnorm, div_one]
      have h1R : (-2 : ℝ) < (2 * k : ℤ) := by linarith [(abs_le.mp hMz.2).1, (abs_lt.mp habs_lt).1]
      have h2R : (2 * k : ℤ) < (2 : ℝ) := by linarith [(abs_le.mp hMz.2).2, (abs_lt.mp habs_lt).2]
      have h1 : (-2 : ℤ) < 2 * k := by exact_mod_cast h1R
      have h2 : 2 * k < (2 : ℤ) := by exact_mod_cast h2R
      have hk0 : k = 0 := by omega
      simpa [hk0] using hM_eq
    refine .inr (.inr (.inr ⟨?_, hnorm⟩))
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hc_abs with hc1 | hc1
    · exact .inl (hstep hγ hgz hc1 hd)
    · exact .inr (neg_eq_iff_eq_neg.mp (hstep (neg_mem_GammaTheta_iff.mpr hγ)
        (by simpa using hgz) (by simp [hc1]) (by simp [hd])))

/-- Explicit boundary-gluing relation on `fdThree`, identifying the vertical sides `Re z = ±1` by
`T ^ 2` and the unit semicircle `|z|^2 = 1` by `S`. -/
def fdThreeRel (z w : fdThree) : Prop :=
  z.val = w.val ∨ (z.val.re = -1 ∧ w.val = T ^ (2 : ℤ) • z.val) ∨
    (z.val.re = 1 ∧ w.val = T ^ (-2 : ℤ) • z.val) ∨ (Complex.normSq (z.val : ℂ) = 1 ∧
      w.val = S • z.val)

theorem fdThreeRel_def (z w : fdThree) :
    fdThreeRel z w ↔ z.val = w.val ∨ (z.val.re = -1 ∧ w.val = T ^ (2 : ℤ) • z.val) ∨
      (z.val.re = 1 ∧ w.val = T ^ (-2 : ℤ) • z.val) ∨ (Complex.normSq (z.val : ℂ) = 1 ∧
        w.val = S • z.val) :=
  Iff.rfl

/-- Two points of `fdThree` lie in the same `GammaTheta`-orbit if and only if they are related by
`ModularGroup.fdThreeRel`. -/
theorem fdThree_orbit_iff {z w : fdThree} :
    (∃ γ ∈ GammaTheta, γ • z.val = w.val) ↔ fdThreeRel z w := by
  constructor
  · rintro ⟨γ, hγ, hgw⟩
    rcases cases_of_mem_fdThree_smul_mem_fdThree hγ z.property (hgw ▸ w.property) with
      h1 | ⟨h1, hre⟩ | ⟨h1, hre⟩ | ⟨h1, hnorm⟩
    · exact .inl (by simpa using eq_smul_of_eq_or_neg h1 hgw)
    · exact .inr (.inl ⟨hre, (eq_smul_of_eq_or_neg h1 hgw).symm⟩)
    · exact .inr (.inr (.inl ⟨hre, (eq_smul_of_eq_or_neg h1 hgw).symm⟩))
    · exact .inr (.inr (.inr ⟨hnorm, (eq_smul_of_eq_or_neg h1 hgw).symm⟩))
  · rintro (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
    · exact ⟨1, one_mem _, by simpa using h⟩
    · exact ⟨T ^ (2 : ℤ), T_sq_mem_GammaTheta, h.symm⟩
    · exact ⟨T ^ (-2 : ℤ), by simpa [zpow_neg] using inv_mem T_sq_mem_GammaTheta, h.symm⟩
    · exact ⟨S, S_mem_GammaTheta, h.symm⟩

/-- Boundary-gluing setoid on `fdThree`. -/
def fdThreeSetoid : Setoid fdThree where
  r := fdThreeRel
  iseqv := ⟨fun _ ↦ .inl rfl,
    fun h ↦ let ⟨γ, hγ, hgw⟩ := fdThree_orbit_iff.mpr h
      fdThree_orbit_iff.mp ⟨γ⁻¹, inv_mem hγ, by rw [← hgw, inv_smul_smul]⟩,
    fun h₁ h₂ ↦ let ⟨γ₁, hγ₁, h1⟩ := fdThree_orbit_iff.mpr h₁
      let ⟨γ₂, hγ₂, h2⟩ := fdThree_orbit_iff.mpr h₂
      fdThree_orbit_iff.mp ⟨γ₂ * γ₁, mul_mem hγ₂ hγ₁, by rw [mul_smul, h1, h2]⟩⟩

@[simp, grind =]
theorem fdThreeSetoid_iff {z w : fdThree} : fdThreeSetoid.r z w ↔ fdThreeRel z w := Iff.rfl

/-- Canonical bijection identifying the boundary-glued domain `Quotient fdThreeSetoid` with the
orbit space `GammaTheta \ ℍ`. -/
noncomputable def fdThreeQuotientEquiv :
    Quotient fdThreeSetoid ≃ MulAction.orbitRel.Quotient GammaTheta ℍ :=
  let toFun : Quotient fdThreeSetoid → MulAction.orbitRel.Quotient GammaTheta ℍ :=
    Quotient.lift (fun z : fdThree ↦ Quotient.mk'' z.val) fun z w h ↦ by
      obtain ⟨γ, hγ, hgw⟩ := fdThree_orbit_iff.mpr h
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr
        ⟨⟨γ⁻¹, inv_mem hγ⟩, by change γ⁻¹ • w.val = z.val; rw [← hgw, inv_smul_smul]⟩)
  Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | h z =>
    induction q₂ using Quotient.inductionOn with | h w =>
    obtain ⟨⟨γ, hγ⟩, hgw⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    change γ • w.val = z.val at hgw
    exact Quotient.sound' (fdThree_orbit_iff.mp ⟨γ⁻¹, inv_mem hγ, by rw [← hgw, inv_smul_smul]⟩),
   fun q ↦ Quotient.inductionOn q fun z ↦ by
     obtain ⟨γ, hγ, hgz⟩ := exists_smul_mem_fdThree z
     exact ⟨Quotient.mk'' ⟨γ • z, hgz⟩,
       Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨γ, hγ⟩, rfl⟩)⟩⟩

@[simp]
theorem fdThreeQuotientEquiv_mk (z : fdThree) :
    fdThreeQuotientEquiv (Quotient.mk'' z) = Quotient.mk'' z.val := rfl

/-- Positive witness for `fdThreeSetoid`: `-1 + i` and `1 + i` are glued by `T ^ 2`. -/
theorem fdThreeRel_neg_one_add_I_one_add_I :
    fdThreeRel
      ⟨UpperHalfPlane.mk (-1 + Complex.I) (by simp),
        by simp [mem_fdThree_iff, Complex.normSq_apply]⟩
      ⟨UpperHalfPlane.mk (1 + Complex.I) (by simp), one_add_I_mem_fdThree.1⟩ := by
  refine .inr (.inl ⟨by simp, ?_⟩)
  ext; rw [coe_T_zpow_smul_eq]; simp only [Int.cast_ofNat]; ring

/-- Negative witness for `fdThreeSetoid`: `i` and `1 + i` lie in distinct `GammaTheta`-orbits. -/
theorem not_fdThreeRel_I_one_add_I :
    ¬ fdThreeRel ⟨UpperHalfPlane.I, I_mem_fdThree⟩
      ⟨UpperHalfPlane.mk (1 + Complex.I) (by simp), one_add_I_mem_fdThree.1⟩ := by
  rintro (h | ⟨hre, -⟩ | ⟨hre, -⟩ | ⟨-, hS⟩)
  · have hre := congrArg UpperHalfPlane.re h; norm_num at hre
  · norm_num at hre
  · norm_num at hre
  · rw [stabilizer_I.mpr (by simp)] at hS
    have hre := congrArg UpperHalfPlane.re hS; norm_num at hre

end DomainThree

/-! ### Fundamental Domain `fdSix` (`\mathcal{F}_6`) for `CongruenceSubgroup.Gamma 2` -/

section DomainSix

/-- The closed fundamental domain
`ℱ₆ = {z ∈ ℍ : |Re z| ≤ 1 ∧ 1/4 ≤ (Re z - 1/2)² + (Im z)² ∧ 1/4 ≤ (Re z + 1/2)² + (Im z)²}`
for the principal congruence subgroup `Γ(2)`. -/
def fdSix : Set ℍ :=
  {z : ℍ | |z.re| ≤ 1 ∧
    (1 : ℝ) / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧ (1 : ℝ) / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2}

theorem fdSix_def :
    fdSix = {z : ℍ | |z.re| ≤ 1 ∧
      (1 : ℝ) / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧
      (1 : ℝ) / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2} := rfl

@[simp, grind =]
theorem mem_fdSix_iff {z : ℍ} :
    z ∈ fdSix ↔ |z.re| ≤ 1 ∧
      (1 : ℝ) / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧
      (1 : ℝ) / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2 := Iff.rfl

theorem mem_fdSix_iff' {z : ℍ} :
    z ∈ fdSix ↔ (-1 ≤ z.re ∧ z.re ≤ 1) ∧
      (1 : ℝ) / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧
      (1 : ℝ) / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2 := by
  rw [mem_fdSix_iff, abs_le]

/-- `fdThree` is contained in `fdSix`. -/
theorem fdThree_subset_fdSix : fdThree ⊆ fdSix := fun z hz ↦ by
  have hnorm : 1 ≤ z.re * z.re + z.im * z.im := by simpa [Complex.normSq_apply] using hz.1
  have habs := abs_le.mp hz.2
  exact ⟨hz.2, by nlinarith, by nlinarith⟩

/-- Positive witness: `i ∈ fdSix`. -/
theorem I_mem_fdSix : UpperHalfPlane.I ∈ fdSix := fdThree_subset_fdSix I_mem_fdThree

/-- Positive witness separating `fdSix` from `fdThree`: `i / 2 ∈ fdSix \ fdThree`. -/
theorem half_I_mem_fdSix :
    UpperHalfPlane.mk (Complex.I / 2) (by norm_num) ∈ fdSix ∧
      UpperHalfPlane.mk (Complex.I / 2) (by norm_num) ∉ fdThree :=
  ⟨by rw [mem_fdSix_iff]; norm_num, half_I_notMem_fdThree⟩

/-- Negative witness: `1/2 + i/4 ∉ fdSix`. -/
theorem half_add_quarter_I_notMem_fdSix :
    UpperHalfPlane.mk ((1 : ℂ) / 2 + Complex.I / 4) (by norm_num) ∉ fdSix := by
  intro h; have h2 := h.2.1; norm_num at h2

/-- The inversion `S` maps `fdThree` into `fdSix`. -/
theorem S_smul_mem_fdSix_of_mem_fdThree {z : ℍ} (hz : z ∈ fdThree) : S • z ∈ fdSix := by
  have hpos : 0 < Complex.normSq (z : ℂ) := by linarith [hz.1]
  have habs := abs_le.mp hz.2
  have hSre : (S • z).re = -z.re / Complex.normSq (z : ℂ) := re_S_smul z
  have hSn : (S • z).re ^ 2 + (S • z).im ^ 2 = (Complex.normSq (z : ℂ))⁻¹ := by
    simpa [Complex.normSq_apply, sq] using normSq_S_smul z
  refine ⟨?_, ?_, ?_⟩
  · rw [hSre, abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]; exact hz.2.trans hz.1
  · have hcalc : ((S • z).re - 1 / 2) ^ 2 + (S • z).im ^ 2 =
        1 / 4 + (1 + z.re) / Complex.normSq (z : ℂ) := by
      have h1 : ((S • z).re - 1 / 2) ^ 2 + (S • z).im ^ 2 =
          ((S • z).re ^ 2 + (S • z).im ^ 2) - (S • z).re + 1 / 4 := by ring
      rw [h1, hSn, hSre]; field_simp [hpos.ne']; ring
    rw [hcalc]; linarith [div_nonneg (show 0 ≤ 1 + z.re by linarith) hpos.le]
  · have hcalc : ((S • z).re + 1 / 2) ^ 2 + (S • z).im ^ 2 =
        1 / 4 + (1 - z.re) / Complex.normSq (z : ℂ) := by
      have h1 : ((S • z).re + 1 / 2) ^ 2 + (S • z).im ^ 2 =
          ((S • z).re ^ 2 + (S • z).im ^ 2) + (S • z).re + 1 / 4 := by ring
      rw [h1, hSn, hSre]; field_simp [hpos.ne']; ring
    rw [hcalc]; linarith [div_nonneg (show 0 ≤ 1 - z.re by linarith) hpos.le]

/-- Geometric decomposition `ℱ₆ = ℱ₃ ∪ S • ℱ₃`. -/
theorem mem_fdSix_iff_mem_fdThree_or_S_smul {z : ℍ} :
    z ∈ fdSix ↔ z ∈ fdThree ∨ S • z ∈ fdThree := by
  constructor
  · intro hz
    rcases le_total 1 (Complex.normSq (z : ℂ)) with h1 | h1
    · exact .inl ⟨h1, hz.1⟩
    · right
      have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
      have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
      rw [mem_fdThree_iff']
      refine ⟨by rw [normSq_S_smul]; exact (one_le_inv₀ hpos).mpr h1,
        by rw [re_S_smul, le_div_iff₀ hpos, hns]; linarith [hz.2.1],
        by rw [re_S_smul, div_le_iff₀ hpos, hns]; linarith [hz.2.2]⟩
  · rintro (hz | hSz)
    · exact fdThree_subset_fdSix hz
    · rw [← S_smul_S_smul z]; exact S_smul_mem_fdSix_of_mem_fdThree hSz

/-- Every point of `ℍ` can be moved into `fdSix` by an element of `CongruenceSubgroup.Gamma 2`. -/
theorem exists_smul_mem_fdSix (z : ℍ) : ∃ γ ∈ CongruenceSubgroup.Gamma 2, γ • z ∈ fdSix := by
  obtain ⟨γ, hγ, hgz⟩ := exists_smul_mem_fdThree z
  rcases Gamma_two_in_GammaTheta_coset_decomp hγ with h2 | h2
  · exact ⟨γ, h2, fdThree_subset_fdSix hgz⟩
  · exact ⟨S * γ, h2, by rw [mul_smul]; exact S_smul_mem_fdSix_of_mem_fdThree hgz⟩

private lemma neg_mem_Gamma_two_iff {γ : SL(2, ℤ)} :
    -γ ∈ CongruenceSubgroup.Gamma 2 ↔ γ ∈ CongruenceSubgroup.Gamma 2 := by
  have hneg : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem]; simp [show (-1 : ZMod 2) = 1 by decide]
  exact ⟨fun h ↦ by simpa [← neg_eq_neg_one_mul] using mul_mem hneg h,
    fun h ↦ by rw [neg_eq_neg_one_mul]; exact mul_mem hneg h⟩

private lemma eq_S_or_neg_S_of_notMem_Gamma_two {x : SL(2, ℤ)}
    (hxθ : x ∈ GammaTheta) (hx2 : x ∉ CongruenceSubgroup.Gamma 2)
    {u : ℍ} (hu : u ∈ fdThree) (hxu : x • u ∈ fdThree) : x = S ∨ x = -S := by
  have hT_neg2 : T ^ (-2 : ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [zpow_neg] using inv_mem T_sq_mem_Gamma_two
  have hcontra {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma 2) (h : x = M ∨ x = -M) : False :=
    h.elim (fun e ↦ hx2 (e ▸ hM)) (fun e ↦ hx2 (e ▸ neg_mem_Gamma_two_iff.mpr hM))
  rcases cases_of_mem_fdThree_smul_mem_fdThree hxθ hu hxu with h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd (hcontra (one_mem _) h1) id
  · exact absurd (hcontra T_sq_mem_Gamma_two h1) id
  · exact absurd (hcontra hT_neg2 h1) id
  · exact h1

private lemma re_S_smul_eq_iff (z : ℍ) (s : ℝ) :
    (S • z).re = s ↔ z.re + s * (z.re ^ 2 + z.im ^ 2) = 0 := by
  have hpos : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
  rw [re_S_smul, div_eq_iff hpos.ne', Complex.normSq_apply, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  constructor <;> intro h <;> linarith

/-- Complete matrix classification of `γ ∈ CongruenceSubgroup.Gamma 2` sending a point `z ∈ fdSix`
back into `fdSix`. -/
theorem cases_of_mem_fdSix_smul_mem_fdSix {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) {z : ℍ} (hz : z ∈ fdSix) (hgz : γ • z ∈ fdSix) :
    (γ = 1 ∨ γ = -1) ∨
      ((γ = T ^ (2 : ℤ) ∨ γ = -(T ^ (2 : ℤ))) ∧ z.re = -1) ∨
      ((γ = T ^ (-2 : ℤ) ∨ γ = -(T ^ (-2 : ℤ))) ∧ z.re = 1) ∨
      ((γ = lowerShearTwo ∨ γ = -lowerShearTwo) ∧ (z.re + 1 / 2) ^ 2 + z.im ^ 2 = 1 / 4) ∨
      ((γ = lowerShearTwo⁻¹ ∨ γ = -lowerShearTwo⁻¹) ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1 / 4) := by
  have hγθ : γ ∈ GammaTheta := Gamma_two_le_GammaTheta hγ
  rcases mem_fdSix_iff_mem_fdThree_or_S_smul.mp hz with hz3 | hSz3 <;>
    rcases mem_fdSix_iff_mem_fdThree_or_S_smul.mp hgz with hgz3 | hSgz3
  · rcases cases_of_mem_fdThree_smul_mem_fdThree hγθ hz3 hgz3 with h1 | h2 | h3 | ⟨hS | hS, -⟩
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl h3))
    · exact absurd (hS ▸ hγ) S_notMem_Gamma_two
    · exact absurd (neg_mem_Gamma_two_iff.mp (hS ▸ hγ)) S_notMem_Gamma_two
  · have hSγ_not : S * γ ∉ CongruenceSubgroup.Gamma 2 := fun h ↦
      S_notMem_Gamma_two (by simpa [mul_assoc] using mul_mem h (inv_mem hγ))
    rcases eq_S_or_neg_S_of_notMem_Gamma_two (mul_mem S_mem_GammaTheta hγθ) hSγ_not hz3
      (by simpa [mul_smul] using hSgz3) with h1 | h1
    · exact .inl (.inl (mul_left_cancel (a := S) (by simpa using h1)))
    · exact .inl (.inr (mul_left_cancel (a := S) (by rw [mul_neg, mul_one]; exact h1)))
  · have hγSinv_not : γ * S⁻¹ ∉ CongruenceSubgroup.Gamma 2 := fun h ↦
      S_notMem_Gamma_two (inv_inv S ▸ inv_mem (by simpa [mul_assoc] using mul_mem (inv_mem hγ) h))
    have hact : (γ * S⁻¹) • (S • z) = γ • z := by rw [mul_smul, inv_smul_smul]
    rcases eq_S_or_neg_S_of_notMem_Gamma_two (mul_mem hγθ (inv_mem S_mem_GammaTheta))
      hγSinv_not hSz3 (hact ▸ hgz3) with h1 | h1
    · exact .inl (.inr (by calc γ = (γ * S⁻¹) * S := by simp
        _ = S * S := by rw [h1]
        _ = -1 := S_mul_S))
    · exact .inl (.inl (by calc γ = (γ * S⁻¹) * S := by simp
        _ = (-S) * S := by rw [h1]
        _ = 1 := by rw [neg_mul, S_mul_S, neg_neg]))
  · have hconj_mem : S * γ * S⁻¹ ∈ CongruenceSubgroup.Gamma 2 :=
      (CongruenceSubgroup.Gamma_normal 2).conj_mem γ hγ S
    have hact : (S * γ * S⁻¹) • (S • z) = S • (γ • z) := by
      rw [mul_assoc, mul_smul, mul_smul, inv_smul_smul]
    have hconj_eq (M : SL(2, ℤ)) (hM : S * γ * S⁻¹ = M ∨ S * γ * S⁻¹ = -M) :
        γ = S * M * S⁻¹ ∨ γ = -(S * M * S⁻¹) := by
      have hSinv (X : SL(2, ℤ)) : S⁻¹ * X * S = S * X * S⁻¹ := by
        rw [S_inv, neg_mul, neg_mul, mul_neg]
      rcases hM with hM | hM
      · left; calc γ = S⁻¹ * (S * γ * S⁻¹) * S := by simp [mul_assoc]
          _ = S * M * S⁻¹ := by rw [hM, hSinv]
      · right; calc γ = S⁻¹ * (S * γ * S⁻¹) * S := by simp [mul_assoc]
          _ = -(S * M * S⁻¹) := by rw [hM, hSinv, mul_neg, neg_mul]
    rcases cases_of_mem_fdThree_smul_mem_fdThree (Gamma_two_le_GammaTheta hconj_mem) hSz3
      (hact ▸ hSgz3) with h1 | ⟨h1, hre⟩ | ⟨h1, hre⟩ | ⟨hS | hS, -⟩
    · exact .inl (by simpa [mul_assoc] using hconj_eq 1 h1)
    · refine .inr (.inr (.inr (.inr ⟨?_, by linarith [(re_S_smul_eq_iff z (-1)).mp hre]⟩)))
      simpa [lowerShearTwo_inv_eq_S_mul_T_zpow_mul_S_inv] using hconj_eq (T ^ (2 : ℤ)) h1
    · refine .inr (.inr (.inr (.inl ⟨?_, by linarith [(re_S_smul_eq_iff z 1).mp hre]⟩)))
      simpa [lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv] using hconj_eq (T ^ (-2 : ℤ)) h1
    · exact absurd (hS ▸ hconj_mem) S_notMem_Gamma_two
    · exact absurd (neg_mem_Gamma_two_iff.mp (hS ▸ hconj_mem)) S_notMem_Gamma_two

/-- Explicit boundary-gluing relation on `fdSix`, identifying the vertical sides `Re z = ±1` by
`T ^ 2` and the two bottom semicircles `(Re z ± 1/2)² + (Im z)² = 1/4` by `lowerShearTwo`. -/
def fdSixRel (z w : fdSix) : Prop :=
  z.val = w.val ∨ (z.val.re = -1 ∧ w.val = T ^ (2 : ℤ) • z.val) ∨ (z.val.re = 1 ∧
    w.val = T ^ (-2 : ℤ) • z.val) ∨
    ((z.val.re + 1 / 2) ^ 2 + z.val.im ^ 2 = 1 / 4 ∧ w.val = lowerShearTwo • z.val) ∨
    ((z.val.re - 1 / 2) ^ 2 + z.val.im ^ 2 = 1 / 4 ∧ w.val = lowerShearTwo⁻¹ • z.val)

theorem fdSixRel_def (z w : fdSix) :
    fdSixRel z w ↔
      z.val = w.val ∨ (z.val.re = -1 ∧ w.val = T ^ (2 : ℤ) • z.val) ∨
        (z.val.re = 1 ∧ w.val = T ^ (-2 : ℤ) • z.val) ∨
        ((z.val.re + 1 / 2) ^ 2 + z.val.im ^ 2 = 1 / 4 ∧ w.val = lowerShearTwo • z.val) ∨
        ((z.val.re - 1 / 2) ^ 2 + z.val.im ^ 2 = 1 / 4 ∧ w.val = lowerShearTwo⁻¹ • z.val) := Iff.rfl

/-- Two points of `fdSix` lie in the same `Γ(2)`-orbit if and only if they are related by
`ModularGroup.fdSixRel`. -/
theorem fdSix_orbit_iff {z w : fdSix} :
    (∃ γ ∈ CongruenceSubgroup.Gamma 2, γ • z.val = w.val) ↔ fdSixRel z w := by
  constructor
  · rintro ⟨γ, hγ, hgw⟩
    rcases cases_of_mem_fdSix_smul_mem_fdSix hγ z.property (hgw ▸ w.property) with
      h1 | ⟨h1, hre⟩ | ⟨h1, hre⟩ | ⟨h1, hc⟩ | ⟨h1, hc⟩
    · exact .inl (by simpa using eq_smul_of_eq_or_neg h1 hgw)
    · exact .inr (.inl ⟨hre, (eq_smul_of_eq_or_neg h1 hgw).symm⟩)
    · exact .inr (.inr (.inl ⟨hre, (eq_smul_of_eq_or_neg h1 hgw).symm⟩))
    · exact .inr (.inr (.inr (.inl ⟨hc, (eq_smul_of_eq_or_neg h1 hgw).symm⟩)))
    · exact .inr (.inr (.inr (.inr ⟨hc, (eq_smul_of_eq_or_neg h1 hgw).symm⟩)))
  · rintro (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
    · exact ⟨1, one_mem _, by simpa using h⟩
    · exact ⟨T ^ (2 : ℤ), T_sq_mem_Gamma_two, h.symm⟩
    · exact ⟨T ^ (-2 : ℤ), by simpa [zpow_neg] using inv_mem T_sq_mem_Gamma_two, h.symm⟩
    · exact ⟨lowerShearTwo, lowerShearTwo_mem_Gamma_two, h.symm⟩
    · exact ⟨lowerShearTwo⁻¹, inv_mem lowerShearTwo_mem_Gamma_two, h.symm⟩

/-- Boundary-gluing setoid on `fdSix`. -/
def fdSixSetoid : Setoid fdSix where
  r := fdSixRel
  iseqv := ⟨fun _ ↦ .inl rfl,
    fun h ↦ let ⟨γ, hγ, hgw⟩ := fdSix_orbit_iff.mpr h
      fdSix_orbit_iff.mp ⟨γ⁻¹, inv_mem hγ, by rw [← hgw, inv_smul_smul]⟩,
    fun h₁ h₂ ↦ let ⟨γ₁, hγ₁, h1⟩ := fdSix_orbit_iff.mpr h₁
      let ⟨γ₂, hγ₂, h2⟩ := fdSix_orbit_iff.mpr h₂
      fdSix_orbit_iff.mp ⟨γ₂ * γ₁, mul_mem hγ₂ hγ₁, by rw [mul_smul, h1, h2]⟩⟩

@[simp, grind =]
theorem fdSixSetoid_iff {z w : fdSix} : fdSixSetoid.r z w ↔ fdSixRel z w := Iff.rfl

/-- Canonical bijection identifying the boundary-glued domain `Quotient fdSixSetoid` with the
orbit space `Γ(2) \ ℍ`. -/
noncomputable def fdSixQuotientEquiv :
    Quotient fdSixSetoid ≃ MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma 2) ℍ :=
  let toFun : Quotient fdSixSetoid → MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma 2) ℍ :=
    Quotient.lift (fun z : fdSix ↦ Quotient.mk'' z.val) fun z w h ↦ by
      obtain ⟨γ, hγ, hgw⟩ := fdSix_orbit_iff.mpr h
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr
        ⟨⟨γ⁻¹, inv_mem hγ⟩, by change γ⁻¹ • w.val = z.val; rw [← hgw, inv_smul_smul]⟩)
  Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | h z =>
    induction q₂ using Quotient.inductionOn with | h w =>
    obtain ⟨⟨γ, hγ⟩, hgw⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    change γ • w.val = z.val at hgw
    exact Quotient.sound' (fdSix_orbit_iff.mp ⟨γ⁻¹, inv_mem hγ, by rw [← hgw, inv_smul_smul]⟩),
   fun q ↦ Quotient.inductionOn q fun z ↦ by
     obtain ⟨γ, hγ, hgz⟩ := exists_smul_mem_fdSix z
     exact ⟨Quotient.mk'' ⟨γ • z, hgz⟩,
       Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨⟨γ, hγ⟩, rfl⟩)⟩⟩

@[simp]
theorem fdSixQuotientEquiv_mk (z : fdSix) :
    fdSixQuotientEquiv (Quotient.mk'' z) = Quotient.mk'' z.val := rfl

/-- Positive witness for `fdSixSetoid`: the semicircle midpoints `-1/2 + i/2` and `1/2 + i/2` are
glued by `lowerShearTwo`. -/
theorem fdSixRel_semicircle_midpoints :
    fdSixRel
      ⟨UpperHalfPlane.mk (-(1 : ℂ) / 2 + Complex.I / 2) (by norm_num),
        by rw [mem_fdSix_iff]; norm_num⟩
      ⟨UpperHalfPlane.mk ((1 : ℂ) / 2 + Complex.I / 2) (by norm_num),
        by rw [mem_fdSix_iff]; norm_num⟩ := by
  refine .inr (.inr (.inr (.inl ⟨by norm_num, ?_⟩)))
  ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hden : (2 : ℂ) * (-(1 : ℂ) / 2 + Complex.I / 2) + 1 ≠ 0 := by
    have hI : (2 : ℂ) * (-(1 : ℂ) / 2 + Complex.I / 2) + 1 = Complex.I := by ring
    rw [hI]; exact Complex.I_ne_zero
  simp only [coe_lowerShearTwo, map_one, map_zero, map_ofNat, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_ofNat, one_mul, add_zero]
  rw [eq_div_iff hden]; ring_nf; simp only [Complex.I_sq]; ring

/-- Negative witness for `fdSixSetoid`: `i` and `i / 2` lie in distinct `Γ(2)`-orbits. -/
theorem not_fdSixRel_I_half_I :
    ¬ fdSixRel ⟨UpperHalfPlane.I, I_mem_fdSix⟩
      ⟨UpperHalfPlane.mk (Complex.I / 2) (by norm_num), half_I_mem_fdSix.1⟩ := by
  rintro (h | ⟨hre, -⟩ | ⟨hre, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩)
  · have him := congrArg UpperHalfPlane.im h; norm_num at him
  · norm_num at hre
  · norm_num at hre
  · norm_num at hc
  · norm_num at hc

end DomainSix

end ModularGroup
