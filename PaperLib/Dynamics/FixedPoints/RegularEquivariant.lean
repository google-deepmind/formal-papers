module

public import PaperLib.Dynamics.FixedPoints.EquivariantDegree
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Determinant

/-!
# Regular Equivariant Brouwer Degree and Fixed-Subspace Jacobian Signs

This module constructs the concrete regular $G$-equivariant Brouwer degree
`Dynamics.regularEquivariantDegree` on finite-dimensional real normed $G$-representations valued in
the Burnside ring $A(G)$ of a finite group $G$. We establish equivariance of Fréchet derivatives
(`MulAction.IsEquivariant.fderiv_smul`) and continuous linear restriction to fixed-point subspaces
(`Dynamics.fderivRestrictedFixedSubmodule`, `Dynamics.fderivFixedSubmodule`), the
finite-dimensional endomorphism determinant sign (`Dynamics.endDetSign`) and local fixed-point
Jacobian sign (`Dynamics.fixedJacobianSign`), subgroup and orbit-type regular fixed-point degrees
(`Dynamics.fixedPointRegularDegreeSubgroup`, `Dynamics.fixedPointRegularDegree`) with conjugation
invariance across orbit-type representatives, and the reconstructed Burnside-ring degree
`Dynamics.regularEquivariantDegree` together with empty-domain vanishing, excision, disjoint
additivity, identity normalization, downward recurrence, Kronecker existence, and nontrivial
evaluations under $\mathbb{Z}^\times$ acting on $\mathbb{R}$.

## Main declarations

- `MulAction.IsEquivariant.fderiv_smul`, `MulAction.IsEquivariant.mapsTo_fixedSubmodule_fderiv`,
  `Dynamics.fderivRestrictedFixedSubmodule`, `Dynamics.fderivFixedSubmodule`: equivariance of
  Fréchet derivatives and restriction of $Df(x)$ to $V^H$.
- `Dynamics.endDetSign`, `Dynamics.fixedJacobianSign`: finite-dimensional endomorphism determinant
  sign $\mathrm{sgn}\det(A) \in \{-1, 0, 1\} \subset \mathbb{Z}$ and local fixed-point Jacobian sign
  $\iota_H(f, x) = \mathrm{sgn}\det(Df^H(x))$.
- `Dynamics.fixedPointRegularDegreeSubgroup`, `Dynamics.fixedPointRegularDegree`,
  `Dynamics.fixedPointRegularDegree_mk`: regular fixed-point Brouwer degrees over
  $\Omega \cap V^H \cap f^{-1}(0)$ and independence of orbit-type representative.
- `Dynamics.regularEquivariantDegree`, `Dynamics.regularEquivariantDegree_excision`,
  `Dynamics.regularEquivariantDegree_additivity`, `Dynamics.regularEquivariantDegree_id_of_mem`,
  `Dynamics.regularEquivariantDegree_coeff_recurrence`,
  `Dynamics.regularEquivariantDegree_existence`: the regular $G$-equivariant Brouwer degree in
  $A(G)$ and its fundamental properties.
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

private def smulCLE (R : Type*) {G E : Type*} [Semiring R] [Group G]
    [TopologicalSpace E] [AddCommMonoid E] [Module R E] [DistribMulAction G E]
    [SMulCommClass G R E] [ContinuousConstSMul G E] (g : G) : E ≃L[R] E where
  toLinearEquiv := DistribMulAction.toLinearEquiv R E g
  continuous_toFun := continuous_const_smul g
  continuous_invFun := continuous_const_smul g⁻¹

/-- Equivariance of the Fréchet derivative: if $f : V \to W$ is $G$-equivariant between normed
spaces over $R$ with continuous $R$-linear $G$-actions, then
$Df(g \cdot x)(g \cdot v) = g \cdot Df(x)(v)$ for all $g \in G$ and $x, v \in V$. -/
theorem IsEquivariant.fderiv_smul {R G V W : Type*} [NontriviallyNormedField R] [Group G]
    [NormedAddCommGroup V] [NormedSpace R V] [DistribMulAction G V] [SMulCommClass G R V]
    [ContinuousConstSMul G V]
    [NormedAddCommGroup W] [NormedSpace R W] [DistribMulAction G W] [SMulCommClass G R W]
    [ContinuousConstSMul G W]
    {f : V → W} (hf : IsEquivariant G f) (g : G) (x v : V) :
    fderiv R f (g • x) (g • v) = g • fderiv R f x v := by
  let L : V ≃L[R] V := smulCLE R g
  let M : W ≃L[R] W := smulCLE R g
  have hL : ∀ y : V, L y = g • y := fun _ ↦ rfl
  have hLsymm : ∀ y : V, L.symm y = g⁻¹ • y := fun _ ↦ rfl
  have hM : ∀ z : W, M z = g • z := fun _ ↦ rfl
  have hMsymm : ∀ z : W, M.symm z = g⁻¹ • z := fun _ ↦ rfl
  have hfeq : f = M ∘ f ∘ L.symm := funext fun y ↦ by
    simp only [Function.comp_apply, hM, hLsymm, ← isEquivariant_iff.mp hf g (g⁻¹ • y),
      smul_inv_smul]
  by_cases hd : DifferentiableAt R f x
  · have hd_gx : DifferentiableAt R f (g • x) := by
      rw [hfeq]
      have hdf : DifferentiableAt R f (L.symm (g • x)) := by
        rw [hLsymm, inv_smul_smul]; exact hd
      exact M.differentiableAt.comp (g • x) (hdf.comp (g • x) L.symm.differentiableAt)
    have hcomp_eq : f ∘ L = M ∘ f := funext fun y ↦ isEquivariant_iff.mp hf g y
    have h1 : HasFDerivAt (f ∘ L) ((fderiv R f (g • x)).comp (L : V →L[R] V)) x :=
      hd_gx.hasFDerivAt.comp x L.hasFDerivAt
    have h2 : HasFDerivAt (M ∘ f) ((M : W →L[R] W).comp (fderiv R f x)) x :=
      M.hasFDerivAt.comp x hd.hasFDerivAt
    exact DFunLike.congr_fun ((hcomp_eq ▸ h1).unique h2) v
  · have hnd_gx : ¬ DifferentiableAt R f (g • x) := fun hd_gx ↦ hd <| by
      have hfeq' : f = M.symm ∘ f ∘ L := funext fun y ↦ by
        simp only [Function.comp_apply, hMsymm, hL, isEquivariant_iff.mp hf g y, inv_smul_smul]
      rw [hfeq']
      exact M.symm.differentiableAt.comp x (hd_gx.comp x L.differentiableAt)
    simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd_gx]

/-- If $f : V \to W$ is $G$-equivariant and $x \in V^H$, then $Df(x)$ maps $V^H$ into $W^H$. -/
theorem IsEquivariant.mapsTo_fixedSubmodule_fderiv {R G V W : Type*} [NontriviallyNormedField R]
    [Group G] [NormedAddCommGroup V] [NormedSpace R V] [DistribMulAction G V] [SMulCommClass G R V]
    [ContinuousConstSMul G V]
    [NormedAddCommGroup W] [NormedSpace R W] [DistribMulAction G W] [SMulCommClass G R W]
    [ContinuousConstSMul G W]
    {H : Subgroup G} {f : V → W} {x : V} (hf : IsEquivariant G f)
    (hx : x ∈ fixedPointsSet H V) {u : V} (hu : u ∈ Dynamics.fixedSubmodule R H V) :
    fderiv R f x u ∈ Dynamics.fixedSubmodule R H W := by
  rw [Dynamics.mem_fixedSubmodule_iff] at hu ⊢
  intro g hg
  rw [← hf.fderiv_smul g x u, mem_fixedPointsSet_iff.mp hx g hg, hu g hg]

end MulAction

namespace Dynamics

section EquivariantFDerivRestriction

/-- Continuous $R$-linear restriction of $Df(x)$ to $V^H \to_{L[R]} W^H$ for a $G$-equivariant map
$f : V \to W$ at an $H$-fixed point $x \in V^H$. -/
noncomputable def fderivRestrictedFixedSubmodule (R : Type*) {G V W : Type*}
    [NontriviallyNormedField R] [Group G]
    [NormedAddCommGroup V] [NormedSpace R V] [DistribMulAction G V] [SMulCommClass G R V]
    [ContinuousConstSMul G V]
    [NormedAddCommGroup W] [NormedSpace R W] [DistribMulAction G W] [SMulCommClass G R W]
    [ContinuousConstSMul G W]
    {H : Subgroup G} {f : V → W} {x : V}
    (hf : MulAction.IsEquivariant G f) (hx : x ∈ MulAction.fixedPointsSet H V) :
    fixedSubmodule R H V →L[R] fixedSubmodule R H W where
  toLinearMap := (fderiv R f x).toLinearMap.restrict fun _ hu ↦
    hf.mapsTo_fixedSubmodule_fderiv hx hu
  cont := ((fderiv R f x).continuous.comp continuous_subtypeVal).codRestrict fun u ↦
    hf.mapsTo_fixedSubmodule_fderiv hx u.property

/-- Definitional equality for the underlying linear map of
`Dynamics.fderivRestrictedFixedSubmodule`. -/
theorem fderivRestrictedFixedSubmodule_def (R : Type*) {G V W : Type*}
    [NontriviallyNormedField R] [Group G]
    [NormedAddCommGroup V] [NormedSpace R V] [DistribMulAction G V] [SMulCommClass G R V]
    [ContinuousConstSMul G V]
    [NormedAddCommGroup W] [NormedSpace R W] [DistribMulAction G W] [SMulCommClass G R W]
    [ContinuousConstSMul G W]
    {H : Subgroup G} {f : V → W} {x : V}
    (hf : MulAction.IsEquivariant G f) (hx : x ∈ MulAction.fixedPointsSet H V) :
    (fderivRestrictedFixedSubmodule R hf hx).toLinearMap =
      (fderiv R f x).toLinearMap.restrict (fun _ hu ↦ hf.mapsTo_fixedSubmodule_fderiv hx hu) := rfl

/-- Evaluation of `Dynamics.fderivRestrictedFixedSubmodule` coerced back to the ambient codomain
$W$ coincides with `fderiv R f x`. -/
@[simp, grind =]
theorem coe_fderivRestrictedFixedSubmodule_apply {R G V W : Type*}
    [NontriviallyNormedField R] [Group G]
    [NormedAddCommGroup V] [NormedSpace R V] [DistribMulAction G V] [SMulCommClass G R V]
    [ContinuousConstSMul G V]
    [NormedAddCommGroup W] [NormedSpace R W] [DistribMulAction G W] [SMulCommClass G R W]
    [ContinuousConstSMul G W]
    {H : Subgroup G} {f : V → W} {x : V}
    (hf : MulAction.IsEquivariant G f) (hx : x ∈ MulAction.fixedPointsSet H V)
    (u : fixedSubmodule R H V) :
    (fderivRestrictedFixedSubmodule R hf hx u : W) = fderiv R f x u.val := rfl

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

variable (G V) in
/-- Restriction of $Df(x)$ for $f : V \to V$ at $x \in V$ to
$V^H = \mathrm{fixedSubmodule}\ \mathbb{R}\ H\ V$ when $Df(x)(V^H) \subseteq V^H$, and $0$
otherwise. -/
noncomputable def fderivFixedSubmodule
    (H : Subgroup G) (f : V → V) (x : V) : Module.End ℝ (fixedSubmodule ℝ H V) := by
  classical
  exact if hinv : ∀ u ∈ fixedSubmodule ℝ H V, fderiv ℝ f x u ∈ fixedSubmodule ℝ H V then
    (fderiv ℝ f x).toLinearMap.restrict hinv
  else 0

variable (G V) in
/-- Definitional equality for `Dynamics.fderivFixedSubmodule`. -/
theorem fderivFixedSubmodule_def (H : Subgroup G) (f : V → V) (x : V) :
    fderivFixedSubmodule G V H f x =
      @dite _ (∀ u ∈ fixedSubmodule ℝ H V, fderiv ℝ f x u ∈ fixedSubmodule ℝ H V)
        (Classical.propDecidable _) (fun hinv ↦ (fderiv ℝ f x).toLinearMap.restrict hinv)
        (fun _ ↦ 0) := rfl

/-- When $Df(x)$ maps $V^H$ into $V^H$, `fderivFixedSubmodule G V H f x` equals the linear
restriction of $Df(x)$ to $V^H$. -/
theorem fderivFixedSubmodule_eq_restrict {H : Subgroup G} {f : V → V} {x : V}
    (hinv : ∀ u ∈ fixedSubmodule ℝ H V, fderiv ℝ f x u ∈ fixedSubmodule ℝ H V) :
    fderivFixedSubmodule G V H f x = (fderiv ℝ f x).toLinearMap.restrict hinv := by
  rw [fderivFixedSubmodule]; split_ifs; rfl

/-- When $Df(x)$ does not map $V^H$ into $V^H$, `fderivFixedSubmodule G V H f x` is $0$. -/
theorem fderivFixedSubmodule_eq_zero {H : Subgroup G} {f : V → V} {x : V}
    (h : ¬ ∀ u ∈ fixedSubmodule ℝ H V, fderiv ℝ f x u ∈ fixedSubmodule ℝ H V) :
    fderivFixedSubmodule G V H f x = 0 := by
  rw [fderivFixedSubmodule]; split_ifs; rfl

/-- For any $G$-equivariant map $f : V \to V$ and $x \in V^H$, `fderivFixedSubmodule` coincides
with `(fderivRestrictedFixedSubmodule ℝ hf hx).toLinearMap`. -/
theorem fderivFixedSubmodule_eq_toLinearMap_fderivRestrictedFixedSubmodule [ContinuousConstSMul G V]
    {H : Subgroup G} {f : V → V} {x : V} (hf : MulAction.IsEquivariant G f)
    (hx : x ∈ MulAction.fixedPointsSet H V) :
    fderivFixedSubmodule G V H f x = (fderivRestrictedFixedSubmodule ℝ hf hx).toLinearMap := by
  rw [fderivFixedSubmodule_eq_restrict fun _ hu ↦ hf.mapsTo_fixedSubmodule_fderiv hx hu]; rfl

/-- For $\mathrm{Id}_V$, `fderivFixedSubmodule` is the identity endomorphism on $V^H$. -/
@[simp]
theorem fderivFixedSubmodule_id (H : Subgroup G) (x : V) :
    fderivFixedSubmodule G V H id x = LinearMap.id := by
  rw [fderivFixedSubmodule_eq_restrict fun u hu ↦ by simpa [fderiv_id] using hu]
  ext ⟨u, hu⟩; simp [fderiv_id]

/-- For $y \mapsto -y$, `fderivFixedSubmodule` is $-\mathrm{Id}_{V^H}$. -/
@[simp]
theorem fderivFixedSubmodule_neg (H : Subgroup G) (x : V) :
    fderivFixedSubmodule G V H (fun y : V ↦ -y) x = -LinearMap.id := by
  have hfd : fderiv ℝ (fun y : V ↦ -y) x = -ContinuousLinearMap.id ℝ V :=
    (hasFDerivAt_id x).neg.fderiv
  rw [fderivFixedSubmodule_eq_restrict fun _ hu ↦ hfd ▸ (fixedSubmodule ℝ H V).neg_mem hu]
  ext ⟨u, hu⟩; simp [hfd]

end EquivariantFDerivRestriction

section EndDetSign

/-- The integer determinant sign $\mathrm{sgn}\det(A) \in \{-1, 0, 1\} \subset \mathbb{Z}$ of a
linear endomorphism $A \in \mathrm{End}_{\mathbb{R}}(W)$ on a finite-dimensional real vector space
$W$, defined via `Module.finBasis ℝ W` (and equal to `(SignType.sign (LinearMap.det A) : ℤ)` by
`endDetSign_eq_sign`). -/
noncomputable def endDetSign {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : Module.End ℝ W) : ℤ :=
  (SignType.sign ((LinearMap.toMatrix (Module.finBasis ℝ W) (Module.finBasis ℝ W) A).det) : ℤ)

/-- Definitional equality for `Dynamics.endDetSign`. -/
theorem endDetSign_def {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : Module.End ℝ W) :
    endDetSign A = (SignType.sign
      ((LinearMap.toMatrix (Module.finBasis ℝ W) (Module.finBasis ℝ W) A).det) : ℤ) := rfl

/-- On a finite-dimensional real vector space $W$, `endDetSign A` equals the integer sign of
`LinearMap.det A`. -/
@[simp, grind =]
theorem endDetSign_eq_sign {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : Module.End ℝ W) : endDetSign A = (SignType.sign (LinearMap.det A) : ℤ) := by
  rw [endDetSign, LinearMap.det_toMatrix]

/-- `endDetSign A = 1` if and only if `0 < LinearMap.det A`. -/
theorem endDetSign_eq_one_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {A : Module.End ℝ W} : endDetSign A = 1 ↔ 0 < LinearMap.det A := by
  rw [endDetSign_eq_sign]
  rcases lt_trichotomy 0 (LinearMap.det A) with hpos | heq | hneg
  · simp [sign_pos hpos, hpos]
  · simp [← heq]
  · simp [sign_neg hneg, not_lt.mpr hneg.le]

/-- `endDetSign A = -1` if and only if `LinearMap.det A < 0`. -/
theorem endDetSign_eq_neg_one_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {A : Module.End ℝ W} : endDetSign A = -1 ↔ LinearMap.det A < 0 := by
  rw [endDetSign_eq_sign]
  rcases lt_trichotomy 0 (LinearMap.det A) with hpos | heq | hneg
  · simp [sign_pos hpos, not_lt.mpr hpos.le]
  · simp [← heq]
  · simp [sign_neg hneg, hneg]

/-- `endDetSign A = 0` if and only if `LinearMap.det A = 0`. -/
theorem endDetSign_eq_zero_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {A : Module.End ℝ W} : endDetSign A = 0 ↔ LinearMap.det A = 0 := by
  rw [endDetSign_eq_sign]
  rcases lt_trichotomy 0 (LinearMap.det A) with hpos | heq | hneg
  · simp [sign_pos hpos, hpos.ne']
  · simp [← heq]
  · simp [sign_neg hneg, hneg.ne]

/-- Multiplicativity of `endDetSign`: $\mathrm{sgn}\det(A B) = \mathrm{sgn}\det(A) \cdot
\mathrm{sgn}\det(B)$. -/
theorem endDetSign_mul {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A B : Module.End ℝ W) : endDetSign (A * B) = endDetSign A * endDetSign B := by
  rw [endDetSign_eq_sign, endDetSign_eq_sign, endDetSign_eq_sign, Module.End.mul_eq_comp,
    LinearMap.det_comp, sign_mul, SignType.coe_mul]

/-- Conjugation invariance of `endDetSign` along a linear equivalence
$e : W_1 \simeq_{\mathbb{R}} W_2$. -/
theorem endDetSign_conj {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [FiniteDimensional ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [FiniteDimensional ℝ W₂]
    (A : Module.End ℝ W₁) (e : W₁ ≃ₗ[ℝ] W₂) :
    endDetSign (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap) = endDetSign A := by
  rw [endDetSign_eq_sign, endDetSign_eq_sign, LinearMap.det_conj]

/-- Multiplicativity of `endDetSign` across a direct product of finite-dimensional real vector
spaces. -/
theorem endDetSign_prodMap {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [FiniteDimensional ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [FiniteDimensional ℝ W₂]
    (A₁ : Module.End ℝ W₁) (A₂ : Module.End ℝ W₂) :
    endDetSign (LinearMap.prodMap A₁ A₂) = endDetSign A₁ * endDetSign A₂ := by
  rw [endDetSign_eq_sign, endDetSign_eq_sign, endDetSign_eq_sign, LinearMap.det_prodMap, sign_mul,
    SignType.coe_mul]

/-- The determinant sign of the identity endomorphism on a finite-dimensional real vector space is
$1$. -/
theorem endDetSign_id {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    endDetSign (LinearMap.id : Module.End ℝ W) = 1 := by simp [endDetSign_eq_sign]

/-- On a finite-dimensional real vector space $W$, $\mathrm{sgn}\det(-\mathrm{Id}_W) =
(-1)^{\dim_{\mathbb{R}} W}$. -/
theorem endDetSign_neg_id {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    endDetSign (-LinearMap.id : Module.End ℝ W) = (-1 : ℤ) ^ Module.finrank ℝ W := by
  have hsmul : (-LinearMap.id : Module.End ℝ W) = (-1 : ℝ) • LinearMap.id := by ext; simp
  rw [endDetSign_eq_sign, hsmul, LinearMap.det_smul, LinearMap.det_id, mul_one]
  induction Module.finrank ℝ W with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, sign_mul, SignType.coe_mul, ih]; norm_num

/-- On any nontrivial finite-dimensional real vector space $W$, $\mathrm{sgn}\det(0_W) = 0$. -/
theorem endDetSign_zero {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [Nontrivial W] : endDetSign (0 : Module.End ℝ W) = 0 := by
  have h0 : (0 : Module.End ℝ W) = (0 : ℝ) • LinearMap.id := (zero_smul _ _).symm
  rw [endDetSign_eq_sign, h0, LinearMap.det_smul, zero_pow Module.finrank_pos.ne', zero_mul,
    sign_zero, SignType.coe_zero]

end EndDetSign

section RegularDegreeCore

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

variable (G V) in
/-- The local fixed-point Jacobian sign $\iota_H(f, x) = \mathrm{sgn}\det Df^H(x) \in \mathbb{Z}$
of $f : V \to V$ on $V^H$ at $x \in V$ for a finite-dimensional real normed $G$-representation $V$.
-/
noncomputable def fixedJacobianSign (H : Subgroup G) (f : V → V) (x : V) : ℤ :=
  endDetSign (fderivFixedSubmodule G V H f x)

/-- Characterization of `fixedJacobianSign` as `endDetSign` of `fderivFixedSubmodule`. -/
theorem fixedJacobianSign_eq_endDetSign (H : Subgroup G) (f : V → V) (x : V) :
    fixedJacobianSign G V H f x = endDetSign (fderivFixedSubmodule G V H f x) := rfl

/-- The local fixed-point Jacobian sign of $\mathrm{Id}_V$ on $V^H$ is $1$. -/
@[simp]
theorem fixedJacobianSign_id (H : Subgroup G) (x : V) : fixedJacobianSign G V H id x = 1 := by
  rw [fixedJacobianSign_eq_endDetSign, fderivFixedSubmodule_id, endDetSign_id]

/-- The local fixed-point Jacobian sign of $y \mapsto -y$ on $V^H$ is
$(-1)^{\dim_{\mathbb{R}} V^H}$. -/
@[simp]
theorem fixedJacobianSign_neg (H : Subgroup G) (x : V) :
    fixedJacobianSign G V H (fun y : V ↦ -y) x =
      (-1 : ℤ) ^ Module.finrank ℝ (fixedSubmodule ℝ H V) := by
  rw [fixedJacobianSign_eq_endDetSign, fderivFixedSubmodule_neg, endDetSign_neg_id]

variable (G V) in
/-- The regular fixed-point Brouwer degree $\deg_{\mathrm{reg}}(f^H, \Omega^H) \in \mathbb{Z}$ on
$V^H$ for $H \le G$, summing `fixedJacobianSign G V H f x` over
$x \in \Omega \cap V^H \cap f^{-1}(0)$. -/
noncomputable def fixedPointRegularDegreeSubgroup (H : Subgroup G) (f : V → V) (Ω : Set V) : ℤ :=
  ∑ᶠ x ∈ {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0}, fixedJacobianSign G V H f x

/-- Rewriting `fixedPointRegularDegreeSubgroup` as a bounded `finsum` over
$\{x \in \Omega \cap V^H \mid f(x) = 0\}$. -/
theorem fixedPointRegularDegreeSubgroup_eq_finsum_mem (H : Subgroup G) (f : V → V) (Ω : Set V) :
    fixedPointRegularDegreeSubgroup G V H f Ω =
      ∑ᶠ x ∈ {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0},
        fixedJacobianSign G V H f x := rfl

variable (G V) in
/-- The regular fixed-point Brouwer degree $\deg_{\mathrm{reg}}(o_L, f, \Omega) \in \mathbb{Z}$
associated with an orbit type $o_L = (L) \in \Phi(G)$. -/
noncomputable def fixedPointRegularDegree (oL : OrbitType G) (f : V → V) (Ω : Set V) : ℤ :=
  fixedPointRegularDegreeSubgroup G V oL.out f Ω

/-- Expresses `fixedPointRegularDegree` at $o_L$ in terms of `fixedPointRegularDegreeSubgroup` at
$o_L.\mathrm{out}$. -/
theorem fixedPointRegularDegree_eq_subgroup (oL : OrbitType G) (f : V → V) (Ω : Set V) :
    fixedPointRegularDegree G V oL f Ω = fixedPointRegularDegreeSubgroup G V oL.out f Ω := rfl

/-- Rewriting `fixedPointRegularDegree` as a bounded `finsum` over
$\{x \in \Omega \cap V^{o_L.\mathrm{out}} \mid f(x) = 0\}$. -/
theorem fixedPointRegularDegree_eq_finsum_mem (oL : OrbitType G) (f : V → V) (Ω : Set V) :
    fixedPointRegularDegree G V oL f Ω =
      ∑ᶠ x ∈ {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V ∧ f x = 0},
        fixedJacobianSign G V oL.out f x := rfl

end RegularDegreeCore

section FixedSubmoduleConjugation

/-- Scalar action by $g \in G$ maps $V^{H_1}$ into $V^{H_2}$ whenever $g H_1 g^{-1} = H_2$. -/
theorem smul_mem_fixedPointsSet_of_conj {G V : Type*} [Group G] [MulAction G V]
    {H₁ H₂ : Subgroup G} {g : G} (hconj : MulAut.conj g • H₁ = H₂) {x : V}
    (hx : x ∈ MulAction.fixedPointsSet H₁ V) : g • x ∈ MulAction.fixedPointsSet H₂ V := by
  rw [MulAction.mem_fixedPointsSet_iff] at hx ⊢
  intro h₂ hh₂
  rw [← hconj] at hh₂
  have hh₁ : (MulAut.conj g)⁻¹ h₂ ∈ H₁ := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh₂
  calc h₂ • g • x = g • ((MulAut.conj g)⁻¹ h₂) • x := by
        simp [MulAut.conj_symm_apply, mul_smul]
    _ = g • x := by rw [hx _ hh₁]

/-- Linear isomorphism $V^{H_1} \simeq_{\mathbb{R}} V^{H_2}$ induced by scalar action of $g \in G$
when $g H_1 g^{-1} = H_2$. -/
def fixedSubmoduleConjEquiv {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] {H₁ H₂ : Subgroup G} (g : G)
    (hconj : MulAut.conj g • H₁ = H₂) :
    fixedSubmodule ℝ H₁ V ≃ₗ[ℝ] fixedSubmodule ℝ H₂ V where
  toFun u := ⟨g • u.val, smul_mem_fixedPointsSet_of_conj hconj u.property⟩
  invFun w := ⟨g⁻¹ • w.val, smul_mem_fixedPointsSet_of_conj
    (by rw [← hconj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]) w.property⟩
  left_inv u := Subtype.ext (inv_smul_smul g u.val)
  right_inv w := Subtype.ext (smul_inv_smul g w.val)
  map_add' u₁ u₂ := Subtype.ext (smul_add g u₁.val u₂.val)
  map_smul' r u := Subtype.ext (smul_comm g r u.val)

/-- Definitional equality for `Dynamics.fixedSubmoduleConjEquiv`. -/
theorem fixedSubmoduleConjEquiv_def {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] {H₁ H₂ : Subgroup G} (g : G)
    (hconj : MulAut.conj g • H₁ = H₂) :
    fixedSubmoduleConjEquiv (V := V) g hconj =
      { toFun := fun u ↦ ⟨g • u.val, smul_mem_fixedPointsSet_of_conj hconj u.property⟩
        invFun := fun w ↦ ⟨g⁻¹ • w.val, smul_mem_fixedPointsSet_of_conj
          (by rw [← hconj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]) w.property⟩
        left_inv := fun u ↦ Subtype.ext (inv_smul_smul g u.val)
        right_inv := fun w ↦ Subtype.ext (smul_inv_smul g w.val)
        map_add' := fun u₁ u₂ ↦ Subtype.ext (smul_add g u₁.val u₂.val)
        map_smul' := fun r u ↦ Subtype.ext (smul_comm g r u.val) } := rfl

/-- Applying `Dynamics.fixedSubmoduleConjEquiv g hconj` acts as scalar multiplication by $g$. -/
@[simp, grind =]
theorem coe_fixedSubmoduleConjEquiv_apply {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] {H₁ H₂ : Subgroup G} (g : G)
    (hconj : MulAut.conj g • H₁ = H₂) (u : fixedSubmodule ℝ H₁ V) :
    (fixedSubmoduleConjEquiv g hconj u : V) = g • u.val := rfl

/-- Applying the inverse of `Dynamics.fixedSubmoduleConjEquiv g hconj` acts as scalar
multiplication by $g^{-1}$. -/
@[simp, grind =]
theorem coe_fixedSubmoduleConjEquiv_symm_apply {G V : Type*} [Group G] [AddCommMonoid V]
    [Module ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {H₁ H₂ : Subgroup G} (g : G)
    (hconj : MulAut.conj g • H₁ = H₂) (w : fixedSubmodule ℝ H₂ V) :
    ((fixedSubmoduleConjEquiv g hconj).symm w : V) = g⁻¹ • w.val := rfl

end FixedSubmoduleConjugation

section RegularDegreeProperties

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- Conjugation invariance of `fixedJacobianSign`: if $g H_1 g^{-1} = H_2$ and $f : V \to V$ is
$G$-equivariant, then $\iota_{H_2}(f, g \cdot x) = \iota_{H_1}(f, x)$ at every $x \in V^{H_1}$. -/
theorem fixedJacobianSign_smul_of_conj [ContinuousConstSMul G V] {H₁ H₂ : Subgroup G} {g : G}
    (hconj : MulAut.conj g • H₁ = H₂) {f : V → V} (hf : MulAction.IsEquivariant G f)
    {x : V} (hx : x ∈ MulAction.fixedPointsSet H₁ V) :
    fixedJacobianSign G V H₂ f (g • x) = fixedJacobianSign G V H₁ f x := by
  have hgx : g • x ∈ MulAction.fixedPointsSet H₂ V := smul_mem_fixedPointsSet_of_conj hconj hx
  have hconj_fderiv : fderivFixedSubmodule G V H₂ f (g • x) =
      (fixedSubmoduleConjEquiv (V := V) g hconj).toLinearMap ∘ₗ
        fderivFixedSubmodule G V H₁ f x ∘ₗ
        (fixedSubmoduleConjEquiv (V := V) g hconj).symm.toLinearMap := by
    rw [fderivFixedSubmodule_eq_restrict (fun _ hu ↦ hf.mapsTo_fixedSubmodule_fderiv hgx hu),
      fderivFixedSubmodule_eq_restrict (fun _ hu ↦ hf.mapsTo_fixedSubmodule_fderiv hx hu)]
    ext w
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_fixedSubmoduleConjEquiv_apply, LinearMap.coe_restrict_apply,
      coe_fixedSubmoduleConjEquiv_symm_apply, ContinuousLinearMap.coe_coe]
    rw [← hf.fderiv_smul g x (g⁻¹ • w.val), smul_inv_smul]
  rw [fixedJacobianSign_eq_endDetSign, fixedJacobianSign_eq_endDetSign, hconj_fderiv,
    endDetSign_conj]

/-- Conjugation invariance of `fixedPointRegularDegreeSubgroup`: conjugate subgroups $H_1, H_2$ have
equal regular fixed-point degrees for any $G$-equivariant map $f$ on a $G$-invariant domain
$\Omega$. -/
theorem fixedPointRegularDegreeSubgroup_eq_of_isConjugate [ContinuousConstSMul G V]
    {H₁ H₂ : Subgroup G} (hconj : Subgroup.IsConjugate H₁ H₂) {f : V → V} {Ω : Set V}
    (hf : MulAction.IsEquivariant G f) (hΩ : PaperLib.MulAction.IsInvariantSet G Ω) :
    fixedPointRegularDegreeSubgroup G V H₁ f Ω = fixedPointRegularDegreeSubgroup G V H₂ f Ω := by
  rcases Subgroup.isConjugate_iff.mp hconj with ⟨g, hg⟩
  set S₁ := {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H₁ V ∧ f x = 0}
  set S₂ := {y : V | y ∈ Ω ∩ MulAction.fixedPointsSet H₂ V ∧ f y = 0}
  have himg : (g • ·) '' S₁ = S₂ := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hxΩ, hxH⟩, hfx⟩, rfl⟩
      refine ⟨⟨hΩ.smul_mem g hxΩ, smul_mem_fixedPointsSet_of_conj hg hxH⟩, ?_⟩
      rw [MulAction.isEquivariant_iff.mp hf g x, hfx, smul_zero]
    · rintro ⟨⟨hyΩ, hyH⟩, hfy⟩
      have hg' : MulAut.conj g⁻¹ • H₂ = H₁ := by
        rw [← hg, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      refine ⟨g⁻¹ • y, ⟨⟨hΩ.smul_mem g⁻¹ hyΩ, smul_mem_fixedPointsSet_of_conj hg' hyH⟩, ?_⟩,
        smul_inv_smul g y⟩
      rw [MulAction.isEquivariant_iff.mp hf g⁻¹ y, hfy, smul_zero]
  rw [fixedPointRegularDegreeSubgroup_eq_finsum_mem,
    fixedPointRegularDegreeSubgroup_eq_finsum_mem]
  change (∑ᶠ x ∈ S₁, fixedJacobianSign G V H₁ f x) = ∑ᶠ y ∈ S₂, fixedJacobianSign G V H₂ f y
  rw [← himg, finsum_mem_image (MulAction.injective g).injOn]
  exact finsum_mem_congr rfl fun x hx ↦ (fixedJacobianSign_smul_of_conj hg hf hx.1.2).symm

/-- Representative independence: evaluating `fixedPointRegularDegree` on `OrbitType.mk H` agrees
with `fixedPointRegularDegreeSubgroup G V H f Ω` for any $G$-equivariant $f$ and $G$-invariant
$\Omega$. -/
theorem fixedPointRegularDegree_mk [ContinuousConstSMul G V] (H : Subgroup G) {f : V → V}
    {Ω : Set V} (hf : MulAction.IsEquivariant G f) (hΩ : PaperLib.MulAction.IsInvariantSet G Ω) :
    fixedPointRegularDegree G V (OrbitType.mk H) f Ω =
      fixedPointRegularDegreeSubgroup G V H f Ω := by
  refine fixedPointRegularDegreeSubgroup_eq_of_isConjugate ?_ hf hΩ
  exact OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))

variable (G V) in
/-- The concrete regular $G$-equivariant Brouwer degree
$G\text{-}\deg_{\mathrm{reg}}(f, \Omega) \in A(G)$ reconstructed from `fixedPointRegularDegree` via
`BurnsideRing.ofMarks`. -/
noncomputable def regularEquivariantDegree [Finite G] (f : V → V) (Ω : Set V) : BurnsideRing G :=
  BurnsideRing.ofMarks fun oL ↦ fixedPointRegularDegree G V oL f Ω

/-- Characterization of `regularEquivariantDegree` via `BurnsideRing.ofMarks` applied to
`fixedPointRegularDegree`. -/
theorem regularEquivariantDegree_eq_ofMarks [Finite G] (f : V → V) (Ω : Set V) :
    regularEquivariantDegree G V f Ω =
      BurnsideRing.ofMarks fun oL ↦ fixedPointRegularDegree G V oL f Ω := rfl

/-- The fixed-point regular Brouwer degree on $\emptyset$ is $0$. -/
@[simp]
theorem fixedPointRegularDegreeSubgroup_empty (H : Subgroup G) (f : V → V) :
    fixedPointRegularDegreeSubgroup G V H f ∅ = 0 := by
  simp [fixedPointRegularDegreeSubgroup]

/-- The orbit-type fixed-point regular Brouwer degree on $\emptyset$ is $0$. -/
@[simp]
theorem fixedPointRegularDegree_empty (oL : OrbitType G) (f : V → V) :
    fixedPointRegularDegree G V oL f ∅ = 0 := by
  simp [fixedPointRegularDegree_eq_subgroup]

/-- The regular $G$-equivariant Brouwer degree on $\emptyset$ is $0 \in A(G)$. -/
@[simp]
theorem regularEquivariantDegree_empty [Finite G] (f : V → V) :
    regularEquivariantDegree G V f ∅ = 0 := by
  simp [regularEquivariantDegree_eq_ofMarks]

/-- Excision for `fixedPointRegularDegreeSubgroup`: if $\Omega_0 \subseteq \Omega$ contains all
zeros of $f$ in $\Omega$, then the fixed-point regular degrees on $\Omega$ and $\Omega_0$ coincide.
-/
theorem fixedPointRegularDegreeSubgroup_excision (H : Subgroup G) {f : V → V} {Ω Ω₀ : Set V}
    (hsub : Ω₀ ⊆ Ω) (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) :
    fixedPointRegularDegreeSubgroup G V H f Ω = fixedPointRegularDegreeSubgroup G V H f Ω₀ := by
  have heq : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0} =
      {x : V | x ∈ Ω₀ ∩ MulAction.fixedPointsSet H V ∧ f x = 0} := by
    ext x
    exact ⟨fun ⟨⟨hxΩ, hxH⟩, hfx⟩ ↦ ⟨⟨hcov ⟨hxΩ, hfx⟩, hxH⟩, hfx⟩,
      fun ⟨⟨hx₀, hxH⟩, hfx⟩ ↦ ⟨⟨hsub hx₀, hxH⟩, hfx⟩⟩
  rw [fixedPointRegularDegreeSubgroup_eq_finsum_mem,
    fixedPointRegularDegreeSubgroup_eq_finsum_mem, heq]

/-- Excision for `fixedPointRegularDegree`. -/
theorem fixedPointRegularDegree_excision (oL : OrbitType G) {f : V → V} {Ω Ω₀ : Set V}
    (hsub : Ω₀ ⊆ Ω) (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) :
    fixedPointRegularDegree G V oL f Ω = fixedPointRegularDegree G V oL f Ω₀ :=
  fixedPointRegularDegreeSubgroup_excision oL.out hsub hcov

/-- Excision for `regularEquivariantDegree`: if $\Omega_0 \subseteq \Omega$ contains all zeros of
$f$ in $\Omega$, then `regularEquivariantDegree G V f Ω = regularEquivariantDegree G V f Ω₀`. -/
theorem regularEquivariantDegree_excision [Finite G] {f : V → V} {Ω Ω₀ : Set V}
    (hsub : Ω₀ ⊆ Ω) (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) :
    regularEquivariantDegree G V f Ω = regularEquivariantDegree G V f Ω₀ := by
  simp only [regularEquivariantDegree, fixedPointRegularDegree_excision _ hsub hcov]

/-- Vanishing of `regularEquivariantDegree` when $f$ has no zeros in $\Omega$. -/
theorem regularEquivariantDegree_eq_zero_of_ne_zero [Finite G] {f : V → V} {Ω : Set V}
    (hne : ∀ x ∈ Ω, f x ≠ 0) : regularEquivariantDegree G V f Ω = 0 := by
  rw [regularEquivariantDegree_excision (Set.empty_subset Ω)
    (fun x hx ↦ False.elim (hne x hx.1 hx.2)), regularEquivariantDegree_empty]

/-- If $f$ has no zeros in $\Omega \cap V^H$, then `fixedPointRegularDegreeSubgroup` vanishes on
$(f, \Omega)$. -/
theorem fixedPointRegularDegreeSubgroup_eq_zero_of_forall_ne_zero
    {H : Subgroup G} {f : V → V} {Ω : Set V}
    (hne : ∀ x ∈ Ω ∩ MulAction.fixedPointsSet H V, f x ≠ 0) :
    fixedPointRegularDegreeSubgroup G V H f Ω = 0 := by
  have hempty : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx ↦ hne x hx
  rw [fixedPointRegularDegreeSubgroup_eq_finsum_mem, hempty, finsum_mem_empty]

/-- If $f$ has no zeros in $\Omega \cap V^{o_L.\mathrm{out}}$, then `fixedPointRegularDegree`
vanishes on $(o_L, f, \Omega)$. -/
theorem fixedPointRegularDegree_eq_zero_of_forall_ne_zero {oL : OrbitType G} {f : V → V}
    {Ω : Set V} (hne : ∀ x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V, f x ≠ 0) :
    fixedPointRegularDegree G V oL f Ω = 0 :=
  fixedPointRegularDegreeSubgroup_eq_zero_of_forall_ne_zero hne

/-- Existence for `fixedPointRegularDegreeSubgroup`: if `fixedPointRegularDegreeSubgroup` is
nonzero on $(f, \Omega)$, then $f$ has a zero in $\Omega \cap V^H$. -/
theorem fixedPointRegularDegreeSubgroup_existence {H : Subgroup G} {f : V → V} {Ω : Set V}
    (hdeg : fixedPointRegularDegreeSubgroup G V H f Ω ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H V, f x = 0 := by
  by_contra! hne
  exact hdeg (fixedPointRegularDegreeSubgroup_eq_zero_of_forall_ne_zero hne)

/-- Existence for `fixedPointRegularDegree`: if `fixedPointRegularDegree` is nonzero on
$(o_L, f, \Omega)$, then $f$ has a zero in $\Omega \cap V^{o_L.\mathrm{out}}$. -/
theorem fixedPointRegularDegree_existence {oL : OrbitType G} {f : V → V} {Ω : Set V}
    (hdeg : fixedPointRegularDegree G V oL f Ω ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V, f x = 0 :=
  fixedPointRegularDegreeSubgroup_existence hdeg

/-- Additivity for `fixedPointRegularDegreeSubgroup` on disjoint subsets
$\Omega_1, \Omega_2 \subseteq \Omega$ covering the finite fixed-point zero set in $\Omega$. -/
theorem fixedPointRegularDegreeSubgroup_additivity {H : Subgroup G} {f : V → V} {Ω Ω₁ Ω₂ : Set V}
    (hfin : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0}.Finite)
    (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω) (h₂ : Ω₂ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) :
    fixedPointRegularDegreeSubgroup G V H f Ω = fixedPointRegularDegreeSubgroup G V H f Ω₁ +
      fixedPointRegularDegreeSubgroup G V H f Ω₂ := by
  set Z₁ := {x : V | x ∈ Ω₁ ∩ MulAction.fixedPointsSet H V ∧ f x = 0}
  set Z₂ := {x : V | x ∈ Ω₂ ∩ MulAction.fixedPointsSet H V ∧ f x = 0}
  have hZeq : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ f x = 0} = Z₁ ∪ Z₂ := by
    ext x; simp only [Z₁, Z₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    refine ⟨fun ⟨⟨hxΩ, hxH⟩, hfx⟩ ↦ ?_, ?_⟩
    · rcases hcov ⟨⟨hxΩ, hxH⟩, hfx⟩ with hx₁ | hx₂
      · exact Or.inl ⟨⟨hx₁, hxH⟩, hfx⟩
      · exact Or.inr ⟨⟨hx₂, hxH⟩, hfx⟩
    · rintro (⟨⟨hx₁, hxH⟩, hfx⟩ | ⟨⟨hx₂, hxH⟩, hfx⟩)
      · exact ⟨⟨h₁ hx₁, hxH⟩, hfx⟩
      · exact ⟨⟨h₂ hx₂, hxH⟩, hfx⟩
  have hZ₁ : Z₁.Finite := hfin.subset fun x ⟨⟨hx₁, hxH⟩, hfx⟩ ↦ ⟨⟨h₁ hx₁, hxH⟩, hfx⟩
  have hZ₂ : Z₂.Finite := hfin.subset fun x ⟨⟨hx₂, hxH⟩, hfx⟩ ↦ ⟨⟨h₂ hx₂, hxH⟩, hfx⟩
  have hZdisj : Disjoint Z₁ Z₂ := hdisj.mono (fun _ hx ↦ hx.1.1) (fun _ hx ↦ hx.1.1)
  rw [fixedPointRegularDegreeSubgroup_eq_finsum_mem,
    fixedPointRegularDegreeSubgroup_eq_finsum_mem,
    fixedPointRegularDegreeSubgroup_eq_finsum_mem, hZeq, finsum_mem_union hZdisj hZ₁ hZ₂]

/-- Additivity for `fixedPointRegularDegree` on disjoint subsets
$\Omega_1, \Omega_2 \subseteq \Omega$ covering the finite fixed-point zero set in $\Omega$. -/
theorem fixedPointRegularDegree_additivity (oL : OrbitType G) {f : V → V} {Ω Ω₁ Ω₂ : Set V}
    (hfin : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V ∧ f x = 0}.Finite)
    (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω) (h₂ : Ω₂ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) :
    fixedPointRegularDegree G V oL f Ω =
      fixedPointRegularDegree G V oL f Ω₁ + fixedPointRegularDegree G V oL f Ω₂ :=
  fixedPointRegularDegreeSubgroup_additivity hfin hdisj h₁ h₂ hcov

/-- Additivity for `regularEquivariantDegree` under a Burnside mark relation on $\Omega_2$. -/
theorem regularEquivariantDegree_additivity_of_mark_eq [Finite G] {f : V → V} {Ω Ω₁ Ω₂ : Set V}
    (hfin : ∀ oL : OrbitType G,
      {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V ∧ f x = 0}.Finite)
    (hdisj : Disjoint Ω₁ Ω₂) (hsub₁ : Ω₁ ⊆ Ω) (hsub₂ : Ω₂ ⊆ Ω)
    (hzeros : ∀ oL : OrbitType G,
      {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet oL.out V ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂)
    (hmark₂ : ∀ oL : OrbitType G, BurnsideRing.mark oL (regularEquivariantDegree G V f Ω₂) =
      fixedPointRegularDegree G V oL f Ω₂) :
    regularEquivariantDegree G V f Ω =
      regularEquivariantDegree G V f Ω₁ + regularEquivariantDegree G V f Ω₂ := by
  have hadd : (fun oL : OrbitType G ↦ fixedPointRegularDegree G V oL f Ω) =
      fun oL ↦ fixedPointRegularDegree G V oL f Ω₁ + fixedPointRegularDegree G V oL f Ω₂ :=
    funext fun oL ↦
      fixedPointRegularDegreeSubgroup_additivity (hfin oL) hdisj hsub₁ hsub₂ (hzeros oL)
  simp only [regularEquivariantDegree_eq_ofMarks] at hmark₂ ⊢
  rw [hadd, BurnsideRing.ofMarks_add_of_mark_eq hmark₂]

/-- When `oL ↦ fixedPointRegularDegree G V oL f Ω` satisfies `BurnsideRing.IsMarkFunction`, the
$o_L$-mark of `regularEquivariantDegree G V f Ω` recovers `fixedPointRegularDegree G V oL f Ω`. -/
theorem mark_regularEquivariantDegree_of_isMarkFunction [Finite G] {f : V → V} {Ω : Set V}
    [BurnsideRing.IsMarkFunction (fun oL ↦ fixedPointRegularDegree G V oL f Ω)]
    (oL : OrbitType G) :
    BurnsideRing.mark oL (regularEquivariantDegree G V f Ω) =
      fixedPointRegularDegree G V oL f Ω :=
  BurnsideRing.mark_ofMarks oL

/-- Under the Burnside divisibility congruences, the $o_L$-mark of
`regularEquivariantDegree G V f Ω` recovers `fixedPointRegularDegree G V oL f Ω`. -/
theorem mark_regularEquivariantDegree [Finite G] {f : V → V} {Ω : Set V}
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      (fixedPointRegularDegree G V oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (regularEquivariantDegree G V f Ω).coeff oK *
          (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)))
    (oL : OrbitType G) :
    BurnsideRing.mark oL (regularEquivariantDegree G V f Ω) =
      fixedPointRegularDegree G V oL f Ω := by
  classical
  have hm : BurnsideRing.IsMarkFunction (fun o ↦ fixedPointRegularDegree G V o f Ω) := by
    refine BurnsideRing.isMarkFunction_iff.mpr fun o ↦ ?_
    have hfilt : {oK : OrbitType G | o < oK}.toFinite.toFinset = Finset.univ.filter (o < ·) := by
      ext oK; simp
    rw [← hfilt, ← regularEquivariantDegree_eq_ofMarks]
    exact hdiv o
  exact BurnsideRing.mark_ofMarks (hm := hm) oL

/-- Additivity for `regularEquivariantDegree` on disjoint subsets
$\Omega_1, \Omega_2 \subseteq \Omega$ covering all zeros of $f$ in $\Omega$, assuming finiteness of
zeros and Burnside divisibility on $\Omega_2$. -/
theorem regularEquivariantDegree_additivity [Finite G] {f : V → V} {Ω Ω₁ Ω₂ : Set V}
    (hfin : {x : V | x ∈ Ω ∧ f x = 0}.Finite) (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω) (h₂ : Ω₂ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂)
    (hdiv₂ : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      (fixedPointRegularDegree G V oL f Ω₂ - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (regularEquivariantDegree G V f Ω₂).coeff oK *
          (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ))) :
    regularEquivariantDegree G V f Ω =
      regularEquivariantDegree G V f Ω₁ + regularEquivariantDegree G V f Ω₂ :=
  regularEquivariantDegree_additivity_of_mark_eq
    (fun _ ↦ hfin.subset fun _ ⟨⟨hxΩ, _⟩, hfx⟩ ↦ ⟨hxΩ, hfx⟩) hdisj h₁ h₂
    (fun _ _ ⟨⟨hxΩ, _⟩, hfx⟩ ↦ hcov ⟨hxΩ, hfx⟩) (mark_regularEquivariantDegree hdiv₂)

/-- Normalization for `fixedPointRegularDegreeSubgroup` on `id` when $0 \in \Omega$. -/
theorem fixedPointRegularDegreeSubgroup_id_of_mem (H : Subgroup G) {Ω : Set V} (h0 : (0 : V) ∈ Ω) :
    fixedPointRegularDegreeSubgroup G V H id Ω = 1 := by
  have hZ : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ (id : V → V) x = 0} = {(0 : V)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MulAction.mem_fixedPointsSet_iff, id_eq,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨hx ▸ h0, hx ▸ fun g _ ↦ smul_zero g⟩, hx⟩⟩
  rw [fixedPointRegularDegreeSubgroup_eq_finsum_mem, hZ, finsum_mem_singleton,
    fixedJacobianSign_id]

/-- Normalization for `fixedPointRegularDegreeSubgroup` on `id` when $0 \notin \Omega$. -/
theorem fixedPointRegularDegreeSubgroup_id_of_notMem (H : Subgroup G) {Ω : Set V}
    (h0 : (0 : V) ∉ Ω) : fixedPointRegularDegreeSubgroup G V H id Ω = 0 :=
  fixedPointRegularDegreeSubgroup_eq_zero_of_forall_ne_zero fun _ hx hx0 ↦
    h0 ((id_eq _ ▸ hx0) ▸ hx.1)

/-- Normalization for `fixedPointRegularDegree` on `id` when $0 \in \Omega$. -/
theorem fixedPointRegularDegree_id_of_mem (oL : OrbitType G) {Ω : Set V} (h0 : (0 : V) ∈ Ω) :
    fixedPointRegularDegree G V oL id Ω = 1 :=
  fixedPointRegularDegreeSubgroup_id_of_mem oL.out h0

/-- Normalization for `fixedPointRegularDegree` on `id` when $0 \notin \Omega$. -/
theorem fixedPointRegularDegree_id_of_notMem (oL : OrbitType G) {Ω : Set V} (h0 : (0 : V) ∉ Ω) :
    fixedPointRegularDegree G V oL id Ω = 0 :=
  fixedPointRegularDegreeSubgroup_id_of_notMem oL.out h0

/-- Normalization for `regularEquivariantDegree` on `id` when $0 \in \Omega$: equals $1_{A(G)}$. -/
theorem regularEquivariantDegree_id_of_mem [Finite G] {Ω : Set V} (h0 : (0 : V) ∈ Ω) :
    regularEquivariantDegree G V id Ω = 1 := by
  simp [regularEquivariantDegree_eq_ofMarks, fixedPointRegularDegree_id_of_mem _ h0]

/-- Normalization for `regularEquivariantDegree` on `id` when $0 \notin \Omega$: equals $0$. -/
theorem regularEquivariantDegree_id_of_notMem [Finite G] {Ω : Set V} (h0 : (0 : V) ∉ Ω) :
    regularEquivariantDegree G V id Ω = 0 := by
  simp [regularEquivariantDegree_eq_ofMarks, fixedPointRegularDegree_id_of_notMem _ h0]

/-- Burnside downward recurrence formula for the coefficients of `regularEquivariantDegree`. -/
theorem regularEquivariantDegree_coeff_recurrence [Finite G] (f : V → V) (Ω : Set V)
    (oL : OrbitType G) :
    (regularEquivariantDegree G V f Ω).coeff oL =
      (fixedPointRegularDegree G V oL f Ω -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (regularEquivariantDegree G V f Ω).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) :=
  BurnsideRing.coeff_ofMarks_recurrence_toFinite _ oL

/-- Kronecker existence for `regularEquivariantDegree`: if $f$ is $G$-equivariant, $\Omega$ is
$G$-invariant, and $\mathrm{coeff}^{H_0}(G\text{-}\deg_{\mathrm{reg}}(f, \Omega)) \ne 0$, then
there exists $x \in \Omega \cap V^{H_0}$ such that $f(x) = 0$. -/
theorem regularEquivariantDegree_existence [Finite G] {f : V → V} {Ω : Set V} {H₀ : Subgroup G}
    (hf : MulAction.IsEquivariant G f) (hΩ : PaperLib.MulAction.IsInvariantSet G Ω)
    (hcoeff : (regularEquivariantDegree G V f Ω).coeff (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V, f x = 0 := by
  by_contra hno
  refine hcoeff (BurnsideRing.coeff_eq_zero_of_recurrence_of_forall_ge
    (regularEquivariantDegree_coeff_recurrence f Ω) (fun o hle_o ↦ ?_) le_rfl)
  by_contra hdeg_ne
  rcases fixedPointRegularDegreeSubgroup_existence hdeg_ne with ⟨x, ⟨hxΩ, hxfix⟩, hfx⟩
  have hmk : OrbitType.mk H₀ ≤ OrbitType.mk o.out := by simpa [OrbitType.mk_out] using hle_o
  rcases OrbitType.mk_le_mk_iff.mp hmk with ⟨g, hg⟩
  refine hno ⟨g⁻¹ • x, ⟨hΩ.smul_mem g⁻¹ hxΩ, MulAction.mem_fixedPointsSet_iff.mpr fun h hh ↦ ?_⟩,
    by rw [MulAction.isEquivariant_iff.mp hf g⁻¹ x, hfx, smul_zero]⟩
  have hx' := MulAction.mem_fixedPointsSet_iff.mp hxfix (g * h * g⁻¹) (hg ⟨h, hh, rfl⟩)
  have hgrp : h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) := by group
  rw [← mul_smul, hgrp, mul_smul, hx']

end RegularDegreeProperties

section RegularEquivariantWitnesses

/-- Under $G = \mathbb{Z}^\times$ acting on $\mathbb{R}$, the negation map $y \mapsto -y$ has
trivial-subgroup fixed-point Jacobian sign $-1$ at $0$. -/
theorem fixedJacobianSign_neg_bot_units_int :
    fixedJacobianSign ℤˣ ℝ (⊥ : Subgroup ℤˣ) (fun y : ℝ ↦ -y) 0 = -1 := by
  rw [fixedJacobianSign_neg, fixedSubmodule_bot, finrank_top, Module.finrank_self, pow_one]

/-- Under $G = \mathbb{Z}^\times$ acting on $\mathbb{R}$, the negation map $y \mapsto -y$ has
full-group fixed-point Jacobian sign $+1$ at $0$ (since $\mathbb{R}^{\mathbb{Z}^\times} = \{0\}$).
-/
theorem fixedJacobianSign_neg_top_units_int :
    fixedJacobianSign ℤˣ ℝ (⊤ : Subgroup ℤˣ) (fun y : ℝ ↦ -y) 0 = 1 := by
  have hbot : fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ = ⊥ := by
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx ↦
      fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ hx),
      fun hx ↦ hx ▸ (fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ).zero_mem⟩
  rw [fixedJacobianSign_neg, hbot, finrank_bot, pow_zero]

/-- Concrete evaluation on $\mathbb{R}$ under $\mathbb{Z}^\times$:
`regularEquivariantDegree ℤˣ ℝ id (Metric.ball 0 1) = 1`. -/
theorem regularEquivariantDegree_id_ball_units_int :
    regularEquivariantDegree ℤˣ ℝ id (Metric.ball (0 : ℝ) 1) = 1 :=
  regularEquivariantDegree_id_of_mem (Metric.mem_ball_self zero_lt_one)

/-- Nontrivial separation witness under $\mathbb{Z}^\times$ acting on $\mathbb{R}$: on $B_1(0)$,
the antipodal map $y \mapsto -y$ has regular equivariant degree distinct from
$1_{A(\mathbb{Z}^\times)}$.
-/
theorem regularEquivariantDegree_neg_ball_ne_one_units_int :
    regularEquivariantDegree ℤˣ ℝ (fun y : ℝ ↦ -y) (Metric.ball (0 : ℝ) 1) ≠ 1 := by
  intro heq
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hbot_ne_top : (⊥ : OrbitType ℤˣ) ≠ ⊤ := by
    rw [OrbitType.bot_def, OrbitType.top_def, ne_eq, OrbitType.mk_eq_mk_iff]
    exact Subgroup.not_isConjugate_bot_top
  have htop_coeff :
      (regularEquivariantDegree ℤˣ ℝ (fun y : ℝ ↦ -y) (Metric.ball (0 : ℝ) 1)).coeff ⊤ = 1 := by
    rw [heq, BurnsideRing.one_def, BurnsideRing.coeff_basis_self]
  have hbot_rec := regularEquivariantDegree_coeff_recurrence (G := ℤˣ) (V := ℝ)
    (fun y : ℝ ↦ -y) (Metric.ball (0 : ℝ) 1) ⊥
  have hdeg_bot : fixedPointRegularDegree ℤˣ ℝ ⊥ (fun y : ℝ ↦ -y) (Metric.ball (0 : ℝ) 1) = -1 := by
    have hneg_eq : MulAction.IsEquivariant ℤˣ (fun y : ℝ ↦ -y) :=
      (MulAction.IsEquivariant.id ℤˣ ℝ).neg
    have hball_inv : PaperLib.MulAction.IsInvariantSet ℤˣ (Metric.ball (0 : ℝ) 1) := by
      rw [PaperLib.MulAction.isInvariantSet_iff]
      intro g x hx; rcases Int.units_eq_one_or g with rfl | rfl <;> simpa [Units.smul_def] using hx
    rw [OrbitType.bot_def, fixedPointRegularDegree_mk ⊥ hneg_eq hball_inv,
      fixedPointRegularDegreeSubgroup_eq_finsum_mem]
    have hZ0 : {x : ℝ | x ∈ Metric.ball (0 : ℝ) 1 ∩
        MulAction.fixedPointsSet (⊥ : Subgroup ℤˣ) ℝ ∧ -x = 0} = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MulAction.mem_fixedPointsSet_iff,
        neg_eq_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hx⟩ ↦ hx,
        fun hx ↦ ⟨⟨hx ▸ Metric.mem_ball_self zero_lt_one, hx ▸ fun g _ ↦ smul_zero g⟩, hx⟩⟩
    rw [hZ0, finsum_mem_singleton, fixedJacobianSign_neg_bot_units_int]
  have hlt_set : {oK : OrbitType ℤˣ | (⊥ : OrbitType ℤˣ) < oK}.toFinite.toFinset = {⊤} := by
    ext oK
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    refine ⟨fun hlt ↦ ?_, fun h ↦ h ▸ lt_of_le_of_ne bot_le hbot_ne_top⟩
    induction oK using OrbitType.ind with | h H => ?_
    rw [OrbitType.top_def, OrbitType.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    rw [map_one, one_smul]
    ext g
    simp only [Subgroup.mem_top, iff_true]
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact H.one_mem
    · by_contra hneg1
      have hHbot : H = ⊥ := by
        ext u; simp only [Subgroup.mem_bot]
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · simp [hneg1]
      rw [hHbot, ← OrbitType.bot_def] at hlt
      exact lt_irrefl _ hlt
  rw [hdeg_bot, hlt_set, Finset.sum_singleton, htop_coeff, OrbitType.subconjugateCount_top,
    OrbitType.weylCard_top, OrbitType.weylCard_bot] at hbot_rec
  have hcard : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hcard] at hbot_rec
  have hbot_zero :
      (regularEquivariantDegree ℤˣ ℝ (fun y : ℝ ↦ -y) (Metric.ball (0 : ℝ) 1)).coeff ⊥ = 0 := by
    rw [heq, BurnsideRing.one_def, BurnsideRing.coeff_basis_of_ne hbot_ne_top.symm]
  rw [hbot_zero] at hbot_rec
  norm_num at hbot_rec

end RegularEquivariantWitnesses

end Dynamics
