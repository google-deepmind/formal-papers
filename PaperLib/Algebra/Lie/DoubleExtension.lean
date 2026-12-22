module

public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Algebra.Lie.SemiDirect
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Quadratic Lie Algebras, Cartan Three-Forms, and Medina–Revoy Double Extensions

Over an arbitrary commutative ring $R$, this module formalizes the Cartan $3$-form
$\Phi_B(x, y, z) = B([x, y], z)$ of a Lie-invariant symmetric bilinear form $B$ (including
$L$-invariance, Chevalley–Eilenberg closedness $d_{\mathrm{CE}}(\Phi_B) = 0$, and the
right-separating abelianity criterion), the Lie subalgebras of $B$-skew and alternating $B$-skew
derivations containing $\mathrm{InnDer}_R(L)$, the Medina–Revoy double extension
`LieAlgebra.DoubleExtension Φ δ` on $H^* \oplus L \oplus H$ with its hyperbolic-extended invariant
symmetric form $\widetilde{B}$, totally isotropic abelian ideal $H^*$, semidirect projection onto
$L \rtimes_\delta H$, and separation criteria, and the cotangent (`LieAlgebra.Cotangent R H`) and
$4$-dimensional solvable diamond / Nappi–Witten (`LieAlgebra.Diamond R`) specializations.

## Main declarations

* `LinearMap.BilinForm.cartanThreeForm`, `LinearMap.BilinForm.lie_cartanThreeForm`,
  `LinearMap.BilinForm.chevalleyEilenberg_d_cartanThreeForm`,
  `LinearMap.BilinForm.cartanThreeForm_eq_zero_iff_isLieAbelian`.
* `LieDerivation.IsBilinSkew`, `LieDerivation.IsAltBilinSkew`, `LieDerivation.bilinSkewSubalgebra`,
  `LieDerivation.altBilinSkewSubalgebra`, `LieDerivation.ad_mem_altBilinSkewSubalgebra`.
* `LieAlgebra.DoubleExtension`, `LieAlgebra.DoubleExtension.bilinForm`,
  `LieAlgebra.DoubleExtension.invariantForm`, `LieAlgebra.DoubleExtension.dualIdeal`,
  `LieAlgebra.DoubleExtension.projSemiDirect`,
  `LieAlgebra.DoubleExtension.separatingLeft_bilinForm`.
* `LieAlgebra.Cotangent`, `LieAlgebra.Cotangent.semiDirectLieEquiv`, `LieAlgebra.Diamond`,
  `LieAlgebra.Diamond.derivedSeries_three_eq_bot`, `LieAlgebra.Diamond.not_isLieAbelian`,
  `LieAlgebra.Diamond.center_ne_bot`, `LieAlgebra.Diamond.cartanThreeForm_ne_zero`.
-/

public section

/-! ### Part 1: The Cartan $3$-Form and Chevalley–Eilenberg Closedness -/

namespace LinearMap.BilinForm

section CartanThreeForm

open TauCeti.LieModule.Cohomology

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private def cartanInteriorFamily (B : LinearMap.BilinForm R L) :
    L →ₗ[R] L [⋀^Fin 2]→ₗ[R] TrivialLieModule R L R :=
  -(((twoCochainEquiv R L (TrivialLieModule R L R)).symm.toLinearMap ∘ₗ
      _root_.LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R)) ∘ₗ
    B.compr₂ (TrivialLieModule.equiv R L R).symm.toLinearMap)

private lemma cartanInteriorFamily_curryLeft_same (B : LinearMap.BilinForm R L)
    (hB : B.lieInvariant L) (hBs : B.IsSymm) (x : L) :
    (cartanInteriorFamily B x).curryLeft x = 0 := by
  ext v; apply (TrivialLieModule.equiv R L R).injective
  simp only [cartanInteriorFamily, AlternatingMap.curryLeft_apply_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.neg_apply, twoCochainEquiv_symm_apply,
    _root_.LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, LinearMap.compr₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, LinearEquiv.apply_symm_apply,
    _root_.zero_apply, _root_.map_zero, neg_neg]
  rw [hBs.eq x ⁅x, v 0⁆, hB x (v 0) x, lie_self, _root_.map_zero, neg_zero]

/-- Given a symmetric Lie-invariant bilinear form $B$ on an $R$-Lie algebra $L$, the
*Cartan $3$-form* $\Phi_B \in \mathrm{Alt}^3(L; R)$ is the alternating $R$-trilinear map valued in
`TrivialLieModule R L R` sending $(x, y, z)$ to $B([x, y], z)$. -/
def cartanThreeForm (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L) (hBs : B.IsSymm) :
    L [⋀^Fin 3]→ₗ[R] TrivialLieModule R L R :=
  AlternatingMap.uncurryLeft (cartanInteriorFamily B) (cartanInteriorFamily_curryLeft_same B hB hBs)

/-- Evaluating the Cartan $3$-form on $v \colon \mathrm{Fin}\,3 \to L$ gives
$B([v_0, v_1], v_2)$. -/
@[simp, grind =]
theorem equiv_cartanThreeForm_apply (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (v : Fin 3 → L) :
    (TrivialLieModule.equiv R L R) (B.cartanThreeForm hB hBs v) = B ⁅v 0, v 1⁆ (v 2) := by
  rw [cartanThreeForm, AlternatingMap.uncurryLeft_apply, cartanInteriorFamily, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.neg_apply,
    _root_.map_neg, twoCochainEquiv_symm_apply,
    _root_.LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, LinearMap.compr₂_apply,
    LinearEquiv.coe_toLinearMap, _root_.map_neg, LinearEquiv.apply_symm_apply, neg_neg]
  change (B (v 0)) ⁅v 1, v 2⁆ = (B ⁅v 0, v 1⁆) (v 2)
  rw [hBs.eq (v 0) ⁅v 1, v 2⁆, hB.apply_lie_cyclic hBs (v 0) (v 1) (v 2)]

/-- Explicit value of `B.cartanThreeForm hB hBs` in `TrivialLieModule R L R`. -/
theorem cartanThreeForm_apply (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (v : Fin 3 → L) :
    B.cartanThreeForm hB hBs v = (TrivialLieModule.equiv R L R).symm (B ⁅v 0, v 1⁆ (v 2)) := by
  apply (TrivialLieModule.equiv R L R).injective; simp

/-- Contracting `B.cartanThreeForm hB hBs` with $x \in L$ gives minus the Chevalley–Eilenberg
$1$-coboundary of $B(x, -)$. -/
theorem curryLeft_cartanThreeForm (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (x : L) :
    (B.cartanThreeForm hB hBs).curryLeft x =
      -d R L (TrivialLieModule R L R) 1
        ((oneCochainEquiv R L (TrivialLieModule R L R)).symm
          (B.compr₂ (TrivialLieModule.equiv R L R).symm.toLinearMap x)) := by
  apply (twoCochainEquiv R L (TrivialLieModule R L R)).injective
  rw [map_neg, twoCochainEquiv_d_one]; simp [cartanThreeForm, cartanInteriorFamily]

/-- The Cartan $3$-form is invariant under the Lie derivative action of $L$ on
$\mathrm{Alt}^3(L; R)$: for every $w \in L$, $\mathcal{L}_w \Phi_B = 0$. -/
@[simp] theorem lie_cartanThreeForm (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (w : L) : ⁅w, B.cartanThreeForm hB hBs⁆ = 0 := by
  ext v; apply (TrivialLieModule.equiv R L R).injective
  rw [AlternatingMap.lie_apply, _root_.zero_apply, _root_.map_zero, map_sub, trivial_lie_zero,
    _root_.map_zero, zero_sub, neg_eq_zero, map_sum, Fin.sum_univ_three]
  simp only [equiv_cartanThreeForm_apply, Function.update_self]
  rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), ← LinearMap.add_apply, ← map_add]
  have hjac : ⁅⁅w, v 0⁆, v 1⁆ + ⁅v 0, ⁅w, v 1⁆⁆ = ⁅w, ⁅v 0, v 1⁆⁆ := by
    rw [leibniz_lie w (v 0) (v 1), ← lie_skew w (v 0), neg_lie]
  rw [hjac, hB w ⁅v 0, v 1⁆ (v 2)]; abel

/-- The Cartan $3$-form is closed under the Chevalley–Eilenberg differential with trivial
coefficients $R$: $d_{\mathrm{CE}}(\Phi_B) = 0$. -/
@[simp]
theorem chevalleyEilenberg_d_cartanThreeForm (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (hBs : B.IsSymm) :
    TauCeti.LieModule.Cohomology.d R L (TrivialLieModule R L R) 3
      (B.cartanThreeForm hB hBs) = 0 := by
  refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
  rw [curryLeft_d_succ, lie_cartanThreeForm, zero_sub, AlternatingMap.curryLeft_zero,
    LinearMap.zero_apply, neg_eq_zero, curryLeft_cartanThreeForm, map_neg, d_d, neg_zero]

/-- On an abelian Lie algebra, the Cartan $3$-form vanishes identically. -/
@[simp] theorem cartanThreeForm_eq_zero_of_isLieAbelian (B : LinearMap.BilinForm R L)
    (hB : B.lieInvariant L) (hBs : B.IsSymm) [IsLieAbelian L] :
    B.cartanThreeForm hB hBs = 0 := by
  ext v; apply (TrivialLieModule.equiv R L R).injective; simp [trivial_lie_zero]

/-- When $B$ is right-separating, $\Phi_B = 0$ if and only if $L$ is abelian. -/
theorem cartanThreeForm_eq_zero_iff_isLieAbelian (B : LinearMap.BilinForm R L)
    (hB : B.lieInvariant L) (hBs : B.IsSymm) (hsep : B.SeparatingRight) :
    B.cartanThreeForm hB hBs = 0 ↔ IsLieAbelian L := by
  refine ⟨fun h0 ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ B.cartanThreeForm_eq_zero_of_isLieAbelian hB hBs⟩
  refine hsep ⁅x, y⁆ fun z ↦ (hBs.eq z ⁅x, y⁆).trans ?_
  have hv := congrArg (fun ω : L [⋀^Fin 3]→ₗ[R] TrivialLieModule R L R ↦
    (TrivialLieModule.equiv R L R) (ω ![x, y, z])) h0
  simpa using hv

end CartanThreeForm
end LinearMap.BilinForm

/-! ### Part 2: $B$-Skew and Alternating $B$-Skew Lie Derivations -/

namespace LieDerivation

section BilinSkew

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie derivation $D \in \mathrm{Der}_R(L)$ is *$B$-skew* if $B(D x, y) + B(x, D y) = 0$ for all
$x, y \in L$. -/
def IsBilinSkew (B : LinearMap.BilinForm R L) (D : LieDerivation R L L) : Prop :=
  ∀ x y : L, B (D x) y + B x (D y) = 0

/-- Definitional unfolding of `LieDerivation.IsBilinSkew`. -/
theorem isBilinSkew_def (B : LinearMap.BilinForm R L) (D : LieDerivation R L L) :
    D.IsBilinSkew B = ∀ x y : L, B (D x) y + B x (D y) = 0 := by rfl

/-- Characterization of `LieDerivation.IsBilinSkew`. -/
theorem isBilinSkew_iff {B : LinearMap.BilinForm R L} {D : LieDerivation R L L} :
    D.IsBilinSkew B ↔ ∀ x y : L, B (D x) y + B x (D y) = 0 := Iff.rfl

/-- A Lie derivation $D \in \mathrm{Der}_R(L)$ is *alternating $B$-skew* if $B(D x, x) = 0$ for
every $x \in L$. -/
def IsAltBilinSkew (B : LinearMap.BilinForm R L) (D : LieDerivation R L L) : Prop :=
  ∀ x : L, B (D x) x = 0

/-- Definitional unfolding of `LieDerivation.IsAltBilinSkew`. -/
theorem isAltBilinSkew_def (B : LinearMap.BilinForm R L) (D : LieDerivation R L L) :
    D.IsAltBilinSkew B = ∀ x : L, B (D x) x = 0 := by rfl

/-- Characterization of `LieDerivation.IsAltBilinSkew`. -/
theorem isAltBilinSkew_iff {B : LinearMap.BilinForm R L} {D : LieDerivation R L L} :
    D.IsAltBilinSkew B ↔ ∀ x : L, B (D x) x = 0 := Iff.rfl

private lemma IsBilinSkew.apply_left {B : LinearMap.BilinForm R L} {D : LieDerivation R L L}
    (hD : D.IsBilinSkew B) (x y : L) : B (D x) y = -B x (D y) :=
  eq_neg_of_add_eq_zero_left (hD x y)

private lemma IsBilinSkew.apply_right {B : LinearMap.BilinForm R L} {D : LieDerivation R L L}
    (hD : D.IsBilinSkew B) (x y : L) : B x (D y) = -B (D x) y :=
  eq_neg_of_add_eq_zero_right (hD x y)

/-- In every characteristic, if $B$ is symmetric, alternating $B$-skew derivations are $B$-skew. -/
theorem IsAltBilinSkew.isBilinSkew {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    {D : LieDerivation R L L} (hD : D.IsAltBilinSkew B) : D.IsBilinSkew B := by
  intro x y; have hxy := hD (x + y)
  simp only [map_add, LinearMap.add_apply, hD x, hD y, zero_add, add_zero] at hxy
  rwa [hBs.eq (D y) x, add_comm (B x (D y))] at hxy

/-- When $2$ is a non-zero-divisor in $R$ and $B$ is symmetric, any $B$-skew derivation is
alternating $B$-skew. -/
theorem IsBilinSkew.isAltBilinSkew {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (h2 : ∀ r : R, 2 • r = 0 → r = 0) {D : LieDerivation R L L} (hD : D.IsBilinSkew B) :
    D.IsAltBilinSkew B := by
  intro x; refine h2 (B (D x) x) ?_
  have hxx := hD x x; rw [hBs.eq x (D x)] at hxx; rwa [two_nsmul]

/-- For symmetric $B$ over a $2$-torsion-free commutative ring $R$, alternating $B$-skewness and
$B$-skewness coincide. -/
theorem isAltBilinSkew_iff_isBilinSkew {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (h2 : ∀ r : R, 2 • r = 0 → r = 0) {D : LieDerivation R L L} :
    D.IsAltBilinSkew B ↔ D.IsBilinSkew B :=
  ⟨fun h ↦ h.isBilinSkew hBs, fun h ↦ h.isAltBilinSkew hBs h2⟩

/-- The zero derivation is $B$-skew for every bilinear form $B$. -/
@[simp]
theorem isBilinSkew_zero (B : LinearMap.BilinForm R L) :
    (0 : LieDerivation R L L).IsBilinSkew B := fun _ _ ↦ by simp

/-- The zero derivation is alternating $B$-skew for every bilinear form $B$. -/
@[simp]
theorem isAltBilinSkew_zero (B : LinearMap.BilinForm R L) :
    (0 : LieDerivation R L L).IsAltBilinSkew B := fun _ ↦ by simp

/-- Every inner derivation $\mathrm{ad}(z)$ is alternating $B$-skew for Lie-invariant symmetric
$B$. -/
theorem isAltBilinSkew_ad {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L) (hBs : B.IsSymm)
    (z : L) : (LieDerivation.ad R L z).IsAltBilinSkew B := by
  intro x; have had : LieDerivation.ad R L z x = ⁅z, x⁆ := by simp
  rw [had, ← hB.apply_lie_cyclic hBs z x x, lie_self, map_zero, LinearMap.zero_apply]

/-- The $R$-Lie subalgebra $\mathrm{Der}_R(L, B) \le \mathrm{Der}_R(L)$ of $B$-skew derivations. -/
def bilinSkewSubalgebra (B : LinearMap.BilinForm R L) : LieSubalgebra R (LieDerivation R L L) where
  carrier := {D | D.IsBilinSkew B}
  zero_mem' _ _ := by simp
  add_mem' {D₁ D₂} h₁ h₂ x y := by
    rw [add_apply, add_apply, map_add, map_add, LinearMap.add_apply]
    linear_combination h₁ x y + h₂ x y
  smul_mem' r D hD x y := by
    rw [smul_apply, smul_apply, map_smul, map_smul, LinearMap.smul_apply, ← smul_add, hD x y,
      smul_zero]
  lie_mem' {D₁ D₂} h₁ h₂ x y := by
    rw [lie_apply, lie_apply, map_sub, map_sub, LinearMap.sub_apply, h₁.apply_left (D₂ x) y,
      h₁.apply_right x (D₂ y), h₂.apply_left (D₁ x) y, h₂.apply_right x (D₁ y)]; abel

/-- Every inner derivation $\mathrm{ad}(z)$ lies in $\mathrm{Der}_R(L, B)$ for Lie-invariant
symmetric $B$. -/
theorem ad_mem_bilinSkewSubalgebra {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (z : L) : LieDerivation.ad R L z ∈ bilinSkewSubalgebra B :=
  (isAltBilinSkew_ad hB hBs z).isBilinSkew hBs

@[simp, grind =]
theorem mem_bilinSkewSubalgebra {B : LinearMap.BilinForm R L} {D : LieDerivation R L L} :
    D ∈ bilinSkewSubalgebra B ↔ D.IsBilinSkew B := Iff.rfl

/-- The $R$-Lie subalgebra $\mathrm{Der}_R^{\mathrm{alt}}(L, B) \le \mathrm{Der}_R(L)$ of
alternating $B$-skew derivations for symmetric $B$. -/
def altBilinSkewSubalgebra (B : LinearMap.BilinForm R L) (hBs : B.IsSymm) :
    LieSubalgebra R (LieDerivation R L L) where
  carrier := {D | D.IsAltBilinSkew B}
  zero_mem' _ := by simp
  add_mem' {_ _} h₁ h₂ x := by simp [add_apply, h₁ x, h₂ x]
  smul_mem' _ _ hD x := by simp [smul_apply, hD x]
  lie_mem' {D₁ D₂} h₁ h₂ x := by
    rw [lie_apply, map_sub, LinearMap.sub_apply, (h₁.isBilinSkew hBs).apply_left (D₂ x) x,
      (h₂.isBilinSkew hBs).apply_left (D₁ x) x, hBs.eq (D₂ x) (D₁ x)]; abel

@[simp, grind =] theorem mem_altBilinSkewSubalgebra {B : LinearMap.BilinForm R L} {hBs : B.IsSymm}
    {D : LieDerivation R L L} :
    D ∈ altBilinSkewSubalgebra B hBs ↔ D.IsAltBilinSkew B := Iff.rfl

/-- Containment $\mathrm{Der}_R^{\mathrm{alt}}(L, B) \le \mathrm{Der}_R(L, B)$ for symmetric $B$. -/
theorem altBilinSkewSubalgebra_le_bilinSkewSubalgebra (B : LinearMap.BilinForm R L)
    (hBs : B.IsSymm) : altBilinSkewSubalgebra B hBs ≤ bilinSkewSubalgebra B :=
  fun _ hD ↦ hD.isBilinSkew hBs

/-- Equality $\mathrm{Der}_R^{\mathrm{alt}}(L, B) = \mathrm{Der}_R(L, B)$ when $R$ has no
$2$-torsion. -/
theorem altBilinSkewSubalgebra_eq_bilinSkewSubalgebra (B : LinearMap.BilinForm R L)
    (hBs : B.IsSymm) (h2 : ∀ r : R, 2 • r = 0 → r = 0) :
    altBilinSkewSubalgebra B hBs = bilinSkewSubalgebra B := by
  ext D; exact isAltBilinSkew_iff_isBilinSkew hBs h2

/-- Every inner derivation $\mathrm{ad}(z)$ lies in $\mathrm{Der}_R^{\mathrm{alt}}(L, B)$ when $B$
is symmetric and Lie-invariant. -/
theorem ad_mem_altBilinSkewSubalgebra {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (z : L) : LieDerivation.ad R L z ∈ altBilinSkewSubalgebra B hBs :=
  isAltBilinSkew_ad hB hBs z

/-- Ideal stability $[D, \mathrm{ad}(z)] \in \mathrm{Der}_R^{\mathrm{alt}}(L, B)$ for arbitrary
$D \in \mathrm{Der}_R(L)$. -/
theorem ad_lie_mem_altBilinSkewSubalgebra {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (D : LieDerivation R L L) (z : L) :
    ⁅D, LieDerivation.ad R L z⁆ ∈ altBilinSkewSubalgebra B hBs := by
  rw [lie_der_ad_eq_ad_der]; exact ad_mem_altBilinSkewSubalgebra hB hBs (D z)

end BilinSkew

section PlaneWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Standard dot-product form $B((x_1, x_2), (y_1, y_2)) = x_1 y_1 + x_2 y_2$ on $R \times R$. -/
def planeDotForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (R × R) :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.fst R R R) +
    (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.snd R R R)

@[simp, grind =] theorem planeDotForm_apply {R : Type*} [CommRing R] (x y : R × R) :
    planeDotForm R x y = x.1 * y.1 + x.2 * y.2 := by rfl

/-- Symmetry of `planeDotForm R`. -/
theorem isSymm_planeDotForm (R : Type*) [CommRing R] : (planeDotForm R).IsSymm where
  eq x y := by simp only [planeDotForm_apply]; ring

/-- Lie-invariance of `planeDotForm R` on the abelian Lie algebra $R \times R$. -/
theorem lieInvariant_planeDotForm (R : Type*) [CommRing R] :
    (planeDotForm R).lieInvariant (R × R) := by
  intro x y z
  have hxy : (⁅x, y⁆ : R × R) = 0 := by ext <;> simp [Ring.lie_def, mul_comm]
  have hxz : (⁅x, z⁆ : R × R) = 0 := by ext <;> simp [Ring.lie_def, mul_comm]
  simp [hxy, hxz]

/-- Left-separability of `planeDotForm R` over any commutative ring $R$. -/
theorem separatingLeft_planeDotForm (R : Type*) [CommRing R] :
    (planeDotForm R).SeparatingLeft :=
  fun _ hx ↦ Prod.ext (by simpa using hx (1, 0)) (by simpa using hx (0, 1))

/-- Quarter-turn rotation derivation $D(x_1, x_2) = (-x_2, x_1)$ on $R \times R$. -/
def planeRotation (R : Type*) [CommRing R] : LieDerivation R (R × R) (R × R) where
  toLinearMap := (-(LinearMap.snd R R R)).prod (LinearMap.fst R R R)
  leibniz' _ _ := by ext <;> simp [Ring.lie_def, mul_comm]

@[simp, grind =] theorem planeRotation_apply {R : Type*} [CommRing R] (x : R × R) :
    planeRotation R x = (-x.2, x.1) := by rfl

/-- `planeRotation R` is alternating skew with respect to `planeDotForm R`. -/
theorem isAltBilinSkew_planeRotation (R : Type*) [CommRing R] :
    (planeRotation R).IsAltBilinSkew (planeDotForm R) := by
  intro x; simp only [planeRotation_apply, planeDotForm_apply]; ring

/-- Over any nontrivial commutative ring $R$, `planeRotation R` is nonzero. -/
theorem planeRotation_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    planeRotation R ≠ 0 := by
  intro h
  have hv := congrArg (fun D : LieDerivation R (R × R) (R × R) ↦ (D (1, 0)).2) h; simp at hv

/-- Identity linear map on the abelian Lie algebra $R \times R$ as a Lie derivation. -/
def planeIdDerivation (R : Type*) [CommRing R] : LieDerivation R (R × R) (R × R) where
  toLinearMap := LinearMap.id
  leibniz' _ _ := by ext <;> simp [Ring.lie_def, mul_comm]

@[simp, grind =] theorem planeIdDerivation_apply {R : Type*} [CommRing R] (x : R × R) :
    planeIdDerivation R x = x := by rfl

/-- Over any nontrivial commutative ring $R$, `planeIdDerivation R` is not alternating skew with
respect to `planeDotForm R`. -/
theorem not_isAltBilinSkew_planeIdDerivation (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (planeIdDerivation R).IsAltBilinSkew (planeDotForm R) := by
  intro h; have h1 := h (1, 0); simp at h1

end PlaneWitnesses
end LieDerivation

/-! ### Part 3: Medina–Revoy Double Extensions -/

namespace LieAlgebra

/-- Given an $R$-Lie algebra $L$ with $\Phi \in \mathrm{InvSym}^2(L)$, an $R$-Lie algebra $H$, and a
Lie algebra homomorphism $\delta \colon H \to \mathrm{Der}_R^{\mathrm{alt}}(L, \Phi)$, the
*Medina–Revoy double extension* $\mathcal{D}(L, \Phi, H, \delta)$ is the $R$-module
$H^* \oplus L \oplus H$ equipped with the double-extension Lie bracket and hyperbolic-extended
invariant symmetric bilinear form. -/
@[ext] structure DoubleExtension {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing H] [LieAlgebra R H] (Φ : TauCeti.LieModule.invariantForms R L L)
    (_δ : H →ₗ⁅R⁆ LieDerivation.altBilinSkewSubalgebra Φ.val
      (TauCeti.LieModule.mem_invariantForms_iff.mp Φ.property).2) where
  /-- The coadjoint dual coordinate in $H^* = \mathrm{Hom}_R(H, R)$. -/
  dual : Module.Dual R H
  /-- The middle coordinate in the quadratic Lie algebra $L$. -/
  mid : L
  /-- The acting coordinate in the Lie algebra $H$. -/
  act : H

namespace DoubleExtension

section General

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]
variable (Φ : TauCeti.LieModule.invariantForms R L L)
variable (δ : H →ₗ⁅R⁆
  LieDerivation.altBilinSkewSubalgebra Φ.val
    (TauCeti.LieModule.mem_invariantForms_iff.mp Φ.property).2)

private lemma hΦ_inv : Φ.val.lieInvariant L :=
    (TauCeti.LieModule.mem_invariantForms_iff.mp Φ.property).1

private lemma hΦ_symm : Φ.val.IsSymm := (TauCeti.LieModule.mem_invariantForms_iff.mp Φ.property).2

/-- Alternating $H^*$-valued bilinear pairing $\omega_\delta(x, y)(h) = \Phi(\delta(h)(x), y)$. -/
def derivCocycle (x y : L) : Module.Dual R H :=
  { toFun := fun h ↦ Φ.val ((δ h).val x) y, map_add' := fun _ _ ↦ by simp,
    map_smul' := fun _ _ ↦ by simp }

@[simp, grind =] theorem derivCocycle_apply (x y : L) (h : H) :
    derivCocycle Φ δ x y h = Φ.val ((δ h).val x) y := by rfl

/-- Equivalence of `DoubleExtension Φ δ` with `Module.Dual R H × L × H`. -/
@[expose] def toProdEquiv : DoubleExtension Φ δ ≃ Module.Dual R H × L × H :=
  ⟨fun u ↦ (u.dual, u.mid, u.act), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `DoubleExtension Φ δ`. -/
instance instAddCommGroup : AddCommGroup (DoubleExtension Φ δ) := (toProdEquiv Φ δ).addCommGroup

/-- $R$-module structure on `DoubleExtension Φ δ`. -/
instance instModule : Module R (DoubleExtension Φ δ) :=
  { toProdEquiv Φ δ with map_add' _ _ := rfl :
      DoubleExtension Φ δ ≃+ Module.Dual R H × L × H }.module R

/-- Linear equivalence between `DoubleExtension Φ δ` and `Module.Dual R H × L × H`. -/
@[expose] def toProdLinearEquiv : DoubleExtension Φ δ ≃ₗ[R] Module.Dual R H × L × H :=
  { __ := toProdEquiv Φ δ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem toProdLinearEquiv_apply (u : DoubleExtension Φ δ) :
    toProdLinearEquiv Φ δ u = (u.dual, u.mid, u.act) := rfl

@[simp] theorem toProdLinearEquiv_symm_apply (p : Module.Dual R H × L × H) :
    (toProdLinearEquiv Φ δ).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- The Medina–Revoy Lie bracket on $H^* \oplus L \oplus H$. -/
instance instBracket : Bracket (DoubleExtension Φ δ) (DoubleExtension Φ δ) :=
  ⟨fun u v ↦ ⟨⁅u.act, v.dual⁆ - ⁅v.act, u.dual⁆ + derivCocycle Φ δ u.mid v.mid,
    ⁅u.mid, v.mid⁆ + (δ u.act).val v.mid - (δ v.act).val u.mid, ⁅u.act, v.act⁆⟩⟩

@[simp] theorem zero_dual : (0 : DoubleExtension Φ δ).dual = 0 := rfl

@[simp] theorem zero_mid : (0 : DoubleExtension Φ δ).mid = 0 := rfl

@[simp] theorem zero_act : (0 : DoubleExtension Φ δ).act = 0 := rfl

@[simp] theorem add_dual (u v : DoubleExtension Φ δ) : (u + v).dual = u.dual + v.dual := rfl

@[simp] theorem add_mid (u v : DoubleExtension Φ δ) : (u + v).mid = u.mid + v.mid := rfl

@[simp] theorem add_act (u v : DoubleExtension Φ δ) : (u + v).act = u.act + v.act := rfl

@[simp] theorem neg_dual (u : DoubleExtension Φ δ) : (-u).dual = -u.dual := rfl

@[simp] theorem neg_mid (u : DoubleExtension Φ δ) : (-u).mid = -u.mid := rfl

@[simp] theorem neg_act (u : DoubleExtension Φ δ) : (-u).act = -u.act := rfl

@[simp] theorem sub_dual (u v : DoubleExtension Φ δ) : (u - v).dual = u.dual - v.dual := rfl

@[simp] theorem sub_mid (u v : DoubleExtension Φ δ) : (u - v).mid = u.mid - v.mid := rfl

@[simp] theorem sub_act (u v : DoubleExtension Φ δ) : (u - v).act = u.act - v.act := rfl

@[simp] theorem smul_dual (r : R) (u : DoubleExtension Φ δ) : (r • u).dual = r • u.dual := rfl

@[simp] theorem smul_mid (r : R) (u : DoubleExtension Φ δ) : (r • u).mid = r • u.mid := rfl

@[simp] theorem smul_act (r : R) (u : DoubleExtension Φ δ) : (r • u).act = r • u.act := rfl

@[simp, grind =] theorem lie_dual (u v : DoubleExtension Φ δ) :
    ⁅u, v⁆.dual = ⁅u.act, v.dual⁆ - ⁅v.act, u.dual⁆ + derivCocycle Φ δ u.mid v.mid := by rfl

@[simp, grind =] theorem lie_mid (u v : DoubleExtension Φ δ) :
    ⁅u, v⁆.mid = ⁅u.mid, v.mid⁆ + (δ u.act).val v.mid - (δ v.act).val u.mid := by rfl

@[simp, grind =] theorem lie_act (u v : DoubleExtension Φ δ) : ⁅u, v⁆.act = ⁅u.act, v.act⁆ := by rfl

private lemma derivCocycle_add_left (x₁ x₂ y : L) :
    derivCocycle Φ δ (x₁ + x₂) y = derivCocycle Φ δ x₁ y + derivCocycle Φ δ x₂ y := by ext h; simp

private lemma derivCocycle_add_right (x y₁ y₂ : L) :
    derivCocycle Φ δ x (y₁ + y₂) = derivCocycle Φ δ x y₁ + derivCocycle Φ δ x y₂ := by ext h; simp

private lemma derivCocycle_sub_left (x₁ x₂ y : L) :
    derivCocycle Φ δ (x₁ - x₂) y = derivCocycle Φ δ x₁ y - derivCocycle Φ δ x₂ y := by ext h; simp

private lemma derivCocycle_sub_right (x y₁ y₂ : L) :
    derivCocycle Φ δ x (y₁ - y₂) = derivCocycle Φ δ x y₁ - derivCocycle Φ δ x y₂ := by ext h; simp

private lemma derivCocycle_neg_right (x y : L) :
    derivCocycle Φ δ x (-y) = -derivCocycle Φ δ x y := by ext h; simp

/-- Alternation $\omega_\delta(x, x) = 0$. -/
@[simp] theorem derivCocycle_self (x : L) : derivCocycle Φ δ x x = 0 := by
  ext h; exact (LieDerivation.mem_altBilinSkewSubalgebra.mp (δ h).property) x

/-- Skew-symmetry $\omega_\delta(y, x) = -\omega_\delta(x, y)$. -/
theorem derivCocycle_swap (x y : L) : derivCocycle Φ δ y x = -derivCocycle Φ δ x y := by
  ext h; simp only [derivCocycle_apply, LinearMap.neg_apply]
  have hs :=
    ((LieDerivation.mem_altBilinSkewSubalgebra.mp (δ h).property).isBilinSkew (hΦ_symm Φ)) x y
  rw [(hΦ_symm Φ).eq x ((δ h).val y)] at hs; exact eq_neg_of_add_eq_zero_right hs

private lemma derivCocycle_jacobi (x y z : L) :
    derivCocycle Φ δ ⁅x, y⁆ z + derivCocycle Φ δ ⁅y, z⁆ x + derivCocycle Φ δ ⁅z, x⁆ y = 0 := by
  ext h; simp only [LinearMap.add_apply, LinearMap.zero_apply, derivCocycle_apply]
  have hinv := hΦ_inv Φ; have hsym := hΦ_symm Φ
  have hskew := (LieDerivation.mem_altBilinSkewSubalgebra.mp (δ h).property).isBilinSkew hsym
  have c1 : Φ.val ⁅x, (δ h).val y⁆ z = Φ.val ((δ h).val y) ⁅z, x⁆ := by
    rw [hinv.apply_lie_cyclic hsym z x ((δ h).val y), hsym.eq ⁅z, x⁆ ((δ h).val y)]
  have c2 : Φ.val ⁅(δ h).val x, y⁆ z = Φ.val ((δ h).val x) ⁅y, z⁆ := by
    rw [← hinv.apply_lie_cyclic hsym ((δ h).val x) y z, hsym.eq ⁅y, z⁆ ((δ h).val x)]
  rw [LieDerivation.apply_lie_eq_add, map_add, LinearMap.add_apply, c1, c2,
    hskew.apply_left ⁅y, z⁆ x, hskew.apply_left ⁅z, x⁆ y,
    hsym.eq ⁅y, z⁆ ((δ h).val x), hsym.eq ⁅z, x⁆ ((δ h).val y)]; abel

private lemma derivCocycle_equivariant (h : H) (x y : L) :
    derivCocycle Φ δ ((δ h).val x) y + derivCocycle Φ δ x ((δ h).val y) =
      ⁅h, derivCocycle Φ δ x y⁆ := by
  ext k; simp only [LinearMap.add_apply, derivCocycle_apply, Module.Dual.lie_apply]
  have hsym := hΦ_symm Φ
  have hskew := (LieDerivation.mem_altBilinSkewSubalgebra.mp (δ h).property).isBilinSkew hsym
  have hcomm : (δ ⁅h, k⁆).val x = (δ h).val ((δ k).val x) - (δ k).val ((δ h).val x) :=
    congrArg (fun D : LieDerivation.altBilinSkewSubalgebra Φ.val hsym ↦ D.val x) (δ.map_lie h k)
  rw [hskew.apply_right ((δ k).val x) y, hcomm, map_sub, LinearMap.sub_apply]; abel

private lemma mid_leibniz (u v w : DoubleExtension Φ δ) :
    ⁅u, ⁅v, w⁆⁆.mid = ⁅⁅u, v⁆, w⁆.mid + ⁅v, ⁅u, w⁆⁆.mid := by
  have hcomm (a b : H) (x : L) : (δ ⁅a, b⁆).val x =
    (δ a).val ((δ b).val x) - (δ b).val ((δ a).val x) :=
    congrArg (fun D : LieDerivation.altBilinSkewSubalgebra Φ.val (hΦ_symm Φ) ↦ D.val x)
      (δ.map_lie a b)
  simp only [lie_mid, lie_act, map_add, map_sub, hcomm, LieDerivation.apply_lie_eq_add,
    add_lie, sub_lie, lie_add, lie_sub]
  rw [leibniz_lie u.mid v.mid w.mid,
    ← lie_skew v.mid ((δ w.act).val u.mid), ← lie_skew ((δ v.act).val u.mid) w.mid]; abel

private lemma dual_leibniz (u v w : DoubleExtension Φ δ) :
    ⁅u, ⁅v, w⁆⁆.dual = ⁅⁅u, v⁆, w⁆.dual + ⁅v, ⁅u, w⁆⁆.dual := by
  have c_jac : derivCocycle Φ δ u.mid ⁅v.mid, w.mid⁆ =
      derivCocycle Φ δ ⁅u.mid, v.mid⁆ w.mid + derivCocycle Φ δ v.mid ⁅u.mid, w.mid⁆ := by
    have hj := derivCocycle_jacobi Φ δ u.mid v.mid w.mid
    have t1 := derivCocycle_swap Φ δ u.mid ⁅v.mid, w.mid⁆
    have t2 : derivCocycle Φ δ ⁅w.mid, u.mid⁆ v.mid = derivCocycle Φ δ v.mid ⁅u.mid, w.mid⁆ := by
      calc derivCocycle Φ δ ⁅w.mid, u.mid⁆ v.mid
          = -derivCocycle Φ δ v.mid ⁅w.mid, u.mid⁆ := derivCocycle_swap Φ δ v.mid ⁅w.mid, u.mid⁆
        _ = -derivCocycle Φ δ v.mid (-⁅u.mid, w.mid⁆) := by rw [← lie_skew w.mid u.mid]
        _ = derivCocycle Φ δ v.mid ⁅u.mid, w.mid⁆ := by rw [derivCocycle_neg_right, neg_neg]
    rw [t1, t2] at hj
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero]; convert hj using 1; abel)
  simp only [lie_dual, lie_mid, lie_act, lie_add, lie_sub,
    derivCocycle_add_left, derivCocycle_add_right, derivCocycle_sub_left, derivCocycle_sub_right]
  rw [leibniz_lie u.act v.act w.dual, leibniz_lie u.act w.act v.dual,
    leibniz_lie v.act w.act u.dual, ← derivCocycle_equivariant Φ δ u.act v.mid w.mid,
    ← derivCocycle_equivariant Φ δ v.act u.mid w.mid,
    ← derivCocycle_equivariant Φ δ w.act u.mid v.mid, c_jac,
    derivCocycle_swap Φ δ v.mid ((δ w.act).val u.mid)]; abel

/-- The Medina–Revoy double extension `DoubleExtension Φ δ` is a Lie ring. -/
instance instLieRing : LieRing (DoubleExtension Φ δ) where
  add_lie u v w := by
    ext : 1
    · simp only [lie_dual, add_dual, add_mid, add_act, add_lie, lie_add, derivCocycle_add_left]
      abel
    · simp only [lie_mid, add_mid, add_act, add_lie, map_add, AddMemClass.coe_add,
        LieDerivation.add_apply]; abel
    · exact add_lie u.act v.act w.act
  lie_add u v w := by
    ext : 1
    · simp only [lie_dual, add_dual, add_mid, add_act, lie_add, add_lie, derivCocycle_add_right]
      abel
    · simp only [lie_mid, add_mid, add_act, lie_add, map_add, AddMemClass.coe_add,
        LieDerivation.add_apply]; abel
    · exact lie_add u.act v.act w.act
  lie_self u := by ext : 1 <;> simp [derivCocycle_self]
  leibniz_lie u v w := by
    ext : 1
    · exact dual_leibniz Φ δ u v w
    · exact mid_leibniz Φ δ u v w
    · exact leibniz_lie u.act v.act w.act

/-- The Medina–Revoy double extension `DoubleExtension Φ δ` is an $R$-Lie algebra. -/
instance instLieAlgebra : LieAlgebra R (DoubleExtension Φ δ) where
  lie_smul _ _ _ := by
    ext : 1
    · ext; simp [smul_sub, smul_add]
    · simp [smul_sub, smul_add]
    · simp

/-- The hyperbolic-extended $R$-bilinear form
$\widetilde{B}((\alpha, x, h), (\beta, y, k)) = \alpha(k) + \beta(h) + \Phi(x, y)$. -/
def bilinForm : LinearMap.BilinForm R (DoubleExtension Φ δ) where
  toFun u :=
    { toFun v := u.dual v.act + v.dual u.act + Φ.val u.mid v.mid
      map_add' _ _ := by simp; ring
      map_smul' _ _ := by simp; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [add_dual, add_mid, add_act, LinearMap.add_apply, map_add, LinearMap.coe_mk,
      AddHom.coe_mk]; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [smul_dual, smul_mid, smul_act, LinearMap.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring

@[simp, grind =] theorem bilinForm_apply (u v : DoubleExtension Φ δ) :
    bilinForm Φ δ u v = u.dual v.act + v.dual u.act + Φ.val u.mid v.mid := by rfl

/-- Symmetry of $\widetilde{B}$ on `DoubleExtension Φ δ`. -/
theorem isSymm_bilinForm : (bilinForm Φ δ).IsSymm where
  eq u v := by simp only [bilinForm_apply, (hΦ_symm Φ).eq u.mid v.mid]; abel

/-- Lie-invariance of $\widetilde{B}$ on `DoubleExtension Φ δ`. -/
theorem lieInvariant_bilinForm : (bilinForm Φ δ).lieInvariant (DoubleExtension Φ δ) := by
  intro u v w
  simp only [bilinForm_apply, lie_dual, lie_mid, lie_act, LinearMap.add_apply, LinearMap.sub_apply,
    Module.Dual.lie_apply, derivCocycle_apply, map_add, map_sub]
  have hinv := (hΦ_inv Φ) u.mid v.mid w.mid; have hsym := hΦ_symm Φ
  have su : LieDerivation.IsBilinSkew Φ.val (δ u.act).val :=
    (LieDerivation.mem_altBilinSkewSubalgebra.mp (δ u.act).property).isBilinSkew hsym
  have sv : LieDerivation.IsBilinSkew Φ.val (δ v.act).val :=
    (LieDerivation.mem_altBilinSkewSubalgebra.mp (δ v.act).property).isBilinSkew hsym
  rw [hinv, su.apply_left v.mid w.mid, sv.apply_left u.mid w.mid,
    hsym.eq ((δ w.act).val u.mid) v.mid, ← lie_skew v.act w.act, map_neg]; abel

/-- Bundled invariant symmetric form on `DoubleExtension Φ δ`. -/
def invariantForm :
    TauCeti.LieModule.invariantForms R (DoubleExtension Φ δ) (DoubleExtension Φ δ) :=
  ⟨bilinForm Φ δ, TauCeti.LieModule.mem_invariantForms_iff.mpr
    ⟨lieInvariant_bilinForm Φ δ, isSymm_bilinForm Φ δ⟩⟩

@[simp] theorem coe_invariantForm : (invariantForm Φ δ).val = bilinForm Φ δ := by rfl

/-- The Lie ideal $H^* \oplus \{0\} \oplus \{0\}$ of `DoubleExtension Φ δ`. -/
def dualIdeal : LieIdeal R (DoubleExtension Φ δ) where
  carrier := {u | u.mid = 0 ∧ u.act = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  smul_mem' _ _ hu := ⟨by simp [hu.1], by simp [hu.2]⟩
  lie_mem {_ _} hv := ⟨by simp [hv.1, hv.2], by simp [hv.2]⟩

@[simp, grind =] theorem mem_dualIdeal_iff {u : DoubleExtension Φ δ} :
    u ∈ dualIdeal Φ δ ↔ u.mid = 0 ∧ u.act = 0 := Iff.rfl

/-- The Lie ideal `dualIdeal Φ δ` ($H^* \oplus \{0\} \oplus \{0\}$) is abelian. -/
instance instIsLieAbelianDualIdeal : IsLieAbelian (dualIdeal Φ δ) where
  trivial u v := by
    ext : 1; have hu := u.property; have hv := v.property; ext : 1 <;> simp [hu.1, hu.2, hv.1, hv.2]

/-- Total isotropy of `dualIdeal Φ δ` with respect to $\widetilde{B}$. -/
theorem bilinForm_eq_zero_of_mem_dualIdeal {u v : DoubleExtension Φ δ}
    (hu : u ∈ dualIdeal Φ δ) (hv : v ∈ dualIdeal Φ δ) :
    bilinForm Φ δ u v = 0 := by simp [hu.1, hu.2, hv.1, hv.2]

/-- The Lie ideal $H^* \oplus L \oplus \{0\}$ of elements with vanishing $H$-component. -/
def dualMidIdeal : LieIdeal R (DoubleExtension Φ δ) where
  carrier := {u | u.act = 0}
  zero_mem' := rfl
  add_mem' {_ _} hu hv := by rw [Set.mem_ofPred_eq] at hu hv ⊢; simp [hu, hv]
  smul_mem' _ _ hu := by rw [Set.mem_ofPred_eq] at hu ⊢; simp [hu]
  lie_mem {_ _} hv := by rw [Set.mem_ofPred_eq] at hv ⊢; simp [hv]

@[simp, grind =] theorem mem_dualMidIdeal_iff {u : DoubleExtension Φ δ} :
    u ∈ dualMidIdeal Φ δ ↔ u.act = 0 := Iff.rfl

/-- Containment $H^* \oplus \{0\} \oplus \{0\} \le H^* \oplus L \oplus \{0\}$. -/
theorem dualIdeal_le_dualMidIdeal : dualIdeal Φ δ ≤ dualMidIdeal Φ δ := fun _ hu ↦ hu.2

/-- The $\widetilde{B}$-orthogonal complement of `dualIdeal Φ δ` contains `dualMidIdeal Φ δ`
($H^* \oplus L \oplus \{0\}$). -/
theorem dualMidIdeal_le_orthogonal_dualIdeal :
    dualMidIdeal Φ δ ≤
      LieAlgebra.InvariantForm.orthogonal (bilinForm Φ δ) (lieInvariant_bilinForm Φ δ)
        (dualIdeal Φ δ) := by
  intro v hv; rw [LieAlgebra.InvariantForm.mem_orthogonal]; intro u hu
  rw [mem_dualIdeal_iff] at hu; rw [mem_dualMidIdeal_iff] at hv; simp [hu.1, hu.2, hv]

/-- Canonical projection $(\alpha, x, h) \mapsto (x, h)$ onto $L \rtimes_\delta H$. -/
def projSemiDirect :
    DoubleExtension Φ δ →ₗ⁅R⁆
      L ⋊⁅(LieDerivation.altBilinSkewSubalgebra Φ.val
        (TauCeti.LieModule.mem_invariantForms_iff.mp Φ.property).2).incl.comp δ⁆ H :=
  { toFun := fun u ↦ ⟨u.mid, u.act⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp, map_lie' := fun {_ _} ↦ by ext <;> simp }

@[simp] theorem projSemiDirect_left (u : DoubleExtension Φ δ) :
    (projSemiDirect Φ δ u).left = u.mid := by rfl

@[simp] theorem projSemiDirect_right (u : DoubleExtension Φ δ) :
    (projSemiDirect Φ δ u).right = u.act := by rfl

/-- Surjectivity of `projSemiDirect Φ δ` onto $L \rtimes_\delta H$. -/
theorem projSemiDirect_surjective : Function.Surjective (projSemiDirect Φ δ) :=
  fun z ↦ ⟨⟨0, z.left, z.right⟩, by ext <;> rfl⟩

/-- The kernel of `projSemiDirect Φ δ` equals the abelian ideal `dualIdeal Φ δ`. -/
@[simp] theorem ker_projSemiDirect : (projSemiDirect Φ δ).ker = dualIdeal Φ δ := by
  ext u; simp [LieHom.mem_ker, LieAlgebra.SemiDirectSum.ext_iff]

/-- If $\Phi$ is left-separating on $L$ and $\mathrm{eval} \colon H \to (H^*)^*$ is injective, then
$\widetilde{B}$ is left-separating on `DoubleExtension Φ δ`. -/
theorem separatingLeft_bilinForm (hL : Φ.val.SeparatingLeft)
    (hH : Function.Injective (Module.Dual.eval R H)) : (bilinForm Φ δ).SeparatingLeft := by
  intro u hu; ext : 1
  · ext k; simpa using hu ⟨0, 0, k⟩
  · exact hL u.mid fun y ↦ by simpa using hu ⟨0, y, 0⟩
  · exact hH (LinearMap.ext fun β ↦ by simpa using hu ⟨β, 0, 0⟩)

/-- Right-separability of $\widetilde{B}$ when $\Phi$ is left-separating and
$\mathrm{eval} \colon H \to (H^*)^*$ is injective. -/
theorem separatingRight_bilinForm (hL : Φ.val.SeparatingLeft)
    (hH : Function.Injective (Module.Dual.eval R H)) : (bilinForm Φ δ).SeparatingRight :=
  fun v hv ↦ separatingLeft_bilinForm Φ δ hL hH v fun u ↦
    ((isSymm_bilinForm Φ δ).eq v u).trans (hv u)

/-- Nondegeneracy of $\widetilde{B}$ when $\Phi$ is left-separating and
$\mathrm{eval} \colon H \to (H^*)^*$ is injective. -/
theorem nondegenerate_bilinForm_of_eval_injective (hL : Φ.val.SeparatingLeft)
    (hH : Function.Injective (Module.Dual.eval R H)) : (bilinForm Φ δ).Nondegenerate :=
  ⟨separatingLeft_bilinForm Φ δ hL hH, separatingRight_bilinForm Φ δ hL hH⟩

/-- Left-separability of $\widetilde{B}$ when $H$ is projective over $R$ and $\Phi$ is
left-separating. -/
theorem separatingLeft_bilinForm_of_projective [Module.Projective R H]
    (hL : Φ.val.SeparatingLeft) : (bilinForm Φ δ).SeparatingLeft :=
  separatingLeft_bilinForm Φ δ hL (Module.eval_apply_injective R)

/-- Right-separability of $\widetilde{B}$ when $H$ is projective over $R$ and $\Phi$ is
left-separating. -/
theorem separatingRight_bilinForm_of_projective [Module.Projective R H]
    (hL : Φ.val.SeparatingLeft) : (bilinForm Φ δ).SeparatingRight :=
  separatingRight_bilinForm Φ δ hL (Module.eval_apply_injective R)

/-- Nondegeneracy of $\widetilde{B}$ when $H$ is projective over $R$ (in particular over any field)
and $\Phi$ is left-separating on $L$. -/
theorem nondegenerate_bilinForm [Module.Projective R H] (hL : Φ.val.SeparatingLeft) :
    (bilinForm Φ δ).Nondegenerate :=
  nondegenerate_bilinForm_of_eval_injective Φ δ hL (Module.eval_apply_injective R)

end General
end DoubleExtension
end LieAlgebra

/-! ### Part 4: Cotangent and Diamond (Oscillator / Nappi–Witten) Lie Algebras -/

namespace TrivialLieModule

section AbelianLieInstances

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module wrapped in `TrivialLieModule R PUnit.{1} M` carries a canonical abelian Lie ring
structure with zero bracket. -/
scoped instance instLieRingZero : LieRing (TrivialLieModule R PUnit.{1} M) :=
  { bracket := fun _ _ ↦ 0, add_lie := fun _ _ _ ↦ (add_zero 0).symm,
    lie_add := fun _ _ _ ↦ (add_zero 0).symm, lie_self := fun _ ↦ rfl,
    leibniz_lie := fun _ _ _ ↦ (add_zero 0).symm }

/-- `TrivialLieModule R PUnit.{1} M` is an abelian Lie ring. -/
scoped instance instIsLieAbelianZero : IsLieAbelian (TrivialLieModule R PUnit.{1} M) :=
  ⟨fun _ _ ↦ rfl⟩

/-- `TrivialLieModule R PUnit.{1} M` is an abelian $R$-Lie algebra. -/
scoped instance instLieAlgebraZero : LieAlgebra R (TrivialLieModule R PUnit.{1} M) where
  lie_smul r _ _ := (smul_zero r).symm

end AbelianLieInstances
end TrivialLieModule

namespace LieAlgebra

section Cotangent

open scoped TrivialLieModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The *cotangent Lie algebra* $T^* H = H^* \oplus \{0\} \oplus H$ of an $R$-Lie algebra $H$,
realized as the Medina–Revoy double extension at `PUnit.{1}` with zero invariant form. -/
abbrev Cotangent (R H : Type*) [CommRing R] [LieRing H] [LieAlgebra R H] : Type _ :=
  DoubleExtension (0 : TauCeti.LieModule.invariantForms R PUnit.{1} PUnit.{1})
    (0 : H →ₗ⁅R⁆ LieDerivation.altBilinSkewSubalgebra
      (0 : TauCeti.LieModule.invariantForms R PUnit.{1} PUnit.{1}).val
      (TauCeti.LieModule.mem_invariantForms_iff.mp
        (0 : TauCeti.LieModule.invariantForms R PUnit.{1} PUnit.{1}).property).2)

/-- The coadjoint representation of $H$ on the abelian Lie algebra
`TrivialLieModule R PUnit.{1} (Module.Dual R H)`, viewed as a Lie homomorphism into derivations. -/
def coadjointDerivation (R H : Type*) [CommRing R] [LieRing H] [LieAlgebra R H] :
    H →ₗ⁅R⁆ LieDerivation R (TrivialLieModule R PUnit.{1} (Module.Dual R H))
      (TrivialLieModule R PUnit.{1} (Module.Dual R H)) where
  toFun h :=
    { toLinearMap := (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).symm.toLinearMap ∘ₗ
        LieModule.toEnd R H (Module.Dual R H) h ∘ₗ
        (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).toLinearMap
      leibniz' := fun _ _ ↦ by
        apply (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).injective
        simp [trivial_lie_zero] }
  map_add' _ _ := LieDerivation.ext fun _ ↦
    (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).injective (by simp)
  map_smul' _ _ := LieDerivation.ext fun _ ↦
    (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).injective (by simp)
  map_lie' {h k} := by
    ext α; apply (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).injective
    rw [LieDerivation.lie_apply, map_sub]
    simp only [LieDerivation.mk_coe, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LieModule.toEnd_apply_apply]
    exact eq_sub_of_add_eq (leibniz_lie h k
      ((TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)) α)).symm

@[simp]
theorem equiv_coadjointDerivation_apply {R H : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]
    (h : H) (α : TrivialLieModule R PUnit.{1} (Module.Dual R H)) :
    (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)) (coadjointDerivation R H h α) =
      ⁅h, (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)) α⁆ := by rfl

namespace Cotangent

section

variable {R H : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]

/-- Lie algebra isomorphism identifying `Cotangent R H` with $H^* \rtimes_{\mathrm{ad}^*} H$. -/
@[expose] def semiDirectLieEquiv :
    Cotangent R H ≃ₗ⁅R⁆
      TrivialLieModule R PUnit.{1} (Module.Dual R H) ⋊⁅coadjointDerivation R H⁆ H where
  toFun u := ⟨(TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).symm u.dual, u.act⟩
  invFun z := ⟨(TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)) z.left, PUnit.unit, z.right⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' {_ _} := LieAlgebra.SemiDirectSum.ext
    ((TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)).injective (by simp [trivial_lie_zero]))
    rfl

@[simp] theorem semiDirectLieEquiv_apply_right (u : Cotangent R H) :
    (semiDirectLieEquiv u).right = u.act := rfl

@[simp] theorem equiv_semiDirectLieEquiv_apply_left (u : Cotangent R H) :
    (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)) (semiDirectLieEquiv u).left = u.dual :=
  LinearEquiv.apply_symm_apply _ u.dual

@[simp] theorem semiDirectLieEquiv_symm_dual
    (z : TrivialLieModule R PUnit.{1} (Module.Dual R H) ⋊⁅coadjointDerivation R H⁆ H) :
    (semiDirectLieEquiv.symm z).dual =
      (TrivialLieModule.equiv R PUnit.{1} (Module.Dual R H)) z.left := rfl

@[simp] theorem semiDirectLieEquiv_symm_act
    (z : TrivialLieModule R PUnit.{1} (Module.Dual R H) ⋊⁅coadjointDerivation R H⁆ H) :
    (semiDirectLieEquiv.symm z).act = z.right := rfl

variable (R H) in
/-- The canonical neutral symmetric invariant bilinear form on `Cotangent R H`. -/
abbrev bilinForm : LinearMap.BilinForm R (Cotangent R H) := DoubleExtension.bilinForm _ _

/-- Explicit pairing formula $\alpha(k) + \beta(h)$ on `Cotangent R H`. -/
theorem bilinForm_apply (u v : Cotangent R H) :
    bilinForm R H u v = u.dual v.act + v.dual u.act := by simp [bilinForm]

/-- Left-separability of `Cotangent.bilinForm R H` when `Module.Dual.eval R H` is injective. -/
theorem separatingLeft_bilinForm (hH : Function.Injective (Module.Dual.eval R H)) :
    (bilinForm R H).SeparatingLeft :=
  DoubleExtension.separatingLeft_bilinForm _ _ (fun x _ ↦ Subsingleton.elim x 0) hH

/-- Right-separability of `Cotangent.bilinForm R H` when `Module.Dual.eval R H` is injective. -/
theorem separatingRight_bilinForm (hH : Function.Injective (Module.Dual.eval R H)) :
    (bilinForm R H).SeparatingRight :=
  DoubleExtension.separatingRight_bilinForm _ _ (fun x _ ↦ Subsingleton.elim x 0) hH

/-- Nondegeneracy of `Cotangent.bilinForm R H` when $H$ is a projective $R$-module. -/
theorem nondegenerate_bilinForm [Module.Projective R H] : (bilinForm R H).Nondegenerate :=
  DoubleExtension.nondegenerate_bilinForm _ _ (fun x _ ↦ Subsingleton.elim x 0)

end
end Cotangent
end Cotangent

section Diamond

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Bundled invariant symmetric dot-product form on the abelian $R$-Lie algebra $R \times R$. -/
def planeDotInvariantForm (R : Type*) [CommRing R] :
    TauCeti.LieModule.invariantForms R (R × R) (R × R) :=
  ⟨LieDerivation.planeDotForm R, TauCeti.LieModule.mem_invariantForms_iff.mpr
    ⟨LieDerivation.lieInvariant_planeDotForm R, LieDerivation.isSymm_planeDotForm R⟩⟩

@[simp] theorem coe_planeDotInvariantForm (R : Type*) [CommRing R] :
    (planeDotInvariantForm R).val = LieDerivation.planeDotForm R := by rfl

/-- Lie homomorphism $\delta \colon R \to \mathrm{Der}_R^{\mathrm{alt}}(R^2, B)$ sending $r \in R$
to $r$ times the rotation derivation $(x_1, x_2) \mapsto (-x_2, x_1)$. -/
def diamondAction (R : Type*) [CommRing R] :
    R →ₗ⁅R⁆ LieDerivation.altBilinSkewSubalgebra (planeDotInvariantForm R).val
      (TauCeti.LieModule.mem_invariantForms_iff.mp (planeDotInvariantForm R).property).2 where
  toLinearMap := LinearMap.toSpanSingleton R _
    ⟨LieDerivation.planeRotation R, LieDerivation.isAltBilinSkew_planeRotation R⟩
  map_lie' {r s} := by
    have hrs : (⁅r, s⁆ : R) = 0 := by simp [Ring.lie_def, mul_comm]
    ext x <;> simp [hrs]

@[simp] theorem diamondAction_apply {R : Type*} [CommRing R] (r : R) (x : R × R) :
    ((diamondAction R r).val : R × R → R × R) x = (-r * x.2, r * x.1) := by
  change (r • LieDerivation.planeRotation R) x = (-r * x.2, r * x.1)
  ext <;> simp [LieDerivation.smul_apply]

/-- The $4$-dimensional solvable *diamond (oscillator / Nappi–Witten) Lie algebra*
$\mathfrak{d}_4(R) = \mathcal{D}(R^2, B, R, \delta)$ over a commutative ring $R$. -/
abbrev Diamond (R : Type*) [CommRing R] : Type _ :=
  DoubleExtension (planeDotInvariantForm R) (diamondAction R)

namespace Diamond

section CommRing

variable (R : Type*) [CommRing R]

/-- The hyperbolic-extended symmetric invariant bilinear form on `Diamond R`. -/
abbrev bilinForm : LinearMap.BilinForm R (Diamond R) :=
  DoubleExtension.bilinForm (planeDotInvariantForm R) (diamondAction R)

/-- Symmetry of `Diamond.bilinForm R`. -/
theorem isSymm_bilinForm : (bilinForm R).IsSymm := DoubleExtension.isSymm_bilinForm _ _

/-- Lie-invariance of `Diamond.bilinForm R`. -/
theorem lieInvariant_bilinForm : (bilinForm R).lieInvariant (Diamond R) :=
  DoubleExtension.lieInvariant_bilinForm _ _

/-- Left-separability of `Diamond.bilinForm R` over any commutative ring $R$. -/
theorem separatingLeft_bilinForm : (bilinForm R).SeparatingLeft :=
  DoubleExtension.separatingLeft_bilinForm_of_projective _ _
    (LieDerivation.separatingLeft_planeDotForm R)

/-- Right-separability of `Diamond.bilinForm R` over any commutative ring $R$. -/
theorem separatingRight_bilinForm : (bilinForm R).SeparatingRight :=
  DoubleExtension.separatingRight_bilinForm_of_projective _ _
    (LieDerivation.separatingLeft_planeDotForm R)

/-- Nondegeneracy of `Diamond.bilinForm R` over any commutative ring $R$. -/
theorem nondegenerate_bilinForm : (bilinForm R).Nondegenerate :=
  DoubleExtension.nondegenerate_bilinForm _ _ (LieDerivation.separatingLeft_planeDotForm R)

/-- Central generator $(\mathrm{id}_R, (0, 0), 0)$ of `Diamond R`. -/
def centralGen : Diamond R := ⟨LinearMap.id, (0, 0), 0⟩

/-- Every element in `dualIdeal` ($R^* \oplus \{0\} \oplus \{0\}$) of `Diamond R` is central. -/
theorem dualIdeal_le_center :
    DoubleExtension.dualIdeal (planeDotInvariantForm R) (diamondAction R) ≤
      LieAlgebra.center R (Diamond R) := by
  intro u hu
  rw [DoubleExtension.mem_dualIdeal_iff] at hu; rw [LieModule.mem_maxTrivSubmodule]; intro v
  ext : 1
  · refine LinearMap.ext fun k ↦ ?_
    have hvk : (⁅v.act, k⁆ : R) = 0 := by simp [Ring.lie_def, mul_comm]
    simp [hu.1, hu.2, Module.Dual.lie_apply, hvk]
  · simp [hu.1, hu.2]
  · simp [hu.2]

/-- `centralGen R` belongs to the center of `Diamond R`. -/
theorem centralGen_mem_center : centralGen R ∈ LieAlgebra.center R (Diamond R) :=
  dualIdeal_le_center R ((DoubleExtension.mem_dualIdeal_iff _ _).mpr ⟨rfl, rfl⟩)

/-- First derived ideal containment $[\mathfrak{d}_4(R), \mathfrak{d}_4(R)] \le R^* \oplus R^2$. -/
theorem derivedSeries_one_le_dualMidIdeal :
    LieAlgebra.derivedSeries R (Diamond R) 1 ≤
      DoubleExtension.dualMidIdeal (planeDotInvariantForm R) (diamondAction R) := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
  intro u _ v _; rw [DoubleExtension.mem_dualMidIdeal_iff, DoubleExtension.lie_act]
  simp [Ring.lie_def, mul_comm]

/-- Second derived ideal containment in $R^* \oplus \{0\} \oplus \{0\}$. -/
theorem derivedSeries_two_le_dualIdeal :
    LieAlgebra.derivedSeries R (Diamond R) 2 ≤
      DoubleExtension.dualIdeal (planeDotInvariantForm R) (diamondAction R) := by
  have h1 := derivedSeries_one_le_dualMidIdeal R
  refine (LieSubmodule.mono_lie h1 h1).trans ?_
  rw [LieSubmodule.lie_le_iff]; intro u hu v hv
  rw [DoubleExtension.mem_dualMidIdeal_iff] at hu hv; rw [DoubleExtension.mem_dualIdeal_iff]
  have hm : (⁅u.mid, v.mid⁆ : R × R) = 0 := by ext <;> simp [Ring.lie_def, mul_comm]
  simp [hu, hv, hm]

/-- The third derived ideal of `Diamond R` vanishes: `derivedSeries R (Diamond R) 3 = ⊥`. -/
theorem derivedSeries_three_eq_bot : LieAlgebra.derivedSeries R (Diamond R) 3 = ⊥ := by
  rw [eq_bot_iff]
  have h2 : LieAlgebra.derivedSeries R (Diamond R) 2 ≤ LieAlgebra.center R (Diamond R) :=
    (derivedSeries_two_le_dualIdeal R).trans (dualIdeal_le_center R)
  exact (LieSubmodule.mono_lie le_top h2).trans
    (LieModule.ideal_oper_maxTrivSubmodule_eq_bot R (Diamond R) (Diamond R) ⊤).le

/-- The diamond Lie algebra `Diamond R` is solvable over every commutative ring $R$. -/
instance instIsSolvable : LieAlgebra.IsSolvable (Diamond R) :=
  LieAlgebra.IsSolvable.mk (derivedSeries_three_eq_bot R)

/-- First plane basis element $(0, (1, 0), 0)$ in `Diamond R`. -/
def e₁ : Diamond R := ⟨0, (1, 0), 0⟩

/-- Second plane basis element $(0, (0, 1), 0)$ in `Diamond R`. -/
def e₂ : Diamond R := ⟨0, (0, 1), 0⟩

/-- In `Diamond R`, the bracket $[e_1, e_2]$ equals `centralGen R`. -/
@[simp] theorem lie_e₁_e₂ : ⁅e₁ R, e₂ R⁆ = centralGen R := by
  ext : 1
  · exact LinearMap.ext fun k ↦ by simp [e₁, e₂, centralGen, diamondAction_apply]
  · ext <;> simp [e₁, e₂, centralGen, Ring.lie_def]
  · simp [e₁, e₂, centralGen]

end CommRing

section Nontrivial

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring $R$, `centralGen R` is nonzero. -/
theorem centralGen_ne_zero : centralGen R ≠ 0 := by
  intro h; have hv := congrArg (fun u : Diamond R ↦ u.dual 1) h; simp [centralGen] at hv

/-- Over a nontrivial commutative ring $R$, the center of `Diamond R` is nontrivial (`≠ ⊥`). -/
theorem center_ne_bot : LieAlgebra.center R (Diamond R) ≠ ⊥ := by
  intro h; have hm := centralGen_mem_center R; rw [h, LieSubmodule.mem_bot] at hm
  exact centralGen_ne_zero R hm

/-- Over a nontrivial commutative ring $R$, `Diamond R` is non-abelian. -/
theorem not_isLieAbelian : ¬ IsLieAbelian (Diamond R) := by
  intro _; have h0 : ⁅e₁ R, e₂ R⁆ = 0 := trivial_lie_zero _ _ _ _
  rw [lie_e₁_e₂] at h0; exact centralGen_ne_zero R h0

/-- Over a nontrivial commutative ring $R$, the Cartan $3$-form of `Diamond R` is nonzero. -/
theorem cartanThreeForm_ne_zero :
    (bilinForm R).cartanThreeForm (lieInvariant_bilinForm R) (isSymm_bilinForm R) ≠ 0 := by
  rw [Ne, (bilinForm R).cartanThreeForm_eq_zero_iff_isLieAbelian
    (lieInvariant_bilinForm R) (isSymm_bilinForm R) (separatingRight_bilinForm R)]
  exact not_isLieAbelian R

end Nontrivial
end Diamond
end Diamond
end LieAlgebra
