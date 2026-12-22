module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar $\mathrm{SL}_2(\mathbb{R})$ Action, Holonomy Transforms, and Equivariant Configurations

We introduce the foundational definitions and basic API for the Siegel–Veech integration formula:
1. The standard linear action of $\mathrm{SL}_2(\mathbb{R})$ on $\mathbb{R}^2$
   (`Dynamics.sl2PlanarAct`, `Dynamics.sl2PlanarLinearEquiv`, `Dynamics.sl2PuncturedHomeomorph`)
   and its preservation of planar Lebesgue measure (`Dynamics.measurePreserving_sl2PlanarAct`).
2. Extended and real Siegel–Veech transforms (`Dynamics.siegelVeechENNReal`,
   `Dynamics.siegelVeechTransform`), closed-ball holonomy counts (`Dynamics.holonomyBallCount`),
   and the Euclidean holonomy systole (`Dynamics.holonomySystole`).
3. $\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy configurations
   (`Dynamics.IsEquivariantHolonomyConfig`), measurability of Borel indicator sums, and
   characterization via finite extended closed-ball integrals.

## Main declarations

- `Dynamics.sl2PlanarAct`, `Dynamics.sl2PlanarLinearEquiv`, `Dynamics.sl2PuncturedHomeomorph`,
  `Dynamics.measurePreserving_sl2PlanarAct`, `Dynamics.measurableSet_image_sl2PlanarAct`.
- `Dynamics.siegelVeechENNReal`, `Dynamics.siegelVeechTransform`,
  `Dynamics.holonomyBallCount`, `Dynamics.holonomySystole`.
- `Dynamics.IsEquivariantHolonomyConfig`,
  `Dynamics.isEquivariantHolonomyConfig_iff_lintegral_lt_top`,
  `Dynamics.isEquivariantHolonomyConfig_empty`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix

namespace Dynamics

section PlanarAction

variable (g g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (u v : EuclideanSpace ℝ (Fin 2))

/-- Standard linear action of $g \in \mathrm{SL}_2(\mathbb{R})$ on `EuclideanSpace ℝ (Fin 2)`. -/
def sl2PlanarAct (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (g.val *ᵥ v.ofLp)

/-- Definitional unfolding of `Dynamics.sl2PlanarAct`. -/
theorem sl2PlanarAct_def : sl2PlanarAct g v = WithLp.toLp 2 (g.val *ᵥ v.ofLp) := by rfl

/-- Underlying coordinate vector of `Dynamics.sl2PlanarAct g v`. -/
@[simp, grind =]
theorem ofLp_sl2PlanarAct : (sl2PlanarAct g v).ofLp = g.val *ᵥ v.ofLp := by rfl

/-- Coordinatewise evaluation of `Dynamics.sl2PlanarAct g v`. -/
@[simp, grind =]
theorem sl2PlanarAct_apply (i : Fin 2) :
    (sl2PlanarAct g v).ofLp i = (g.val *ᵥ v.ofLp) i := by rfl

/-- The identity matrix in $\mathrm{SL}_2(\mathbb{R})$ acts trivially via
`Dynamics.sl2PlanarAct`. -/
@[simp, grind =]
theorem sl2PlanarAct_one : sl2PlanarAct 1 v = v := by ext i; simp [sl2PlanarAct]

/-- Multiplicativity of `Dynamics.sl2PlanarAct` on $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =]
theorem sl2PlanarAct_mul :
    sl2PlanarAct (g₁ * g₂) v = sl2PlanarAct g₁ (sl2PlanarAct g₂ v) := by
  ext i; simp [sl2PlanarAct, Matrix.mulVec_mulVec]

/-- Left cancellation of `Dynamics.sl2PlanarAct` with its inverse $g^{-1}$. -/
@[simp, grind =]
theorem sl2PlanarAct_inv_apply : sl2PlanarAct g⁻¹ (sl2PlanarAct g v) = v := by
  rw [← sl2PlanarAct_mul, inv_mul_cancel, sl2PlanarAct_one]

/-- Right cancellation of `Dynamics.sl2PlanarAct` with its inverse $g^{-1}$. -/
@[simp, grind =]
theorem sl2PlanarAct_apply_inv : sl2PlanarAct g (sl2PlanarAct g⁻¹ v) = v := by
  rw [← sl2PlanarAct_mul, mul_inv_cancel, sl2PlanarAct_one]

/-- `Dynamics.sl2PlanarAct g` fixes $0 \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem sl2PlanarAct_zero : sl2PlanarAct g 0 = 0 := by ext i; simp [sl2PlanarAct]

/-- Additivity of `Dynamics.sl2PlanarAct g`. -/
@[simp, grind =]
theorem sl2PlanarAct_add :
    sl2PlanarAct g (u + v) = sl2PlanarAct g u + sl2PlanarAct g v := by
  ext i; simp [sl2PlanarAct, Matrix.mulVec_add]

/-- Negation equivariance of `Dynamics.sl2PlanarAct g`. -/
@[simp, grind =]
theorem sl2PlanarAct_neg : sl2PlanarAct g (-v) = -sl2PlanarAct g v := by
  ext i; simp [sl2PlanarAct, Matrix.mulVec_neg]

/-- Subtraction equivariance of `Dynamics.sl2PlanarAct g`. -/
@[simp, grind =]
theorem sl2PlanarAct_sub :
    sl2PlanarAct g (u - v) = sl2PlanarAct g u - sl2PlanarAct g v := by
  rw [sub_eq_add_neg, sl2PlanarAct_add, sl2PlanarAct_neg, sub_eq_add_neg]

/-- Real scalar homogeneity of `Dynamics.sl2PlanarAct g`. -/
@[simp, grind =]
theorem sl2PlanarAct_smul (c : ℝ) :
    sl2PlanarAct g (c • v) = c • sl2PlanarAct g v := by
  ext i; simp [sl2PlanarAct, Matrix.mulVec_smul]

/-- Distributive multiplicative action of $\mathrm{SL}_2(\mathbb{R})$ on $\mathbb{R}^2$. -/
scoped instance instDistribMulActionSL2Planar :
    DistribMulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) (EuclideanSpace ℝ (Fin 2)) where
  smul := sl2PlanarAct; one_smul := sl2PlanarAct_one; mul_smul := sl2PlanarAct_mul
  smul_zero := sl2PlanarAct_zero; smul_add := sl2PlanarAct_add

/-- Commutativity of `Dynamics.sl2PlanarAct` with real scalar multiplication on $\mathbb{R}^2$. -/
scoped instance instSMulCommClassSL2Planar :
    SMulCommClass (Matrix.SpecialLinearGroup (Fin 2) ℝ) ℝ (EuclideanSpace ℝ (Fin 2)) where
  smul_comm g c v := sl2PlanarAct_smul g v c

/-- Identification of `g • v` on `EuclideanSpace ℝ (Fin 2)` with `Dynamics.sl2PlanarAct`. -/
theorem sl2Planar_smul_def : g • v = sl2PlanarAct g v := by rfl

/-- Injectivity of `Dynamics.sl2PlanarAct` for fixed $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem sl2PlanarAct_injective : Function.Injective (sl2PlanarAct g) :=
  Function.LeftInverse.injective (sl2PlanarAct_inv_apply g)

/-- Surjectivity of `Dynamics.sl2PlanarAct` for fixed $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem sl2PlanarAct_surjective : Function.Surjective (sl2PlanarAct g) :=
  Function.RightInverse.surjective (sl2PlanarAct_apply_inv g)

/-- Bijectivity of `Dynamics.sl2PlanarAct` for fixed $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem sl2PlanarAct_bijective : Function.Bijective (sl2PlanarAct g) :=
  ⟨sl2PlanarAct_injective g, sl2PlanarAct_surjective g⟩

/-- `Dynamics.sl2PlanarAct g v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem sl2PlanarAct_eq_zero_iff : sl2PlanarAct g v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by simpa using congr_arg (sl2PlanarAct g⁻¹) h, fun h ↦ h ▸ sl2PlanarAct_zero g⟩

/-- Continuous $\mathbb{R}$-linear automorphism of $\mathbb{R}^2$ induced by $g$. -/
noncomputable def sl2PlanarLinearEquiv (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := sl2PlanarAct g, invFun := sl2PlanarAct g⁻¹, map_add' := sl2PlanarAct_add g,
      map_smul' := fun c v ↦ sl2PlanarAct_smul g v c, left_inv := sl2PlanarAct_inv_apply g,
      right_inv := sl2PlanarAct_apply_inv g }

/-- Definitional unfolding of `Dynamics.sl2PlanarLinearEquiv`. -/
theorem sl2PlanarLinearEquiv_def : sl2PlanarLinearEquiv g = LinearEquiv.toContinuousLinearEquiv
    { toFun := sl2PlanarAct g, invFun := sl2PlanarAct g⁻¹, map_add' := sl2PlanarAct_add g,
      map_smul' := fun c v ↦ sl2PlanarAct_smul g v c, left_inv := sl2PlanarAct_inv_apply g,
      right_inv := sl2PlanarAct_apply_inv g } := by rfl

/-- Evaluation of `Dynamics.sl2PlanarLinearEquiv` agrees with `Dynamics.sl2PlanarAct`. -/
@[simp, grind =]
theorem sl2PlanarLinearEquiv_apply :
    sl2PlanarLinearEquiv g v = sl2PlanarAct g v := by rfl

/-- Evaluation of the inverse of `Dynamics.sl2PlanarLinearEquiv` equals action by $g^{-1}$. -/
@[simp, grind =]
theorem sl2PlanarLinearEquiv_symm_apply :
    (sl2PlanarLinearEquiv g).symm v = sl2PlanarAct g⁻¹ v := by rfl

/-- `Dynamics.sl2PlanarLinearEquiv 1` is the identity automorphism of $\mathbb{R}^2$. -/
@[simp, grind =]
theorem sl2PlanarLinearEquiv_one :
    sl2PlanarLinearEquiv 1 = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v; simp

/-- Composition law for `Dynamics.sl2PlanarLinearEquiv` on $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =]
theorem sl2PlanarLinearEquiv_mul :
    sl2PlanarLinearEquiv (g₁ * g₂) = (sl2PlanarLinearEquiv g₂).trans (sl2PlanarLinearEquiv g₁) := by
  ext v; simp

/-- Every `Dynamics.sl2PlanarLinearEquiv g` has real linear determinant `1`. -/
@[simp]
theorem det_sl2PlanarLinearEquiv : LinearMap.det
    (sl2PlanarLinearEquiv g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b
      (sl2PlanarLinearEquiv g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        g.val := by
    ext i j; simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, sl2PlanarAct]
  rw [← LinearMap.det_toMatrix b, hmat, g.prop]

/-- Continuity of `Dynamics.sl2PlanarAct` for fixed $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem continuous_sl2PlanarAct : Continuous (sl2PlanarAct g) := (sl2PlanarLinearEquiv g).continuous

/-- Borel measurability of `Dynamics.sl2PlanarAct` for fixed $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem measurable_sl2PlanarAct : Measurable (sl2PlanarAct g) :=
  (continuous_sl2PlanarAct g).measurable

/-- Images of Borel sets under `Dynamics.sl2PlanarAct` are Borel measurable. -/
theorem measurableSet_image_sl2PlanarAct {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : MeasurableSet E) : MeasurableSet (sl2PlanarAct g '' E) :=
  (sl2PlanarLinearEquiv g).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hE

/-- Every $g \in \mathrm{SL}_2(\mathbb{R})$ preserves planar Lebesgue measure on $\mathbb{R}^2$. -/
theorem measurePreserving_sl2PlanarAct : MeasurePreserving (sl2PlanarAct g) volume volume := by
  have hcoe : ⇑(sl2PlanarLinearEquiv g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      sl2PlanarAct g := rfl
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := (sl2PlanarLinearEquiv g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
  rw [det_sl2PlanarLinearEquiv g] at hmap
  exact ⟨measurable_sl2PlanarAct g,
    by simpa only [hcoe, inv_one, abs_one, ENNReal.ofReal_one, one_smul] using hmap one_ne_zero⟩

/-- Homeomorphism of $\mathbb{R}^2 \setminus \{0\}$ induced by $g \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2PuncturedHomeomorph (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} ≃ₜ {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} where
  toFun v := ⟨sl2PlanarAct g v.val, (sl2PlanarAct_eq_zero_iff g v.val).not.mpr v.property⟩
  invFun v := ⟨sl2PlanarAct g⁻¹ v.val, (sl2PlanarAct_eq_zero_iff g⁻¹ v.val).not.mpr v.property⟩
  left_inv v := Subtype.ext (sl2PlanarAct_inv_apply g v.val)
  right_inv v := Subtype.ext (sl2PlanarAct_apply_inv g v.val)
  continuous_toFun := ((continuous_sl2PlanarAct g).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_sl2PlanarAct g⁻¹).comp continuous_subtypeVal).subtype_mk _

/-- Definitional unfolding of `Dynamics.sl2PuncturedHomeomorph`. -/
theorem sl2PuncturedHomeomorph_def (w : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :
    (sl2PuncturedHomeomorph g w).val = sl2PlanarAct g w.val := by rfl

/-- Coercion of `Dynamics.sl2PuncturedHomeomorph g w` to $\mathbb{R}^2$ equals
`Dynamics.sl2PlanarAct g w.1`. -/
@[simp, grind =]
theorem coe_sl2PuncturedHomeomorph_apply
    (w : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :
    (sl2PuncturedHomeomorph g w : EuclideanSpace ℝ (Fin 2)) = sl2PlanarAct g w.val := by rfl

/-- The inverse homeomorphism of `Dynamics.sl2PuncturedHomeomorph g` is given by $g^{-1}$. -/
@[simp, grind =]
theorem sl2PuncturedHomeomorph_symm :
    (sl2PuncturedHomeomorph g).symm = sl2PuncturedHomeomorph g⁻¹ := by
  ext w : 1; exact Subtype.ext rfl

/-- Multiplicative action of $\mathrm{SL}_2(\mathbb{R})$ on $\mathbb{R}^2 \setminus \{0\}$. -/
scoped instance instMulActionSL2Punctured :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℝ) {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} where
  smul g w := sl2PuncturedHomeomorph g w
  one_smul w := by exact Subtype.ext (sl2PlanarAct_one w.val)
  mul_smul g₁ g₂ w := by exact Subtype.ext (sl2PlanarAct_mul g₁ g₂ w.val)

/-- Coercion of the punctured-plane action `g • w` to $\mathbb{R}^2$ equals
`Dynamics.sl2PlanarAct g w.1`. -/
@[simp, grind =]
theorem coe_sl2Punctured_smul (w : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :
    ((g • w : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) : EuclideanSpace ℝ (Fin 2)) =
      sl2PlanarAct g w.val := by rfl

end PlanarAction

section HolonomyTransforms

variable {Y : Type*} (S : Y → Set (EuclideanSpace ℝ (Fin 2)))

/-- Extended Siegel–Veech transform
$\widehat{f}_{\mathcal{S}}(y) = \sum_{v \in \mathcal{S}(y)} f(v)$. -/
noncomputable def siegelVeechENNReal (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∑' v : S y, f v.val

/-- Definitional unfolding of `Dynamics.siegelVeechENNReal`. -/
theorem siegelVeechENNReal_def (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (y : Y) :
    siegelVeechENNReal S f y = ∑' v : S y, f v.val := by rfl

/-- The extended Siegel–Veech transform of the zero function vanishes. -/
@[simp, grind =]
theorem siegelVeechENNReal_zero (y : Y) : siegelVeechENNReal S 0 y = 0 := by
  simp [siegelVeechENNReal]

/-- The extended Siegel–Veech transform over the empty configuration vanishes. -/
@[simp, grind =]
theorem siegelVeechENNReal_empty (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (y : Y) :
    siegelVeechENNReal (fun _ ↦ ∅) f y = 0 := by simp [siegelVeechENNReal]

/-- Additivity of `Dynamics.siegelVeechENNReal` in the integrand. -/
@[simp, grind =]
theorem siegelVeechENNReal_add (f g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (y : Y) :
    siegelVeechENNReal S (f + g) y = siegelVeechENNReal S f y + siegelVeechENNReal S g y := tsum_add

/-- Scalar homogeneity of `Dynamics.siegelVeechENNReal` for constants in
$\mathbb{R}_{\ge 0}^\infty$. -/
@[simp, grind =]
theorem siegelVeechENNReal_const_smul (c : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (y : Y) :
    siegelVeechENNReal S (c • f) y = c * siegelVeechENNReal S f y := ENNReal.tsum_mul_left

/-- Removing $0 \in \mathbb{R}^2$ from $B$ leaves `Dynamics.siegelVeechENNReal` of
$\mathbf{1}_B$ unchanged whenever $0 \notin \mathcal{S}(y)$ for all $y$. -/
theorem siegelVeechENNReal_indicator_diff_zero {S : Y → Set (EuclideanSpace ℝ (Fin 2))}
    (h0 : ∀ y, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y) (B : Set (EuclideanSpace ℝ (Fin 2))) :
    siegelVeechENNReal S (B.indicator 1) = siegelVeechENNReal S ((B \ {0}).indicator 1) :=
  funext fun y ↦ tsum_congr fun v ↦ by
    have hv0 : v.val ≠ 0 := fun h ↦ h0 y (h ▸ v.property)
    by_cases hvB : v.val ∈ B <;> simp [hvB, hv0]

/-- The extended Siegel–Veech transform of $\mathbf{1}_B$ equals the extended cardinality of
$\mathcal{S}(y) \cap B$. -/
theorem siegelVeechENNReal_indicator_one (B : Set (EuclideanSpace ℝ (Fin 2))) (y : Y) :
    siegelVeechENNReal S (B.indicator 1) y = ((S y ∩ B).encard : ℝ≥0∞) := by
  classical
  let e : ↑{v : S y | v.val ∈ B} ≃ ↑(S y ∩ B) :=
    ⟨fun v ↦ ⟨v.val.val, v.val.property, v.property⟩, fun v ↦ ⟨⟨v.val, v.property.1⟩, v.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [siegelVeechENNReal_def,
    (tsum_congr fun v ↦ by by_cases hv : v.val ∈ B <;> simp [hv]).trans
      (tsum_subtype (s := {v : S y | v.val ∈ B}) (f := fun _ : S y ↦ (1 : ℝ≥0∞))).symm,
    Equiv.tsum_eq e (fun _ ↦ (1 : ℝ≥0∞)), ENNReal.tsum_set_one]

/-- Real Siegel–Veech transform $\widehat{f}_{\mathcal{S}}(y) =
\sum_{v \in \mathcal{S}(y)} f(v)$. -/
noncomputable def siegelVeechTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Y) : ℝ :=
  ∑' v : S y, f v.val

/-- Definitional unfolding of `Dynamics.siegelVeechTransform`. -/
theorem siegelVeechTransform_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Y) :
    siegelVeechTransform S f y = ∑' v : S y, f v.val := by rfl

/-- The real Siegel–Veech transform of the zero function vanishes. -/
@[simp, grind =]
theorem siegelVeechTransform_zero (y : Y) : siegelVeechTransform S 0 y = 0 := by
  simp [siegelVeechTransform]

/-- The real Siegel–Veech transform over the empty configuration vanishes. -/
@[simp, grind =]
theorem siegelVeechTransform_empty (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Y) :
    siegelVeechTransform (fun _ ↦ ∅) f y = 0 := by simp [siegelVeechTransform]

/-- Real scalar homogeneity of `Dynamics.siegelVeechTransform`. -/
@[simp, grind =]
theorem siegelVeechTransform_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : Y) : siegelVeechTransform S (c • f) y = c * siegelVeechTransform S f y := tsum_mul_left

/-- Negation equivariance of `Dynamics.siegelVeechTransform`. -/
@[simp, grind =]
theorem siegelVeechTransform_neg (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Y) :
    siegelVeechTransform S (-f) y = -siegelVeechTransform S f y := tsum_neg

/-- Closed-ball count $N_{\mathcal{S}}(y, R) = \#\{v \in \mathcal{S}(y) \mid \|v\|_2 \le R\}$. -/
noncomputable def holonomyBallCount (y : Y) (R : ℝ) : ℕ := (S y ∩ Metric.closedBall 0 R).ncard

/-- Definitional unfolding of `Dynamics.holonomyBallCount`. -/
theorem holonomyBallCount_def (y : Y) (R : ℝ) :
    holonomyBallCount S y R = (S y ∩ Metric.closedBall 0 R).ncard := by rfl

/-- The closed-ball holonomy count of the empty configuration is `0`. -/
@[simp, grind =]
theorem holonomyBallCount_empty (y : Y) (R : ℝ) :
    holonomyBallCount (fun _ ↦ ∅) y R = 0 := by simp [holonomyBallCount]

/-- The closed-ball holonomy count vanishes for every negative radius $R < 0$. -/
@[simp, grind =]
theorem holonomyBallCount_of_neg (y : Y) {R : ℝ} (hR : R < 0) :
    holonomyBallCount S y R = 0 := by simp [holonomyBallCount, Metric.closedBall_eq_empty.mpr hR]

/-- The closed-ball holonomy count at radius `0` vanishes whenever $0 \notin \mathcal{S}(y)$. -/
@[simp, grind =]
theorem holonomyBallCount_zero_of_zero_notMem
    {S : Y → Set (EuclideanSpace ℝ (Fin 2))} {y : Y} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y) :
    holonomyBallCount S y 0 = 0 := by
  have hempty : S y ∩ Metric.closedBall 0 0 = ∅ := by
    ext v; simp only [mem_inter_iff, Metric.mem_closedBall, dist_zero_right, norm_le_zero_iff,
      mem_empty_iff_false, iff_false, not_and]; rintro hv rfl; exact h0 hv
  rw [holonomyBallCount_def, hempty, ncard_empty]

/-- Euclidean holonomy systole $\ell_{\min}(y) = \inf\{\|v\|_2 \mid v \in \mathcal{S}(y)\}$. -/
noncomputable def holonomySystole (y : Y) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) '' S y)

/-- Definitional unfolding of `Dynamics.holonomySystole`. -/
theorem holonomySystole_def (y : Y) :
    holonomySystole S y = sInf ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) '' S y) := by rfl

/-- The holonomy systole of the empty configuration defaults to `0`. -/
@[simp, grind =]
theorem holonomySystole_empty (y : Y) : holonomySystole (fun _ ↦ ∅) y = 0 := by
  simp [holonomySystole]

/-- Nonnegativity of `Dynamics.holonomySystole`. -/
theorem holonomySystole_nonneg (y : Y) : 0 ≤ holonomySystole S y := by
  by_cases hne : (S y).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg v)
  · rw [holonomySystole_def, not_nonempty_iff_eq_empty.mp hne]; simp

/-- Every holonomy vector $v \in \mathcal{S}(y)$ bounds `Dynamics.holonomySystole` from above. -/
theorem holonomySystole_le_norm {S : Y → Set (EuclideanSpace ℝ (Fin 2))} {y : Y}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ S y) : holonomySystole S y ≤ ‖v‖ :=
  csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg w⟩ ⟨v, hv, rfl⟩

end HolonomyTransforms

section EquivariantConfig

variable {Y : Type*} [MeasurableSpace Y] [SMul (Matrix.SpecialLinearGroup (Fin 2) ℝ) Y]

/-- An $\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy configuration on $(Y, \nu)$: countable
subsets $\mathcal{S}(y) \subseteq \mathbb{R}^2 \setminus \{0\}$ with $\mathcal{S}(g \cdot y) =
g \cdot \mathcal{S}(y)$, measurable Borel indicator sums, and $L^1(\nu)$ ball counts (with
$\nu$-a.e. finite closed-ball intersections) for all $R > 0$. -/
def IsEquivariantHolonomyConfig (S : Y → Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Y) : Prop :=
  (∀ y, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y) ∧ (∀ y, (S y).Countable) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : Y), S (g • y) = sl2PlanarAct g '' S y) ∧
    (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B → (0 : EuclideanSpace ℝ (Fin 2)) ∉ B →
      Measurable (fun y ↦ ∑' v : S y, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val)) ∧
    (∀ R : ℝ, 0 < R → ∀ᵐ y ∂ν, (S y ∩ Metric.closedBall 0 R).Finite) ∧
    (∀ R : ℝ, 0 < R → Integrable (fun y ↦ ((S y ∩ Metric.closedBall 0 R).ncard : ℝ)) ν)

/-- Definitional unfolding of `Dynamics.IsEquivariantHolonomyConfig`. -/
theorem isEquivariantHolonomyConfig_def (S : Y → Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Y) :
    IsEquivariantHolonomyConfig S ν =
      ((∀ y, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y) ∧ (∀ y, (S y).Countable) ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : Y), S (g • y) = sl2PlanarAct g '' S y) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
          (0 : EuclideanSpace ℝ (Fin 2)) ∉ B →
          Measurable (fun y ↦ ∑' v : S y, B.indicator (1 : EuclideanSpace ℝ (Fin 2) →
            ℝ≥0∞) v.val)) ∧
        (∀ R : ℝ, 0 < R → ∀ᵐ y ∂ν, (S y ∩ Metric.closedBall 0 R).Finite) ∧
        (∀ R : ℝ, 0 < R → Integrable (fun y ↦ ((S y ∩ Metric.closedBall 0 R).ncard : ℝ)) ν)) :=
  by rfl

/-- Equivalence characterization of `Dynamics.IsEquivariantHolonomyConfig`. -/
@[simp, grind =]
theorem isEquivariantHolonomyConfig_iff {S : Y → Set (EuclideanSpace ℝ (Fin 2))}
    {ν : Measure Y} : IsEquivariantHolonomyConfig S ν ↔
      (∀ y, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y) ∧ (∀ y, (S y).Countable) ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : Y), S (g • y) = sl2PlanarAct g '' S y) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
          (0 : EuclideanSpace ℝ (Fin 2)) ∉ B →
          Measurable (fun y ↦ ∑' v : S y, B.indicator (1 : EuclideanSpace ℝ (Fin 2) →
            ℝ≥0∞) v.val)) ∧
        (∀ R : ℝ, 0 < R → ∀ᵐ y ∂ν, (S y ∩ Metric.closedBall 0 R).Finite) ∧
        (∀ R : ℝ, 0 < R → Integrable (fun y ↦ ((S y ∩ Metric.closedBall 0 R).ncard : ℝ)) ν) :=
  by rfl

namespace IsEquivariantHolonomyConfig

variable {S : Y → Set (EuclideanSpace ℝ (Fin 2))} {ν : Measure Y}

/-- Every holonomy configuration excludes $0 \in \mathbb{R}^2$. -/
theorem zero_notMem (hS : IsEquivariantHolonomyConfig S ν) (y : Y) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y := hS.1 y

/-- Every fiber $\mathcal{S}(y)$ is countable. -/
theorem countable (hS : IsEquivariantHolonomyConfig S ν) (y : Y) : (S y).Countable := hS.2.1 y

/-- Equivariance $\mathcal{S}(g \cdot y) = g \cdot \mathcal{S}(y)$ of the configuration. -/
theorem equivariant (hS : IsEquivariantHolonomyConfig S ν)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : Y) : S (g • y) = sl2PlanarAct g '' S y :=
  hS.2.2.1 g y

/-- Measurability of the Siegel–Veech indicator sum on Borel sets avoiding $0$. -/
theorem measurable_indicator_punctured (hS : IsEquivariantHolonomyConfig S ν)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ B) :
    Measurable (siegelVeechENNReal S (B.indicator 1)) := hS.2.2.2.1 B hB h0

/-- Measurability of the Siegel–Veech indicator sum for every Borel $B \subseteq \mathbb{R}^2$. -/
theorem measurable_indicator (hS : IsEquivariantHolonomyConfig S ν)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    Measurable (siegelVeechENNReal S (B.indicator 1)) := by
  rw [siegelVeechENNReal_indicator_diff_zero hS.zero_notMem B]
  exact hS.2.2.2.1 (B \ {0}) (hB.diff (measurableSet_singleton 0)) (fun h ↦ h.2 rfl)

/-- Almost-everywhere finiteness of $\mathcal{S}(y) \cap \overline{B}(0, R)$ for $R > 0$. -/
theorem ae_finite_closedBall (hS : IsEquivariantHolonomyConfig S ν) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ y ∂ν, (S y ∩ Metric.closedBall 0 R).Finite := hS.2.2.2.2.1 R hR

/-- Integrability in $L^1(\nu)$ of `Dynamics.holonomyBallCount` for $R > 0$. -/
theorem integrable_holonomyBallCount (hS : IsEquivariantHolonomyConfig S ν) {R : ℝ} (hR : 0 < R) :
    Integrable (fun y ↦ (holonomyBallCount S y R : ℝ)) ν := hS.2.2.2.2.2 R hR

/-- Almost everywhere, the extended Siegel–Veech transform of $\mathbf{1}_{\overline{B}(0, R)}$
agrees with `Dynamics.holonomyBallCount` for $R > 0$. -/
theorem ae_siegelVeechENNReal_closedBall (hS : IsEquivariantHolonomyConfig S ν)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ y ∂ν, siegelVeechENNReal S ((Metric.closedBall 0 R).indicator 1) y =
      ENNReal.ofReal (holonomyBallCount S y R : ℝ) := by
  filter_upwards [hS.ae_finite_closedBall hR] with y hy
  rw [siegelVeechENNReal_indicator_one, ← hy.cast_ncard_eq, ENat.toENNReal_coe,
    ENNReal.ofReal_natCast, holonomyBallCount_def]

/-- Finiteness of the extended closed-ball counting integral for $R > 0$. -/
theorem lintegral_closedBall_lt_top (hS : IsEquivariantHolonomyConfig S ν) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y, siegelVeechENNReal S ((Metric.closedBall 0 R).indicator 1) y ∂ν < ⊤ := by
  rw [lintegral_congr_ae (hS.ae_siegelVeechENNReal_closedBall hR)]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) (hS.integrable_holonomyBallCount hR).2
  rw [← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _)]

end IsEquivariantHolonomyConfig

/-- Equivalence between `Dynamics.IsEquivariantHolonomyConfig` and finiteness of the extended
counting integral $\int_Y \widehat{\mathbf{1}_{\overline{B}(0, R)}}_{\mathcal{S}}\,d\nu < \infty$
for all $R > 0$. -/
theorem isEquivariantHolonomyConfig_iff_lintegral_lt_top
    {S : Y → Set (EuclideanSpace ℝ (Fin 2))} {ν : Measure Y} :
    IsEquivariantHolonomyConfig S ν ↔
      (∀ y, (0 : EuclideanSpace ℝ (Fin 2)) ∉ S y) ∧ (∀ y, (S y).Countable) ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : Y), S (g • y) = sl2PlanarAct g '' S y) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
          (0 : EuclideanSpace ℝ (Fin 2)) ∉ B →
          Measurable (fun y ↦ ∑' v : S y, B.indicator (1 : EuclideanSpace ℝ (Fin 2) →
            ℝ≥0∞) v.val)) ∧
        (∀ R : ℝ, 0 < R →
          ∫⁻ y, siegelVeechENNReal S ((Metric.closedBall 0 R).indicator 1) y ∂ν < ⊤) := by
  refine ⟨fun hS ↦ ⟨hS.zero_notMem, hS.countable, hS.equivariant, hS.2.2.2.1,
    fun R hR ↦ hS.lintegral_closedBall_lt_top hR⟩, fun ⟨h0, hcount, heqv, hmeas, hlt⟩ ↦ ?_⟩
  have hfin_int : ∀ R : ℝ, 0 < R → (∀ᵐ y ∂ν, (S y ∩ Metric.closedBall 0 R).Finite) ∧
      Integrable (fun y ↦ ((S y ∩ Metric.closedBall 0 R).ncard : ℝ)) ν := fun R hR ↦ by
    have hm : Measurable (siegelVeechENNReal S ((Metric.closedBall 0 R).indicator 1)) := by
      rw [siegelVeechENNReal_indicator_diff_zero h0]
      exact hmeas _ (measurableSet_closedBall.diff (measurableSet_singleton 0)) (fun h ↦ h.2 rfl)
    have hfin : ∀ᵐ y ∂ν, (S y ∩ Metric.closedBall 0 R).Finite := by
      filter_upwards [ae_lt_top hm (hlt R hR).ne] with y hy
      rw [siegelVeechENNReal_indicator_one] at hy
      exact encard_lt_top_iff.mp (ENat.toENNReal_lt.mp hy)
    refine ⟨hfin, (integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hlt R hR).ne).congr ?_⟩
    filter_upwards [hfin] with y hy
    rw [siegelVeechENNReal_indicator_one, ← hy.cast_ncard_eq, ENat.toENNReal_coe,
      ENNReal.toReal_natCast]
  exact ⟨h0, hcount, heqv, hmeas, fun R hR ↦ (hfin_int R hR).1, fun R hR ↦ (hfin_int R hR).2⟩

/-- The empty configuration is unconditionally an equivariant holonomy configuration. -/
theorem isEquivariantHolonomyConfig_empty (ν : Measure Y) :
    IsEquivariantHolonomyConfig (fun _ : Y ↦ (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ν :=
  ⟨fun _ ↦ notMem_empty 0, fun _ ↦ countable_empty, fun _ _ ↦ by simp,
    fun _ _ _ ↦ by simp [measurable_const], fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp,
    fun _ _ ↦ by simp⟩

end EquivariantConfig

end Dynamics
