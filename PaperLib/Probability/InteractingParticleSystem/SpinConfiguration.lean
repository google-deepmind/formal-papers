module

public import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Exclusion Spin Configurations, Spatial Translations, Cylinder Support, and Bond-Swap Operators

This module develops the measure-theoretic and algebraic foundations of Boolean spin configuration
spaces `Λ → Bool` over arbitrary site types `Λ` and additive groups `G` for interacting particle
systems:

1. **Spin valuations and occupation/vacancy indicators**:
   `ProbabilityTheory.spinVal`, `ProbabilityTheory.occInd`, and `ProbabilityTheory.vacInd` on
   `Bool`, together with their involution under negation, square and absolute-value identities,
   affine spin-indicator dictionary `(1 ± spinVal b) / 2`, orthogonal partition of unity, and
   antisymmetric and off-diagonal two-site product identities.
2. **Spatial translations on additive groups**:
   `ProbabilityTheory.shiftConfig` and the measurable automorphism
   `ProbabilityTheory.shiftConfigEquiv` on `G → Bool`, group action laws, commutation with
   `ProbabilityTheory.flipConfig`, and invariance of `ProbabilityTheory.bernoulliHomMeasure`.
3. **Finite-block projections, zero-padded extensions, block patching, and cylinder support**:
   `ProbabilityTheory.restrictBlock`, `ProbabilityTheory.extendBlockConfig`,
   `ProbabilityTheory.patchBlockConfig`, and `ProbabilityTheory.HasCylinderSupport`, together with
   product patching invariance of `ProbabilityTheory.bernoulliHomMeasure`, factorization through
   `Finset.restrict`, measurability with respect to `MeasureTheory.cylinderEvents`, uniform
   boundedness and finite-measure integrability, algebraic closure, translation equivariance, and
   nontrivial positive and negative witnesses.
4. **Coordinate swaps and symmetric bond-swap difference operators**:
   `ProbabilityTheory.swapCoord`, `ProbabilityTheory.swapCoordEquiv`, and
   `ProbabilityTheory.bondSwapDiff`, together with involution and commutation identities,
   invariance of `ProbabilityTheory.bernoulliHomMeasure`, linearity, swap antisymmetry,
   intertwining with `Finset.restrict` and `ProbabilityTheory.shiftConfig`, and nontrivial
   vanishing and non-vanishing witnesses.

## Main declarations

- `ProbabilityTheory.spinVal`, `ProbabilityTheory.occInd`, `ProbabilityTheory.vacInd`: real spin
  valuation in `{-1, 1}` and occupation/vacancy indicators in `{0, 1}`.
- `ProbabilityTheory.shiftConfig`, `ProbabilityTheory.shiftConfigEquiv`,
  `ProbabilityTheory.measurePreserving_shiftConfig_bernoulliHomMeasure`: spatial translation action
  on `G → Bool` and invariance of homogeneous Bernoulli product measures.
- `ProbabilityTheory.restrictBlock`, `ProbabilityTheory.extendBlockConfig`,
  `ProbabilityTheory.patchBlockConfig`,
  `ProbabilityTheory.measurePreserving_patchBlockConfig_bernoulliHomMeasure`: finite-block
  projection, zero-padded extension, and block coordinate patching.
- `ProbabilityTheory.HasCylinderSupport`,
  `ProbabilityTheory.hasCylinderSupport_iff_exists_comp_restrict`,
  `ProbabilityTheory.HasCylinderSupport.measurable_cylinderEvents`,
  `ProbabilityTheory.HasCylinderSupport.exists_abs_le`: finite-block cylinder support predicate,
  restriction factorization equivalence, cylinder-event measurability, and uniform boundedness.
- `ProbabilityTheory.swapCoord`, `ProbabilityTheory.swapCoordEquiv`,
  `ProbabilityTheory.measurePreserving_swapCoord_bernoulliHomMeasure`,
  `ProbabilityTheory.bondSwapDiff`: coordinate transposition on `Λ → Bool`, measure preservation,
  and symmetric bond-swap difference operator.

## References

* G. M. Schütz, *Mesoscale mode coupling theory for the weakly asymmetric simple exclusion
  process*, arXiv:2306.14825 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-! ### Spin valuations and occupation/vacancy indicators -/

section SpinAndIndicators

/-- Real spin valuation $\sigma : \mathrm{Bool} \to \{-1, 1\} \subseteq \mathbb{R}$ sending `true`
to `1` and `false` to `-1`. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `spinVal`. -/
theorem spinVal_def (b : Bool) : spinVal b = if b then (1 : ℝ) else -1 := rfl

/-- The spin valuation of `true` is `1`. -/
@[simp, grind =] theorem spinVal_true : spinVal true = 1 := rfl

/-- The spin valuation of `false` is `-1`. -/
@[simp, grind =] theorem spinVal_false : spinVal false = -1 := rfl

/-- Negating a Boolean spin negates its real spin valuation. -/
@[simp, grind =]
theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by cases b <;> simp

/-- Every Boolean spin valuation squares to `1`. -/
@[simp, grind =]
theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by cases b <;> norm_num

/-- Multiplying a Boolean spin valuation by itself yields `1`. -/
@[simp, grind =]
theorem spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by cases b <;> norm_num

/-- Every Boolean spin valuation has unit absolute value. -/
@[simp, grind =]
theorem abs_spinVal (b : Bool) : |spinVal b| = 1 := by cases b <;> norm_num

/-- Every Boolean spin valuation is bounded below by `-1`. -/
theorem neg_one_le_spinVal (b : Bool) : (-1 : ℝ) ≤ spinVal b := by cases b <;> norm_num

/-- Every Boolean spin valuation is bounded above by `1`. -/
theorem spinVal_le_one (b : Bool) : spinVal b ≤ 1 := by cases b <;> norm_num

/-- Real particle occupation indicator $\mathbf{n} : \mathrm{Bool} \to \{0, 1\} \subseteq
\mathbb{R}$ sending `true` to `1` and `false` to `0`. -/
def occInd (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional expansion of `occInd`. -/
theorem occInd_def (b : Bool) : occInd b = if b then (1 : ℝ) else 0 := rfl

/-- The occupation indicator of `true` is `1`. -/
@[simp, grind =] theorem occInd_true : occInd true = 1 := rfl

/-- The occupation indicator of `false` is `0`. -/
@[simp, grind =] theorem occInd_false : occInd false = 0 := rfl

/-- Real vacancy indicator $\mathbf{v} : \mathrm{Bool} \to \{0, 1\} \subseteq \mathbb{R}$ sending
`true` to `0` and `false` to `1`. -/
def vacInd (b : Bool) : ℝ := if b then 0 else 1

/-- Definitional expansion of `vacInd`. -/
theorem vacInd_def (b : Bool) : vacInd b = if b then (0 : ℝ) else 1 := rfl

/-- The vacancy indicator of `true` is `0`. -/
@[simp, grind =] theorem vacInd_true : vacInd true = 0 := rfl

/-- The vacancy indicator of `false` is `1`. -/
@[simp, grind =] theorem vacInd_false : vacInd false = 1 := rfl

/-- Negating a Boolean spin exchanges `occInd` with `vacInd`. -/
@[simp, grind =]
theorem occInd_not (b : Bool) : occInd (!b) = vacInd b := by cases b <;> rfl

/-- Negating a Boolean spin exchanges `vacInd` with `occInd`. -/
@[simp, grind =]
theorem vacInd_not (b : Bool) : vacInd (!b) = occInd b := by cases b <;> rfl

/-- Affine relation $\mathbf{n}(b) = (1 + \sigma(b)) / 2$ between occupation and spin valuation. -/
theorem occInd_eq_one_add_spinVal_div_two (b : Bool) :
    occInd b = (1 + spinVal b) / 2 := by
  cases b <;> norm_num

/-- Affine relation $\mathbf{v}(b) = (1 - \sigma(b)) / 2$ between vacancy and spin valuation. -/
theorem vacInd_eq_one_sub_spinVal_div_two (b : Bool) :
    vacInd b = (1 - spinVal b) / 2 := by
  cases b <;> norm_num

/-- Affine formula $\sigma(b) = 2\mathbf{n}(b) - 1$ expressing spin valuation via occupation. -/
theorem spinVal_eq_two_mul_occInd_sub_one (b : Bool) :
    spinVal b = 2 * occInd b - 1 := by
  cases b <;> norm_num

/-- Complementary identity $\mathbf{v}(b) = 1 - \mathbf{n}(b)$ between vacancy and occupation. -/
theorem vacInd_eq_one_sub_occInd (b : Bool) :
    vacInd b = 1 - occInd b := by
  cases b <;> norm_num

/-- Occupation and vacancy indicators form a partition of unity on `Bool`. -/
@[simp, grind =]
theorem occInd_add_vacInd (b : Bool) : occInd b + vacInd b = 1 := by cases b <;> norm_num

/-- Occupation and vacancy indicators are pointwise orthogonal on `Bool`. -/
@[simp, grind =]
theorem occInd_mul_vacInd (b : Bool) : occInd b * vacInd b = 0 := by cases b <;> norm_num

/-- Vacancy and occupation indicators are pointwise orthogonal on `Bool`. -/
@[simp, grind =]
theorem vacInd_mul_occInd (b : Bool) : vacInd b * occInd b = 0 := by cases b <;> norm_num

/-- The occupation indicator is idempotent on `Bool`. -/
@[simp, grind =]
theorem occInd_sq (b : Bool) : occInd b ^ 2 = occInd b := by cases b <;> norm_num

/-- The vacancy indicator is idempotent on `Bool`. -/
@[simp, grind =]
theorem vacInd_sq (b : Bool) : vacInd b ^ 2 = vacInd b := by cases b <;> norm_num

/-- Every occupation indicator value is nonnegative. -/
theorem occInd_nonneg (b : Bool) : 0 ≤ occInd b := by cases b <;> norm_num

/-- Every occupation indicator value is at most `1`. -/
theorem occInd_le_one (b : Bool) : occInd b ≤ 1 := by cases b <;> norm_num

/-- Every vacancy indicator value is nonnegative. -/
theorem vacInd_nonneg (b : Bool) : 0 ≤ vacInd b := by cases b <;> norm_num

/-- Every vacancy indicator value is at most `1`. -/
theorem vacInd_le_one (b : Bool) : vacInd b ≤ 1 := by cases b <;> norm_num

/-- Antisymmetric two-site occupation-vacancy difference identity:
$\mathbf{v}(b_2)\mathbf{n}(b_1) - \mathbf{v}(b_1)\mathbf{n}(b_2) =
(\sigma(b_1) - \sigma(b_2))/2$. -/
theorem vacInd_mul_occInd_sub (b₁ b₂ : Bool) :
    vacInd b₂ * occInd b₁ - vacInd b₁ * occInd b₂ = (spinVal b₁ - spinVal b₂) / 2 := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Symmetric two-site occupation-vacancy sum on distinct Boolean states equals `1`. -/
theorem vacInd_mul_occInd_add_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    vacInd b₁ * occInd b₂ + vacInd b₂ * occInd b₁ = 1 := by
  cases b₁ <;> cases b₂ <;> simp at h ⊢

end SpinAndIndicators

/-! ### Spatial translations on additive groups -/

section SpatialTranslation

variable {G : Type*} [AddGroup G]

/-- Spatial translation $\tau_g$ on `G → Bool` defined by $(\tau_g \eta)_x = \eta_{x + g}$. -/
def shiftConfig (g : G) (η : G → Bool) : G → Bool := fun x ↦ η (x + g)

/-- Definitional expansion of `shiftConfig`. -/
theorem shiftConfig_def (g : G) (η : G → Bool) : shiftConfig g η = fun x ↦ η (x + g) := rfl

/-- Coordinate evaluation of `shiftConfig`. -/
@[simp, grind =]
theorem shiftConfig_apply (g : G) (η : G → Bool) (x : G) : shiftConfig g η x = η (x + g) := rfl

/-- Translating by `0` is the identity on `G → Bool`. -/
@[simp, grind =]
theorem shiftConfig_zero (η : G → Bool) : shiftConfig (0 : G) η = η := by ext x; simp

/-- Composition law $\tau_{g_1}(\tau_{g_2} \eta) = \tau_{g_1 + g_2} \eta$ for spatial
translations on an additive group. -/
@[simp, grind =]
theorem shiftConfig_shiftConfig (g₁ g₂ : G) (η : G → Bool) :
    shiftConfig g₁ (shiftConfig g₂ η) = shiftConfig (g₁ + g₂) η := by
  ext x; simp [add_assoc]

/-- Left-inverse law $\tau_{-g}(\tau_g \eta) = \eta$ for spatial translations. -/
@[grind =]
theorem shiftConfig_neg_cancel_left (g : G) (η : G → Bool) :
    shiftConfig (-g) (shiftConfig g η) = η := by simp

/-- Right-inverse law $\tau_g(\tau_{-g} \eta) = \eta$ for spatial translations. -/
@[grind =]
theorem shiftConfig_neg_cancel_right (g : G) (η : G → Bool) :
    shiftConfig g (shiftConfig (-g) η) = η := by simp

/-- Spatial translation commutes with the global spin-flip involution `flipConfig`. -/
@[simp, grind =]
theorem shiftConfig_flipConfig (g : G) (η : G → Bool) :
    shiftConfig g (flipConfig η) = flipConfig (shiftConfig g η) := rfl

/-- Spatial translation by `g` is measurable with respect to the product $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_shiftConfig (g : G) : Measurable (shiftConfig g) :=
  Measurable.of_eval fun x ↦ measurable_pi_apply (x + g)

/-- Spatial translation by `g : G` packaged as a measurable automorphism of `G → Bool`. -/
def shiftConfigEquiv (g : G) : (G → Bool) ≃ᵐ (G → Bool) where
  toFun := shiftConfig g
  invFun := shiftConfig (-g)
  left_inv := shiftConfig_neg_cancel_left g
  right_inv := shiftConfig_neg_cancel_right g
  measurable_toFun := measurable_shiftConfig g
  measurable_invFun := measurable_shiftConfig (-g)

/-- Definitional evaluation of `shiftConfigEquiv`. -/
@[simp, grind =]
theorem shiftConfigEquiv_apply (g : G) (η : G → Bool) :
    shiftConfigEquiv g η = shiftConfig g η := rfl

/-- The inverse of `shiftConfigEquiv g` is `shiftConfigEquiv (-g)`. -/
@[simp, grind =]
theorem shiftConfigEquiv_symm (g : G) :
    (shiftConfigEquiv g).symm = shiftConfigEquiv (-g) := by ext η x; rfl

/-- Pointwise evaluation of `(shiftConfigEquiv g).symm`. -/
@[simp, grind =]
theorem shiftConfigEquiv_symm_apply (g : G) (η : G → Bool) :
    (shiftConfigEquiv g).symm η = shiftConfig (-g) η := rfl

/-- Spatial translation by `0` is the identity measurable equivalence. -/
@[simp]
theorem shiftConfigEquiv_zero : shiftConfigEquiv (0 : G) = MeasurableEquiv.refl (G → Bool) := by
  ext η x; simp

/-- Composition of `shiftConfigEquiv` follows $(\tau_{g_1} \circ \tau_{g_2})(\eta) =
\tau_{g_1 + g_2}(\eta)$. -/
theorem shiftConfigEquiv_trans (g₁ g₂ : G) :
    (shiftConfigEquiv g₂).trans (shiftConfigEquiv g₁) = shiftConfigEquiv (g₁ + g₂) := by
  ext η x; simp [add_assoc]

/-- Coercion of `shiftConfigEquiv g` to a bare function equals `shiftConfig g`. -/
@[simp]
theorem coe_shiftConfigEquiv (g : G) :
    (shiftConfigEquiv g : (G → Bool) → (G → Bool)) = shiftConfig g := rfl

/-- Spatial translation preserves the homogeneous Bernoulli product measure
`bernoulliHomMeasure`. -/
theorem measurePreserving_shiftConfig_bernoulliHomMeasure (g : G) (p : unitInterval) :
    MeasurePreserving (shiftConfig g) (bernoulliHomMeasure G p) (bernoulliHomMeasure G p) := by
  have heq : shiftConfig g =
      MeasurableEquiv.piCongrLeft (fun _ : G ↦ Bool) (Equiv.addRight (-g)) := by
    ext η x
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  refine ⟨measurable_shiftConfig g, ?_⟩
  rw [heq, bernoulliHomMeasure_def]
  exact map_piCongrLeft_bernoulliProdMeasure (fun _ : G ↦ p) (Equiv.addRight (-g))

/-- Pushing `bernoulliHomMeasure G p` forward by `shiftConfig g` leaves it invariant. -/
@[simp]
theorem map_shiftConfig_bernoulliHomMeasure (g : G) (p : unitInterval) :
    (bernoulliHomMeasure G p).map (shiftConfig g) = bernoulliHomMeasure G p :=
  (measurePreserving_shiftConfig_bernoulliHomMeasure g p).map_eq

end SpatialTranslation

/-! ### Finite-block restrictions, zero-padded extensions, block patching, and cylinder support -/

section BlockAndCylinderSupport

variable {Λ : Type*}

/-- Sub-block coordinate projection $\Pi_{J, I} : (I \to \mathrm{Bool}) \to (J \to \mathrm{Bool})$
for nested finite subsets $J \subseteq I \subseteq \Lambda$. -/
def restrictBlock {I J : Finset Λ} (h : J ⊆ I) (η : I → Bool) : J → Bool :=
  Finset.restrict₂ (π := fun _ ↦ Bool) h η

/-- Definitional expansion of `restrictBlock`. -/
theorem restrictBlock_def {I J : Finset Λ} (h : J ⊆ I) (η : I → Bool) :
    restrictBlock h η = Finset.restrict₂ (π := fun _ ↦ Bool) h η := rfl

/-- Coordinate evaluation of `restrictBlock`. -/
@[simp, grind =]
theorem restrictBlock_apply {I J : Finset Λ} (h : J ⊆ I) (η : I → Bool) (x : J) :
    restrictBlock h η x = η ⟨x.val, h x.property⟩ := rfl

/-- Sub-block projection along the reflexive inclusion $I \subseteq I$ is the identity. -/
@[simp, grind =]
theorem restrictBlock_refl (I : Finset Λ) (η : I → Bool) :
    restrictBlock (Finset.Subset.refl I) η = η := rfl

/-- Composing `restrictBlock` with `Finset.restrict` yields `Finset.restrict` on the smaller
finite subset. -/
@[simp, grind =]
theorem restrictBlock_comp_restrict {I J : Finset Λ} (h : J ⊆ I) (η : Λ → Bool) :
    restrictBlock h (I.restrict η) = J.restrict η := rfl

/-- Functoriality of `restrictBlock` along nested inclusions $K \subseteq J \subseteq I$. -/
@[simp, grind =]
theorem restrictBlock_restrictBlock {I J K : Finset Λ} (hJK : K ⊆ J) (hJI : J ⊆ I)
    (η : I → Bool) :
    restrictBlock hJK (restrictBlock hJI η) = restrictBlock (hJK.trans hJI) η := rfl

/-- Sub-block projection `restrictBlock` is measurable. -/
@[fun_prop]
theorem measurable_restrictBlock {I J : Finset Λ} (h : J ⊆ I) :
    Measurable (restrictBlock h) :=
  Finset.measurable_restrict₂ (X := fun _ ↦ Bool) h

/-- Zero-padded extension $E_I : (I \to \mathrm{Bool}) \to (\Lambda \to \mathrm{Bool})$ extending a
finite-block configuration $\zeta$ by `false` outside $I$. -/
noncomputable def extendBlockConfig (I : Finset Λ) (ζ : I → Bool) (x : Λ) : Bool :=
  @dite Bool (x ∈ I) (Classical.propDecidable _) (fun hx ↦ ζ ⟨x, hx⟩) (fun _ ↦ false)

/-- Definitional expansion of `extendBlockConfig`. -/
theorem extendBlockConfig_def (I : Finset Λ) (ζ : I → Bool) (x : Λ) :
    extendBlockConfig I ζ x =
      @dite Bool (x ∈ I) (Classical.propDecidable _) (fun hx ↦ ζ ⟨x, hx⟩) (fun _ ↦ false) := rfl

/-- Inside `I`, `extendBlockConfig I ζ` agrees with `ζ`. -/
@[simp, grind =]
theorem extendBlockConfig_of_mem (I : Finset Λ) (ζ : I → Bool) {x : Λ} (hx : x ∈ I) :
    extendBlockConfig I ζ x = ζ ⟨x, hx⟩ := by
  classical simp [extendBlockConfig_def, hx]

/-- Outside `I`, `extendBlockConfig I ζ` takes the value `false`. -/
@[simp, grind =]
theorem extendBlockConfig_of_notMem (I : Finset Λ) (ζ : I → Bool) {x : Λ} (hx : x ∉ I) :
    extendBlockConfig I ζ x = false := by
  classical simp [extendBlockConfig_def, hx]

/-- Evaluating `extendBlockConfig I ζ` at a subtype element `x : I` recovers `ζ x`. -/
@[grind =]
theorem extendBlockConfig_coe (I : Finset Λ) (ζ : I → Bool) (x : I) :
    extendBlockConfig I ζ x = ζ x :=
  extendBlockConfig_of_mem I ζ x.property

/-- Restricting the zero-padded extension `extendBlockConfig I ζ` back to `I` recovers `ζ`. -/
@[simp, grind =]
theorem restrict_extendBlockConfig (I : Finset Λ) (ζ : I → Bool) :
    I.restrict (extendBlockConfig I ζ) = ζ := by
  ext x; exact extendBlockConfig_coe I ζ x

/-- Zero-padded block extension is measurable. -/
@[fun_prop]
theorem measurable_extendBlockConfig (I : Finset Λ) : Measurable (extendBlockConfig I) := by
  refine Measurable.of_eval fun x ↦ ?_
  by_cases hx : x ∈ I
  · have heq : (fun ζ : I → Bool ↦ extendBlockConfig I ζ x) = fun ζ ↦ ζ ⟨x, hx⟩ := by
      ext ζ; exact extendBlockConfig_of_mem I ζ hx
    rw [heq]; exact measurable_pi_apply (⟨x, hx⟩ : I)
  · have heq : (fun ζ : I → Bool ↦ extendBlockConfig I ζ x) = fun _ ↦ false := by
      ext ζ; exact extendBlockConfig_of_notMem I ζ hx
    rw [heq]; exact measurable_const

/-- Block patching $\eta[I \leftarrow \zeta]$ replacing the coordinates of $\eta : \Lambda \to
\mathrm{Bool}$ on $I$ by $\zeta : I \to \mathrm{Bool}$ while keeping $\eta$ outside $I$. -/
noncomputable def patchBlockConfig (I : Finset Λ) (η : Λ → Bool) (ζ : I → Bool) (x : Λ) : Bool :=
  @dite Bool (x ∈ I) (Classical.propDecidable _) (fun hx ↦ ζ ⟨x, hx⟩) (fun _ ↦ η x)

/-- Definitional expansion of `patchBlockConfig`. -/
theorem patchBlockConfig_def (I : Finset Λ) (η : Λ → Bool) (ζ : I → Bool) (x : Λ) :
    patchBlockConfig I η ζ x =
      @dite Bool (x ∈ I) (Classical.propDecidable _) (fun hx ↦ ζ ⟨x, hx⟩) (fun _ ↦ η x) := rfl

/-- Inside `I`, `patchBlockConfig I η ζ` agrees with the patch `ζ`. -/
@[simp, grind =]
theorem patchBlockConfig_of_mem (I : Finset Λ) (η : Λ → Bool) (ζ : I → Bool) {x : Λ}
    (hx : x ∈ I) :
    patchBlockConfig I η ζ x = ζ ⟨x, hx⟩ := by
  classical simp [patchBlockConfig_def, hx]

/-- Outside `I`, `patchBlockConfig I η ζ` agrees with the background configuration `η`. -/
@[simp, grind =]
theorem patchBlockConfig_of_notMem (I : Finset Λ) (η : Λ → Bool) (ζ : I → Bool) {x : Λ}
    (hx : x ∉ I) :
    patchBlockConfig I η ζ x = η x := by
  classical simp [patchBlockConfig_def, hx]

/-- Evaluating `patchBlockConfig I η ζ` at a subtype element `x : I` recovers `ζ x`. -/
@[grind =]
theorem patchBlockConfig_coe (I : Finset Λ) (η : Λ → Bool) (ζ : I → Bool) (x : I) :
    patchBlockConfig I η ζ x = ζ x :=
  patchBlockConfig_of_mem I η ζ x.property

/-- Restricting a patched configuration $\eta[I \leftarrow \zeta]$ to `I` recovers `ζ`. -/
@[simp, grind =]
theorem restrict_patchBlockConfig (I : Finset Λ) (η : Λ → Bool) (ζ : I → Bool) :
    I.restrict (patchBlockConfig I η ζ) = ζ := by
  ext x; exact patchBlockConfig_coe I η ζ x

/-- Patching `η` on `I` with its own restriction `I.restrict η` recovers `η`. -/
@[simp, grind =]
theorem patchBlockConfig_restrict_self (I : Finset Λ) (η : Λ → Bool) :
    patchBlockConfig I η (I.restrict η) = η := by
  ext x
  by_cases hx : x ∈ I
  · exact patchBlockConfig_of_mem I η (I.restrict η) hx
  · exact patchBlockConfig_of_notMem I η (I.restrict η) hx

/-- Successive patches on the same finite block `I` overwrite the earlier patch. -/
@[simp, grind =]
theorem patchBlockConfig_idem (I : Finset Λ) (η : Λ → Bool) (ζ₁ ζ₂ : I → Bool) :
    patchBlockConfig I (patchBlockConfig I η ζ₁) ζ₂ = patchBlockConfig I η ζ₂ := by
  ext x
  by_cases hx : x ∈ I
  · simp [hx]
  · simp [hx]

/-- The uncurried block patching map $(\eta, \zeta) \mapsto \eta[I \leftarrow \zeta]$ is
jointly measurable. -/
@[fun_prop]
theorem measurable_patchBlockConfig (I : Finset Λ) :
    Measurable (fun p : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I p.1 p.2) := by
  refine Measurable.of_eval fun x ↦ ?_
  by_cases hx : x ∈ I
  · have heq : (fun p : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I p.1 p.2 x) =
        fun p ↦ p.2 ⟨x, hx⟩ := by
      ext p; exact patchBlockConfig_of_mem I p.1 p.2 hx
    rw [heq]; exact (measurable_pi_apply (⟨x, hx⟩ : I)).comp measurable_snd
  · have heq : (fun p : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I p.1 p.2 x) =
        fun p ↦ p.1 x := by
      ext p; exact patchBlockConfig_of_notMem I p.1 p.2 hx
    rw [heq]; exact (measurable_pi_apply x).comp measurable_fst

/-- Block patching $(\eta, \zeta) \mapsto \eta[I \leftarrow \zeta]$ is measure-preserving from the
product of `bernoulliProdMeasure p` on $\Lambda$ and its restriction on $I$ to
`bernoulliProdMeasure p`. -/
theorem measurePreserving_patchBlockConfig_bernoulliProdMeasure (p : Λ → unitInterval)
    (I : Finset Λ) :
    MeasurePreserving (fun q : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I q.1 q.2)
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure (fun x : I ↦ p x)))
      (bernoulliProdMeasure p) := by
  let S : Set Λ := (I : Set Λ)
  have hcomp : (fun q : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I q.1 q.2) =
      (splitSetMeasurableEquiv S).symm ∘
        (fun q : (Λ → Bool) × (I → Bool) ↦ (q.2, (Sᶜ : Set Λ).domRestrict q.1)) := by
    ext q x
    by_cases hx : x ∈ I
    · have hxS : x ∈ S := hx
      simp [hx, splitSetMeasurableEquiv_symm_apply_of_mem S _ hxS]
    · have hxS : x ∉ S := hx
      simp [hx, splitSetMeasurableEquiv_symm_apply_of_notMem S _ hxS]
  rw [hcomp]
  have hmp1 : MeasurePreserving
      (fun q : (Λ → Bool) × (I → Bool) ↦ (q.2, (Sᶜ : Set Λ).domRestrict q.1))
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure (fun x : I ↦ p x)))
      ((bernoulliProdMeasure (fun x : S ↦ p x)).prod
        (bernoulliProdMeasure (fun x : (Sᶜ : Set Λ) ↦ p x))) := by
    have hdom : MeasurePreserving (Sᶜ : Set Λ).domRestrict (bernoulliProdMeasure p)
        (bernoulliProdMeasure (fun x : (Sᶜ : Set Λ) ↦ p x)) :=
      ⟨Measurable.of_eval fun x : (Sᶜ : Set Λ) ↦ measurable_pi_apply (x : Λ),
        map_domRestrict_bernoulliProdMeasure p (Sᶜ : Set Λ)⟩
    exact (MeasurePreserving.id (bernoulliProdMeasure (fun x : S ↦ p x))).prod hdom
      |>.comp Measure.measurePreserving_swap
  exact (measurePreserving_splitSetMeasurableEquiv p S).symm.comp hmp1

/-- Block patching $(\eta, \zeta) \mapsto \eta[I \leftarrow \zeta]$ is measure-preserving under
homogeneous Bernoulli product measures `bernoulliHomMeasure`. -/
theorem measurePreserving_patchBlockConfig_bernoulliHomMeasure (I : Finset Λ) (p : unitInterval) :
    MeasurePreserving (fun q : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I q.1 q.2)
      ((bernoulliHomMeasure Λ p).prod (bernoulliHomMeasure I p))
      (bernoulliHomMeasure Λ p) := by
  simpa only [bernoulliHomMeasure_def] using
    measurePreserving_patchBlockConfig_bernoulliProdMeasure (fun _ : Λ ↦ p) I

/-- Block patching pushes the product measure
`(bernoulliHomMeasure Λ p).prod (bernoulliHomMeasure I p)` forward to `bernoulliHomMeasure Λ p`. -/
@[simp]
theorem map_patchBlockConfig_bernoulliHomMeasure (I : Finset Λ) (p : unitInterval) :
    ((bernoulliHomMeasure Λ p).prod (bernoulliHomMeasure I p)).map
        (fun q : (Λ → Bool) × (I → Bool) ↦ patchBlockConfig I q.1 q.2) =
      bernoulliHomMeasure Λ p :=
  (measurePreserving_patchBlockConfig_bernoulliHomMeasure I p).map_eq

/-- An observable $f : (\Lambda \to \mathrm{Bool}) \to \mathbb{R}$ has cylinder support in a finite
subset $I \subseteq \Lambda$ if $f(\eta_1) = f(\eta_2)$ whenever $\eta_1$ and $\eta_2$ agree on
$I$. -/
def HasCylinderSupport (I : Finset Λ) (f : (Λ → Bool) → ℝ) : Prop :=
  ∀ ⦃η₁ η₂ : Λ → Bool⦄, (∀ x ∈ I, η₁ x = η₂ x) → f η₁ = f η₂

/-- Definitional expansion of `HasCylinderSupport`. -/
theorem hasCylinderSupport_def (I : Finset Λ) (f : (Λ → Bool) → ℝ) :
    HasCylinderSupport I f = ∀ ⦃η₁ η₂ : Λ → Bool⦄, (∀ x ∈ I, η₁ x = η₂ x) → f η₁ = f η₂ := rfl

/-- Characterization of `HasCylinderSupport` via agreement on coordinates in `I`. -/
@[simp, grind =]
theorem hasCylinderSupport_iff (I : Finset Λ) (f : (Λ → Bool) → ℝ) :
    HasCylinderSupport I f ↔ ∀ ⦃η₁ η₂ : Λ → Bool⦄, (∀ x ∈ I, η₁ x = η₂ x) → f η₁ = f η₂ :=
  Iff.rfl

/-- Congruence of `HasCylinderSupport` under equality of observables and finite support sets. -/
theorem hasCylinderSupport_congr {I J : Finset Λ} {f g : (Λ → Bool) → ℝ}
    (hIJ : I = J) (hfg : ∀ η, f η = g η) :
    HasCylinderSupport I f ↔ HasCylinderSupport J g := by
  rw [hIJ, funext hfg]

/-- An observable has cylinder support in `I` if and only if it factors through `I.restrict`. -/
theorem hasCylinderSupport_iff_exists_comp_restrict (I : Finset Λ) (f : (Λ → Bool) → ℝ) :
    HasCylinderSupport I f ↔ ∃ g : (I → Bool) → ℝ, f = g ∘ I.restrict := by
  refine ⟨fun hf ↦ ⟨fun ζ ↦ f (extendBlockConfig I ζ), ?_⟩, ?_⟩
  · ext η
    exact (hf fun x hx ↦ extendBlockConfig_of_mem I (I.restrict η) hx).symm
  · rintro ⟨g, rfl⟩ η₁ η₂ h
    exact congrArg g (funext fun ⟨x, hx⟩ ↦ h x hx)

/-- Any observable factored through `I.restrict` has cylinder support in `I`. -/
theorem hasCylinderSupport_comp_restrict (I : Finset Λ) (g : (I → Bool) → ℝ) :
    HasCylinderSupport I (g ∘ I.restrict) :=
  (hasCylinderSupport_iff_exists_comp_restrict I _).mpr ⟨g, rfl⟩

/-- An observable with cylinder support in `I` is invariant under zero-padded restriction to `I`. -/
theorem HasCylinderSupport.eq_extendBlockConfig_restrict {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (η : Λ → Bool) :
    f (extendBlockConfig I (I.restrict η)) = f η :=
  hf fun _ hx ↦ extendBlockConfig_of_mem I (I.restrict η) hx

/-- An observable with cylinder support in `I` depends only on the `I`-patch of its argument. -/
theorem HasCylinderSupport.eq_patchBlockConfig_restrict {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (ω η : Λ → Bool) :
    f (patchBlockConfig I ω (I.restrict η)) = f η :=
  hf fun _ hx ↦ patchBlockConfig_of_mem I ω (I.restrict η) hx

/-- Every observable with cylinder support in `I` is measurable with respect to the cylinder
$\sigma$-algebra `MeasureTheory.cylinderEvents (I : Set Λ)`. -/
theorem HasCylinderSupport.measurable_cylinderEvents {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    Measurable[MeasureTheory.cylinderEvents (X := fun _ : Λ ↦ Bool) (I : Set Λ)] f := by
  rcases (hasCylinderSupport_iff_exists_comp_restrict I f).mp hf with ⟨g, rfl⟩
  exact (measurable_of_finite g).comp (MeasureTheory.measurable_restrict_cylinderEvents (I : Set Λ))

/-- Every observable with cylinder support in a finite set `I` is measurable with respect to the
product $\sigma$-algebra. -/
theorem HasCylinderSupport.measurable {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    Measurable f :=
  hf.measurable_cylinderEvents.mono MeasureTheory.cylinderEvents_le_pi le_rfl

/-- Every observable with cylinder support in a finite set `I` is uniformly bounded in absolute
value on `Λ → Bool`. -/
theorem HasCylinderSupport.exists_abs_le {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Λ → Bool, |f η| ≤ C := by
  classical
  rcases (hasCylinderSupport_iff_exists_comp_restrict I f).mp hf with ⟨g, rfl⟩
  refine ⟨∑ ζ : I → Bool, |g ζ|, Finset.sum_nonneg fun ζ _ ↦ abs_nonneg (g ζ), fun η ↦ ?_⟩
  exact Finset.single_le_sum (fun ζ _ ↦ abs_nonneg (g ζ)) (Finset.mem_univ (I.restrict η))

/-- Every observable with cylinder support in a finite set `I` has bounded range in `ℝ`. -/
theorem HasCylinderSupport.isBounded_range {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    Bornology.IsBounded (Set.range f) := by
  rcases hf.exists_abs_le with ⟨C, _, hC⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨η, rfl⟩
  simpa only [Real.norm_eq_abs] using hC η

/-- Every observable with cylinder support in a finite set `I` is integrable under any finite
measure on `Λ → Bool`. -/
theorem HasCylinderSupport.integrable {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (μ : Measure (Λ → Bool)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  rcases hf.exists_abs_le with ⟨C, _, hC⟩
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun η ↦ ?_)
  simpa only [Real.norm_eq_abs] using hC η

/-- Monotonicity of cylinder support under finite-set inclusion $I \subseteq J$. -/
theorem HasCylinderSupport.mono {I J : Finset Λ} (hIJ : I ⊆ J) {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    HasCylinderSupport J f :=
  fun _ _ h ↦ hf fun x hx ↦ h x (hIJ hx)

/-- Every constant real-valued observable has cylinder support in any finite subset `I`. -/
theorem hasCylinderSupport_const (I : Finset Λ) (c : ℝ) :
    HasCylinderSupport I (fun _ ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Cylinder support in `I` is closed under pointwise addition of observables. -/
theorem HasCylinderSupport.add {I : Finset Λ} {f g : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (hg : HasCylinderSupport I g) :
    HasCylinderSupport I (fun η ↦ f η + g η) := by
  intro η₁ η₂ h; dsimp only; rw [hf h, hg h]

/-- Cylinder support in `I` is closed under negation of observables. -/
theorem HasCylinderSupport.neg {I : Finset Λ} {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    HasCylinderSupport I (fun η ↦ -f η) := by
  intro η₁ η₂ h; dsimp only; rw [hf h]

/-- Cylinder support in `I` is closed under pointwise subtraction of observables. -/
theorem HasCylinderSupport.sub {I : Finset Λ} {f g : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (hg : HasCylinderSupport I g) :
    HasCylinderSupport I (fun η ↦ f η - g η) := by
  intro η₁ η₂ h; dsimp only; rw [hf h, hg h]

/-- Cylinder support in `I` is closed under pointwise multiplication of observables. -/
theorem HasCylinderSupport.mul {I : Finset Λ} {f g : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) (hg : HasCylinderSupport I g) :
    HasCylinderSupport I (fun η ↦ f η * g η) := by
  intro η₁ η₂ h; dsimp only; rw [hf h, hg h]

/-- Cylinder support in `I` is closed under real scalar multiplication of observables. -/
theorem HasCylinderSupport.smul {I : Finset Λ} (c : ℝ) {f : (Λ → Bool) → ℝ}
    (hf : HasCylinderSupport I f) :
    HasCylinderSupport I (fun η ↦ c * f η) := by
  intro η₁ η₂ h; dsimp only; rw [hf h]

/-- Spatial translation of an observable supported in `I` has cylinder support in the right
translate `I.map (addRightEmbedding g) = {z + g | z ∈ I}` on any additive group `G`. -/
theorem HasCylinderSupport.comp_shiftConfig {G : Type*} [AddGroup G] {I : Finset G}
    {f : (G → Bool) → ℝ} (hf : HasCylinderSupport I f) (g : G) :
    HasCylinderSupport (I.map (addRightEmbedding g)) (fun η ↦ f (shiftConfig g η)) := by
  intro η₁ η₂ h
  exact hf fun z hz ↦ h (z + g) (Finset.mem_map_of_mem (addRightEmbedding g) hz)

/-- The single-site spin observable $\eta \mapsto \sigma(\eta_x)$ has cylinder support in `{x}`. -/
theorem hasCylinderSupport_singleton_spinVal (x : Λ) :
    HasCylinderSupport {x} (fun η : Λ → Bool ↦ spinVal (η x)) := by
  intro η₁ η₂ h; dsimp only; rw [h x (Finset.mem_singleton_self x)]

/-- Negative witness: the single-site spin observable $\eta \mapsto \sigma(\eta_x)$ does not have
cylinder support in the empty set `∅`. -/
theorem not_hasCylinderSupport_empty_spinVal (x : Λ) :
    ¬ HasCylinderSupport (∅ : Finset Λ) (fun η : Λ → Bool ↦ spinVal (η x)) := by
  intro h
  have heq := h (η₁ := fun _ ↦ true) (η₂ := fun _ ↦ false) (by simp)
  norm_num at heq

/-- Non-vacuity and non-tautology witness on any nontrivial site type: the single-site spin
observable is supported on `{x}` but not on `∅`. -/
theorem exists_nontrivial_hasCylinderSupport [Nontrivial Λ] :
    ∃ (I : Finset Λ) (f : (Λ → Bool) → ℝ),
      HasCylinderSupport I f ∧ ¬ HasCylinderSupport ∅ f := by
  obtain ⟨x, _⟩ := exists_pair_ne Λ
  exact ⟨{x}, fun η ↦ spinVal (η x),
    hasCylinderSupport_singleton_spinVal x, not_hasCylinderSupport_empty_spinVal x⟩

end BlockAndCylinderSupport

/-! ### Coordinate swaps and symmetric bond-swap difference operators -/

section BondSwap

variable {Λ : Type*}

/-- Coordinate swap $\eta^{x, y}$ exchanging coordinates $x$ and $y$ of $\eta : \Lambda \to
\mathrm{Bool}$. -/
noncomputable def swapCoord (x y : Λ) (η : Λ → Bool) : Λ → Bool :=
  η ∘ @Equiv.swap Λ (Classical.decEq Λ) x y

/-- Definitional expansion of `swapCoord`. -/
theorem swapCoord_def (x y : Λ) (η : Λ → Bool) :
    swapCoord x y η = η ∘ @Equiv.swap Λ (Classical.decEq Λ) x y := rfl

/-- Evaluating `swapCoord x y η` at `x` yields `η y`. -/
@[simp, grind =]
theorem swapCoord_left (x y : Λ) (η : Λ → Bool) : swapCoord x y η x = η y := by
  classical simp [swapCoord_def]

/-- Evaluating `swapCoord x y η` at `y` yields `η x`. -/
@[simp, grind =]
theorem swapCoord_right (x y : Λ) (η : Λ → Bool) : swapCoord x y η y = η x := by
  classical simp [swapCoord_def]

/-- Swapping coordinates `x` and `y` leaves every coordinate $z \notin \{x, y\}$ unchanged. -/
@[grind =]
theorem swapCoord_of_ne {x y z : Λ} (η : Λ → Bool) (hzx : z ≠ x) (hzy : z ≠ y) :
    swapCoord x y η z = η z := by
  classical simp [swapCoord_def, Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- Swapping a site `x` with itself is the identity on `Λ → Bool`. -/
@[simp, grind =]
theorem swapCoord_self (x : Λ) (η : Λ → Bool) : swapCoord x x η = η := by
  classical ext z; simp [swapCoord_def]

/-- Coordinate swap is symmetric in the two sites `x` and `y`. -/
theorem swapCoord_comm (x y : Λ) (η : Λ → Bool) : swapCoord x y η = swapCoord y x η := by
  classical ext z; simp [swapCoord_def, Equiv.swap_comm]

/-- Coordinate swap is an involution on `Λ → Bool`. -/
@[simp, grind =]
theorem swapCoord_swapCoord (x y : Λ) (η : Λ → Bool) :
    swapCoord x y (swapCoord x y η) = η := by
  classical ext z; simp [swapCoord_def]

/-- Coordinate swap commutes with global spin flip `flipConfig`. -/
@[simp, grind =]
theorem swapCoord_flipConfig (x y : Λ) (η : Λ → Bool) :
    swapCoord x y (flipConfig η) = flipConfig (swapCoord x y η) := rfl

/-- Translation equivariance of coordinate swaps on an additive group:
$(\tau_g \eta)^{x, y} = \tau_g(\eta^{x + g, y + g})$. -/
theorem swapCoord_shiftConfig {G : Type*} [AddGroup G] (g x y : G) (η : G → Bool) :
    swapCoord x y (shiftConfig g η) = shiftConfig g (swapCoord (x + g) (y + g) η) := by
  ext z
  by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp
    · have hzx' : z + g ≠ x + g := fun h ↦ hzx (add_right_cancel h)
      have hzy' : z + g ≠ y + g := fun h ↦ hzy (add_right_cancel h)
      simp [swapCoord_of_ne _ hzx hzy, swapCoord_of_ne _ hzx' hzy']

/-- Restricting a swapped configuration to a finite block `I` containing `x` and `y` coincides with
swapping on `I`. -/
theorem restrict_swapCoord (I : Finset Λ) {x y : Λ} (hx : x ∈ I) (hy : y ∈ I) (η : Λ → Bool) :
    I.restrict (swapCoord x y η) = swapCoord ⟨x, hx⟩ ⟨y, hy⟩ (I.restrict η) := by
  ext ⟨z, hz⟩
  by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp
    · have hzx' : (⟨z, hz⟩ : I) ≠ ⟨x, hx⟩ := fun h ↦ hzx (congrArg Subtype.val h)
      have hzy' : (⟨z, hz⟩ : I) ≠ ⟨y, hy⟩ := fun h ↦ hzy (congrArg Subtype.val h)
      simp [swapCoord_of_ne _ hzx hzy, swapCoord_of_ne _ hzx' hzy']

/-- Coordinate swap is measurable with respect to the product $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_swapCoord (x y : Λ) : Measurable (swapCoord x y) := by
  classical
  refine Measurable.of_eval fun z ↦ ?_
  simpa only [swapCoord_def, Function.comp_apply] using measurable_pi_apply (Equiv.swap x y z)

/-- Coordinate swap packaged as a measurable involution of `Λ → Bool`. -/
noncomputable def swapCoordEquiv (x y : Λ) : (Λ → Bool) ≃ᵐ (Λ → Bool) where
  toFun := swapCoord x y
  invFun := swapCoord x y
  left_inv := swapCoord_swapCoord x y
  right_inv := swapCoord_swapCoord x y
  measurable_toFun := measurable_swapCoord x y
  measurable_invFun := measurable_swapCoord x y

/-- Definitional evaluation of `swapCoordEquiv`. -/
@[simp, grind =]
theorem swapCoordEquiv_apply (x y : Λ) (η : Λ → Bool) :
    swapCoordEquiv x y η = swapCoord x y η := rfl

/-- `swapCoordEquiv x y` is its own inverse. -/
@[simp, grind =]
theorem swapCoordEquiv_symm (x y : Λ) : (swapCoordEquiv x y).symm = swapCoordEquiv x y := rfl

/-- Pointwise evaluation of `(swapCoordEquiv x y).symm`. -/
@[simp, grind =]
theorem swapCoordEquiv_symm_apply (x y : Λ) (η : Λ → Bool) :
    (swapCoordEquiv x y).symm η = swapCoord x y η := rfl

/-- Swapping a site `x` with itself is the identity measurable equivalence. -/
@[simp]
theorem swapCoordEquiv_self (x : Λ) : swapCoordEquiv x x = MeasurableEquiv.refl (Λ → Bool) := by
  ext η z; simp

/-- Composing `swapCoordEquiv x y` with itself yields the identity measurable equivalence. -/
@[simp]
theorem swapCoordEquiv_trans_self (x y : Λ) :
    (swapCoordEquiv x y).trans (swapCoordEquiv x y) = MeasurableEquiv.refl (Λ → Bool) := by
  ext η z; simp

/-- Coercion of `swapCoordEquiv x y` to a bare function equals `swapCoord x y`. -/
@[simp]
theorem coe_swapCoordEquiv (x y : Λ) :
    (swapCoordEquiv x y : (Λ → Bool) → (Λ → Bool)) = swapCoord x y := rfl

/-- Coordinate swap preserves the homogeneous Bernoulli product measure `bernoulliHomMeasure`. -/
theorem measurePreserving_swapCoord_bernoulliHomMeasure (x y : Λ) (p : unitInterval) :
    MeasurePreserving (swapCoord x y) (bernoulliHomMeasure Λ p) (bernoulliHomMeasure Λ p) := by
  classical
  have heq : swapCoord x y = MeasurableEquiv.piCongrLeft (fun _ : Λ ↦ Bool) (Equiv.swap x y) := by
    ext η z
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp [swapCoord_def]
  refine ⟨measurable_swapCoord x y, ?_⟩
  rw [heq, bernoulliHomMeasure_def]
  exact map_piCongrLeft_bernoulliProdMeasure (fun _ : Λ ↦ p) (Equiv.swap x y)

/-- Pushing `bernoulliHomMeasure Λ p` forward by `swapCoord x y` leaves it invariant. -/
@[simp]
theorem map_swapCoord_bernoulliHomMeasure (x y : Λ) (p : unitInterval) :
    (bernoulliHomMeasure Λ p).map (swapCoord x y) = bernoulliHomMeasure Λ p :=
  (measurePreserving_swapCoord_bernoulliHomMeasure x y p).map_eq

/-- Symmetric bond-swap difference operator
$(\mathfrak{S}_{x, y} f)(\eta) = f(\eta^{x, y}) - f(\eta)$ on observables
$f : (\Lambda \to \mathrm{Bool}) \to \mathbb{R}$. -/
noncomputable def bondSwapDiff (x y : Λ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) : ℝ :=
  f (swapCoord x y η) - f η

/-- Definitional expansion of `bondSwapDiff`. -/
@[simp, grind =]
theorem bondSwapDiff_apply (x y : Λ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y f η = f (swapCoord x y η) - f η := rfl

/-- At a repeated site $x = y$, the bond-swap difference operator vanishes identically. -/
@[grind =]
theorem bondSwapDiff_self (x : Λ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x x f η = 0 := by simp

/-- Function-level vanishing of `bondSwapDiff` at a repeated site $x = y$. -/
@[simp]
theorem bondSwapDiff_self_eq_zero (x : Λ) (f : (Λ → Bool) → ℝ) :
    bondSwapDiff x x f = 0 := by ext η; simp

/-- Symmetry $\mathfrak{S}_{x, y} f = \mathfrak{S}_{y, x} f$ of the bond-swap difference operator
in the two sites `x` and `y`. -/
theorem bondSwapDiff_comm (x y : Λ) (f : (Λ → Bool) → ℝ) :
    bondSwapDiff x y f = bondSwapDiff y x f := by ext η; simp [swapCoord_comm]

/-- Pointwise symmetry of `bondSwapDiff` in the two sites `x` and `y`. -/
theorem bondSwapDiff_comm_apply (x y : Λ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y f η = bondSwapDiff y x f η :=
  congrFun (bondSwapDiff_comm x y f) η

/-- The bond-swap difference operator vanishes on constant observables. -/
theorem bondSwapDiff_const (x y : Λ) (c : ℝ) (η : Λ → Bool) :
    bondSwapDiff x y (fun _ ↦ c) η = 0 := sub_self c

/-- Function-level vanishing of `bondSwapDiff` on constant observables. -/
theorem bondSwapDiff_const_eq_zero (x y : Λ) (c : ℝ) :
    bondSwapDiff x y (fun _ ↦ c) = 0 := by ext η; exact sub_self c

/-- Additivity $\mathfrak{S}_{x, y}(f + g) = \mathfrak{S}_{x, y} f + \mathfrak{S}_{x, y} g$ of the
bond-swap difference operator. -/
theorem bondSwapDiff_add (x y : Λ) (f g : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y (fun ω ↦ f ω + g ω) η = bondSwapDiff x y f η + bondSwapDiff x y g η := by
  simp only [bondSwapDiff_apply]; ring

/-- Negation equivariance $\mathfrak{S}_{x, y}(-f) = -\mathfrak{S}_{x, y} f$ of the bond-swap
difference operator. -/
theorem bondSwapDiff_neg (x y : Λ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y (fun ω ↦ -f ω) η = -bondSwapDiff x y f η := by
  simp only [bondSwapDiff_apply]; ring

/-- Subtractivity $\mathfrak{S}_{x, y}(f - g) = \mathfrak{S}_{x, y} f - \mathfrak{S}_{x, y} g$ of
the bond-swap difference operator. -/
theorem bondSwapDiff_sub (x y : Λ) (f g : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y (fun ω ↦ f ω - g ω) η = bondSwapDiff x y f η - bondSwapDiff x y g η := by
  simp only [bondSwapDiff_apply]; ring

/-- Scalar homogeneity $\mathfrak{S}_{x, y}(c f) = c\,\mathfrak{S}_{x, y} f$ of the bond-swap
difference operator. -/
theorem bondSwapDiff_smul (x y : Λ) (c : ℝ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y (fun ω ↦ c * f ω) η = c * bondSwapDiff x y f η := by
  simp only [bondSwapDiff_apply]; ring

/-- Antisymmetry of `bondSwapDiff` under coordinate swap:
$(\mathfrak{S}_{x, y} f)(\eta^{x, y}) = -(\mathfrak{S}_{x, y} f)(\eta)$. -/
@[grind =]
theorem bondSwapDiff_swapCoord (x y : Λ) (f : (Λ → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y f (swapCoord x y η) = -bondSwapDiff x y f η := by simp

/-- Right-action identity $\tau_g(\eta^{x, y}) = (\tau_g \eta)^{x - g, y - g}$ for coordinate
swaps under spatial translation on an additive group. -/
theorem shiftConfig_swapCoord {G : Type*} [AddGroup G] (g x y : G) (η : G → Bool) :
    shiftConfig g (swapCoord x y η) = swapCoord (x - g) (y - g) (shiftConfig g η) := by
  simpa only [sub_add_cancel] using (swapCoord_shiftConfig g (x - g) (y - g) η).symm

/-- Translation equivariance of `bondSwapDiff` on an additive group:
$\mathfrak{S}_{x, y}(f \circ \tau_g)(\eta) = (\mathfrak{S}_{x - g, y - g} f)(\tau_g \eta)$. -/
theorem bondSwapDiff_comp_shiftConfig {G : Type*} [AddGroup G] (g x y : G)
    (f : (G → Bool) → ℝ) (η : G → Bool) :
    bondSwapDiff x y (fun ω ↦ f (shiftConfig g ω)) η =
      bondSwapDiff (x - g) (y - g) f (shiftConfig g η) := by
  rw [bondSwapDiff_apply, bondSwapDiff_apply, shiftConfig_swapCoord]

/-- Sign-separation witness for translation equivariance of `bondSwapDiff`: on `ℤ`,
`bondSwapDiff 0 1 (f ∘ shiftConfig 1) η` does not equal
`bondSwapDiff (0 + 1) (1 + 1) f (shiftConfig 1 η)`. -/
theorem not_forall_bondSwapDiff_comp_shiftConfig_add :
    ¬ ∀ (g x y : ℤ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool),
        bondSwapDiff x y (fun ω ↦ f (shiftConfig g ω)) η =
          bondSwapDiff (x + g) (y + g) f (shiftConfig g η) := by
  intro hall
  let f : (ℤ → Bool) → ℝ := fun ω ↦ spinVal (ω 0)
  let η : ℤ → Bool := setCoord (fun _ ↦ false) 1 true
  have h := hall 1 0 1 f η
  have h01 : (0 : ℤ) ≠ 1 := by decide
  have h02 : (0 : ℤ) ≠ 2 := by decide
  have hlhs : bondSwapDiff 0 1 (fun ω ↦ f (shiftConfig 1 ω)) η = -2 := by
    norm_num [f, η, setCoord_of_ne _ true h01]
  have hrhs : bondSwapDiff (0 + 1) (1 + 1) f (shiftConfig 1 η) = 0 := by
    norm_num [f, swapCoord_of_ne _ h01 h02]
  linarith

/-- Intertwining of `bondSwapDiff` with finite-block restriction `I.restrict` for $x, y \in I$. -/
theorem bondSwapDiff_comp_restrict (I : Finset Λ) {x y : Λ} (hx : x ∈ I) (hy : y ∈ I)
    (g : (I → Bool) → ℝ) (η : Λ → Bool) :
    bondSwapDiff x y (g ∘ I.restrict) η =
      bondSwapDiff ⟨x, hx⟩ ⟨y, hy⟩ g (I.restrict η) := by
  simp [Function.comp_apply, restrict_swapCoord I hx hy]

/-- Non-vanishing witness: for distinct sites $x \neq y$, the bond-swap difference of the
single-site spin observable $\eta \mapsto \sigma(\eta_x)$ is nonzero. -/
theorem bondSwapDiff_spinVal_ne_zero {x y : Λ} (hxy : x ≠ y) :
    bondSwapDiff x y (fun η : Λ → Bool ↦ spinVal (η x)) ≠ 0 := by
  intro h
  have hval := congrFun h (setCoord (fun _ ↦ false) y true)
  simp [setCoord_of_ne _ true hxy] at hval

/-- Nontrivial positive and negative witness for `bondSwapDiff` on any nontrivial site type `Λ`:
there exist distinct sites $x \neq y$ such that $\mathfrak{S}_{x, y}$ is nonzero on the single-site
spin observable $\eta \mapsto \sigma(\eta_x)$ while vanishing on constants. -/
theorem exists_bondSwapDiff_spinVal_ne_zero [Nontrivial Λ] :
    ∃ x y : Λ, x ≠ y ∧ bondSwapDiff x y (fun η : Λ → Bool ↦ spinVal (η x)) ≠ 0 ∧
      bondSwapDiff x y (fun _ : Λ → Bool ↦ (1 : ℝ)) = 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Λ
  exact ⟨x, y, hxy, bondSwapDiff_spinVal_ne_zero hxy, bondSwapDiff_const_eq_zero x y 1⟩

end BondSwap

end ProbabilityTheory
