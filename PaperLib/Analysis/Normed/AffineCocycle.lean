module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Normed.Affine.Isometry.SemidirectProduct

/-!
# Isometric Affine Actions, Linear-Isometric Cocycles, and Filter-Polymorphic Properness

Isometric affine actions `α : G →* (E ≃ᵃⁱ[𝕜] E)` of a monoid or group `G` on a seminormed
`𝕜`-vector space `E`, built on `E ≃ᵃⁱ[𝕜] E` and `AffineIsometryEquiv.semidirectProductMulEquiv`.
Every action decomposes into its linear isometric representation `linearPart α : G →* (E ≃ₗᵢ[𝕜] E)`
and translation $1$-cocycle `cocycle α : G → E` (`g ↦ α g 0`), giving the bijection
`affineIsometryActionEquiv` (whose cocycle equation coincides definitionally over `𝕜 = ℝ` with
`Group.IsLinearIsometricCocycle`). Coboundaries (`IsCoboundary`) characterize global fixed points
(`exists_fixedPoint_iff_isCoboundary`) and are uniformly bounded. Filter-polymorphic properness
`IsProperAffineActionOn α l` (specializing to `IsProperAffineAction` at `Filter.cofinite`, to
`Filter.cocompact G` on topological groups, and to `Filter.comap (dist (1 : G)) Filter.atTop` on
metric groups) satisfies basepoint independence, eventual disjointness of bounded translates,
fixed-point obstructions, and permanence under pullbacks, bounded perturbations, conjugation,
nonzero cocycle scaling, and $\ell^p$-direct products.

## Main declarations

* `AffineIsometryEquiv.linearPartHom`, `AffineIsometryEquiv.constVAddHom`,
  `AffineIsometryEquiv.linearPart`, `AffineIsometryEquiv.cocycle`,
  `AffineIsometryEquiv.apply_eq`, `AffineIsometryEquiv.cocycle_mul`,
  `AffineIsometryEquiv.cocycle_one`, `AffineIsometryEquiv.cocycle_inv`,
  `AffineIsometryEquiv.cocycle_inv_mul`, `AffineIsometryEquiv.norm_cocycle_inv`,
  `AffineIsometryEquiv.norm_cocycle_mul_le`, `AffineIsometryEquiv.ofLinearCocycle`,
  `AffineIsometryEquiv.affineIsometryActionEquiv`
* `AffineIsometryEquiv.IsCoboundary`, `AffineIsometryEquiv.isCoboundary_iff_exists_apply_sub`,
  `AffineIsometryEquiv.IsCoboundary.isBounded_range`,
  `AffineIsometryEquiv.fixedPoint_iff_cocycle_eq`,
  `AffineIsometryEquiv.exists_fixedPoint_iff_isCoboundary`
* `AffineIsometryEquiv.IsProperAffineActionOn`, `AffineIsometryEquiv.IsProperAffineAction`,
  `AffineIsometryEquiv.isProperAffineActionOn_tfae`,
  `AffineIsometryEquiv.isProperAffineActionOn_iff_forall_basepoint`,
  `AffineIsometryEquiv.isProperAffineActionOn_iff_forall_disjoint_isBounded`,
  `AffineIsometryEquiv.isProperAffineActionOn_cofinite_iff`,
  `AffineIsometryEquiv.isProperAffineActionOn_cocompact_iff`,
  `AffineIsometryEquiv.IsProperAffineActionOn.isCompact_sublevel`,
  `AffineIsometryEquiv.IsProperAffineActionOn.isCompact_closure_sublevel`,
  `AffineIsometryEquiv.isProperAffineActionOn_comap_dist_iff`
* `AffineIsometryEquiv.IsProperAffineActionOn.comp_hom`,
  `AffineIsometryEquiv.IsProperAffineAction.comp_injective`,
  `AffineIsometryEquiv.isProperAffineActionOn_iff_of_bounded_cocycle_sub`,
  `AffineIsometryEquiv.conjAction`, `AffineIsometryEquiv.isProperAffineActionOn_conj_iff`,
  `AffineIsometryEquiv.not_exists_fixedPoint_of_isProperAffineActionOn`,
  `AffineIsometryEquiv.finite_subgroup_of_fixedPoint_of_isProperAffineAction`,
  `AffineIsometryEquiv.scaleCocycle`,
  `AffineIsometryEquiv.isProperAffineActionOn_scaleCocycle_iff`,
  `AffineIsometryEquiv.prodLp`, `AffineIsometryEquiv.prodLpAction`,
  `AffineIsometryEquiv.prodGroupLpAction`,
  `AffineIsometryEquiv.IsProperAffineAction.prodGroupLp`,
  `AffineIsometryEquiv.IsProperAffineActionOn.prodGroupLp_cocompact`
* `AffineIsometryEquiv.intTranslationAction`, `AffineIsometryEquiv.intReflectionAction`,
  `AffineIsometryEquiv.isProperAffineAction_intTranslationAction`,
  `AffineIsometryEquiv.not_exists_fixedPoint_intTranslationAction`,
  `AffineIsometryEquiv.not_isProperAffineAction_one_int`,
  `AffineIsometryEquiv.exists_fixedPoint_intReflectionAction`,
  `AffineIsometryEquiv.isCoboundary_intReflectionAction`,
  `AffineIsometryEquiv.not_isProperAffineAction_intReflectionAction`
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace AffineIsometryEquiv

/-! ### Linear Part, Translation Cocycle, and Semidirect Product Correspondence -/

section LinearPartAndCocycle

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The canonical quotient homomorphism `(E ≃ᵃⁱ[𝕜] E) →* (E ≃ₗᵢ[𝕜] E)` extracting the linear
part of an affine isometry equivalence via the semidirect product decomposition. -/
def linearPartHom : (E ≃ᵃⁱ[𝕜] E) →* (E ≃ₗᵢ[𝕜] E) :=
  SemidirectProduct.rightHom.comp semidirectProductMulEquiv.toMonoidHom

theorem linearPartHom_def : (linearPartHom : (E ≃ᵃⁱ[𝕜] E) →* (E ≃ₗᵢ[𝕜] E)) =
    SemidirectProduct.rightHom.comp semidirectProductMulEquiv.toMonoidHom := by rfl

@[simp, grind =] theorem linearPartHom_apply (f : E ≃ᵃⁱ[𝕜] E) :
    linearPartHom f = f.linearIsometryEquiv := by
  rw [linearPartHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    SemidirectProduct.rightHom_eq_right, semidirectProductMulEquiv_right]

theorem linearPartHom_constVAdd (v : E) : linearPartHom (constVAdd 𝕜 E v) = 1 := by
  rw [linearPartHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    semidirectProductMulEquiv_constVAdd, SemidirectProduct.rightHom_inl]

theorem linearPartHom_toAffineIsometryEquiv (L : E ≃ₗᵢ[𝕜] E) :
    linearPartHom L.toAffineIsometryEquiv = L := by
  rw [linearPartHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    semidirectProductMulEquiv_toAffineIsometryEquiv, SemidirectProduct.rightHom_inr]

/-- Translation homomorphism `Multiplicative E →* (E ≃ᵃⁱ[𝕜] E)` (`ofAdd v ↦ constVAdd 𝕜 E v`). -/
def constVAddHom : Multiplicative E →* (E ≃ᵃⁱ[𝕜] E) :=
  semidirectProductMulEquiv.symm.toMonoidHom.comp SemidirectProduct.inl

theorem constVAddHom_def : (constVAddHom : Multiplicative E →* (E ≃ᵃⁱ[𝕜] E)) =
    semidirectProductMulEquiv.symm.toMonoidHom.comp SemidirectProduct.inl := by rfl

@[simp, grind =] theorem constVAddHom_apply (v : Multiplicative E) :
    constVAddHom (𝕜 := 𝕜) v = constVAdd 𝕜 E v.toAdd := by
  rw [constVAddHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hv : SemidirectProduct.inl v = semidirectProductMulEquiv (constVAdd 𝕜 E v.toAdd) := by
    rw [semidirectProductMulEquiv_constVAdd, ofAdd_toAdd]
  rw [hv, semidirectProductMulEquiv.symm_apply_apply]

section MonoidAction
variable {G H : Type*} [Monoid G] [Monoid H]

/-- Linear isometric representation `G →* (E ≃ₗᵢ[𝕜] E)` underlying `α : G →* (E ≃ᵃⁱ[𝕜] E)`. -/
def linearPart (α : G →* (E ≃ᵃⁱ[𝕜] E)) : G →* (E ≃ₗᵢ[𝕜] E) := linearPartHom.comp α

theorem linearPart_def (α : G →* (E ≃ᵃⁱ[𝕜] E)) : linearPart α = linearPartHom.comp α := by rfl

@[simp, grind =] theorem linearPart_apply (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) :
    linearPart α g = (α g).linearIsometryEquiv := by
  rw [linearPart_def, MonoidHom.comp_apply, linearPartHom_apply]

@[simp] theorem linearPart_comp (α : G →* (E ≃ᵃⁱ[𝕜] E)) (f : H →* G) :
    linearPart (α.comp f) = (linearPart α).comp f := by ext g v; simp [linearPart_apply]

/-- Translation $1$-cocycle `g ↦ α g 0` associated with `α : G →* (E ≃ᵃⁱ[𝕜] E)`. -/
def cocycle (α : G →* (E ≃ᵃⁱ[𝕜] E)) : G → E := fun g ↦ α g 0

theorem cocycle_def (α : G →* (E ≃ᵃⁱ[𝕜] E)) : cocycle α = fun g ↦ α g 0 := by rfl

@[simp, grind =] theorem cocycle_apply (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) :
    cocycle α g = α g 0 := by rfl

@[simp] theorem cocycle_comp (α : G →* (E ≃ᵃⁱ[𝕜] E)) (f : H →* G) :
    cocycle (α.comp f) = cocycle α ∘ f := by rfl

/-- Affine evaluation formula `α g v = linearPart α g v + cocycle α g`. -/
theorem apply_eq (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) (v : E) :
    α g v = linearPart α g v + cocycle α g := by
  simpa [vadd_eq_add, linearPart_apply, cocycle_apply] using (α g).map_vadd (0 : E) v

/-- Cocycle identity `cocycle α (g * h) = linearPart α g (cocycle α h) + cocycle α g`. -/
theorem cocycle_mul (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g h : G) :
    cocycle α (g * h) = linearPart α g (cocycle α h) + cocycle α g := by
  rw [cocycle_apply, map_mul, coe_mul, Function.comp_apply, apply_eq, cocycle_apply, cocycle_apply]

/-- Every translation cocycle vanishes at the identity element `1 : G`. -/
theorem cocycle_one (α : G →* (E ≃ᵃⁱ[𝕜] E)) : cocycle α 1 = 0 := by
  rw [cocycle_apply, map_one, coe_one, id_eq]

/-- Subadditivity of the cocycle norm: `‖cocycle α (g * h)‖ ≤ ‖cocycle α g‖ + ‖cocycle α h‖`. -/
theorem norm_cocycle_mul_le (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g h : G) :
    ‖cocycle α (g * h)‖ ≤ ‖cocycle α g‖ + ‖cocycle α h‖ := by
  rw [cocycle_mul]
  calc ‖linearPart α g (cocycle α h) + cocycle α g‖
      ≤ ‖linearPart α g (cocycle α h)‖ + ‖cocycle α g‖ := norm_add_le _ _
    _ = ‖cocycle α h‖ + ‖cocycle α g‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖cocycle α g‖ + ‖cocycle α h‖ := add_comm _ _

/-- Exact displacement norm `‖α g v - cocycle α g‖ = ‖v‖`. -/
theorem norm_apply_sub_cocycle (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) (v : E) :
    ‖α g v - cocycle α g‖ = ‖v‖ := by
  rw [apply_eq, add_sub_cancel_right, LinearIsometryEquiv.norm_map]

/-- Two isometric affine actions with equal linear parts and equal translation cocycles coincide. -/
theorem action_ext {α β : G →* (E ≃ᵃⁱ[𝕜] E)} (hlin : linearPart α = linearPart β)
    (hcoc : cocycle α = cocycle β) : α = β := by ext g v; rw [apply_eq, apply_eq, hlin, hcoc]

/-- Reconstruct an isometric affine action `G →* (E ≃ᵃⁱ[𝕜] E)` from `π : G →* (E ≃ₗᵢ[𝕜] E)` and
a $1$-cocycle `b : G → E` obeying `b (g * h) = π g (b h) + b g`. -/
def ofLinearCocycle (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E)
    (hb : ∀ g h : G, b (g * h) = π g (b h) + b g) : G →* (E ≃ᵃⁱ[𝕜] E) :=
  semidirectProductMulEquiv.symm.toMonoidHom.comp
    { toFun g := ⟨Multiplicative.ofAdd (b g), π g⟩
      map_one' := by
        have h1 : b 1 = 0 := by
          have h := hb 1 1
          rw [mul_one, map_one, LinearIsometryEquiv.coe_one, id_eq] at h; exact left_eq_add.mp h
        apply SemidirectProduct.ext <;> simp [h1]
      map_mul' g h := by
        apply SemidirectProduct.ext
        · exact Multiplicative.toAdd.injective (by simp [hb g h, add_comm])
        · simp }

theorem ofLinearCocycle_def (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E)
    (hb : ∀ g h : G, b (g * h) = π g (b h) + b g) (g : G) :
    ofLinearCocycle π b hb g =
      semidirectProductMulEquiv.symm ⟨Multiplicative.ofAdd (b g), π g⟩ := by rfl

@[simp, grind =] theorem ofLinearCocycle_apply (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E)
    (hb : ∀ g h : G, b (g * h) = π g (b h) + b g) (g : G) (v : E) :
    ofLinearCocycle π b hb g v = π g v + b g := by
  rw [ofLinearCocycle_def, semidirectProductMulEquiv_symm_apply, toAdd_ofAdd, add_comm]

@[simp, grind =] theorem linearPart_ofLinearCocycle (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E)
    (hb : ∀ g h : G, b (g * h) = π g (b h) + b g) : linearPart (ofLinearCocycle π b hb) = π := by
  ext g v
  rw [linearPart_def, MonoidHom.comp_apply, linearPartHom_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, ofLinearCocycle_def, semidirectProductMulEquiv.apply_symm_apply]; rfl

@[simp, grind =] theorem cocycle_ofLinearCocycle (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E)
    (hb : ∀ g h : G, b (g * h) = π g (b h) + b g) : cocycle (ofLinearCocycle π b hb) = b := by
  funext g; simp [cocycle_apply, ofLinearCocycle_apply]

@[simp] theorem ofLinearCocycle_linearPart_cocycle (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    ofLinearCocycle (linearPart α) (cocycle α) (cocycle_mul α) = α :=
  action_ext (linearPart_ofLinearCocycle _ _ _) (cocycle_ofLinearCocycle _ _ _)

private lemma sigma_cocycle_ext {π₁ π₂ : G →* (E ≃ₗᵢ[𝕜] E)}
    {s₁ : {b : G → E // ∀ g h : G, b (g * h) = π₁ g (b h) + b g}}
    {s₂ : {b : G → E // ∀ g h : G, b (g * h) = π₂ g (b h) + b g}}
    (hπ : π₁ = π₂) (hb : s₁.val = s₂.val) :
    (⟨π₁, s₁⟩ : Σ π : G →* (E ≃ₗᵢ[𝕜] E),
        {b : G → E // ∀ g h : G, b (g * h) = π g (b h) + b g}) = ⟨π₂, s₂⟩ := by
  subst hπ; cases s₁; cases s₂; subst hb; rfl

/-- Canonical bijection between isometric affine actions `G →* (E ≃ᵃⁱ[𝕜] E)` and pairs consisting
of a linear isometric representation `π : G →* (E ≃ₗᵢ[𝕜] E)` and a $1$-cocycle `b : G → E`. -/
def affineIsometryActionEquiv :
    (G →* (E ≃ᵃⁱ[𝕜] E)) ≃
      Σ (π : G →* (E ≃ₗᵢ[𝕜] E)), {b : G → E // ∀ g h : G, b (g * h) = π g (b h) + b g} where
  toFun α := ⟨linearPart α, ⟨cocycle α, cocycle_mul α⟩⟩
  invFun p := ofLinearCocycle p.1 p.2.val p.2.property
  left_inv α := ofLinearCocycle_linearPart_cocycle α
  right_inv p := sigma_cocycle_ext (linearPart_ofLinearCocycle p.1 p.2.val p.2.property)
    (cocycle_ofLinearCocycle p.1 p.2.val p.2.property)

@[simp] theorem affineIsometryActionEquiv_apply_fst (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    (affineIsometryActionEquiv α).1 = linearPart α := by rfl

@[simp] theorem affineIsometryActionEquiv_apply_snd (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    (affineIsometryActionEquiv α).2.val = cocycle α := by rfl

@[simp] theorem affineIsometryActionEquiv_symm_apply
    (p : Σ (π : G →* (E ≃ₗᵢ[𝕜] E)), {b : G → E // ∀ g h : G, b (g * h) = π g (b h) + b g}) :
    affineIsometryActionEquiv.symm p = ofLinearCocycle p.1 p.2.val p.2.property := by rfl

end MonoidAction
section GroupAction
variable {G : Type*} [Group G]

/-- Inverse formula `cocycle α g⁻¹ = -(linearPart α g⁻¹ (cocycle α g))`. -/
theorem cocycle_inv (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) :
    cocycle α g⁻¹ = -(linearPart α g⁻¹ (cocycle α g)) := by
  have h := cocycle_mul α g⁻¹ g
  rw [inv_mul_cancel, cocycle_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Relative displacement `cocycle α (g⁻¹ * h) = linearPart α g⁻¹ (cocycle α h - cocycle α g)`. -/
theorem cocycle_inv_mul (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g h : G) :
    cocycle α (g⁻¹ * h) = linearPart α g⁻¹ (cocycle α h - cocycle α g) := by
  rw [cocycle_mul, cocycle_inv, map_sub, sub_eq_add_neg]

/-- Norm invariance under inversion: `‖cocycle α g⁻¹‖ = ‖cocycle α g‖`. -/
theorem norm_cocycle_inv (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) :
    ‖cocycle α g⁻¹‖ = ‖cocycle α g‖ := by
  rw [cocycle_inv, norm_neg, LinearIsometryEquiv.norm_map]

/-- Pairwise cocycle norm identity `‖cocycle α (g⁻¹ * h)‖ = ‖cocycle α g - cocycle α h‖`. -/
theorem norm_cocycle_inv_mul (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g h : G) :
    ‖cocycle α (g⁻¹ * h)‖ = ‖cocycle α g - cocycle α h‖ := by
  rw [cocycle_inv_mul, LinearIsometryEquiv.norm_map, norm_sub_rev]

end GroupAction

end LinearPartAndCocycle

/-! ### Coboundaries, Boundedness, and Global Fixed Points -/

section CoboundaryAndFixedPoint

variable {𝕜 E G H : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Monoid G] [Monoid H]

/-- A map `b : G → E` is a **$1$-coboundary** for `π : G →* (E ≃ₗᵢ[𝕜] E)` if there exists
`v : E` such that `b g = v - π g v` for all `g : G`. -/
def IsCoboundary (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E) : Prop :=
  ∃ v : E, ∀ g : G, b g = v - π g v

theorem isCoboundary_def (π : G →* (E ≃ₗᵢ[𝕜] E)) (b : G → E) :
    IsCoboundary π b = ∃ v : E, ∀ g : G, b g = v - π g v := by rfl

@[simp, grind =] theorem isCoboundary_iff {π : G →* (E ≃ₗᵢ[𝕜] E)} {b : G → E} :
    IsCoboundary π b ↔ ∃ v : E, ∀ g : G, b g = v - π g v := Iff.rfl

/-- Sign-reversed characterization of coboundaries: `b g = π g v - v`. -/
theorem isCoboundary_iff_exists_apply_sub {π : G →* (E ≃ₗᵢ[𝕜] E)} {b : G → E} :
    IsCoboundary π b ↔ ∃ v : E, ∀ g : G, b g = π g v - v := by
  constructor <;> rintro ⟨v, hv⟩ <;> exact ⟨-v, fun g ↦ by
    rw [hv g, map_neg, sub_neg_eq_add, neg_add_eq_sub]⟩

/-- Every coboundary `g ↦ v - π g v` is a $1$-cocycle for `π`. -/
theorem IsCoboundary.cocycle_mul {π : G →* (E ≃ₗᵢ[𝕜] E)} {b : G → E}
    (hb : IsCoboundary π b) (g h : G) : b (g * h) = π g (b h) + b g := by
  rcases hb with ⟨v, hv⟩
  rw [hv (g * h), hv h, hv g, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
  abel

/-- Norm bound `‖v - π g v‖ ≤ 2 * ‖v‖` for a coboundary term. -/
theorem norm_sub_apply_le (π : G →* (E ≃ₗᵢ[𝕜] E)) (v : E) (g : G) : ‖v - π g v‖ ≤ 2 * ‖v‖ := by
  calc ‖v - π g v‖ ≤ ‖v‖ + ‖π g v‖ := norm_sub_le _ _
    _ = ‖v‖ + ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = 2 * ‖v‖ := (two_mul _).symm

/-- Every coboundary is uniformly norm-bounded. -/
theorem IsCoboundary.exists_norm_le {π : G →* (E ≃ₗᵢ[𝕜] E)} {b : G → E}
    (hb : IsCoboundary π b) : ∃ C : ℝ, ∀ g : G, ‖b g‖ ≤ C := by
  rcases hb with ⟨v, hv⟩; exact ⟨2 * ‖v‖, fun g ↦ hv g ▸ norm_sub_apply_le π v g⟩

/-- Every coboundary has bounded range in `E`. -/
theorem IsCoboundary.isBounded_range {π : G →* (E ≃ₗᵢ[𝕜] E)} {b : G → E}
    (hb : IsCoboundary π b) : Bornology.IsBounded (Set.range b) := by
  rcases hb.exists_norm_le with ⟨C, hC⟩
  exact (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr
    ⟨C, by rintro _ ⟨g, rfl⟩; simpa using hC g⟩

/-- Pullback of a coboundary along a monoid homomorphism `f : H →* G`. -/
theorem IsCoboundary.comp_hom {π : G →* (E ≃ₗᵢ[𝕜] E)} {b : G → E}
    (hb : IsCoboundary π b) (f : H →* G) : IsCoboundary (π.comp f) (b ∘ f) := by
  rcases hb with ⟨v, hv⟩; exact ⟨v, fun h ↦ hv (f h)⟩

/-- A point `v : E` is a global fixed point of `α` iff `cocycle α g = v - linearPart α g v`. -/
theorem fixedPoint_iff_cocycle_eq (α : G →* (E ≃ᵃⁱ[𝕜] E)) (v : E) :
    (∀ g : G, α g v = v) ↔ ∀ g : G, cocycle α g = v - linearPart α g v :=
  forall_congr' fun g ↦ by rw [apply_eq, eq_sub_iff_add_eq']

/-- An isometric affine action has a global fixed point iff its cocycle is a coboundary. -/
theorem exists_fixedPoint_iff_isCoboundary (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    (∃ v : E, ∀ g : G, α g v = v) ↔ IsCoboundary (linearPart α) (cocycle α) := by
  rw [isCoboundary_iff]; exact exists_congr (fixedPoint_iff_cocycle_eq α)

/-- If an isometric affine action admits a global fixed point, its cocycle has bounded range. -/
theorem isBounded_range_cocycle_of_fixedPoint (α : G →* (E ≃ᵃⁱ[𝕜] E)) {v : E}
    (hv : ∀ g : G, α g v = v) : Bornology.IsBounded (Set.range (cocycle α)) :=
  ((exists_fixedPoint_iff_isCoboundary α).mp ⟨v, hv⟩).isBounded_range

/-- Conjugating an affine action by translation `constVAdd 𝕜 E (-v)` shifts the cocycle by the
coboundary `linearPart α g v - v`. -/
theorem cocycle_conj_constVAdd (α : G →* (E ≃ᵃⁱ[𝕜] E)) (v : E) (g : G) :
    (constVAdd 𝕜 E (-v) * α g * constVAdd 𝕜 E v) 0 = cocycle α g + linearPart α g v - v := by
  simp only [coe_mul, Function.comp_apply, coe_constVAdd, vadd_eq_add, add_zero]
  rw [apply_eq]; abel

end CoboundaryAndFixedPoint

/-! ### Filter-Polymorphic Metric Properness and Equivalences -/

section Properness

variable {𝕜 E G : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Monoid G]

/-- An isometric affine action `α : G →* (E ≃ᵃⁱ[𝕜] E)` is **metrically proper along a filter**
`l : Filter G` if `‖α g 0‖ → ∞` along `l`. -/
def IsProperAffineActionOn (α : G →* (E ≃ᵃⁱ[𝕜] E)) (l : Filter G) : Prop :=
  Tendsto (fun g ↦ ‖α g 0‖) l atTop

theorem isProperAffineActionOn_def (α : G →* (E ≃ᵃⁱ[𝕜] E)) (l : Filter G) :
    IsProperAffineActionOn α l = Tendsto (fun g ↦ ‖α g 0‖) l atTop := by rfl

@[simp, grind =] theorem isProperAffineActionOn_iff {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G} :
    IsProperAffineActionOn α l ↔ Tendsto (fun g ↦ ‖α g 0‖) l atTop := Iff.rfl

/-- An isometric affine action `α : G →* (E ≃ᵃⁱ[𝕜] E)` is **metrically proper** (for discrete `G`)
if it is proper along `Filter.cofinite`. -/
def IsProperAffineAction (α : G →* (E ≃ᵃⁱ[𝕜] E)) : Prop := IsProperAffineActionOn α cofinite

theorem isProperAffineAction_def (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    IsProperAffineAction α = IsProperAffineActionOn α cofinite := by rfl

@[simp, grind =] theorem isProperAffineAction_iff {α : G →* (E ≃ᵃⁱ[𝕜] E)} :
    IsProperAffineAction α ↔ IsProperAffineActionOn α cofinite := Iff.rfl

/-- Filter-polymorphic properness phrased in terms of `cocycle α`. -/
theorem isProperAffineActionOn_iff_tendsto_cocycle {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G} :
    IsProperAffineActionOn α l ↔ Tendsto (fun g ↦ ‖cocycle α g‖) l atTop := Iff.rfl

/-- **Basepoint Independence and Disjoint-Translates Equivalence**: six equivalent
characterizations of metric properness along any filter `l : Filter G`. -/
theorem isProperAffineActionOn_tfae (α : G →* (E ≃ᵃⁱ[𝕜] E)) (l : Filter G) :
    List.TFAE [
      IsProperAffineActionOn α l,
      ∀ v : E, Tendsto (fun g ↦ ‖α g v‖) l atTop,
      ∀ v : E, Tendsto (fun g ↦ ‖α g v - v‖) l atTop,
      ∀ v : E, Tendsto (fun g ↦ dist (α g v) v) l atTop,
      ∀ R : ℝ, ∀ᶠ g in l, R < ‖α g 0‖,
      ∀ B : Set E, Bornology.IsBounded B → ∀ᶠ g in l, Disjoint ((α g) '' B) B
    ] := by
  tfae_have 1 → 2 := fun h v ↦ tendsto_atTop.mpr fun R ↦ by
    filter_upwards [(tendsto_atTop.mp h) (R + ‖v‖)] with g hg
    have hdist : ‖α g 0 - α g v‖ = ‖v‖ := by
      rw [← dist_eq_norm, (α g).dist_map, dist_zero_left]
    linarith [norm_sub_norm_le (α g 0) (α g v)]
  tfae_have 2 → 3 := fun h v ↦ tendsto_atTop.mpr fun R ↦ by
    filter_upwards [(tendsto_atTop.mp (h v)) (R + ‖v‖)] with g hg
    linarith [norm_sub_norm_le (α g v) v]
  tfae_have 3 → 4 := fun h v ↦ by simpa only [dist_eq_norm] using h v
  tfae_have 4 → 1 := fun h ↦ by simpa only [isProperAffineActionOn_iff, dist_zero_right] using h 0
  tfae_have 1 → 5 := fun h R ↦ h.eventually (eventually_gt_atTop R)
  tfae_have 5 → 1 := fun h ↦ tendsto_atTop.mpr fun R ↦ by
    filter_upwards [h R] with g hg; exact le_of_lt hg
  tfae_have 5 → 6 := fun h B hB ↦ by
    rcases (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hB with ⟨C, hBC⟩
    filter_upwards [h (2 * C)] with g hg
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hxB, rfl⟩ hgxB
    have hx : ‖x‖ ≤ C := by simpa using hBC hxB
    have hgx : ‖α g x‖ ≤ C := by simpa using hBC hgxB
    have h0 : ‖α g 0‖ ≤ 2 * C := by
      calc ‖α g 0‖ = dist (α g 0) 0 := (dist_zero_right _).symm
        _ ≤ dist (α g 0) (α g x) + dist (α g x) 0 := dist_triangle _ _ _
        _ = ‖x‖ + ‖α g x‖ := by rw [(α g).dist_map, dist_zero_left, dist_zero_right]
        _ ≤ C + C := add_le_add hx hgx
        _ = 2 * C := (two_mul C).symm
    linarith
  tfae_have 6 → 5 := fun h R ↦ by
    let r : ℝ := max R 0
    have h0mem : (0 : E) ∈ Metric.closedBall (0 : E) r := by simp [r]
    filter_upwards [h (Metric.closedBall (0 : E) r) Metric.isBounded_closedBall] with g hg
    have hnotmem : α g 0 ∉ Metric.closedBall (0 : E) r := Set.disjoint_left.mp hg ⟨0, h0mem, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotmem
    exact lt_of_le_of_lt (le_max_left R 0) hnotmem
  tfae_finish

theorem isProperAffineActionOn_iff_forall_norm_apply {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G} :
    IsProperAffineActionOn α l ↔ ∀ v : E, Tendsto (fun g ↦ ‖α g v‖) l atTop :=
  (isProperAffineActionOn_tfae α l).out 1 2

theorem isProperAffineActionOn_iff_forall_basepoint {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G} :
    IsProperAffineActionOn α l ↔ ∀ v : E, Tendsto (fun g ↦ ‖α g v - v‖) l atTop :=
  (isProperAffineActionOn_tfae α l).out 1 3

theorem isProperAffineActionOn_iff_forall_dist {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G} :
    IsProperAffineActionOn α l ↔ ∀ v : E, Tendsto (fun g ↦ dist (α g v) v) l atTop :=
  (isProperAffineActionOn_tfae α l).out 1 4

theorem isProperAffineActionOn_iff_forall_gt {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G} :
    IsProperAffineActionOn α l ↔ ∀ R : ℝ, ∀ᶠ g in l, R < ‖α g 0‖ :=
  (isProperAffineActionOn_tfae α l).out 1 5

theorem isProperAffineActionOn_iff_forall_disjoint_isBounded {α : G →* (E ≃ᵃⁱ[𝕜] E)}
    {l : Filter G} :
    IsProperAffineActionOn α l ↔
      ∀ B : Set E, Bornology.IsBounded B → ∀ᶠ g in l, Disjoint ((α g) '' B) B :=
  (isProperAffineActionOn_tfae α l).out 1 6

/-- Two-set disjointness consequence: if `α` is proper along `l`, then any two bounded sets
`B₁, B₂ ⊆ E` satisfy `Disjoint ((α g) '' B₁) B₂` eventually along `l`. -/
theorem IsProperAffineActionOn.eventually_disjoint_of_isBounded {α : G →* (E ≃ᵃⁱ[𝕜] E)}
    {l : Filter G} (h : IsProperAffineActionOn α l) {B₁ B₂ : Set E}
    (hB₁ : Bornology.IsBounded B₁) (hB₂ : Bornology.IsBounded B₂) :
    ∀ᶠ g in l, Disjoint ((α g) '' B₁) B₂ := by
  filter_upwards [(isProperAffineActionOn_iff_forall_disjoint_isBounded.mp h) (B₁ ∪ B₂)
    (hB₁.union hB₂)] with g hg
  exact hg.mono (Set.image_mono Set.subset_union_left) Set.subset_union_right

/-- **Discrete Sublevel Criterion**: properness along `Filter.cofinite` holds iff every norm
sublevel `{g : G | ‖α g 0‖ ≤ R}` is finite. -/
theorem isProperAffineActionOn_cofinite_iff {α : G →* (E ≃ᵃⁱ[𝕜] E)} :
    IsProperAffineActionOn α cofinite ↔ ∀ R : ℝ, {g : G | ‖α g 0‖ ≤ R}.Finite := by
  rw [isProperAffineActionOn_iff_forall_gt]
  refine forall_congr' fun R ↦ ?_; rw [eventually_cofinite]; simp only [not_lt]

theorem isProperAffineAction_iff_finite_sublevel {α : G →* (E ≃ᵃⁱ[𝕜] E)} :
    IsProperAffineAction α ↔ ∀ R : ℝ, {g : G | ‖α g 0‖ ≤ R}.Finite :=
  isProperAffineActionOn_cofinite_iff

/-- **Cocompact Sublevel Criterion**: for any topological space `G`, properness along
`Filter.cocompact G` holds iff every sublevel `{g : G | ‖α g 0‖ ≤ R}` lies in a compact set. -/
theorem isProperAffineActionOn_cocompact_iff [TopologicalSpace G] {α : G →* (E ≃ᵃⁱ[𝕜] E)} :
    IsProperAffineActionOn α (cocompact G) ↔
      ∀ R : ℝ, ∃ K : Set G, IsCompact K ∧ ∀ g : G, ‖α g 0‖ ≤ R → g ∈ K := by
  rw [isProperAffineActionOn_iff_forall_gt]
  refine forall_congr' fun R ↦ ?_
  rw [Filter.Eventually, mem_cocompact]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ⟨fun hK g hg ↦ ?_, fun hK g hgK ↦ ?_⟩
  · by_contra hgK; exact not_lt_of_ge hg (hK hgK)
  · by_contra hle; exact hgK (hK g (not_lt.mp hle))

/-- For a continuous translation cocycle, cocompact properness makes every sublevel compact. -/
theorem IsProperAffineActionOn.isCompact_sublevel [TopologicalSpace G] {α : G →* (E ≃ᵃⁱ[𝕜] E)}
    (h : IsProperAffineActionOn α (cocompact G)) (hcont : Continuous (cocycle α)) (R : ℝ) :
    IsCompact {g : G | ‖α g 0‖ ≤ R} := by
  rcases (isProperAffineActionOn_cocompact_iff.mp h) R with ⟨K, hK, hsub⟩
  exact hK.of_isClosed_subset (isClosed_le hcont.norm continuous_const) hsub

/-- In a Hausdorff space `G`, cocompact properness makes every sublevel relatively compact. -/
theorem IsProperAffineActionOn.isCompact_closure_sublevel [TopologicalSpace G] [T2Space G]
    {α : G →* (E ≃ᵃⁱ[𝕜] E)} (h : IsProperAffineActionOn α (cocompact G)) (R : ℝ) :
    IsCompact (closure {g : G | ‖α g 0‖ ≤ R}) := by
  rcases (isProperAffineActionOn_cocompact_iff.mp h) R with ⟨K, hK, hsub⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- On a discrete topological monoid, cocompact properness coincides with discrete properness. -/
theorem isProperAffineActionOn_cocompact_iff_cofinite [TopologicalSpace G] [DiscreteTopology G]
    {α : G →* (E ≃ᵃⁱ[𝕜] E)} :
    IsProperAffineActionOn α (cocompact G) ↔ IsProperAffineAction α := by
  rw [cocompact_eq_cofinite, isProperAffineAction_iff]

/-- **Metric / Word-Metric Sublevel Criterion**: on a pseudometric monoid `G`, properness along
`Filter.comap (fun g ↦ dist (1 : G) g) Filter.atTop` holds iff every cocycle norm sublevel lies
in a bounded ball around `1 : G`. -/
theorem isProperAffineActionOn_comap_dist_iff [PseudoMetricSpace G] {α : G →* (E ≃ᵃⁱ[𝕜] E)} :
    IsProperAffineActionOn α (comap (fun g : G ↦ dist (1 : G) g) atTop) ↔
      ∀ R : ℝ, ∃ M : ℝ, ∀ g : G, ‖α g 0‖ ≤ R → dist (1 : G) g ≤ M := by
  rw [isProperAffineActionOn_iff_forall_gt]
  refine forall_congr' fun R ↦ ?_
  rw [eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨M, hM⟩; refine ⟨M, fun g hg ↦ ?_⟩
    by_contra hlt; exact not_lt_of_ge hg (hM _ (le_of_lt (not_le.mp hlt)) g rfl)
  · rintro ⟨M, hM⟩; refine ⟨M + 1, fun d hd g hgd ↦ ?_⟩
    by_contra hle; linarith [hM g (not_lt.mp hle)]

end Properness

/-! ### Permanence, Perturbation, Obstructions, Scaling, and $\ell^p$-Products -/

section Permanence

variable {𝕜 E F G H : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Monoid G] [Monoid H]

/-- Properness is monotone under passing to a smaller (finer) filter. -/
theorem IsProperAffineActionOn.mono_filter {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l₁ l₂ : Filter G}
    (h : IsProperAffineActionOn α l₂) (hle : l₁ ≤ l₂) : IsProperAffineActionOn α l₁ :=
  h.mono_left hle

/-- Properness pulls back along any monoid homomorphism `f : H →* G` tending from `lH` to `lG`. -/
theorem IsProperAffineActionOn.comp_hom {α : G →* (E ≃ᵃⁱ[𝕜] E)} {lH : Filter H} {lG : Filter G}
    (h : IsProperAffineActionOn α lG) {f : H →* G} (hf : Tendsto f lH lG) :
    IsProperAffineActionOn (α.comp f) lH := h.comp hf

/-- Discrete properness pulls back along any injective monoid homomorphism `f : H →* G`. -/
theorem IsProperAffineAction.comp_injective {α : G →* (E ≃ᵃⁱ[𝕜] E)}
    (h : IsProperAffineAction α) {f : H →* G} (hf : Function.Injective f) :
    IsProperAffineAction (α.comp f) := h.comp_hom hf.tendsto_cofinite

/-- Discrete properness restricts to any subgroup `K : Subgroup G'`. -/
theorem IsProperAffineAction.restrict_subgroup {G' : Type*} [Group G']
    {α : G' →* (E ≃ᵃⁱ[𝕜] E)} (h : IsProperAffineAction α) (K : Subgroup G') :
    IsProperAffineAction (α.comp K.subtype) := h.comp_injective K.subtype_injective

/-- Cocompact properness pulls back along any closed embedding homomorphism `f : H →* G`. -/
theorem IsProperAffineActionOn.comp_isClosedEmbedding [TopologicalSpace H] [TopologicalSpace G]
    {α : G →* (E ≃ᵃⁱ[𝕜] E)} (h : IsProperAffineActionOn α (cocompact G))
    {f : H →* G} (hf : Topology.IsClosedEmbedding f) :
    IsProperAffineActionOn (α.comp f) (cocompact H) := h.comp_hom hf.tendsto_cocompact

/-- **Bounded Perturbation Invariance**: if `α, β` have cocycles at uniformly bounded distance,
then `α` is proper along `l` iff `β` is proper along `l`. -/
theorem isProperAffineActionOn_iff_of_bounded_cocycle_sub {α β : G →* (E ≃ᵃⁱ[𝕜] E)}
    {l : Filter G} (hbd : ∃ C : ℝ, ∀ g : G, ‖cocycle β g - cocycle α g‖ ≤ C) :
    IsProperAffineActionOn α l ↔ IsProperAffineActionOn β l := by
  rcases hbd with ⟨C, hC⟩
  have hstep : ∀ (γ₁ γ₂ : G →* (E ≃ᵃⁱ[𝕜] E)),
      (∀ g : G, ‖cocycle γ₂ g - cocycle γ₁ g‖ ≤ C) →
      IsProperAffineActionOn γ₁ l → IsProperAffineActionOn γ₂ l := fun γ₁ γ₂ hdiff h1 ↦
    tendsto_atTop.mpr fun R ↦ by
      filter_upwards [(tendsto_atTop.mp h1) (R + C)] with g hg
      have hC' : ‖γ₁ g 0 - γ₂ g 0‖ ≤ C := by rw [norm_sub_rev]; exact hdiff g
      linarith [norm_sub_norm_le (γ₁ g 0) (γ₂ g 0)]
  exact ⟨hstep α β hC, hstep β α fun g ↦ by rw [norm_sub_rev]; exact hC g⟩

/-- Conjugating an isometric affine action by a fixed affine isometry `φ : E ≃ᵃⁱ[𝕜] E`. -/
def conjAction (φ : E ≃ᵃⁱ[𝕜] E) (α : G →* (E ≃ᵃⁱ[𝕜] E)) : G →* (E ≃ᵃⁱ[𝕜] E) :=
  (MulAut.conj φ).toMonoidHom.comp α

theorem conjAction_def (φ : E ≃ᵃⁱ[𝕜] E) (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    conjAction φ α = (MulAut.conj φ).toMonoidHom.comp α := by rfl

@[simp, grind =] theorem conjAction_apply (φ : E ≃ᵃⁱ[𝕜] E) (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G)
    (v : E) : conjAction φ α g v = φ (α g (φ.symm v)) := by rfl

/-- **Affine Conjugation Invariance**: conjugating `α` by `φ` preserves properness along `l`. -/
theorem isProperAffineActionOn_conj_iff (φ : E ≃ᵃⁱ[𝕜] E) (α : G →* (E ≃ᵃⁱ[𝕜] E))
    (l : Filter G) : IsProperAffineActionOn (conjAction φ α) l ↔ IsProperAffineActionOn α l := by
  rw [isProperAffineActionOn_iff_forall_dist, isProperAffineActionOn_iff_forall_dist]
  have hdist (v : E) :
      (fun g ↦ dist (conjAction φ α g v) v) = fun g ↦ dist (α g (φ.symm v)) (φ.symm v) := by
    funext g
    calc dist (conjAction φ α g v) v
        = dist (φ (α g (φ.symm v))) (φ (φ.symm v)) := by rw [conjAction_apply, apply_symm_apply]
      _ = dist (α g (φ.symm v)) (φ.symm v) := φ.dist_map _ _
  refine ⟨fun h v ↦ ?_, fun h v ↦ by rw [hdist v]; exact h (φ.symm v)⟩
  have h' := h (φ v); rw [hdist (φ v), symm_apply_apply] at h'; exact h'

/-- No action with bounded cocycle range is proper along a nontrivial (`NeBot`) filter. -/
theorem not_isProperAffineActionOn_of_isBounded_range {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G}
    [l.NeBot] (hbdd : Bornology.IsBounded (Set.range (cocycle α))) :
    ¬ IsProperAffineActionOn α l := by
  intro hprop
  rcases (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd with ⟨C, hC⟩
  rcases (isProperAffineActionOn_iff_forall_gt.mp hprop C).exists with ⟨g, hg⟩
  linarith [show ‖α g 0‖ ≤ C by simpa [cocycle_apply] using hC ⟨g, rfl⟩]

/-- **Fixed-Point Obstruction**: properness along a nontrivial filter rules out fixed points. -/
theorem not_exists_fixedPoint_of_isProperAffineActionOn {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G}
    [l.NeBot] (hprop : IsProperAffineActionOn α l) : ¬ ∃ v : E, ∀ g : G, α g v = v :=
  fun ⟨_, hv⟩ ↦ not_isProperAffineActionOn_of_isBounded_range
    (isBounded_range_cocycle_of_fixedPoint α hv) hprop

/-- An isometric affine action proper along a nontrivial filter has a non-coboundary cocycle. -/
theorem not_isCoboundary_of_isProperAffineActionOn {α : G →* (E ≃ᵃⁱ[𝕜] E)} {l : Filter G}
    [l.NeBot] (hprop : IsProperAffineActionOn α l) : ¬ IsCoboundary (linearPart α) (cocycle α) := by
  rw [← exists_fixedPoint_iff_isCoboundary]
  exact not_exists_fixedPoint_of_isProperAffineActionOn hprop

/-- On an infinite monoid, a discretely proper isometric affine action has no global fixed point. -/
theorem not_exists_fixedPoint_of_isProperAffineAction [Infinite G] {α : G →* (E ≃ᵃⁱ[𝕜] E)}
    (hprop : IsProperAffineAction α) : ¬ ∃ v : E, ∀ g : G, α g v = v :=
  not_exists_fixedPoint_of_isProperAffineActionOn hprop

/-- **Subgroup Finiteness Obstruction**: if `α` is discretely proper on `G'` and a subgroup `K`
fixes a point in `E`, then `K` is finite. -/
theorem finite_subgroup_of_fixedPoint_of_isProperAffineAction {G' : Type*} [Group G']
    {α : G' →* (E ≃ᵃⁱ[𝕜] E)} (hprop : IsProperAffineAction α) (K : Subgroup G')
    (hfix : ∃ v : E, ∀ k : K, α k v = v) : Finite K := by
  by_contra hinf; have : Infinite K := not_finite_iff_infinite.mp hinf
  exact not_exists_fixedPoint_of_isProperAffineAction (hprop.restrict_subgroup K) hfix

/-- Scale the translation cocycle of `α` by `c : 𝕜`, keeping the linear part unchanged. -/
def scaleCocycle (c : 𝕜) (α : G →* (E ≃ᵃⁱ[𝕜] E)) : G →* (E ≃ᵃⁱ[𝕜] E) :=
  ofLinearCocycle (linearPart α) (fun g ↦ c • cocycle α g) fun g h ↦ by
    rw [cocycle_mul, smul_add, map_smul]

theorem scaleCocycle_def (c : 𝕜) (α : G →* (E ≃ᵃⁱ[𝕜] E)) : scaleCocycle c α =
    ofLinearCocycle (linearPart α) (fun g ↦ c • cocycle α g)
      (fun g h ↦ by rw [cocycle_mul, smul_add, map_smul]) := by rfl

@[simp, grind =] theorem linearPart_scaleCocycle (c : 𝕜) (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    linearPart (scaleCocycle c α) = linearPart α := linearPart_ofLinearCocycle _ _ _

@[simp, grind =] theorem cocycle_scaleCocycle (c : 𝕜) (α : G →* (E ≃ᵃⁱ[𝕜] E)) :
    cocycle (scaleCocycle c α) = fun g ↦ c • cocycle α g := cocycle_ofLinearCocycle _ _ _

@[simp, grind =] theorem scaleCocycle_apply (c : 𝕜) (α : G →* (E ≃ᵃⁱ[𝕜] E)) (g : G) (v : E) :
    scaleCocycle c α g v = linearPart α g v + c • cocycle α g := ofLinearCocycle_apply _ _ _ g v

/-- Scaling the translation cocycle by `c ≠ 0` preserves properness along every filter `l`. -/
theorem isProperAffineActionOn_scaleCocycle_iff {c : 𝕜} (hc : c ≠ 0) (α : G →* (E ≃ᵃⁱ[𝕜] E))
    (l : Filter G) : IsProperAffineActionOn (scaleCocycle c α) l ↔ IsProperAffineActionOn α l := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnorm : (fun g ↦ ‖scaleCocycle c α g 0‖) = fun g ↦ ‖c‖ * ‖α g 0‖ := by
    funext g; rw [scaleCocycle_apply, map_zero, zero_add, cocycle_apply, norm_smul]
  rw [isProperAffineActionOn_iff, isProperAffineActionOn_iff, hnorm]
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul_atTop hcpos⟩
  have h' := h.const_mul_atTop (inv_pos.mpr hcpos)
  simpa only [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] using h'

section LpProduct

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

private lemma prodLp_pos_toReal (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p))) hp

private lemma prodLp_ext (q : ℝ≥0∞) {α β : Type*} {x y : WithLp q (α × β)} (h₁ : x.fst = y.fst)
    (h₂ : x.snd = y.snd) : x = y := WithLp.ofLp_injective q (Prod.ext h₁ h₂)

private lemma rpow_le_rpow_sum {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    a ≤ (a ^ q + b ^ q) ^ (1 / q) := by
  have hle : a ^ q ≤ a ^ q + b ^ q := le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hle (show (0 : ℝ) ≤ 1 / q by positivity)
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hq.ne', Real.rpow_one] at hr

private lemma norm_prodLp_map (L₁ : E ≃ₗᵢ[𝕜] E) (L₂ : F ≃ₗᵢ[𝕜] F) (x : WithLp p (E × F)) :
    ‖WithLp.toLp p (L₁ x.fst, L₂ x.snd)‖ = ‖x‖ := by
  by_cases hp : p = ∞
  · subst hp; simp [WithLp.prod_norm_eq_sup]
  · have hp0 := prodLp_pos_toReal p hp
    rw [WithLp.prod_norm_eq_add hp0, WithLp.prod_norm_eq_add hp0]; simp

private lemma norm_fst_le_prodLp (x : WithLp p (E × F)) : ‖x.fst‖ ≤ ‖x‖ := by
  by_cases hp : p = ∞
  · subst hp; rw [WithLp.prod_norm_eq_sup]; exact le_max_left _ _
  · have hp0 := prodLp_pos_toReal p hp
    rw [WithLp.prod_norm_eq_add hp0]; exact rpow_le_rpow_sum (norm_nonneg _) (norm_nonneg _) hp0

private lemma norm_snd_le_prodLp (x : WithLp p (E × F)) : ‖x.snd‖ ≤ ‖x‖ := by
  by_cases hp : p = ∞
  · subst hp; rw [WithLp.prod_norm_eq_sup]; exact le_max_right _ _
  · have hp0 := prodLp_pos_toReal p hp
    rw [WithLp.prod_norm_eq_add hp0, add_comm]
    exact rpow_le_rpow_sum (norm_nonneg _) (norm_nonneg _) hp0

/-- Product of two affine isometry equivalences on the $\ell^p$-direct sum `WithLp p (E × F)`. -/
def prodLp (e₁ : E ≃ᵃⁱ[𝕜] E) (e₂ : F ≃ᵃⁱ[𝕜] F) : WithLp p (E × F) ≃ᵃⁱ[𝕜] WithLp p (E × F) where
  toFun x := WithLp.toLp p (e₁ x.fst, e₂ x.snd)
  invFun x := WithLp.toLp p (e₁.symm x.fst, e₂.symm x.snd)
  left_inv x := prodLp_ext p (by simp) (by simp)
  right_inv x := prodLp_ext p (by simp) (by simp)
  linear :=
    { toFun x := WithLp.toLp p (e₁.linearIsometryEquiv x.fst, e₂.linearIsometryEquiv x.snd)
      invFun x :=
        WithLp.toLp p (e₁.linearIsometryEquiv.symm x.fst, e₂.linearIsometryEquiv.symm x.snd)
      left_inv x := prodLp_ext p (by simp) (by simp)
      right_inv x := prodLp_ext p (by simp) (by simp)
      map_add' x y := prodLp_ext p (by simp) (by simp)
      map_smul' c x := prodLp_ext p (by simp) (by simp) }
  map_vadd' x v := prodLp_ext p (by simpa [vadd_eq_add] using e₁.map_vadd x.fst v.fst)
    (by simpa [vadd_eq_add] using e₂.map_vadd x.snd v.snd)
  norm_map x := norm_prodLp_map p e₁.linearIsometryEquiv e₂.linearIsometryEquiv x

@[simp, grind =] theorem prodLp_apply (e₁ : E ≃ᵃⁱ[𝕜] E) (e₂ : F ≃ᵃⁱ[𝕜] F) (x : WithLp p (E × F)) :
    prodLp p e₁ e₂ x = WithLp.toLp p (e₁ x.fst, e₂ x.snd) := by rfl

@[simp, grind =] theorem prodLp_symm_apply (e₁ : E ≃ᵃⁱ[𝕜] E) (e₂ : F ≃ᵃⁱ[𝕜] F)
    (x : WithLp p (E × F)) :
    (prodLp p e₁ e₂).symm x = WithLp.toLp p (e₁.symm x.fst, e₂.symm x.snd) := by rfl

/-- Diagonal $\ell^p$-direct sum of two isometric affine actions of the same monoid `G`. -/
def prodLpAction (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : G →* (F ≃ᵃⁱ[𝕜] F)) :
    G →* (WithLp p (E × F) ≃ᵃⁱ[𝕜] WithLp p (E × F)) where
  toFun g := prodLp p (α₁ g) (α₂ g)
  map_one' := by ext x; exact prodLp_ext p (by simp) (by simp)
  map_mul' g h := by ext x; exact prodLp_ext p (by simp) (by simp)

theorem prodLpAction_def (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : G →* (F ≃ᵃⁱ[𝕜] F)) (g : G) :
    prodLpAction p α₁ α₂ g = prodLp p (α₁ g) (α₂ g) := by rfl

@[simp, grind =] theorem prodLpAction_apply (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : G →* (F ≃ᵃⁱ[𝕜] F))
    (g : G) (x : WithLp p (E × F)) :
    prodLpAction p α₁ α₂ g x = WithLp.toLp p (α₁ g x.fst, α₂ g x.snd) := by rfl

@[grind =] theorem cocycle_prodLpAction (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : G →* (F ≃ᵃⁱ[𝕜] F))
    (g : G) : cocycle (prodLpAction p α₁ α₂) g = WithLp.toLp p (cocycle α₁ g, cocycle α₂ g) :=
  prodLp_ext p (by simp [cocycle_apply]) (by simp [cocycle_apply])

/-- Properness of a diagonal $\ell^p$-product action from properness of its first summand. -/
theorem IsProperAffineActionOn.prodLpAction_left {α₁ : G →* (E ≃ᵃⁱ[𝕜] E)}
    {α₂ : G →* (F ≃ᵃⁱ[𝕜] F)} {l : Filter G} (h₁ : IsProperAffineActionOn α₁ l) :
    IsProperAffineActionOn (prodLpAction p α₁ α₂) l :=
  tendsto_atTop_mono (fun g ↦ by simpa using norm_fst_le_prodLp p (prodLpAction p α₁ α₂ g 0)) h₁

/-- Properness of a diagonal $\ell^p$-product action from properness of its second summand. -/
theorem IsProperAffineActionOn.prodLpAction_right {α₁ : G →* (E ≃ᵃⁱ[𝕜] E)}
    {α₂ : G →* (F ≃ᵃⁱ[𝕜] F)} {l : Filter G} (h₂ : IsProperAffineActionOn α₂ l) :
    IsProperAffineActionOn (prodLpAction p α₁ α₂) l :=
  tendsto_atTop_mono (fun g ↦ by simpa using norm_snd_le_prodLp p (prodLpAction p α₁ α₂ g 0)) h₂

/-- External $\ell^p$-product action of a product monoid `G × H` on `WithLp p (E × F)`. -/
def prodGroupLpAction (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : H →* (F ≃ᵃⁱ[𝕜] F)) :
    (G × H) →* (WithLp p (E × F) ≃ᵃⁱ[𝕜] WithLp p (E × F)) :=
  prodLpAction p (α₁.comp (MonoidHom.fst G H)) (α₂.comp (MonoidHom.snd G H))

theorem prodGroupLpAction_def (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : H →* (F ≃ᵃⁱ[𝕜] F)) :
    prodGroupLpAction p α₁ α₂ =
      prodLpAction p (α₁.comp (MonoidHom.fst G H)) (α₂.comp (MonoidHom.snd G H)) := by rfl

@[simp, grind =] theorem prodGroupLpAction_apply (α₁ : G →* (E ≃ᵃⁱ[𝕜] E)) (α₂ : H →* (F ≃ᵃⁱ[𝕜] F))
    (g : G × H) (x : WithLp p (E × F)) :
    prodGroupLpAction p α₁ α₂ g x = WithLp.toLp p (α₁ g.1 x.fst, α₂ g.2 x.snd) := by rfl

private lemma prodGroupLpAction_coord_norm_le {α₁ : G →* (E ≃ᵃⁱ[𝕜] E)} {α₂ : H →* (F ≃ᵃⁱ[𝕜] F)}
    {R : ℝ} {g : G × H} (hg : ‖prodGroupLpAction p α₁ α₂ g 0‖ ≤ R) :
    ‖α₁ g.1 0‖ ≤ R ∧ ‖α₂ g.2 0‖ ≤ R :=
  ⟨(show ‖α₁ g.1 0‖ ≤ ‖prodGroupLpAction p α₁ α₂ g 0‖ by
      simpa using norm_fst_le_prodLp p (prodGroupLpAction p α₁ α₂ g 0)).trans hg,
   (show ‖α₂ g.2 0‖ ≤ ‖prodGroupLpAction p α₁ α₂ g 0‖ by
      simpa using norm_snd_le_prodLp p (prodGroupLpAction p α₁ α₂ g 0)).trans hg⟩

/-- Discrete properness of the external $\ell^p$-product action on `G × H`. -/
theorem IsProperAffineAction.prodGroupLp {α₁ : G →* (E ≃ᵃⁱ[𝕜] E)} {α₂ : H →* (F ≃ᵃⁱ[𝕜] F)}
    (h₁ : IsProperAffineAction α₁) (h₂ : IsProperAffineAction α₂) :
    IsProperAffineAction (prodGroupLpAction p α₁ α₂) := by
  rw [isProperAffineAction_iff_finite_sublevel] at h₁ h₂ ⊢
  exact fun R ↦ ((h₁ R).prod (h₂ R)).subset fun _ hg ↦ prodGroupLpAction_coord_norm_le p hg

/-- Cocompact properness of the external $\ell^p$-product action on `G × H`. -/
theorem IsProperAffineActionOn.prodGroupLp_cocompact [TopologicalSpace G] [TopologicalSpace H]
    {α₁ : G →* (E ≃ᵃⁱ[𝕜] E)} {α₂ : H →* (F ≃ᵃⁱ[𝕜] F)}
    (h₁ : IsProperAffineActionOn α₁ (cocompact G)) (h₂ : IsProperAffineActionOn α₂ (cocompact H)) :
    IsProperAffineActionOn (prodGroupLpAction p α₁ α₂) (cocompact (G × H)) := by
  rw [isProperAffineActionOn_cocompact_iff] at h₁ h₂ ⊢
  intro R; rcases h₁ R with ⟨K₁, hK₁, hs₁⟩; rcases h₂ R with ⟨K₂, hK₂, hs₂⟩
  exact ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, fun g hg ↦
    let ⟨h1, h2⟩ := prodGroupLpAction_coord_norm_le p hg; ⟨hs₁ g.1 h1, hs₂ g.2 h2⟩⟩

end LpProduct
end Permanence

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Integer translation action `n ↦ (x ↦ x + n)` of `Multiplicative ℤ` on `ℝ`. -/
noncomputable def intTranslationAction : Multiplicative ℤ →* (ℝ ≃ᵃⁱ[ℝ] ℝ) :=
  constVAddHom.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ))

theorem intTranslationAction_def :
    intTranslationAction =
      constVAddHom.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)) := by rfl

@[simp, grind =] theorem intTranslationAction_apply (g : Multiplicative ℤ) (x : ℝ) :
    intTranslationAction g x = ((Multiplicative.toAdd g : ℤ) : ℝ) + x := by
  rw [intTranslationAction_def, MonoidHom.comp_apply, constVAddHom_apply]; rfl

@[grind =] theorem cocycle_intTranslationAction (g : Multiplicative ℤ) :
    cocycle intTranslationAction g = ((Multiplicative.toAdd g : ℤ) : ℝ) := by simp [cocycle_apply]

/-- Positive `[Nontrivial]` witness: integer translation on `ℝ` is discretely proper. -/
theorem isProperAffineAction_intTranslationAction :
    IsProperAffineAction intTranslationAction := by
  rw [isProperAffineAction_iff_finite_sublevel]
  intro R; let N : ℤ := ⌈max R 0⌉
  refine ((Finset.Icc (-N) N).map Multiplicative.ofAdd.toEmbedding).finite_toSet.subset
    fun g hg ↦ ?_
  have habs : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ (N : ℝ) :=
    (by simpa [intTranslationAction_apply, Real.norm_eq_abs] using hg :
      |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ R).trans ((le_max_left R 0).trans (Int.le_ceil _))
  rw [abs_le] at habs
  exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨Multiplicative.toAdd g,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩, ofAdd_toAdd g⟩)

/-- Positive witness consequence: integer translation on `ℝ` admits no global fixed point. -/
theorem not_exists_fixedPoint_intTranslationAction :
    ¬ ∃ v : ℝ, ∀ g : Multiplicative ℤ, intTranslationAction g v = v :=
  not_exists_fixedPoint_of_isProperAffineAction isProperAffineAction_intTranslationAction

/-- Negative `[Nontrivial]` witness for `IsCoboundary`: integer translation is not a coboundary. -/
theorem not_isCoboundary_intTranslationAction :
    ¬ IsCoboundary (linearPart intTranslationAction) (cocycle intTranslationAction) :=
  not_isCoboundary_of_isProperAffineActionOn isProperAffineAction_intTranslationAction

/-- Negative `[Nontrivial]` witness for `IsProperAffineAction`: the trivial action is not proper. -/
theorem not_isProperAffineAction_one_int :
    ¬ IsProperAffineAction (1 : Multiplicative ℤ →* (ℝ ≃ᵃⁱ[ℝ] ℝ)) :=
  not_isProperAffineActionOn_of_isBounded_range (isBounded_range_cocycle_of_fixedPoint
    (1 : Multiplicative ℤ →* (ℝ ≃ᵃⁱ[ℝ] ℝ)) (v := (0 : ℝ)) fun _ ↦ rfl)

/-- The trivial action of `Multiplicative ℤ` on `ℝ` fixes `0`. -/
theorem exists_fixedPoint_one_int :
    ∃ v : ℝ, ∀ g : Multiplicative ℤ, (1 : Multiplicative ℤ →* (ℝ ≃ᵃⁱ[ℝ] ℝ)) g v = v :=
  ⟨0, fun _ ↦ rfl⟩

/-- Reflection action of `Multiplicative ℤ` on `ℝ` generated by `v ↦ -v + 2` around `1 : ℝ`. -/
noncomputable def intReflectionAction : Multiplicative ℤ →* (ℝ ≃ᵃⁱ[ℝ] ℝ) :=
  zpowersHom (ℝ ≃ᵃⁱ[ℝ] ℝ) (pointReflection ℝ (1 : ℝ))

theorem intReflectionAction_def :
    intReflectionAction = zpowersHom (ℝ ≃ᵃⁱ[ℝ] ℝ) (pointReflection ℝ (1 : ℝ)) := by rfl

@[simp, grind =] theorem intReflectionAction_ofAdd_one (v : ℝ) :
    intReflectionAction (Multiplicative.ofAdd (1 : ℤ)) v = -v + 2 := by
  rw [intReflectionAction_def, zpowersHom_apply, toAdd_ofAdd, zpow_one, pointReflection_apply]
  change (1 - v) + 1 = -v + 2; ring

/-- The reflection action fixes `1 : ℝ` globally. -/
theorem intReflectionAction_apply_one (g : Multiplicative ℤ) :
    intReflectionAction g (1 : ℝ) = 1 := by
  rw [intReflectionAction_def, zpowersHom_apply]
  induction (Multiplicative.toAdd g) using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, coe_mul, Function.comp_apply, pointReflection_self, ih]
  | pred n ih =>
    rw [zpow_sub_one, coe_mul, Function.comp_apply, coe_inv, pointReflection_symm,
      pointReflection_self, ih]

/-- Positive coboundary witness with nontrivial cocycle: `intReflectionAction` fixes `1 : ℝ`. -/
theorem exists_fixedPoint_intReflectionAction :
    ∃ v : ℝ, ∀ g : Multiplicative ℤ, intReflectionAction g v = v :=
  ⟨1, intReflectionAction_apply_one⟩

/-- Positive `[Nontrivial]` witness for `IsCoboundary`: `intReflectionAction` is a coboundary. -/
theorem isCoboundary_intReflectionAction :
    IsCoboundary (linearPart intReflectionAction) (cocycle intReflectionAction) :=
  (exists_fixedPoint_iff_isCoboundary intReflectionAction).mp exists_fixedPoint_intReflectionAction

/-- The cocycle of `intReflectionAction` is nontrivial (`cocycle _ (ofAdd 1) = 2`). -/
theorem cocycle_intReflectionAction_ofAdd_one :
    cocycle intReflectionAction (Multiplicative.ofAdd (1 : ℤ)) = 2 := by simp [cocycle_apply]

/-- Uniform norm bound `‖cocycle intReflectionAction g‖ ≤ 2`. -/
theorem norm_cocycle_intReflectionAction_le (g : Multiplicative ℤ) :
    ‖cocycle intReflectionAction g‖ ≤ 2 := by
  have h := (fixedPoint_iff_cocycle_eq intReflectionAction 1).mp intReflectionAction_apply_one g
  rw [h]; simpa using norm_sub_apply_le (linearPart intReflectionAction) (1 : ℝ) g

/-- Negative properness witness with nontrivial cocycle: `intReflectionAction` is not proper. -/
theorem not_isProperAffineAction_intReflectionAction :
    ¬ IsProperAffineAction intReflectionAction :=
  fun h ↦ not_exists_fixedPoint_of_isProperAffineAction h exists_fixedPoint_intReflectionAction

end Witnesses

end AffineIsometryEquiv
