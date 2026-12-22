module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import PaperLib.Algebra.Lie.RankOne
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.IsSimple
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Commutative 2-Cocycles on Lie Algebras and Vanishing for Higher-Rank Simple Lie Algebras

A *commutative 2-cocycle* on a Lie algebra `L` over a commutative ring `R` is a symmetric bilinear
form `B : LinearMap.BilinForm R L` satisfying `B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0` for all
`x, y, z : L`. Over any commutative ring `R`, `LieAlgebra.SpecialLinear.sl (Fin 2) R` admits the
explicit nonzero witness `B(x, y) = x₀₁ y₁₀ + x₁₀ y₀₁ - 4 x₀₀ y₀₀`. Over an algebraically closed
field `K` of characteristic zero, every commutative 2-cocycle on a finite-dimensional simple Lie
algebra `L ≇ sl (Fin 2) K` vanishes identically, as does every symmetric cyclic bilinear map
`S : L →ₗ[K] L →ₗ[K] M`. All results are proved under standard Lean axioms.

## Main declarations

* `LinearMap.BilinForm.IsCommutativeTwoCocycle`, `commutativeTwoCocycleSubmodule`, and
  `IsCommutativeTwoCocycle.compLieEquiv`.
* `LieAlgebra.SpecialLinear.slFinTwoCommTwoCocycle`,
  `isCommutativeTwoCocycle_slFinTwoCommTwoCocycle`, `slFinTwoCommTwoCocycle_ne_zero`.
* `LieAlgebra.IsKilling.eq_zero_of_isCommutativeTwoCocycle_of_two_le_finrank_cartan`.
* `LieAlgebra.IsSimple.eq_zero_of_isCommutativeTwoCocycle`,
  `LieAlgebra.IsSimple.bilinMap_eq_zero_of_symm_of_cyclic`.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap

namespace BilinForm

section Basic

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A bilinear form `B : BilinForm R L` on a Lie algebra `L` is a *commutative 2-cocycle* if it
is symmetric and satisfies `B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0` for all `x, y, z : L`. -/
def IsCommutativeTwoCocycle (B : BilinForm R L) : Prop :=
  B.IsSymm ∧ ∀ x y z : L, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0

/-- Definition of `LinearMap.BilinForm.IsCommutativeTwoCocycle` as a function on bilinear forms. -/
theorem isCommutativeTwoCocycle_def :
    (IsCommutativeTwoCocycle (R := R) (L := L) : BilinForm R L → Prop) =
      fun B ↦ B.IsSymm ∧ ∀ x y z : L, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0 := by rfl

/-- Characterization of `LinearMap.BilinForm.IsCommutativeTwoCocycle`. -/
@[simp]
theorem isCommutativeTwoCocycle_iff (B : BilinForm R L) :
    B.IsCommutativeTwoCocycle ↔
      B.IsSymm ∧ ∀ x y z : L, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0 := by rfl

/-- Symmetry of a commutative 2-cocycle. -/
theorem IsCommutativeTwoCocycle.isSymm {B : BilinForm R L} (hB : B.IsCommutativeTwoCocycle) :
    B.IsSymm := hB.1

/-- Pointwise symmetry `B x y = B y x` for a commutative 2-cocycle. -/
theorem IsCommutativeTwoCocycle.symm_eq {B : BilinForm R L} (hB : B.IsCommutativeTwoCocycle)
    (x y : L) : B x y = B y x := hB.1.eq x y

/-- Cyclic 2-cocycle identity `B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0`. -/
theorem IsCommutativeTwoCocycle.cyclic_eq_zero {B : BilinForm R L}
    (hB : B.IsCommutativeTwoCocycle) (x y z : L) :
    B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0 := hB.2 x y z

/-- The zero bilinear form is a commutative 2-cocycle. -/
theorem isCommutativeTwoCocycle_zero : (0 : BilinForm R L).IsCommutativeTwoCocycle :=
  ⟨isSymm_zero, fun _ _ _ ↦ by simp⟩

/-- The sum of two commutative 2-cocycles is a commutative 2-cocycle. -/
theorem IsCommutativeTwoCocycle.add {B₁ B₂ : BilinForm R L}
    (h₁ : B₁.IsCommutativeTwoCocycle) (h₂ : B₂.IsCommutativeTwoCocycle) :
    (B₁ + B₂).IsCommutativeTwoCocycle := by
  refine ⟨h₁.isSymm.add h₂.isSymm, fun x y z ↦ ?_⟩
  simp only [add_apply]
  linear_combination h₁.cyclic_eq_zero x y z + h₂.cyclic_eq_zero x y z

/-- The negation of a commutative 2-cocycle is a commutative 2-cocycle. -/
theorem IsCommutativeTwoCocycle.neg {B : BilinForm R L} (hB : B.IsCommutativeTwoCocycle) :
    (-B).IsCommutativeTwoCocycle := by
  refine ⟨hB.isSymm.neg, fun x y z ↦ ?_⟩
  simp only [neg_apply]
  linear_combination -hB.cyclic_eq_zero x y z

/-- A scalar multiple of a commutative 2-cocycle is a commutative 2-cocycle. -/
theorem IsCommutativeTwoCocycle.smul {B : BilinForm R L} (c : R)
    (hB : B.IsCommutativeTwoCocycle) : (c • B).IsCommutativeTwoCocycle := by
  refine ⟨hB.isSymm.smul c, fun x y z ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination c * hB.cyclic_eq_zero x y z

/-- Pullback of a commutative 2-cocycle along a Lie algebra morphism is a commutative
2-cocycle. -/
theorem IsCommutativeTwoCocycle.compLieHom {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {B : BilinForm R L} (hB : B.IsCommutativeTwoCocycle) (f : L' →ₗ⁅R⁆ L) :
    (B.comp (f : L' →ₗ[R] L) (f : L' →ₗ[R] L)).IsCommutativeTwoCocycle := by
  refine ⟨isSymm_def.mpr fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [comp_apply, LieHom.coe_toLinearMap]; exact hB.symm_eq (f x) (f y)
  · simp only [comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie]
    exact hB.cyclic_eq_zero (f x) (f y) (f z)

/-- Pullback of a commutative 2-cocycle along a Lie algebra equivalence is a commutative
2-cocycle. -/
theorem IsCommutativeTwoCocycle.compLieEquiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {B : BilinForm R L} (hB : B.IsCommutativeTwoCocycle) (e : L' ≃ₗ⁅R⁆ L) :
    (B.comp (e : L' →ₗ[R] L) (e : L' →ₗ[R] L)).IsCommutativeTwoCocycle :=
  hB.compLieHom (e : L' →ₗ⁅R⁆ L)

end Basic

/-- The `R`-submodule of commutative 2-cocycles inside `LinearMap.BilinForm R L`. -/
def commutativeTwoCocycleSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (BilinForm R L) where
  carrier := {B | B.IsCommutativeTwoCocycle}
  zero_mem' := isCommutativeTwoCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hB := hB.smul c

/-- Carrier definition of `LinearMap.BilinForm.commutativeTwoCocycleSubmodule`. -/
theorem commutativeTwoCocycleSubmodule_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    (commutativeTwoCocycleSubmodule R L : Set (BilinForm R L)) =
      {B | B.IsCommutativeTwoCocycle} := by rfl

/-- Membership characterization for `LinearMap.BilinForm.commutativeTwoCocycleSubmodule`. -/
@[simp]
theorem mem_commutativeTwoCocycleSubmodule_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {B : BilinForm R L} :
    B ∈ commutativeTwoCocycleSubmodule R L ↔ B.IsCommutativeTwoCocycle := by rfl

end BilinForm

end LinearMap

namespace LieAlgebra.SpecialLinear

section SlFinTwoWitness

/-- Explicit commutative 2-cocycle on `sl (Fin 2) R` given by
`(x, y) ↦ x₀₁ y₁₀ + x₁₀ y₀₁ - 4 x₀₀ y₀₀`. -/
def slFinTwoCommTwoCocycle (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (sl (Fin 2) R) :=
  LinearMap.mk₂ R
    (fun x y ↦ x.val 0 1 * y.val 1 0 + x.val 1 0 * y.val 0 1 - 4 * (x.val 0 0 * y.val 0 0))
    (fun x₁ x₂ y ↦ by
      change (x₁.val 0 1 + x₂.val 0 1) * y.val 1 0 + (x₁.val 1 0 + x₂.val 1 0) * y.val 0 1 -
          4 * ((x₁.val 0 0 + x₂.val 0 0) * y.val 0 0) = _; ring)
    (fun c x y ↦ by
      change (c * x.val 0 1) * y.val 1 0 + (c * x.val 1 0) * y.val 0 1 -
          4 * ((c * x.val 0 0) * y.val 0 0) = _; simp only [smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by
      change x.val 0 1 * (y₁.val 1 0 + y₂.val 1 0) + x.val 1 0 * (y₁.val 0 1 + y₂.val 0 1) -
          4 * (x.val 0 0 * (y₁.val 0 0 + y₂.val 0 0)) = _; ring)
    (fun c x y ↦ by
      change x.val 0 1 * (c * y.val 1 0) + x.val 1 0 * (c * y.val 0 1) -
          4 * (x.val 0 0 * (c * y.val 0 0)) = _; simp only [smul_eq_mul]; ring)

/-- Definition of `slFinTwoCommTwoCocycle` as a bilinear function on `sl (Fin 2) R`. -/
theorem slFinTwoCommTwoCocycle_def (R : Type*) [CommRing R] :
    (fun x y : sl (Fin 2) R ↦ slFinTwoCommTwoCocycle R x y) =
      fun x y ↦ x.val 0 1 * y.val 1 0 + x.val 1 0 * y.val 0 1 - 4 * (x.val 0 0 * y.val 0 0) := by
  ext x y; rw [slFinTwoCommTwoCocycle, LinearMap.mk₂_apply]

/-- Evaluation formula for `slFinTwoCommTwoCocycle`. -/
@[simp]
theorem slFinTwoCommTwoCocycle_apply {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    slFinTwoCommTwoCocycle R x y =
      x.val 0 1 * y.val 1 0 + x.val 1 0 * y.val 0 1 - 4 * (x.val 0 0 * y.val 0 0) := by
  rw [slFinTwoCommTwoCocycle, LinearMap.mk₂_apply]

private theorem sl_bracket_entry_zero_zero {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    ⁅x, y⁆.val 0 0 = x.val 0 1 * y.val 1 0 - y.val 0 1 * x.val 1 0 := by
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]; ring

private theorem sl_bracket_entry_zero_one {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    ⁅x, y⁆.val 0 1 = 2 * (x.val 0 0 * y.val 0 1 - x.val 0 1 * y.val 0 0) := by
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, TauCeti.val_one_one_eq_neg_val_zero_zero x,
    TauCeti.val_one_one_eq_neg_val_zero_zero y]; ring

private theorem sl_bracket_entry_one_zero {R : Type*} [CommRing R] (x y : sl (Fin 2) R) :
    ⁅x, y⁆.val 1 0 = 2 * (x.val 1 0 * y.val 0 0 - x.val 0 0 * y.val 1 0) := by
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, TauCeti.val_one_one_eq_neg_val_zero_zero x,
    TauCeti.val_one_one_eq_neg_val_zero_zero y]; ring

/-- `slFinTwoCommTwoCocycle R` is a commutative 2-cocycle on `sl (Fin 2) R`. -/
theorem isCommutativeTwoCocycle_slFinTwoCommTwoCocycle (R : Type*) [CommRing R] :
    (slFinTwoCommTwoCocycle R).IsCommutativeTwoCocycle := by
  refine ⟨LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [slFinTwoCommTwoCocycle_apply]; ring
  · simp only [slFinTwoCommTwoCocycle_apply, sl_bracket_entry_zero_zero,
      sl_bracket_entry_zero_one, sl_bracket_entry_one_zero]; ring

/-- Over any nontrivial commutative ring `R`, `slFinTwoCommTwoCocycle R` is nonzero. -/
theorem slFinTwoCommTwoCocycle_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    slFinTwoCommTwoCocycle R ≠ 0 := by
  intro h0
  have h1 := LinearMap.BilinForm.congr_fun h0
    (single 0 1 zero_ne_one (1 : R)) (single 1 0 one_ne_zero (1 : R))
  simp only [slFinTwoCommTwoCocycle_apply, val_single, LinearMap.BilinForm.zero_apply] at h1
  norm_num [Matrix.single] at h1

end SlFinTwoWitness

end LieAlgebra.SpecialLinear

namespace LieAlgebra.IsKilling

section HigherRankVanishing

open LieModule

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsSimple K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

private theorem exists_smul_of_mem_rootSpace (θ : Weight K H L) (hθ : θ.IsNonZero)
    {e x : L} (he₀ : e ≠ 0) (he : e ∈ rootSpace H θ) (hx : x ∈ rootSpace H θ) :
    ∃ c : K, c • e = x := by
  have hsp : (rootSpace H θ).toSubmodule = K ∙ e :=
    toSubmodule_rootSpace_eq_span θ hθ e he₀ he
  exact Submodule.mem_span_singleton.mp (hsp ▸ show x ∈ (rootSpace H θ).toSubmodule from hx)

private theorem bilin_root_cartan_cross {B : LinearMap.BilinForm K L}
    (hB : B.IsCommutativeTwoCocycle) {α : Weight K H L} {x : L} (hx : x ∈ rootSpace H α)
    (h₁ h₂ : H) : α h₂ * B x (h₁ : L) = α h₁ * B x (h₂ : L) := by
  have hcyc := hB.cyclic_eq_zero (h₁ : L) (h₂ : L) x
  have h12 : ⁅(h₁ : L), (h₂ : L)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H h₁ h₂)
  have h2x : ⁅(h₂ : L), x⁆ = α h₂ • x := lie_eq_smul_of_mem_rootSpace hx h₂
  have hx1 : ⁅x, (h₁ : L)⁆ = -(α h₁ • x) := by
    rw [← lie_skew x (h₁ : L)]; exact congrArg Neg.neg (lie_eq_smul_of_mem_rootSpace hx h₁)
  rw [h12, h2x, hx1, B.zero_left, zero_add, B.smul_left, B.neg_left, B.smul_left] at hcyc
  linear_combination hcyc

private theorem root_add_eq_zero_impossible {β γ δ : H.root}
    (hsum : ((γ : Weight K H L) : H → K) + (δ : Weight K H L) = β) :
    ((δ : Weight K H L) : H → K) + β ≠ 0 := by
  intro h0
  have hne_bot : rootSpace H ((2 : ℕ) • ((δ : Weight K H L) : H → K)) ≠ ⊥ := by
    have h2 : (2 : ℕ) • ((δ : Weight K H L) : H → K) = ((-γ : Weight K H L) : H → K) := by
      ext h; have h1 := congrFun hsum h; have h2 := congrFun h0 h
      simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat, Weight.coe_neg, Pi.neg_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    rw [h2]; exact (-γ.val).genWeightSpace_ne_bot L
  exact hne_bot (rootSpace_two_smul δ.val (H.isNonZero_coe_root δ))

private theorem exists_cartan_one_one {γ δ : H.root} (hne : γ ≠ δ) (hneg : γ ≠ -δ) :
    ∃ h₀ : H, (γ : Weight K H L) h₀ = 1 ∧ (δ : Weight K H L) h₀ = 1 := by
  obtain ⟨u, hu1, hu2⟩ := exists_apply_ne_zero_and_apply_eq_zero hne hneg
  obtain ⟨v, hv1, hv2⟩ :=
    exists_apply_ne_zero_and_apply_eq_zero hne.symm (fun h ↦ hneg (by rw [h, neg_neg]))
  refine ⟨((γ : Weight K H L) u)⁻¹ • u + ((δ : Weight K H L) v)⁻¹ • v, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv2, mul_zero, add_zero,
      inv_mul_cancel₀ hu1]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu2, mul_zero, zero_add,
      inv_mul_cancel₀ hv1]

private theorem bilin_root_cartan_eq_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) (α : H.root)
    {x : L} (hx : x ∈ rootSpace H α.val) (h : H) : B x (h : L) = 0 := by
  obtain ⟨γ, δ, _, _, hsum, hlie⟩ := exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH α
  obtain ⟨e₁, he₁, he₁0⟩ := γ.val.exists_ne_zero
  obtain ⟨e₂, he₂, he₂0⟩ := δ.val.exists_ne_zero
  obtain ⟨hmem, hne0⟩ := hlie he₁ he₁0 he₂ he₂0
  have hne : γ ≠ δ := by
    rintro rfl
    obtain ⟨c, rfl⟩ := exists_smul_of_mem_rootSpace γ.val (H.isNonZero_coe_root γ) he₁0 he₁ he₂
    exact hne0 (by simp)
  have hneg : γ ≠ -δ := fun hgd ↦ H.isNonZero_coe_root α <| (Weight.coe_eq_zero_iff _).mp <| by
    rw [← hsum, hgd, val_neg_root, Weight.coe_neg, neg_add_cancel]
  obtain ⟨h₀, hγ0, hδ0⟩ := exists_cartan_one_one hne hneg
  have hcyc := hB.cyclic_eq_zero (h₀ : L) e₁ e₂
  have he1 : ⁅(h₀ : L), e₁⁆ = γ.val h₀ • e₁ := lie_eq_smul_of_mem_rootSpace he₁ h₀
  have he2 : ⁅e₂, (h₀ : L)⁆ = -(δ.val h₀ • e₂) := by
    rw [← lie_skew e₂ (h₀ : L)]; exact congrArg Neg.neg (lie_eq_smul_of_mem_rootSpace he₂ h₀)
  rw [he1, he2, B.smul_left, B.neg_left, B.smul_left, hγ0, hδ0, one_mul, one_mul,
    hB.symm_eq e₂ e₁, add_comm (B e₁ e₂) _, add_assoc, add_neg_cancel, add_zero] at hcyc
  have hcross := bilin_root_cartan_cross hB hmem h h₀
  have hα0 : α.val h₀ = 2 := by
    have := congrFun hsum h₀; simp only [Pi.add_apply] at this; rw [← this, hγ0, hδ0]; norm_num
  rw [hcyc, mul_zero, hα0] at hcross
  have hbr0 : B ⁅e₁, e₂⁆ (h : L) = 0 := (mul_eq_zero.mp hcross).resolve_left two_ne_zero
  obtain ⟨c, rfl⟩ := exists_smul_of_mem_rootSpace α.val (H.isNonZero_coe_root α) hne0 hmem hx
  rw [B.smul_left, hbr0, mul_zero]

private theorem bilin_root_root_eq_zero_of_ne_of_add_ne_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) {α γ : H.root}
    (hne : α ≠ γ) (hneg : α ≠ -γ) {x y : L} (hx : x ∈ rootSpace H α.val)
    (hy : y ∈ rootSpace H γ.val) : B x y = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : H, α.val h ≠ γ.val h := by
    by_contra hall; push Not at hall; exact hne (Subtype.ext (Weight.ext hall))
  have hcyc := hB.cyclic_eq_zero (h : L) x y
  have hx1 : ⁅(h : L), x⁆ = α.val h • x := lie_eq_smul_of_mem_rootSpace hx h
  have hy1 : ⁅y, (h : L)⁆ = -(γ.val h • y) := by
    rw [← lie_skew y (h : L)]; exact congrArg Neg.neg (lie_eq_smul_of_mem_rootSpace hy h)
  have hbr : B ⁅x, y⁆ (h : L) = 0 := by
    have hmem : ⁅x, y⁆ ∈ rootSpace H ((α.val : H → K) + γ.val) :=
      mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L α.val γ.val hx hy
    by_cases hbot : rootSpace H ((α.val : H → K) + γ.val) = ⊥
    · rw [hbot] at hmem; rw [(LieSubmodule.mem_bot _).mp hmem, B.zero_left]
    · let θw : Weight K H L := ⟨(α.val : H → K) + γ.val, hbot⟩
      have hθnz : θw.IsNonZero := fun hz ↦ hneg <| Subtype.ext <| Weight.ext fun u ↦ by
        have hu := congrFun ((Weight.coe_eq_zero_iff θw).mpr hz) u
        simp only [θw, Weight.coe_weight_mk, Pi.add_apply, Pi.zero_apply] at hu
        rw [val_neg_root, Weight.coe_neg, Pi.neg_apply]; exact eq_neg_of_add_eq_zero_left hu
      exact bilin_root_cartan_eq_zero hH hB ⟨θw, by simpa [LieSubalgebra.root] using hθnz⟩ hmem h
  rw [hx1, hy1, B.smul_left, B.neg_left, B.smul_left, hB.symm_eq y x, hbr, add_zero] at hcyc
  exact (mul_eq_zero.mp (by linear_combination hcyc : (α.val h - γ.val h) * B x y = 0)).resolve_left
    (sub_ne_zero.mpr hh)

private theorem bilin_root_root_eq_zero_of_add_ne_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) {α γ : H.root}
    (hneg : α ≠ -γ) {x y : L} (hx : x ∈ rootSpace H α.val) (hy : y ∈ rootSpace H γ.val) :
    B x y = 0 := by
  by_cases hne : α ≠ γ
  · exact bilin_root_root_eq_zero_of_ne_of_add_ne_zero hH hB hne hneg hx hy
  · obtain rfl := not_not.mp hne
    obtain ⟨δ₁, δ₂, _, _, hsum, hlie⟩ :=
      exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH α
    obtain ⟨e₁, he₁, he₁0⟩ := δ₁.val.exists_ne_zero
    obtain ⟨e₂, he₂, he₂0⟩ := δ₂.val.exists_ne_zero
    obtain ⟨hmem, hne0⟩ := hlie he₁ he₁0 he₂ he₂0
    have hkill : ∀ {u v : H.root} {a b : L}, ((u.val : H → K) + α.val) ≠ 0 →
        ((u.val : H → K) + α.val) ≠ v.val → ((u.val : H → K) + α.val) ≠ -(v.val : H → K) →
        a ∈ rootSpace H u.val → b ∈ rootSpace H v.val → B ⁅a, y⁆ b = 0 := by
      intro u v a b hnz hneq hnegn ha hb
      have hm : ⁅a, y⁆ ∈ rootSpace H ((u.val : H → K) + α.val) :=
        mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L u.val α.val ha hy
      by_cases hbot : rootSpace H ((u.val : H → K) + α.val) = ⊥
      · rw [hbot] at hm; rw [(LieSubmodule.mem_bot _).mp hm, B.zero_left]
      · let ηw : Weight K H L := ⟨(u.val : H → K) + α.val, hbot⟩
        have hηnz : ηw.IsNonZero := fun hz ↦ hnz ((Weight.coe_eq_zero_iff ηw).mpr hz)
        let η : H.root := ⟨ηw, by simpa [LieSubalgebra.root] using hηnz⟩
        have hηv : η ≠ v := fun h ↦ hneq (congrArg (fun r : H.root ↦ (r.val : H → K)) h)
        have hηneg : η ≠ -v := fun h ↦ hnegn <| by
          simpa [η, ηw, val_neg_root, Weight.coe_neg] using
            congrArg (fun r : H.root ↦ (r.val : H → K)) h
        exact bilin_root_root_eq_zero_of_ne_of_add_ne_zero hH hB hηv hηneg hm hb
    have hsum' : ((δ₂ : Weight K H L) : H → K) + (δ₁ : Weight K H L) = α := by
      rw [add_comm]; exact hsum
    have h2ne : ∀ {u v : H.root},
        ((u.val : H → K) + v.val) = α.val → ((u.val : H → K) + α.val) ≠ v.val :=
      fun {u v} huv heq ↦ H.isNonZero_coe_root u <| (Weight.coe_eq_zero_iff _).mp <| by
        ext w; have h1 := congrFun huv w; have h2 := congrFun heq w
        simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢; linear_combination (h1 + h2) / 2
    have h2neg : ∀ {u v : H.root},
        ((u.val : H → K) + v.val) = α.val → ((u.val : H → K) + α.val) ≠ -(v.val : H → K) :=
      fun {u v} huv heq ↦ H.isNonZero_coe_root α <| (Weight.coe_eq_zero_iff _).mp <| by
        ext w; have h1 := congrFun huv w; have h2 := congrFun heq w
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
        linear_combination (h2 - h1) / 2
    have ht1 : B ⁅e₂, y⁆ e₁ = 0 := hkill (root_add_eq_zero_impossible hsum)
      (h2ne (by rw [add_comm]; exact hsum)) (h2neg (by rw [add_comm]; exact hsum)) he₂ he₁
    have ht2 : B ⁅y, e₁⁆ e₂ = 0 := by
      rw [← lie_skew y e₁, B.neg_left, neg_eq_zero]
      exact hkill (root_add_eq_zero_impossible hsum') (h2ne hsum) (h2neg hsum) he₁ he₂
    have hcyc := hB.cyclic_eq_zero e₁ e₂ y
    rw [ht1, ht2, add_zero, add_zero] at hcyc
    obtain ⟨c, rfl⟩ := exists_smul_of_mem_rootSpace α.val (H.isNonZero_coe_root α) hne0 hmem hx
    rw [B.smul_left, hcyc, mul_zero]

private noncomputable def rootTriple (θ : H.root) :
    { p : L × L // IsSl2Triple (coroot θ.val : L) p.1 p.2 ∧
        p.1 ∈ rootSpace H θ.val ∧ p.2 ∈ rootSpace H (-θ.val) } :=
  let hspec := Classical.choose_spec
    (exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root θ))
  let espec := Classical.choose_spec hspec; let fspec := Classical.choose_spec espec
  ⟨(Classical.choose hspec, Classical.choose espec),
    fspec.1.h_eq_coroot (H.isNonZero_coe_root θ) fspec.2.1 fspec.2.2 ▸ fspec.1,
    fspec.2.1, fspec.2.2⟩

private noncomputable def rootκ (θ : H.root) : K :=
  killingForm K L (rootTriple θ).val.1 (rootTriple θ).val.2

private theorem coroot_eq_κ_smul (θ : H.root) :
    coroot θ.val = rootκ (H := H) θ • (cartanEquivDual H).symm θ.val :=
  Subtype.ext <| (rootTriple θ).property.1.lie_e_f.symm.trans <|
    lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg
      (rootTriple θ).property.2.1 (rootTriple θ).property.2.2

private theorem rootκ_ne_zero (θ : H.root) : rootκ (H := H) θ ≠ 0 := fun h0 ↦ by
  have hc := coroot_eq_κ_smul (H := H) θ; rw [h0, zero_smul] at hc
  have h2 := root_apply_coroot (H.isNonZero_coe_root θ)
  rw [hc, map_zero] at h2; exact two_ne_zero h2.symm

private theorem traceForm_cartanEquivDual_symm (θ : H.root) (h : H) :
    traceForm K H L ((cartanEquivDual H).symm θ.val) h = θ.val h := by
  have h1 : traceForm K H L (coroot θ.val) h =
      rootκ (H := H) θ * traceForm K H L ((cartanEquivDual H).symm θ.val) h := by
    rw [coroot_eq_κ_smul (H := H) θ, LinearMap.BilinForm.smul_left]
  have h2 : traceForm K H L (coroot θ.val) h =
      (2 : K) * (θ.val ((cartanEquivDual H).symm θ.val))⁻¹ * θ.val h := by
    simpa [smul_eq_mul, mul_assoc] using traceForm_coroot θ.val h
  have h3 : (2 : K) = rootκ (H := H) θ * θ.val ((cartanEquivDual H).symm θ.val) := by
    have h4 := root_apply_coroot (H.isNonZero_coe_root θ)
    rw [coroot_eq_κ_smul (H := H) θ, map_smul, smul_eq_mul] at h4; exact h4.symm
  have hκ2 : rootκ (H := H) θ = (2 : K) * (θ.val ((cartanEquivDual H).symm θ.val))⁻¹ := by
    rw [h3, mul_assoc, mul_inv_cancel₀ (root_apply_cartanEquivDual_symm_ne_zero
      (H.isNonZero_coe_root θ)), mul_one]
  rw [← hκ2] at h2; exact mul_left_cancel₀ (rootκ_ne_zero (H := H) θ) (h1.symm.trans h2)

private theorem killingForm_coroot_cartan (θ : H.root) (h : H) :
    killingForm K L (coroot θ.val : L) (h : L) = rootκ (H := H) θ * θ.val h := by
  have hr := LinearMap.BilinForm.congr_fun (restrict_killingForm K L H) (coroot θ.val) h
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hr
  rw [hr, coroot_eq_κ_smul (H := H) θ, LinearMap.BilinForm.smul_left,
    traceForm_cartanEquivDual_symm]

private noncomputable def rootCoeff (B : LinearMap.BilinForm K L) (θ : H.root) : K :=
  B (rootTriple θ).val.1 (rootTriple θ).val.2 / rootκ (H := H) θ

private theorem bilin_coroot_cartan {B : LinearMap.BilinForm K L}
    (hB : B.IsCommutativeTwoCocycle) (θ : H.root) (h : H) :
    B (coroot θ.val : L) (h : L) =
      -(2 * rootCoeff (H := H) B θ) * killingForm K L (coroot θ.val : L) (h : L) := by
  have hcyc := hB.cyclic_eq_zero (rootTriple θ).val.1 (rootTriple θ).val.2 (h : L)
  have hef : ⁅(rootTriple θ).val.1, (rootTriple θ).val.2⁆ = (coroot θ.val : L) :=
    (rootTriple θ).property.1.lie_e_f
  have hfe : ⁅(rootTriple θ).val.2, (h : L)⁆ = θ.val h • (rootTriple θ).val.2 := by
    rw [← lie_skew _ (h : L), show ⁅(h : L), (rootTriple θ).val.2⁆ =
        (-θ.val) h • (rootTriple θ).val.2 from
          lie_eq_smul_of_mem_rootSpace (rootTriple θ).property.2.2 h,
      Weight.coe_neg, Pi.neg_apply, neg_smul, neg_neg]
  have hhe : ⁅(h : L), (rootTriple θ).val.1⁆ = θ.val h • (rootTriple θ).val.1 :=
    lie_eq_smul_of_mem_rootSpace (rootTriple θ).property.2.1 h
  rw [hef, hfe, hhe, B.smul_left, B.smul_left, hB.symm_eq (rootTriple θ).val.2 _] at hcyc
  rw [killingForm_coroot_cartan θ h]
  have hκ := rootκ_ne_zero (H := H) θ
  dsimp only [rootCoeff]; field_simp [hκ] at hcyc ⊢; linear_combination hcyc

private theorem rootCoeff_eq_of_killingForm_coroot_ne_zero {B : LinearMap.BilinForm K L}
    (hB : B.IsCommutativeTwoCocycle) {θ η : H.root}
    (hne : killingForm K L (coroot θ.val : L) (coroot η.val : L) ≠ 0) :
    rootCoeff (H := H) B θ = rootCoeff (H := H) B η := by
  have h1 := bilin_coroot_cartan hB θ (coroot η.val)
  have h2 := bilin_coroot_cartan hB η (coroot θ.val)
  rw [hB.symm_eq (coroot η.val : L) (coroot θ.val : L),
    traceForm_comm K L L (coroot η.val : L) (coroot θ.val : L)] at h2
  have h4 := mul_right_cancel₀ hne (h1.symm.trans h2)
  linear_combination -h4 / 2

private theorem rootCoeff_sum_eq_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) (β : H.root) :
    ∃ α γ : H.root, ((α : Weight K H L) : H → K) + γ.val = β.val ∧
      rootCoeff (H := H) B β + rootCoeff (H := H) B α + rootCoeff (H := H) B γ = 0 := by
  obtain ⟨α, γ, _, _, hsum, hlie⟩ := exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan hH β
  let e : H.root → L := fun θ ↦ (rootTriple (H := H) θ).val.1
  let f : H.root → L := fun θ ↦ (rootTriple (H := H) θ).val.2
  obtain ⟨hmem, hne0⟩ := hlie
    (rootTriple (H := H) α).property.2.1 (rootTriple (H := H) α).property.1.e_ne_zero
    (rootTriple (H := H) γ).property.2.1 (rootTriple (H := H) γ).property.1.e_ne_zero
  obtain ⟨s, hs⟩ := exists_smul_of_mem_rootSpace β.val (H.isNonZero_coe_root β)
    (rootTriple (H := H) β).property.1.e_ne_zero (rootTriple (H := H) β).property.2.1 hmem
  have hs0 : s ≠ 0 := fun h ↦ hne0 (by rw [← hs, h, zero_smul])
  have hgf_mem : ⁅e γ, f β⁆ ∈ rootSpace H (-α.val) := by
    rw [← show (γ.val : H → K) + -(β.val : H → K) = -(α.val : H → K) from funext fun h ↦ by
      have := congrFun hsum h; simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
      linear_combination this]
    exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L
      (γ.val : H → K) (-(β.val : H → K))
      (rootTriple (H := H) γ).property.2.1 (rootTriple (H := H) β).property.2.2
  have hfa_mem : ⁅f β, e α⁆ ∈ rootSpace H (-γ.val) := by
    rw [← show -(β.val : H → K) + (α.val : H → K) = -(γ.val : H → K) from funext fun h ↦ by
      have := congrFun hsum h; simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
      linear_combination this]
    exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L
      (-(β.val : H → K)) (α.val : H → K)
      (rootTriple (H := H) β).property.2.2 (rootTriple (H := H) α).property.2.1
  obtain ⟨u, hu⟩ := exists_smul_of_mem_rootSpace (-α.val) (H.isNonZero_coe_root α).neg
    (rootTriple (H := H) α).property.1.f_ne_zero (rootTriple (H := H) α).property.2.2 hgf_mem
  obtain ⟨v, hv⟩ := exists_smul_of_mem_rootSpace (-γ.val) (H.isNonZero_coe_root γ).neg
    (rootTriple (H := H) γ).property.1.f_ne_zero (rootTriple (H := H) γ).property.2.2 hfa_mem
  have hκ_rhs : killingForm K L ⁅e α, e γ⁆ (f β) = s * rootκ (H := H) β := by
    rw [← hs, (killingForm K L).smul_left]; rfl
  have hu_eq : u * rootκ (H := H) α = s * rootκ (H := H) β := by
    rw [← hκ_rhs, traceForm_apply_lie_apply K L L (e α) (e γ) (f β), ← hu,
      (killingForm K L).smul_right]; rfl
  have hv_eq : v * rootκ (H := H) γ = s * rootκ (H := H) β := by
    rw [← hκ_rhs, traceForm_apply_lie_apply K L L (e α) (e γ) (f β), traceForm_comm K L L,
      traceForm_apply_lie_apply K L L (e γ) (f β) (e α), ← hv, (killingForm K L).smul_right]; rfl
  have hcyc := hB.cyclic_eq_zero (e α) (e γ) (f β)
  rw [← hs, ← hu, ← hv, B.smul_left, B.smul_left, B.smul_left, hB.symm_eq (f α) (e α),
    hB.symm_eq (f γ) (e γ)] at hcyc
  have hB_eq : ∀ θ : H.root, B (e θ) (f θ) = rootCoeff (H := H) B θ * rootκ (H := H) θ :=
    fun θ ↦ by dsimp only [rootCoeff, e, f]; rw [div_mul_cancel₀ _ (rootκ_ne_zero (H := H) θ)]
  rw [hB_eq β, hB_eq α, hB_eq γ] at hcyc
  have hmul : (s * rootκ (H := H) β) *
      (rootCoeff (H := H) B β + rootCoeff (H := H) B α + rootCoeff (H := H) B γ) = 0 := by
    linear_combination hcyc - rootCoeff (H := H) B α * hu_eq - rootCoeff (H := H) B γ * hv_eq
  exact ⟨α, γ, hsum, (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero hs0 (rootκ_ne_zero (H := H) β))⟩

private theorem rootCoeff_eq_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) (β : H.root) :
    rootCoeff (H := H) B β = 0 := by
  obtain ⟨α, γ, hsum, hcsum⟩ := rootCoeff_sum_eq_zero hH hB β
  let t : H.root → H := fun θ ↦ (cartanEquivDual H).symm θ.val
  have ht_sum : t β = t α + t γ := by
    have hlin : (β.val : Module.Dual K H) = α.val + γ.val := by ext h; exact (congrFun hsum h).symm
    simp only [t, hlin, map_add]
  have hpair_eq : ∀ θ η : H.root, killingForm K L (coroot θ.val : L) (coroot η.val : L) =
      rootκ (H := H) θ * rootκ (H := H) η * traceForm K H L (t θ) (t η) := fun θ η ↦ by
    rw [killingForm_coroot_cartan θ (coroot η.val), coroot_eq_κ_smul (H := H) η, map_smul,
      smul_eq_mul, ← traceForm_cartanEquivDual_symm θ ((cartanEquivDual H).symm η.val)]
    simp only [t]; ring
  have hdiag : ∀ θ : H.root, traceForm K H L (t θ) (t θ) ≠ 0 := fun θ ↦ by
    rw [traceForm_cartanEquivDual_symm]
    exact root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root θ)
  have h1 : traceForm K H L (t α) (t β) = 0 → traceForm K H L (t α) (t γ) ≠ 0 := fun h0 h0' ↦
    hdiag α <| by rw [ht_sum, LinearMap.BilinForm.add_right, h0'] at h0; simpa using h0
  have h2 : traceForm K H L (t α) (t β) = 0 → traceForm K H L (t γ) (t β) ≠ 0 := fun h0 h0' ↦
    hdiag β <| by nth_rw 1 [ht_sum]; rw [LinearMap.BilinForm.add_left, h0, h0', add_zero]
  have h3 : traceForm K H L (t γ) (t β) = 0 → traceForm K H L (t α) (t γ) ≠ 0 := fun h0 h0' ↦
    hdiag γ <| by
      rw [ht_sum, LinearMap.BilinForm.add_right, traceForm_comm K H L (t γ) (t α), h0'] at h0
      simpa using h0
  have hc_of : ∀ θ η : H.root, traceForm K H L (t θ) (t η) ≠ 0 →
      rootCoeff (H := H) B θ = rootCoeff (H := H) B η := fun θ η hnz ↦
    rootCoeff_eq_of_killingForm_coroot_ne_zero hB <| by
      rw [hpair_eq]
      exact mul_ne_zero (mul_ne_zero (rootκ_ne_zero (H := H) θ) (rootκ_ne_zero (H := H) η)) hnz
  have heq : rootCoeff (H := H) B α = rootCoeff (H := H) B β ∧
      rootCoeff (H := H) B γ = rootCoeff (H := H) B β := by
    by_cases hαβ : traceForm K H L (t α) (t β) = 0
    · exact ⟨(hc_of α γ (h1 hαβ)).trans (hc_of γ β (h2 hαβ)), hc_of γ β (h2 hαβ)⟩
    · by_cases hγβ : traceForm K H L (t γ) (t β) = 0
      · exact ⟨hc_of α β hαβ, (hc_of α γ (h3 hγβ)).symm.trans (hc_of α β hαβ)⟩
      · exact ⟨hc_of α β hαβ, hc_of γ β hγβ⟩
  rw [heq.1, heq.2] at hcsum
  exact (mul_eq_zero.mp (by linear_combination hcsum :
    (3 : K) * rootCoeff (H := H) B β = 0)).resolve_left (by norm_num)

private theorem bilin_root_neg_root_eq_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) (β : H.root)
    {x y : L} (hx : x ∈ rootSpace H β.val) (hy : y ∈ rootSpace H (-β.val)) : B x y = 0 := by
  have hc := rootCoeff_eq_zero hH (B := B) hB β
  dsimp only [rootCoeff] at hc
  have hBef : B (rootTriple (H := H) β).val.1 (rootTriple (H := H) β).val.2 = 0 :=
    (div_eq_zero_iff.mp hc).resolve_right (rootκ_ne_zero (H := H) β)
  obtain ⟨a, rfl⟩ := exists_smul_of_mem_rootSpace β.val (H.isNonZero_coe_root β)
    (rootTriple (H := H) β).property.1.e_ne_zero (rootTriple (H := H) β).property.2.1 hx
  obtain ⟨b, rfl⟩ := exists_smul_of_mem_rootSpace (-β.val) (H.isNonZero_coe_root β).neg
    (rootTriple (H := H) β).property.1.f_ne_zero (rootTriple (H := H) β).property.2.2 hy
  rw [B.smul_left, B.smul_right, hBef, mul_zero, mul_zero]

private theorem bilin_cartan_cartan_eq_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) (h₁ h₂ : H) :
    B (h₁ : L) (h₂ : L) = 0 := by
  have htop : (⊤ : LieIdeal K H).toSubmodule ≤
      LinearMap.ker ((B.flip (h₂ : L)).comp H.toSubmodule.subtype) := by
    rw [← biSup_corootSpace_eq_top (K := K) (L := L) (H := H), LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ ?_; rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun hα ↦ ?_
    rw [coe_corootSpace_eq_span_singleton α, Submodule.span_singleton_le_iff_mem,
      LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.BilinForm.flip_apply]
    let θ : H.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
    have hcor := bilin_coroot_cartan hB θ h₂
    rw [rootCoeff_eq_zero hH (B := B) hB θ] at hcor; simpa [hB.symm_eq] using hcor
  have h1 := LinearMap.mem_ker.mp (htop (Submodule.mem_top : h₁ ∈ (⊤ : Submodule K H)))
  rw [LinearMap.comp_apply, LinearMap.BilinForm.flip_apply] at h1; exact h1

private theorem bilin_root_root_eq_zero (hH : 2 ≤ Module.finrank K H)
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) (α γ : H.root)
    {x y : L} (hx : x ∈ rootSpace H α.val) (hy : y ∈ rootSpace H γ.val) : B x y = 0 := by
  by_cases hneg : α = -γ
  · rw [hneg, val_neg_root] at hx; rw [hB.symm_eq]
    exact bilin_root_neg_root_eq_zero hH hB γ hy hx
  · exact bilin_root_root_eq_zero_of_add_ne_zero hH hB hneg hx hy

/-- Every commutative 2-cocycle on a finite-dimensional simple Lie algebra `L` over an
algebraically closed field `K` of characteristic zero vanishes identically whenever `L` admits a
Cartan subalgebra `H` with `2 ≤ Module.finrank K H`. -/
theorem eq_zero_of_isCommutativeTwoCocycle_of_two_le_finrank_cartan
    (hH : 2 ≤ Module.finrank K H) {B : LinearMap.BilinForm K L}
    (hB : B.IsCommutativeTwoCocycle) : B = 0 := by
  have htop : H.toLieSubmodule.toSubmodule ⊔
      ⨆ (α : Weight K H L) (_ : α.IsNonZero), (rootSpace H α).toSubmodule = ⊤ := by
    have h1 := congrArg LieSubmodule.toSubmodule (cartan_sup_iSup_rootSpace_eq_top (K := K) (H :=
      H))
    simpa [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule] using h1
  have hright : ∀ x : L, (∀ h : H, B x (h : L) = 0) →
      (∀ α : H.root, ∀ y ∈ rootSpace H α.val, B x y = 0) → B x = 0 := fun x hxH hxR ↦ by
    rw [← LinearMap.ker_eq_top, ← top_le_iff, ← htop]
    exact sup_le (fun z hz ↦ LinearMap.mem_ker.mpr (hxH ⟨z, hz⟩)) (iSup_le fun α ↦ iSup_le fun hα
      z hz ↦ LinearMap.mem_ker.mpr (hxR ⟨α, by simpa [LieSubalgebra.root] using hα⟩ z hz))
  have hleft : (⊤ : Submodule K L) ≤ LinearMap.ker B := by
    rw [← htop]
    refine sup_le (fun x hx ↦ LinearMap.mem_ker.mpr ?_)
      (iSup_le fun α ↦ iSup_le fun hα x hx ↦ LinearMap.mem_ker.mpr ?_)
    · exact hright x (fun h ↦ bilin_cartan_cartan_eq_zero hH hB ⟨x, hx⟩ h) fun γ y hy ↦ by
        rw [hB.symm_eq x y]; exact bilin_root_cartan_eq_zero hH hB γ hy ⟨x, hx⟩
    · let αr : H.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
      exact hright x (fun h ↦ bilin_root_cartan_eq_zero hH hB αr hx h)
        (fun γ y hy ↦ bilin_root_root_eq_zero hH hB αr γ hx hy)
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp hleft)

end HigherRankVanishing

end LieAlgebra.IsKilling

namespace LieAlgebra.IsSimple

section IntrinsicVanishing

/-- Every commutative 2-cocycle on a finite-dimensional simple Lie algebra `L` over an
algebraically closed field `K` of characteristic zero vanishes identically whenever `L` is not
isomorphic to `SpecialLinear.sl (Fin 2) K`. -/
theorem eq_zero_of_isCommutativeTwoCocycle {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSimple K L] (hnot : IsEmpty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    {B : LinearMap.BilinForm K L} (hB : B.IsCommutativeTwoCocycle) : B = 0 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  let H := LieSubalgebra.engel K x
  have hH : 2 ≤ Module.finrank K H :=
    LieAlgebra.IsKilling.two_le_finrank_cartan_of_isEmpty_lieEquiv_slFinTwo (H := H) hnot
  exact LieAlgebra.IsKilling.eq_zero_of_isCommutativeTwoCocycle_of_two_le_finrank_cartan hH hB

/-- Every symmetric `M`-valued bilinear map on a finite-dimensional simple Lie algebra `L` (over
an algebraically closed field `K` of characteristic zero, `L ≇ sl (Fin 2) K`) satisfying the cyclic
2-cocycle identity `S ⁅a, b⁆ c + S ⁅b, c⁆ a + S ⁅c, a⁆ b = 0` vanishes identically. -/
theorem bilinMap_eq_zero_of_symm_of_cyclic {K L M : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSimple K L] [AddCommGroup M] [Module K M]
    (hnot : IsEmpty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    {S : L →ₗ[K] L →ₗ[K] M} (hsym : ∀ a b : L, S a b = S b a)
    (hcyc : ∀ a b c : L, S ⁅a, b⁆ c + S ⁅b, c⁆ a + S ⁅c, a⁆ b = 0) : S = 0 := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  by_contra hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hne
  let B : LinearMap.BilinForm K L := S.compr₂ f
  have hB : B.IsCommutativeTwoCocycle := by
    refine ⟨LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · simp only [B, LinearMap.compr₂_apply, hsym x y]
    · simp only [B, LinearMap.compr₂_apply, ← map_add, hcyc x y z, map_zero]
  exact hf (LinearMap.BilinForm.congr_fun (eq_zero_of_isCommutativeTwoCocycle hnot hB) a b)

end IntrinsicVanishing

end LieAlgebra.IsSimple
