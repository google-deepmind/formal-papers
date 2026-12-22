module

public import PaperLib.Algebra.Order.HalfSpaceCone
public import PaperLib.Algebra.Order.SimplicialDimensionGroup.Basic

/-!
# Unimodular Union Cones, Dual-Cone Intersections, and Unique State Spaces

This module develops unimodular union cones (`Order.unimodularUnionCone`) attached to sequences of
nonnegative matrices in `GL_n(ℤ)`, identifies them order-isomorphically with constant-rank
simplicial direct limits (`Order.unimodularSimplicialOrderAddMonoidIso`), constructs the nested
Cantor dual-cone intersection (`Order.unimodularDualConeInter`), proves Cantor state existence and
the single-ray unique-state characterization
(`Order.existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray`), and provides the `2 × 2`
hyperbolic Perron–Frobenius golden-ratio unique-state witness.

## Main declarations
- `Order.unimodularCumul`, `Order.unimodularUnionCone`, `Order.unimodularUnionCone_eq_iSup`,
  `Order.isPointed_unimodularUnionCone`, `Order.unimodularStagePullback`,
  `Order.unimodularSimplicialAddEquiv`, `Order.unimodularSimplicialOrderAddMonoidIso`,
  `Order.isDimensionGroup_withCone_unimodularUnionCone`, `Order.isOrderUnit_unimodularUnionCone`
- `Order.unimodularDualConeInter`, `Order.mem_unimodularDualConeInter_iff`,
  `Order.unimodularWeightSeqEquivDualCone`, `Order.dimensionStateUnimodularEquivDualCone`,
  `Order.nonempty_dimensionState_unimodular`, `Order.nonempty_dualConeInter_normalized`,
  `Order.existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray`,
  `Order.stateSpace_unimodular_subsingleton_iff_dualConeInter_eq_ray`
- `Order.hyperbolicUnimodularMatrix`, `Order.unimodularDualConeInter_hyperbolic_eq_ray`,
  `Order.hyperbolicUnimodularWeightSeq`, `Order.existsUnique_dimensionState_hyperbolicUnimodular`,
  `Order.stateSpace_hyperbolicUnimodular_eq_singleton`
-/

@[expose] public section

namespace Order

private lemma transpose_map_mul_inv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (A.val.transpose.map (Int.cast : ℤ → ℝ)) * (((A⁻¹).val.transpose).map Int.cast) = 1 :=
  (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans <| by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma inv_transpose_map_mul {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (((A⁻¹).val.transpose).map (Int.cast : ℤ → ℝ)) * (A.val.transpose.map Int.cast) = 1 :=
  (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans <| by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one

section UnimodularLimits
/-- Cumulative unimodular product `C_k = A_{k-1} ⋯ A_0 ∈ GL (Fin n) ℤ` with `C_0 = 1`. -/
def unimodularCumul {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ
  | 0 => 1 | k + 1 => A k * unimodularCumul A k

/-- At stage `0`, `Order.unimodularCumul A 0` is the identity matrix. -/
@[simp] theorem unimodularCumul_zero {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    unimodularCumul A 0 = 1 := rfl

/-- Step recurrence `unimodularCumul A (k + 1) = A k * unimodularCumul A k`. -/
@[simp] theorem unimodularCumul_succ {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (k : ℕ) : unimodularCumul A (k + 1) = A k * unimodularCumul A k := rfl

/-- For a constant matrix sequence `fun _ ↦ A`, `unimodularCumul` equals `A ^ k`. -/
@[simp] theorem unimodularCumul_const {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) :
    unimodularCumul (fun _ ↦ A) k = A ^ k := by
  induction k with | zero => rfl | succ k ih => rw [unimodularCumul_succ, ih, pow_succ']

/-- The underlying matrix of `Order.unimodularCumul A k` equals the `0`-to-`k` composite
transition matrix `simplicialTransMatrix`. -/
lemma val_unimodularCumul_eq_transMatrix {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) :
    (unimodularCumul A k).val =
      simplicialTransMatrix (fun _ ↦ n) (fun j ↦ (A j).val) 0 k (Nat.zero_le k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [unimodularCumul_succ, Units.val_mul,
      simplicialTransMatrix_succ_of_le _ _ (Nat.zero_le k), ih]

private lemma simplicialTransMatrix_unimodular_eq {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) {i j : ℕ} (hij : i ≤ j) :
    simplicialTransMatrix (fun _ ↦ n) (fun k ↦ (A k).val) i j hij =
      (unimodularCumul A j * (unimodularCumul A i)⁻¹).val := by
  have hmul := simplicialTransMatrix_mul (fun _ ↦ n) (fun k ↦ (A k).val) (Nat.zero_le i) hij
  rw [← val_unimodularCumul_eq_transMatrix A i, ← val_unimodularCumul_eq_transMatrix A j] at hmul
  calc simplicialTransMatrix (fun _ ↦ n) (fun k ↦ (A k).val) i j hij
      = (simplicialTransMatrix (fun _ ↦ n) (fun k ↦ (A k).val) i j hij *
          (unimodularCumul A i).val) * ((unimodularCumul A i)⁻¹).val := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = (unimodularCumul A j * (unimodularCumul A i)⁻¹).val := by rw [hmul, Units.val_mul]

private lemma pullback_transMap_eq {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    {i j : ℕ} (hij : i ≤ j) (x : Fin n → ℤ) :
    (unimodularCumul A j)⁻¹.intPiAddEquiv
      (simplicialTransMap (fun _ ↦ n) (fun k ↦ (A k).val) i j hij x) =
      (unimodularCumul A i)⁻¹.intPiAddEquiv x := by
  rw [simplicialTransMap_apply, simplicialTransMatrix_unimodular_eq A hij,
    Matrix.GeneralLinearGroup.intPiAddEquiv_apply, Matrix.GeneralLinearGroup.intPiAddEquiv_apply,
    Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_left]

/-- Unimodular union cone `P_uni(A) = ⋃_k C_k⁻¹(ℤ_+^n)` on `Fin n → ℤ`. -/
def unimodularUnionCone {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : ∀ k i j, 0 ≤ (A k).val i j) : AddSubmonoid (Fin n → ℤ) where
  carrier := ⋃ k : ℕ, (unimodularCumul A k)⁻¹.intPiAddEquiv ''
    (stdSimplicialCone n : Set (Fin n → ℤ))
  zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, fun _ ↦ le_rfl, map_zero _⟩
  add_mem' {x y} hx hy := by
    obtain ⟨k₁, u₁, hu₁, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k₂, u₂, hu₂, rfl⟩ := Set.mem_iUnion.mp hy
    let k := max k₁ k₂
    have hk₁ : k₁ ≤ k := le_max_left _ _; have hk₂ : k₂ ≤ k := le_max_right _ _
    let v₁ := simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val) k₁ k hk₁ u₁
    let v₂ := simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val) k₂ k hk₂ u₂
    have hv₁ := mulVec_mem_stdSimplicialCone
      (simplicialTransMatrix_nonneg (r := fun _ ↦ n) (M := fun j ↦ (A j).val) hA hk₁) hu₁
    have hv₂ := mulVec_mem_stdSimplicialCone
      (simplicialTransMatrix_nonneg (r := fun _ ↦ n) (M := fun j ↦ (A j).val) hA hk₂) hu₂
    refine Set.mem_iUnion.mpr ⟨k, v₁ + v₂, (stdSimplicialCone n).add_mem hv₁ hv₂, ?_⟩
    rw [map_add, pullback_transMap_eq A hk₁, pullback_transMap_eq A hk₂]

/-- Definitional carrier formula for `Order.unimodularUnionCone`. -/
theorem unimodularUnionCone_def {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : ∀ k i j, 0 ≤ (A k).val i j) :
    (unimodularUnionCone A hA : Set (Fin n → ℤ)) =
      ⋃ k : ℕ, (unimodularCumul A k)⁻¹.intPiAddEquiv ''
        (stdSimplicialCone n : Set (Fin n → ℤ)) := rfl

/-- Membership characterization of `Order.unimodularUnionCone`. -/
@[simp, grind =] theorem mem_unimodularUnionCone_iff {n : ℕ}
    {A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ} {hA : ∀ k i j, 0 ≤ (A k).val i j} {x : Fin n →
        ℤ} :
    x ∈ unimodularUnionCone A hA ↔ ∃ (k : ℕ) (y : Fin n → ℤ), y ∈ stdSimplicialCone n ∧
      (unimodularCumul A k)⁻¹.intPiAddEquiv y = x := by simp [unimodularUnionCone]

/-- Join characterization `unimodularUnionCone A hA = ⨆ k, (stdSimplicialCone n).map (C_k⁻¹)`. -/
theorem unimodularUnionCone_eq_iSup {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : ∀ k i j, 0 ≤ (A k).val i j) :
    unimodularUnionCone A hA =
      ⨆ k : ℕ, (stdSimplicialCone n).map (unimodularCumul A k)⁻¹.intPiAddEquiv.toAddMonoidHom := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun k x ⟨y, hy, hyx⟩ ↦
    mem_unimodularUnionCone_iff.mpr ⟨k, y, hy, hyx⟩)
  obtain ⟨k, y, hy, rfl⟩ := mem_unimodularUnionCone_iff.mp hx
  exact AddSubmonoid.mem_iSup_of_mem k ⟨y, hy, rfl⟩

/-- `Order.unimodularUnionCone A hA` is pointed on `Fin n → ℤ`. -/
theorem isPointed_unimodularUnionCone {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : ∀ k i j, 0 ≤ (A k).val i j) : (unimodularUnionCone A hA).IsPointed := by
  intro x hx hnx
  obtain ⟨k₁, y₁, hy₁, rfl⟩ := mem_unimodularUnionCone_iff.mp hx
  obtain ⟨k₂, y₂, hy₂, heq⟩ := mem_unimodularUnionCone_iff.mp hnx
  let k := max k₁ k₂
  have hk₁ : k₁ ≤ k := le_max_left _ _; have hk₂ : k₂ ≤ k := le_max_right _ _
  set z₁ := simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val) k₁ k hk₁ y₁
  set z₂ := simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val) k₂ k hk₂ y₂
  have hz₁ : z₁ ∈ stdSimplicialCone n := mulVec_mem_stdSimplicialCone
    (simplicialTransMatrix_nonneg (r := fun _ ↦ n) (M := fun j ↦ (A j).val) hA hk₁) hy₁
  have hz₂ : z₂ ∈ stdSimplicialCone n := mulVec_mem_stdSimplicialCone
    (simplicialTransMatrix_nonneg (r := fun _ ↦ n) (M := fun j ↦ (A j).val) hA hk₂) hy₂
  have hsum : (unimodularCumul A k)⁻¹.intPiAddEquiv (z₁ + z₂) = 0 := by
    rw [map_add, pullback_transMap_eq A hk₁, pullback_transMap_eq A hk₂, heq, add_neg_cancel]
  have hz0 := (map_eq_zero_iff _ (unimodularCumul A k)⁻¹.intPiAddEquiv.injective).mp hsum
  have hz₁0 : z₁ = 0 := funext fun i ↦ by
    have h0 := congrFun hz0 i; have a1 := hz₁ i; have a2 := hz₂ i
    simp only [Pi.add_apply, Pi.zero_apply] at h0 ⊢; omega
  calc (unimodularCumul A k₁)⁻¹.intPiAddEquiv y₁
      = (unimodularCumul A k)⁻¹.intPiAddEquiv z₁ := (pullback_transMap_eq A hk₁ y₁).symm
    _ = 0 := by rw [hz₁0, map_zero]

/-- Registered `Fact` instance for `Order.isPointed_unimodularUnionCone`. -/
instance instFactIsPointedUnimodularUnionCone {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : ∀ k i j, 0 ≤ (A k).val i j) : Fact (unimodularUnionCone A hA).IsPointed :=
  ⟨isPointed_unimodularUnionCone A hA⟩

/-- Stage-`k` `ℤ`-linear pullback `x ↦ C_k⁻¹ x`. -/
def unimodularStagePullback {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Matrix.GeneralLinearGroup.toLin (unimodularCumul A k)⁻¹)).toLinearMap

/-- Compatibility of `Order.unimodularStagePullback` along `Order.simplicialTransMap`. -/
lemma unimodularStagePullback_compat {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (i j : ℕ) (hij : i ≤ j) (x : Fin n → ℤ) :
    unimodularStagePullback A j (simplicialTransMap (fun _ ↦ n) (fun k ↦ (A k).val) i j hij x) =
      unimodularStagePullback A i x :=
  pullback_transMap_eq A hij x

private lemma lift_unimodularStagePullback_simplicialOf {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) (x : Fin n → ℤ) :
    DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ)
      (simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val)) (unimodularStagePullback A)
      (unimodularStagePullback_compat A)
      (simplicialOf (fun _ ↦ n) (fun j ↦ (A j).val) k x) =
      (unimodularCumul A k)⁻¹.intPiAddEquiv x := by
  rw [simplicialOf_def]
  exact DirectLimit.Module.lift_of (G := fun _ : ℕ ↦ Fin n → ℤ)
    (f := simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val))
    (unimodularStagePullback A) (unimodularStagePullback_compat A) (i := k) x

/-- Canonical additive isomorphism between the unimodular simplicial direct limit and `ℤⁿ`. -/
noncomputable def unimodularSimplicialAddEquiv {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    SimplicialLimitGroup (fun _ ↦ n) (fun k ↦ (A k).val) ≃+ (Fin n → ℤ) where
  toFun := DirectLimit.Module.lift ℤ ℕ (fun _ ↦ Fin n → ℤ)
    (simplicialTransMap (fun _ ↦ n) (fun j ↦ (A j).val)) (unimodularStagePullback A)
    (unimodularStagePullback_compat A)
  invFun := simplicialOf (fun _ ↦ n) (fun j ↦ (A j).val) 0
  left_inv g := by
    obtain ⟨k, x, rfl⟩ := exists_simplicialOf (fun _ ↦ n) (fun j ↦ (A j).val) g
    rw [lift_unimodularStagePullback_simplicialOf A k x,
      ← simplicialOf_transMap (fun _ ↦ n) (fun j ↦ (A j).val) (Nat.zero_le k)
        ((unimodularCumul A k)⁻¹.intPiAddEquiv x)]
    congr 1
    rw [simplicialTransMap_apply, ← val_unimodularCumul_eq_transMatrix A k,
      Matrix.GeneralLinearGroup.intPiAddEquiv_apply, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec]
  right_inv x := by
    rw [lift_unimodularStagePullback_simplicialOf A 0 x]; simp
  map_add' := map_add _

/-- Action of `Order.unimodularSimplicialAddEquiv` on stage-`k` representatives. -/
@[simp] theorem unimodularSimplicialAddEquiv_simplicialOf {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) (x : Fin n → ℤ) :
    unimodularSimplicialAddEquiv A (simplicialOf (fun _ ↦ n) (fun j ↦ (A j).val) k x) =
      (unimodularCumul A k)⁻¹.intPiAddEquiv x :=
  lift_unimodularStagePullback_simplicialOf A k x

/-- Action of the inverse of `Order.unimodularSimplicialAddEquiv` via stage `0`. -/
@[simp] theorem unimodularSimplicialAddEquiv_symm_apply {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (x : Fin n → ℤ) :
    (unimodularSimplicialAddEquiv A).symm x =
      simplicialOf (fun _ ↦ n) (fun k ↦ (A k).val) 0 x := rfl

/-- Canonical order isomorphism identifying the unimodular simplicial direct limit with
`WithCone (unimodularUnionCone A hA)` via stage pullbacks `x ↦ C_k⁻¹ x`. -/
noncomputable def unimodularSimplicialOrderAddMonoidIso {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j) :
    WithCone (simplicialLimitCone (fun _ ↦ n) (fun k ↦ (A k).val) hA) ≃+o
      WithCone (unimodularUnionCone A hA) :=
  WithCone.orderAddMonoidIsoMk (unimodularSimplicialAddEquiv A) fun g ↦
    ⟨fun hg ↦ by
      obtain ⟨k, y, hy, heq⟩ := mem_unimodularUnionCone_iff.mp hg
      have hg_eq : g = (unimodularSimplicialAddEquiv A).symm
          ((unimodularCumul A k)⁻¹.intPiAddEquiv y) :=
        ((unimodularSimplicialAddEquiv A).symm_apply_eq.mpr heq).symm
      rw [hg_eq, unimodularSimplicialAddEquiv_symm_apply,
        ← simplicialOf_transMap (fun _ ↦ n) (fun j ↦ (A j).val) (Nat.zero_le k)
          ((unimodularCumul A k)⁻¹.intPiAddEquiv y)]
      refine mem_simplicialLimitCone_iff.mpr ⟨k, y, hy, ?_⟩
      congr 1; rw [simplicialTransMap_apply, ← val_unimodularCumul_eq_transMatrix A k,
        Matrix.GeneralLinearGroup.intPiAddEquiv_apply, Matrix.mulVec_mulVec, Units.mul_inv,
        Matrix.one_mulVec],
     fun hg ↦ by
      obtain ⟨k, y, hy, rfl⟩ := mem_simplicialLimitCone_iff.mp hg
      exact mem_unimodularUnionCone_iff.mpr
        ⟨k, y, hy, (unimodularSimplicialAddEquiv_simplicialOf A k y).symm⟩⟩

/-- Unwrapped evaluation formula for `Order.unimodularSimplicialOrderAddMonoidIso`. -/
@[simp] theorem ofCone_unimodularSimplicialOrderAddMonoidIso_apply {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    (k : ℕ) (x : Fin n → ℤ) :
    WithCone.ofCone (unimodularUnionCone A hA)
      (unimodularSimplicialOrderAddMonoidIso A hA
        (simplicialOrderHom (fun _ ↦ n) (fun j ↦ (A j).val) hA k x)) =
      (unimodularCumul A k)⁻¹.intPiAddEquiv x := by
  rw [unimodularSimplicialOrderAddMonoidIso, WithCone.ofCone_orderAddMonoidIsoMk_apply,
    ofCone_simplicialOrderHom_apply, unimodularSimplicialAddEquiv_simplicialOf]

/-- Inverse action of `Order.unimodularSimplicialOrderAddMonoidIso` on `WithCone.toCone`. -/
@[simp] theorem unimodularSimplicialOrderAddMonoidIso_symm_toCone {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    (x : Fin n → ℤ) :
    (unimodularSimplicialOrderAddMonoidIso A hA).symm
      (WithCone.toCone (unimodularUnionCone A hA) x) =
      simplicialOrderHom (fun _ ↦ n) (fun j ↦ (A j).val) hA 0 x := by
  apply (WithCone.ofCone (simplicialLimitCone (fun _ ↦ n) (fun j ↦ (A j).val) hA)).injective
  rw [unimodularSimplicialOrderAddMonoidIso, WithCone.orderAddMonoidIsoMk_symm_toCone,
    WithCone.ofCone_toCone, unimodularSimplicialAddEquiv_symm_apply,
    ofCone_simplicialOrderHom_apply]

/-- When every `A_k ∈ GL (Fin n) ℤ` is nonnegative, `WithCone (unimodularUnionCone A hA)` is a
dimension group. -/
theorem isDimensionGroup_withCone_unimodularUnionCone {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j) :
    IsDimensionGroup (WithCone (unimodularUnionCone A hA)) :=
  (unimodularSimplicialOrderAddMonoidIso A hA).isDimensionGroup_iff.mp
    (isDimensionGroup_withCone_simplicialLimitCone (fun _ ↦ n) (fun k ↦ (A k).val) hA)

private lemma exists_pos_entry_in_row {n : ℕ} (B : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hB : ∀ i j, 0 ≤ B.val i j) (i : Fin n) : ∃ j : Fin n, 1 ≤ B.val i j := by
  by_contra hall; push Not at hall
  have hzero : ∀ j : Fin n, B.val i j = 0 := fun j ↦ by have := hB i j; have := hall j; omega
  have hid := congrFun (congrFun B.val_inv i) i; simp [Matrix.mul_apply, hzero] at hid

/-- Every `u₀ ∈ ℤ_{>0}^n` is an order unit in `WithCone (unimodularUnionCone A hA)`. -/
theorem isOrderUnit_unimodularUnionCone {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : ∀ k i j, 0 ≤ (A k).val i j) {u₀ : Fin n → ℤ} (hu₀ : ∀ i : Fin n, 1 ≤ u₀ i) :
    IsOrderUnit (WithCone.toCone (unimodularUnionCone A hA) u₀) := by
  have himg : unimodularSimplicialOrderAddMonoidIso A hA
      (simplicialOrderHom (fun _ ↦ n) (fun j ↦ (A j).val) hA 0 u₀) =
      WithCone.toCone (unimodularUnionCone A hA) u₀ :=
    (WithCone.ofCone (unimodularUnionCone A hA)).injective (by simp)
  rw [← himg, (unimodularSimplicialOrderAddMonoidIso A hA).isOrderUnit_map_iff]
  exact isOrderUnit_simplicialOf_zero_of_no_zero_row hu₀ fun k i ↦
    exists_pos_entry_in_row (A k) (hA k) i

/-- Nested dual-cone intersection `K*(A) = ⋂_k C_kᵀ(ℝ_+^n) ⊆ Fin n → ℝ`. -/
def unimodularDualConeInter {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Set (Fin n → ℝ) :=
  ⋂ k : ℕ, (fun q : Fin n → ℝ ↦
    ((unimodularCumul A k).val.transpose.map (Int.cast : ℤ → ℝ)).mulVec q) '' {q | ∀ i, 0 ≤ q i}

/-- Definitional formula for `Order.unimodularDualConeInter`. -/
theorem unimodularDualConeInter_def {n : ℕ} (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) :
    unimodularDualConeInter A =
      ⋂ k : ℕ, (fun q : Fin n → ℝ ↦
        ((unimodularCumul A k).val.transpose.map (Int.cast : ℤ → ℝ)).mulVec q) ''
          {q | ∀ i, 0 ≤ q i} := rfl

/-- Coordinatewise characterization of `Order.unimodularDualConeInter`. -/
@[simp, grind =] theorem mem_unimodularDualConeInter_iff {n : ℕ}
    {A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ} {w : Fin n → ℝ} :
    w ∈ unimodularDualConeInter A ↔
      ∀ (k : ℕ) (i : Fin n),
        0 ≤ ((((unimodularCumul A k)⁻¹).val.transpose.map (Int.cast : ℤ → ℝ)).mulVec w) i := by
  simp only [unimodularDualConeInter, Set.mem_iInter, Set.mem_image, Set.mem_ofPred_eq]
  refine forall_congr' fun k ↦ ⟨fun ⟨q, hq, hqw⟩ ↦ ?_, fun hw ↦
    ⟨(((unimodularCumul A k)⁻¹).val.transpose.map Int.cast).mulVec w, hw, ?_⟩⟩
  · rw [← hqw, Matrix.mulVec_mulVec, inv_transpose_map_mul, Matrix.one_mulVec]; exact hq
  · rw [Matrix.mulVec_mulVec, transpose_map_mul_inv, Matrix.one_mulVec]

/-- Bijection between projective weight sequences for `A` and normalized initial vectors in
`K*(A)`. -/
def unimodularWeightSeqEquivDualCone {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (u₀ : Fin n → ℤ) :
    SimplicialWeightSeq (fun _ ↦ n) (fun k ↦ (A k).val) u₀ ≃
      {w : Fin n → ℝ // w ∈ unimodularDualConeInter A ∧ ∑ i, w i * (u₀ i : ℝ) = 1} where
  toFun p := ⟨p.val 0, ⟨Set.mem_iInter.mpr fun k ↦ ⟨p.val k, p.property.1 k,
    val_unimodularCumul_eq_transMatrix A k ▸ weight_transMatrix_mulVec p.property (Nat.zero_le k)⟩,
    p.property.2.2⟩⟩
  invFun w :=
    ⟨fun k ↦ ((((unimodularCumul A k)⁻¹).val.transpose).map (Int.cast : ℤ → ℝ)).mulVec w.val,
      mem_unimodularDualConeInter_iff.mp w.property.1,
      fun k ↦ by
        dsimp only
        rw [unimodularCumul_succ, mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
          show (((A k)⁻¹).val.transpose * ((unimodularCumul A k)⁻¹).val.transpose).map
              (Int.cast : ℤ → ℝ) =
            ((A k)⁻¹).val.transpose.map Int.cast *
              ((unimodularCumul A k)⁻¹).val.transpose.map Int.cast from
            Matrix.map_mul (f := Int.castRingHom ℝ),
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          transpose_map_mul_inv (A k), Matrix.one_mul],
      by
        dsimp only
        rw [unimodularCumul_zero, inv_one, Units.val_one, Matrix.transpose_one,
          Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]
        exact w.property.2⟩
  left_inv p := Subtype.ext (funext fun k ↦ funext fun i ↦ by
    have hk : ((unimodularCumul A k).val.transpose.map (Int.cast : ℤ →
        ℝ)).mulVec (p.val k) = p.val 0 :=
      val_unimodularCumul_eq_transMatrix A k ▸ weight_transMatrix_mulVec p.property (Nat.zero_le k)
    exact congrFun (by rw [← hk, Matrix.mulVec_mulVec, inv_transpose_map_mul, Matrix.one_mulVec] :
      ((((unimodularCumul A k)⁻¹).val.transpose).map (Int.cast : ℤ →
          ℝ)).mulVec (p.val 0) = p.val k) i)
  right_inv w := Subtype.ext (funext fun i ↦ by
    dsimp only
    rw [unimodularCumul_zero, inv_one, Units.val_one, Matrix.transpose_one,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec])

/-- Evaluation at stage `0` identifies normalized states on `WithCone (unimodularUnionCone A hA)`
bijectively with `{w ∈ K*(A) | ⟨w, u₀⟩ = 1}`. -/
noncomputable def dimensionStateUnimodularEquivDualCone {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    (u₀ : Fin n → ℤ) :
    DimensionState (WithCone.toCone (unimodularUnionCone A hA) u₀) ≃
      {w : Fin n → ℝ // w ∈ unimodularDualConeInter A ∧ ∑ i : Fin n, w i * (u₀ i : ℝ) = 1} :=
  (DimensionState.congr (unimodularSimplicialOrderAddMonoidIso A hA)
    ((WithCone.ofCone (unimodularUnionCone A hA)).injective (by simp))).trans
    ((dimensionStateSimplicialEquivWeightSeq (fun _ ↦ n) (fun k ↦ (A k).val) hA u₀).trans
      (unimodularWeightSeqEquivDualCone A u₀))

/-- Underlying initial weight vector of `Order.unimodularWeightSeqEquivDualCone A u₀ p`. -/
@[simp] theorem unimodularWeightSeqEquivDualCone_apply {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (u₀ : Fin n → ℤ)
    (p : SimplicialWeightSeq (fun _ ↦ n) (fun k ↦ (A k).val) u₀) :
    (unimodularWeightSeqEquivDualCone A u₀ p : Fin n → ℝ) = p.val 0 := rfl

/-- Stage-`0` vector of `(Order.unimodularWeightSeqEquivDualCone A u₀).symm w`. -/
@[simp] theorem unimodularWeightSeqEquivDualCone_symm_zero {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (u₀ : Fin n → ℤ)
    (w : {w : Fin n → ℝ // w ∈ unimodularDualConeInter A ∧ ∑ i, w i * (u₀ i : ℝ) = 1}) :
    ((unimodularWeightSeqEquivDualCone A u₀).symm w).val 0 = w.val := by
  change ((((unimodularCumul A 0)⁻¹).val.transpose).map (Int.cast : ℤ → ℝ)).mulVec w.val = w.val
  rw [unimodularCumul_zero, inv_one, Units.val_one, Matrix.transpose_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]

/-- Coordinate evaluation of `Order.dimensionStateUnimodularEquivDualCone`. -/
@[simp] theorem coe_dimensionStateUnimodularEquivDualCone_apply {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    (u₀ : Fin n → ℤ) (s : DimensionState (WithCone.toCone (unimodularUnionCone A hA) u₀))
    (i : Fin n) :
    (dimensionStateUnimodularEquivDualCone A hA u₀ s : Fin n → ℝ) i =
      s.val (WithCone.toCone (unimodularUnionCone A hA) (Pi.single i 1)) := by
  rw [dimensionStateUnimodularEquivDualCone, Equiv.trans_apply, Equiv.trans_apply,
    unimodularWeightSeqEquivDualCone_apply, dimensionStateSimplicialEquivWeightSeq_apply,
    DimensionState.congr_apply]
  have heq : unimodularSimplicialOrderAddMonoidIso A hA
      (simplicialOrderHom (fun _ ↦ n) (fun k ↦ (A k).val) hA 0 (Pi.single i 1)) =
      WithCone.toCone (unimodularUnionCone A hA) (Pi.single i 1) :=
    (WithCone.ofCone (unimodularUnionCone A hA)).injective (by simp)
  exact congrArg s.val heq

/-- Evaluation of the inverse of `Order.dimensionStateUnimodularEquivDualCone` on `WithCone.toCone`.
-/
@[simp] theorem dimensionStateUnimodularEquivDualCone_symm_toCone {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    (u₀ : Fin n → ℤ)
    (w : {w : Fin n → ℝ // w ∈ unimodularDualConeInter A ∧ ∑ i : Fin n, w i * (u₀ i : ℝ) = 1})
    (x : Fin n → ℤ) :
    ((dimensionStateUnimodularEquivDualCone A hA u₀).symm w).val
        (WithCone.toCone (unimodularUnionCone A hA) x) = ∑ i, (x i : ℝ) * w.val i := by
  rw [dimensionStateUnimodularEquivDualCone, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    DimensionState.congr_symm_apply, unimodularSimplicialOrderAddMonoidIso_symm_toCone,
    dimensionStateSimplicialEquivWeightSeq_symm_apply, unimodularWeightSeqEquivDualCone_symm_zero]

/-- When `0 < n`, every `A_k ∈ GL (Fin n) ℤ` is nonnegative, and `u₀ ∈ ℤ_{>0}^n`,
`WithCone (unimodularUnionCone A hA)` admits a normalized state via Cantor's theorem. -/
theorem nonempty_dimensionState_unimodular {n : ℕ} (hn : 0 < n)
    {A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ} (hA : ∀ k i j, 0 ≤ (A k).val i j)
    {u₀ : Fin n → ℤ} (hu₀ : ∀ i : Fin n, 1 ≤ u₀ i) :
    Nonempty (DimensionState (WithCone.toCone (unimodularUnionCone A hA) u₀)) := by
  let t : ℕ → Set (Fin n → ℝ) := fun k ↦
    {w | (∀ i, 0 ≤ ((((unimodularCumul A k)⁻¹).val.transpose.map (Int.cast : ℤ → ℝ)).mulVec w) i) ∧
      ∑ i, w i * (u₀ i : ℝ) = 1}
  have ht_anti : ∀ k, t (k + 1) ⊆ t k := fun k w ⟨hw_nn, hw_u⟩ ↦ ⟨fun i ↦ by
    have hstep : ((((unimodularCumul A k)⁻¹).val.transpose).map (Int.cast : ℤ → ℝ)).mulVec w =
        (((A k).val.transpose).map Int.cast).mulVec
          (((((unimodularCumul A (k + 1))⁻¹).val.transpose).map Int.cast).mulVec w) := by
      rw [unimodularCumul_succ, mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
        show (((A k)⁻¹).val.transpose * ((unimodularCumul A k)⁻¹).val.transpose).map
            (Int.cast : ℤ → ℝ) =
          ((A k)⁻¹).val.transpose.map Int.cast *
            ((unimodularCumul A k)⁻¹).val.transpose.map Int.cast from
          Matrix.map_mul (f := Int.castRingHom ℝ),
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        transpose_map_mul_inv (A k), Matrix.one_mul]
    rw [hstep]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Int.cast_nonneg_iff.mpr (hA k j i)) (hw_nn j),
    hw_u⟩
  have ht_ne : ∀ k, (t k).Nonempty := fun k ↦ by
    let i₀ : Fin n := ⟨0, hn⟩; let Ck := unimodularCumul A k
    have hCk_nn : ∀ a b, 0 ≤ Ck.val a b := val_unimodularCumul_eq_transMatrix A k ▸
      simplicialTransMatrix_nonneg (r := fun _ ↦ n) (M := fun j ↦ (A j).val) hA (Nat.zero_le k)
    obtain ⟨j₀, hj₀⟩ := exists_pos_entry_in_row Ck hCk_nn i₀
    let dk : Fin n → ℤ := Ck.val.mulVec u₀
    have hdk_pos : 0 < (dk i₀ : ℝ) := by
      have hge : 1 ≤ dk i₀ := (by have := hu₀ j₀; nlinarith : 1 ≤ Ck.val i₀ j₀ * u₀ j₀).trans
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hCk_nn i₀ j) (zero_le_one.trans (hu₀ j)))
          (Finset.mem_univ j₀))
      exact_mod_cast zero_lt_one.trans_le hge
    let q : Fin n → ℝ := Pi.single i₀ (1 / (dk i₀ : ℝ))
    refine ⟨(Ck.val.transpose.map Int.cast).mulVec q, fun i ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, inv_transpose_map_mul, Matrix.one_mulVec]
      by_cases hi : i = i₀ <;> simp [q, hi, hdk_pos.le]
    · have hswap : ∑ i : Fin n, ((Ck.val.transpose.map Int.cast).mulVec q) i * (u₀ i : ℝ) =
          ∑ j : Fin n, q j * (dk j : ℝ) := by
        dsimp only [dk, Matrix.mulVec, dotProduct]
        simp only [Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Int.cast_sum,
          Int.cast_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hswap, Finset.sum_eq_single i₀]
      · dsimp [q]; rw [Pi.single_eq_same, one_div_mul_cancel hdk_pos.ne']
      · intro j _ hji; simp [q, Pi.single_eq_of_ne hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  have ht_cl : ∀ k, IsClosed (t k) := fun k ↦ by
    have heq : t k = (⋂ i, {w | 0 ≤ ((((unimodularCumul A k)⁻¹).val.transpose.map
        (Int.cast : ℤ → ℝ)).mulVec w) i}) ∩ {w | ∑ i, w i * (u₀ i : ℝ) = 1} := by ext; simp [t]
    rw [heq]; refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const ?_)
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
        continuous_const)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have ht0_cp : IsCompact (t 0) := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) (ht_cl 0)
    fun w ⟨hw0, hw_u⟩ i _ ↦ by
      have hwi : 0 ≤ w i := by
        simpa [Matrix.map_one _ Int.cast_zero Int.cast_one] using hw0 i
      have hd1 : (1 : ℝ) ≤ u₀ i := by exact_mod_cast hu₀ i
      exact ⟨hwi, (by nlinarith : w i ≤ w i * u₀ i).trans ((Finset.single_le_sum
        (f := fun j ↦ w j * (u₀ j : ℝ)) (fun j _ ↦ mul_nonneg
          (by simpa [Matrix.map_one _ Int.cast_zero Int.cast_one] using hw0 j)
          (Int.cast_nonneg_iff.mpr (zero_le_one.trans (hu₀ j))))
        (Finset.mem_univ i)).trans_eq hw_u)⟩
  obtain ⟨w, hw⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t ht_anti ht_ne ht0_cp ht_cl
  rw [Set.mem_iInter] at hw
  exact ⟨(dimensionStateUnimodularEquivDualCone A hA u₀).symm
    ⟨w, mem_unimodularDualConeInter_iff.mpr fun k i ↦ (hw k).1 i, (hw 0).2⟩⟩

/-- Cantor nonemptiness of `{w ∈ K*(A) | ⟨w, u₀⟩ = 1}` for `0 < n`, `A_k ≥ 0`, `u₀ ∈ ℤ_{>0}^n`. -/
theorem nonempty_dualConeInter_normalized {n : ℕ} (hn : 0 < n)
    {A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ} (hA : ∀ k i j, 0 ≤ (A k).val i j)
    {u₀ : Fin n → ℤ} (hu₀ : ∀ i : Fin n, 1 ≤ u₀ i) :
    ({w : Fin n → ℝ |
      w ∈ unimodularDualConeInter A ∧ ∑ i : Fin n, w i * (u₀ i : ℝ) = 1}).Nonempty := by
  obtain ⟨s⟩ := nonempty_dimensionState_unimodular hn hA hu₀
  exact ⟨(dimensionStateUnimodularEquivDualCone A hA u₀ s).val,
    (dimensionStateUnimodularEquivDualCone A hA u₀ s).property⟩

/-- Single-ray characterization of unique normalized states on `WithCone (unimodularUnionCone A hA)`
with `u₀ ∈ ℤ_{>0}^n`. -/
theorem existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray {n : ℕ}
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    {u₀ : Fin n → ℤ} (hu₀ : ∀ i : Fin n, 1 ≤ u₀ i) :
    (∃! s : DimensionState (WithCone.toCone (unimodularUnionCone A hA) u₀), s = s) ↔
      ∃ v : Fin n → ℝ, v ≠ 0 ∧
        unimodularDualConeInter A = {w : Fin n → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • v} := by
  have hE := (dimensionStateUnimodularEquivDualCone A hA u₀).existsUnique_congr
    (p := fun s ↦ s = s) (q := fun _ ↦ True) (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩)
  rw [hE]
  have hnn : ∀ {w : Fin n → ℝ}, w ∈ unimodularDualConeInter A → ∀ i, 0 ≤ w i :=
    fun {w} hw i ↦ by
      simpa [Matrix.map_one _ Int.cast_zero Int.cast_one] using
        (mem_unimodularDualConeInter_iff.mp hw) 0 i
  have hsmul : ∀ {w : Fin n → ℝ}, w ∈ unimodularDualConeInter A → ∀ {c : ℝ}, 0 ≤ c →
      c • w ∈ unimodularDualConeInter A :=
    fun {w} hw {c} hc ↦ mem_unimodularDualConeInter_iff.mpr fun k i ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc ((mem_unimodularDualConeInter_iff.mp hw) k i)
  have hpos_of_ne : ∀ {w : Fin n → ℝ}, w ∈ unimodularDualConeInter A → w ≠ 0 →
      0 < ∑ i, w i * (u₀ i : ℝ) := fun {w} hw hne ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hd0 : (1 : ℝ) ≤ u₀ i₀ := by exact_mod_cast hu₀ i₀
    exact (mul_pos (lt_of_le_of_ne (hnn hw i₀) (Ne.symm hi₀)) (zero_lt_one.trans_le hd0)).trans_le
      (Finset.single_le_sum (f := fun i ↦ w i * (u₀ i : ℝ))
        (fun i _ ↦ mul_nonneg (hnn hw i) (Int.cast_nonneg_iff.mpr (zero_le_one.trans (hu₀ i))))
        (Finset.mem_univ i₀))
  have hnorm : ∀ u : Fin n → ℝ, 0 < ∑ i, u i * (u₀ i : ℝ) →
      ∑ i, ((1 / ∑ j, u j * (u₀ j : ℝ)) • u) i * (u₀ i : ℝ) = 1 := fun u hu ↦ by
    set γ := ∑ j, u j * (u₀ j : ℝ)
    have hs : ∑ i, (1 / γ * u i) * (u₀ i : ℝ) = (1 / γ) * γ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hs, one_div_mul_cancel hu.ne']
  refine ⟨fun ⟨⟨v, hv_in, hv_u⟩, _, huniq⟩ ↦ ⟨v, fun h0 ↦ by simp [h0] at hv_u, ?_⟩,
    fun ⟨v, hv_ne, hray⟩ ↦ ?_⟩
  · ext w; refine ⟨fun hw ↦ ?_, fun ⟨c, hc, hcw⟩ ↦ hcw ▸ hsmul hv_in hc⟩
    by_cases hw0 : w = 0; · exact ⟨0, le_rfl, by simp [hw0]⟩
    have hβ := hpos_of_ne hw hw0; set β := ∑ i, w i * (u₀ i : ℝ)
    have heq : (1 / β) • w = v := congrArg Subtype.val
      (huniq ⟨(1 / β) • w, hsmul hw (one_div_nonneg.mpr hβ.le), hnorm w hβ⟩ trivial)
    exact ⟨β, hβ.le, by rw [← heq, smul_smul, mul_one_div_cancel hβ.ne', one_smul]⟩
  · have hv_m : v ∈ unimodularDualConeInter A := hray ▸ ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
    have hα := hpos_of_ne hv_m hv_ne; set α := ∑ i, v i * (u₀ i : ℝ)
    refine ⟨⟨(1 / α) • v, hsmul hv_m (one_div_nonneg.mpr hα.le), hnorm v hα⟩, trivial, ?_⟩
    rintro ⟨w, hw_m, hw_u⟩ -; obtain ⟨c, _, rfl⟩ := hray ▸ hw_m
    have hc : c * α = 1 := by
      rw [← hw_u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact Subtype.ext (congrArg (· • v) (eq_one_div_of_mul_eq_one_left hc))

/-- Single-ray characterization of `Order.stateSpace` subsingleton on `unimodularUnionCone`. -/
theorem stateSpace_unimodular_subsingleton_iff_dualConeInter_eq_ray {n : ℕ} (hn : 0 < n)
    (A : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ) (hA : ∀ k i j, 0 ≤ (A k).val i j)
    {u₀ : Fin n → ℤ} (hu₀ : ∀ i : Fin n, 1 ≤ u₀ i) :
    (stateSpace (WithCone.toCone (unimodularUnionCone A hA) u₀)).Subsingleton ↔
      ∃ v : Fin n → ℝ, v ≠ 0 ∧
        unimodularDualConeInter A = {w : Fin n → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • v} := by
  rw [← existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray A hA hu₀]
  obtain ⟨s₀⟩ := nonempty_dimensionState_unimodular hn hA hu₀
  let E := dimensionStateEquivStateSpace (WithCone.toCone (unimodularUnionCone A hA) u₀)
  exact ⟨fun hsub ↦ ⟨s₀, rfl, fun s _ ↦ E.injective (Subtype.ext (hsub (E s).property
      (E s₀).property))⟩,
    fun ⟨s, _, huniq⟩ f₁ hf₁ f₂ hf₂ ↦ congrArg Subtype.val
      (E.symm.injective ((huniq (E.symm ⟨f₁, hf₁⟩) rfl).trans
        (huniq (E.symm ⟨f₂, hf₂⟩) rfl).symm))⟩

/-- The symmetric hyperbolic unimodular matrix `((2, 1), (1, 1)) ∈ GL (Fin 2) ℤ`. -/
def hyperbolicUnimodularMatrix : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying integer matrix of `Order.hyperbolicUnimodularMatrix`. -/
@[simp] theorem hyperbolicUnimodularMatrix_val :
    hyperbolicUnimodularMatrix.val =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else 1) := rfl

/-- Every entry of `Order.hyperbolicUnimodularMatrix` is nonnegative. -/
theorem hyperbolicUnimodularMatrix_nonneg (i j : Fin 2) :
    0 ≤ hyperbolicUnimodularMatrix.val i j := by
  fin_cases i <;> fin_cases j <;> simp [hyperbolicUnimodularMatrix]

/-- `Order.hyperbolicUnimodularMatrix` is not the identity matrix in `GL (Fin 2) ℤ`. -/
theorem hyperbolicUnimodularMatrix_ne_one : hyperbolicUnimodularMatrix ≠ 1 := fun h ↦ by
  have h00 : hyperbolicUnimodularMatrix.val 0 0 =
      (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).val 0 0 := by rw [h]
  simp [hyperbolicUnimodularMatrix] at h00

private lemma inv_transpose_pow_map {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) :
    (((A ^ k)⁻¹).val.transpose.map (Int.cast : ℤ → ℝ)) =
      ((A⁻¹).val.transpose.map (Int.cast : ℤ → ℝ)) ^ k := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
      show (((A ^ k)⁻¹).val.transpose * (A⁻¹).val.transpose).map (Int.cast : ℤ → ℝ) =
        ((A ^ k)⁻¹).val.transpose.map Int.cast * (A⁻¹).val.transpose.map Int.cast from
        Matrix.map_mul (f := Int.castRingHom ℝ),
      ih, pow_succ]

/-- For the stationary hyperbolic matrix `A = ((2, 1), (1, 1))`, `K*(A)` equals the golden-ratio
ray `ℝ_{≥0} ((1 + √5)/2, 1)`. -/
theorem unimodularDualConeInter_hyperbolic_eq_ray :
    unimodularDualConeInter (fun _ ↦ hyperbolicUnimodularMatrix) =
      {w : Fin 2 → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • ![(1 + Real.sqrt 5) / 2, 1]} := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2; set lam : ℝ := (3 + Real.sqrt 5) / 2
  set Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
    (hyperbolicUnimodularMatrix⁻¹).val.transpose.map (Int.cast : ℤ → ℝ)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hlam_gt : 1 < lam := by
    have h5 : (2 : ℝ) < Real.sqrt 5 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [lam]; linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt; have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hplus1 : Ainv.mulVec ![φ, 1] = lam⁻¹ • ![φ, 1] := by
    ext i; fin_cases i <;> apply mul_left_cancel₀ hlam_ne <;>
      simp only [Ainv, hyperbolicUnimodularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.map_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    · rw [mul_inv_cancel_left₀ hlam_ne]; dsimp [φ, lam]; norm_num
      linear_combination (1 / 4 : ℝ) * hsq
    · rw [mul_inv_cancel₀ hlam_ne]; dsimp [φ, lam]; norm_num
      linear_combination -(1 / 4 : ℝ) * hsq
  have hminus1 : Ainv.mulVec ![1, -φ] = lam • ![1, -φ] := by
    ext i; fin_cases i <;>
      simp only [Ainv, hyperbolicUnimodularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.map_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    · dsimp [φ, lam]; norm_num; ring
    · dsimp [φ, lam]; norm_num; linear_combination (1 / 4 : ℝ) * hsq
  have hpow : ∀ {v : Fin 2 → ℝ} {μ : ℝ}, Ainv.mulVec v = μ • v →
      ∀ k : ℕ, (Ainv ^ k).mulVec v = (μ ^ k) • v := fun hv k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  have hpow_plus := hpow hplus1; have hpow_minus := hpow hminus1
  ext w; rw [mem_unimodularDualConeInter_iff]
  simp only [unimodularCumul_const, inv_transpose_pow_map, Set.mem_ofPred_eq]
  change (∀ (k : ℕ) (i : Fin 2), 0 ≤ ((Ainv ^ k).mulVec w) i) ↔ ∃ c : ℝ, 0 ≤ c ∧ w = c • ![φ, 1]
  refine ⟨fun hw ↦ ?_, fun ⟨c, hc, hcw⟩ k i ↦ ?_⟩
  · set d : ℝ := φ ^ 2 + 1; have hd_ne : d ≠ 0 := by positivity
    set α : ℝ := (φ * w 0 + w 1) / d; set β : ℝ := (w 0 - φ * w 1) / d
    have hw_eq : w = α • ![φ, 1] + β • ![1, -φ] := by
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] <;>
        (dsimp [α, β, d]; field_simp [hd_ne]; ring)
    have hinv_le : ∀ k : ℕ, |α * lam⁻¹ ^ k| ≤ |α| := fun k ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam_pos.le) k)]
      exact mul_le_of_le_one_right (abs_nonneg α)
        (pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) (inv_le_one_of_one_le₀ hlam_gt.le))
    have hβ0 : β = 0 := by
      by_contra hβ_ne; rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
      · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|α| * φ / (-β)) hlam_gt
        have h2 := (div_lt_iff₀ (neg_pos.mpr hβ_neg)).mp hk
        have h3 : α * (lam⁻¹ ^ k * φ) ≤ |α| * φ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hinv_le k)) hφ_pos.le
        have hk0 : 0 ≤ ((Ainv ^ k).mulVec w) 0 := hw k 0
        rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hpow_plus,
          hpow_minus] at hk0
        change 0 ≤ α * (lam⁻¹ ^ k * φ) + β * (lam ^ k * 1) at hk0; linarith
      · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|α| / (β * φ)) hlam_gt
        have h2 := (div_lt_iff₀ (mul_pos hβ_pos hφ_pos)).mp hk
        have h3 : α * (lam⁻¹ ^ k * 1) ≤ |α| := by
          rw [mul_one]; exact (le_abs_self _).trans (hinv_le k)
        have hk1 : 0 ≤ ((Ainv ^ k).mulVec w) 1 := hw k 1
        rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hpow_plus,
          hpow_minus] at hk1
        change 0 ≤ α * (lam⁻¹ ^ k * 1) + β * (lam ^ k * -φ) at hk1; linarith
    have hw_s : w = α • ![φ, 1] := by rw [hw_eq, hβ0, zero_smul, add_zero]
    exact ⟨α, by have h := hw 0 1; rw [hw_s, pow_zero, Matrix.one_mulVec] at h; simpa using h, hw_s⟩
  · subst hcw; rw [Matrix.mulVec_smul, hpow_plus]
    have hnn : 0 ≤ lam⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hlam_pos.le) k
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    · exact mul_nonneg hc (mul_nonneg hnn hφ_pos.le)
    · exact mul_nonneg hc hnn

/-- Explicit Perron–Frobenius projective weight sequence
`w_k = ((3 + √5)/2)^{-(k+1)} ((1 + √5)/2, 1)` for `A = ((2, 1), (1, 1))` and `u₀ = (1, 1)`. -/
noncomputable def hyperbolicUnimodularWeightSeq :
    SimplicialWeightSeq (fun _ ↦ 2) (fun _ ↦ hyperbolicUnimodularMatrix.val) ![1, 1] :=
  ⟨fun k ↦ ((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) • ![(1 + Real.sqrt 5) / 2, 1], by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hlam_ne : (3 + Real.sqrt 5) / 2 ≠ 0 := by positivity
    refine ⟨fun k i ↦ ?_, fun k ↦ funext fun i ↦ ?_, ?_⟩
    · have hpow : 0 ≤ ((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) := by positivity
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      · exact mul_nonneg hpow (by positivity)
      · exact hpow
    · fin_cases i
      · simp only [hyperbolicUnimodularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, Fin.zero_eta,
          Fin.isValue, and_self, ↓reduceIte, one_ne_zero, false_and, Int.cast_ofNat, Int.cast_one,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [pow_succ _ (k + 1), show (2 : ℝ) *
            (((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) * ((3 + Real.sqrt 5) / 2)⁻¹ *
              ((1 + Real.sqrt 5) / 2)) +
            1 * (((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) * ((3 + Real.sqrt 5) / 2)⁻¹ * 1) =
            ((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) *
              (((3 + Real.sqrt 5) / 2)⁻¹ * (2 * ((1 + Real.sqrt 5) / 2) + 1)) by ring,
          show 2 * ((1 + Real.sqrt 5) / 2) + 1 =
            ((3 + Real.sqrt 5) / 2) * ((1 + Real.sqrt 5) / 2) by
              linear_combination -(1 / 4 : ℝ) * hsq, inv_mul_cancel_left₀ hlam_ne]
      · simp only [hyperbolicUnimodularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, Fin.mk_one,
          Fin.isValue, and_false, ↓reduceIte, one_ne_zero, Int.cast_one,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [pow_succ _ (k + 1), show (1 : ℝ) *
            (((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) * ((3 + Real.sqrt 5) / 2)⁻¹ *
              ((1 + Real.sqrt 5) / 2)) +
            1 * (((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) * ((3 + Real.sqrt 5) / 2)⁻¹ * 1) =
            ((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) *
              (((3 + Real.sqrt 5) / 2)⁻¹ * ((3 + Real.sqrt 5) / 2)) by ring,
          inv_mul_cancel₀ hlam_ne, mul_one]
    · simp only [Fin.sum_univ_two, zero_add, pow_one, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, mul_one]
      rw [show ((3 + Real.sqrt 5) / 2)⁻¹ * ((1 + Real.sqrt 5) / 2) + ((3 + Real.sqrt 5) / 2)⁻¹ =
        ((3 + Real.sqrt 5) / 2)⁻¹ * ((3 + Real.sqrt 5) / 2) by ring, inv_mul_cancel₀ hlam_ne]⟩

/-- Stage-`k` value of `Order.hyperbolicUnimodularWeightSeq`. -/
@[simp] theorem hyperbolicUnimodularWeightSeq_apply (k : ℕ) :
    hyperbolicUnimodularWeightSeq.val k =
      ((3 + Real.sqrt 5) / 2)⁻¹ ^ (k + 1) • ![(1 + Real.sqrt 5) / 2, 1] := rfl

/-- The stationary hyperbolic unimodular cone `(ℤ², ⋃_k A^{-k}(ℤ_+²), (1, 1))` admits a unique
normalized state. -/
theorem existsUnique_dimensionState_hyperbolicUnimodular :
    ∃! s : DimensionState
      (WithCone.toCone (unimodularUnionCone (fun _ ↦ hyperbolicUnimodularMatrix)
        (fun _ ↦ hyperbolicUnimodularMatrix_nonneg)) ![1, 1]), s = s := by
  rw [existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray
    (fun _ ↦ hyperbolicUnimodularMatrix) (fun _ ↦ hyperbolicUnimodularMatrix_nonneg)
    (fun i ↦ by fin_cases i <;> decide)]
  exact ⟨![(1 + Real.sqrt 5) / 2, 1], fun h0 ↦ by have h1 := congrFun h0 1; norm_num at h1,
    unimodularDualConeInter_hyperbolic_eq_ray⟩

/-- Explicit singleton formula for `Order.stateSpace` of the stationary hyperbolic unimodular cone
at `u₀ = (1, 1)`. -/
theorem stateSpace_hyperbolicUnimodular_eq_singleton :
    stateSpace (WithCone.toCone (unimodularUnionCone (fun _ ↦ hyperbolicUnimodularMatrix)
      (fun _ ↦ hyperbolicUnimodularMatrix_nonneg)) ![1, 1]) =
      {fun x ↦ ∑ i : Fin 2,
        (WithCone.ofCone (unimodularUnionCone (fun _ ↦ hyperbolicUnimodularMatrix)
          (fun _ ↦ hyperbolicUnimodularMatrix_nonneg)) x i : ℝ) *
          (hyperbolicUnimodularWeightSeq.val 0 i)} := by
  let C := unimodularUnionCone (fun _ ↦ hyperbolicUnimodularMatrix)
    (fun _ ↦ hyperbolicUnimodularMatrix_nonneg)
  let s₀ := (dimensionStateUnimodularEquivDualCone (fun _ ↦ hyperbolicUnimodularMatrix)
    (fun _ ↦ hyperbolicUnimodularMatrix_nonneg) ![1, 1]).symm
    (unimodularWeightSeqEquivDualCone (fun _ ↦ hyperbolicUnimodularMatrix) ![1, 1]
      hyperbolicUnimodularWeightSeq)
  have hs₀ : (⇑s₀.val : WithCone C → ℝ) =
      fun x ↦ ∑ i : Fin 2, (WithCone.ofCone C x i : ℝ) * (hyperbolicUnimodularWeightSeq.val 0 i) :=
    funext fun x ↦ by
      conv_lhs => rw [(WithCone.toCone_ofCone C x).symm]
      exact dimensionStateUnimodularEquivDualCone_symm_toCone (fun _ ↦ hyperbolicUnimodularMatrix)
        (fun _ ↦ hyperbolicUnimodularMatrix_nonneg) ![1, 1] _ (WithCone.ofCone C x)
  ext f; simp only [mem_stateSpace_iff, Set.mem_singleton_iff]
  obtain ⟨_, _, huniq⟩ := existsUnique_dimensionState_hyperbolicUnimodular
  exact ⟨fun ⟨s, hsu, hsf⟩ ↦ hsf ▸ (congrArg (fun t : DimensionState _ ↦ (t.val : WithCone C → ℝ))
      ((huniq ⟨s, hsu⟩ rfl).trans (huniq s₀ rfl).symm)).trans hs₀,
    fun hf ↦ ⟨s₀.val, s₀.property, hs₀.trans hf.symm⟩⟩
end UnimodularLimits

end Order
