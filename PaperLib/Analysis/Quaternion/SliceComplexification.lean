module

public import PaperLib.Analysis.Quaternion.SSpectrum
public import Mathlib.Analysis.Complex.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Complex Sliceification of Right Quaternionic Banach Spaces

For any imaginary unit $I \in \mathbb{S} \subseteq \mathbb{H}$, restricting the right
$\mathbb{H}$-action of a right quaternionic Banach space $V$ along the slice embedding
$\iota_I : \mathbb{C} \hookrightarrow \mathbb{H}$ equips a wrapper type
`Quaternion.SliceComplex I V` with a canonical complex Banach space structure (`NormedSpace ℂ`,
`CompleteSpace`), avoiding any typeclass diamond with `Module ℍᵐᵒᵖ V`.

Choosing an orthogonal imaginary unit $J \in \mathbb{S}$ with $\langle I, J \rangle = 0$ induces
the conjugate-$\mathbb{C}$-linear bounded operator `Quaternion.SliceComplex.conjJ` satisfying
$R_J^2 = -\mathrm{id}$. A bounded $\mathbb{C}$-linear operator on `SliceComplex I V` arises from
a bounded right $\mathbb{H}$-linear operator on $V$ precisely when it commutes with $R_J$,
yielding:

1. An injective $\mathbb{R}$-algebra homomorphism `Quaternion.SliceComplex.liftAlgHom` from
   $V \to_L[\mathbb{H}^{\mathrm{op}}] V$ into `SliceComplex I V →L[ℂ] SliceComplex I V`,
   preserving invertibility (`isUnit_liftCLM_iff`).
2. The quadratic $S$-pencil factorization
   $(Q_{\iota_I(z)}(A))_I = (A_I - z\,\mathrm{id})(A_I - \bar{z}\,\mathrm{id})$ and the
   fundamental spectral slice equivalence `Quaternion.mem_sSpectrum_sliceEmbed_iff`:
   $\iota_I(z) \in \sigma_S(A) \iff z \in \sigma_{\mathbb{C}}(A_I)$.
3. Nonemptiness (`Quaternion.sSpectrum_nonempty_clm` for nontrivial $V$), openness of the
   $S$-resolvent set, and closedness/compactness of $\sigma_S(A)$ in
   $V \to_L[\mathbb{H}^{\mathrm{op}}] V$ via realification to $V \to_L[\mathbb{R}] V$.

## Main declarations

- `Quaternion.SliceComplex`: complex slice wrapper over an imaginary unit $I \in \mathbb{S}$.
- `Quaternion.SliceComplex.equivR`: canonical real linear isometry `SliceComplex I V ≃ₗᵢ[ℝ] V`.
- `Quaternion.SliceComplex.liftCLM`, `Quaternion.SliceComplex.liftAlgHom`: slice complexification
  of bounded right quaternionic linear operators.
- `Quaternion.SliceComplex.conjJ`, `Quaternion.SliceComplex.exists_liftCLM_iff_commute_conjJ`:
  orthogonal slice conjugation $v \mapsto v \cdot J$ characterizing right $\mathbb{H}$-linearity.
- `Quaternion.isUnit_liftCLM_iff`, `Quaternion.liftCLM_sQuadraticPencil`,
  `Quaternion.mem_sSpectrum_sliceEmbed_iff`: spectral slice equivalence.
- `Quaternion.sSpectrum_eq_sSpectrum_restrictScalars`, `Quaternion.isOpen_sResolventSet_clm`,
  `Quaternion.isClosed_sSpectrum_clm`, `Quaternion.isCompact_sSpectrum_clm`,
  `Quaternion.sSpectrum_nonempty_clm`: topological and nonemptiness properties of $\sigma_S(A)$
  on right quaternionic Banach spaces.

## References

* Mohamed Ali Dbeibia, *A note on the Browder S-spectrum of a bounded quaternionic operator*,
  arXiv:2609.10616 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-- Canonical complex slice wrapper over `I : imaginaryUnitSphere` for a right
quaternionic space `V`. Wrapping `V` in a structure avoids typeclass diamonds between
`Module ℂ` and `Module ℍᵐᵒᵖ`. -/
@[ext]
structure SliceComplex (I : imaginaryUnitSphere) (V : Type*) where
  /-- Underlying vector in `V`. -/
  val : V

namespace SliceComplex

section StructureInstances

variable {I : imaginaryUnitSphere} {V : Type*}

@[simp]
theorem mk_val (x : SliceComplex I V) : mk x.val = x := rfl

theorem val_injective : Function.Injective (val : SliceComplex I V → V) :=
  fun _ _ h ↦ SliceComplex.ext h

@[simp]
theorem val_inj {x y : SliceComplex I V} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

instance [Nontrivial V] : Nontrivial (SliceComplex I V) :=
  ⟨let ⟨x, y, h⟩ := exists_pair_ne V; ⟨⟨x⟩, ⟨y⟩, fun hxy ↦ h (congrArg val hxy)⟩⟩

instance [Subsingleton V] : Subsingleton (SliceComplex I V) :=
  ⟨fun x y ↦ SliceComplex.ext (Subsingleton.elim x.val y.val)⟩

section AddGroup

variable [AddCommGroup V]

instance : Zero (SliceComplex I V) := ⟨⟨0⟩⟩

instance : Add (SliceComplex I V) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (SliceComplex I V) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (SliceComplex I V) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (SliceComplex I V) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (SliceComplex I V) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

@[simp] theorem val_zero : (0 : SliceComplex I V).val = 0 := rfl

@[simp] theorem val_add (x y : SliceComplex I V) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : SliceComplex I V) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : SliceComplex I V) : (x - y).val = x.val - y.val := rfl

instance : AddCommGroup (SliceComplex I V) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end AddGroup

section NormedGroup

variable [NormedAddCommGroup V]

noncomputable instance : Norm (SliceComplex I V) := ⟨fun x ↦ ‖x.val‖⟩

noncomputable instance : Dist (SliceComplex I V) := ⟨fun x y ↦ dist x.val y.val⟩

noncomputable instance : EDist (SliceComplex I V) := ⟨fun x y ↦ edist x.val y.val⟩

@[simp] theorem val_norm (x : SliceComplex I V) : ‖x‖ = ‖x.val‖ := rfl

@[simp] theorem dist_eq (x y : SliceComplex I V) : dist x y = dist x.val y.val := rfl

noncomputable instance : NormedAddCommGroup (SliceComplex I V) where
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  edist_dist x y := edist_dist x.val y.val
  eq_of_dist_eq_zero h := SliceComplex.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [neg_add_eq_sub, dist_eq_norm_sub]
    exact norm_sub_rev x.val y.val

theorem isometry_val : Isometry (val : SliceComplex I V → V) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

theorem isUniformEmbedding_val : IsUniformEmbedding (val : SliceComplex I V → V) :=
  isometry_val.isUniformEmbedding

instance [CompleteSpace V] : CompleteSpace (SliceComplex I V) := by
  let e : SliceComplex I V ≃ V := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (completeSpace_congr (e := e) isUniformEmbedding_val).mpr inferInstance

end NormedGroup

section ComplexAction

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Ring homomorphism `ℂ →+* ℍᵐᵒᵖ` induced by `sliceEmbed I.1` (valid because `ℂ` is
commutative). -/
noncomputable def sliceOpRingHom (I : imaginaryUnitSphere) : ℂ →+* ℍᵐᵒᵖ where
  toFun z := MulOpposite.op (sliceEmbed I.val z)
  map_one' := by simp
  map_mul' z w := by
    rw [mul_comm z w, sliceEmbed_mul I.property, MulOpposite.op_mul]
  map_zero' := by simp
  map_add' z w := by simp [sliceEmbed_add]

@[simp]
theorem sliceOpRingHom_apply (I : imaginaryUnitSphere) (z : ℂ) :
    sliceOpRingHom I z = MulOpposite.op (sliceEmbed I.val z) := rfl

noncomputable instance : SMul ℂ (SliceComplex I V) :=
  ⟨fun z x ↦ ⟨sliceOpRingHom I z • x.val⟩⟩

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℍᵐᵒᵖ V] in
@[simp]
theorem val_smul_complex (z : ℂ) (x : SliceComplex I V) :
    (z • x).val = (MulOpposite.op (sliceEmbed I.val z)) • x.val := rfl

noncomputable instance : Module ℂ (SliceComplex I V) where
  one_smul x := SliceComplex.ext <| by simp [val_smul_complex]
  mul_smul z w x := SliceComplex.ext <| by
    change sliceOpRingHom I (z * w) • x.val =
      sliceOpRingHom I z • (sliceOpRingHom I w • x.val)
    rw [map_mul, mul_smul]
  smul_zero z := SliceComplex.ext <| by simp [val_smul_complex]
  smul_add z x y := SliceComplex.ext <| by simp [val_smul_complex, smul_add]
  add_smul z w x := SliceComplex.ext <| by
    simp only [val_smul_complex, val_add, sliceEmbed_add, MulOpposite.op_add, add_smul]
  zero_smul x := SliceComplex.ext <| by simp [val_smul_complex]

noncomputable instance [IsBoundedSMul ℍᵐᵒᵖ V] : NormedSpace ℂ (SliceComplex I V) where
  norm_smul_le z x := by
    calc ‖z • x‖ = ‖MulOpposite.op (sliceEmbed I.val z) • x.val‖ := rfl
      _ ≤ ‖MulOpposite.op (sliceEmbed I.val z)‖ * ‖x.val‖ := norm_smul_le _ _
      _ = ‖z‖ * ‖x‖ := by rw [MulOpposite.norm_op, norm_sliceEmbed I.property, val_norm]

@[simp]
theorem val_smul_real [IsBoundedSMul ℍᵐᵒᵖ V] (r : ℝ) (x : SliceComplex I V) :
    (r • x).val = r • x.val := by
  change ((r : ℂ) • x).val = r • x.val
  rw [val_smul_complex, sliceEmbed_coe_real]
  have hr : (r : ℍ) = algebraMap ℝ ℍ r := rfl
  rw [hr, ← MulOpposite.algebraMap_apply (R := ℝ) (A := ℍ), algebraMap_smul]

end ComplexAction

/-- Canonical real linear isometry equivalence `SliceComplex I V ≃ₗᵢ[ℝ] V`. -/
noncomputable def equivR (I : imaginaryUnitSphere) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V] :
    SliceComplex I V ≃ₗᵢ[ℝ] V where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := val_smul_real r x
  norm_map' _ := rfl

section EquivRSimp

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

@[simp]
theorem equivR_apply (x : SliceComplex I V) :
    equivR I V x = x.val := rfl

@[simp]
theorem equivR_symm_apply (v : V) :
    (equivR I V).symm v = ⟨v⟩ := rfl

end EquivRSimp

end StructureInstances

section OperatorBridge

variable {I : imaginaryUnitSphere} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Lift a bounded right $\mathbb{H}$-linear operator `A : V →L[ℍᵐᵒᵖ] V` to a bounded
$\mathbb{C}$-linear operator on `SliceComplex I V`. -/
noncomputable def liftCLM (I : imaginaryUnitSphere) (A : V →L[ℍᵐᵒᵖ] V) :
    SliceComplex I V →L[ℂ] SliceComplex I V :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨A x.val⟩
      map_add' := fun x y ↦ SliceComplex.ext (A.map_add x.val y.val)
      map_smul' := fun z x ↦ SliceComplex.ext <| by
        change A (MulOpposite.op (sliceEmbed I.val z) • x.val) =
          MulOpposite.op (sliceEmbed I.val z) • A x.val
        exact A.map_smul _ _ }
    ‖A.restrictScalars ℝ‖
    fun x ↦ (A.restrictScalars ℝ).le_opNorm x.val

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem val_liftCLM (A : V →L[ℍᵐᵒᵖ] V) (x : SliceComplex I V) :
    (liftCLM I A x).val = A x.val := rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_one : liftCLM I (1 : V →L[ℍᵐᵒᵖ] V) = 1 :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_zero : liftCLM I (0 : V →L[ℍᵐᵒᵖ] V) = 0 :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_add (A B : V →L[ℍᵐᵒᵖ] V) :
    liftCLM I (A + B) = liftCLM I A + liftCLM I B :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_sub (A B : V →L[ℍᵐᵒᵖ] V) :
    liftCLM I (A - B) = liftCLM I A - liftCLM I B :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_neg (A : V →L[ℍᵐᵒᵖ] V) :
    liftCLM I (-A) = -liftCLM I A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_mul (A B : V →L[ℍᵐᵒᵖ] V) :
    liftCLM I (A * B) = liftCLM I A * liftCLM I B :=
  ContinuousLinearMap.ext fun _ ↦ rfl

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_pow (A : V →L[ℍᵐᵒᵖ] V) (n : ℕ) :
    liftCLM I (A ^ n) = liftCLM I A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, liftCLM_mul, ih]

@[simp]
theorem liftCLM_smul_real (r : ℝ) (A : V →L[ℍᵐᵒᵖ] V) :
    liftCLM I (r • A) = r • liftCLM I A := by
  ext x
  change (r • A) x.val = ((r • liftCLM I A) x).val
  simp

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
theorem liftCLM_injective : Function.Injective (liftCLM I (V := V)) := by
  intro A B h
  ext v
  exact congrArg val (DFunLike.congr_fun h ⟨v⟩)

end OperatorBridge

section LiftAlgHom

/-- `liftCLM I` bundled as an injective $\mathbb{R}$-algebra homomorphism. -/
noncomputable def liftAlgHom (I : imaginaryUnitSphere) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V] :
    (V →L[ℍᵐᵒᵖ] V) →ₐ[ℝ] (SliceComplex I V →L[ℂ] SliceComplex I V) where
  toFun := liftCLM I
  map_one' := liftCLM_one
  map_mul' := liftCLM_mul
  map_zero' := liftCLM_zero
  map_add' := liftCLM_add
  commutes' r := ContinuousLinearMap.ext fun x ↦ SliceComplex.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

@[simp]
theorem liftAlgHom_apply {I : imaginaryUnitSphere} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]
    (A : V →L[ℍᵐᵒᵖ] V) : liftAlgHom I V A = liftCLM I A := rfl

end LiftAlgHom

section OperatorBridgeEquiv

variable {I : imaginaryUnitSphere} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Realification of `liftCLM I A` is conjugate via `equivR I V` to `A.restrictScalars ℝ`. -/
theorem equivR_comp_liftCLM_restrictScalars (A : V →L[ℍᵐᵒᵖ] V) :
    ((equivR I V).toContinuousLinearEquiv : SliceComplex I V →L[ℝ] V).comp
        ((liftCLM I A).restrictScalars ℝ) =
      (A.restrictScalars ℝ).comp
        ((equivR I V).toContinuousLinearEquiv : SliceComplex I V →L[ℝ] V) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

end OperatorBridgeEquiv

section OrthogonalConj

variable {I : imaginaryUnitSphere} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

variable (I)

/-- Right multiplication by an orthogonal imaginary unit `J` on `SliceComplex I V`, as a
bounded $\mathbb{R}$-linear operator. -/
noncomputable def conjJ (J : imaginaryUnitSphere) :
    SliceComplex I V →L[ℝ] SliceComplex I V :=
  let f : SliceComplex I V →ₗ[ℝ] SliceComplex I V :=
    { toFun := fun x ↦ ⟨(MulOpposite.op J.val) • x.val⟩
      map_add' := fun x y ↦ SliceComplex.ext (smul_add _ _ _)
      map_smul' := fun r x ↦ SliceComplex.ext <| by
        rw [RingHom.id_apply, val_smul_real]
        exact (smul_comm (MulOpposite.op J.val) r x.val).trans (val_smul_real r ⟨_⟩).symm }
  f.mkContinuous ‖J.val‖ fun x ↦ by
    change ‖(MulOpposite.op J.val) • x.val‖ ≤ ‖J.val‖ * ‖x.val‖
    exact (norm_smul_le (MulOpposite.op J.val) x.val).trans_eq rfl

@[simp]
theorem val_conjJ (J : imaginaryUnitSphere) (x : SliceComplex I V) :
    (conjJ I J x).val = (MulOpposite.op J.val) • x.val := rfl

@[simp]
theorem conjJ_comp_conjJ (J : imaginaryUnitSphere) :
    (conjJ I J).comp (conjJ I J) = -ContinuousLinearMap.id ℝ (SliceComplex I V) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, val_conjJ, neg_apply,
    ContinuousLinearMap.coe_id', id_eq, val_neg]
  rw [← mul_smul, ← MulOpposite.op_mul, mul_self_eq_neg_one_of_mem_imaginaryUnitSphere J.property,
    MulOpposite.op_neg, MulOpposite.op_one, neg_one_smul]

theorem conjJ_smul_complex {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (z : ℂ) (x : SliceComplex I V) :
    conjJ I J (z • x) = star z • conjJ I J x := by
  apply SliceComplex.ext
  simp only [val_conjJ, val_smul_complex]
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    sliceEmbed_mul_symm_of_inner_eq_zero I.property J.property hIJ z]

/-- A bounded $\mathbb{C}$-linear operator `T` on `SliceComplex I V` is the complexification of
a bounded right $\mathbb{H}$-linear operator on `V` iff it commutes with `conjJ I J`. -/
theorem exists_liftCLM_iff_commute_conjJ {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (T : SliceComplex I V →L[ℂ] SliceComplex I V) :
    (∃ A : V →L[ℍᵐᵒᵖ] V, liftCLM I A = T) ↔
      Commute (T.restrictScalars ℝ) (conjJ I J) := by
  constructor
  · rintro ⟨A, rfl⟩
    ext x
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars',
      val_liftCLM, val_conjJ]
    exact A.map_smul (MulOpposite.op J.val) x.val
  · intro hcomm
    have hT_op : ∀ q : ℍ, ∀ v : V,
        (T ⟨(MulOpposite.op q) • v⟩).val = (MulOpposite.op q) • (T ⟨v⟩).val := by
      intro q v
      set p := (sliceSplitCLE I.property J.property hIJ).symm q
      have hq : q = sliceEmbed I.val p.1 + sliceEmbed I.val p.2 * J.val := by
        simpa [p] using ((sliceSplitCLE I.property J.property hIJ).apply_symm_apply q).symm
      have hJ : ∀ u : V,
          (T ⟨(MulOpposite.op J.val) • u⟩).val = (MulOpposite.op J.val) • (T ⟨u⟩).val := fun u ↦ by
        have h := DFunLike.congr_fun hcomm.eq ⟨u⟩
        have hJ' : conjJ I J ⟨u⟩ = ⟨(MulOpposite.op J.val) • u⟩ := rfl
        have h1 := congrArg val h
        simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars',
          val_conjJ] at h1
        rw [hJ'] at h1
        exact h1
      have hC : ∀ z : ℂ, ∀ u : V,
          (T ⟨(MulOpposite.op (sliceEmbed I.val z)) • u⟩).val =
            (MulOpposite.op (sliceEmbed I.val z)) • (T ⟨u⟩).val := fun z u ↦
        congrArg val (T.map_smul z ⟨u⟩)
      rw [hq, MulOpposite.op_add, MulOpposite.op_mul, add_smul, add_smul, mul_smul, mul_smul]
      have h1 : (⟨(MulOpposite.op (sliceEmbed I.val p.1)) • v +
          (MulOpposite.op J.val) • ((MulOpposite.op (sliceEmbed I.val p.2)) • v)⟩ :
          SliceComplex I V) =
          ⟨(MulOpposite.op (sliceEmbed I.val p.1)) • v⟩ +
            ⟨(MulOpposite.op J.val) • ((MulOpposite.op (sliceEmbed I.val p.2)) • v)⟩ := rfl
      rw [h1, T.map_add, val_add, hC, hJ, hC]
    let A : V →L[ℍᵐᵒᵖ] V :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ (T ⟨v⟩).val
          map_add' := fun u v ↦ congrArg val (T.map_add ⟨u⟩ ⟨v⟩)
          map_smul' := fun r v ↦ by
            simpa using hT_op r.unop v }
        ‖T‖
        fun v ↦ T.le_opNorm ⟨v⟩
    exact ⟨A, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- Every bounded $\mathbb{C}$-linear operator `T` commuting with `conjJ I J` lifts uniquely to
a bounded right $\mathbb{H}$-linear operator `liftOfCommuteConjJ`. -/
noncomputable def liftOfCommuteConjJ {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    {T : SliceComplex I V →L[ℂ] SliceComplex I V}
    (hcomm : Commute (T.restrictScalars ℝ) (conjJ I J)) : V →L[ℍᵐᵒᵖ] V :=
  ((exists_liftCLM_iff_commute_conjJ I hIJ T).mpr hcomm).choose

@[simp]
theorem liftCLM_liftOfCommuteConjJ {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    {T : SliceComplex I V →L[ℂ] SliceComplex I V}
    (hcomm : Commute (T.restrictScalars ℝ) (conjJ I J)) :
    liftCLM I (liftOfCommuteConjJ I hIJ hcomm) = T :=
  ((exists_liftCLM_iff_commute_conjJ I hIJ T).mpr hcomm).choose_spec

/-- Conjugate a bounded $\mathbb{C}$-linear operator `T` on `SliceComplex I V` by `conjJ I J`.
This produces another bounded $\mathbb{C}$-linear operator `(-conjJ) ∘ T ∘ conjJ`. -/
noncomputable def flipByConjJ {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (T : SliceComplex I V →L[ℂ] SliceComplex I V) :
    SliceComplex I V →L[ℂ] SliceComplex I V where
  toFun x := -conjJ I J (T (conjJ I J x))
  map_add' x y := by simp only [map_add, neg_add_rev]; abel
  map_smul' z x := by
    rw [conjJ_smul_complex I hIJ z x, T.map_smul, conjJ_smul_complex I hIJ (star z),
      star_star, RingHom.id_apply, smul_neg]
  cont := (conjJ I J).continuous.neg.comp (T.continuous.comp (conjJ I J).continuous)

@[simp]
theorem flipByConjJ_apply {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (T : SliceComplex I V →L[ℂ] SliceComplex I V) (x : SliceComplex I V) :
    flipByConjJ I hIJ T x = -conjJ I J (T (conjJ I J x)) := rfl

theorem flipByConjJ_one {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0) :
    flipByConjJ I hIJ (1 : SliceComplex I V →L[ℂ] SliceComplex I V) = 1 := by
  ext x
  have h2 : conjJ I J (conjJ I J x) = -x :=
    DFunLike.congr_fun (conjJ_comp_conjJ I J) x
  simp [flipByConjJ_apply, h2]

theorem flipByConjJ_mul {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (T₁ T₂ : SliceComplex I V →L[ℂ] SliceComplex I V) :
    flipByConjJ I hIJ (T₁ * T₂) = flipByConjJ I hIJ T₁ * flipByConjJ I hIJ T₂ := by
  ext x
  have h2 : conjJ I J (conjJ I J (T₂ (conjJ I J x))) = -T₂ (conjJ I J x) :=
    DFunLike.congr_fun (conjJ_comp_conjJ I J) (T₂ (conjJ I J x))
  simp [flipByConjJ_apply, h2]

theorem flipByConjJ_sub {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (T₁ T₂ : SliceComplex I V →L[ℂ] SliceComplex I V) :
    flipByConjJ I hIJ (T₁ - T₂) = flipByConjJ I hIJ T₁ - flipByConjJ I hIJ T₂ := by
  ext x; simp [flipByConjJ_apply]; abel

theorem flipByConjJ_smul {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (z : ℂ) (T : SliceComplex I V →L[ℂ] SliceComplex I V) :
    flipByConjJ I hIJ (z • T) = star z • flipByConjJ I hIJ T := by
  ext x
  simp only [flipByConjJ_apply, smul_apply, conjJ_smul_complex I hIJ, smul_neg]

theorem flipByConjJ_liftCLM {J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (A : V →L[ℍᵐᵒᵖ] V) :
    flipByConjJ I hIJ (liftCLM I A) = liftCLM I A := by
  ext x
  have hcomm : (liftCLM I A) (conjJ I J x) = conjJ I J (liftCLM I A x) :=
    DFunLike.congr_fun
      ((exists_liftCLM_iff_commute_conjJ I hIJ (liftCLM I A)).mp ⟨A, rfl⟩).eq x
  have h2 : conjJ I J (conjJ I J (liftCLM I A x)) = -liftCLM I A x :=
    DFunLike.congr_fun (conjJ_comp_conjJ I J) (liftCLM I A x)
  simp [flipByConjJ_apply, hcomm, h2]

end OrthogonalConj

end SliceComplex

section SpectralEquivalence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Canonical standard imaginary unit $\mathbf{i} \in \mathbb{S}$. -/
def stdI : imaginaryUnitSphere := ⟨⟨0, 1, 0, 0⟩, imI_mem_imaginaryUnitSphere⟩

/-- Canonical standard imaginary unit $\mathbf{j} \in \mathbb{S}$. -/
def stdJ : imaginaryUnitSphere := ⟨⟨0, 0, 1, 0⟩, imJ_mem_imaginaryUnitSphere⟩

theorem inner_stdI_stdJ : ⟪stdI.val, stdJ.val⟫ = 0 := by
  rw [inner_def]
  simp [stdI, stdJ]

/-- A bounded right $\mathbb{H}$-linear operator `A` is invertible in `V →L[ℍᵐᵒᵖ] V` if and
only if its complexification `SliceComplex.liftCLM I A` is invertible in
`SliceComplex I V →L[ℂ] SliceComplex I V`. -/
theorem isUnit_liftCLM_iff (I : imaginaryUnitSphere) (A : V →L[ℍᵐᵒᵖ] V) :
    IsUnit (SliceComplex.liftCLM I A) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    let B₀ : V →L[ℝ] V :=
      ((SliceComplex.equivR I V).toContinuousLinearEquiv : SliceComplex I V →L[ℝ] V).comp
        (((u.inv : SliceComplex I V →L[ℂ] SliceComplex I V).restrictScalars ℝ).comp
          (((SliceComplex.equivR I V).symm.toContinuousLinearEquiv :
            V →L[ℝ] SliceComplex I V)))
    have hAB : ∀ v : V, A (B₀ v) = v := fun v ↦ by
      have h2 := DFunLike.congr_fun u.val_inv ⟨v⟩
      change A ((u.inv ⟨v⟩).val) = v
      rw [← SliceComplex.val_liftCLM A (u.inv ⟨v⟩), ← hu]
      exact congrArg SliceComplex.val h2
    have hBA : ∀ v : V, B₀ (A v) = v := fun v ↦ by
      have h1 := DFunLike.congr_fun u.inv_val ⟨v⟩
      change (u.inv ⟨A v⟩).val = v
      rw [← show SliceComplex.liftCLM I A ⟨v⟩ = ⟨A v⟩ from rfl, ← hu]
      exact congrArg SliceComplex.val h1
    have hB_smul : ∀ (r : ℍᵐᵒᵖ) (v : V), B₀ (r • v) = r • B₀ v := fun r v ↦ by
      have hinj : Function.Injective A := fun x y hxy ↦ by
        rw [← hBA x, ← hBA y, hxy]
      apply hinj
      rw [hAB, A.map_smul, hAB]
    let B : V →L[ℍᵐᵒᵖ] V :=
      { toFun := B₀
        map_add' := B₀.map_add
        map_smul' := hB_smul
        cont := B₀.continuous }
    refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
    · ext v; exact hAB v
    · ext v; exact hBA v
  · exact IsUnit.map (SliceComplex.liftAlgHom I V).toRingHom

/-- Factorization of the quadratic $S$-pencil along the slice `I`:
$(Q_{\iota_I(z)}(A))_I = (A_I - z\,\mathrm{id})(A_I - \bar{z}\,\mathrm{id})$. -/
theorem liftCLM_sQuadraticPencil (I : imaginaryUnitSphere) (A : V →L[ℍᵐᵒᵖ] V) (z : ℂ) :
    SliceComplex.liftCLM I (sQuadraticPencil (sliceEmbed I.val z) A) =
      (SliceComplex.liftCLM I A - z • 1) * (SliceComplex.liftCLM I A - star z • 1) := by
  have h1 : (z + star z : ℂ) = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have h2 : (z * star z : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
  have hre : (sliceEmbed I.val z).re = z.re := by simp [sliceEmbed_def, I.property.1]
  have hnorm : ‖sliceEmbed I.val z‖ = ‖z‖ := norm_sliceEmbed I.property z
  rw [sQuadraticPencil_def, SliceComplex.liftCLM_add, SliceComplex.liftCLM_sub,
    SliceComplex.liftCLM_pow, SliceComplex.liftCLM_smul_real, SliceComplex.liftCLM_smul_real,
    SliceComplex.liftCLM_one, hre, hnorm]
  set T := SliceComplex.liftCLM I A
  calc T ^ 2 - (2 * z.re) • T + (‖z‖ ^ 2) • (1 : SliceComplex I V →L[ℂ] SliceComplex I V)
      = T ^ 2 - (((2 * z.re : ℝ) : ℂ) • T) + (((‖z‖ ^ 2 : ℝ) : ℂ) • (1 : _)) := by
          simp [← Complex.coe_smul]
    _ = T ^ 2 - (z + star z) • T + (z * star z) • 1 := by rw [← h1, ← h2]
    _ = T * T - z • T - star z • T + (z * star z) • 1 := by
          rw [sq, add_smul]; abel
    _ = (T - z • 1) * (T - star z • 1) := by
          rw [sub_mul, mul_sub, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, mul_one, one_mul, one_mul, smul_smul]
          abel

/-- Fundamental spectral slice equivalence: for orthogonal `I, J ∈ imaginaryUnitSphere` and
`z : ℂ`, `sliceEmbed I.1 z ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A ↔ z ∈ spectrum ℂ (liftCLM I A)`. -/
theorem mem_sSpectrum_sliceEmbed_iff {I J : imaginaryUnitSphere} (hIJ : ⟪I.val, J.val⟫ = 0)
    (A : V →L[ℍᵐᵒᵖ] V) (z : ℂ) :
    sliceEmbed I.val z ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A ↔
      z ∈ spectrum ℂ (SliceComplex.liftCLM I A) := by
  rw [mem_sSpectrum_iff, ← isUnit_liftCLM_iff I, liftCLM_sQuadraticPencil]
  have hcomm : Commute (SliceComplex.liftCLM I A - z • 1)
      (SliceComplex.liftCLM I A - star z • 1) := by
    refine ((Commute.refl _).sub_right (Commute.one_right _ |>.smul_right _)).sub_left ?_
    exact ((Commute.one_left _).sub_right (Commute.one_right _ |>.smul_right _)).smul_left _
  rw [hcomm.isUnit_mul_iff]
  have hstar_unit : IsUnit (SliceComplex.liftCLM I A - star z • 1) ↔
      IsUnit (SliceComplex.liftCLM I A - z • 1) := by
    have hflip : SliceComplex.flipByConjJ I hIJ (SliceComplex.liftCLM I A - z • 1) =
        SliceComplex.liftCLM I A - star z • 1 := by
      rw [SliceComplex.flipByConjJ_sub, SliceComplex.flipByConjJ_liftCLM,
        SliceComplex.flipByConjJ_smul, SliceComplex.flipByConjJ_one]
    have hflip2 : SliceComplex.flipByConjJ I hIJ (SliceComplex.liftCLM I A - star z • 1) =
        SliceComplex.liftCLM I A - z • 1 := by
      rw [SliceComplex.flipByConjJ_sub, SliceComplex.flipByConjJ_liftCLM,
        SliceComplex.flipByConjJ_smul, SliceComplex.flipByConjJ_one, star_star]
    constructor
    · rintro ⟨u, hu⟩
      rw [← hflip2]
      refine ⟨⟨SliceComplex.flipByConjJ I hIJ u.val,
        SliceComplex.flipByConjJ I hIJ u.inv, ?_, ?_⟩, ?_⟩
      · rw [← SliceComplex.flipByConjJ_mul, u.val_inv, SliceComplex.flipByConjJ_one]
      · rw [← SliceComplex.flipByConjJ_mul, u.inv_val, SliceComplex.flipByConjJ_one]
      · simp [hu]
    · rintro ⟨u, hu⟩
      rw [← hflip]
      refine ⟨⟨SliceComplex.flipByConjJ I hIJ u.val,
        SliceComplex.flipByConjJ I hIJ u.inv, ?_, ?_⟩, ?_⟩
      · rw [← SliceComplex.flipByConjJ_mul, u.val_inv, SliceComplex.flipByConjJ_one]
      · rw [← SliceComplex.flipByConjJ_mul, u.inv_val, SliceComplex.flipByConjJ_one]
      · simp [hu]
  rw [hstar_unit, and_self, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : -(SliceComplex.liftCLM I A - z • (1 : SliceComplex I V →L[ℂ] SliceComplex I V)) =
      z • 1 - SliceComplex.liftCLM I A := by abel
  rw [← hneg, IsUnit.neg_iff]

/-- Specialized slice equivalence along `stdI`. -/
theorem mem_sSpectrum_sliceEmbed_stdI_iff (A : V →L[ℍᵐᵒᵖ] V) (z : ℂ) :
    sliceEmbed stdI.val z ∈ sSpectrum (V →L[ℍᵐᵒᵖ] V) A ↔
      z ∈ spectrum ℂ (SliceComplex.liftCLM stdI A) :=
  mem_sSpectrum_sliceEmbed_iff inner_stdI_stdJ A z

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- `A : V →L[ℍᵐᵒᵖ] V` is a unit iff `A.restrictScalars ℝ : V →L[ℝ] V` is a unit. -/
theorem isUnit_restrictScalars_iff (A : V →L[ℍᵐᵒᵖ] V) :
    IsUnit (A.restrictScalars ℝ) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    let B₀ : V →L[ℝ] V := u.inv
    have hAB : ∀ v : V, A (B₀ v) = v := fun v ↦ by
      have h := DFunLike.congr_fun u.val_inv v
      change A (u.inv v) = v
      rw [← show (A.restrictScalars ℝ) (u.inv v) = A (u.inv v) from rfl, ← hu]
      exact h
    have hBA : ∀ v : V, B₀ (A v) = v := fun v ↦ by
      have h := DFunLike.congr_fun u.inv_val v
      change u.inv (A v) = v
      rw [← show (A.restrictScalars ℝ) v = A v from rfl, ← hu]
      exact h
    have hB_smul : ∀ (r : ℍᵐᵒᵖ) (v : V), B₀ (r • v) = r • B₀ v := fun r v ↦ by
      have hinj : Function.Injective A := fun x y hxy ↦ by rw [← hBA x, ← hBA y, hxy]
      apply hinj
      rw [hAB, A.map_smul, hAB]
    let B : V →L[ℍᵐᵒᵖ] V :=
      { toFun := B₀
        map_add' := B₀.map_add
        map_smul' := hB_smul
        cont := B₀.continuous }
    refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
    · ext v; exact hAB v
    · ext v; exact hBA v
  · rintro ⟨u, hu⟩
    refine ⟨⟨(u.val : V →L[ℍᵐᵒᵖ] V).restrictScalars ℝ,
      (u.inv : V →L[ℍᵐᵒᵖ] V).restrictScalars ℝ, ?_, ?_⟩, ?_⟩
    · ext v; exact DFunLike.congr_fun u.val_inv v
    · ext v; exact DFunLike.congr_fun u.inv_val v
    · ext v; simp [hu]

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- The $S$-spectrum of `A : V →L[ℍᵐᵒᵖ] V` coincides with the $S$-spectrum of its realification
`A.restrictScalars ℝ : V →L[ℝ] V`. -/
theorem sSpectrum_eq_sSpectrum_restrictScalars (A : V →L[ℍᵐᵒᵖ] V) :
    sSpectrum (V →L[ℍᵐᵒᵖ] V) A = sSpectrum (V →L[ℝ] V) (A.restrictScalars ℝ) := by
  ext q
  rw [mem_sSpectrum_iff, mem_sSpectrum_iff, not_iff_not, ← isUnit_restrictScalars_iff]
  have heq : (sQuadraticPencil q A).restrictScalars ℝ =
      sQuadraticPencil q (A.restrictScalars ℝ) := by
    ext v
    change (sQuadraticPencil q A) v = (sQuadraticPencil q (A.restrictScalars ℝ)) v
    simp only [sQuadraticPencil_def, add_apply, sub_apply, smul_apply, one_apply_eq_self]
    rfl
  rw [heq]

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- The $S$-resolvent set of `A : V →L[ℍᵐᵒᵖ] V` coincides with that of `A.restrictScalars ℝ`. -/
theorem sResolventSet_eq_sResolventSet_restrictScalars (A : V →L[ℍᵐᵒᵖ] V) :
    sResolventSet (V →L[ℍᵐᵒᵖ] V) A = sResolventSet (V →L[ℝ] V) (A.restrictScalars ℝ) := by
  rw [← compl_sSpectrum, ← compl_sSpectrum, sSpectrum_eq_sSpectrum_restrictScalars]

section CompleteSpace

variable [CompleteSpace V]

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- On a right quaternionic Banach space, `ρ_S(A)` is open in `ℍ`. -/
theorem isOpen_sResolventSet_clm (A : V →L[ℍᵐᵒᵖ] V) :
    IsOpen (sResolventSet (V →L[ℍᵐᵒᵖ] V) A) := by
  rw [sResolventSet_eq_sResolventSet_restrictScalars]
  exact isOpen_sResolventSet (A.restrictScalars ℝ)

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- On a right quaternionic Banach space, `σ_S(A)` is closed in `ℍ`. -/
theorem isClosed_sSpectrum_clm (A : V →L[ℍᵐᵒᵖ] V) :
    IsClosed (sSpectrum (V →L[ℍᵐᵒᵖ] V) A) := by
  rw [sSpectrum_eq_sSpectrum_restrictScalars]
  exact isClosed_sSpectrum (A.restrictScalars ℝ)

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
/-- On a right quaternionic Banach space, `σ_S(A)` is compact in `ℍ`. -/
theorem isCompact_sSpectrum_clm (A : V →L[ℍᵐᵒᵖ] V) :
    IsCompact (sSpectrum (V →L[ℍᵐᵒᵖ] V) A) := by
  rw [sSpectrum_eq_sSpectrum_restrictScalars]
  exact isCompact_sSpectrum (A.restrictScalars ℝ)

/-- On a nontrivial right quaternionic Banach space, `σ_S(A)` is nonempty. -/
theorem sSpectrum_nonempty_clm [Nontrivial V] (A : V →L[ℍᵐᵒᵖ] V) :
    (sSpectrum (V →L[ℍᵐᵒᵖ] V) A).Nonempty := by
  obtain ⟨z, hz⟩ := _root_.spectrum.nonempty (SliceComplex.liftCLM stdI A)
  exact ⟨sliceEmbed stdI.val z, (mem_sSpectrum_sliceEmbed_stdI_iff A z).mpr hz⟩

omit [IsBoundedSMul ℍᵐᵒᵖ V] [CompleteSpace V] in
/-- On a trivial space, `σ_S(A) = ∅`. -/
theorem sSpectrum_eq_empty_of_subsingleton [Subsingleton V] (A : V →L[ℍᵐᵒᵖ] V) :
    sSpectrum (V →L[ℍᵐᵒᵖ] V) A = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false, mem_sSpectrum_iff, not_not]
  exact ⟨⟨sQuadraticPencil q A, 0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
    ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩, rfl⟩

end CompleteSpace

end SpectralEquivalence

end Quaternion
