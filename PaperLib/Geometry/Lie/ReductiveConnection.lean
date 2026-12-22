module

public import PaperLib.Geometry.Lie.SymmetricPair
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Prod

/-!
# Reductive Connections, Curvature Pairing, and Wang's Theorem

Algebraic theory of invariant connections on reductive homogeneous spaces and homogeneous principal
bundles, extending `LieAlgebra.IsReductiveDecomposition` and `LieAlgebra.IsSymmetricDecomposition`
(`PaperLib.Geometry.Lie.SymmetricPair`): invariant-form orthogonal reductive decompositions,
canonical projections, isotropy representation, curvature/torsion maps, bilinear curvature pairing
and its isotropy-kernel nondegeneracy criterion, Wang's algebraic theorem, and concrete positive and
negative `[Nontrivial]` witnesses on `so (Fin 3) ℝ` and `so (Fin 3) ℝ × so (Fin 2) ℝ`.

## Main declarations
* `bilinForm_lie_eq_left`, `lie_mem_orthogonal_of_lieInvariant`, `dual_pullback_eq_of_isometry`,
  `isReductiveDecomposition_orthogonal`, `nondegenerate_restrict_orthogonal`,
  `isReductiveDecomposition_orthogonal_of_nondegenerate`,
  `isReductiveDecomposition_killingOrthogonal`
* `IsReductiveDecomposition.{projLeft, projRight, isotropyRep, curvatureMap, torsionMap,
  curvaturePairing, dual_projLeft_lie_eq_bilinForm, curvaturePairing_eq_neg_bilinForm_isotropyRep,
  ker_curvaturePairing_eq_ker_isotropyRep, nondegenerate_curvaturePairing_iff, canonicalWangMap,
  wangEquiv, wangCurvature_wangEquiv_symm, wangCurvature_canonicalWangMap}`
* `IsWangConnectionMap`, `IsWangHorizontalMap`, `wangCurvature`,
  `wangCurvature_eq_zero_of_mem_left`, `wangCurvature_lie_equivariant`,
  `IsSymmetricDecomposition.wangCurvature_wangEquiv_symm`
* `Orthogonal.{soTraceForm, soTraceForm_nondegenerate, so2InSo3, isSymmetricDecomposition_so2_so3,
  exists_nontrivial_wangCurvature_and_nondegenerate_pairing_so3,
  exists_nonorthogonal_reductive_pairing_counterexample}`
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. Invariant-form orthogonal reductive decompositions -/

section OrthogonalReductive
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `L`-invariant bilinear form satisfies `B x ⁅y, z⁆ = B ⁅x, y⁆ z` without symmetry. -/
theorem bilinForm_lie_eq_left {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L) (x y z : L) :
    B x ⁅y, z⁆ = B ⁅x, y⁆ z := by
  have h := hB y x z; rw [← lie_skew y x, map_neg, LinearMap.neg_apply, neg_inj] at h; exact h.symm

/-- For an `L`-invariant bilinear form `B`, `B.orthogonal H.toSubmodule` is `ad(H)`-invariant. -/
theorem lie_mem_orthogonal_of_lieInvariant {H : LieSubalgebra R L} {B : LinearMap.BilinForm R L}
    (hB : B.lieInvariant L) {a m : L} (ha : a ∈ H) (hm : m ∈ B.orthogonal H.toSubmodule) :
    ⁅a, m⁆ ∈ B.orthogonal H.toSubmodule := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hm ⊢; intro b hb; have h := hB a b m
  rw [hm ⁅a, b⁆ (H.lie_mem ha hb)] at h; exact neg_eq_zero.mp h.symm

/-- `L`-invariance and `IsCompl H (B.orthogonal H)` yield a reductive decomposition. -/
theorem isReductiveDecomposition_orthogonal {H : LieSubalgebra R L} {B : LinearMap.BilinForm R L}
    (hB : B.lieInvariant L) (hc : IsCompl H.toSubmodule (B.orthogonal H.toSubmodule)) :
    IsReductiveDecomposition H (B.orthogonal H.toSubmodule) :=
  ⟨hc, fun _ ha _ hm ↦ lie_mem_orthogonal_of_lieInvariant hB ha hm⟩

theorem separatingLeft_restrict_orthogonal {B : LinearMap.BilinForm R L} (hB : B.SeparatingLeft)
    (hRefl : B.IsRefl) {W : Submodule R L} (hcod : Codisjoint W (B.orthogonal W)) :
    (B.restrict (B.orthogonal W)).SeparatingLeft := fun m hm ↦ Subtype.ext <| hB m.val fun x ↦ by
  obtain ⟨w, n, hw, hn, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hcod x
  rw [map_add, hRefl w m.val (m.property w hw), show B m.val n = 0 from hm ⟨n, hn⟩, add_zero]

theorem separatingRight_restrict_orthogonal {B : LinearMap.BilinForm R L} (hB : B.SeparatingRight)
    {W : Submodule R L} (hcod : Codisjoint W (B.orthogonal W)) :
    (B.restrict (B.orthogonal W)).SeparatingRight := fun m hm ↦ Subtype.ext <| hB m.val fun x ↦ by
  obtain ⟨w, n, hw, hn, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hcod x
  rw [map_add, LinearMap.add_apply, m.property w hw, show B n m.val = 0 from hm ⟨n, hn⟩, add_zero]

/-- Nondegeneracy of `B.restrict (B.orthogonal W)` and `B.restrict H` over any commutative ring. -/
theorem nondegenerate_restrict_orthogonal {B : LinearMap.BilinForm R L} (hB : B.Nondegenerate)
    (hRefl : B.IsRefl) {W : Submodule R L} (hcod : Codisjoint W (B.orthogonal W)) :
    (B.restrict (B.orthogonal W)).Nondegenerate :=
  ⟨separatingLeft_restrict_orthogonal hB.1 hRefl hcod,
    separatingRight_restrict_orthogonal hB.2 hcod⟩

theorem nondegenerate_restrict_left_of_isCompl_orthogonal {H : LieSubalgebra R L}
    {B : LinearMap.BilinForm R L} (hRefl : B.IsRefl)
    (hc : IsCompl H.toSubmodule (B.orthogonal H.toSubmodule)) :
    (B.restrict H.toSubmodule).Nondegenerate :=
  B.nondegenerate_restrict_of_disjoint_orthogonal hRefl hc.disjoint

/-- Pullback duality under an isometric `R`-linear map `φ`: `φ^* (B_N (φ x)) = B_M x`. -/
theorem dual_pullback_eq_of_isometry {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {B_M : LinearMap.BilinForm R M} {B_N : LinearMap.BilinForm R N}
    {φ : M →ₗ[R] N} (hisom : ∀ a b : M, B_N (φ a) (φ b) = B_M a b) (x : M) :
    φ.dualMap (B_N (φ x)) = B_M x := LinearMap.ext fun a ↦ hisom x a
end OrthogonalReductive

section FieldOrthogonalReductive
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

/-- Finite-dimensional orthogonal reductive decomposition for a reflexive invariant bilinear form
whose restriction to `H` is nondegenerate. -/
theorem isReductiveDecomposition_orthogonal_of_nondegenerate {H : LieSubalgebra K L}
    {B : LinearMap.BilinForm K L} (hB_inv : B.lieInvariant L) (hB_refl : B.IsRefl)
    (hH : (B.restrict H.toSubmodule).Nondegenerate) :
    IsReductiveDecomposition H (B.orthogonal H.toSubmodule) :=
  isReductiveDecomposition_orthogonal hB_inv
    (B.isCompl_orthogonal_of_restrict_nondegenerate hB_refl hH)

/-- If `B` is nondegenerate and reflexive on finite-dimensional `L` and nondegenerate on `H`, then
its restriction to `B.orthogonal H.toSubmodule` is also nondegenerate. -/
theorem nondegenerate_restrict_orthogonal_of_nondegenerate {H : LieSubalgebra K L}
    {B : LinearMap.BilinForm K L} (hB : B.Nondegenerate) (hB_refl : B.IsRefl)
    (hH : (B.restrict H.toSubmodule).Nondegenerate) :
    (B.restrict (B.orthogonal H.toSubmodule)).Nondegenerate :=
  nondegenerate_restrict_orthogonal hB hB_refl
    (B.isCompl_orthogonal_of_restrict_nondegenerate hB_refl hH).codisjoint

/-- Whenever the Killing form of finite-dimensional `L` restricts nondegenerately to `H`,
`(H, (killingForm K L).orthogonal H.toSubmodule)` is a reductive decomposition. -/
theorem isReductiveDecomposition_killingOrthogonal {H : LieSubalgebra K L}
    (hH : ((killingForm K L).restrict H.toSubmodule).Nondegenerate) :
    IsReductiveDecomposition H ((killingForm K L).orthogonal H.toSubmodule) :=
  isReductiveDecomposition_orthogonal_of_nondegenerate
    (LieModule.traceForm_lieInvariant K L L) (LieModule.traceForm_isSymm K L L).isRefl hH
end FieldOrthogonalReductive

/-! ### 2. Canonical projections, isotropy representation, curvature, and torsion -/

namespace IsReductiveDecomposition

section ProjectionsAndTensors
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {H : LieSubalgebra R L} {P : Submodule R L} (h : IsReductiveDecomposition H P)

private lemma range_incl_eq (H : LieSubalgebra R L) :
    LinearMap.range H.incl.toLinearMap = H.toSubmodule := by
  ext x; simp [LieSubalgebra.mem_toSubmodule]

/-- Canonical `R`-linear projection `h.projLeft : L →ₗ[R] H` onto `H` along `P`. -/
noncomputable def projLeft : L →ₗ[R] H :=
  LinearMap.linearProjOfIsCompl P H.incl.toLinearMap Subtype.val_injective
    (by rw [range_incl_eq]; exact h.isCompl)

theorem projLeft_def : h.projLeft = LinearMap.linearProjOfIsCompl P H.incl.toLinearMap
    Subtype.val_injective (by rw [range_incl_eq]; exact h.isCompl) := rfl

/-- Canonical `R`-linear projection `h.projRight : L →ₗ[R] P` onto `P` along `H`. -/
noncomputable def projRight : L →ₗ[R] P := P.projectionOnto H.toSubmodule h.isCompl.symm

theorem projRight_def : h.projRight = P.projectionOnto H.toSubmodule h.isCompl.symm := rfl

@[simp, grind =] theorem projLeft_coe_left (a : H) : h.projLeft a = a :=
  LinearMap.linearProjOfIsCompl_apply_left P H.incl.toLinearMap Subtype.val_injective _ a

theorem projLeft_apply_of_mem_left {x : L} (hx : x ∈ H) : h.projLeft x = ⟨x, hx⟩ :=
  h.projLeft_coe_left ⟨x, hx⟩

@[simp, grind =] theorem projLeft_coe_right (p : P) : h.projLeft p = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right P H.incl.toLinearMap Subtype.val_injective _ p

theorem projLeft_apply_of_mem_right {x : L} (hx : x ∈ P) : h.projLeft x = 0 :=
  h.projLeft_coe_right ⟨x, hx⟩

@[simp, grind =] theorem projRight_coe_right (p : P) : h.projRight p = p :=
  Submodule.projectionOnto_apply_left h.isCompl.symm p

theorem projRight_apply_of_mem_right {x : L} (hx : x ∈ P) : h.projRight x = ⟨x, hx⟩ :=
  h.projRight_coe_right ⟨x, hx⟩

@[simp, grind =] theorem projRight_coe_left (a : H) : h.projRight a = 0 :=
  Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm a.property

theorem projRight_apply_of_mem_left {x : L} (hx : x ∈ H) : h.projRight x = 0 :=
  h.projRight_coe_left ⟨x, hx⟩

/-- Pointwise direct-sum decomposition `h.projLeft x + h.projRight x = x` in `L`. -/
theorem projLeft_add_projRight (x : L) : (h.projLeft x : L) + (h.projRight x : L) = x := by
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl x
  change (h.projLeft ((⟨u.val, u.property⟩ : H) + v) : L) +
      (h.projRight ((⟨u.val, u.property⟩ : H) + v) : L) = _
  rw [map_add, h.projLeft_coe_left, h.projLeft_coe_right, add_zero,
    map_add, h.projRight_coe_left, h.projRight_coe_right, zero_add]

theorem projLeft_idem (x : L) : h.projLeft (h.projLeft x : L) = h.projLeft x :=
  h.projLeft_coe_left _

theorem projRight_idem (x : L) : h.projRight (h.projRight x : L) = h.projRight x :=
  h.projRight_coe_right _

theorem projLeft_projRight (x : L) : h.projLeft (h.projRight x : L) = 0 := h.projLeft_coe_right _

theorem projRight_projLeft (x : L) : h.projRight (h.projLeft x : L) = 0 := h.projRight_coe_left _

@[simp] theorem projLeft_eq_zero_iff {x : L} : h.projLeft x = 0 ↔ x ∈ P := by
  refine ⟨fun hx ↦ ?_, h.projLeft_apply_of_mem_right⟩
  have hd := h.projLeft_add_projRight x
  rw [hx, ZeroMemClass.coe_zero, zero_add] at hd; exact hd ▸ (h.projRight x).property

@[simp] theorem projRight_eq_zero_iff {x : L} : h.projRight x = 0 ↔ x ∈ H :=
  Submodule.projectionOnto_apply_eq_zero_iff h.isCompl.symm

@[simp] theorem ker_projLeft : LinearMap.ker h.projLeft = P := by ext x; simp

@[simp] theorem ker_projRight : LinearMap.ker h.projRight = H.toSubmodule := by ext x; simp

@[simp] theorem range_projLeft : LinearMap.range h.projLeft = ⊤ :=
  LinearMap.range_eq_top.mpr fun a ↦ ⟨a.val, h.projLeft_coe_left a⟩

@[simp] theorem range_projRight : LinearMap.range h.projRight = ⊤ :=
  LinearMap.range_eq_top.mpr fun p ↦ ⟨p.val, h.projRight_coe_right p⟩

/-- `ad(H)`-equivariance of `h.projLeft`: `h.projLeft ⁅a, x⁆ = ⁅a, h.projLeft x⁆`. -/
theorem projLeft_lie_of_mem_left (a : H) (x : L) : h.projLeft ⁅(a : L), x⁆ = ⁅a, h.projLeft x⁆ := by
  conv_lhs => rw [← h.projLeft_add_projRight x]
  rw [lie_add, map_add, h.projLeft_apply_of_mem_right (h.lie_mem_right a.property
      (h.projRight x).property),
    add_zero]; exact h.projLeft_coe_left ⁅a, h.projLeft x⁆

/-- The *isotropy representation* `H →ₗ⁅R⁆ Module.End R P` sending `a ∈ H` to `p ↦ ⁅a, p⁆`. -/
def isotropyRep : H →ₗ⁅R⁆ Module.End R P where
  toFun a :=
    { toFun p := ⟨⁅(a : L), (p : L)⁆, h.lie_mem_right a.property p.property⟩
      map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, lie_add]
      map_smul' _ _ := Subtype.ext <| by simp only [SetLike.val_smul, lie_smul, RingHom.id_apply] }
  map_add' a₁ a₂ := LinearMap.ext fun p ↦ Subtype.ext <| add_lie (a₁ : L) (a₂ : L) (p : L)
  map_smul' c a := LinearMap.ext fun p ↦ Subtype.ext <| smul_lie c (a : L) (p : L)
  map_lie' {a b} := LinearMap.ext fun p ↦ Subtype.ext <| by
    change ⁅⁅(a : L), (b : L)⁆, (p : L)⁆ =
      ⁅(a : L), ⁅(b : L), (p : L)⁆⁆ - ⁅(b : L), ⁅(a : L), (p : L)⁆⁆
    rw [leibniz_lie (a : L) (b : L) (p : L)]; abel

theorem isotropyRep_def (a : H) (p : P) :
    h.isotropyRep a p = ⟨⁅(a : L), (p : L)⁆, h.lie_mem_right a.property p.property⟩ := rfl

@[simp, grind =] theorem coe_isotropyRep_apply (a : H) (p : P) :
    (h.isotropyRep a p : L) = ⁅(a : L), (p : L)⁆ := rfl

theorem projRight_lie_of_mem_left (a : H) (x : L) :
    h.projRight ⁅(a : L), x⁆ = h.isotropyRep a (h.projRight x) := by
  conv_lhs => rw [← h.projLeft_add_projRight x]
  rw [lie_add, map_add, h.projRight_apply_of_mem_left (H.lie_mem a.property
      (h.projLeft x).property), zero_add]
  exact h.projRight_coe_right (h.isotropyRep a (h.projRight x))

theorem bilinForm_isotropyRep_left {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L) (a : H)
    (p q : P) : B.restrict P (h.isotropyRep a p) q = -B.restrict P p (h.isotropyRep a q) :=
  hB a.val p.val q.val

theorem bilinForm_isotropyRep_add {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L) (a : H)
    (p q : P) : B.restrict P (h.isotropyRep a p) q + B.restrict P p (h.isotropyRep a q) = 0 := by
  rw [h.bilinForm_isotropyRep_left hB, neg_add_cancel]

/-- The *curvature map* `P →ₗ[R] P →ₗ[R] H`, `(p, q) ↦ -h.projLeft ⁅p, q⁆`. -/
noncomputable def curvatureMap : P →ₗ[R] P →ₗ[R] H :=
  LinearMap.mk₂ R (fun p q ↦ -h.projLeft ⁅(p : L), (q : L)⁆)
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, add_lie, map_add, neg_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, smul_lie, map_smul, smul_neg])
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, lie_add, map_add, neg_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, lie_smul, map_smul, smul_neg])

@[simp, grind =] theorem curvatureMap_apply (p q : P) :
    h.curvatureMap p q = -h.projLeft ⁅(p : L), (q : L)⁆ := rfl

theorem curvatureMap_self (p : P) : h.curvatureMap p p = 0 := by simp

theorem curvatureMap_isAlt : h.curvatureMap.IsAlt := h.curvatureMap_self

theorem curvatureMap_skew (p q : P) : h.curvatureMap p q = -h.curvatureMap q p := by
  rw [curvatureMap_apply, curvatureMap_apply, ← lie_skew (p : L) (q : L), map_neg, neg_neg]

theorem lie_curvatureMap (a : H) (p q : P) : ⁅a, h.curvatureMap p q⁆ =
    h.curvatureMap (h.isotropyRep a p) q + h.curvatureMap p (h.isotropyRep a q) := by
  simp only [curvatureMap_apply, lie_neg, coe_isotropyRep_apply]
  rw [← h.projLeft_lie_of_mem_left a ⁅(p : L), (q : L)⁆, leibniz_lie (a : L) (p : L) (q : L),
    map_add, neg_add]

/-- The *torsion map* `P →ₗ[R] P →ₗ[R] P`, `(p, q) ↦ h.projRight ⁅p, q⁆`. -/
noncomputable def torsionMap : P →ₗ[R] P →ₗ[R] P :=
  LinearMap.mk₂ R (fun p q ↦ h.projRight ⁅(p : L), (q : L)⁆)
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, add_lie, map_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, smul_lie, map_smul])
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, lie_add, map_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, lie_smul, map_smul])

@[simp, grind =] theorem torsionMap_apply (p q : P) :
    h.torsionMap p q = h.projRight ⁅(p : L), (q : L)⁆ := rfl

theorem torsionMap_self (p : P) : h.torsionMap p p = 0 := by simp

theorem torsionMap_isAlt : h.torsionMap.IsAlt := h.torsionMap_self

theorem torsionMap_skew (p q : P) : h.torsionMap p q = -h.torsionMap q p := by
  rw [torsionMap_apply, torsionMap_apply, ← lie_skew (p : L) (q : L), map_neg]

theorem isotropyRep_torsionMap (a : H) (p q : P) : h.isotropyRep a (h.torsionMap p q) =
    h.torsionMap (h.isotropyRep a p) q + h.torsionMap p (h.isotropyRep a q) := by
  simp only [torsionMap_apply, coe_isotropyRep_apply]
  rw [← h.projRight_lie_of_mem_left a ⁅(p : L), (q : L)⁆, leibniz_lie (a : L) (p : L) (q : L),
    map_add]

theorem torsionMap_sub_curvatureMap (p q : P) :
    (h.torsionMap p q : L) - (h.curvatureMap p q : L) = ⁅(p : L), (q : L)⁆ := by
  simp only [torsionMap_apply, curvatureMap_apply, NegMemClass.coe_neg, sub_neg_eq_add]
  rw [add_comm]; exact h.projLeft_add_projRight ⁅(p : L), (q : L)⁆

/-- The torsion map vanishes identically iff `(H, P)` is a symmetric decomposition. -/
theorem torsionMap_eq_zero_iff_isSymmetricDecomposition :
    h.torsionMap = 0 ↔ IsSymmetricDecomposition H P := by
  refine ⟨fun ht ↦ ⟨h, fun y₁ hy₁ y₂ hy₂ ↦ h.projRight_eq_zero_iff.mp ?_⟩, fun hs ↦ ?_⟩
  · simpa [torsionMap_apply] using LinearMap.congr_fun₂ ht ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  · exact LinearMap.ext fun p ↦ LinearMap.ext fun q ↦
      h.projRight_apply_of_mem_left (hs.lie_mem_left p.property q.property)
end ProjectionsAndTensors

/-! ### 3. Bilinear pairing identity and isotropy-kernel nondegeneracy criterion -/

section CurvaturePairing
variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing G] [LieAlgebra R G]
variable {H : LieSubalgebra R L} {P : Submodule R L} (h : IsReductiveDecomposition H P)

/-- Alternating bilinear *curvature pairing* `(p, q) ↦ v (φ (h.curvatureMap p q))`. -/
noncomputable def curvaturePairing (φ : H →ₗ⁅R⁆ G) (v : Module.Dual R G) :
    LinearMap.BilinForm R P :=
  LinearMap.mk₂ R (fun p q ↦ v (φ (h.curvatureMap p q)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])

@[simp, grind =] theorem curvaturePairing_apply (φ : H →ₗ⁅R⁆ G) (v : Module.Dual R G) (p q : P) :
    h.curvaturePairing φ v p q = v (φ (h.curvatureMap p q)) := rfl

theorem curvaturePairing_self (φ : H →ₗ⁅R⁆ G) (v : Module.Dual R G) (p : P) :
    h.curvaturePairing φ v p p = 0 := by simp

theorem curvaturePairing_isAlt (φ : H →ₗ⁅R⁆ G) (v : Module.Dual R G) :
    (h.curvaturePairing φ v).IsAlt := h.curvaturePairing_self φ v

theorem curvaturePairing_skew (φ : H →ₗ⁅R⁆ G) (v : Module.Dual R G) (p q : P) :
    h.curvaturePairing φ v p q = -h.curvaturePairing φ v q p := by
  rw [curvaturePairing_apply, curvaturePairing_apply, h.curvatureMap_skew p q, map_neg, map_neg]

variable {B : LinearMap.BilinForm R L} {φ : H →ₗ⁅R⁆ G} {v : Module.Dual R G} {X : H}

/-- **Bilinear pairing identity (asymmetric)**: `v (φ (h.projLeft ⁅p, q⁆)) = B X.1 ⁅p, q⁆`. -/
theorem dual_projLeft_lie_eq_bilinForm (hP : P ≤ B.orthogonal H.toSubmodule)
    (hX : ∀ a : H, v (φ a) = B X.val a.val) (p q : P) :
    v (φ (h.projLeft ⁅(p : L), (q : L)⁆)) = B X.val ⁅(p : L), (q : L)⁆ := by
  rw [hX (h.projLeft ⁅(p : L), (q : L)⁆)]
  have horth : B X.val (h.projRight ⁅(p : L), (q : L)⁆ : L) = 0 :=
    hP (h.projRight ⁅(p : L), (q : L)⁆).property X.val X.property
  conv_rhs => rw [← h.projLeft_add_projRight ⁅(p : L), (q : L)⁆]
  rw [map_add, horth, add_zero]

/-- **Symmetric bilinear pairing identity**: chain equalities for symmetric `L`-invariant `B`. -/
theorem dual_projLeft_lie_eq_bilinForm_symm (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant L)
    (hP : P ≤ B.orthogonal H.toSubmodule) (hX : ∀ a : H, v (φ a) = B a.val X.val) (p q : P) :
    v (φ (h.projLeft ⁅(p : L), (q : L)⁆)) = B ⁅(p : L), (q : L)⁆ X.val ∧
      B ⁅(p : L), (q : L)⁆ X.val = B X.val ⁅(p : L), (q : L)⁆ ∧
      B X.val ⁅(p : L), (q : L)⁆ = B ⁅X.val, (p : L)⁆ (q : L) := by
  have h1 := h.dual_projLeft_lie_eq_bilinForm hP (fun a ↦ (hX a).trans (hB_symm.eq _ _)) p q
  exact ⟨h1.trans (hB_symm.eq _ _), hB_symm.eq _ _, bilinForm_lie_eq_left hB_inv X.val p.val q.val⟩

section InvariantPairing
variable (hB_inv : B.lieInvariant L) (hP : P ≤ B.orthogonal H.toSubmodule)
include hB_inv hP
/-- **Curvature pairing–isotropy identity**: `-B.restrict P (h.isotropyRep X p) q`. -/
theorem curvaturePairing_eq_neg_bilinForm_isotropyRep (hX : ∀ a : H, v (φ a) = B X.val a.val)
    (p q : P) : h.curvaturePairing φ v p q = -B.restrict P (h.isotropyRep X p) q := by
  rw [curvaturePairing_apply, curvatureMap_apply, map_neg, map_neg,
    h.dual_projLeft_lie_eq_bilinForm hP hX p q, bilinForm_lie_eq_left hB_inv X.val p.val q.val]; rfl

theorem curvaturePairing_eq_bilinForm_lie_right (hX : ∀ a : H, v (φ a) = B X.val a.val) (p q : P) :
    h.curvaturePairing φ v p q = B ⁅(p : L), X.val⁆ (q : L) := by
  rw [h.curvaturePairing_eq_neg_bilinForm_isotropyRep hB_inv hP hX p q]
  change -B ⁅X.val, (p : L)⁆ (q : L) = B ⁅(p : L), X.val⁆ (q : L)
  rw [← lie_skew X.val (p : L), map_neg, LinearMap.neg_apply, neg_neg]

theorem curvaturePairing_eq_neg_bilinForm_symm (hB_symm : B.IsSymm)
    (hX : ∀ a : H, v (φ a) = B a.val X.val) (p q : P) :
    h.curvaturePairing φ v p q = -B ⁅(p : L), (q : L)⁆ X.val ∧
      -B ⁅(p : L), (q : L)⁆ X.val = B ⁅(p : L), X.val⁆ (q : L) := by
  have h1 : h.curvaturePairing φ v p q = -B ⁅(p : L), (q : L)⁆ X.val := by
    rw [curvaturePairing_apply, curvatureMap_apply, map_neg, map_neg,
      (h.dual_projLeft_lie_eq_bilinForm_symm hB_symm hB_inv hP hX p q).1]
  exact ⟨h1, h1.symm.trans (h.curvaturePairing_eq_bilinForm_lie_right hB_inv hP
    (fun a ↦ (hX a).trans (hB_symm.eq _ _)) p q)⟩
variable (hBP : (B.restrict P).SeparatingLeft)
include hBP
/-- **Kernel equality criterion**: `ker (h.curvaturePairing φ v) = ker (h.isotropyRep X)`. -/
theorem ker_curvaturePairing_eq_ker_isotropyRep (hX : ∀ a : H, v (φ a) = B X.val a.val) :
    LinearMap.ker (h.curvaturePairing φ v) = LinearMap.ker (h.isotropyRep X) := by
  ext p; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  refine ⟨fun hp ↦ hBP (h.isotropyRep X p) fun q ↦ ?_, fun hp q ↦ ?_⟩
  · have hq := hp q
    rwa [h.curvaturePairing_eq_neg_bilinForm_isotropyRep hB_inv hP hX p q, neg_eq_zero] at hq
  · rw [h.curvaturePairing_eq_neg_bilinForm_isotropyRep hB_inv hP hX p q, hp, map_zero,
      LinearMap.zero_apply, neg_zero]

/-- The curvature pairing of `v` is left-separating iff `h.isotropyRep X` has trivial kernel. -/
theorem separatingLeft_curvaturePairing_iff (hX : ∀ a : H, v (φ a) = B X.val a.val) :
    (h.curvaturePairing φ v).SeparatingLeft ↔ LinearMap.ker (h.isotropyRep X) = ⊥ := by
  rw [LinearMap.separatingLeft_iff_ker_eq_bot,
    h.ker_curvaturePairing_eq_ker_isotropyRep hB_inv hP hBP hX]

/-- The alternating curvature pairing of `v` is nondegenerate iff `h.isotropyRep X` has trivial
kernel. -/
theorem nondegenerate_curvaturePairing_iff (hX : ∀ a : H, v (φ a) = B X.val a.val) :
    (h.curvaturePairing φ v).Nondegenerate ↔ LinearMap.ker (h.isotropyRep X) = ⊥ :=
  ((h.curvaturePairing_isAlt φ v).isRefl.nondegenerate_iff_separatingLeft).trans
    (h.separatingLeft_curvaturePairing_iff hB_inv hP hBP hX)

/-- For symmetric `B`, the curvature pairing of `v` is nondegenerate iff `h.isotropyRep X` is
injective. -/
theorem nondegenerate_curvaturePairing_iff_of_isSymm (hB_symm : B.IsSymm)
    (hX : ∀ a : H, v (φ a) = B a.val X.val) :
    (h.curvaturePairing φ v).Nondegenerate ↔ Function.Injective (h.isotropyRep X) := by
  rw [h.nondegenerate_curvaturePairing_iff hB_inv hP hBP (fun a ↦ (hX a).trans (hB_symm.eq _ _)),
    LinearMap.ker_eq_bot]
end InvariantPairing
end CurvaturePairing
end IsReductiveDecomposition

/-! ### 4. Wang's theorem (algebraic level for homogeneous principal bundles) -/

section WangTheorem
variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing G] [LieAlgebra R G]
variable {H : LieSubalgebra R L} {P : Submodule R L}

/-- `Λ : L →ₗ[R] G` is a *Wang connection map* for `φ : H →ₗ⁅R⁆ G` (extends `φ`, `ad(H)`-equiv.). -/
def IsWangConnectionMap (φ : H →ₗ⁅R⁆ G) (Λ : L →ₗ[R] G) : Prop :=
  (∀ a : H, Λ a = φ a) ∧ ∀ a : H, ∀ x : L, Λ ⁅(a : L), x⁆ = ⁅φ a, Λ x⁆

@[simp, grind =] theorem isWangConnectionMap_iff {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G} :
    IsWangConnectionMap φ Λ ↔
      (∀ a : H, Λ a = φ a) ∧ ∀ a : H, ∀ x : L, Λ ⁅(a : L), x⁆ = ⁅φ a, Λ x⁆ := Iff.rfl

theorem IsWangConnectionMap.apply_left {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G}
    (hΛ : IsWangConnectionMap φ Λ) (a : H) : Λ a = φ a := hΛ.1 a

theorem IsWangConnectionMap.map_lie_left {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G}
    (hΛ : IsWangConnectionMap φ Λ) (a : H) (x : L) : Λ ⁅(a : L), x⁆ = ⁅φ a, Λ x⁆ := hΛ.2 a x

/-- `Λₘ : P →ₗ[R] G` is a *Wang horizontal map* if it intertwines `h.isotropyRep` with `ad ∘ φ`. -/
def IsWangHorizontalMap (h : IsReductiveDecomposition H P) (φ : H →ₗ⁅R⁆ G) (Λₘ : P →ₗ[R] G) :
    Prop := ∀ a : H, ∀ p : P, Λₘ (h.isotropyRep a p) = ⁅φ a, Λₘ p⁆

@[simp, grind =] theorem isWangHorizontalMap_iff {h : IsReductiveDecomposition H P}
    {φ : H →ₗ⁅R⁆ G} {Λₘ : P →ₗ[R] G} :
    IsWangHorizontalMap h φ Λₘ ↔ ∀ a : H, ∀ p : P, Λₘ (h.isotropyRep a p) = ⁅φ a, Λₘ p⁆ := Iff.rfl

theorem isWangHorizontalMap_zero (h : IsReductiveDecomposition H P) (φ : H →ₗ⁅R⁆ G) :
    IsWangHorizontalMap h φ 0 := fun _ _ ↦ by simp only [LinearMap.zero_apply, lie_zero]

/-- Algebraic *Wang curvature* `L →ₗ[R] L →ₗ[R] G`, `(x, y) ↦ ⁅Λ x, Λ y⁆ - Λ ⁅x, y⁆`. -/
def wangCurvature (Λ : L →ₗ[R] G) : L →ₗ[R] L →ₗ[R] G :=
  LinearMap.mk₂ R (fun x y ↦ ⁅Λ x, Λ y⁆ - Λ ⁅x, y⁆)
    (fun _ _ _ ↦ by simp only [map_add, add_lie]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_lie, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, lie_smul, smul_sub])

@[simp, grind =] theorem wangCurvature_apply (Λ : L →ₗ[R] G) (x y : L) :
    wangCurvature Λ x y = ⁅Λ x, Λ y⁆ - Λ ⁅x, y⁆ := rfl

theorem wangCurvature_self (Λ : L →ₗ[R] G) (x : L) : wangCurvature Λ x x = 0 := by simp

theorem wangCurvature_isAlt (Λ : L →ₗ[R] G) : (wangCurvature Λ).IsAlt := wangCurvature_self Λ

theorem wangCurvature_skew (Λ : L →ₗ[R] G) (x y : L) :
    wangCurvature Λ x y = -wangCurvature Λ y x := by
  rw [wangCurvature_apply, wangCurvature_apply, ← lie_skew (Λ x) (Λ y), ← lie_skew x y, map_neg]
  abel

theorem wangCurvature_eq_zero_iff (Λ : L →ₗ[R] G) :
    wangCurvature Λ = 0 ↔ ∀ x y : L, Λ ⁅x, y⁆ = ⁅Λ x, Λ y⁆ := by
  refine ⟨fun h0 x y ↦ ?_, fun hhom ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  · have hxy := LinearMap.congr_fun₂ h0 x y
    simp only [wangCurvature_apply, LinearMap.zero_apply, sub_eq_zero] at hxy; exact hxy.symm
  · simp only [wangCurvature_apply, LinearMap.zero_apply, hhom x y, sub_self]

/-- Horizontality (left and right slots) and `ad(H)`-equivariance of `wangCurvature`. -/
theorem wangCurvature_eq_zero_of_mem_left {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G}
    (hΛ : IsWangConnectionMap φ Λ) {a : L} (ha : a ∈ H) (y : L) : wangCurvature Λ a y = 0 := by
  rw [wangCurvature_apply, hΛ.apply_left ⟨a, ha⟩, hΛ.map_lie_left ⟨a, ha⟩ y, sub_self]

theorem wangCurvature_eq_zero_of_mem_right {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G}
    (hΛ : IsWangConnectionMap φ Λ) (x : L) {a : L} (ha : a ∈ H) : wangCurvature Λ x a = 0 := by
  rw [wangCurvature_skew, wangCurvature_eq_zero_of_mem_left hΛ ha x, neg_zero]

theorem wangCurvature_lie_equivariant {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G}
    (hΛ : IsWangConnectionMap φ Λ) (a : H) (x y : L) : ⁅φ a, wangCurvature Λ x y⁆ =
    wangCurvature Λ ⁅(a : L), x⁆ y + wangCurvature Λ x ⁅(a : L), y⁆ := by
  simp only [wangCurvature_apply, lie_sub]
  rw [leibniz_lie (φ a) (Λ x) (Λ y), ← hΛ.map_lie_left a x, ← hΛ.map_lie_left a y,
    ← hΛ.map_lie_left a ⁅x, y⁆, leibniz_lie (a : L) x y, map_add]; abel

namespace IsReductiveDecomposition
variable (h : IsReductiveDecomposition H P)
/-- The *canonical Wang connection map* `x ↦ φ (h.projLeft x)` of `(h, φ)`. -/
noncomputable def canonicalWangMap (φ : H →ₗ⁅R⁆ G) : L →ₗ[R] G := φ.toLinearMap.comp h.projLeft

theorem canonicalWangMap_def (φ : H →ₗ⁅R⁆ G) :
    h.canonicalWangMap φ = φ.toLinearMap.comp h.projLeft := rfl

@[simp, grind =] theorem canonicalWangMap_apply (φ : H →ₗ⁅R⁆ G) (x : L) :
    h.canonicalWangMap φ x = φ (h.projLeft x) := rfl

theorem canonicalWangMap_apply_left (φ : H →ₗ⁅R⁆ G) (a : H) : h.canonicalWangMap φ a = φ a := by
  rw [canonicalWangMap_apply, h.projLeft_coe_left]

theorem canonicalWangMap_apply_right (φ : H →ₗ⁅R⁆ G) (p : P) : h.canonicalWangMap φ p = 0 := by
  rw [canonicalWangMap_apply, h.projLeft_coe_right, map_zero]

theorem isWangConnectionMap_canonicalWangMap (φ : H →ₗ⁅R⁆ G) :
    IsWangConnectionMap φ (h.canonicalWangMap φ) :=
  ⟨h.canonicalWangMap_apply_left φ, fun a x ↦ by
    rw [canonicalWangMap_apply, h.projLeft_lie_of_mem_left a x, φ.map_lie, canonicalWangMap_apply]⟩

/-- **Wang's theorem (algebraic correspondence)** between `IsWangConnectionMap` and
`IsWangHorizontalMap`. -/
noncomputable def wangEquiv (φ : H →ₗ⁅R⁆ G) :
    { Λ : L →ₗ[R] G // IsWangConnectionMap φ Λ } ≃
      { Λₘ : P →ₗ[R] G // IsWangHorizontalMap h φ Λₘ } where
  toFun Λ := ⟨Λ.val.comp P.subtype, fun a p ↦ Λ.property.map_lie_left a p.val⟩
  invFun Λₘ := ⟨h.canonicalWangMap φ + Λₘ.val.comp h.projRight,
    ⟨fun a ↦ by simp only [LinearMap.add_apply, LinearMap.comp_apply,
        h.canonicalWangMap_apply_left, h.projRight_coe_left, map_zero, add_zero],
     fun a x ↦ by simp only [LinearMap.add_apply, LinearMap.comp_apply, canonicalWangMap_apply,
        h.projLeft_lie_of_mem_left, h.projRight_lie_of_mem_left, φ.map_lie, Λₘ.property a,
            lie_add]⟩⟩
  left_inv Λ := Subtype.ext <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, canonicalWangMap_apply,
      Submodule.coe_subtype]
    rw [← Λ.property.apply_left (h.projLeft x), ← map_add, h.projLeft_add_projRight x]
  right_inv Λₘ := Subtype.ext <| LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.add_apply,
      h.canonicalWangMap_apply_right, h.projRight_coe_right, zero_add]

theorem wangEquiv_def (φ : H →ₗ⁅R⁆ G) (Λ : { Λ : L →ₗ[R] G // IsWangConnectionMap φ Λ }) :
    (h.wangEquiv φ Λ).val = Λ.val.comp P.subtype := rfl

@[simp, grind =] theorem wangEquiv_apply_val (φ : H →ₗ⁅R⁆ G)
    (Λ : { Λ : L →ₗ[R] G // IsWangConnectionMap φ Λ }) (p : P) : (h.wangEquiv φ Λ).val p =
        Λ.val p :=
  rfl

@[simp, grind =] theorem wangEquiv_symm_apply_val (φ : H →ₗ⁅R⁆ G)
    (Λₘ : { Λₘ : P →ₗ[R] G // IsWangHorizontalMap h φ Λₘ }) (x : L) :
    ((h.wangEquiv φ).symm Λₘ).val x = φ (h.projLeft x) + Λₘ.val (h.projRight x) := rfl

theorem wangEquiv_canonicalWangMap (φ : H →ₗ⁅R⁆ G) :
    (h.wangEquiv φ ⟨h.canonicalWangMap φ, h.isWangConnectionMap_canonicalWangMap φ⟩).val = 0 := by
  ext p; simp [h.canonicalWangMap_apply_right]

theorem wangEquiv_symm_zero (φ : H →ₗ⁅R⁆ G) :
    ((h.wangEquiv φ).symm ⟨0, isWangHorizontalMap_zero h φ⟩).val = h.canonicalWangMap φ := by
  ext x; simp

/-- Horizontal reduction and curvature formulas for Wang connection maps. -/
theorem wangCurvature_eq_projRight {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G} (hΛ : IsWangConnectionMap φ Λ)
    (x y : L) : wangCurvature Λ x y = wangCurvature Λ (h.projRight x) (h.projRight y) := by
  conv_lhs => rw [← h.projLeft_add_projRight x, ← h.projLeft_add_projRight y]
  simp only [map_add, LinearMap.add_apply, wangCurvature_eq_zero_of_mem_left hΛ
      (h.projLeft x).property,
    wangCurvature_eq_zero_of_mem_right hΛ _ (h.projLeft y).property, zero_add, add_zero]

theorem wangCurvature_apply_right {φ : H →ₗ⁅R⁆ G} {Λ : L →ₗ[R] G} (hΛ : IsWangConnectionMap φ Λ)
    (p q : P) :
    wangCurvature Λ p q = ⁅Λ p, Λ q⁆ - Λ (h.torsionMap p q) + φ (h.curvatureMap p q) := by
  rw [wangCurvature_apply, curvatureMap_apply, map_neg]
  conv_lhs => rw [← h.projLeft_add_projRight ⁅(p : L), (q : L)⁆]
  rw [map_add, hΛ.apply_left (h.projLeft ⁅(p : L), (q : L)⁆)]
  change ⁅Λ p, Λ q⁆ - (φ (h.projLeft ⁅(p : L), (q : L)⁆) + Λ (h.torsionMap p q)) = _; abel

/-- **Wang's curvature formula** and **Kobayashi–Nomizu canonical curvature formula**. -/
theorem wangCurvature_wangEquiv_symm (φ : H →ₗ⁅R⁆ G)
    (Λₘ : { Λₘ : P →ₗ[R] G // IsWangHorizontalMap h φ Λₘ }) (p q : P) :
    wangCurvature ((h.wangEquiv φ).symm Λₘ).val p q =
      ⁅Λₘ.val p, Λₘ.val q⁆ - Λₘ.val (h.torsionMap p q) + φ (h.curvatureMap p q) := by
  rw [h.wangCurvature_apply_right ((h.wangEquiv φ).symm Λₘ).property p q]
  simp only [wangEquiv_symm_apply_val, h.projLeft_coe_right, h.projRight_coe_right, map_zero,
    zero_add]

/-- The Wang curvature of the canonical connection map equals `φ ∘ h.curvatureMap` on `P × P`. -/
theorem wangCurvature_canonicalWangMap (φ : H →ₗ⁅R⁆ G) (p q : P) :
    wangCurvature (h.canonicalWangMap φ) p q = φ (h.curvatureMap p q) := by
  rw [h.wangCurvature_apply_right (h.isWangConnectionMap_canonicalWangMap φ) p q,
    h.canonicalWangMap_apply_right, h.canonicalWangMap_apply_right,
    h.canonicalWangMap_apply_right, lie_zero, sub_zero, zero_add]

/-- Explicit negative-projection formula for the canonical Wang curvature on `P × P`. -/
theorem wangCurvature_canonicalWangMap_eq_neg_projLeft (φ : H →ₗ⁅R⁆ G) (p q : P) :
    wangCurvature (h.canonicalWangMap φ) p q = -φ (h.projLeft ⁅(p : L), (q : L)⁆) := by
  rw [h.wangCurvature_canonicalWangMap φ p q, curvatureMap_apply, map_neg]
end IsReductiveDecomposition

namespace IsSymmetricDecomposition
/-- **Wang's curvature formula for symmetric pairs**: torsion vanishes. -/
theorem wangCurvature_wangEquiv_symm {H : LieSubalgebra R L} {P : Submodule R L}
    (hs : IsSymmetricDecomposition H P) (φ : H →ₗ⁅R⁆ G)
    (Λₘ : { Λₘ : P →ₗ[R] G // IsWangHorizontalMap hs.isReductiveDecomposition φ Λₘ }) (p q : P) :
    wangCurvature ((hs.isReductiveDecomposition.wangEquiv φ).symm Λₘ).val p q =
      ⁅Λₘ.val p, Λₘ.val q⁆ - φ (hs.isReductiveDecomposition.projLeft ⁅(p : L), (q : L)⁆) := by
  rw [hs.isReductiveDecomposition.wangCurvature_wangEquiv_symm φ Λₘ p q,
    hs.isReductiveDecomposition.torsionMap_eq_zero_iff_isSymmetricDecomposition.mpr hs,
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero,
    IsReductiveDecomposition.curvatureMap_apply, map_neg, sub_eq_add_neg]
end IsSymmetricDecomposition
end WangTheorem

/-! ### 5. Concrete `[Nontrivial]` witnesses on `so(3)` and `so(3) × so(2)` -/

namespace Orthogonal
section Witnesses
open Matrix

/-- The `ad`-invariant trace bilinear form `(A, C) ↦ tr(A C)` on `so n ℝ`. -/
def soTraceForm (n : Type*) [Fintype n] [DecidableEq n] : LinearMap.BilinForm ℝ (so n ℝ) :=
  LinearMap.mk₂ ℝ (fun A C ↦ Matrix.trace (A.val * C.val))
    (fun A B C ↦ by change ((A.val + B.val) * C.val).trace = _; rw [add_mul, trace_add])
    (fun c A C ↦ by
      change (c • A.val * C.val).trace = _
      rw [smul_mul_assoc, trace_smul, smul_eq_mul])
    (fun A B C ↦ by change (A.val * (B.val + C.val)).trace = _; rw [mul_add, trace_add])
    (fun c A C ↦ by
      change (A.val * c • C.val).trace = _
      rw [mul_smul_comm, trace_smul, smul_eq_mul])

@[simp, grind =] theorem soTraceForm_apply {n : Type*} [Fintype n] [DecidableEq n] (A C : so n ℝ) :
    soTraceForm n A C = Matrix.trace (A.val * C.val) := rfl

/-- The trace form `soTraceForm n` on `so n ℝ` is symmetric. -/
theorem soTraceForm_isSymm (n : Type*) [Fintype n] [DecidableEq n] : (soTraceForm n).IsSymm :=
  ⟨fun A C ↦ trace_mul_comm A.val C.val⟩

/-- The trace form `soTraceForm n` on `so n ℝ` is `ad`-invariant. -/
theorem soTraceForm_lieInvariant (n : Type*) [Fintype n] [DecidableEq n] :
    (soTraceForm n).lieInvariant (so n ℝ) := fun A B C ↦ by
  change ((A.val * B.val - B.val * A.val) * C.val).trace =
      -(B.val * (A.val * C.val - C.val * A.val)).trace
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc B.val A.val C.val, ← mul_assoc B.val
      C.val A.val,
    trace_mul_cycle B.val C.val A.val]; ring

private lemma skew_swap {n : Type*} [Fintype n] [DecidableEq n] (A : so n ℝ) (i j : n) :
    A.val j i = -A.val i j := by
  have h := congrFun (congrFun ((mem_so n ℝ A.val).mp A.property) i) j
  simpa only [transpose_apply, Matrix.neg_apply] using h

private lemma skew_diag {n : Type*} [Fintype n] [DecidableEq n] (A : so n ℝ) (i : n) :
    A.val i i = 0 := by have h := skew_swap A i i; linarith

/-- Explicit negative sum-of-squares formula for `soTraceForm n A A` on `so n ℝ`. -/
theorem soTraceForm_self_eq_neg_sum_sq {n : Type*} [Fintype n] [DecidableEq n] (A : so n ℝ) :
    soTraceForm n A A = -∑ i : n, ∑ j : n, (A.val i j) ^ 2 := by
  rw [soTraceForm_apply, Matrix.trace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [skew_swap A i j]; ring

/-- Negative-semidefiniteness of `soTraceForm n` on `so n ℝ`. -/
theorem soTraceForm_self_nonpos {n : Type*} [Fintype n] [DecidableEq n] (A : so n ℝ) :
    soTraceForm n A A ≤ 0 := by
  rw [soTraceForm_self_eq_neg_sum_sq, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Negative-definiteness of `soTraceForm n`: `soTraceForm n A A = 0 ↔ A = 0`. -/
theorem soTraceForm_self_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] {A : so n ℝ} :
    soTraceForm n A A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  rw [soTraceForm_self_eq_neg_sum_sq, neg_eq_zero] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    h1 j (Finset.mem_univ j))

/-- The trace bilinear form `soTraceForm n` is nondegenerate on `so n ℝ`. -/
theorem soTraceForm_nondegenerate (n : Type*) [Fintype n] [DecidableEq n] :
    (soTraceForm n).Nondegenerate :=
  (soTraceForm_isSymm n).isRefl.nondegenerate_iff_separatingLeft.mpr fun _ hA ↦
    soTraceForm_self_eq_zero_iff.mp (hA _)

private lemma so3_ext {A C : so (Fin 3) ℝ} (h01 : A.val 0 1 = C.val 0 1) (h02 : A.val 0 2 =
    C.val 0 2)
    (h12 : A.val 1 2 = C.val 1 2) : A = C := Subtype.ext <| Matrix.ext fun i j ↦ match i, j with
  | 0, 0 | 1, 1 | 2, 2 => (skew_diag A _).trans (skew_diag C _).symm
  | 0, 1 => h01 | 0, 2 => h02 | 1, 2 => h12
  | 1, 0 => by rw [skew_swap A 0 1, skew_swap C 0 1, h01]
  | 2, 0 => by rw [skew_swap A 0 2, skew_swap C 0 2, h02]
  | 2, 1 => by rw [skew_swap A 1 2, skew_swap C 1 2, h12]

private lemma so2_ext {A C : so (Fin 2) ℝ} (h01 : A.val 0 1 = C.val 0 1) : A = C :=
  Subtype.ext <| Matrix.ext fun i j ↦ match i, j with
    | 0, 0 | 1, 1 => (skew_diag A _).trans (skew_diag C _).symm
    | 0, 1 => h01 | 1, 0 => by rw [skew_swap A 0 1, skew_swap C 0 1, h01]

private def mkSo3 (x y z : ℝ) : so (Fin 3) ℝ :=
  ⟨Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 1 => x | 1, 0 => -x | 0, 2 => y | 2, 0 => -y | 1, 2 => z | 2, 1 => -z | _, _ => 0,
    by rw [mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma lie_mkSo3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) : ⁅mkSo3 x₁ y₁ z₁, mkSo3 x₂ y₂ z₂⁆ =
    mkSo3 (-(y₁ * z₂ - z₁ * y₂)) (x₁ * z₂ - z₁ * x₂) (-(x₁ * y₂ - y₁ * x₂)) := by
  apply so3_ext <;>
    (change ((mkSo3 x₁ y₁ z₁).val * (mkSo3 x₂ y₂ z₂).val -
      (mkSo3 x₂ y₂ z₂).val * (mkSo3 x₁ y₁ z₁).val) _ _ = _;
     simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mkSo3, of_apply]; ring)

private def mkSo2 (t : ℝ) : so (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 1 => t | 1, 0 => -t | _, _ => 0,
    by rw [mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma lie_so2_eq_zero (A C : so (Fin 2) ℝ) : ⁅A, C⁆ = 0 := by
  apply so2_ext (C := 0); change (A.val * C.val - C.val * A.val) 0 1 = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, skew_diag]; ring

private lemma so3_trace_mul (A C : so (Fin 3) ℝ) : (A.val * C.val).trace =
    -2 * (A.val 0 1 * C.val 0 1 + A.val 0 2 * C.val 0 2 + A.val 1 2 * C.val 1 2) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, skew_diag,
    skew_swap A 0 1, skew_swap A 0 2, skew_swap A 1 2,
    skew_swap C 0 1, skew_swap C 0 2, skew_swap C 1 2]; ring

/-- The upper-left `so(2)` Lie subalgebra of `so (Fin 3) ℝ` (`A 0 2 = 0 ∧ A 1 2 = 0`). -/
def so2InSo3 : LieSubalgebra ℝ (so (Fin 3) ℝ) where
  carrier := { A : so (Fin 3) ℝ | A.val 0 2 = 0 ∧ A.val 1 2 = 0 }
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A C} hA hC := ⟨by change A.val 0 2 + C.val 0 2 = 0; linarith [hA.1, hC.1],
    by change A.val 1 2 + C.val 1 2 = 0; linarith [hA.2, hC.2]⟩
  smul_mem' c {A} hA := ⟨by change c * A.val 0 2 = 0; simp [hA.1],
    by change c * A.val 1 2 = 0; simp [hA.2]⟩
  lie_mem' {A C} hA hC := by
    rw [so3_ext (A := A) (C := mkSo3 (A.val 0 1) 0 0) rfl hA.1 hA.2,
      so3_ext (A := C) (C := mkSo3 (C.val 0 1) 0 0) rfl hC.1 hC.2, lie_mkSo3]
    exact ⟨by norm_num [mkSo3], by norm_num [mkSo3]⟩

@[simp, grind =] theorem mem_so2InSo3_iff {A : so (Fin 3) ℝ} :
    A ∈ so2InSo3 ↔ A.val 0 2 = 0 ∧ A.val 1 2 = 0 := Iff.rfl

private lemma mem_orth_so2_iff {A : so (Fin 3) ℝ} :
    A ∈ (soTraceForm (Fin 3)).orthogonal so2InSo3.toSubmodule ↔ A.val 0 1 = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h ↦ ?_, fun h B hB ↦ by rw [soTraceForm_apply, so3_trace_mul, hB.1, hB.2, h]; ring⟩
  have hJ := h (mkSo3 1 0 0) ⟨rfl, rfl⟩; rw [soTraceForm_apply, so3_trace_mul] at hJ
  change -2 * (1 * A.val 0 1 + 0 * A.val 0 2 + 0 * A.val 1 2) = 0 at hJ; linarith

/-- `(so2InSo3, (soTraceForm (Fin 3)).orthogonal so2InSo3.toSubmodule)` is symmetric in `so(3)`. -/
theorem isSymmetricDecomposition_so2_so3 :
    IsSymmetricDecomposition so2InSo3 ((soTraceForm (Fin 3)).orthogonal so2InSo3.toSubmodule) := by
  have hc : IsCompl so2InSo3.toSubmodule
      ((soTraceForm (Fin 3)).orthogonal so2InSo3.toSubmodule) :=
    ⟨Submodule.disjoint_def.mpr fun _ hA hP ↦ so3_ext (C := 0) (mem_orth_so2_iff.mp hP) hA.1 hA.2,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun A _ ↦ Submodule.mem_sup.mpr
        ⟨mkSo3 (A.val 0 1) 0 0, ⟨rfl, rfl⟩, mkSo3 0 (A.val 0 2)
            (A.val 1 2), mem_orth_so2_iff.mpr rfl,
          so3_ext (by simp [mkSo3]) (by simp [mkSo3]) (by simp [mkSo3])⟩⟩
  refine ⟨isReductiveDecomposition_orthogonal (soTraceForm_lieInvariant (Fin 3)) hc,
    fun P₁ hP₁ P₂ hP₂ ↦ ?_⟩
  rw [so3_ext (A := P₁) (C := mkSo3 0 (P₁.val 0 2) (P₁.val 1 2)) (mem_orth_so2_iff.mp hP₁) rfl rfl,
    so3_ext (A := P₂) (C := mkSo3 0 (P₂.val 0 2) (P₂.val 1 2)) (mem_orth_so2_iff.mp hP₂) rfl rfl,
    lie_mkSo3]; exact ⟨by norm_num [mkSo3], by norm_num [mkSo3]⟩

/-- Positive and negative witnesses on `so(3)`: nonzero canonical Wang connection and curvature,
nondegenerate curvature pairing, and failures of `IsWangConnectionMap` / `IsWangHorizontalMap`. -/
theorem exists_nontrivial_wangCurvature_and_nondegenerate_pairing_so3 :
    let h := isSymmetricDecomposition_so2_so3.isReductiveDecomposition
    ∃ (v : Module.Dual ℝ so2InSo3)
      (Λₘ : (soTraceForm (Fin 3)).orthogonal so2InSo3.toSubmodule →ₗ[ℝ] so2InSo3),
      h.canonicalWangMap LieHom.id ≠ 0 ∧ wangCurvature (h.canonicalWangMap LieHom.id) ≠ 0 ∧
      (h.curvaturePairing LieHom.id v).Nondegenerate ∧
      ¬ IsWangConnectionMap (LieHom.id : so2InSo3 →ₗ⁅ℝ⁆ so2InSo3) (0 : so (Fin 3) ℝ →ₗ[ℝ] _) ∧
      ¬ IsWangHorizontalMap h LieHom.id Λₘ := by
  intro h; let J : so2InSo3 := ⟨mkSo3 1 0 0, ⟨rfl, rfl⟩⟩
  let P := (soTraceForm (Fin 3)).orthogonal so2InSo3.toSubmodule
  let Λₘ : P →ₗ[ℝ] so2InSo3 :=
    { toFun p := p.val.val 0 2 • J, map_add' _ _ := by simp [add_smul]
      map_smul' _ _ := by simp [mul_smul] }
  refine ⟨((soTraceForm (Fin 3)).restrict so2InSo3.toSubmodule) J, Λₘ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have hJ := LinearMap.congr_fun h0 J.val
    rw [h.canonicalWangMap_apply_left, LieHom.id_apply, LinearMap.zero_apply] at hJ
    have hc := congrArg (fun A : so2InSo3 ↦ A.val.val 0 1) hJ; norm_num [J, mkSo3] at hc
  · intro h0; let p : P := ⟨mkSo3 0 1 0, mem_orth_so2_iff.mpr rfl⟩
    let q : P := ⟨mkSo3 0 0 1, mem_orth_so2_iff.mpr rfl⟩
    have hpq : wangCurvature (h.canonicalWangMap LieHom.id) p.val q.val = 0 := by
      simpa using congrArg (fun f : so (Fin 3) ℝ →ₗ[ℝ] so
          (Fin 3) ℝ →ₗ[ℝ] so2InSo3 ↦ f p.val q.val) h0
    have hbr : ⁅p.val, q.val⁆ = -J.val := by
      change ⁅mkSo3 0 1 0, mkSo3 0 0 1⁆ = -mkSo3 1 0 0
      rw [lie_mkSo3]; apply so3_ext <;> norm_num [mkSo3]
    rw [h.wangCurvature_canonicalWangMap_eq_neg_projLeft LieHom.id p q, LieHom.id_apply, hbr,
      map_neg, h.projLeft_coe_left, neg_neg] at hpq
    have hc := congrArg (fun A : so2InSo3 ↦ A.val.val 0 1) hpq; norm_num [J, mkSo3] at hc
  · have hBP := separatingLeft_restrict_orthogonal (soTraceForm_nondegenerate (Fin 3)).1
      (soTraceForm_isSymm (Fin 3)).isRefl isSymmetricDecomposition_so2_so3.isCompl.codisjoint
    rw [h.nondegenerate_curvaturePairing_iff (soTraceForm_lieInvariant (Fin 3)) le_rfl hBP
      (X := J) (fun _ ↦ rfl), Submodule.eq_bot_iff]
    intro p hp; rw [LinearMap.mem_ker] at hp; have hp0 : p.val.val 0 1 = 0 :=
        mem_orth_so2_iff.mp p.property
    have hbr : ⁅J.val, p.val⁆ = mkSo3 0 (p.val.val 1 2) (-(p.val.val 0 2)) := by
      conv_lhs => rw [so3_ext (A := p.val) (C :=
          mkSo3 0 (p.val.val 0 2) (p.val.val 1 2)) hp0 rfl rfl]
      change ⁅mkSo3 1 0 0, mkSo3 0 (p.val.val 0 2) (p.val.val 1 2)⁆ = _
      rw [lie_mkSo3]; apply so3_ext <;> simp [mkSo3]
    have hzero : ⁅J.val, p.val⁆ = 0 := by simpa using congrArg Subtype.val hp
    rw [hbr] at hzero
    exact Subtype.ext (so3_ext (C := 0) hp0
      (neg_eq_zero.mp (congrArg (fun A : so (Fin 3) ℝ ↦ A.val 1 2) hzero))
      (congrArg (fun A : so (Fin 3) ℝ ↦ A.val 0 2) hzero))
  · intro h0; have hc :=
      congrArg (fun A : so2InSo3 ↦ A.val.val 0 1) (h0.1 J); norm_num [J, mkSo3] at hc
  · intro hH; let q : P := ⟨mkSo3 0 0 1, mem_orth_so2_iff.mpr rfl⟩
    have hJq := congrArg (fun A : so2InSo3 ↦ A.val.val 0 1) (hH J q)
    have hbr : (h.isotropyRep J q).val = mkSo3 0 1 0 := by
      change ⁅mkSo3 1 0 0, mkSo3 0 0 1⁆ = mkSo3 0 1 0
      rw [lie_mkSo3]; apply so3_ext <;> norm_num [mkSo3]
    rw [LieHom.id_apply, show Λₘ q = 0 by simp [Λₘ, q, mkSo3], lie_zero] at hJq
    change (h.isotropyRep J q).val.val 0 2 * 1 = 0 at hJq; rw [hbr] at hJq; norm_num [mkSo3] at hJq

/-- Sharpness witness on `so(3) × so(2)`: a tilted non-`B`-orthogonal, non-symmetric reductive
complement `(H, P')` (with `B` nondegenerate on `L`, `H`, and `P'`) refuting both pairing
identities when orthogonality is dropped. -/
theorem exists_nonorthogonal_reductive_pairing_counterexample :
    let L := so (Fin 3) ℝ × so (Fin 2) ℝ
    ∃ (H : LieSubalgebra ℝ L) (P' : Submodule ℝ L) (h : IsReductiveDecomposition H P')
      (B : LinearMap.BilinForm ℝ L) (X : H) (v : Module.Dual ℝ H) (p q : P'),
      B.IsSymm ∧ B.lieInvariant L ∧ B.Nondegenerate ∧ (B.restrict H.toSubmodule).Nondegenerate ∧
        (B.restrict P').Nondegenerate ∧ ¬ IsSymmetricDecomposition H P' ∧
        (∀ a : H, v a = B X.val a.val) ∧ ¬ (P' ≤ B.orthogonal H.toSubmodule) ∧
        v (h.projLeft ⁅(p : L), (q : L)⁆) ≠ B X.val ⁅(p : L), (q : L)⁆ ∧
        h.curvaturePairing LieHom.id v p q ≠ -B.restrict P' (h.isotropyRep X p) q := by
  intro L
  let B : LinearMap.BilinForm ℝ L :=
    (soTraceForm (Fin 3)).comp (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (soTraceForm (Fin 2)).comp (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)
  have hB_symm : B.IsSymm := ⟨fun u w ↦ congrArg₂ (· + ·)
    ((soTraceForm_isSymm (Fin 3)).eq u.1 w.1) ((soTraceForm_isSymm (Fin 2)).eq u.2 w.2)⟩
  have hB_inv : B.lieInvariant L := fun u w z ↦ by
    have h1 := soTraceForm_lieInvariant (Fin 3) u.1 w.1 z.1
    have h2 := soTraceForm_lieInvariant (Fin 2) u.2 w.2 z.2
    change soTraceForm (Fin 3) ⁅u.1, w.1⁆ z.1 + soTraceForm (Fin 2) ⁅u.2, w.2⁆ z.2 =
      -(soTraceForm (Fin 3) w.1 ⁅u.1, z.1⁆ + soTraceForm (Fin 2) w.2 ⁅u.2, z.2⁆); linarith
  have hB_negdef : ∀ u : L, B u u = 0 → u = 0 := fun u hu ↦ by
    change soTraceForm (Fin 3) u.1 u.1 + soTraceForm (Fin 2) u.2 u.2 = 0 at hu
    have := soTraceForm_self_nonpos u.1; have := soTraceForm_self_nonpos u.2
    exact Prod.ext (soTraceForm_self_eq_zero_iff.mp (by linarith))
      (soTraceForm_self_eq_zero_iff.mp (by linarith))
  have hB_nd_sub : ∀ W : Submodule ℝ L, (B.restrict W).Nondegenerate := fun W ↦
    (hB_symm.restrict W).isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦
      Subtype.ext (hB_negdef u.val (hu u))
  let H : LieSubalgebra ℝ L :=
    { carrier := { u : L | u.1 = 0 }, zero_mem' := rfl
      add_mem' := fun {u w} hu hw ↦ by change u.1 + w.1 = 0; rw [hu, hw, add_zero]
      smul_mem' := fun c {u} hu ↦ by change c • u.1 = 0; rw [hu, smul_zero]
      lie_mem' := fun {u w} hu _ ↦ by change ⁅u.1, w.1⁆ = 0; rw [hu, zero_lie] }
  let P' : Submodule ℝ L :=
    { carrier := { u : L | u.2.val 0 1 = u.1.val 0 1 }, zero_mem' := rfl
      add_mem' := fun {u w} hu hw ↦ by
        change u.2.val 0 1 + w.2.val 0 1 = u.1.val 0 1 + w.1.val 0 1
        exact congrArg₂ (· + ·) hu hw
      smul_mem' := fun c {u} hu ↦ by change c * u.2.val 0 1 = c * u.1.val 0 1; rw [hu] }
  have hc : IsCompl H.toSubmodule P' := ⟨Submodule.disjoint_def.mpr fun u hu hp ↦ by
    have h1 : u.1 = 0 := hu; change u.2.val 0 1 = u.1.val 0 1 at hp; rw [h1] at hp
    exact Prod.ext h1 (so2_ext (C := 0) hp), codisjoint_iff.mpr <| eq_top_iff.mpr fun u _ ↦
      Submodule.mem_sup.mpr ⟨(0, u.2 - mkSo2 (u.1.val 0 1)), rfl,
        (u.1, mkSo2 (u.1.val 0 1)), rfl, Prod.ext (zero_add _) (sub_add_cancel _ _)⟩⟩
  have hH_central : ∀ a ∈ H, ∀ x : L, ⁅a, x⁆ = 0 := fun a ha x ↦
    Prod.ext (by change ⁅a.1, x.1⁆ = 0; rw [ha, zero_lie]) (lie_so2_eq_zero a.2 x.2)
  have h : IsReductiveDecomposition H P' :=
    ⟨hc, fun a ha y _ ↦ by rw [hH_central a ha y]; exact P'.zero_mem⟩
  let X : H := ⟨(0, mkSo2 1), rfl⟩; let v : Module.Dual ℝ H := (B.restrict H.toSubmodule) X
  let p : P' := ⟨(mkSo3 0 1 0, 0), rfl⟩; let q : P' := ⟨(mkSo3 0 0 1, 0), rfl⟩
  have htr2 : soTraceForm (Fin 2) (mkSo2 1) (mkSo2 1) = -2 := by
    rw [soTraceForm_self_eq_neg_sum_sq]; norm_num [Fin.sum_univ_two, mkSo2]
  have hnot_orth : ¬ (P' ≤ B.orthogonal H.toSubmodule) := fun hle ↦ by
    have hz : B X.val (mkSo3 1 0 0, mkSo2 1) = 0 := hle rfl X.val X.property
    change soTraceForm (Fin 3) 0 _ + soTraceForm (Fin 2) (mkSo2 1) (mkSo2 1) = 0 at hz
    simp [htr2] at hz
  have hbr : ⁅p.val, q.val⁆ = (mkSo3 (-1) 0 0, 0) :=
    Prod.ext (by change ⁅mkSo3 0 1 0, mkSo3 0 0 1⁆ = mkSo3 (-1) 0 0
                 rw [lie_mkSo3]; apply so3_ext <;> norm_num [mkSo3]) (lie_so2_eq_zero 0 0)
  have hnot_symm : ¬ IsSymmetricDecomposition H P' := fun hs ↦ by
    have hm : ⁅p.val, q.val⁆.1 = 0 := hs.lie_mem_left p.property q.property
    rw [hbr] at hm; have hc :=
        congrArg (fun A : so (Fin 3) ℝ ↦ A.val 0 1) hm; norm_num [mkSo3] at hc
  have hproj : h.projLeft ⁅p.val, q.val⁆ = X := by
    have hs : ⁅p.val, q.val⁆ = X.val + (mkSo3 (-1) 0 0, mkSo2 (-1)) := by
      rw [hbr]; refine Prod.ext (zero_add _).symm (so2_ext ?_)
      change (0 : ℝ) = (mkSo2 1).val 0 1 + (mkSo2 (-1)).val 0 1; norm_num [mkSo2]
    rw [hs, map_add, h.projLeft_coe_left,
      h.projLeft_apply_of_mem_right (show (mkSo3 (-1) 0 0, mkSo2 (-1)) ∈ P' from rfl), add_zero]
  have hvX : v X = -2 := by
    change soTraceForm (Fin 3) 0 0 + soTraceForm (Fin 2) (mkSo2 1) (mkSo2 1) = -2; simp [htr2]
  have hBXbr : B X.val ⁅p.val, q.val⁆ = 0 := by
    rw [hbr]; change soTraceForm (Fin 3) 0 _ + soTraceForm (Fin 2) _ 0 = 0; simp
  refine ⟨H, P', h, B, X, v, p, q, hB_symm, hB_inv,
    hB_symm.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ hB_negdef u (hu u),
    hB_nd_sub H.toSubmodule, hB_nd_sub P', hnot_symm, fun _ ↦ rfl, hnot_orth, ?_, ?_⟩
  · rw [hproj, hvX, hBXbr]; norm_num
  · have hiso : h.isotropyRep X p = 0 := Subtype.ext (hH_central X.val X.property p.val)
    rw [h.curvaturePairing_apply, h.curvatureMap_apply, LieHom.id_apply, map_neg, hproj, hvX,
      hiso, map_zero, LinearMap.zero_apply, neg_zero]; norm_num
end Witnesses
end Orthogonal

end LieAlgebra
