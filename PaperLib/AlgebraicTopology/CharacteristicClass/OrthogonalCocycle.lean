module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.FiberBundle.GroupCocycle

/-!
# Orthogonal Cocycles, Clutched Sphere Bundles, Čech Orientability, and Frame Homotopy Vanishing

Real orthogonal vector bundles of rank $l$ and their associated standard linear $S^{l-1}$-bundles
are governed by continuous $O(l)$-valued transition cocycles, whose orientability is classified by
the topological Čech first Stiefel–Whitney class in $\check{H}^1(U; \mathbb{Z}/2\mathbb{Z})$, while
exactness of the orthogonal frame fibration tower forces $\pi_2(SO(l)) = 0$ for all $l \ge 1$.

## Main declarations

- `AlgebraicTopology.orthogonalEuclideanIsometry`, `AlgebraicTopology.orthogonalSphereHomeomorph`,
  `AlgebraicTopology.euclidSphereTangentProj`, `AlgebraicTopology.orthogonalDetBit`,
  `AlgebraicTopology.orthogonalCoordRefl`, `AlgebraicTopology.orthogonalBlockDiag`,
  `AlgebraicTopology.so2Rotation`
- `AlgebraicTopology.IsTopOrthogonalCocycle`, `AlgebraicTopology.AreTopOrthogonalGaugeEquiv`,
  `AlgebraicTopology.IsTopOrthogonalOrientable`,
  `AlgebraicTopology.IsTopOrthogonalCocycle.sphereBundleCore`,
  `AlgebraicTopology.IsTopOrthogonalCocycle.sphereBundleHomeomorphOfGaugeEquiv`
- `AlgebraicTopology.TopCechH1`, `AlgebraicTopology.firstCechSW`,
  `AlgebraicTopology.isTopOrthogonalOrientable_iff_firstCechSW_eq_zero`,
  `AlgebraicTopology.firstCechSW_whitneySum`, `AlgebraicTopology.orthogonalCircleMobiusCocycle`,
  `AlgebraicTopology.not_isTopOrthogonalOrientable_circleMobiusCocycle`
- `AlgebraicTopology.IsLongExactGroupSeq`, `AlgebraicTopology.IsExactSOFrameSeq`,
  `AlgebraicTopology.uniquePointedMapSpecialOrthogonalGroupFinOne`,
  `AlgebraicTopology.IsExactSOFrameSeq.pi1SO2AddEquiv`,
  `AlgebraicTopology.IsExactSOFrameSeq.subsingleton_pi2_so`

## References

* Sayanho Biswas, Soumitro Banerjee, Viktor Avrutin, Iryna Sushko, *Doubling bifurcations of
  invariant closed curves in 3D maps*, arXiv:2509.12943 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace AlgebraicTopology

open Bundle Matrix Metric Set Topology
local notation "OrthG " l:max => Matrix.orthogonalGroup (Fin l) ℝ
local notation "EuclidV " l:max => EuclideanSpace ℝ (Fin l)
local notation "EuclidS " l:max => sphere (0 : EuclideanSpace ℝ (Fin l)) 1
local notation "SOrthG " l:max => Matrix.specialOrthogonalGroup (Fin l) ℝ

/-! ### Orthogonal Euclidean and sphere actions, determinant bit, and `SO(2)` -/

section OrthogonalActions

variable {X : Type*} {l l₁ l₂ : ℕ}
/-- Linear isometric automorphism of $\mathbb{R}^l$ induced by $g \in O(l)$. -/
noncomputable def orthogonalEuclideanIsometry (g : OrthG l) : EuclidV l ≃ₗᵢ[ℝ] EuclidV l where
  toLinearEquiv :=
    { toLinearMap := (Matrix.toEuclideanCLM (𝕜 := ℝ) g.val).toLinearMap
      invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) g.valᵀ
      left_inv := fun x ↦ by
        ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' (Fin l) ℝ).mp g.property]
      right_inv := fun x ↦ by
        ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp g.property] }
  norm_map' x := by
    have hm : g.valᵀ * g.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin l) ℝ).mp g.property
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_toAddHom, ContinuousLinearMap.coe_coe]
    have h1 := Matrix.inner_toEuclideanCLM (1 : Matrix (Fin l) (Fin l) ℝ) x x
    simp only [map_one, one_apply_eq_self, Matrix.one_mulVec] at h1
    rw [Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec, ← h1]

/-- Evaluation of `orthogonalEuclideanIsometry g` via `Matrix.toEuclideanCLM`. -/
@[simp, grind =] lemma orthogonalEuclideanIsometry_apply (g : OrthG l) (x : EuclidV l) :
    orthogonalEuclideanIsometry g x = Matrix.toEuclideanCLM (𝕜 := ℝ) g.val x := rfl

/-- Evaluation of `(orthogonalEuclideanIsometry g).symm` via the transpose matrix. -/
@[simp, grind =] lemma orthogonalEuclideanIsometry_symm_apply (g : OrthG l) (x : EuclidV l) :
    (orthogonalEuclideanIsometry g).symm x = Matrix.toEuclideanCLM (𝕜 := ℝ) g.valᵀ x := rfl

/-- The identity matrix in $O(l)$ acts as the identity isometry of $\mathbb{R}^l$. -/
@[simp] theorem orthogonalEuclideanIsometry_one (l : ℕ) :
    orthogonalEuclideanIsometry (1 : OrthG l) =
      LinearIsometryEquiv.refl ℝ (EuclidV l) := by ext x i; simp [orthogonalEuclideanIsometry_apply]

/-- Multiplication in $O(l)$ acts as composition of Euclidean linear isometries. -/
theorem orthogonalEuclideanIsometry_mul (g₁ g₂ : OrthG l) (x : EuclidV l) :
    orthogonalEuclideanIsometry (g₁ * g₂) x =
      orthogonalEuclideanIsometry g₁ (orthogonalEuclideanIsometry g₂ x) := by
  ext i; simp [orthogonalEuclideanIsometry_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

/-- Image of a unit vector under `orthogonalEuclideanIsometry g` lies in $S^{l-1}$. -/
lemma orthogonalEuclideanIsometry_mem_sphere (g : OrthG l) (x : EuclidS l) :
    orthogonalEuclideanIsometry g x.val ∈ EuclidS l := by
  rw [mem_sphere_zero_iff_norm,
    LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp x.property

/-- Self-homeomorphism of $S^{l-1}$ restricted from $g \in O(l)$. -/
noncomputable def orthogonalSphereHomeomorph (g : OrthG l) : EuclidS l ≃ₜ EuclidS l where
  toFun x := ⟨orthogonalEuclideanIsometry g x.val, orthogonalEuclideanIsometry_mem_sphere g x⟩
  invFun x := ⟨orthogonalEuclideanIsometry g⁻¹ x.val, orthogonalEuclideanIsometry_mem_sphere g⁻¹ x⟩
  left_inv x := Subtype.ext ((orthogonalEuclideanIsometry g).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((orthogonalEuclideanIsometry g).apply_symm_apply x.val)
  continuous_toFun := ((orthogonalEuclideanIsometry g).continuous.comp
    continuous_subtypeVal).subtype_mk fun x ↦ orthogonalEuclideanIsometry_mem_sphere g x
  continuous_invFun := ((orthogonalEuclideanIsometry g⁻¹).continuous.comp
    continuous_subtypeVal).subtype_mk fun x ↦ orthogonalEuclideanIsometry_mem_sphere g⁻¹ x

/-- Underlying vector coercion of `orthogonalSphereHomeomorph g x`. -/
@[simp, grind =] lemma orthogonalSphereHomeomorph_coe_apply (g : OrthG l) (x : EuclidS l) :
    (orthogonalSphereHomeomorph g x : EuclidV l) = orthogonalEuclideanIsometry g x.val := rfl

/-- Underlying vector coercion of `(orthogonalSphereHomeomorph g).symm x`. -/
@[simp, grind =] lemma orthogonalSphereHomeomorph_symm_coe_apply (g : OrthG l) (x : EuclidS l) :
    ((orthogonalSphereHomeomorph g).symm x : EuclidV l) =
      (orthogonalEuclideanIsometry g).symm x.val := rfl

/-- The identity in $O(l)$ acts as the identity homeomorphism on $S^{l-1}$. -/
@[simp] theorem orthogonalSphereHomeomorph_one (l : ℕ) :
    orthogonalSphereHomeomorph (1 : OrthG l) = Homeomorph.refl _ := by ext x i; simp

/-- Multiplication in $O(l)$ acts as composition of homeomorphisms on $S^{l-1}$. -/
theorem orthogonalSphereHomeomorph_mul (g₁ g₂ : OrthG l) (x : EuclidS l) :
    orthogonalSphereHomeomorph (g₁ * g₂) x =
      orthogonalSphereHomeomorph g₁ (orthogonalSphereHomeomorph g₂ x) :=
  Subtype.ext (orthogonalEuclideanIsometry_mul g₁ g₂ x.val)

/-- Action of $O(l)$ on the unit Euclidean sphere $S^{l-1}$ via `orthogonalSphereHomeomorph`. -/
noncomputable instance instSMulOrthogonalGroupSphere (l : ℕ) : SMul (OrthG l) (EuclidS l) where
  smul g u := orthogonalSphereHomeomorph g u

/-- Definitional unfolding of the $O(l)$-action on $S^{l-1}$. -/
lemma orthogonalGroup_smul_sphere_def (g : OrthG l) (u : EuclidS l) :
    g • u = orthogonalSphereHomeomorph g u := rfl

/-- Underlying vector coercion of `g • u` for $g \in O(l)$ and $u \in S^{l-1}$. -/
@[simp, grind =] lemma coe_orthogonalGroup_smul_sphere (g : OrthG l) (u : EuclidS l) :
    ((g • u : EuclidS l) : EuclidV l) = orthogonalEuclideanIsometry g u.val := rfl

/-- Left `MulAction` of `Matrix.orthogonalGroup (Fin l) ℝ` on $S^{l-1}$. -/
noncomputable instance instMulActionOrthogonalGroupSphere (l : ℕ) :
    MulAction (OrthG l) (EuclidS l) where
  one_smul u := Subtype.ext <| by simp
  mul_smul g₁ g₂ u := orthogonalSphereHomeomorph_mul g₁ g₂ u

/-- Joint continuity of the orthogonal group action on the unit Euclidean sphere $S^{l-1}$. -/
instance instContinuousSMulOrthogonalGroupSphere (l : ℕ) :
    ContinuousSMul (OrthG l) (EuclidS l) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun p : OrthG l × EuclidS l ↦ orthogonalEuclideanIsometry p.1 p.2.val) =
        fun p ↦ WithLp.toLp 2 (p.1.val *ᵥ p.2.val.ofLp) := by
      ext p i; simp [orthogonalEuclideanIsometry_apply, Matrix.ofLp_toEuclideanCLM]
    rw [heq]; exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtypeVal.comp
      continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtypeVal.comp continuous_snd)))

/-- Continuity of inversion (matrix transpose) on `Matrix.orthogonalGroup (Fin l) ℝ`. -/
instance instContinuousInvOrthogonalGroup (l : ℕ) : ContinuousInv (OrthG l) where
  continuous_inv := continuous_induced_rng.mpr (Continuous.matrix_transpose continuous_subtypeVal)

/-- `Matrix.orthogonalGroup (Fin l) ℝ` is a topological group. -/
instance instIsTopologicalGroupOrthogonalGroup (l : ℕ) : IsTopologicalGroup (OrthG l) where

/-- Radial-tangent projection $P_u(v) = v - \langle u, v \rangle u$ at $u \in S^{l-1}$. -/
noncomputable def euclidSphereTangentProj (u : EuclidS l) (v : EuclidV l) : EuclidV l :=
  v - inner ℝ u.val v • u.val

/-- Definitional unfolding of `euclidSphereTangentProj`. -/
lemma euclidSphereTangentProj_def (u : EuclidS l) (v : EuclidV l) :
    euclidSphereTangentProj u v = v - inner ℝ u.val v • u.val := rfl

/-- Orthogonality $\langle u, P_u(v) \rangle = 0$ of the radial-tangent hyperplane projection. -/
@[simp] theorem inner_euclidSphereTangentProj_self (u : EuclidS l) (v : EuclidV l) :
    inner ℝ u.val (euclidSphereTangentProj u v) = 0 := by
  have hu : inner ℝ u.val u.val = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow]
  rw [euclidSphereTangentProj_def, inner_sub_right, inner_smul_right, hu, mul_one, sub_self]

/-- Orthogonal equivariance $\iota_g(P_u(v)) = P_{\sigma_g(u)}(\iota_g(v))$. -/
theorem orthogonalEuclideanIsometry_euclidSphereTangentProj (g : OrthG l) (u : EuclidS l)
    (v : EuclidV l) : orthogonalEuclideanIsometry g (euclidSphereTangentProj u v) =
      euclidSphereTangentProj (orthogonalSphereHomeomorph g u)
        (orthogonalEuclideanIsometry g v) := by
  simp only [euclidSphereTangentProj_def, map_sub, map_smul, orthogonalSphereHomeomorph_coe_apply,
    LinearIsometryEquiv.inner_map_map]

/-- Every orthogonal matrix $g \in O(l)$ has determinant $1$ or $-1$. -/
theorem orthogonalGroup_det_eq_one_or_neg_one (g : OrthG l) : g.val.det = 1 ∨ g.val.det = -1 :=
  sq_eq_one_iff.mp <| by
    calc g.val.det ^ 2 = (g.val * g.valᵀ).det := by rw [sq, Matrix.det_mul, Matrix.det_transpose]
      _ = 1 := by rw [(Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp g.property, Matrix.det_one]

/-- Additive mod-$2$ determinant bit $\det_2 \colon O(l) \to \mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def orthogonalDetBit (g : OrthG l) : ZMod 2 := if g.val.det = 1 then 0 else 1

/-- Definitional unfolding of `orthogonalDetBit`. -/
lemma orthogonalDetBit_def (g : OrthG l) : orthogonalDetBit g = if g.val.det = 1 then 0 else 1 :=
    rfl

/-- $\det_2(g) = 0$ if and only if $g \in SO(l)$. -/
@[simp, grind =] theorem orthogonalDetBit_eq_zero_iff (g : OrthG l) :
    orthogonalDetBit g = 0 ↔ g.val ∈ SOrthG l := by
  rw [orthogonalDetBit_def, Matrix.mem_specialOrthogonalGroup_iff]; split_ifs with h
  · exact ⟨fun _ ↦ ⟨g.property, h⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun ⟨_, hd⟩ ↦ absurd hd h⟩

/-- The mod-$2$ determinant bit of the identity matrix in $O(l)$ is $0$. -/
@[simp] lemma orthogonalDetBit_one (l : ℕ) : orthogonalDetBit (1 : OrthG l) = 0 :=
  ite_eq_left Matrix.det_one

/-- Multiplicative-to-additive homomorphism law $\det_2(g_1 g_2) = \det_2(g_1) + \det_2(g_2)$. -/
theorem orthogonalDetBit_mul (g₁ g₂ : OrthG l) :
    orthogonalDetBit (g₁ * g₂) = orthogonalDetBit g₁ + orthogonalDetBit g₂ := by
  rcases orthogonalGroup_det_eq_one_or_neg_one g₁ with h₁ | h₁ <;>
    rcases orthogonalGroup_det_eq_one_or_neg_one g₂ with h₂ | h₂ <;>
    simp [orthogonalDetBit_def, h₁, h₂, (by norm_num : (-1 : ℝ) ≠ 1), CharTwo.add_self_eq_zero]

/-- Inversion in $O(l)$ preserves the mod-$2$ determinant bit. -/
@[simp] lemma orthogonalDetBit_inv (g : OrthG l) : orthogonalDetBit g⁻¹ = orthogonalDetBit g := by
  have h := orthogonalDetBit_mul g⁻¹ g; rw [inv_mul_cancel, orthogonalDetBit_one] at h
  exact CharTwo.add_eq_zero.mp h.symm
section CoordRefl
variable (l) [NeZero l]
/-- Coordinate-$0$ reflection $r_l = \mathrm{diag}(-1, 1, \dots, 1) \in O(l)$ for $l \ge 1$. -/
def orthogonalCoordRefl : OrthG l :=
  ⟨Matrix.diagonal (fun i : Fin l ↦ if i = 0 then (-1 : ℝ) else 1), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> [subst hij; simp [hij]]; by_cases hi : i = 0 <;> simp [hi]⟩

/-- Underlying matrix of `orthogonalCoordRefl l`. -/
lemma orthogonalCoordRefl_coe : (orthogonalCoordRefl l).val =
    Matrix.diagonal (fun i : Fin l ↦ if i = 0 then (-1 : ℝ) else 1) := rfl

/-- For $l \ge 1$, the coordinate-$0$ reflection satisfies $\det_2(r_l) = 1$. -/
@[simp] theorem orthogonalDetBit_orthogonalCoordRefl :
    orthogonalDetBit (orthogonalCoordRefl l) = 1 := by
  simp [orthogonalDetBit_def, orthogonalCoordRefl_coe, Matrix.det_diagonal,
    (by norm_num : (-1 : ℝ) ≠ 1)]

/-- The coordinate-$0$ reflection is an involution in $O(l)$: $r_l^2 = 1$. -/
@[simp] theorem orthogonalCoordRefl_mul_self :
    orthogonalCoordRefl l * orthogonalCoordRefl l = 1 :=
  Subtype.ext <| by
    simp only [Submonoid.coe_mul, orthogonalCoordRefl_coe, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> [subst hij; simp [hij]]; by_cases hi : i = 0 <;> simp [hi]
end CoordRefl
/-- The group $SO(1)$ consists solely of the $1 \times 1$ identity matrix. -/
instance instSubsingletonSpecialOrthogonalGroupFinOne : Subsingleton (SOrthG 1) :=
  ⟨fun g₁ g₂ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    have hd (g : SOrthG 1) : g.val 0 0 = 1 := by
      simpa [Matrix.det_fin_one] using (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2
    exact (hd g₁).trans (hd g₂).symm⟩

/-- Block-diagonal Whitney sum $g_1 \oplus g_2 \in O(l_1 + l_2)$. -/
def orthogonalBlockDiag (g₁ : OrthG l₁) (g₂ : OrthG l₂) : OrthG (l₁ + l₂) :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g₁.val 0 0 g₂.val), by
    have hm₁ : g₁.val * g₁.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l₁) ℝ).mp g₁.property
    have hm₂ : g₂.val * g₂.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l₂) ℝ).mp g₂.property
    rw [Matrix.mem_orthogonalGroup_iff]
    have hT : (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks g₁.val 0 0 g₂.val))ᵀ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g₁.valᵀ 0 0 g₂.valᵀ) := by
      ext i j; rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]
    rw [hT]; simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      hm₁, hm₂, Matrix.fromBlocks_one]⟩

/-- Underlying matrix of `orthogonalBlockDiag g₁ g₂`. -/
lemma orthogonalBlockDiag_coe (g₁ : OrthG l₁) (g₂ : OrthG l₂) : (orthogonalBlockDiag g₁ g₂).val =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g₁.val 0 0 g₂.val) := rfl

variable (l₁ l₂) in
/-- Block-diagonal Whitney sum of identity matrices is the identity in $O(l_1 + l_2)$. -/
@[simp] lemma orthogonalBlockDiag_one : orthogonalBlockDiag (1 : OrthG l₁) (1 : OrthG l₂) = 1 :=
  Subtype.ext <| by simp [orthogonalBlockDiag_coe, Matrix.fromBlocks_one, Matrix.reindex_apply]

/-- Block-diagonal Whitney sum commutes with multiplication in $O(l_1 + l_2)$. -/
theorem orthogonalBlockDiag_mul (g₁ h₁ : OrthG l₁) (g₂ h₂ : OrthG l₂) :
    orthogonalBlockDiag (g₁ * h₁) (g₂ * h₂) =
      orthogonalBlockDiag g₁ g₂ * orthogonalBlockDiag h₁ h₂ := Subtype.ext <| by
  simp [orthogonalBlockDiag_coe, Submonoid.coe_mul, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

/-- Block-diagonal Whitney sum commutes with inversion in $O(l_1 + l_2)$. -/
@[simp] theorem orthogonalBlockDiag_inv (g₁ : OrthG l₁) (g₂ : OrthG l₂) :
    (orthogonalBlockDiag g₁ g₂)⁻¹ = orthogonalBlockDiag g₁⁻¹ g₂⁻¹ :=
  inv_eq_of_mul_eq_one_right
    (by rw [← orthogonalBlockDiag_mul, mul_inv_cancel, mul_inv_cancel, orthogonalBlockDiag_one])

/-- Additivity $\det_2(g_1 \oplus g_2) = \det_2(g_1) + \det_2(g_2)$ on Whitney sums. -/
theorem orthogonalDetBit_blockDiag (g₁ : OrthG l₁) (g₂ : OrthG l₂) :
    orthogonalDetBit (orthogonalBlockDiag g₁ g₂) = orthogonalDetBit g₁ + orthogonalDetBit g₂ := by
  have hd : (orthogonalBlockDiag g₁ g₂).val.det = g₁.val.det * g₂.val.det := by
    simp [orthogonalBlockDiag_coe, Matrix.det_fromBlocks_zero₂₁]
  rcases orthogonalGroup_det_eq_one_or_neg_one g₁ with h₁ | h₁ <;>
    rcases orthogonalGroup_det_eq_one_or_neg_one g₂ with h₂ | h₂ <;>
    simp [orthogonalDetBit_def, hd, h₁, h₂, (by norm_num : (-1 : ℝ) ≠ 1), CharTwo.add_self_eq_zero]

/-- Continuity of the block-diagonal Whitney sum of continuous orthogonal families. -/
theorem continuous_orthogonalBlockDiag [TopologicalSpace X] {f₁ : X → OrthG l₁} {f₂ : X → OrthG l₂}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x ↦ orthogonalBlockDiag (f₁ x) (f₂ x)) :=
  Continuous.subtype_mk (by
    dsimp only [orthogonalBlockDiag_coe, Matrix.reindex_apply]
    exact Continuous.matrix_submatrix (Continuous.matrix_fromBlocks
      (continuous_subtypeVal.comp hf₁) continuous_const continuous_const
      (continuous_subtypeVal.comp hf₂)) _ _) _

/-- `ContinuousOn` stability of the block-diagonal Whitney sum of orthogonal families. -/
theorem continuousOn_orthogonalBlockDiag [TopologicalSpace X] {S : Set X} {f₁ : X → OrthG l₁}
    {f₂ : X → OrthG l₂} (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S) :
    ContinuousOn (fun x ↦ orthogonalBlockDiag (f₁ x) (f₂ x)) S :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_orthogonalBlockDiag
    (continuousOn_iff_continuous_domRestrict.mp hf₁)
    (continuousOn_iff_continuous_domRestrict.mp hf₂))

/-- Planar rotation matrix $R(\theta) \in SO(2)$ for $\theta \in \mathbb{R}$. -/
noncomputable def so2Rotation (θ : ℝ) : SOrthG 2 :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ), by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two]; linarith [Real.cos_sq_add_sin_sq θ]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]⟩

/-- Underlying matrix of the planar rotation `so2Rotation θ`. -/
lemma so2Rotation_coe (θ : ℝ) : (so2Rotation θ).val = Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ) := rfl

/-- Rotation by angle $0$ is the identity in $SO(2)$. -/
@[simp] theorem so2Rotation_zero : so2Rotation 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rotation_coe]

/-- Angle addition law $R(\theta_1 + \theta_2) = R(\theta_1) R(\theta_2)$ in $SO(2)$. -/
theorem so2Rotation_add (θ₁ θ₂ : ℝ) : so2Rotation (θ₁ + θ₂) = so2Rotation θ₁ * so2Rotation θ₂ := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [so2Rotation_coe, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Rotation by angle $\pi$ is nontrivial in $SO(2)$: $R(\pi) \neq 1$. -/
theorem so2Rotation_pi_ne_one : so2Rotation Real.pi ≠ 1 := fun h ↦ by
  have h00 : (so2Rotation Real.pi).val 0 0 = 1 := by rw [h]; rfl
  simp [so2Rotation_coe] at h00; norm_num at h00

/-- Commutativity of the planar rotation group $SO(2)$. -/
theorem specialOrthogonalGroup_fin_two_mul_comm (g₁ g₂ : SOrthG 2) : g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨h₁00, h₁01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g₁.property
  obtain ⟨h₂00, h₂01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g₂.property
  apply Subtype.ext; simp only [Submonoid.coe_mul]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h₁00, h₁01, h₂00, h₂01] <;> ring

end OrthogonalActions

/-! ### Topological `O(l)`-cocycles and clutched sphere bundles via `TauCeti` -/

section TopologicalCocyclesAndBundles

section PureCocycleOps

variable {I I₁ I₂ X Y X₁ X₂ : Type*} {l l₁ l₂ : ℕ}

namespace OrthogonalCocycle

/-- Trivial $O(l)$-transition family $(i, j, x) \mapsto I_l$. -/
def trivial (I X : Type*) (l : ℕ) : I → I → X → OrthG l := fun _ _ _ ↦ 1

/-- Definitional unfolding of `OrthogonalCocycle.trivial`. -/
lemma trivial_def (I X : Type*) (l : ℕ) : trivial I X l = fun _ _ _ ↦ (1 : OrthG l) := rfl

/-- Evaluation of `OrthogonalCocycle.trivial` is the identity matrix. -/
@[simp, grind =] lemma trivial_apply (I X : Type*) (l : ℕ) (i j : I) (x : X) :
    trivial I X l i j x = 1 := rfl

/-- Contravariant pullback of an $O(l)$-transition family along $f \colon Y \to X$. -/
def pullback (f : Y → X) (c : I → I → X → OrthG l) : I → I → Y → OrthG l := fun i j y ↦ c i j (f y)

/-- Definitional unfolding of `OrthogonalCocycle.pullback`. -/
lemma pullback_def (f : Y → X) (c : I → I → X → OrthG l) :
    pullback f c = fun i j y ↦ c i j (f y) := rfl

/-- Pointwise evaluation of `OrthogonalCocycle.pullback`. -/
@[simp, grind =] lemma pullback_apply (f : Y → X) (c : I → I → X → OrthG l) (i j : I) (y : Y) :
    pullback f c i j y = c i j (f y) := rfl
section SumAndProd
variable (c₁ : I → I → X → OrthG l₁) (c₂ : I → I → X → OrthG l₂)
  (d₁ : I₁ → I₁ → X₁ → OrthG l₁) (d₂ : I₂ → I₂ → X₂ → OrthG l₂)
/-- Block-diagonal Whitney sum $c_1 \oplus c_2$ of $O(l_1)$- and $O(l_2)$-transition families. -/
def whitneySum : I → I → X → OrthG (l₁ + l₂) :=
  fun i j x ↦ orthogonalBlockDiag (c₁ i j x) (c₂ i j x)

/-- Definitional unfolding of `OrthogonalCocycle.whitneySum`. -/
lemma whitneySum_def :
    whitneySum c₁ c₂ = fun i j x ↦ orthogonalBlockDiag (c₁ i j x) (c₂ i j x) := rfl

/-- Pointwise evaluation of `OrthogonalCocycle.whitneySum`. -/
@[simp, grind =] lemma whitneySum_apply (i j : I) (x : X) :
    whitneySum c₁ c₂ i j x = orthogonalBlockDiag (c₁ i j x) (c₂ i j x) := rfl

/-- External Cartesian product $(\pi_1^* d_1) \oplus (\pi_2^* d_2)$ over $X_1 \times X_2$. -/
def prodTotal : I₁ × I₂ → I₁ × I₂ → X₁ × X₂ → OrthG (l₁ + l₂) :=
  fun i j p ↦ orthogonalBlockDiag (d₁ i.1 j.1 p.1) (d₂ i.2 j.2 p.2)

/-- Definitional unfolding of `OrthogonalCocycle.prodTotal`. -/
lemma prodTotal_def :
    prodTotal d₁ d₂ = fun i j p ↦ orthogonalBlockDiag (d₁ i.1 j.1 p.1) (d₂ i.2 j.2 p.2) := rfl

/-- Pointwise evaluation of `OrthogonalCocycle.prodTotal`. -/
@[simp, grind =] lemma prodTotal_apply (i j : I₁ × I₂) (p : X₁ × X₂) :
    prodTotal d₁ d₂ i j p = orthogonalBlockDiag (d₁ i.1 j.1 p.1) (d₂ i.2 j.2 p.2) := rfl
end SumAndProd

end OrthogonalCocycle

end PureCocycleOps

variable {I I₁ I₂ X Y X₁ X₂ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X₁] [TopologicalSpace X₂] {l l₁ l₂ r : ℕ}
/-- Topological $O(l)$-cocycle predicate on an indexed subset family $U = (U_i)_{i \in I}$. -/
def IsTopOrthogonalCocycle (U : I → Set X) (c : I → I → X → OrthG l) : Prop :=
  (∀ i, ∀ x ∈ U i, c i i x = 1) ∧
    (∀ i j k, ∀ x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x) ∧
    ∀ i j, ContinuousOn (c i j) (U i ∩ U j)

/-- Definitional characterization of `IsTopOrthogonalCocycle`. -/
@[grind =] theorem isTopOrthogonalCocycle_iff (U : I → Set X) (c : I → I → X → OrthG l) :
    IsTopOrthogonalCocycle U c ↔
      (∀ i, ∀ x ∈ U i, c i i x = 1) ∧
        (∀ i j k, ∀ x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x) ∧
        ∀ i j, ContinuousOn (c i j) (U i ∩ U j) := Iff.rfl

/-- The trivial transition family is a topological $O(l)$-cocycle on any subset family. -/
theorem isTopOrthogonalCocycle_trivial (U : I → Set X) (l : ℕ) :
    IsTopOrthogonalCocycle U (OrthogonalCocycle.trivial I X l) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ mul_one 1, fun _ _ ↦ continuousOn_const⟩

/-- Whitney sum closure of `IsTopOrthogonalCocycle`. -/
theorem IsTopOrthogonalCocycle.whitneySum {U : I → Set X} {c₁ : I → I → X → OrthG l₁}
    {c₂ : I → I → X → OrthG l₂} (hc₁ : IsTopOrthogonalCocycle U c₁)
    (hc₂ : IsTopOrthogonalCocycle U c₂) :
    IsTopOrthogonalCocycle U (OrthogonalCocycle.whitneySum c₁ c₂) :=
  ⟨fun i x hx ↦ by simp [hc₁.1 i x hx, hc₂.1 i x hx], fun i j k x hi hj hk ↦ by
    simp [← orthogonalBlockDiag_mul, hc₁.2.1 i j k x hi hj hk, hc₂.2.1 i j k x hi hj hk],
    fun i j ↦ continuousOn_orthogonalBlockDiag (hc₁.2.2 i j) (hc₂.2.2 i j)⟩

/-- Continuous pullback closure of `IsTopOrthogonalCocycle`. -/
theorem IsTopOrthogonalCocycle.pullback {U : I → Set X} {c : I → I → X → OrthG l}
    (hc : IsTopOrthogonalCocycle U c) {f : Y → X} (hf : Continuous f) :
    IsTopOrthogonalCocycle (fun i ↦ f ⁻¹' U i) (OrthogonalCocycle.pullback f c) :=
  ⟨fun i y hy ↦ hc.1 i (f y) hy, fun i j k y hi hj hk ↦ hc.2.1 i j k (f y) hi hj hk,
    fun i j ↦ (hc.2.2 i j).comp hf.continuousOn fun _ hy ↦ hy⟩

/-- Continuous $O(l)$-gauge equivalence $c_{2,ij} = h_i c_{1,ij} h_j^{-1}$ on $U$. -/
def AreTopOrthogonalGaugeEquiv (U : I → Set X) (c₁ c₂ : I → I → X → OrthG l) : Prop :=
  ∃ h : I → X → OrthG l, (∀ i, ContinuousOn (h i) (U i)) ∧
    ∀ i j, ∀ x, x ∈ U i → x ∈ U j → c₂ i j x = h i x * c₁ i j x * (h j x)⁻¹

/-- Definitional characterization of `AreTopOrthogonalGaugeEquiv`. -/
@[grind =] theorem areTopOrthogonalGaugeEquiv_iff (U : I → Set X)
    (c₁ c₂ : I → I → X → OrthG l) :
    AreTopOrthogonalGaugeEquiv U c₁ c₂ ↔
      ∃ h : I → X → OrthG l, (∀ i, ContinuousOn (h i) (U i)) ∧
        ∀ i j, ∀ x, x ∈ U i → x ∈ U j → c₂ i j x = h i x * c₁ i j x * (h j x)⁻¹ := Iff.rfl

/-- Reflexivity of topological $O(l)$-gauge equivalence. -/
theorem AreTopOrthogonalGaugeEquiv.refl (U : I → Set X) (c : I → I → X → OrthG l) :
    AreTopOrthogonalGaugeEquiv U c c :=
  ⟨fun _ _ ↦ 1, fun _ ↦ continuousOn_const, fun _ _ _ _ _ ↦ by simp⟩

/-- Symmetry of topological $O(l)$-gauge equivalence. -/
theorem AreTopOrthogonalGaugeEquiv.symm {U : I → Set X} {c₁ c₂ : I → I → X → OrthG l}
    (h12 : AreTopOrthogonalGaugeEquiv U c₁ c₂) : AreTopOrthogonalGaugeEquiv U c₂ c₁ := by
  rcases h12 with ⟨h, hh, heq⟩
  exact ⟨fun i x ↦ (h i x)⁻¹, fun i ↦ (hh i).inv, fun i j x hi hj ↦ by rw [heq i j x hi hj]; group⟩

/-- Transitivity of topological $O(l)$-gauge equivalence. -/
theorem AreTopOrthogonalGaugeEquiv.trans {U : I → Set X} {c₁ c₂ c₃ : I → I → X → OrthG l}
    (h12 : AreTopOrthogonalGaugeEquiv U c₁ c₂) (h23 : AreTopOrthogonalGaugeEquiv U c₂ c₃) :
    AreTopOrthogonalGaugeEquiv U c₁ c₃ := by
  rcases h12 with ⟨h₁, hh₁, e₁⟩; rcases h23 with ⟨h₂, hh₂, e₂⟩
  exact ⟨fun i x ↦ h₂ i x * h₁ i x, fun i ↦ (hh₂ i).mul (hh₁ i),
    fun i j x hi hj ↦ by rw [e₂ i j x hi hj, e₁ i j x hi hj]; group⟩
section ClutchedSphereBundle
variable {U : I → Set X} {c c₁ c₂ : I → I → X → OrthG l}

/-- Reversed-index triple-overlap cocycle law $c_{kj}(x) c_{ji}(x) = c_{ki}(x)$ for `TauCeti`
bundle clutching. -/
lemma IsTopOrthogonalCocycle.swap_mul (hc : IsTopOrthogonalCocycle U c) :
    ∀ i j k x, x ∈ U i ∩ U j ∩ U k → c k j x * c j i x = c k i x :=
  fun i j k x hx ↦ hc.2.1 k j i x hx.2 hx.1.2 hx.1.1

/-- Continuity of the index-swapped transition map $(i, j) \mapsto c_{ji}$ on $U_i \cap U_j$. -/
lemma IsTopOrthogonalCocycle.swap_cont (hc : IsTopOrthogonalCocycle U c) :
    ∀ i j, ContinuousOn (fun x ↦ c j i x) (U i ∩ U j) :=
  fun i j ↦ Set.inter_comm (U i) (U j) ▸ hc.2.2 j i
variable (hU : ∀ i, IsOpen (U i)) (indexAt : X → I) (hindex : ∀ x, x ∈ U (indexAt x))
/-- **Clutched standard sphere bundle core** glued from $c$ via `fiberBundleCoreOfGroupCocycle`. -/
noncomputable def IsTopOrthogonalCocycle.sphereBundleCore (hc : IsTopOrthogonalCocycle U c) :
    FiberBundleCore I X (EuclidS l) :=
  TauCeti.fiberBundleCoreOfGroupCocycle U (fun i j x ↦ c j i x) hc.swap_mul (EuclidS l) hU indexAt
    hindex hc.swap_cont

/-- Coordinate change of `sphereBundleCore` acts on $S^{l-1}$ by `c j i x • v`. -/
@[simp, grind =] lemma IsTopOrthogonalCocycle.sphereBundleCore_coordChange
    (hc : IsTopOrthogonalCocycle U c) (i j : I) (x : X) (v : EuclidS l) :
    (hc.sphereBundleCore hU indexAt hindex).coordChange i j x v = c j i x • v :=
  TauCeti.fiberBundleCoreOfGroupCocycle_coordChange U _ _ (EuclidS l) hU indexAt hindex _ i j x v

/-- Chart gluing $(j, x, v) \sim (i, x, c_{ij}(x) v)$ on overlaps of `sphereBundleCore`. -/
theorem IsTopOrthogonalCocycle.sphereBundleCore_localTriv_symm_apply
    (hc : IsTopOrthogonalCocycle U c) (i j : I) {x : X} (hx : x ∈ U i ∩ U j) (v : EuclidS l) :
    ((hc.sphereBundleCore hU indexAt hindex).localTriv j).toOpenPartialHomeomorph.symm (x, v) =
      ((hc.sphereBundleCore hU indexAt hindex).localTriv i).toOpenPartialHomeomorph.symm
        (x, c i j x • v) :=
  TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_symm_apply U _ _ (EuclidS l) hU indexAt hindex _
    i j hx v
variable (h : I → X → OrthG l) (hh : ∀ i, ContinuousOn (h i) (U i))
  (hg : ∀ i j, ∀ x, x ∈ U i → x ∈ U j → c₂ i j x = h i x * c₁ i j x * (h j x)⁻¹)
/-- **Gauge-equivalent topological $O(l)$-cocycles clutch to homeomorphic sphere bundles**. -/
noncomputable def IsTopOrthogonalCocycle.sphereBundleHomeomorphOfGaugeEquiv
    (hc₁ : IsTopOrthogonalCocycle U c₁) (hc₂ : IsTopOrthogonalCocycle U c₂) :
    TotalSpace (EuclidS l) (hc₁.sphereBundleCore hU indexAt hindex).Fiber ≃ₜ
      TotalSpace (EuclidS l) (hc₂.sphereBundleCore hU indexAt hindex).Fiber :=
  TauCeti.homeomorphOfCohomologous U _ hc₁.swap_mul hU indexAt hindex hc₁.swap_cont _ hc₂.swap_mul
    hc₂.swap_cont (fun i x ↦ (h i x)⁻¹) (fun i ↦ (hh i).inv)
    (fun i j x hx ↦ by rw [inv_inv]; exact hg j i x hx.2 hx.1)

/-- The sphere bundle homeomorphism induced by gauge equivalence preserves base projections. -/
@[simp, grind =] lemma IsTopOrthogonalCocycle.proj_sphereBundleHomeomorphOfGaugeEquiv
    (hc₁ : IsTopOrthogonalCocycle U c₁) (hc₂ : IsTopOrthogonalCocycle U c₂)
    (p : TotalSpace (EuclidS l) (hc₁.sphereBundleCore hU indexAt hindex).Fiber) :
    (hc₁.sphereBundleHomeomorphOfGaugeEquiv hU indexAt hindex h hh hg hc₂ p).proj = p.proj :=
  TauCeti.proj_homeomorphOfCohomologous _ _ _ _ _ _ _ _ _ _ _ _ _ p
end ClutchedSphereBundle
/-- Right stabilization by $I_d$ preserves topological $O(l)$-gauge triviality. -/
theorem AreTopOrthogonalGaugeEquiv.stabilize_trivial_right {U : I → Set X} {c : I → I → X → OrthG l}
    (htriv : AreTopOrthogonalGaugeEquiv U c (OrthogonalCocycle.trivial I X l)) (d : ℕ) :
    AreTopOrthogonalGaugeEquiv U (OrthogonalCocycle.whitneySum c (OrthogonalCocycle.trivial I X d))
      (OrthogonalCocycle.trivial I X (l + d)) := by
  rcases htriv with ⟨h, hh_c, hh_eq⟩
  exact ⟨fun i x ↦ orthogonalBlockDiag (h i x) 1,
    fun i ↦ continuousOn_orthogonalBlockDiag (hh_c i) continuousOn_const, fun i j x hi hj ↦ by
      simp [orthogonalBlockDiag_inv, ← orthogonalBlockDiag_mul, ← hh_eq i j x hi hj]⟩

/-- External product gauge triviality of $(\pi_2^* c_2) \oplus (\pi_1^* c_1)$. -/
theorem prodTotal_areTopOrthogonalGaugeEquiv_trivial {U₁ : I₁ → Set X₁} {U₂ : I₂ → Set X₂}
    {c₁ : I₁ → I₁ → X₁ → OrthG r} {c₂ : I₂ → I₂ → X₂ → OrthG l₂}
    (htriv₁ : AreTopOrthogonalGaugeEquiv U₁ c₁ (OrthogonalCocycle.trivial I₁ X₁ r))
    (htriv₂ : AreTopOrthogonalGaugeEquiv U₂
      (OrthogonalCocycle.whitneySum c₂ (OrthogonalCocycle.trivial I₂ X₂ r))
      (OrthogonalCocycle.trivial I₂ X₂ (l₂ + r))) :
    AreTopOrthogonalGaugeEquiv (fun i : I₂ × I₁ ↦ U₂ i.1 ×ˢ U₁ i.2)
      (OrthogonalCocycle.prodTotal c₂ c₁)
      (OrthogonalCocycle.trivial (I₂ × I₁) (X₂ × X₁) (l₂ + r)) := by
  rcases htriv₁ with ⟨h₁, hh₁_c, hh₁_eq⟩; rcases htriv₂ with ⟨h₂, hh₂_c, hh₂_eq⟩
  refine ⟨fun i p ↦ h₂ i.1 p.1 * orthogonalBlockDiag 1 (h₁ i.2 p.2),
    fun i ↦ ((hh₂_c i.1).comp continuous_fst.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).1).mul
      (continuousOn_orthogonalBlockDiag continuousOn_const
        ((hh₁_c i.2).comp continuous_snd.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).2)),
    fun i j p ⟨hp₂, hp₁⟩ ⟨hq₂, hq₁⟩ ↦ ?_⟩
  have eq₁ := hh₁_eq i.2 j.2 p.2 hp₁ hq₁; have eq₂ := hh₂_eq i.1 j.1 p.1 hp₂ hq₂
  simp only [OrthogonalCocycle.trivial_apply, OrthogonalCocycle.whitneySum_apply,
    OrthogonalCocycle.prodTotal_apply] at eq₁ eq₂ ⊢
  trans h₂ i.1 p.1 * (orthogonalBlockDiag 1 (h₁ i.2 p.2) *
    orthogonalBlockDiag (c₂ i.1 j.1 p.1) (c₁ i.2 j.2 p.2) *
    (orthogonalBlockDiag 1 (h₁ j.2 p.2))⁻¹) * (h₂ j.1 p.1)⁻¹
  · rw [orthogonalBlockDiag_inv, inv_one, ← orthogonalBlockDiag_mul, ← orthogonalBlockDiag_mul,
      ← eq₁, one_mul, mul_one]; exact eq₂
  · group

end TopologicalCocyclesAndBundles

/-! ### Topological Čech orientability, `w₁`, step coboundaries, and Möbius non-orientability -/

section TopologicalCechOrientability

variable {I X A : Type*} [TopologicalSpace X] {l l₁ l₂ : ℕ}
/-- Local constancy of $(\det_2 \circ h)|_S$ for $h \colon X \to O(l)$ continuous on $S$. -/
theorem isLocallyConstant_orthogonalDetBit_of_continuousOn {S : Set X}
    {h : X → OrthG l} (hh : ContinuousOn h S) :
    IsLocallyConstant (S.domRestrict fun x ↦ orthogonalDetBit (h x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  have hdet : ContinuousAt (fun y : S ↦ (h y.val).val.det) x :=
    ((Continuous.matrix_det continuous_id).comp continuous_subtypeVal).continuousAt.comp
      (continuousOn_iff_continuous_domRestrict.mp hh).continuousAt
  refine (hdet.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun y hy ↦ ?_
  rw [Real.dist_eq] at hy; dsimp only at hy
  have hxy : (h y.val).val.det = (h x.val).val.det := by
    rcases orthogonalGroup_det_eq_one_or_neg_one (h x.val) with hx1 | hx1 <;>
      rcases orthogonalGroup_det_eq_one_or_neg_one (h y.val) with hy1 | hy1 <;>
      rw [hx1, hy1] at hy ⊢ <;> norm_num at hy
  change (if (h y.val).val.det = 1 then (0 : ZMod 2) else 1) = if (h x.val).val.det =
    1 then 0 else 1
  rw [hxy]

/-- Topological orientability on $U$: gauge reduction to $SO(l)$ on overlaps $U_i \cap U_j$. -/
def IsTopOrthogonalOrientable (U : I → Set X) (c : I → I → X → OrthG l) : Prop :=
  ∃ c' : I → I → X → OrthG l, AreTopOrthogonalGaugeEquiv U c c' ∧
    ∀ i j, ∀ x, x ∈ U i → x ∈ U j → (c' i j x).val ∈ SOrthG l

/-- Definitional characterization of `IsTopOrthogonalOrientable`. -/
@[grind =] theorem isTopOrthogonalOrientable_iff (U : I → Set X) (c : I → I → X → OrthG l) :
    IsTopOrthogonalOrientable U c ↔ ∃ c' : I → I → X → OrthG l, AreTopOrthogonalGaugeEquiv U c c' ∧
      ∀ i j, ∀ x, x ∈ U i → x ∈ U j → (c' i j x).val ∈ SOrthG l := Iff.rfl

/-- Topological Čech cohomology relation $\alpha_1 - \alpha_2 = \delta\beta$ on overlaps of $U$. -/
def TopCechCohomologous [AddCommGroup A] (U : I → Set X) (α₁ α₂ : I → I → X → A) : Prop :=
  ∃ β : I → X → A, (∀ i, IsLocallyConstant ((U i).domRestrict (β i))) ∧
    ∀ i j, ∀ x, x ∈ U i → x ∈ U j → α₁ i j x - α₂ i j x = β i x - β j x

/-- Definitional characterization of `TopCechCohomologous`. -/
@[grind =] theorem topCechCohomologous_iff [AddCommGroup A] (U : I → Set X)
    (α₁ α₂ : I → I → X → A) : TopCechCohomologous U α₁ α₂ ↔
      ∃ β : I → X → A, (∀ i, IsLocallyConstant ((U i).domRestrict (β i))) ∧
        ∀ i j, ∀ x, x ∈ U i → x ∈ U j → α₁ i j x - α₂ i j x = β i x - β j x := Iff.rfl

/-- Subgroup $Z^1_{\mathrm{loc}}(U; A)$ of locally constant Čech $1$-cocycles on $U$. -/
def topCechOneCocycleSubgroup (U : I → Set X) (A : Type*) [AddCommGroup A] :
    AddSubgroup (I → I → X → A) where
  carrier := {α | (∀ i, ∀ x ∈ U i, α i i x = 0) ∧
    (∀ i j k, ∀ x, x ∈ U i → x ∈ U j → x ∈ U k → α i j x + α j k x = α i k x) ∧
    ∀ i j, IsLocallyConstant ((U i ∩ U j).domRestrict (α i j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ zero_add 0, fun _ _ ↦ .const 0⟩
  add_mem' h₁ h₂ := ⟨fun i x hx ↦ by simp [h₁.1 i x hx, h₂.1 i x hx], fun i j k x hi hj hk ↦ by
    simp only [Pi.add_apply]; rw [← h₁.2.1 i j k x hi hj hk, ← h₂.2.1 i j k x hi hj hk]; abel,
    fun i j ↦ (h₁.2.2 i j).add (h₂.2.2 i j)⟩
  neg_mem' h := ⟨fun i x hx ↦ by simp [h.1 i x hx], fun i j k x hi hj hk ↦ by
    simp only [Pi.neg_apply]; rw [← h.2.1 i j k x hi hj hk]; abel, fun i j ↦ (h.2.2 i j).neg⟩

/-- Membership criterion for the locally constant Čech $1$-cocycle subgroup. -/
@[simp, grind =] lemma mem_topCechOneCocycleSubgroup_iff (U : I → Set X) (A : Type*)
    [AddCommGroup A] (α : I → I → X → A) : α ∈ topCechOneCocycleSubgroup U A ↔
      (∀ i, ∀ x ∈ U i, α i i x = 0) ∧
        (∀ i j k, ∀ x, x ∈ U i → x ∈ U j → x ∈ U k → α i j x + α j k x = α i k x) ∧
        ∀ i j, IsLocallyConstant ((U i ∩ U j).domRestrict (α i j)) := Iff.rfl

/-- Subgroup $B^1_{\mathrm{loc}}(U; A)$ of locally constant Čech $1$-coboundaries on $U$. -/
def topCechCoboundarySubgroup (U : I → Set X) (A : Type*) [AddCommGroup A] :
    AddSubgroup (topCechOneCocycleSubgroup U A) where
  carrier := {α | TopCechCohomologous U α.val 0}
  zero_mem' := ⟨0, fun _ ↦ .const 0, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' := fun ⟨β₁, hβ₁, e₁⟩ ⟨β₂, hβ₂, e₂⟩ ↦ ⟨β₁ + β₂, fun i ↦ (hβ₁ i).add (hβ₂ i),
    fun i j x hi hj ↦ by
      have h₁ := e₁ i j x hi hj; have h₂ := e₂ i j x hi hj
      simp only [Pi.zero_apply, sub_zero, AddSubgroup.coe_add, Pi.add_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]; abel⟩
  neg_mem' := fun ⟨β, hβ, e⟩ ↦ ⟨-β, fun i ↦ (hβ i).neg, fun i j x hi hj ↦ by
    have h := e i j x hi hj
    simp only [Pi.zero_apply, sub_zero, AddSubgroup.coe_neg, Pi.neg_apply] at h ⊢; rw [h]; abel⟩

/-- Membership criterion for the locally constant Čech $1$-coboundary subgroup. -/
@[simp, grind =] lemma mem_topCechCoboundarySubgroup_iff (U : I → Set X) (A : Type*)
    [AddCommGroup A] (α : topCechOneCocycleSubgroup U A) :
    α ∈ topCechCoboundarySubgroup U A ↔ TopCechCohomologous U α.val 0 := Iff.rfl

/-- Topological first Čech cohomology $\check{H}^1(U; A)$. -/
abbrev TopCechH1 (U : I → Set X) (A : Type*) [AddCommGroup A] : Type _ :=
  topCechOneCocycleSubgroup U A ⧸ topCechCoboundarySubgroup U A

/-- Locally constant Čech $1$-cocycle $(i, j, x) \mapsto \det_2(g_{ij}(x))$ of $c$. -/
noncomputable def firstCechSWCocycle (U : I → Set X) {c : I → I → X → OrthG l}
    (hc : IsTopOrthogonalCocycle U c) : topCechOneCocycleSubgroup U (ZMod 2) :=
  ⟨fun i j x ↦ orthogonalDetBit (c i j x),
    ⟨fun i x hx ↦ by dsimp only; rw [hc.1 i x hx, orthogonalDetBit_one],
      fun i j k x hi hj hk ↦ by dsimp only; rw [← orthogonalDetBit_mul, hc.2.1 i j k x hi hj hk],
      fun i j ↦ isLocallyConstant_orthogonalDetBit_of_continuousOn (hc.2.2 i j)⟩⟩

/-- Pointwise evaluation of the Čech $1$-cocycle `firstCechSWCocycle U hc`. -/
@[simp, grind =] lemma coe_firstCechSWCocycle_apply (U : I → Set X) {c : I → I → X → OrthG l}
    (hc : IsTopOrthogonalCocycle U c) (i j : I) (x : X) :
    (firstCechSWCocycle U hc).val i j x = orthogonalDetBit (c i j x) := rfl

/-- Topological Čech **first Stiefel–Whitney class** $w_1(c)$. -/
noncomputable def firstCechSW (U : I → Set X) {c : I → I → X → OrthG l}
    (hc : IsTopOrthogonalCocycle U c) : TopCechH1 U (ZMod 2) :=
  QuotientAddGroup.mk (firstCechSWCocycle U hc)

/-- Definitional unfolding of `firstCechSW`. -/
lemma firstCechSW_def (U : I → Set X) {c : I → I → X → OrthG l} (hc : IsTopOrthogonalCocycle U c) :
    firstCechSW U hc = QuotientAddGroup.mk (firstCechSWCocycle U hc) := rfl

/-- **Čech Orientability Theorem** ($l \ge 1$): $c$ is orientable on $U \iff w_1(c) = 0$. -/
theorem isTopOrthogonalOrientable_iff_firstCechSW_eq_zero {l : ℕ} (hl : 1 ≤ l)
    (U : I → Set X) {c : I → I → X → OrthG l} (hc : IsTopOrthogonalCocycle U c) :
    IsTopOrthogonalOrientable U c ↔ firstCechSW U hc = 0 := by
  have : NeZero l := ⟨by omega⟩
  rw [firstCechSW_def, QuotientAddGroup.eq_zero_iff, mem_topCechCoboundarySubgroup_iff]; constructor
  · rintro ⟨c', ⟨h, hh_c, hh_eq⟩, hSO⟩
    refine ⟨fun i x ↦ orthogonalDetBit (h i x),
      fun i ↦ isLocallyConstant_orthogonalDetBit_of_continuousOn (hh_c i), fun i j x hi hj ↦ ?_⟩
    simp only [coe_firstCechSWCocycle_apply, Pi.zero_apply, sub_zero]; rw [CharTwo.sub_eq_add]
    have h0 := (orthogonalDetBit_eq_zero_iff _).mpr (hSO i j x hi hj)
    rw [hh_eq i j x hi hj, orthogonalDetBit_mul, orthogonalDetBit_mul, orthogonalDetBit_inv] at h0
    exact CharTwo.add_eq_zero.mp (by rw [← h0]; abel)
  · rintro ⟨β, hβ_loc, hβ_eq⟩
    let liftR : ZMod 2 → OrthG l := fun b ↦ if b = 0 then 1 else orthogonalCoordRefl l
    let h : I → X → OrthG l := fun i x ↦ liftR (β i x)
    have hh_c : ∀ i, ContinuousOn (h i) (U i) := fun i ↦
      continuousOn_iff_continuous_domRestrict.mpr ((hβ_loc i).comp liftR).continuous
    have hdet : ∀ i x, orthogonalDetBit (h i x) = β i x := fun i x ↦ by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (β i x) with h0 | h1 <;> simp [h, liftR, *]
    refine ⟨fun i j x ↦ h i x * c i j x * (h j x)⁻¹, ⟨h, hh_c, fun _ _ _ _ _ ↦ rfl⟩,
      fun i j x hi hj ↦ ?_⟩
    rw [← orthogonalDetBit_eq_zero_iff, orthogonalDetBit_mul, orthogonalDetBit_mul,
      orthogonalDetBit_inv, hdet i x, hdet j x]
    have hij := hβ_eq i j x hi hj
    simp only [coe_firstCechSWCocycle_apply, Pi.zero_apply, sub_zero] at hij
    rw [CharTwo.sub_eq_add] at hij
    rw [hij, show β i x + (β i x + β j x) + β j x = (β i x + β i x) + (β j x + β j x) by abel,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- Whitney sum additivity $w_1(c_1 \oplus c_2) = w_1(c_1) + w_1(c_2)$. -/
theorem firstCechSW_whitneySum (U : I → Set X) {c₁ : I → I → X → OrthG l₁}
    {c₂ : I → I → X → OrthG l₂}
    (hc₁ : IsTopOrthogonalCocycle U c₁) (hc₂ : IsTopOrthogonalCocycle U c₂) :
    firstCechSW U (hc₁.whitneySum hc₂) = firstCechSW U hc₁ + firstCechSW U hc₂ := by
  rw [firstCechSW_def, firstCechSW_def, firstCechSW_def, ← QuotientAddGroup.mk_add]
  congr 1; ext i j x; exact orthogonalDetBit_blockDiag (c₁ i j x) (c₂ i j x)

end TopologicalCechOrientability

section StepAndMobiusWitnesses

variable {X : Type*} {l : ℕ}
section StepCocycle
variable (X)
/-- Two-chart step coboundary cocycle on $X$ twisted on chart $0$ by $g \in O(l)$. -/
def stepGaugeCocycle (g : OrthG l) : Fin 2 → Fin 2 → X → OrthG l :=
  fun i j _ ↦ (if i = 0 then g else 1) * (if j = 0 then g else 1)⁻¹

/-- Definitional unfolding of `stepGaugeCocycle`. -/
lemma stepGaugeCocycle_def (g : OrthG l) :
    stepGaugeCocycle X g = fun i j _ ↦ (if i = 0 then g else 1) * (if j = 0 then g else 1)⁻¹ := rfl

/-- Pointwise evaluation of `stepGaugeCocycle`. -/
@[simp, grind =] lemma stepGaugeCocycle_apply (g : OrthG l) (i j : Fin 2) (x : X) :
    stepGaugeCocycle X g i j x = (if i = 0 then g else 1) * (if j = 0 then g else 1)⁻¹ := rfl
end StepCocycle
variable (X l) in
/-- Over nonempty $X$ and $l \ge 1$, the reflection step cocycle is non-trivial as a cochain. -/
theorem stepGaugeCocycle_orthogonalCoordRefl_ne_trivial [Nonempty X] [NeZero l] :
    stepGaugeCocycle X (orthogonalCoordRefl l) ≠ OrthogonalCocycle.trivial (Fin 2) X l := fun h ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa using congrArg (fun c : Fin 2 → Fin 2 → X → OrthG l ↦ orthogonalDetBit (c 0 1 x₀)) h

/-- Every two-chart step cocycle is a topological $O(l)$-cocycle on any two-set cover. -/
theorem isTopOrthogonalCocycle_stepGaugeCocycle [TopologicalSpace X] (U : Fin 2 → Set X)
    (g : OrthG l) : IsTopOrthogonalCocycle U (stepGaugeCocycle X g) :=
  ⟨fun _ _ _ ↦ mul_inv_cancel _, fun _ _ _ _ _ _ _ ↦ by simp only [stepGaugeCocycle_apply]; group,
    fun _ _ ↦ continuousOn_const⟩

/-- Every two-chart step cocycle twisted by $g \in O(l)$ is topologically gauge-trivial. -/
theorem areTopOrthogonalGaugeEquiv_stepGaugeCocycle_trivial [TopologicalSpace X] (U : Fin 2 → Set X)
    (g : OrthG l) : AreTopOrthogonalGaugeEquiv U (stepGaugeCocycle X g)
      (OrthogonalCocycle.trivial (Fin 2) X l) :=
  ⟨fun i _ ↦ (if i = 0 then g else 1)⁻¹, fun _ ↦ continuousOn_const, fun _ _ _ _ _ ↦ by
    simp only [OrthogonalCocycle.trivial_apply, stepGaugeCocycle_apply]; group⟩

/-- Every two-chart step cocycle twisted by $g \in O(l)$ is topologically orientable. -/
theorem isTopOrthogonalOrientable_stepGaugeCocycle [TopologicalSpace X] (U : Fin 2 → Set X)
    (g : OrthG l) : IsTopOrthogonalOrientable U (stepGaugeCocycle X g) :=
  ⟨_, areTopOrthogonalGaugeEquiv_stepGaugeCocycle_trivial U g, fun _ _ _ _ _ ↦ one_mem _⟩

/-- Semicircle parametrization $t \mapsto (\cos t, \pm \sin t) \in S^1$. -/
noncomputable def circleArc (sign : ℝ) (hsign : sign ^ 2 = 1) (t : ℝ) : EuclidS 2 :=
  ⟨WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then Real.cos t else sign * Real.sin t), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, ite_pow, Fin.sum_univ_two, ↓reduceIte,
      one_ne_zero, one_pow]
    linear_combination hsign * Real.sin t ^ 2 + Real.cos_sq_add_sin_sq t⟩

/-- Coordinatewise evaluation of `circleArc`. -/
@[simp, grind =] lemma circleArc_coe_apply (sign : ℝ) (hsign : sign ^ 2 = 1) (t : ℝ) (k : Fin 2) :
    (circleArc sign hsign t).val k = if k = 0 then Real.cos t else sign * Real.sin t := rfl

/-- Continuity of the semicircle parametrization `circleArc`. -/
theorem continuous_circleArc (sign : ℝ) (hsign : sign ^ 2 = 1) :
    Continuous (circleArc sign hsign) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)) _
  fin_cases k <;> [exact Real.continuous_cos; exact continuous_const.mul Real.continuous_sin]

/-- The unit Euclidean circle $S^1$ has at least two distinct points. -/
instance instNontrivialSphereFinTwo : Nontrivial (EuclidS 2) :=
  ⟨circleArc 1 (one_pow 2) 0, circleArc 1 (one_pow 2) Real.pi, fun h ↦ by
    have h0 := congrArg (fun u : EuclidS 2 ↦ u.val 0) h; simp at h0; norm_num at h0⟩

/-- Two-arc open cover $U_0 = \{u_1 > -1/2\}$, $U_1 = \{u_1 < 1/2\}$ of $S^1$. -/
def circleTwoCover (i : Fin 2) : Set (EuclidS 2) :=
  if i = 0 then {u | (-1 / 2 : ℝ) < u.val 1} else {u | u.val 1 < (1 / 2 : ℝ)}

/-- Definitional unfolding of `circleTwoCover`. -/
lemma circleTwoCover_def (i : Fin 2) : circleTwoCover i =
      if i = 0 then {u | (-1 / 2 : ℝ) < u.val 1} else {u | u.val 1 < (1 / 2 : ℝ)} := rfl

/-- Membership criterion for chart $0$ of `circleTwoCover`. -/
@[simp] lemma mem_circleTwoCover_zero (u : EuclidS 2) :
    u ∈ circleTwoCover 0 ↔ (-1 / 2 : ℝ) < u.val 1 := Iff.rfl

/-- Membership criterion for chart $1$ of `circleTwoCover`. -/
@[simp] lemma mem_circleTwoCover_one (u : EuclidS 2) :
    u ∈ circleTwoCover 1 ↔ u.val 1 < (1 / 2 : ℝ) := Iff.rfl

/-- Each chart of `circleTwoCover` is an open subset of $S^1$. -/
theorem isOpen_circleTwoCover (i : Fin 2) : IsOpen (circleTwoCover i) := by
  have hc : Continuous fun u : EuclidS 2 ↦ u.val 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
  fin_cases i <;> [exact isOpen_lt continuous_const hc; exact isOpen_lt hc continuous_const]

/-- The two open arcs `circleTwoCover 0` and `circleTwoCover 1` cover $S^1$. -/
theorem exists_mem_circleTwoCover (u : EuclidS 2) : ∃ i : Fin 2, u ∈ circleTwoCover i :=
  if h : (-1 / 2 : ℝ) < u.val 1 then ⟨0, h⟩ else ⟨1, by rw [mem_circleTwoCover_one]; linarith⟩

/-- Any point in the overlap of the two charts of `circleTwoCover` has nonzero $0$-th coordinate. -/
theorem circleTwoCover_inter_coord0_ne_zero {u : EuclidS 2} (h₀ : u ∈ circleTwoCover 0)
    (h₁ : u ∈ circleTwoCover 1) : u.val 0 ≠ 0 := fun hu0 ↦ by
  have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp u.property)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs, hu0] at h
  rw [mem_circleTwoCover_zero] at h₀; rw [mem_circleTwoCover_one] at h₁; nlinarith
section MobiusCircle
variable (l) [NeZero l]
/-- Non-tautology witness: the constant reflection family fails `IsTopOrthogonalCocycle`. -/
theorem exists_not_isTopOrthogonalCocycle :
    ∃ c : Fin 2 → Fin 2 → EuclidS 2 → OrthG l, ¬ IsTopOrthogonalCocycle circleTwoCover c :=
  ⟨fun _ _ _ ↦ orthogonalCoordRefl l, fun hc ↦ by
    have hu : circleArc 1 (one_pow 2) 0 ∈ circleTwoCover 0 := by simp; norm_num
    have h1 := congrArg orthogonalDetBit (hc.1 0 _ hu); simp at h1⟩

/-- Continuous **Möbius $O(l)$-cocycle** ($l \ge 1$) over $S^1$. -/
noncomputable def orthogonalCircleMobiusCocycle : Fin 2 → Fin 2 → EuclidS 2 → OrthG l :=
  fun i j u ↦ if i ≠ j ∧ u.val 0 < 0 then orthogonalCoordRefl l else 1

/-- Definitional unfolding of `orthogonalCircleMobiusCocycle`. -/
lemma orthogonalCircleMobiusCocycle_def : orthogonalCircleMobiusCocycle l =
    fun i j (u : EuclidS 2) ↦ if i ≠ j ∧ u.val 0 < 0 then orthogonalCoordRefl l else 1 := rfl

/-- Pointwise evaluation of `orthogonalCircleMobiusCocycle`. -/
@[simp, grind =] lemma orthogonalCircleMobiusCocycle_apply (i j : Fin 2) (u : EuclidS 2) :
    orthogonalCircleMobiusCocycle l i j u =
      if i ≠ j ∧ u.val 0 < 0 then orthogonalCoordRefl l else 1 := rfl

/-- The Möbius $O(l)$-cocycle ($l \ge 1$) is a topological $O(l)$-cocycle on `circleTwoCover`. -/
theorem isTopOrthogonalCocycle_circleMobiusCocycle :
    IsTopOrthogonalCocycle circleTwoCover (orthogonalCircleMobiusCocycle l) := by
  refine ⟨fun _ _ _ ↦ by simp, fun i j k u _ _ _ ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hu : u.val 0 < 0 <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hu]
  · by_cases hij : i = j
    · subst hij; simpa [orthogonalCircleMobiusCocycle_def] using continuousOn_const
    · refine continuousOn_iff_continuous_domRestrict.mpr (IsLocallyConstant.continuous ?_)
      rw [IsLocallyConstant.iff_eventually_eq]; rintro ⟨u, hu_i, hu_j⟩
      have hne : u.val 0 ≠ 0 := by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact circleTwoCover_inter_coord0_ne_zero hu_i hu_j |
            exact circleTwoCover_inter_coord0_ne_zero hu_j hu_i
      have hcoord : Continuous (fun v : ↑(circleTwoCover i ∩ circleTwoCover j) ↦ v.val.val 0) :=
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal).comp continuous_subtypeVal
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine Filter.eventually_of_mem ((hcoord.isOpen_preimage _ isOpen_Iio).mem_nhds hneg)
          fun v hv ↦ ?_
        have hv' : v.val.val 0 < 0 := Set.mem_preimage.mp hv
        change orthogonalCircleMobiusCocycle l i j v.val = _; simp [hij, hneg, hv']
      · refine Filter.eventually_of_mem ((hcoord.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos)
          fun v hv ↦ ?_
        have hv' : 0 < v.val.val 0 := Set.mem_preimage.mp hv
        change orthogonalCircleMobiusCocycle l i j v.val = _
        simp [hij, not_lt_of_gt hv', not_lt_of_gt hpos]

/-- Non-vanishing $w_1 \ne 0$ of the Möbius $O(l)$-cocycle ($l \ge 1$) over $S^1$. -/
theorem firstCechSW_circleMobiusCocycle_ne_zero :
    firstCechSW circleTwoCover (isTopOrthogonalCocycle_circleMobiusCocycle l) ≠ 0 := by
  intro h0; rw [firstCechSW_def, QuotientAddGroup.eq_zero_iff,
    mem_topCechCoboundarySubgroup_iff] at h0
  rcases h0 with ⟨β, hβ_loc, hβ_eq⟩
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2; have hm1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  let γ₀ := circleArc 1 h1; let γ₁ := circleArc (-1) hm1
  have hm₀ : Set.MapsTo γ₀ (Set.Icc 0 Real.pi) (circleTwoCover 0) := fun t ht ↦ by
    rw [mem_circleTwoCover_zero]; simp only [γ₀, circleArc_coe_apply, one_ne_zero, ↓reduceIte,
      one_mul]; linarith [Real.sin_nonneg_of_mem_Icc ht]
  have hm₁ : Set.MapsTo γ₁ (Set.Icc 0 Real.pi) (circleTwoCover 1) := fun t ht ↦ by
    rw [mem_circleTwoCover_one]; simp only [γ₁, circleArc_coe_apply, one_ne_zero, ↓reduceIte,
      neg_one_mul]; linarith [Real.sin_nonneg_of_mem_Icc ht]
  have hp := Subtype.preconnectedSpace (s := Set.Icc (0 : ℝ) Real.pi) isPreconnected_Icc
  have hconst (i : Fin 2) (s : ℝ) (hs : s ^ 2 = 1)
      (hm : Set.MapsTo (circleArc s hs) (Set.Icc 0 Real.pi) (circleTwoCover i)) :
      β i (circleArc s hs Real.pi) = β i (circleArc s hs 0) :=
    @IsLocallyConstant.apply_eq_of_preconnectedSpace _ _ _ hp _
      ((hβ_loc i).comp_continuous (((continuous_circleArc s hs).comp
        continuous_subtypeVal).subtype_mk fun t ↦ hm t.property))
      ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ ⟨0, le_rfl, Real.pi_pos.le⟩
  have e0 : γ₀ 0 = γ₁ 0 := Subtype.ext <| by ext k; fin_cases k <;> simp [γ₀, γ₁]
  have ePi : γ₀ Real.pi = γ₁ Real.pi := Subtype.ext <| by ext k; fin_cases k <;> simp [γ₀, γ₁]
  have h_0 := hβ_eq 0 1 (γ₀ 0) (hm₀ ⟨le_rfl, Real.pi_pos.le⟩) (e0 ▸ hm₁ ⟨le_rfl, Real.pi_pos.le⟩)
  have h_pi := hβ_eq 0 1 (γ₀ Real.pi) (hm₀ ⟨Real.pi_pos.le, le_rfl⟩)
    (ePi ▸ hm₁ ⟨Real.pi_pos.le, le_rfl⟩)
  simp only [coe_firstCechSWCocycle_apply, Pi.zero_apply, sub_zero] at h_0 h_pi
  have hd0 : orthogonalDetBit (orthogonalCircleMobiusCocycle l 0 1 (γ₀ 0)) = 0 := by
    simp [(by simp [γ₀] : ¬ (γ₀ 0).val 0 < 0)]
  have hdpi : orthogonalDetBit (orthogonalCircleMobiusCocycle l 0 1 (γ₀ Real.pi)) = 1 := by
    simp [(by simp [γ₀] : (γ₀ Real.pi).val 0 < 0)]
  rw [hd0] at h_0; dsimp only [γ₀, γ₁] at e0 h_0
  rw [hdpi, hconst 0 1 h1 hm₀, ePi, hconst 1 (-1) hm1 hm₁, ← e0, ← h_0] at h_pi
  exact one_ne_zero h_pi

/-- **Möbius Non-Orientability** ($l \ge 1$): the Möbius cocycle over $S^1$ is not orientable. -/
theorem not_isTopOrthogonalOrientable_circleMobiusCocycle :
    ¬ IsTopOrthogonalOrientable circleTwoCover (orthogonalCircleMobiusCocycle l) :=
  (isTopOrthogonalOrientable_iff_firstCechSW_eq_zero (Nat.pos_of_ne_zero (NeZero.ne l))
    circleTwoCover (isTopOrthogonalCocycle_circleMobiusCocycle l)).not.mpr
    (firstCechSW_circleMobiusCocycle_ne_zero l)
end MobiusCircle

end StepAndMobiusWitnesses

/-! ### Long exact abelian group sequences and vanishing of $\pi_2(SO(l))$ -/

section LongExactAndFrameHomotopy

section LongExactGeneral
variable {F E B : ℕ → Type*} [∀ n, AddCommGroup (F n)] [∀ n, AddCommGroup (E n)]
  [∀ n, AddCommGroup (B n)]
/-- Long exact sequence predicate on additive homomorphisms $(i_n, p_n, \partial_n)$. -/
class IsLongExactGroupSeq (i : ∀ n, F n →+ E n) (p : ∀ n, E n →+ B n)
    (bdry : ∀ n, B (n + 1) →+ F n) : Prop where
  /-- Exactness at $E_n$: $\ker(p_n) = \mathrm{im}(i_n)$. -/
  exact_i_p : ∀ n (x : E n), p n x = 0 ↔ ∃ y : F n, i n y = x
  /-- Exactness at $B_{n+1}$: $\ker(\partial_n) = \mathrm{im}(p_{n+1})$. -/
  exact_p_succ_bdry : ∀ n (b : B (n + 1)), bdry n b = 0 ↔ ∃ x : E (n + 1), p (n + 1) x = b
  /-- Exactness at $F_n$: $\ker(i_n) = \mathrm{im}(\partial_n)$. -/
  exact_bdry_i : ∀ n (y : F n), i n y = 0 ↔ ∃ b : B (n + 1), bdry n b = y

/-- Characterization of `IsLongExactGroupSeq` by exactness at $E_n$, $B_{n+1}$, and $F_n$. -/
@[grind =] theorem isLongExactGroupSeq_iff (i : ∀ n, F n →+ E n) (p : ∀ n, E n →+ B n)
    (bdry : ∀ n, B (n + 1) →+ F n) : IsLongExactGroupSeq i p bdry ↔
      (∀ n (x : E n), p n x = 0 ↔ ∃ y : F n, i n y = x) ∧
        (∀ n (b : B (n + 1)), bdry n b = 0 ↔ ∃ x : E (n + 1), p (n + 1) x = b) ∧
        (∀ n (y : F n), i n y = 0 ↔ ∃ b : B (n + 1), bdry n b = y) :=
  ⟨fun h ↦ ⟨h.exact_i_p, h.exact_p_succ_bdry, h.exact_bdry_i⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
namespace IsLongExactGroupSeq
variable {i : ∀ n, F n →+ E n} {p : ∀ n, E n →+ B n} {bdry : ∀ n, B (n + 1) →+ F n}
  (hseq : IsLongExactGroupSeq i p bdry) (m : ℕ)
section AddEquivTransfer
variable (hF : Subsingleton (F (m + 1))) (hinj : Function.Injective (i m))
/-- Isomorphism $p_{m+1} \colon E_{m+1} \simeq_+ B_{m+1}$ when $F_{m+1} = 0$ and $i_m$ injects. -/
noncomputable def addEquivOfSubsingletonOfInjective : E (m + 1) ≃+ B (m + 1) :=
  AddEquiv.ofBijective (p (m + 1)) ⟨by
      rw [injective_iff_map_eq_zero]; intro x hx
      obtain ⟨y, rfl⟩ := (hseq.exact_i_p (m + 1) x).mp hx
      rw [@Subsingleton.elim _ hF y 0, map_zero],
    fun b ↦ (hseq.exact_p_succ_bdry m b).mp <| hinj <| by
      rw [map_zero]; exact (hseq.exact_bdry_i m (bdry m b)).mpr ⟨b, rfl⟩⟩

/-- Forward evaluation of `addEquivOfSubsingletonOfInjective` is `p (m + 1)`. -/
@[simp, grind =] lemma addEquivOfSubsingletonOfInjective_apply (x : E (m + 1)) :
    hseq.addEquivOfSubsingletonOfInjective m hF hinj x = p (m + 1) x := rfl

/-- Right inverse cancellation of `addEquivOfSubsingletonOfInjective` with `p (m + 1)`. -/
@[simp, grind =] lemma proj_addEquivOfSubsingletonOfInjective_symm (b : B (m + 1)) :
    p (m + 1) ((hseq.addEquivOfSubsingletonOfInjective m hF hinj).symm b) = b :=
  (hseq.addEquivOfSubsingletonOfInjective m hF hinj).apply_symm_apply b

/-- Left inverse cancellation of `addEquivOfSubsingletonOfInjective` with `p (m + 1)`. -/
@[simp, grind =] lemma addEquivOfSubsingletonOfInjective_symm_proj (x : E (m + 1)) :
    (hseq.addEquivOfSubsingletonOfInjective m hF hinj).symm (p (m + 1) x) = x :=
  (hseq.addEquivOfSubsingletonOfInjective m hF hinj).symm_apply_apply x
end AddEquivTransfer
/-- In a long exact sequence, if $F_{m+1} = 0$ and $\partial_m$ is injective, then $E_{m+1} = 0$. -/
theorem subsingleton_total_of_injective_bdry (hseq : IsLongExactGroupSeq i p bdry) (m : ℕ)
    (hF : Subsingleton (F (m + 1))) (hbdry : Function.Injective (bdry m)) :
    Subsingleton (E (m + 1)) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (hseq.exact_i_p (m + 1) x).mp <| hbdry <|
    ((hseq.exact_p_succ_bdry m (p (m + 1) x)).mpr ⟨x, rfl⟩).trans (map_zero (bdry m)).symm
  rw [@Subsingleton.elim _ hF y 0, map_zero]

/-- In a long exact sequence, if $F_m = 0$ and $B_m = 0$, then $E_m = 0$. -/
theorem subsingleton_total_of_subsingleton_both (hseq : IsLongExactGroupSeq i p bdry) (m : ℕ)
    (hF : Subsingleton (F m)) (hB : Subsingleton (B m)) : Subsingleton (E m) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (hseq.exact_i_p m x).mp (@Subsingleton.elim _ hB (p m x) 0)
  rw [@Subsingleton.elim _ hF y 0, map_zero]

end IsLongExactGroupSeq
end LongExactGeneral

/-- Non-tautology witness: the identically zero sequence on the nontrivial abelian group
$\mathbb{Z}$ fails exactness at $E_0$, hence fails `IsLongExactGroupSeq`. -/
theorem not_isLongExactGroupSeq_zero_int :
    ¬ IsLongExactGroupSeq
      (fun _ : ℕ ↦ (0 : ℤ →+ ℤ)) (fun _ : ℕ ↦ (0 : ℤ →+ ℤ)) (fun _ : ℕ ↦ (0 : ℤ →+ ℤ)) := by
  intro h
  obtain ⟨y, hy⟩ := (h.exact_i_p 0 (1 : ℤ)).mp rfl
  simp at hy

/-- Pointed maps $(Y, y_0) \to (SO(1), I_1)$ form a singleton. -/
@[instance_reducible] def uniquePointedMapSpecialOrthogonalGroupFinOne (Y : Type*) (y₀ : Y) :
    Unique {f : Y → SOrthG 1 // f y₀ = 1} where
  default := ⟨fun _ ↦ 1, rfl⟩
  uniq f := Subtype.ext <| funext fun y ↦ Subsingleton.elim (f.val y) 1

/-- The unique pointed map $(Y, y_0) \to (SO(1), I_1)$ is the constant identity map. -/
lemma uniquePointedMapSpecialOrthogonalGroupFinOne_default (Y : Type*) (y₀ : Y) :
    (uniquePointedMapSpecialOrthogonalGroupFinOne Y y₀).default = ⟨fun _ ↦ 1, rfl⟩ := rfl
section FrameTower
variable {πSO πSphere : ℕ → ℕ → Type*} [∀ l n, AddCommGroup (πSO l n)]
  [∀ l n, AddCommGroup (πSphere l n)] (incl : ∀ l n : ℕ, πSO l n →+ πSO (l + 1) n)
  (proj : ∀ l n : ℕ, πSO (l + 1) n →+ πSphere l n)
  (bdry : ∀ l n : ℕ, πSphere l (n + 1) →+ πSO l n) (φ₁ : πSphere 1 1 ≃+ ℤ) (φ₂ : πSphere 2 2 ≃+ ℤ)
/-- Exactness, sphere connectivity, and Euler-boundary laws for $SO(l) \to SO(l+1) \to S^l$. -/
class IsExactSOFrameSeq : Prop where
  /-- Long exactness of $(i_{l,*}, p_{l,*}, \partial_{l,*})$ for all $l \ge 1$. -/
  longExact : ∀ {l : ℕ}, 1 ≤ l → IsLongExactGroupSeq (incl l) (proj l) (bdry l)
  /-- Contractibility of $SO(1)$: $\pi_n(SO(1)) = 0$ for all $n$. -/
  subsingleton_piSO_one : ∀ n : ℕ, Subsingleton (πSO 1 n)
  /-- Vanishing $\pi_2(S^1) = 0$. -/
  subsingleton_piSphere_one_two : Subsingleton (πSphere 1 2)
  /-- Connectivity $\pi_2(S^l) = 0$ for all $l \ge 3$. -/
  subsingleton_piSphere_two : ∀ {l : ℕ}, 3 ≤ l → Subsingleton (πSphere l 2)
  /-- Euler boundary law $\varphi_1(p_{1,1}(\partial_{2,1}(x))) = 2\varphi_2(x)$ on $S^2$. -/
  euler_bdry_two_one : ∀ x : πSphere 2 2, φ₁ (proj 1 1 (bdry 2 1 x)) = 2 * φ₂ x

/-- Characterization of `IsExactSOFrameSeq` by its five defining frame-tower axioms. -/
@[grind =] theorem isExactSOFrameSeq_iff :
    IsExactSOFrameSeq incl proj bdry φ₁ φ₂ ↔
      (∀ l ≥ 1, IsLongExactGroupSeq (incl l) (proj l) (bdry l)) ∧
        (∀ n : ℕ, Subsingleton (πSO 1 n)) ∧ Subsingleton (πSphere 1 2) ∧
        (∀ l ≥ 3, Subsingleton (πSphere l 2)) ∧
        ∀ x : πSphere 2 2, φ₁ (proj 1 1 (bdry 2 1 x)) = 2 * φ₂ x :=
  ⟨fun h ↦ ⟨fun _ hl ↦ h.longExact hl, h.subsingleton_piSO_one, h.subsingleton_piSphere_one_two,
    fun _ hl ↦ h.subsingleton_piSphere_two hl, h.euler_bdry_two_one⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun hl ↦ h1 _ hl, h2, h3, fun hl ↦ h4 _ hl, h5⟩⟩
namespace IsExactSOFrameSeq
include incl proj bdry φ₁ φ₂
variable [hT : IsExactSOFrameSeq incl proj bdry φ₁ φ₂]
include hT
/-- Fundamental group isomorphism $\pi_1(SO(2)) \simeq_+ \mathbb{Z}$. -/
noncomputable def pi1SO2AddEquiv : πSO 2 1 ≃+ ℤ :=
  ((hT.longExact le_rfl).addEquivOfSubsingletonOfInjective 0 (hT.subsingleton_piSO_one 1)
    (fun a b _ ↦ @Subsingleton.elim _ (hT.subsingleton_piSO_one 0) a b)).trans φ₁

/-- Forward evaluation of `pi1SO2AddEquiv` is $\varphi_1 \circ p_{1,1}$. -/
@[simp, grind =] lemma pi1SO2AddEquiv_apply (x : πSO 2 1) :
    pi1SO2AddEquiv incl proj bdry φ₁ φ₂ x = φ₁ (proj 1 1 x) := rfl

/-- Projecting the inverse of `pi1SO2AddEquiv` recovers $\varphi_1^{-1}$. -/
@[simp, grind =] lemma proj_pi1SO2AddEquiv_symm (n : ℤ) :
    proj 1 1 ((pi1SO2AddEquiv incl proj bdry φ₁ φ₂).symm n) = φ₁.symm n :=
  (hT.longExact le_rfl).proj_addEquivOfSubsingletonOfInjective_symm 0 (hT.subsingleton_piSO_one 1)
    (fun a b _ ↦ @Subsingleton.elim _ (hT.subsingleton_piSO_one 0) a b) (φ₁.symm n)

/-- Left inverse cancellation of `pi1SO2AddEquiv` with $\varphi_1 \circ p_{1,1}$. -/
@[simp, grind =] lemma pi1SO2AddEquiv_symm_proj (x : πSO 2 1) :
    (pi1SO2AddEquiv incl proj bdry φ₁ φ₂).symm (φ₁ (proj 1 1 x)) = x :=
  (pi1SO2AddEquiv incl proj bdry φ₁ φ₂).symm_apply_apply x

/-- Injectivity of $\partial_{2,1} \colon \pi_2(S^2) \to \pi_1(SO(2))$. -/
theorem injective_bdry_two_one : Function.Injective (bdry 2 1) :=
  fun x y hxy ↦ φ₂.injective <| by
    have := hT.euler_bdry_two_one x; have := hT.euler_bdry_two_one y; rw [hxy] at *; omega

/-- **Inductive vanishing $\pi_2(SO(l)) = 0$** (`Subsingleton (πSO l 2)`) for every $l \ge 1$. -/
theorem subsingleton_pi2_so {l : ℕ} (hl : 1 ≤ l) : Subsingleton (πSO l 2) := by
  have h1 := hT.subsingleton_piSO_one 2
  have h2 := (hT.longExact le_rfl).subsingleton_total_of_subsingleton_both 2 h1
    hT.subsingleton_piSphere_one_two
  have h3 := (hT.longExact (by omega : 1 ≤ 2)).subsingleton_total_of_injective_bdry 1 h2
    (injective_bdry_two_one incl proj bdry φ₁ φ₂)
  induction l with | zero => omega | succ m ih => ?_
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm <;>
    first | exact h1 | exact h2 | exact h3 |
      exact (hT.longExact (by omega)).subsingleton_total_of_subsingleton_both 2 (ih (by omega))
        (hT.subsingleton_piSphere_two hm)

/-- Every additive homomorphism $C_3 \to \pi_2(SO(l))$ vanishes identically ($l \ge 1$). -/
theorem cochain3_hom_eq_zero {l : ℕ} (hl : 1 ≤ l) {C3 : Type*} [AddZeroClass C3]
    (θ : C3 →+ πSO l 2) : θ = 0 := by
  have hs := subsingleton_pi2_so incl proj bdry φ₁ φ₂ hl; ext c; exact @Subsingleton.elim _ hs _ 0

/-- Vanishing of secondary obstructions out of $\pi_2(SO(l))$-valued $3$-cochains ($l \ge 1$). -/
theorem secondary_obstruction_eq_zero {l : ℕ} (hl : 1 ≤ l) {Cell3 H3 : Type*} [AddCommGroup H3]
    (θ₃ : (Cell3 → πSO l 2) →+ H3) (c : Cell3 → πSO l 2) : θ₃ c = 0 := by
  have hs := subsingleton_pi2_so incl proj bdry φ₁ φ₂ hl
  rw [show c = 0 from funext fun x ↦ @Subsingleton.elim _ hs (c x) 0, map_zero]
end IsExactSOFrameSeq
end FrameTower

/-- Low-degree model: $\pi_1(SO(2)) = \mathbb{Z}$ and $\pi_1(SO(l)) = \mathbb{Z}/2\mathbb{Z}$. -/
abbrev FrameHomotopySO : ℕ → ℕ → Type | 2, 1 => ℤ | _ + 3, 1 => ZMod 2 | _, _ => PUnit

/-- Additive abelian group instances on `FrameHomotopySO`. -/
instance instAddCommGroupFrameHomotopySO : ∀ l n, AddCommGroup (FrameHomotopySO l n)
  | 2, 1 => inferInstanceAs (AddCommGroup ℤ) | _ + 3, 1 => inferInstanceAs (AddCommGroup (ZMod 2))
  | 0, _ | 1, _ | 2, 0 | 2, _ + 2 | _ + 3, 0 | _ + 3, _ + 2 => inferInstanceAs (AddCommGroup PUnit)

/-- Low-degree sphere model realizing $\pi_1(S^1) = \mathbb{Z}$ and $\pi_2(S^2) = \mathbb{Z}$. -/
abbrev FrameHomotopySphere : ℕ → ℕ → Type | 1, 1 | 2, 2 => ℤ | _, _ => PUnit

/-- Additive abelian group instances on `FrameHomotopySphere`. -/
instance instAddCommGroupFrameHomotopySphere : ∀ l n, AddCommGroup (FrameHomotopySphere l n)
  | 1, 1 | 2, 2 => inferInstanceAs (AddCommGroup ℤ)
  | 0, _ | 1, 0 | 1, _ + 2 | 2, 0 | 2, 1 | 2, _ + 3 | _ + 3, _ =>
      inferInstanceAs (AddCommGroup PUnit)

/-- Fiber inclusion homomorphisms $i_{l,n}$ of the low-degree `FrameHomotopySO` realization. -/
def frameHomotopyIncl : ∀ l n : ℕ, FrameHomotopySO l n →+ FrameHomotopySO (l + 1) n
  | 2, 1 => Int.castAddHom (ZMod 2) | _ + 3, 1 => AddMonoidHom.id (ZMod 2)
  | 0, _ | 1, _ | 2, 0 | 2, _ + 2 | _ + 3, 0 | _ + 3, _ + 2 => 0

/-- Evaluation projection homomorphisms $p_{l,n}$ of the `FrameHomotopySO` model. -/
def frameHomotopyProj : ∀ l n : ℕ, FrameHomotopySO (l + 1) n →+ FrameHomotopySphere l n
  | 1, 1 => AddMonoidHom.id ℤ | 0, _ | 1, 0 | 1, _ + 2 | _ + 2, _ => 0

/-- Connecting boundary maps $\partial_{l,n}$ of `FrameHomotopySO` ($\partial_{2,1} = \times 2$). -/
def frameHomotopyBdry : ∀ l n : ℕ, FrameHomotopySphere l (n + 1) →+ FrameHomotopySO l n
  | 2, 1 => zsmulAddGroupHom 2 | 0, _ | 1, _ | 2, 0 | 2, _ + 2 | _ + 3, _ => 0

/-- At $(l, n) = (2, 1)$, `frameHomotopyBdry` is multiplication by $2$ on $\mathbb{Z}$. -/
@[simp, grind =] lemma frameHomotopyBdry_two_one : frameHomotopyBdry 2 1 = zsmulAddGroupHom 2 := rfl

private lemma exact_at_subsingleton {N M K : Type*} [AddCommGroup N] [AddCommGroup M]
    [AddCommGroup K] (hM : Subsingleton M) (g : N →+ M) (f : M →+ K) (x : M) :
    f x = 0 ↔ ∃ y : N, g y = x :=
  ⟨fun _ ↦ ⟨0, @Subsingleton.elim _ hM _ _⟩,
    fun _ ↦ by rw [@Subsingleton.elim _ hM x 0, map_zero]⟩

/-- Non-vacuity witness: `(frameHomotopyIncl, frameHomotopyProj, frameHomotopyBdry)` is exact. -/
instance instIsExactSOFrameSeqModel :
    IsExactSOFrameSeq frameHomotopyIncl frameHomotopyProj frameHomotopyBdry
      (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) where
  longExact {l} hl := by
    have hSub : Subsingleton PUnit := inferInstance; rcases l with _ | _ | _ | k
    · omega
    · refine ⟨fun n x ↦ ?_, fun n x ↦ ?_, fun _ x ↦ exact_at_subsingleton hSub _ _ x⟩
      · rcases n with _ | _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        exact ⟨fun hx ↦ ⟨0, hx.symm⟩, fun ⟨_, hy⟩ ↦ hy.symm⟩
      · rcases n with _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ @Subsingleton.elim _ hSub _ _⟩
    · refine ⟨fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_⟩
      · rcases n with _ | _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        exact ⟨fun _ ↦ ZMod.intCast_surjective x, fun _ ↦ @Subsingleton.elim _ hSub _ _⟩
      · rcases n with _ | _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        refine ⟨fun hx ↦ ⟨0, ?_⟩, fun ⟨_, hy⟩ ↦ hy ▸ rfl⟩
        change ℤ at x; change (0 : ℤ) = x; change zsmulAddGroupHom 2 x = 0 at hx
        rw [zsmulAddGroupHom_apply, zsmul_eq_mul, Int.cast_ofNat] at hx; omega
      · rcases n with _ | _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        change ℤ at x; refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
          exact ⟨k, by change zsmulAddGroupHom 2 k = x; simpa [zsmul_eq_mul] using hk.symm⟩
        · change ℤ at k; change (x : ZMod 2) = 0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mpr ⟨k, by
            simpa [frameHomotopyBdry, zsmul_eq_mul, eq_comm] using hk⟩
    · refine ⟨fun n x ↦ ?_, fun _ x ↦ exact_at_subsingleton hSub _ _ x, fun n x ↦ ?_⟩
      · rcases n with _ | _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ @Subsingleton.elim _ hSub _ _⟩
      · rcases n with _ | _ | n <;> try exact exact_at_subsingleton hSub _ _ x
        exact ⟨fun hx ↦ ⟨0, hx.symm⟩, fun ⟨_, hy⟩ ↦ hy.symm⟩
  subsingleton_piSO_one _ := inferInstanceAs (Subsingleton PUnit)
  subsingleton_piSphere_one_two := inferInstanceAs (Subsingleton PUnit)
  subsingleton_piSphere_two {l} hl := by
    rcases l with _ | _ | _ | k <;> [omega; omega; omega;
      exact inferInstanceAs (Subsingleton PUnit)]
  euler_bdry_two_one x := by change ℤ at x; change zsmulAddGroupHom 2 x = 2 * x; simp

/-- Non-tautology witness: zero boundary maps violate `IsExactSOFrameSeq`. -/
theorem not_isExactSOFrameSeq_zero_bdry : ¬ IsExactSOFrameSeq frameHomotopyIncl frameHomotopyProj
      (fun l n ↦ (0 : FrameHomotopySphere l (n + 1) →+ FrameHomotopySO l n))
      (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) := by
  intro h; have h1 : (0 : ℤ) = 2 * (1 : ℤ) := h.euler_bdry_two_one (1 : ℤ); omega

end LongExactAndFrameHomotopy

end AlgebraicTopology
