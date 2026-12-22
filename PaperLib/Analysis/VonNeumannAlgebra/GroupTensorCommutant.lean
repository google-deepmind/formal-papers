module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

/-!
# Right Group von Neumann Algebras and Spatial Tensor Commutants

This module develops the right group von Neumann algebra $\mathscr{R}(G)$ on $\ell^2(G)$ together
with the Murray–von Neumann group commutant duality $\mathscr{L}(G)' = \mathscr{R}(G)$ and
$\mathscr{R}(G)' = \mathscr{L}(G)$, and establishes the spatial tensor product commutant theorem
$(M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0})' =
M' \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$ and normal slice membership criterion
$T \in N \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0) \iff
\forall y, z \in \mathcal{H}_0,\; (\mathrm{id} \otimes \omega_{z, y})(T) \in N$ for arbitrary
concrete von Neumann algebras $M, N \subseteq \mathcal{B}(\mathcal{K})$ on completed Hilbert tensor
products $\mathcal{K} \mathbin{\widehat{\otimes}} \mathcal{H}_0$.

Conjugating bounded operators on $\ell^2(G)$ by the antiunitary inversion involution
$(J\xi)(g) = \overline{\xi(g^{-1})}$ defines an involutive conjugate-linear $*$-ring automorphism
exchanging $\lambda_g$ with $\rho_g$, hence exchanging $\mathscr{L}(G)$ with $\mathscr{R}(G)$.
Combining $J(X \delta_1) = X^* \delta_1$ on $\mathscr{L}(G)'$ and $\mathscr{R}(G)'$ proves directly
that every operator in $\mathscr{L}(G)'$ commutes with every operator in $\mathscr{R}(G)'$, yielding
$\mathscr{L}(G)' = \mathscr{R}(G)$ and characterizing coincidence
$\mathscr{L}(G) = \mathscr{R}(G)$ by commutativity of $G$. On spatial tensor products, combining
pure-tensor slice equivariance with rank-one operators on $\mathcal{H}_0$ yields both double
commutant formulas unconditionally without separability or nontriviality hypotheses, specializing to
$(\mathscr{L}(G) \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0})' =
\mathscr{R}(G) \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$.

## Main declarations

* `VonNeumannAlgebra.rightGroupVonNeumannAlgebra`,
  `VonNeumannAlgebra.rightGroupVonNeumannAlgebra_def`,
  `VonNeumannAlgebra.rightRegularCLM_mem_rightGroupVonNeumannAlgebra`,
  `VonNeumannAlgebra.rightRegularElem`, `VonNeumannAlgebra.coe_rightRegularElem`:
  the right group von Neumann algebra $\mathscr{R}(G) \coloneqq \{\rho_g : g \in G\}''$ on
  $\ell^2(G)$.
* `VonNeumannAlgebra.groupInvolutionJ`, `VonNeumannAlgebra.conjGroupTomitaJ`,
  `VonNeumannAlgebra.conjGroupTomitaJ_apply`, `VonNeumannAlgebra.conjGroupTomitaJ_invol`,
  `VonNeumannAlgebra.conjGroupTomitaJ_add`, `VonNeumannAlgebra.conjGroupTomitaJ_smul`,
  `VonNeumannAlgebra.conjGroupTomitaJ_mul`, `VonNeumannAlgebra.conjGroupTomitaJ_star`,
  `VonNeumannAlgebra.conjGroupTomitaJ_leftRegularCLM`,
  `VonNeumannAlgebra.conjGroupTomitaJ_rightRegularCLM`,
  `VonNeumannAlgebra.mem_rightGroupVonNeumannAlgebra_iff_conjGroupTomitaJ`:
  the antiunitary inversion involution $J$ and spatial conjugation $T \mapsto J T J$ on
  $\mathcal{B}(\ell^2(G))$ exchanging $\mathscr{L}(G)$ and $\mathscr{R}(G)$.
* `VonNeumannAlgebra.commutant_groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.commutant_rightGroupVonNeumannAlgebra`,
  `VonNeumannAlgebra.groupVonNeumannAlgebra_eq_rightGroupVonNeumannAlgebra_iff_forall_mul_comm`,
  `VonNeumannAlgebra.groupVonNeumannAlgebra_eq_rightGroupVonNeumannAlgebra_of_commGroup`,
  `VonNeumannAlgebra.groupVonNeumannAlgebra_ne_rightGroupVonNeumannAlgebra_perm_fin_three`:
  Murray–von Neumann group commutant duality $\mathscr{L}(G)' = \mathscr{R}(G)$,
  $\mathscr{R}(G)' = \mathscr{L}(G)$, exact commutativity characterization, and concrete $S_3$
  non-abelian sharpness witness.
* `VonNeumannAlgebra.spatialTensorTopVNA`, `VonNeumannAlgebra.spatialTensorScalarVNA`,
  `VonNeumannAlgebra.tensorSliceOp`, `VonNeumannAlgebra.inner_tensorSliceOp_apply`,
  `VonNeumannAlgebra.mem_spatialTensorScalarVNA_iff`,
  `VonNeumannAlgebra.mem_spatialTensorTopVNA_iff`,
  `VonNeumannAlgebra.commutant_spatialTensorScalarVNA`,
  `VonNeumannAlgebra.commutant_spatialTensorTopVNA`:
  spatial von Neumann tensor products $M \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$
  and $M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0}$, matrix-coefficient slices,
  slice membership characterization, and mutual commutant duality.
* `VonNeumannAlgebra.spatialTensorScalarVNA_adjoin`,
  `VonNeumannAlgebra.commutant_spatialTensorScalarVNA_groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.commutant_spatialTensorScalarVNA_rightGroupVonNeumannAlgebra`,
  `VonNeumannAlgebra.mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra_iff_commute_leftRegular`,
  `VonNeumannAlgebra.spatialTensorScalarVNA_lt_spatialTensorTopVNA_euclideanSpace_fin_two`:
  discrete group spatial tensor commutants and strict inclusion sharpness witness.

## References

* K. Mahesh Krishna, P. Sam Johnson, *Factorable Weak Operator-Valued Frames*, arXiv:2011.05875
  (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal ComplexConjugate lp Pointwise

namespace VonNeumannAlgebra

/-! ### 1. Right Group von Neumann Algebra and Group Commutant Duality -/

section GroupCommutant

variable {G : Type*} [Group G]

variable (G) in
/-- The **right discrete group von Neumann algebra**
$\mathscr{R}(G) \coloneqq \{\rho_g : g \in G\}''$ acting on $\ell^2(G)$. -/
noncomputable def rightGroupVonNeumannAlgebra :
    VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2) :=
  adjoin (Set.range (rightRegularCLM G))

variable (G) in
/-- Definitional unfolding of `VonNeumannAlgebra.rightGroupVonNeumannAlgebra`. -/
theorem rightGroupVonNeumannAlgebra_def :
    rightGroupVonNeumannAlgebra G = adjoin (Set.range (rightRegularCLM G)) := by rfl

/-- Every right regular unitary $\rho_g$ belongs to $\mathscr{R}(G)$. -/
theorem rightRegularCLM_mem_rightGroupVonNeumannAlgebra (g : G) :
    rightRegularCLM G g ∈ rightGroupVonNeumannAlgebra G :=
  subset_adjoin _ ⟨g, rfl⟩

variable (G) in
/-- The right regular unitary $\rho_g$ viewed as an element of $\mathscr{R}(G)$. -/
noncomputable def rightRegularElem (g : G) :
    rightGroupVonNeumannAlgebra G :=
  ⟨rightRegularCLM G g, rightRegularCLM_mem_rightGroupVonNeumannAlgebra g⟩

/-- Coercion of `rightRegularElem G g` to $\mathcal{B}(\ell^2(G))$ equals `rightRegularCLM G g`. -/
@[simp, grind =] theorem coe_rightRegularElem (g : G) :
    (rightRegularElem G g : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      rightRegularCLM G g := by rfl

private lemma memℓp_groupInvolutionJ (ξ : lp (fun _ : G ↦ ℂ) 2) :
    Memℓp (fun g : G ↦ star (ξ g⁻¹)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h := ((Equiv.inv G).summable_iff
    (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
  convert h using 1
  funext g
  simp [Equiv.inv_apply]

/-- The antiunitary inversion involution $J$ on $\ell^2(G)$ given by
$(J \xi)(g) = \overline{\xi(g^{-1})}$. -/
noncomputable def groupInvolutionJ :
    lp (fun _ : G ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun ξ := ⟨fun g ↦ star (ξ g⁻¹), memℓp_groupInvolutionJ ξ⟩
  invFun ξ := ⟨fun g ↦ star (ξ g⁻¹), memℓp_groupInvolutionJ ξ⟩
  left_inv ξ := by ext g; simp
  right_inv ξ := by ext g; simp
  map_add' ξ η := by
    ext g
    exact star_add (ξ g⁻¹) (η g⁻¹)
  map_smul' c ξ := by
    ext g
    exact map_mul (starRingEnd ℂ) c (ξ g⁻¹)
  norm_map' ξ := by
    let η : lp (fun _ : G ↦ ℂ) 2 := ⟨fun g ↦ star (ξ g⁻¹), memℓp_groupInvolutionJ ξ⟩
    change ‖η‖ = ‖ξ‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      have hterm : (fun g : G ↦ ‖η g‖ ^ (2 : ℝ≥0∞).toReal) =
          fun g : G ↦ ‖ξ g⁻¹‖ ^ (2 : ℝ≥0∞).toReal := by
        funext g; simp [η]
      rw [hterm]
      exact Equiv.tsum_eq (Equiv.inv G) (fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)
    rw [h2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

/-- Coordinatewise evaluation `(groupInvolutionJ ξ) g = star (ξ g⁻¹)`. -/
@[simp, grind =] theorem groupInvolutionJ_apply (ξ : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    groupInvolutionJ ξ g = star (ξ g⁻¹) := by rfl

/-- `groupInvolutionJ` is involutive on $\ell^2(G)$. -/
@[simp, grind =] theorem groupInvolutionJ_invol (ξ : lp (fun _ : G ↦ ℂ) 2) :
    groupInvolutionJ (groupInvolutionJ ξ) = ξ := by
  ext g
  simp

private lemma inner_groupInvolutionJ (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪groupInvolutionJ ξ, groupInvolutionJ η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hterm : (fun g : G ↦ ⟪groupInvolutionJ ξ g, groupInvolutionJ η g⟫_ℂ) =
      fun g : G ↦ ⟪η g⁻¹, ξ g⁻¹⟫_ℂ := by
    funext g
    change ⟪(starRingEnd ℂ) (ξ g⁻¹ : ℂ), (starRingEnd ℂ) (η g⁻¹ : ℂ)⟫_ℂ =
      ⟪(η g⁻¹ : ℂ), (ξ g⁻¹ : ℂ)⟫_ℂ
    rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]
  rw [hterm]
  exact Equiv.tsum_eq (Equiv.inv G) (fun g : G ↦ ⟪η g, ξ g⟫_ℂ)

private lemma inner_groupInvolutionJ_left (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪groupInvolutionJ ξ, η⟫_ℂ = ⟪groupInvolutionJ η, ξ⟫_ℂ := by
  conv_lhs => rw [← groupInvolutionJ_invol η]
  exact inner_groupInvolutionJ ξ (groupInvolutionJ η)

private lemma inner_groupInvolutionJ_right (ξ η : lp (fun _ : G ↦ ℂ) 2) :
    ⟪ξ, groupInvolutionJ η⟫_ℂ = ⟪η, groupInvolutionJ ξ⟫_ℂ := by
  conv_lhs => rw [← groupInvolutionJ_invol ξ]
  exact inner_groupInvolutionJ (groupInvolutionJ ξ) η

/-- Spatial conjugation $T \mapsto J T J$ on $\mathcal{B}(\ell^2(G))$ by the antiunitary inversion
involution `groupInvolutionJ`. -/
noncomputable def conjGroupTomitaJ
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ groupInvolutionJ (T (groupInvolutionJ ξ))
      map_add' := fun ξ η ↦ by simp
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_self_apply] }
    ‖T‖ fun ξ ↦ by
      change ‖groupInvolutionJ (T (groupInvolutionJ ξ))‖ ≤ ‖T‖ * ‖ξ‖
      rw [groupInvolutionJ.norm_map]
      exact (T.le_opNorm (groupInvolutionJ ξ)).trans (by rw [groupInvolutionJ.norm_map])

/-- Definitional evaluation `(conjGroupTomitaJ T) ξ = groupInvolutionJ (T (groupInvolutionJ ξ))`. -/
@[simp, grind =] theorem conjGroupTomitaJ_apply
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
    (ξ : lp (fun _ : G ↦ ℂ) 2) :
    conjGroupTomitaJ T ξ = groupInvolutionJ (T (groupInvolutionJ ξ)) := by rfl

/-- `conjGroupTomitaJ` is involutive on $\mathcal{B}(\ell^2(G))$. -/
@[simp, grind =] theorem conjGroupTomitaJ_invol
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    conjGroupTomitaJ (conjGroupTomitaJ T) = T := by
  ext1 ξ
  simp

/-- `conjGroupTomitaJ` fixes `1`. -/
@[simp, grind =] theorem conjGroupTomitaJ_one :
    conjGroupTomitaJ (1 : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = 1 := by
  ext1 ξ
  simp

/-- `conjGroupTomitaJ` fixes `0`. -/
@[simp, grind =] theorem conjGroupTomitaJ_zero :
    conjGroupTomitaJ (0 : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = 0 := by
  ext1 ξ
  simp

/-- Multiplicativity of `conjGroupTomitaJ`: $J (A B) J = (J A J)(J B J)$. -/
theorem conjGroupTomitaJ_mul
    (A B : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    conjGroupTomitaJ (A * B) = conjGroupTomitaJ A * conjGroupTomitaJ B := by
  ext1 ξ
  change groupInvolutionJ (A (B (groupInvolutionJ ξ))) =
    groupInvolutionJ (A (groupInvolutionJ (groupInvolutionJ (B (groupInvolutionJ ξ)))))
  rw [groupInvolutionJ_invol]

/-- Adjoint preservation of `conjGroupTomitaJ`: $J A^* J = (J A J)^*$. -/
@[simp, grind =] theorem conjGroupTomitaJ_star
    (A : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    conjGroupTomitaJ (star A) = star (conjGroupTomitaJ A) := by
  ext1 ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [conjGroupTomitaJ_apply, inner_groupInvolutionJ_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    conjGroupTomitaJ_apply, inner_groupInvolutionJ_left]

/-- Tomita conjugation sends each left regular unitary $\lambda_g$ to $\rho_g$. -/
@[simp, grind =] theorem conjGroupTomitaJ_leftRegularCLM (g : G) :
    conjGroupTomitaJ (leftRegularCLM G g) = rightRegularCLM G g := by
  ext ξ k
  simp [mul_inv_rev]

/-- Tomita conjugation sends each right regular unitary $\rho_g$ to $\lambda_g$. -/
@[simp, grind =] theorem conjGroupTomitaJ_rightRegularCLM (g : G) :
    conjGroupTomitaJ (rightRegularCLM G g) = leftRegularCLM G g := by
  rw [← conjGroupTomitaJ_leftRegularCLM g, conjGroupTomitaJ_invol]

private lemma mem_centralizer_image_conjGroupTomitaJ
    (s : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :
    conjGroupTomitaJ T ∈ (conjGroupTomitaJ '' s).centralizer ↔ T ∈ s.centralizer := by
  constructor
  · intro h A hA
    have hEq := h (conjGroupTomitaJ A) ⟨A, hA, rfl⟩
    rw [← conjGroupTomitaJ_mul, ← conjGroupTomitaJ_mul] at hEq
    simpa using congrArg conjGroupTomitaJ hEq
  · rintro h _ ⟨A, hA, rfl⟩
    rw [← conjGroupTomitaJ_mul, ← conjGroupTomitaJ_mul, h A hA]

private lemma image_conjGroupTomitaJ_centralizer
    (s : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    (conjGroupTomitaJ '' s).centralizer = conjGroupTomitaJ '' s.centralizer := by
  ext T
  refine ⟨fun h ↦ ⟨conjGroupTomitaJ T, ?_, conjGroupTomitaJ_invol T⟩,
    fun ⟨S, hS, hST⟩ ↦ hST ▸ (mem_centralizer_image_conjGroupTomitaJ s S).mpr hS⟩
  rw [← mem_centralizer_image_conjGroupTomitaJ s (conjGroupTomitaJ T), conjGroupTomitaJ_invol]
  exact h

private lemma star_range_leftRegularCLM :
    star (Set.range (leftRegularCLM G)) ⊆ Set.range (leftRegularCLM G) := by
  rintro T hT
  obtain ⟨g, hg⟩ := Set.mem_star.mp hT
  refine ⟨g⁻¹, ?_⟩
  rw [← star_leftRegularCLM, hg, star_star]

private lemma star_range_rightRegularCLM :
    star (Set.range (rightRegularCLM G)) ⊆ Set.range (rightRegularCLM G) := by
  rintro T hT
  obtain ⟨g, hg⟩ := Set.mem_star.mp hT
  refine ⟨g⁻¹, ?_⟩
  rw [← star_rightRegularCLM, hg, star_star]

/-- Spatial Tomita conjugation exchanges $\mathscr{L}(G)$ and $\mathscr{R}(G)$:
$T \in \mathscr{R}(G) \iff J T J \in \mathscr{L}(G)$. -/
theorem mem_rightGroupVonNeumannAlgebra_iff_conjGroupTomitaJ
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2} :
    T ∈ rightGroupVonNeumannAlgebra G ↔ conjGroupTomitaJ T ∈ groupVonNeumannAlgebra G := by
  have himg : conjGroupTomitaJ '' Set.range (leftRegularCLM G) =
      Set.range (rightRegularCLM G) := by
    ext S
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨g, rfl⟩, hS⟩ ↦ ⟨g, by rwa [conjGroupTomitaJ_leftRegularCLM] at hS⟩,
      fun ⟨g, hS⟩ ↦ ⟨leftRegularCLM G g, ⟨g, rfl⟩, by rwa [conjGroupTomitaJ_leftRegularCLM]⟩⟩
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, rightGroupVonNeumannAlgebra_def,
    groupVonNeumannAlgebra_def, coe_adjoin_of_star_subset star_range_rightRegularCLM,
    coe_adjoin_of_star_subset star_range_leftRegularCLM, ← himg,
    image_conjGroupTomitaJ_centralizer, image_conjGroupTomitaJ_centralizer]
  refine ⟨fun ⟨S, hS, hST⟩ ↦ by rwa [← hST, conjGroupTomitaJ_invol],
    fun h ↦ ⟨conjGroupTomitaJ T, h, conjGroupTomitaJ_invol T⟩⟩

private lemma groupInvolutionJ_apply_delta_of_mem_commutant_left
    {T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hT : T ∈ (groupVonNeumannAlgebra G).commutant) :
    groupInvolutionJ (T (groupDelta (1 : G))) = (star T) (groupDelta (1 : G)) := by
  ext g
  have hcomm : leftRegularCLM G g (T (groupDelta (1 : G))) =
      T (leftRegularCLM G g (groupDelta (1 : G))) :=
    DFunLike.congr_fun
      (mem_commutant_iff.mp hT (leftRegularCLM G g) (leftRegularCLM_mem_groupVonNeumannAlgebra g))
      (groupDelta (1 : G))
  calc groupInvolutionJ (T (groupDelta (1 : G))) g
      = star ⟪groupDelta g⁻¹, T (groupDelta (1 : G))⟫_ℂ := by
          rw [groupInvolutionJ_apply, inner_groupDelta_left]
    _ = ⟪T (groupDelta (1 : G)), leftRegularCLM G g⁻¹ (groupDelta (1 : G))⟫_ℂ := by
          rw [leftRegularCLM_groupDelta, mul_one, RCLike.star_def, inner_conj_symm]
    _ = ⟪leftRegularCLM G g (T (groupDelta (1 : G))), groupDelta (1 : G)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            star_leftRegularCLM, inv_inv]
    _ = ⟪T (groupDelta g), groupDelta (1 : G)⟫_ℂ := by
          rw [hcomm, leftRegularCLM_groupDelta, mul_one]
    _ = (star T) (groupDelta (1 : G)) g := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            inner_groupDelta_left]

private lemma groupInvolutionJ_apply_delta_of_mem_commutant_right
    {X : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hX : X ∈ (rightGroupVonNeumannAlgebra G).commutant) :
    groupInvolutionJ (X (groupDelta (1 : G))) = (star X) (groupDelta (1 : G)) := by
  ext g
  have hcomm : rightRegularCLM G g⁻¹ (X (groupDelta (1 : G))) =
      X (rightRegularCLM G g⁻¹ (groupDelta (1 : G))) :=
    DFunLike.congr_fun
      (mem_commutant_iff.mp hX (rightRegularCLM G g⁻¹)
        (rightRegularCLM_mem_rightGroupVonNeumannAlgebra g⁻¹))
      (groupDelta (1 : G))
  calc groupInvolutionJ (X (groupDelta (1 : G))) g
      = star ⟪groupDelta g⁻¹, X (groupDelta (1 : G))⟫_ℂ := by
          rw [groupInvolutionJ_apply, inner_groupDelta_left]
    _ = ⟪X (groupDelta (1 : G)), rightRegularCLM G g (groupDelta (1 : G))⟫_ℂ := by
          rw [rightRegularCLM_groupDelta, one_mul, RCLike.star_def, inner_conj_symm]
    _ = ⟪rightRegularCLM G g⁻¹ (X (groupDelta (1 : G))), groupDelta (1 : G)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            star_rightRegularCLM]
    _ = ⟪X (groupDelta g), groupDelta (1 : G)⟫_ℂ := by
          rw [hcomm, rightRegularCLM_groupDelta, one_mul, inv_inv]
    _ = (star X) (groupDelta (1 : G)) g := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            inner_groupDelta_left]

private lemma apply_delta_comm_of_mem_commutants
    {T X : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (hT : T ∈ (groupVonNeumannAlgebra G).commutant)
    (hX : X ∈ (rightGroupVonNeumannAlgebra G).commutant) :
    X (T (groupDelta (1 : G))) = T (X (groupDelta (1 : G))) := by
  ext g
  have hXstar : (star X) (rightRegularCLM G g⁻¹ (groupDelta (1 : G))) =
      rightRegularCLM G g⁻¹ ((star X) (groupDelta (1 : G))) :=
    (DFunLike.congr_fun
      (mem_commutant_iff.mp (star_mem hX) (rightRegularCLM G g⁻¹)
        (rightRegularCLM_mem_rightGroupVonNeumannAlgebra g⁻¹))
      (groupDelta (1 : G))).symm
  have hTstar : leftRegularCLM G g ((star T) (groupDelta (1 : G))) =
      (star T) (leftRegularCLM G g (groupDelta (1 : G))) :=
    DFunLike.congr_fun
      (mem_commutant_iff.mp (star_mem hT) (leftRegularCLM G g)
        (leftRegularCLM_mem_groupVonNeumannAlgebra g))
      (groupDelta (1 : G))
  have hJ_intertwine : rightRegularCLM G g⁻¹ (groupInvolutionJ (X (groupDelta (1 : G)))) =
      groupInvolutionJ (leftRegularCLM G g⁻¹ (X (groupDelta (1 : G)))) := by
    have h := DFunLike.congr_fun (conjGroupTomitaJ_leftRegularCLM g⁻¹)
      (groupInvolutionJ (X (groupDelta (1 : G))))
    rw [conjGroupTomitaJ_apply, groupInvolutionJ_invol] at h
    exact h.symm
  calc X (T (groupDelta (1 : G))) g
      = ⟪(star X) (groupDelta g), T (groupDelta (1 : G))⟫_ℂ := by
          rw [← inner_groupDelta_left, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪rightRegularCLM G g⁻¹ ((star X) (groupDelta (1 : G))), T (groupDelta (1 : G))⟫_ℂ := by
          have hg : groupDelta g = rightRegularCLM G g⁻¹ (groupDelta (1 : G)) := by
            rw [rightRegularCLM_groupDelta, one_mul, inv_inv]
          rw [hg, hXstar]
    _ = ⟪groupInvolutionJ (leftRegularCLM G g⁻¹ (X (groupDelta (1 : G)))),
          T (groupDelta (1 : G))⟫_ℂ := by
          rw [← groupInvolutionJ_apply_delta_of_mem_commutant_right hX, hJ_intertwine]
    _ = ⟪(star T) (groupDelta (1 : G)), leftRegularCLM G g⁻¹ (X (groupDelta (1 : G)))⟫_ℂ := by
          rw [inner_groupInvolutionJ_left, groupInvolutionJ_apply_delta_of_mem_commutant_left hT]
    _ = ⟪leftRegularCLM G g ((star T) (groupDelta (1 : G))), X (groupDelta (1 : G))⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            star_leftRegularCLM, inv_inv]
    _ = ⟪(star T) (groupDelta g), X (groupDelta (1 : G))⟫_ℂ := by
          rw [hTstar, leftRegularCLM_groupDelta, mul_one]
    _ = T (X (groupDelta (1 : G))) g := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            star_star, inner_groupDelta_left]

omit [Group G] in
private lemma clm_ext_groupDelta
    {U V : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (h : ∀ g : G, U (groupDelta g) = V (groupDelta g)) : U = V := by
  have hadj : U.adjoint = V.adjoint := by
    ext η g
    rw [← inner_groupDelta_left, ← inner_groupDelta_left,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, h g]
  simpa using congrArg ContinuousLinearMap.adjoint hadj

variable (G) in
/-- **Murray–von Neumann group commutant theorem ($\mathscr{L}(G)' = \mathscr{R}(G)$)**:
the commutant of the left group von Neumann algebra on $\ell^2(G)$ equals the right group von
Neumann algebra. -/
@[simp, grind =] theorem commutant_groupVonNeumannAlgebra :
    (groupVonNeumannAlgebra G).commutant = rightGroupVonNeumannAlgebra G := by
  have hR_le : rightGroupVonNeumannAlgebra G ≤ (groupVonNeumannAlgebra G).commutant := by
    rw [rightGroupVonNeumannAlgebra_def, adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    exact rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g
  have hL_le : groupVonNeumannAlgebra G ≤ (rightGroupVonNeumannAlgebra G).commutant :=
    le_commutant_comm.mp hR_le
  refine le_antisymm (fun T hT ↦ ?_) hR_le
  rw [← commutant_commutant (rightGroupVonNeumannAlgebra G), mem_commutant_iff]
  intro X hX
  refine clm_ext_groupDelta fun h ↦ ?_
  have hl_mem : leftRegularCLM G h ∈ (rightGroupVonNeumannAlgebra G).commutant :=
    hL_le (leftRegularCLM_mem_groupVonNeumannAlgebra h)
  have hTl : leftRegularCLM G h (T (groupDelta (1 : G))) =
      T (leftRegularCLM G h (groupDelta (1 : G))) :=
    DFunLike.congr_fun
      (mem_commutant_iff.mp hT (leftRegularCLM G h) (leftRegularCLM_mem_groupVonNeumannAlgebra h))
      (groupDelta (1 : G))
  have hc := apply_delta_comm_of_mem_commutants hT (mul_mem hX hl_mem)
  change X (leftRegularCLM G h (T (groupDelta (1 : G)))) =
    T (X (leftRegularCLM G h (groupDelta (1 : G)))) at hc
  rw [hTl, leftRegularCLM_groupDelta, mul_one] at hc
  exact hc

variable (G) in
/-- **Dual group commutant theorem ($\mathscr{R}(G)' = \mathscr{L}(G)$)**:
the commutant of the right group von Neumann algebra on $\ell^2(G)$ equals the left group von
Neumann algebra. -/
@[simp, grind =] theorem commutant_rightGroupVonNeumannAlgebra :
    (rightGroupVonNeumannAlgebra G).commutant = groupVonNeumannAlgebra G := by
  rw [← commutant_groupVonNeumannAlgebra G, commutant_commutant]

variable (G) in
/-- Exact characterization of coincidence $\mathscr{L}(G) = \mathscr{R}(G)$: the left and right
group von Neumann algebras on $\ell^2(G)$ coincide if and only if $G$ is abelian. -/
theorem groupVonNeumannAlgebra_eq_rightGroupVonNeumannAlgebra_iff_forall_mul_comm :
    groupVonNeumannAlgebra G = rightGroupVonNeumannAlgebra G ↔ ∀ g h : G, g * h = h * g := by
  refine ⟨fun heq g h ↦ ?_, fun hcomm ↦ ?_⟩
  · have hmem : leftRegularCLM G h ∈ (groupVonNeumannAlgebra G).commutant := by
      rw [commutant_groupVonNeumannAlgebra, ← heq]
      exact leftRegularCLM_mem_groupVonNeumannAlgebra h
    have hc := DFunLike.congr_fun
      (mem_commutant_iff.mp hmem (leftRegularCLM G g)
        (leftRegularCLM_mem_groupVonNeumannAlgebra g))
      (groupDelta (1 : G))
    change leftRegularCLM G g (leftRegularCLM G h (groupDelta (1 : G))) =
      leftRegularCLM G h (leftRegularCLM G g (groupDelta (1 : G))) at hc
    rw [leftRegularCLM_groupDelta, mul_one, leftRegularCLM_groupDelta,
      leftRegularCLM_groupDelta, mul_one, leftRegularCLM_groupDelta] at hc
    by_contra hne
    have h1 : (groupDelta (g * h) : ∀ _, ℂ) (g * h) = 1 := by
      classical rw [groupDelta_eq_single, lp.single_apply_self]
    have h0 : (groupDelta (h * g) : ∀ _, ℂ) (g * h) = 0 := by
      classical rw [groupDelta_eq_single, lp.single_apply, Pi.single_eq_of_ne hne]
    rw [hc] at h1
    exact zero_ne_one (h0.symm.trans h1)
  · rw [groupVonNeumannAlgebra_def, rightGroupVonNeumannAlgebra_def]
    congr 1
    ext T
    simp only [Set.mem_range]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩⟩
    · rw [← hg]; ext ξ x; simp [hcomm]
    · rw [← hg]; ext ξ x; simp [hcomm]

end GroupCommutant

/-- For every commutative group $G$, $\mathscr{L}(G) = \mathscr{R}(G)$, and hence $\mathscr{L}(G)$
equals its own commutant $\mathscr{L}(G)' = \mathscr{L}(G)$. -/
theorem groupVonNeumannAlgebra_eq_rightGroupVonNeumannAlgebra_of_commGroup
    (G : Type*) [CommGroup G] :
    groupVonNeumannAlgebra G = rightGroupVonNeumannAlgebra G :=
  (groupVonNeumannAlgebra_eq_rightGroupVonNeumannAlgebra_iff_forall_mul_comm G).mpr mul_comm

/-- Concrete non-abelian sharpness witness on the symmetric group
$S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$: $\mathscr{L}(S_3) \ne \mathscr{R}(S_3)$. -/
theorem groupVonNeumannAlgebra_ne_rightGroupVonNeumannAlgebra_perm_fin_three :
    groupVonNeumannAlgebra (Equiv.Perm (Fin 3)) ≠
      rightGroupVonNeumannAlgebra (Equiv.Perm (Fin 3)) := by
  intro heq
  have hcomm :=
    (groupVonNeumannAlgebra_eq_rightGroupVonNeumannAlgebra_iff_forall_mul_comm _).mp heq
  have h := hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have h0 := Equiv.Perm.ext_iff.mp h 0
  have hne : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 ≠
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 := by decide
  exact hne h0

/-! ### 2. Spatial Tensor Product von Neumann Algebras and Tensor Commutants -/

section SpatialTensorDefs

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The **spatial tensor product von Neumann algebra**
$M \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$ on
$\mathcal{K} \mathbin{\widehat{\otimes}} \mathcal{H}_0$, generated by
$\{a \mathbin{\widehat{\otimes}} I_{\mathcal{H}_0} : a \in M\}$ and
$\{I_{\mathcal{K}} \mathbin{\widehat{\otimes}} b : b \in \mathcal{B}(\mathcal{H}_0)\}$. -/
noncomputable def spatialTensorTopVNA (M : VonNeumannAlgebra K) (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    VonNeumannAlgebra (HilbertTensor ℂ K H₀) :=
  adjoin ({X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} ∪
    {Y | ∃ b : H₀ →L[ℂ] H₀, Y = HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b})

/-- Definitional unfolding of `VonNeumannAlgebra.spatialTensorTopVNA`. -/
theorem spatialTensorTopVNA_def (M : VonNeumannAlgebra K) (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    spatialTensorTopVNA M H₀ =
      adjoin ({X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} ∪
        {Y | ∃ b : H₀ →L[ℂ] H₀, Y = HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b}) := by rfl

/-- The **amplified scalar-factor von Neumann algebra**
$M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0}$ on
$\mathcal{K} \mathbin{\widehat{\otimes}} \mathcal{H}_0$, generated by
$\{a \mathbin{\widehat{\otimes}} I_{\mathcal{H}_0} : a \in M\}$. -/
noncomputable def spatialTensorScalarVNA (M : VonNeumannAlgebra K) (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    VonNeumannAlgebra (HilbertTensor ℂ K H₀) :=
  adjoin {X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)}

/-- Definitional unfolding of `VonNeumannAlgebra.spatialTensorScalarVNA`. -/
theorem spatialTensorScalarVNA_def (M : VonNeumannAlgebra K) (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    spatialTensorScalarVNA M H₀ =
      adjoin {X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} := by rfl

end SpatialTensorDefs

section SpatialTensorSlice

variable {K H₀ : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

/-- Matrix-coefficient right-leg slice operator
$L_z^* T L_y = (\mathrm{id}_{\mathcal{K}} \otimes \omega_{z, y})(T) \in \mathcal{B}(\mathcal{K})$
associated to $T \in \mathcal{B}(\mathcal{K} \mathbin{\widehat{\otimes}} \mathcal{H}_0)$ and
$y, z \in \mathcal{H}_0$. -/
noncomputable def tensorSliceOp
    (T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀) (y z : H₀) : K →L[ℂ] K :=
  HilbertTensor.rightSlice z y T

/-- Identification of `tensorSliceOp T y z` with `HilbertTensor.rightSlice z y T`. -/
theorem tensorSliceOp_eq_rightSlice
    (T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀) (y z : H₀) :
    tensorSliceOp T y z = HilbertTensor.rightSlice z y T := by rfl

/-- Definitional unfolding of `VonNeumannAlgebra.tensorSliceOp` via pure-tensor insertions. -/
theorem tensorSliceOp_def
    (T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀) (y z : H₀) :
    tensorSliceOp T y z =
      (HilbertTensor.tmulLeft ℂ z).adjoint.comp (T.comp (HilbertTensor.tmulLeft ℂ y)) := by
  rw [tensorSliceOp_eq_rightSlice, HilbertTensor.rightSlice_def]

/-- Inner-product characterization of `tensorSliceOp`:
$\langle \xi, \mathrm{tensorSliceOp}(T, y, z)\,\eta \rangle =
\langle \xi \mathbin{\widehat{\otimes}} z, T(\eta \mathbin{\widehat{\otimes}} y) \rangle$. -/
@[simp, grind =] theorem inner_tensorSliceOp_apply
    (T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀) (y z : H₀) (ξ η : K) :
    ⟪ξ, tensorSliceOp T y z η⟫_ℂ =
      ⟪HilbertTensor.tmul ℂ ξ z, T (HilbertTensor.tmul ℂ η y)⟫_ℂ := by
  rw [tensorSliceOp_eq_rightSlice]
  exact HilbertTensor.inner_rightSlice_apply z y T ξ η

/-- Evaluation of `tensorSliceOp` on a completed tensor operator `mapL a b`. -/
@[simp, grind =] theorem tensorSliceOp_mapL (a : K →L[ℂ] K) (b : H₀ →L[ℂ] H₀) (y z : H₀) :
    tensorSliceOp (HilbertTensor.mapL a b) y z = ⟪z, b y⟫_ℂ • a := by
  rw [tensorSliceOp_eq_rightSlice]
  exact HilbertTensor.rightSlice_mapL z y a b

/-- Adjoint compatibility of `tensorSliceOp`. -/
@[simp, grind =] theorem adjoint_tensorSliceOp
    (T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀) (y z : H₀) :
    (tensorSliceOp T y z).adjoint = tensorSliceOp T.adjoint z y := by
  rw [tensorSliceOp_eq_rightSlice, tensorSliceOp_eq_rightSlice]
  exact HilbertTensor.adjoint_rightSlice z y T

private noncomputable def rankOneCLM (u v : H₀) : H₀ →L[ℂ] H₀ :=
  (ContinuousLinearMap.toSpanSingleton ℂ u).comp (innerSL ℂ v)

private lemma rankOneCLM_apply (u v x : H₀) : rankOneCLM u v x = ⟪v, x⟫_ℂ • u := rfl

end SpatialTensorSlice

section SpatialTensorInclusion

variable {K H₀ : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

/-- Every operator $a \mathbin{\widehat{\otimes}} I_{\mathcal{H}_0}$ ($a \in M$) belongs to
`spatialTensorScalarVNA M H₀`. -/
theorem mapL_id_mem_spatialTensorScalarVNA {M : VonNeumannAlgebra K} {a : K →L[ℂ] K}
    (ha : a ∈ M) :
    HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) ∈ spatialTensorScalarVNA M H₀ :=
  subset_adjoin _ ⟨a, ha, rfl⟩

/-- Inclusion $M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0} \le
M \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$. -/
theorem spatialTensorScalarVNA_le_spatialTensorTopVNA (M : VonNeumannAlgebra K) :
    spatialTensorScalarVNA M H₀ ≤ spatialTensorTopVNA M H₀ :=
  adjoin_mono Set.subset_union_left

/-- Every operator $a \mathbin{\widehat{\otimes}} b$ ($a \in M$, $b \in \mathcal{B}(\mathcal{H}_0)$)
belongs to `spatialTensorTopVNA M H₀`. -/
theorem mapL_mem_spatialTensorTopVNA {M : VonNeumannAlgebra K} {a : K →L[ℂ] K} (ha : a ∈ M)
    (b : H₀ →L[ℂ] H₀) :
    HilbertTensor.mapL a b ∈ spatialTensorTopVNA M H₀ := by
  have h1 : HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) ∈ spatialTensorTopVNA M H₀ :=
    subset_adjoin _ (Or.inl ⟨a, ha, rfl⟩)
  have h2 : HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b ∈ spatialTensorTopVNA M H₀ :=
    subset_adjoin _ (Or.inr ⟨b, rfl⟩)
  have hmul : HilbertTensor.mapL a b =
      HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) *
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b := by
    rw [ContinuousLinearMap.mul_def, ← HilbertTensor.mapL_comp]
    simp
  rw [hmul]
  exact mul_mem h1 h2

end SpatialTensorInclusion

section SpatialTensorCommutant

variable {K H₀ : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

private lemma star_id_clm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    star (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ E :=
  star_one (E →L[ℂ] E)

private lemma adjoint_rankOneCLM (u v : H₀) :
    (rankOneCLM u v).adjoint = rankOneCLM v u := by
  ext1 y
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneCLM_apply, rankOneCLM_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma commute_mapL_id_iff_forall_tensorSliceOp
    (a : K →L[ℂ] K) (T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀) :
    HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) * T =
        T * HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) ↔
      ∀ y z : H₀, a * tensorSliceOp T y z = tensorSliceOp T y z * a := by
  have hslice_left : ∀ y z : H₀,
      tensorSliceOp (HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) * T) y z =
        a * tensorSliceOp T y z := fun y z ↦ by
    have h := HilbertTensor.rightSlice_mapL_comp_comp_mapL z y a (ContinuousLinearMap.id ℂ K)
      (ContinuousLinearMap.id ℂ H₀) (ContinuousLinearMap.id ℂ H₀) T
    simpa only [tensorSliceOp_eq_rightSlice, ContinuousLinearMap.mul_def,
      HilbertTensor.mapL_id_id, ContinuousLinearMap.comp_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply] using h
  have hslice_right : ∀ y z : H₀,
      tensorSliceOp (T * HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)) y z =
        tensorSliceOp T y z * a := fun y z ↦ by
    have h := HilbertTensor.rightSlice_mapL_comp_comp_mapL z y (ContinuousLinearMap.id ℂ K) a
      (ContinuousLinearMap.id ℂ H₀) (ContinuousLinearMap.id ℂ H₀) T
    simpa only [tensorSliceOp_eq_rightSlice, ContinuousLinearMap.mul_def,
      HilbertTensor.mapL_id_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply] using h
  refine ⟨fun h y z ↦ ?_, fun h ↦ ?_⟩
  · rw [← hslice_left, ← hslice_right, h]
  · rw [← sub_eq_zero, HilbertTensor.eq_zero_iff_forall_rightSlice_eq_zero]
    intro z y
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, HilbertTensor.rightSlice_add,
      HilbertTensor.rightSlice_smul, ← tensorSliceOp_eq_rightSlice,
      ← tensorSliceOp_eq_rightSlice, hslice_left, hslice_right, h y z]
    simp

private lemma star_scalarGenSet_subset (M : VonNeumannAlgebra K) :
    star {X : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀ |
      ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} ⊆
      {X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} := by
  rintro X hX
  obtain ⟨a, ha, hEq⟩ := Set.mem_star.mp hX
  refine ⟨star a, star_mem ha, ?_⟩
  have hst := congrArg star hEq
  rw [star_star, HilbertTensor.star_mapL, star_id_clm] at hst
  exact hst

private lemma star_topGenSet_subset (M : VonNeumannAlgebra K) :
    star ({X : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀ |
        ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} ∪
      {Y | ∃ b : H₀ →L[ℂ] H₀, Y = HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b}) ⊆
      ({X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} ∪
        {Y | ∃ b : H₀ →L[ℂ] H₀, Y = HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b}) := by
  rw [Set.union_star]
  refine Set.union_subset ((star_scalarGenSet_subset M).trans Set.subset_union_left) ?_
  rintro Y hY
  obtain ⟨b, hEq⟩ := Set.mem_star.mp hY
  refine Or.inr ⟨star b, ?_⟩
  have hst := congrArg star hEq
  rw [star_star, HilbertTensor.star_mapL, star_id_clm] at hst
  exact hst

private lemma centralizer_scalarGenSet (M : VonNeumannAlgebra K) :
    ({X : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀ |
      ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)}).centralizer =
      {T | ∀ y z : H₀, tensorSliceOp T y z ∈ M.commutant} := by
  ext T
  constructor
  · intro h y z
    rw [mem_commutant_iff]
    intro a ha
    exact (commute_mapL_id_iff_forall_tensorSliceOp a T).mp (h _ ⟨a, ha, rfl⟩) y z
  · rintro h _ ⟨a, ha, rfl⟩
    exact (commute_mapL_id_iff_forall_tensorSliceOp a T).mpr fun y z ↦
      mem_commutant_iff.mp (h y z) a ha

private lemma centralizer_topGenSet (N : VonNeumannAlgebra K) :
    ({X : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀ |
        ∃ a ∈ N, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} ∪
      {Y | ∃ b : H₀ →L[ℂ] H₀,
        Y = HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) b}).centralizer =
      {X | ∃ d ∈ N.commutant, X = HilbertTensor.mapL d (ContinuousLinearMap.id ℂ H₀)} := by
  ext W
  refine ⟨fun hW ↦ ?_, ?_⟩
  · by_cases hH : Nontrivial H₀
    · obtain ⟨w₀, hw₀⟩ := exists_ne (0 : H₀)
      let y₀ : H₀ := (‖w₀‖⁻¹ : ℂ) • w₀
      have hy₀_inner : ⟪y₀, y₀⟫_ℂ = 1 := by
        have hnorm : ‖y₀‖ = 1 := by
          simp [y₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
        rw [inner_self_eq_norm_sq_to_K, hnorm]
        simp
      let d : K →L[ℂ] K := tensorSliceOp W y₀ y₀
      have hd_mem : d ∈ N.commutant := by
        have hA : W ∈ ({X : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀ |
            ∃ a ∈ N, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)}).centralizer :=
          fun X hX ↦ hW X (Or.inl hX)
        rw [centralizer_scalarGenSet N] at hA
        exact hA y₀ y₀
      refine ⟨d, hd_mem, ?_⟩
      rw [← sub_eq_zero, HilbertTensor.eq_zero_iff_forall_rightSlice_eq_zero]
      intro z y
      have hb := hW (HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) (rankOneCLM y y₀))
        (Or.inr ⟨rankOneCLM y y₀, rfl⟩)
      have hslice_l : HilbertTensor.rightSlice z y₀
          (HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) (rankOneCLM y y₀) * W) =
          ⟪z, y⟫_ℂ • d := by
        have h1 := HilbertTensor.rightSlice_mapL_comp_comp_mapL z y₀
          (ContinuousLinearMap.id ℂ K) (ContinuousLinearMap.id ℂ K)
          (rankOneCLM y y₀) (ContinuousLinearMap.id ℂ H₀) W
        simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
          ContinuousLinearMap.id_apply, adjoint_rankOneCLM, rankOneCLM_apply,
          HilbertTensor.rightSlice_smul_left, RCLike.star_def, inner_conj_symm] at h1
        simpa [ContinuousLinearMap.mul_def, d, tensorSliceOp_eq_rightSlice] using h1
      have hslice_r : HilbertTensor.rightSlice z y₀
          (W * HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) (rankOneCLM y y₀)) =
          HilbertTensor.rightSlice z y W := by
        have h2 := HilbertTensor.rightSlice_mapL_comp_comp_mapL z y₀
          (ContinuousLinearMap.id ℂ K) (ContinuousLinearMap.id ℂ K)
          (ContinuousLinearMap.id ℂ H₀) (rankOneCLM y y₀) W
        simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
          ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, rankOneCLM_apply,
          hy₀_inner, one_smul] at h2
        simpa [ContinuousLinearMap.mul_def] using h2
      have hWy : HilbertTensor.rightSlice z y W = ⟪z, y⟫_ℂ • d := by
        rw [← hslice_r, ← hb, hslice_l]
      rw [sub_eq_add_neg, ← neg_one_smul ℂ, HilbertTensor.rightSlice_add,
        HilbertTensor.rightSlice_smul, hWy, HilbertTensor.rightSlice_mapL]
      simp
    · rw [not_nontrivial_iff_subsingleton] at hH
      have hid0 : ContinuousLinearMap.id ℂ (HilbertTensor ℂ K H₀) = 0 :=
        HilbertTensor.hom_ext fun x y ↦ by rw [Subsingleton.elim y 0]; simp
      have hW0 : W = 0 := by
        have h1 : W = W.comp (ContinuousLinearMap.id ℂ (HilbertTensor ℂ K H₀)) := by simp
        rw [h1, hid0, ContinuousLinearMap.comp_zero]
      exact ⟨0, zero_mem _, by rw [hW0, HilbertTensor.mapL_zero_left]⟩
  · rintro ⟨d, hd, rfl⟩ T (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)
    · rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
        mem_commutant_iff.mp hd a ha]
    · rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul]
      simp [ContinuousLinearMap.mul_def]

/-- Exact carrier characterization of `spatialTensorScalarVNA M H₀`: the amplified algebra
$M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0}$ consists precisely of the operators
$a \mathbin{\widehat{\otimes}} I_{\mathcal{H}_0}$ with $a \in M$ (so the $*$-homomorphism image is
already weak-operator closed). -/
@[simp, grind =] theorem mem_spatialTensorScalarVNA_iff {M : VonNeumannAlgebra K}
    {T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀} :
    T ∈ spatialTensorScalarVNA M H₀ ↔
      ∃ a ∈ M, T = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀) := by
  have hcent : ({X : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀ |
      ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)}).centralizer.centralizer =
      {X | ∃ a ∈ M, X = HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)} := by
    have hM := centralizer_topGenSet (H₀ := H₀) M.commutant
    rw [commutant_commutant] at hM
    rw [← hM, Set.centralizer_centralizer_centralizer]
  rw [← SetLike.mem_coe, spatialTensorScalarVNA_def,
    coe_adjoin_of_star_subset (star_scalarGenSet_subset M), hcent]
  rfl

/-- **Spatial tensor commutant theorem (amplified-to-top)**:
$(M \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0))' =
M' \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0}$. -/
@[simp, grind =] theorem commutant_spatialTensorTopVNA (M : VonNeumannAlgebra K) :
    (spatialTensorTopVNA M H₀).commutant = spatialTensorScalarVNA M.commutant H₀ := by
  ext T
  rw [mem_spatialTensorScalarVNA_iff, ← SetLike.mem_coe, spatialTensorTopVNA_def,
    coe_commutant_adjoin, Set.union_eq_left.mpr (star_topGenSet_subset M),
    centralizer_topGenSet]
  rfl

/-- **Spatial tensor commutant theorem (scalar-to-top)**:
$(M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0})' =
M' \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$. -/
@[simp, grind =] theorem commutant_spatialTensorScalarVNA (M : VonNeumannAlgebra K) :
    (spatialTensorScalarVNA M H₀).commutant = spatialTensorTopVNA M.commutant H₀ := by
  rw [← commutant_commutant (spatialTensorTopVNA M.commutant H₀),
    commutant_spatialTensorTopVNA, commutant_commutant]

/-- **Normal slice membership theorem for
$N \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$**:
an operator $T \in \mathcal{B}(\mathcal{K} \mathbin{\widehat{\otimes}} \mathcal{H}_0)$ belongs to
`spatialTensorTopVNA N H₀` if and only if all of its matrix-coefficient slices
`tensorSliceOp T y z` ($y, z \in \mathcal{H}_0$) belong to $N$. -/
theorem mem_spatialTensorTopVNA_iff {N : VonNeumannAlgebra K}
    {T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀} :
    T ∈ spatialTensorTopVNA N H₀ ↔ ∀ y z : H₀, tensorSliceOp T y z ∈ N := by
  have heq : spatialTensorTopVNA N H₀ = (spatialTensorScalarVNA N.commutant H₀).commutant := by
    rw [commutant_spatialTensorScalarVNA, commutant_commutant]
  rw [heq, ← SetLike.mem_coe, spatialTensorScalarVNA_def, coe_commutant_adjoin,
    Set.union_eq_left.mpr (star_scalarGenSet_subset N.commutant),
    centralizer_scalarGenSet, commutant_commutant]
  rfl

/-- Equivalent formulation of `mem_spatialTensorTopVNA_iff` via `HilbertTensor.rightSlice`. -/
theorem mem_spatialTensorTopVNA_iff_rightSlice {N : VonNeumannAlgebra K}
    {T : HilbertTensor ℂ K H₀ →L[ℂ] HilbertTensor ℂ K H₀} :
    T ∈ spatialTensorTopVNA N H₀ ↔ ∀ z y : H₀, HilbertTensor.rightSlice z y T ∈ N := by
  rw [mem_spatialTensorTopVNA_iff]
  simp only [tensorSliceOp_eq_rightSlice]
  exact ⟨fun h z y ↦ h y z, fun h y z ↦ h z y⟩

/-- Compatibility of `spatialTensorScalarVNA` with `VonNeumannAlgebra.adjoin`: amplifying a
generated von Neumann algebra `adjoin s` coincides with adjoining the amplified generators
$\{a \mathbin{\widehat{\otimes}} I_{\mathcal{H}_0} : a \in s\}$. -/
theorem spatialTensorScalarVNA_adjoin (s : Set (K →L[ℂ] K)) :
    spatialTensorScalarVNA (adjoin s) H₀ =
      adjoin ((fun a : K →L[ℂ] K ↦ HilbertTensor.mapL a (ContinuousLinearMap.id ℂ H₀)) '' s) := by
  apply le_antisymm
  · rw [← commutant_le_commutant_iff, commutant_spatialTensorScalarVNA]
    intro T hT
    rw [← SetLike.mem_coe, coe_commutant_adjoin] at hT
    rw [mem_spatialTensorTopVNA_iff]
    intro y z
    rw [← SetLike.mem_coe, coe_commutant_adjoin]
    rintro a (ha | ha)
    · exact (commute_mapL_id_iff_forall_tensorSliceOp a T).mp
        (hT _ (Or.inl ⟨a, ha, rfl⟩)) y z
    · obtain ⟨b, hb, rfl⟩ : ∃ b ∈ s, star b = a :=
        ⟨star a, by simpa using Set.mem_star.mp ha, star_star a⟩
      have hmem : HilbertTensor.mapL (star b) (ContinuousLinearMap.id ℂ H₀) ∈
          star ((fun x : K →L[ℂ] K ↦ HilbertTensor.mapL x (ContinuousLinearMap.id ℂ H₀)) '' s) := by
        rw [Set.mem_star, HilbertTensor.star_mapL, star_star, star_id_clm]
        exact ⟨b, hb, rfl⟩
      exact (commute_mapL_id_iff_forall_tensorSliceOp (star b) T).mp (hT _ (Or.inr hmem)) y z
  · rw [adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact mapL_id_mem_spatialTensorScalarVNA (subset_adjoin s ha)

end SpatialTensorCommutant

/-! ### 3. Discrete Group Spatial Tensor Commutants and Sharpness -/

section GroupSpatialTensor

variable {G H₀ : Type*} [Group G]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

variable (G) in
/-- **Group spatial tensor commutant formula**:
$(\mathscr{L}(G) \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0})' =
\mathscr{R}(G) \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$. -/
@[grind =] theorem commutant_spatialTensorScalarVNA_groupVonNeumannAlgebra :
    (spatialTensorScalarVNA (groupVonNeumannAlgebra G) H₀).commutant =
      spatialTensorTopVNA (rightGroupVonNeumannAlgebra G) H₀ := by
  rw [commutant_spatialTensorScalarVNA, commutant_groupVonNeumannAlgebra]

variable (G) in
/-- **Dual group spatial tensor commutant formula**:
$(\mathscr{R}(G) \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathcal{H}_0})' =
\mathscr{L}(G) \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$. -/
@[grind =] theorem commutant_spatialTensorScalarVNA_rightGroupVonNeumannAlgebra :
    (spatialTensorScalarVNA (rightGroupVonNeumannAlgebra G) H₀).commutant =
      spatialTensorTopVNA (groupVonNeumannAlgebra G) H₀ := by
  rw [commutant_spatialTensorScalarVNA, commutant_rightGroupVonNeumannAlgebra]

/-- Generator-level commutation characterization of membership in
$\mathscr{R}(G) \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$:
$T \in \mathscr{R}(G) \mathbin{\overline{\otimes}} \mathcal{B}(\mathcal{H}_0)$ if and only if $T$
commutes with $\lambda_g \mathbin{\widehat{\otimes}} I_{\mathcal{H}_0}$ for every $g \in G$. -/
theorem mem_spatialTensorTopVNA_rightGroupVonNeumannAlgebra_iff_commute_leftRegular
    {T : HilbertTensor ℂ (lp (fun _ : G ↦ ℂ) 2) H₀ →L[ℂ]
      HilbertTensor ℂ (lp (fun _ : G ↦ ℂ) 2) H₀} :
    T ∈ spatialTensorTopVNA (rightGroupVonNeumannAlgebra G) H₀ ↔
      ∀ g : G, Commute
        (HilbertTensor.mapL (leftRegularCLM G g) (ContinuousLinearMap.id ℂ H₀)) T := by
  rw [← commutant_spatialTensorScalarVNA_groupVonNeumannAlgebra, groupVonNeumannAlgebra_def,
    spatialTensorScalarVNA_adjoin, ← SetLike.mem_coe, coe_commutant_adjoin]
  refine ⟨fun h g ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [commute_iff_eq]
    exact h _ (Or.inl ⟨leftRegularCLM G g, ⟨g, rfl⟩, rfl⟩)
  · rcases hX with ⟨_, ⟨g, rfl⟩, rfl⟩ | hstar
    · exact (h g).eq
    · obtain ⟨_, ⟨g, rfl⟩, hEq⟩ := Set.mem_star.mp hstar
      have hst := congrArg star hEq
      rw [star_star, HilbertTensor.star_mapL, star_leftRegularCLM, star_id_clm] at hst
      rw [← hst]
      exact (h g⁻¹).eq

end GroupSpatialTensor

/-- Concrete strict-inclusion witness on `EuclideanSpace ℂ (Fin 2)`: for any nontrivial Hilbert
space $\mathcal{K}$ and concrete von Neumann algebra $M \subseteq \mathcal{B}(\mathcal{K})$,
$M \mathbin{\overline{\otimes}} \mathbb{C} I_{\mathbb{C}^2} <
M \mathbin{\overline{\otimes}} \mathcal{B}(\mathbb{C}^2)$ strictly. -/
theorem spatialTensorScalarVNA_lt_spatialTensorTopVNA_euclideanSpace_fin_two
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    (M : VonNeumannAlgebra K) :
    spatialTensorScalarVNA M (EuclideanSpace ℂ (Fin 2)) <
      spatialTensorTopVNA M (EuclideanSpace ℂ (Fin 2)) := by
  refine lt_of_le_of_ne (spatialTensorScalarVNA_le_spatialTensorTopVNA M) fun heq ↦ ?_
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOneCLM e₀ e₀
  have hmem : HilbertTensor.mapL (ContinuousLinearMap.id ℂ K) P₀ ∈
      spatialTensorTopVNA M (EuclideanSpace ℂ (Fin 2)) :=
    mapL_mem_spatialTensorTopVNA (one_mem M) P₀
  rw [← heq, mem_spatialTensorScalarVNA_iff] at hmem
  obtain ⟨a, _, haEq⟩ := hmem
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : K)
  have h0 := congrArg (fun S : K →L[ℂ] K ↦ S ξ)
    (congrArg (fun T ↦ tensorSliceOp T e₀ e₀) haEq)
  have h1 := congrArg (fun S : K →L[ℂ] K ↦ S ξ)
    (congrArg (fun T ↦ tensorSliceOp T e₁ e₁) haEq)
  simp only [tensorSliceOp_mapL, ContinuousLinearMap.id_apply, smul_apply,
    P₀, rankOneCLM_apply] at h0 h1
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he10 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  simp only [he00, one_smul] at h0
  simp only [he10, he11, zero_smul, inner_zero_right, one_smul] at h1
  exact hξ (h0.trans h1.symm)

end VonNeumannAlgebra
