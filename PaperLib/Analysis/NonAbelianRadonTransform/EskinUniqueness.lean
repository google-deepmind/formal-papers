module

public import PaperLib.Analysis.NonAbelianRadonTransform.GaugeEquivalence

import PaperLib.Meta.Megatheorem

/-!
# Eskin's Non-Abelian Radon Uniqueness Theorem and Matrix-Attenuated X-Ray Injectivity

Establishes Eskin's planar non-Abelian Radon uniqueness theorem as a canonical missing-pillar
megatheorem across all matrix ranks $n \in \mathbb{N}$, together with its unconditional
`@[megatheorem_corollary]` consequences: scattering characterization of planar gauge equivalence,
global pointwise uniqueness for pure-Higgs matrix potentials, and injectivity of the planar
matrix-attenuated X-ray transform via $(n + 1) \times (n + 1)$ block upper-triangular reduction.

## Main declarations

- `MeasureTheory.eskin_planar_nonAbelianRadonTransform_gaugeUnique`
- `MeasureTheory.planarNonAbelianRadonTransform_eq_iff_isPlanarGaugeEquivalent`,
  `MeasureTheory.planarNonAbelianRadonTransform_sphere_eq_iff_isPlanarGaugeEquivalent`
- `MeasureTheory.eq_of_planarNonAbelianRadonTransform_zero_zero_eq`,
  `MeasureTheory.planarNonAbelianRadonTransform_zero_zero_eq_iff`
- `MeasureTheory.eq_of_planarMatrixAttenuatedRayIntegral_eq`,
  `MeasureTheory.eq_zero_of_planarMatrixAttenuatedRayIntegral_eq_zero`,
  `MeasureTheory.eq_zero_of_planarMatrixAttenuatedRayIntegral_euclidean_eq_zero`

## References

* Naeem M. Desai, William R. B. Lionheart, Morten Sales, Markus Strobl, Søren Schmidt,
  *Polarimetric Neutron Tomography of Magnetic Fields: Uniqueness of Solution and
  Reconstruction*, arXiv:1903.10884 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Block Upper-Triangular and Ray-Support Helpers (under standard Lean axioms) -/

section PrivateHelpers

private lemma contDiff_blockUpperTriangularMatrix {n : ℕ}
    {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ}
    (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ blockUpperTriangularMatrix (M x) (v x) 0) := by
  let blockLM : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) →ₗ[ℝ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    { toFun := fun q ↦ blockUpperTriangularMatrix q.1 q.2 0
      map_add' := fun _ _ ↦ by ext i j; cases i using Fin.lastCases <;>
        cases j using Fin.lastCases <;> simp
      map_smul' := fun _ _ ↦ by ext i j; cases i using Fin.lastCases <;>
        cases j using Fin.lastCases <;> simp }
  exact blockLM.toContinuousLinearMap.contDiff.comp (hM.prodMk hv)

private lemma hasCompactSupport_blockUpperTriangularMatrix {n : ℕ}
    {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ}
    (hM : HasCompactSupport M) (hv : HasCompactSupport v) :
    HasCompactSupport (fun x ↦ blockUpperTriangularMatrix (M x) (v x) 0) := by
  refine HasCompactSupport.of_support_subset_isCompact (hM.isCompact.union hv.isCompact) ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hmem
  rw [Set.mem_union, not_or] at hmem
  have hMx : M x = 0 := by_contra fun h ↦ hmem.1 (subset_tsupport M (Function.mem_support.mpr h))
  have hvx : v x = 0 := by_contra fun h ↦ hmem.2 (subset_tsupport v (Function.mem_support.mpr h))
  exact hx (by simp [hMx, hvx])

private lemma planarConnectionHiggsPotential_blockUpper {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ) :
    planarConnectionHiggsPotential
        (fun x ↦ blockUpperTriangularMatrix (A₁ x) 0 0)
        (fun x ↦ blockUpperTriangularMatrix (A₂ x) 0 0)
        (fun x ↦ blockUpperTriangularMatrix (A₀ x) (f x) 0) =
      blockUpperPotential (planarConnectionHiggsPotential A₁ A₂ A₀) f := by
  ext p i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [planarConnectionHiggsPotential_apply, blockUpperPotential_apply]

private lemma exists_planarPotential_and_pair_ray_support {n : ℕ}
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ}
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂) (hcA₀ : HasCompactSupport A₀)
    (hcf₁ : HasCompactSupport f₁) (hcf₂ : HasCompactSupport f₂) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ x ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∀ τ : ℝ, ‖x‖ + R ≤ |τ| →
        planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • ξ, ξ) = 0 ∧
          f₁ (x + τ • ξ) = 0 ∧ f₂ (x + τ • ξ) = 0) := by
  obtain ⟨R₁, hR₁_nn, hR₁⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hcA₁
  obtain ⟨R₂, _, hR₂⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hcA₂
  obtain ⟨R₀, _, hR₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hcA₀
  obtain ⟨Rf₁, _, hRf₁⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hcf₁
  obtain ⟨Rf₂, _, hRf₂⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hcf₂
  refine ⟨max (max R₁ R₂) (max R₀ (max Rf₁ Rf₂)),
    hR₁_nn.trans ((le_max_left _ _).trans (le_max_left _ _)), fun x ξ hξ τ hτ ↦ ?_⟩
  have htri : ‖τ • ξ‖ ≤ ‖x + τ • ξ‖ + ‖x‖ := by
    simpa [norm_neg] using norm_add_le (x + τ • ξ) (-x)
  rw [norm_smul, Real.norm_eq_abs, hξ, mul_one] at htri
  have hy : max (max R₁ R₂) (max R₀ (max Rf₁ Rf₂)) ≤ ‖x + τ • ξ‖ := by linarith
  refine ⟨by simp [planarConnectionHiggsPotential_apply,
    hR₁ _ (((le_max_left _ _).trans (le_max_left _ _)).trans hy),
    hR₂ _ (((le_max_right _ _).trans (le_max_left _ _)).trans hy),
    hR₀ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hy)],
    hRf₁ _ (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy),
    hRf₂ _ (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy)⟩

private lemma norm_ge_of_neg_smul_add_smul {R x₂ : ℝ} :
    R ≤ ‖(-R) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
      x₂ • EuclideanSpace.single 1 1‖ := by
  let p : EuclideanSpace ℝ (Fin 2) :=
    (-R) • EuclideanSpace.single 0 1 + x₂ • EuclideanSpace.single 1 1
  have hp0 : p 0 = -R := by simp [p]
  have hp1 : p 1 = x₂ := by simp [p]
  have hsq : R ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change R ^ 2 ≤ ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2
    rw [hp0, hp1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg x₂]
  nlinarith [norm_nonneg p]

end PrivateHelpers

/-! ### 2. Eskin's Planar Non-Abelian Radon Uniqueness Megatheorem -/

section EskinMegatheorem

/-- **Eskin's Planar Non-Abelian Radon Transform Uniqueness Theorem** (Gregory Eskin,
*On non-abelian Radon transform*, Russ. J. Math. Phys. 11(4):391–408 (2004), Theorem 2.1):
for every matrix rank $n \in \mathbb{N}$, if two triples $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$
of smooth ($C^\infty$), compactly supported real $n \times n$ matrix fields on $\mathbb{R}^2$ have
identical planar non-Abelian Radon transforms
$S(A_1, A_2, A_0)(x, \xi) = S(B_1, B_2, B_0)(x, \xi)$ along all points $x \in \mathbb{R}^2$ and
unit directions $\xi \in \mathbb{S}^1$ ($\|\xi\| = 1$), then $(A_1, A_2, A_0)$ and
$(B_1, B_2, B_0)$ are planar gauge equivalent (`IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀`).

In Eskin's proof, complexifying the direction $\xi(\theta) = (\cos\theta, \sin\theta) \in
\mathbb{S}^1$ to a spectral parameter $\zeta \in \mathbb{C} \setminus \{0\}$ yields meromorphic
matrix integrating factors $U_\pm(x, \zeta)$ via Cauchy–Pompeiu inversion of a Beltrami-type
$\partial_x$-system on $\{|\zeta| < 1\}$ and $\{|\zeta| > 1\}$, and parametric Gohberg–Krein /
Birkhoff factorization eliminates the finite pole divisors so that the ray-matrix quotient
$\Sigma_B(x, \xi)\,\Sigma_A(x, \xi)^{-1}$ extends holomorphically to $\mathbb{P}^1$, collapses by
Liouville's theorem to a $\xi$-independent smooth compactly trivialized gauge field
$g \in C^\infty(\mathbb{R}^2; \mathrm{GL}_n(\mathbb{R}))$, and satisfies the intertwining gauge
equations $B_j = g A_j g^{-1} + (\partial_j g) g^{-1}$ ($j = 1, 2$) and $B_0 = g A_0 g^{-1}$. -/
megatheorem eskin_planar_nonAbelianRadonTransform_gaugeUnique {n : ℕ}
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀)
    (hcB₁ : HasCompactSupport B₁) (hcB₂ : HasCompactSupport B₂)
    (hcB₀ : HasCompactSupport B₀)
    (hS : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
        planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀

end EskinMegatheorem

/-! ### 3. Scattering Characterization, Pure-Higgs Uniqueness, and Attenuated Injectivity -/

section Corollaries

/-- Full scattering-data characterization of planar gauge equivalence across all ranks
$n \in \mathbb{N}$: two smooth compactly supported planar triples have equal non-Abelian Radon
transforms on $\mathbb{R}^2 \times \mathbb{S}^1$ if and only if they are planar gauge
equivalent. -/
@[megatheorem_corollary]
theorem planarNonAbelianRadonTransform_eq_iff_isPlanarGaugeEquivalent {n : ℕ}
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀)
    (hcB₁ : HasCompactSupport B₁) (hcB₂ : HasCompactSupport B₂)
    (hcB₀ : HasCompactSupport B₀) :
    (∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
        planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
          planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ) ↔
      IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ :=
  ⟨eskin_planar_nonAbelianRadonTransform_gaugeUnique
      hA₁ hA₂ hA₀ hB₁ hB₂ hB₀ hcA₁ hcA₂ hcA₀ hcB₁ hcB₂ hcB₀,
    fun h x _ hξ ↦ (h.planarNonAbelianRadonTransform_eq
      hA₁.continuous hA₂.continuous hA₀.continuous hcA₁ hcA₂ hcA₀ x hξ).symm⟩

/-- Unit-sphere subtype formulation of
`planarNonAbelianRadonTransform_eq_iff_isPlanarGaugeEquivalent` for
$\xi \in \mathbb{S}^1 = \mathrm{Metric.sphere}\,(0 : \mathbb{R}^2)\,1$. -/
@[megatheorem_corollary]
theorem planarNonAbelianRadonTransform_sphere_eq_iff_isPlanarGaugeEquivalent {n : ℕ}
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀)
    (hcB₁ : HasCompactSupport B₁) (hcB₂ : HasCompactSupport B₂)
    (hcB₀ : HasCompactSupport B₀) :
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
          planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ) ↔
      IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ := by
  rw [← planarNonAbelianRadonTransform_eq_iff_isPlanarGaugeEquivalent
    hA₁ hA₂ hA₀ hB₁ hB₂ hB₀ hcA₁ hcA₂ hcA₀ hcB₁ hcB₂ hcB₀]
  exact ⟨fun h x ξ hξ ↦ h x ⟨ξ, mem_sphere_zero_iff_norm.mpr hξ⟩,
    fun h x ξ ↦ h x ξ.val (mem_sphere_zero_iff_norm.mp ξ.property)⟩

/-- **Global uniqueness for pure-Higgs matrix potentials**: if two smooth compactly supported
pure-Higgs potentials $A_0, B_0 \in C_c^\infty(\mathbb{R}^2; M_n(\mathbb{R}))$ have identical
planar non-Abelian Radon transforms $S(0, 0, A_0)(x, \xi) = S(0, 0, B_0)(x, \xi)$ for all
$x \in \mathbb{R}^2$ and $\|\xi\| = 1$, then $A_0 = B_0$. -/
@[megatheorem_corollary]
theorem eq_of_planarNonAbelianRadonTransform_zero_zero_eq {n : ℕ}
    {A₀ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀) (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hcA₀ : HasCompactSupport A₀) (hcB₀ : HasCompactSupport B₀)
    (hS : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform 0 0 A₀ x ξ =
        planarNonAbelianRadonTransform 0 0 B₀ x ξ) :
    A₀ = B₀ :=
  isPlanarGaugeEquivalent_zero_zero_iff.mp <|
    eskin_planar_nonAbelianRadonTransform_gaugeUnique contDiff_const contDiff_const hA₀
      contDiff_const contDiff_const hB₀ HasCompactSupport.zero HasCompactSupport.zero hcA₀
      HasCompactSupport.zero HasCompactSupport.zero hcB₀ hS

/-- Necessary-and-sufficient scattering characterization for smooth compactly supported pure-Higgs
potentials: $S(0, 0, A_0) = S(0, 0, B_0)$ on $\mathbb{R}^2 \times \mathbb{S}^1$ if and only if
$A_0 = B_0$. -/
@[megatheorem_corollary]
theorem planarNonAbelianRadonTransform_zero_zero_eq_iff {n : ℕ}
    {A₀ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀) (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hcA₀ : HasCompactSupport A₀) (hcB₀ : HasCompactSupport B₀) :
    (∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
        planarNonAbelianRadonTransform 0 0 A₀ x ξ =
          planarNonAbelianRadonTransform 0 0 B₀ x ξ) ↔
      A₀ = B₀ :=
  ⟨eq_of_planarNonAbelianRadonTransform_zero_zero_eq hA₀ hB₀ hcA₀ hcB₀, fun h _ _ _ ↦ h ▸ rfl⟩

/-- **Injectivity of the planar matrix-attenuated X-ray transform**: for any smooth compactly
supported background triple $(A_1, A_2, A_0) \in C_c^\infty(\mathbb{R}^2; M_n(\mathbb{R}))^3$, if
two smooth compactly supported vector sources $f_1, f_2 \in C_c^\infty(\mathbb{R}^2; \mathbb{R}^n)$
satisfy $I_A(f_1)(x, \xi) = I_A(f_2)(x, \xi)$ for all $x \in \mathbb{R}^2$ and $\|\xi\| = 1$, then
$f_1 = f_2$. -/
@[megatheorem_corollary]
theorem eq_of_planarMatrixAttenuatedRayIntegral_eq {n : ℕ}
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀)
    (hcf₁ : HasCompactSupport f₁) (hcf₂ : HasCompactSupport f₂)
    (hI : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarMatrixAttenuatedRayIntegral A₁ A₂ A₀ f₁ x ξ =
        planarMatrixAttenuatedRayIntegral A₁ A₂ A₀ f₂ x ξ) :
    f₁ = f₂ := by
  set At₁ := fun x ↦ blockUpperTriangularMatrix (A₁ x) 0 0
  set At₂ := fun x ↦ blockUpperTriangularMatrix (A₂ x) 0 0
  set At₀ := fun (f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ) x ↦
    blockUpperTriangularMatrix (A₀ x) (f x) 0
  have hAt₁_cd : ContDiff ℝ (⊤ : ℕ∞) At₁ := contDiff_blockUpperTriangularMatrix hA₁ contDiff_const
  have hAt₂_cd : ContDiff ℝ (⊤ : ℕ∞) At₂ := contDiff_blockUpperTriangularMatrix hA₂ contDiff_const
  have hAt₀_cd : ∀ {f}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (At₀ f) :=
    fun hf ↦ contDiff_blockUpperTriangularMatrix hA₀ hf
  have hAt₁_supp : HasCompactSupport At₁ :=
    hasCompactSupport_blockUpperTriangularMatrix hcA₁ HasCompactSupport.zero
  have hAt₂_supp : HasCompactSupport At₂ :=
    hasCompactSupport_blockUpperTriangularMatrix hcA₂ HasCompactSupport.zero
  have hAt₀_supp : ∀ {f}, HasCompactSupport f → HasCompactSupport (At₀ f) :=
    fun hf ↦ hasCompactSupport_blockUpperTriangularMatrix hcA₀ hf
  obtain ⟨R₀, hR₀_nn, hsupp₀⟩ :=
    exists_planarPotential_and_pair_ray_support hcA₁ hcA₂ hcA₀ hcf₁ hcf₂
  have hA_ray : ∀ x ξ, Continuous fun τ : ℝ ↦
      planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • ξ, ξ) := fun x ξ ↦ by
    simp only [planarConnectionHiggsPotential_apply]
    have c1 := hA₁.continuous; have c2 := hA₂.continuous; have c0 := hA₀.continuous; fun_prop
  have hf₁_ray : ∀ x ξ, Continuous fun τ : ℝ ↦ f₁ (x + τ • ξ) :=
    fun x ξ ↦ hf₁.continuous.comp (by fun_prop)
  have hf₂_ray : ∀ x ξ, Continuous fun τ : ℝ ↦ f₂ (x + τ • ξ) :=
    fun x ξ ↦ hf₂.continuous.comp (by fun_prop)
  have hS_eq : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform At₁ At₂ (At₀ f₁) x ξ =
        planarNonAbelianRadonTransform At₁ At₂ (At₀ f₂) x ξ := by
    intro x ξ hξ
    rw [planarNonAbelianRadonTransform_apply, planarNonAbelianRadonTransform_apply,
      planarConnectionHiggsPotential_blockUpper, planarConnectionHiggsPotential_blockUpper,
      nonAbelianRadonTransform_blockUpperPotential (hA_ray x ξ) (hf₁_ray x ξ)
        (add_nonneg (norm_nonneg x) hR₀_nn) (fun τ hτ ↦ (hsupp₀ x ξ hξ τ hτ).1)
        (fun τ hτ ↦ (hsupp₀ x ξ hξ τ hτ).2.1),
      nonAbelianRadonTransform_blockUpperPotential (hA_ray x ξ) (hf₂_ray x ξ)
        (add_nonneg (norm_nonneg x) hR₀_nn) (fun τ hτ ↦ (hsupp₀ x ξ hξ τ hτ).1)
        (fun τ hτ ↦ (hsupp₀ x ξ hξ τ hτ).2.2)]
    simp only [← planarNonAbelianRadonTransform_apply, ← planarMatrixAttenuatedRayIntegral_apply,
      hI x ξ hξ]
  obtain ⟨gt, hgt⟩ := eskin_planar_nonAbelianRadonTransform_gaugeUnique
    hAt₁_cd hAt₂_cd (hAt₀_cd hf₁) hAt₁_cd hAt₂_cd (hAt₀_cd hf₂)
    hAt₁_supp hAt₂_supp (hAt₀_supp hcf₁) hAt₁_supp hAt₂_supp (hAt₀_supp hcf₂) hS_eq
  set φ : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ := fun x i ↦ gt x (Fin.castSucc i) (Fin.last n)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgt_blk : ∀ x : EuclideanSpace ℝ (Fin 2), gt x = blockUpperTriangularMatrix 1 (φ x) 1 := by
    intro x
    have hA_supp : ∀ τ : ℝ, ‖x‖ + R₀ ≤ |τ| →
        planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • e₀, e₀) = 0 :=
      fun τ hτ ↦ (hsupp₀ x e₀ he₀ τ hτ).1
    have hU : IsUnit (planarRayFundamentalMatrix A₁ A₂ A₀ x e₀) := by
      simpa [planarRayFundamentalMatrix_apply] using
        isUnit_rayFundamentalMatrix_shift_of_ray_support (hA_ray x e₀) hA_supp 0
    have hF_eq : ∀ {f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ},
        Continuous (fun τ : ℝ ↦ f (x + τ • e₀)) →
        (∀ τ : ℝ, ‖x‖ + R₀ ≤ |τ| → f (x + τ • e₀) = 0) →
        ∃ v, planarRayFundamentalMatrix At₁ At₂ (At₀ f) x e₀ =
          blockUpperTriangularMatrix (planarRayFundamentalMatrix A₁ A₂ A₀ x e₀) v 1 := by
      intro f hf_c hf_s
      have h := rayFundamentalMatrix_blockUpperPotential_shift (hA_ray x e₀) hf_c hA_supp hf_s 0
      simp only [zero_smul, add_zero, ← planarRayFundamentalMatrix_apply] at h
      rw [show blockUpperPotential (planarConnectionHiggsPotential A₁ A₂ A₀) f =
          planarConnectionHiggsPotential At₁ At₂ (At₀ f) from
        (planarConnectionHiggsPotential_blockUpper A₁ A₂ A₀ f).symm] at h
      exact ⟨_, by simpa [planarRayFundamentalMatrix_apply] using h⟩
    obtain ⟨v₁, hF1⟩ := hF_eq (hf₁_ray x e₀) (fun τ hτ ↦ (hsupp₀ x e₀ he₀ τ hτ).2.1)
    obtain ⟨v₂, hF2⟩ := hF_eq (hf₂_ray x e₀) (fun τ hτ ↦ (hsupp₀ x e₀ he₀ τ hτ).2.2)
    have hmul := hgt.eq_planarRayFundamentalMatrix_mul_inv
      hAt₁_cd.continuous hAt₂_cd.continuous (hAt₀_cd hf₁).continuous
      hAt₁_supp hAt₂_supp (hAt₀_supp hcf₁) x he₀
    rw [hF2, hF1, blockUpperTriangularMatrix_inv_one hU, blockUpperTriangularMatrix_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), mul_one] at hmul
    ext i j
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases <;> simp [hmul]
    | cast i' => cases j using Fin.lastCases with
      | last => simp [φ]
      | cast j' => simp [hmul]
  obtain ⟨R, -, hR⟩ := hgt.exists_radius
  have hφ_R : ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → φ x = 0 := fun x hx ↦ by
    ext i
    change gt x (Fin.castSucc i) (Fin.last n) = 0
    rw [hR x hx, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
  let projCol : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] (Fin n → ℝ) :=
    ({ toFun := fun M i ↦ M (Fin.castSucc i) (Fin.last n)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap
  have hφ_zero : ∀ x : EuclideanSpace ℝ (Fin 2), φ x = 0 := fun x ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀ + x 1 • e₁
    have hγ_d : ∀ t : ℝ, HasDerivAt γ e₀ t := fun t ↦
      (((hasDerivAt_id t).smul_const e₀).add_const (x 1 • e₁)).congr_deriv (one_smul ℝ e₀)
    have hode : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (γ s)) (A₁ (γ t) *ᵥ φ (γ t)) t := fun t ↦ by
      have hgt_d : HasDerivAt (fun s : ℝ ↦ gt (γ s)) (fderiv ℝ gt (γ t) e₀) t :=
        (hgt.contDiff.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
      refine (projCol.hasFDerivAt.comp_hasDerivAt t hgt_d).congr_deriv ?_
      have hfd_eq : fderiv ℝ gt (γ t) e₀ = At₁ (γ t) * gt (γ t) - gt (γ t) * At₁ (γ t) :=
        eq_sub_iff_add_eq'.mpr (hgt.mul_eq_one (γ t)).symm
      change projCol (fderiv ℝ gt (γ t) e₀) = A₁ (γ t) *ᵥ φ (γ t)
      dsimp only [At₁] at hfd_eq
      rw [hfd_eq, map_sub, hgt_blk (γ t), blockUpperTriangularMatrix_mul,
        blockUpperTriangularMatrix_mul]
      ext i
      change (blockUpperTriangularMatrix (A₁ (γ t) * 1) _ _) (Fin.castSucc i) (Fin.last n) -
          (blockUpperTriangularMatrix (1 * A₁ (γ t)) _ _) (Fin.castSucc i) (Fin.last n) =
        (A₁ (γ t) *ᵥ φ (γ t)) i
      simp
    have h0_d : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : Fin n → ℝ)) (A₁ (γ t) *ᵥ 0) t := fun t ↦ by
      simpa using hasDerivAt_const t (0 : Fin n → ℝ)
    have hcurve := congrFun (eq_of_matrix_mulVec_ode_ivp (hA₁.continuous.comp (by fun_prop))
      hode h0_d (r := -R) (hφ_R (γ (-R)) norm_ge_of_neg_smul_add_smul)) (x 0)
    have hpt : γ (x 0) = x := by ext i; fin_cases i <;> simp [γ, e₀, e₁]
    rwa [hpt] at hcurve
  have hgt_one : ∀ x : EuclideanSpace ℝ (Fin 2), gt x = 1 := fun x ↦ by
    rw [hgt_blk x, hφ_zero x, blockUpperTriangularMatrix_one_zero_one]
  ext x i
  have hm := hgt.mul_eq_zero x
  rw [hgt_one x, mul_one, one_mul] at hm
  simpa [At₀] using (congrFun (congrFun hm (Fin.castSucc i)) (Fin.last n)).symm

/-- Kernel specialization of `eq_of_planarMatrixAttenuatedRayIntegral_eq`: if a smooth compactly
supported vector source $f \in C_c^\infty(\mathbb{R}^2; \mathbb{R}^n)$ has vanishing
matrix-attenuated X-ray transform $I_A(f)(x, \xi) = 0$ for all $x \in \mathbb{R}^2$ and
$\|\xi\| = 1$, then $f = 0$. -/
@[megatheorem_corollary]
theorem eq_zero_of_planarMatrixAttenuatedRayIntegral_eq_zero {n : ℕ}
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀) (hcf : HasCompactSupport f)
    (hI : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarMatrixAttenuatedRayIntegral A₁ A₂ A₀ f x ξ = 0) :
    f = 0 := by
  refine eq_of_planarMatrixAttenuatedRayIntegral_eq
    hA₁ hA₂ hA₀ hf contDiff_const hcA₁ hcA₂ hcA₀ hcf HasCompactSupport.zero ?_
  intro x ξ hξ
  rw [hI x ξ hξ, planarMatrixAttenuatedRayIntegral_apply, matrixAttenuatedRayIntegral_apply]
  simp

/-- `EuclideanSpace ℝ (Fin n)` source wrapper for
`eq_zero_of_planarMatrixAttenuatedRayIntegral_eq_zero`: if
$F \in C_c^\infty(\mathbb{R}^2; \mathbb{R}^n)$ has vanishing planar matrix-attenuated X-ray
transform on $\mathbb{R}^2 \times \mathbb{S}^1$, then $F = 0$. -/
@[megatheorem_corollary]
theorem eq_zero_of_planarMatrixAttenuatedRayIntegral_euclidean_eq_zero {n : ℕ}
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hcA₁ : HasCompactSupport A₁) (hcA₂ : HasCompactSupport A₂)
    (hcA₀ : HasCompactSupport A₀) (hcF : HasCompactSupport F)
    (hI : ∀ (x ξ : EuclideanSpace ℝ (Fin 2)), ‖ξ‖ = 1 →
      planarMatrixAttenuatedRayIntegral A₁ A₂ A₀ (fun y ↦ (F y).ofLp) x ξ = 0) :
    F = 0 := by
  let ofLpLM : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := WithLp.ofLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (F y).ofLp) :=
    ofLpLM.toContinuousLinearMap.contDiff.comp hF
  have hf_supp : HasCompactSupport (fun y ↦ (F y).ofLp) := hcF.comp_left rfl
  have hf0 := eq_zero_of_planarMatrixAttenuatedRayIntegral_eq_zero
    hA₁ hA₂ hA₀ hf_cd hcA₁ hcA₂ hcA₀ hf_supp hI
  ext x i
  exact congrFun (congrFun hf0 x) i

end Corollaries

end MeasureTheory
