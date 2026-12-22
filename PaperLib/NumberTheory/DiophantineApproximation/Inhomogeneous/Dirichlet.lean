module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Defs

/-!
# Dirichlet-Improvable, Inhomogeneously Singular, and Uniform Rotation Sets

This module defines $\psi$-Dirichlet pairs and matrix fibers, inhomogeneously $\kappa$-singular
and very singular matrix sets, and one-sided / two-sided $1$-dimensional uniform inhomogeneous
irrational rotation sets, together with their core monotonicity, inclusion, and membership APIs
under standard Lean axioms.

## Main declarations

- `DiophantineApproximation.psiDirichletPairs`, `DiophantineApproximation.psiDirichletMat`,
  `DiophantineApproximation.dirichletPowerRate`: $\psi$-Dirichlet affine pairs, matrix fibers,
  and power-law Dirichlet rates $\psi_\kappa(T) = T^{-\kappa}$.
- `DiophantineApproximation.inhomSingularMat`, `DiophantineApproximation.verySingularMat`,
  `DiophantineApproximation.verySingularMat_eq_iUnion_inhomSingularMat`,
  `DiophantineApproximation.verySingularMat_subset_inhomSingularMat_one`: inhomogeneously
  $\kappa$-singular and very singular matrices.
- `DiophantineApproximation.uniformInhomApproxSet`,
  `DiophantineApproximation.twoSidedUniformInhomApproxSet`,
  `DiophantineApproximation.uniformInhomApproxSet_subset_twoSided`,
  `DiophantineApproximation.uniformInhomApproxSet_anti`,
  `DiophantineApproximation.twoSidedUniformInhomApproxSet_anti`: one-sided and two-sided uniform
  inhomogeneous rotation approximation sets $\mathcal{U}_\tau[\alpha]$ and
  $\mathcal{U}_\tau^{\pm}[\alpha]$.

## References

* Bing Li, Bo Wang, *Ramírez's problems and fibers on well approximable set of systems of affine
  forms*, arXiv:2504.02583 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace DiophantineApproximation

/-- The set $D_{m,n}(\psi)$ of $\psi$-Dirichlet pairs $(A, \bm{\gamma})$. -/
def psiDirichletPairs (m n : ℕ) (ψ : ℕ → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  {p | p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
    ∀ᶠ T : ℕ in Filter.atTop, ∃ q : Fin n → ℤ,
      1 ≤ intVecSupNorm q ^ n ∧ intVecSupNorm q ^ n ≤ T ∧
        distIntVec (affineResidual p.1 p.2 q) ^ m < ψ T}

theorem psiDirichletPairs_def (m n : ℕ) (ψ : ℕ → ℝ) :
    psiDirichletPairs m n ψ =
      {p | p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
        ∀ᶠ T : ℕ in Filter.atTop, ∃ q : Fin n → ℤ,
          1 ≤ intVecSupNorm q ^ n ∧ intVecSupNorm q ^ n ≤ T ∧
            distIntVec (affineResidual p.1 p.2 q) ^ m < ψ T} := by rfl

@[simp, grind =]
theorem mem_psiDirichletPairs {m n : ℕ} {ψ : ℕ → ℝ}
    {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)} :
    p ∈ psiDirichletPairs m n ψ ↔
      p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
        ∀ᶠ T : ℕ in Filter.atTop, ∃ q : Fin n → ℤ,
          1 ≤ intVecSupNorm q ^ n ∧ intVecSupNorm q ^ n ≤ T ∧
            distIntVec (affineResidual p.1 p.2 q) ^ m < ψ T := by rfl

/-- Matrix fiber $D_{m,n}^{\bm{\gamma}}(\psi)$ of $\psi$-Dirichlet matrices. -/
def psiDirichletMat (m n : ℕ) (γ : Fin m → ℝ) (ψ : ℕ → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | (A, γ) ∈ psiDirichletPairs m n ψ}

theorem psiDirichletMat_def (m n : ℕ) (γ : Fin m → ℝ) (ψ : ℕ → ℝ) :
    psiDirichletMat m n γ ψ = {A | (A, γ) ∈ psiDirichletPairs m n ψ} := by rfl

@[simp, grind =]
theorem mem_psiDirichletMat {m n : ℕ} {γ : Fin m → ℝ} {ψ : ℕ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ psiDirichletMat m n γ ψ ↔ (A, γ) ∈ psiDirichletPairs m n ψ := by rfl

/-- Power-law Dirichlet rate $\psi_\kappa(T) = T^{-\kappa}$. -/
noncomputable def dirichletPowerRate (κ : ℝ) (T : ℕ) : ℝ := (T : ℝ) ^ (-κ)

@[simp, grind =]
theorem dirichletPowerRate_apply (κ : ℝ) (T : ℕ) : dirichletPowerRate κ T = (T : ℝ) ^ (-κ) := by
  rfl

/-- The set $\mathbf{Sing}_{m,n}^{\bm{\gamma}}(\kappa) =
\bigcap_{\varepsilon > 0} D_{m,n}^{\bm{\gamma}}(\varepsilon \psi_\kappa)$ of inhomogeneously
$\kappa$-singular matrices. -/
noncomputable def inhomSingularMat (m n : ℕ) (γ : Fin m → ℝ) (κ : ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  ⋂ (ε : ℝ) (_ : 0 < ε), psiDirichletMat m n γ (fun T ↦ ε * dirichletPowerRate κ T)

theorem inhomSingularMat_def (m n : ℕ) (γ : Fin m → ℝ) (κ : ℝ) :
    inhomSingularMat m n γ κ =
      ⋂ (ε : ℝ) (_ : 0 < ε), psiDirichletMat m n γ (fun T ↦ ε * dirichletPowerRate κ T) := by rfl

@[simp, grind =]
theorem mem_inhomSingularMat {m n : ℕ} {γ : Fin m → ℝ} {κ : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ inhomSingularMat m n γ κ ↔
      ∀ ε : ℝ, 0 < ε → A ∈ psiDirichletMat m n γ (fun T ↦ ε * dirichletPowerRate κ T) := by
  simp [inhomSingularMat]

theorem inhomSingularMat_subset_unitCubeMat (m n : ℕ) (γ : Fin m → ℝ) (κ : ℝ) :
    inhomSingularMat m n γ κ ⊆ unitCubeMat m n := fun _ hA ↦
  (mem_inhomSingularMat.mp hA 1 zero_lt_one).1

theorem inhomSingularMat_anti (m n : ℕ) (γ : Fin m → ℝ) :
    Antitone (inhomSingularMat m n γ) := fun κ₁ κ₂ hκ A hA ↦ by
  rw [mem_inhomSingularMat] at hA ⊢; intro ε hε
  obtain ⟨hA_cube, hγ_cube, hev⟩ := hA ε hε
  refine ⟨hA_cube, hγ_cube, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with T ⟨q, hq1, hqT, hdist⟩ hT1
  refine ⟨q, hq1, hqT, hdist.trans_le ?_⟩; simp only [dirichletPowerRate_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1) (neg_le_neg hκ)) hε.le

/-- The set $\mathbf{VSing}_{m,n}^{\bm{0}} = \bigcup_{\kappa > 1} D_{m,n}^{\bm{0}}(\psi_\kappa)$
of very singular matrices. -/
noncomputable def verySingularMat (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  ⋃ (κ : ℝ) (_ : 1 < κ), psiDirichletMat m n 0 (dirichletPowerRate κ)

theorem verySingularMat_def (m n : ℕ) :
    verySingularMat m n = ⋃ (κ : ℝ) (_ : 1 < κ), psiDirichletMat m n 0 (dirichletPowerRate κ) :=
  by rfl

/-- Equivalence $\mathbf{VSing}_{m,n}^{\bm{0}} =
\bigcup_{\kappa > 1} \mathbf{Sing}_{m,n}^{\bm{0}}(\kappa)$. -/
theorem verySingularMat_eq_iUnion_inhomSingularMat (m n : ℕ) :
    verySingularMat m n = ⋃ (κ : ℝ) (_ : 1 < κ), inhomSingularMat m n 0 κ := by
  ext A; simp only [verySingularMat, mem_iUnion, exists_prop, mem_inhomSingularMat]; constructor
  · rintro ⟨κ, hκ, hA_cube, h0_cube, hev⟩
    let κ' : ℝ := (1 + κ) / 2
    refine ⟨κ', by dsimp [κ']; linarith, fun ε hε ↦ ⟨hA_cube, h0_cube, ?_⟩⟩
    have htend : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (κ - κ')) atTop atTop :=
      (tendsto_rpow_atTop (by dsimp [κ']; linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hev, Filter.eventually_ge_atTop 1,
      htend.eventually_ge_atTop ε⁻¹] with T ⟨q, hq1, hqT, hdist⟩ hT1 hTε
    have hTR : 0 < (T : ℝ) := by exact_mod_cast hT1
    refine ⟨q, hq1, hqT, hdist.trans_le ?_⟩; simp only [dirichletPowerRate_apply]
    rw [show (T : ℝ) ^ (-κ) = (T : ℝ) ^ (-(κ - κ')) * (T : ℝ) ^ (-κ') by
      rw [← Real.rpow_add hTR]; ring_nf]
    gcongr; rw [Real.rpow_neg hTR.le]; exact inv_le_of_inv_le₀ hε hTε
  · rintro ⟨κ, hκ, hA⟩; exact ⟨κ, hκ, by simpa [one_mul] using hA 1 zero_lt_one⟩

theorem verySingularMat_subset_inhomSingularMat_one (m n : ℕ) :
    verySingularMat m n ⊆ inhomSingularMat m n 0 1 := by
  rw [verySingularMat_eq_iUnion_inhomSingularMat]
  exact iUnion₂_subset fun κ hκ ↦ inhomSingularMat_anti m n 0 hκ.le


/-- One-sided uniform inhomogeneous rotation approximation set
$\mathcal{U}_\tau[\alpha] \subseteq [0, 1)$. -/
def uniformInhomApproxSet (α τ : ℝ) : Set ℝ :=
  {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℕ,
    1 ≤ q ∧ q ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ)}

theorem uniformInhomApproxSet_def (α τ : ℝ) :
    uniformInhomApproxSet α τ =
      {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℕ,
        1 ≤ q ∧ q ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ)} := by rfl

@[simp, grind =]
theorem mem_uniformInhomApproxSet {α τ γ : ℝ} :
    γ ∈ uniformInhomApproxSet α τ ↔
      γ ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℕ,
        1 ≤ q ∧ q ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ) := by rfl

/-- Two-sided uniform inhomogeneous rotation approximation set
$\mathcal{U}_\tau^{\pm}[\alpha] \subseteq [0, 1)$. -/
def twoSidedUniformInhomApproxSet (α τ : ℝ) : Set ℝ :=
  {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℤ,
    1 ≤ q.natAbs ∧ q.natAbs ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ)}

theorem twoSidedUniformInhomApproxSet_def (α τ : ℝ) :
    twoSidedUniformInhomApproxSet α τ =
      {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℤ,
        1 ≤ q.natAbs ∧ q.natAbs ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ)} := by rfl

@[simp, grind =]
theorem mem_twoSidedUniformInhomApproxSet {α τ γ : ℝ} :
    γ ∈ twoSidedUniformInhomApproxSet α τ ↔
      γ ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ᶠ Q : ℕ in Filter.atTop, ∃ q : ℤ,
        1 ≤ q.natAbs ∧ q.natAbs ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ) := by rfl

/-- Inclusion $\mathcal{U}_\tau[\alpha] \subseteq \mathcal{U}_\tau^{\pm}[\alpha]$. -/
theorem uniformInhomApproxSet_subset_twoSided (α τ : ℝ) :
    uniformInhomApproxSet α τ ⊆ twoSidedUniformInhomApproxSet α τ := fun _ ⟨hγ, hev⟩ ↦
  ⟨hγ, hev.mono fun _ ⟨q, hq1, hqQ, hd⟩ ↦ ⟨(q : ℤ), by simpa using hq1, by simpa using hqQ,
    by simpa using hd⟩⟩

/-- Antitonicity of $\tau \mapsto \mathcal{U}_\tau[\alpha]$. -/
theorem uniformInhomApproxSet_anti (α : ℝ) : Antitone (uniformInhomApproxSet α) :=
  fun _ _ hτ _ ⟨hγ, hev⟩ ↦ ⟨hγ, by
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with Q ⟨q, hq1, hqQ, hd⟩ hQ1
    exact ⟨q, hq1, hqQ, hd.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ1) (neg_le_neg hτ))⟩⟩

/-- Antitonicity of $\tau \mapsto \mathcal{U}_\tau^{\pm}[\alpha]$. -/
theorem twoSidedUniformInhomApproxSet_anti (α : ℝ) : Antitone (twoSidedUniformInhomApproxSet α) :=
  fun _ _ hτ _ ⟨hγ, hev⟩ ↦ ⟨hγ, by
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with Q ⟨q, hq1, hqQ, hd⟩ hQ1
    exact ⟨q, hq1, hqQ, hd.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ1) (neg_le_neg hτ))⟩⟩


end DiophantineApproximation
