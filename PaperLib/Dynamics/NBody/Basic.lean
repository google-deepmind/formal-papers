module

public import PaperLib.Dynamics.Hamiltonian.CentralConfiguration

/-!
# Unnormalized Central Configurations, Symmetries, and Normalization Bridge

Coordinate-free theory of unnormalized Newtonian central configurations for the $N$-body problem on
real normed and inner-product spaces, building directly on `Dynamics.IsCollisionFree`,
`Dynamics.massInner`, `Dynamics.massNormSq`, `Dynamics.massNorm`, `Dynamics.newtonianPotential`,
`Dynamics.newtonianGrad`, and `Dynamics.IsCentralConfiguration` from
`PaperLib.Dynamics.Hamiltonian.CentralConfiguration`.

## Main declarations

- `Dynamics.totalMass`, `Dynamics.barycenter`, `Dynamics.sum_smul_sub_barycenter`,
  `Dynamics.totalMass_smul_sub_barycenter`: total mass, barycenter, and moment identities.
- `Dynamics.IsCentralConfigWith`, `Dynamics.IsCentralConfig`,
  `Dynamics.IsCentralConfigWith.unique_lam`, `Dynamics.isCentralConfigWith_iff_mul_mass`,
  `Dynamics.isCentralConfigWith_iff_pairwise`: unnormalized central configurations and force /
  pairwise Albouy–Chenciner characterizations.
- `Dynamics.isCentralConfigWith_add_const_iff`, `Dynamics.isCentralConfig_add_const_iff`,
  `Dynamics.newtonianGrad_smul_ne_zero`, `Dynamics.isCentralConfigWith_smul_ne_zero_iff`,
  `Dynamics.isCentralConfigWith_smul_iff`, `Dynamics.isCentralConfig_smul_iff`,
  `Dynamics.isCentralConfigWith_comp_linearIsometry_iff`,
  `Dynamics.isCentralConfig_comp_linearIsometry_iff`,
  `Dynamics.isCentralConfigWith_comp_equiv_iff`, `Dynamics.isCentralConfig_comp_equiv_iff`,
  `Dynamics.isCentralConfigWith_smul_mass_iff`, `Dynamics.isCentralConfig_smul_mass_iff`:
  translation, nonzero dilation, linear isometry, permutation, and nonzero mass-scaling invariances.
- `Dynamics.massNormSq_eq_recenter_add`, `Dynamics.massNormSq_recenter_pos`,
  `Dynamics.massNorm_recenter_pos`, `Dynamics.IsCentralConfiguration.barycenter_eq_zero`,
  `Dynamics.IsCentralConfiguration.isCentralConfigWith`,
  `Dynamics.IsCentralConfigWith.isCentralConfiguration_recenter_normalize`,
  `Dynamics.isCentralConfiguration_recenter_normalize_iff`,
  `Dynamics.IsCentralConfigWith.lam_eq_div_massNormSq`, `Dynamics.IsCentralConfigWith.lam_pos`:
  parallel-axis identity, bidirectional bridge to normalized central configurations, and explicit
  multiplier formula / positivity.
- `Dynamics.isCentralConfigWith_pair_neg_self`, `Dynamics.isCollisionFree_triple_zero_one_four`,
  `Dynamics.not_isCentralConfig_triple_zero_one_four`, `Dynamics.exists_isCentralConfig_fin_two`,
  `Dynamics.exists_not_isCentralConfig_fin_three`: general non-vacuity and non-tautology witnesses.

## References

* Chunhua Deng, Shiqing Zhang, *Planar Symmetric Concave Central Configurations in Four-body
  Problem*, arXiv:1207.2372 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Total mass and barycenter -/

section TotalMass

variable {N : ℕ}

/-- Total mass $M = \sum_{j} m_j$ of an $N$-body mass vector $m : \mathrm{Fin}\, N \to \mathbb{R}$.
-/
def totalMass (m : Fin N → ℝ) : ℝ :=
  ∑ j, m j

lemma totalMass_def (m : Fin N → ℝ) : totalMass m = ∑ j, m j := by rfl

@[simp, grind =]
lemma totalMass_zero : totalMass (0 : Fin N → ℝ) = 0 := by simp [totalMass_def]

lemma totalMass_nonneg {m : Fin N → ℝ} (hm : ∀ j, 0 ≤ m j) : 0 ≤ totalMass m :=
  Finset.sum_nonneg fun j _ ↦ hm j

lemma totalMass_pos (hN : 0 < N) {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) : 0 < totalMass m :=
  Finset.sum_pos (fun j _ ↦ hm j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

lemma totalMass_ne_zero (hN : 0 < N) {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) : totalMass m ≠ 0 :=
  (totalMass_pos hN hm).ne'

@[simp, grind =]
lemma totalMass_smul (c : ℝ) (m : Fin N → ℝ) : totalMass (c • m) = c * totalMass m := by
  simp only [totalMass_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

@[simp, grind =]
lemma totalMass_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) :
    totalMass (m ∘ σ) = totalMass m := by
  simpa [totalMass_def, Function.comp_apply] using Equiv.sum_comp σ m

end TotalMass

section BarycenterMonoid

variable {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Barycenter (center of mass) $c(m, q) = M^{-1} \sum_j m_j q_j$ of an $N$-body configuration
$q : \mathrm{Fin}\, N \to E$ with mass vector $m : \mathrm{Fin}\, N \to \mathbb{R}$. -/
noncomputable def barycenter (m : Fin N → ℝ) (q : Fin N → E) : E :=
  (totalMass m)⁻¹ • ∑ j, m j • q j

lemma barycenter_def (m : Fin N → ℝ) (q : Fin N → E) :
    barycenter m q = (totalMass m)⁻¹ • ∑ j, m j • q j := by rfl

@[simp, grind =]
lemma barycenter_zero (m : Fin N → ℝ) : barycenter m (0 : Fin N → E) = 0 := by
  simp [barycenter_def]

@[simp, grind =]
lemma barycenter_zero_mass (q : Fin N → E) : barycenter 0 q = 0 := by
  simp [barycenter_def]

@[simp, grind =]
lemma barycenter_add (m : Fin N → ℝ) (q₁ q₂ : Fin N → E) :
    barycenter m (q₁ + q₂) = barycenter m q₁ + barycenter m q₂ := by
  simp only [barycenter_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma barycenter_const {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (c : E) :
    barycenter m (fun _ ↦ c) = c := by
  rw [barycenter_def, ← Finset.sum_smul, ← totalMass_def, inv_smul_smul₀ hm]

lemma barycenter_add_const {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) (c : E) :
    barycenter m (fun j ↦ q j + c) = barycenter m q + c := by
  have h : (fun j ↦ q j + c) = q + fun _ ↦ c := rfl
  rw [h, barycenter_add, barycenter_const hm]

@[simp, grind =]
lemma barycenter_smul (m : Fin N → ℝ) (r : ℝ) (q : Fin N → E) :
    barycenter m (r • q) = r • barycenter m q := by
  simp only [barycenter_def, Pi.smul_apply]
  have hsum : (∑ j, m j • r • q j) = r • ∑ j, m j • q j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, mul_comm]
  rw [hsum, smul_smul, smul_smul, mul_comm]

lemma barycenter_smul_mass {r : ℝ} (hr : r ≠ 0) (m : Fin N → ℝ) (q : Fin N → E) :
    barycenter (r • m) q = barycenter m q := by
  simp only [barycenter_def, totalMass_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev]
  have hsum : (∑ j, (r * m j) • q j) = r • ∑ j, m j • q j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_smul r (m j) (q j)
  rw [hsum, smul_smul, mul_assoc, inv_mul_cancel₀ hr, mul_one]

@[simp, grind =]
lemma barycenter_comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F] (L : F →ₗ[ℝ] E)
    (m : Fin N → ℝ) (q : Fin N → F) :
    barycenter m (L ∘ q) = L (barycenter m q) := by
  simp only [barycenter_def, Function.comp_apply, map_smul, map_sum]

@[simp, grind =]
lemma barycenter_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    barycenter (m ∘ σ) (q ∘ σ) = barycenter m q := by
  rw [barycenter_def, barycenter_def, totalMass_comp_equiv]
  congr 1
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun j ↦ m j • q j)

lemma barycenter_eq_zero_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q : Fin N → E} :
    barycenter m q = 0 ↔ ∑ j, m j • q j = 0 := by
  rw [barycenter_def, smul_eq_zero]
  exact or_iff_right (inv_ne_zero hm)

end BarycenterMonoid

section BarycenterGroup

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp, grind =]
lemma barycenter_neg (m : Fin N → ℝ) (q : Fin N → E) :
    barycenter m (-q) = -barycenter m q := by
  simpa using barycenter_smul m (-1 : ℝ) q

@[simp, grind =]
lemma barycenter_sub (m : Fin N → ℝ) (q₁ q₂ : Fin N → E) :
    barycenter m (q₁ - q₂) = barycenter m q₁ - barycenter m q₂ := by
  rw [sub_eq_add_neg, barycenter_add, barycenter_neg, sub_eq_add_neg]

lemma barycenter_sub_const {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) (c : E) :
    barycenter m (fun j ↦ q j - c) = barycenter m q - c := by
  simpa [sub_eq_add_neg] using barycenter_add_const hm q (-c)

lemma barycenter_sub_barycenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) :
    barycenter m (fun j ↦ q j - barycenter m q) = 0 := by
  rw [barycenter_sub_const hm, sub_self]

/-- The mass-weighted sum of displacements relative to the barycenter vanishes identically when
the total mass is nonzero. -/
theorem sum_smul_sub_barycenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) :
    ∑ j, m j • (q j - barycenter m q) = 0 :=
  (barycenter_eq_zero_iff hm).mp (barycenter_sub_barycenter hm q)

/-- Pairwise identity $M (q_k - c) = \sum_j m_j (q_k - q_j)$ relating the barycentric displacement
of body $k$ to its relative separations from all bodies. -/
theorem totalMass_smul_sub_barycenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E)
    (k : Fin N) :
    totalMass m • (q k - barycenter m q) = ∑ j, m j • (q k - q j) := by
  rw [smul_sub, barycenter_def, smul_inv_smul₀ hm, totalMass_def, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (m j) (q k) (q j)).symm

end BarycenterGroup

section BarycenterLinearIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup E] [Module ℝ E]

@[simp, grind =]
lemma barycenter_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    barycenter m (ι ∘ q) = ι (barycenter m q) :=
  barycenter_comp_linearMap ι.toLinearMap m q

end BarycenterLinearIsometry

/-! ### Unnormalized central configurations -/

section UnnormalizedCentralConfig

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An unnormalized configuration $q : \mathrm{Fin}\, N \to E$ is a central configuration with
multiplier $\lambda \in \mathbb{R}$ for mass vector $m$ if it is collision-free and satisfies
$(\nabla_M U(q))_k + \lambda (q_k - c(m, q)) = 0$ for every body $k$. -/
def IsCentralConfigWith (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) : Prop :=
  IsCollisionFree q ∧ ∀ k, newtonianGrad m q k + lam • (q k - barycenter m q) = 0

lemma isCentralConfigWith_def (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) :
    IsCentralConfigWith m q lam =
      (IsCollisionFree q ∧ ∀ k, newtonianGrad m q k + lam • (q k - barycenter m q) = 0) := by rfl

@[simp, grind =]
lemma isCentralConfigWith_iff {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ} :
    IsCentralConfigWith m q lam ↔
      IsCollisionFree q ∧ ∀ k, newtonianGrad m q k + lam • (q k - barycenter m q) = 0 := by rfl

/-- An unnormalized configuration $q : \mathrm{Fin}\, N \to E$ is a central configuration for mass
vector $m$ if there exists a multiplier $\lambda \in \mathbb{R}$ satisfying
`Dynamics.IsCentralConfigWith m q lam`. -/
def IsCentralConfig (m : Fin N → ℝ) (q : Fin N → E) : Prop :=
  ∃ lam, IsCentralConfigWith m q lam

lemma isCentralConfig_def (m : Fin N → ℝ) (q : Fin N → E) :
    IsCentralConfig m q = ∃ lam, IsCentralConfigWith m q lam := by rfl

@[simp, grind =]
lemma isCentralConfig_iff {m : Fin N → ℝ} {q : Fin N → E} :
    IsCentralConfig m q ↔ ∃ lam, IsCentralConfigWith m q lam := by rfl

lemma IsCentralConfigWith.isCollisionFree {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) : IsCollisionFree q := hq.1

lemma IsCentralConfigWith.eq_zero {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (k : Fin N) :
    newtonianGrad m q k + lam • (q k - barycenter m q) = 0 := hq.2 k

lemma IsCentralConfigWith.newtonianGrad_eq {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (k : Fin N) :
    newtonianGrad m q k = -(lam • (q k - barycenter m q)) :=
  eq_neg_of_add_eq_zero_left (hq.2 k)

lemma IsCentralConfigWith.isCentralConfig {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) : IsCentralConfig m q := ⟨lam, hq⟩

lemma IsCentralConfig.isCollisionFree {m : Fin N → ℝ} {q : Fin N → E} (hq : IsCentralConfig m q) :
    IsCollisionFree q := hq.choose_spec.isCollisionFree

/-- **Uniqueness of the central-configuration multiplier**: for $N \ge 2$, any unnormalized
central configuration determines its multiplier $\lambda$ uniquely. -/
theorem IsCentralConfigWith.unique_lam (hN : 2 ≤ N) {m : Fin N → ℝ} {q : Fin N → E}
    {lam₁ lam₂ : ℝ} (h₁ : IsCentralConfigWith m q lam₁) (h₂ : IsCentralConfigWith m q lam₂) :
    lam₁ = lam₂ := by
  have hne : ∃ k : Fin N, q k - barycenter m q ≠ 0 := by
    by_contra h
    push Not at h
    exact h₁.isCollisionFree.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
      ((sub_eq_zero.mp (h ⟨0, by omega⟩)).trans (sub_eq_zero.mp (h ⟨1, by omega⟩)).symm)
  obtain ⟨k, hk⟩ := hne
  have hsub : (lam₁ - lam₂) • (q k - barycenter m q) = 0 := by
    rw [sub_smul]
    simpa [add_sub_add_left_eq_sub] using congr_arg₂ (· - ·) (h₁.eq_zero k) (h₂.eq_zero k)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hk)

lemma smul_newtonianGrad_apply (m : Fin N → ℝ) (q : Fin N → E) (k : Fin N) :
    m k • newtonianGrad m q k =
      ∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ 3) • (q j - q k) := by
  rw [newtonianGrad_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]

/-- **Mass-multiplied (force) characterization** of unnormalized central configurations for
strictly positive masses: multiplying each body's equation by $m_k > 0$ gives the equivalent
Euclidean gradient equation
$\sum_{j \ne k} (m_k m_j / \|q_k - q_j\|^3)(q_j - q_k) + (\lambda m_k)(q_k - c) = 0$. -/
theorem isCentralConfigWith_iff_mul_mass {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} :
    IsCentralConfigWith m q lam ↔
      IsCollisionFree q ∧
        ∀ k, (∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ 3) • (q j - q k)) +
          (lam * m k) • (q k - barycenter m q) = 0 := by
  rw [isCentralConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hmul : m k • (newtonianGrad m q k + lam • (q k - barycenter m q)) =
      (∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ 3) • (q j - q k)) +
        (lam * m k) • (q k - barycenter m q) := by
    rw [smul_add, smul_newtonianGrad_apply, smul_smul, mul_comm (m k) lam]
  rw [← hmul, smul_eq_zero]
  exact (or_iff_right (hm k).ne').symm

/-- Pairwise rewriting of the central-configuration residual when the total mass is nonzero:
$(\nabla_M U(q))_k + \lambda (q_k - c(m, q)) =
\sum_{j \ne k} m_j (\|q_k - q_j\|^{-3} - \lambda / M)(q_j - q_k)$. -/
theorem newtonianGrad_add_smul_sub_barycenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) (lam : ℝ) (k : Fin N) :
    newtonianGrad m q k + lam • (q k - barycenter m q) =
      ∑ j ∈ Finset.univ.erase k,
        (m j * (1 / ‖q k - q j‖ ^ 3 - lam / totalMass m)) • (q j - q k) := by
  have hbary : lam • (q k - barycenter m q) =
      ∑ j ∈ Finset.univ.erase k, (-(m j * (lam / totalMass m))) • (q j - q k) := by
    calc lam • (q k - barycenter m q)
        = (lam / totalMass m) • (totalMass m • (q k - barycenter m q)) := by
            rw [smul_smul, div_mul_cancel₀ _ hm]
      _ = (lam / totalMass m) • ∑ j, m j • (q k - q j) := by
            rw [totalMass_smul_sub_barycenter hm]
      _ = (lam / totalMass m) • ∑ j ∈ Finset.univ.erase k, m j • (q k - q j) := by
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, smul_zero, zero_add]
      _ = ∑ j ∈ Finset.univ.erase k, (-(m j * (lam / totalMass m))) • (q j - q k) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, ← neg_sub (q j) (q k), smul_neg, ← neg_smul, mul_comm]
  rw [newtonianGrad_apply, hbary, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul]; congr 1; ring

/-- **Pairwise (Albouy–Chenciner) characterization** of unnormalized central configurations for
nonzero total mass: $q$ is a central configuration with multiplier $\lambda$ if and only if $q$ is
collision-free and $\sum_{j \ne k} m_j (\|q_k - q_j\|^{-3} - \lambda / M)(q_j - q_k) = 0$ for all
$k$. -/
theorem isCentralConfigWith_iff_pairwise {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} {lam : ℝ} :
    IsCentralConfigWith m q lam ↔
      IsCollisionFree q ∧
        ∀ k, ∑ j ∈ Finset.univ.erase k,
          (m j * (1 / ‖q k - q j‖ ^ 3 - lam / totalMass m)) • (q j - q k) = 0 := by
  simp only [isCentralConfigWith_iff, newtonianGrad_add_smul_sub_barycenter hm]

end UnnormalizedCentralConfig

/-! ### Symmetry and invariance theorems -/

section TranslationInvariance

variable {N : ℕ} {E : Type*}

lemma isCollisionFree_add_const_iff [AddRightCancelSemigroup E] {q : Fin N → E} (c : E) :
    IsCollisionFree (fun j ↦ q j + c) ↔ IsCollisionFree q := by
  simp only [isCollisionFree_iff, ne_eq, add_left_inj]

@[simp]
lemma newtonianPotential_add_const [NormedAddCommGroup E] (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    newtonianPotential m (fun j ↦ q j + c) = newtonianPotential m q := by
  rw [newtonianPotential_def, newtonianPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [add_sub_add_right_eq_sub]

@[simp]
lemma newtonianGrad_add_const [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Fin N → ℝ)
    (q : Fin N → E) (c : E) :
    newtonianGrad m (fun j ↦ q j + c) = newtonianGrad m q := by
  ext a
  simp only [newtonianGrad_apply, add_sub_add_right_eq_sub]

/-- **Translation invariance** of `Dynamics.IsCentralConfigWith` when the total mass is nonzero. -/
theorem isCentralConfigWith_add_const_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q : Fin N → E} (c : E) {lam : ℝ} :
    IsCentralConfigWith m (fun j ↦ q j + c) lam ↔ IsCentralConfigWith m q lam := by
  simp only [isCentralConfigWith_iff, isCollisionFree_add_const_iff, newtonianGrad_add_const,
    barycenter_add_const hm, add_sub_add_right_eq_sub]

/-- **Translation invariance** of `Dynamics.IsCentralConfig` when the total mass is nonzero. -/
theorem isCentralConfig_add_const_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q : Fin N → E} (c : E) :
    IsCentralConfig m (fun j ↦ q j + c) ↔ IsCentralConfig m q := by
  simp only [isCentralConfig_iff, isCentralConfigWith_add_const_iff hm]

end TranslationInvariance

section PotentialMassScaling

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

@[simp, grind =]
lemma newtonianPotential_smul_mass (c : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianPotential (c • m) q = c ^ 2 * newtonianPotential m q := by
  rw [newtonianPotential_def, newtonianPotential_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

end PotentialMassScaling

section HomothetyAndMassScaling

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Degree $-2$ signed homogeneity of `Dynamics.newtonianGrad` under arbitrary nonzero dilations:
$\nabla_M U(r q) = (r / |r|^3) \nabla_M U(q)$ for $r \ne 0$. -/
theorem newtonianGrad_smul_ne_zero {r : ℝ} (hr : r ≠ 0) (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianGrad m (r • q) = (r / |r| ^ 3) • newtonianGrad m q := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hpos' : 0 < -r := neg_pos.mpr hneg
    have hsmul : r • q = -((-r) • q) := by rw [neg_smul, neg_neg]
    rw [hsmul, newtonianGrad_neg, newtonianGrad_smul hpos', ← neg_smul, abs_of_neg hneg]
    congr 1
    field_simp [hpos'.ne']
  · rw [newtonianGrad_smul hpos, abs_of_pos hpos]
    congr 1
    field_simp [hpos.ne']

/-- **Nonzero dilation equivariance** of `Dynamics.IsCentralConfigWith`: scaling positions by any
nonzero $r \in \mathbb{R} \setminus \{0\}$ rescales the multiplier by $|r|^{-3}$, i.e., $r q$ has
multiplier $\lambda$ if and only if $q$ has multiplier $|r|^3 \lambda$. -/
theorem isCentralConfigWith_smul_ne_zero_iff {r : ℝ} (hr : r ≠ 0) {m : Fin N → ℝ}
    {q : Fin N → E} {lam : ℝ} :
    IsCentralConfigWith m (r • q) lam ↔ IsCentralConfigWith m q (|r| ^ 3 * lam) := by
  rw [isCentralConfigWith_iff, isCentralConfigWith_iff, isCollisionFree_smul_iff hr]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  have hrew : newtonianGrad m (r • q) k + lam • ((r • q) k - barycenter m (r • q)) =
      (r / |r| ^ 3) • (newtonianGrad m q k + (|r| ^ 3 * lam) • (q k - barycenter m q)) := by
    rw [newtonianGrad_smul_ne_zero hr, barycenter_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub,
      smul_add, smul_smul, smul_smul]
    congr 2
    field_simp [habs]
  rw [hrew, smul_eq_zero]
  exact or_iff_right (div_ne_zero hr (pow_ne_zero 3 habs))

/-- **Positive homothety equivariance** of `Dynamics.IsCentralConfigWith`: scaling positions by
$r > 0$ rescales the multiplier by $r^{-3}$, i.e., $r q$ has multiplier $\lambda$ if and only if
$q$ has multiplier $r^3 \lambda$. -/
theorem isCentralConfigWith_smul_iff {r : ℝ} (hr : 0 < r) {m : Fin N → ℝ} {q : Fin N → E}
    {lam : ℝ} :
    IsCentralConfigWith m (r • q) lam ↔ IsCentralConfigWith m q (r ^ 3 * lam) := by
  simpa [abs_of_pos hr] using
    isCentralConfigWith_smul_ne_zero_iff hr.ne' (m := m) (q := q) (lam := lam)

/-- **Nonzero dilation invariance** of `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin N → ℝ} {q : Fin N → E} :
    IsCentralConfig m (r • q) ↔ IsCentralConfig m q :=
  ⟨fun ⟨lam, h⟩ ↦ ⟨|r| ^ 3 * lam, (isCentralConfigWith_smul_ne_zero_iff hr).mp h⟩,
    fun ⟨lam, h⟩ ↦ ⟨lam / |r| ^ 3, (isCentralConfigWith_smul_ne_zero_iff hr).mpr
      (by rwa [mul_div_cancel₀ _ (pow_ne_zero 3 (abs_ne_zero.mpr hr))])⟩⟩

@[simp, grind =]
lemma newtonianGrad_smul_mass (c : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianGrad (c • m) q = c • newtonianGrad m q := by
  ext a
  simp only [newtonianGrad_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul, mul_div_assoc]

/-- **Nonzero mass-scaling equivariance** of `Dynamics.IsCentralConfigWith`: rescaling all masses
by $c \ne 0$ rescales the multiplier by $c$, i.e., $(c m, q)$ has multiplier $\lambda$ if and only
if $(m, q)$ has multiplier $c^{-1} \lambda$. -/
theorem isCentralConfigWith_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {m : Fin N → ℝ} {q : Fin N → E}
    {lam : ℝ} :
    IsCentralConfigWith (c • m) q lam ↔ IsCentralConfigWith m q (c⁻¹ * lam) := by
  rw [isCentralConfigWith_iff, isCentralConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hrew : newtonianGrad (c • m) q k + lam • (q k - barycenter (c • m) q) =
      c • (newtonianGrad m q k + (c⁻¹ * lam) • (q k - barycenter m q)) := by
    rw [newtonianGrad_smul_mass, barycenter_smul_mass hc, Pi.smul_apply, smul_add, smul_smul,
      mul_inv_cancel_left₀ hc]
  rw [hrew, smul_eq_zero]
  exact or_iff_right hc

/-- **Nonzero mass-scaling invariance** of `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {m : Fin N → ℝ} {q : Fin N → E} :
    IsCentralConfig (c • m) q ↔ IsCentralConfig m q :=
  ⟨fun ⟨lam, h⟩ ↦ ⟨c⁻¹ * lam, (isCentralConfigWith_smul_mass_iff hc).mp h⟩,
    fun ⟨lam, h⟩ ↦ ⟨c * lam, (isCentralConfigWith_smul_mass_iff hc).mpr
      (by rwa [inv_mul_cancel_left₀ hc])⟩⟩

end HomothetyAndMassScaling

section LinearIsometryInvariance

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linear-isometry invariance** of `Dynamics.IsCentralConfigWith`. -/
theorem isCentralConfigWith_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {m : Fin N → ℝ}
    {q : Fin N → F} {lam : ℝ} :
    IsCentralConfigWith m (ι ∘ q) lam ↔ IsCentralConfigWith m q lam := by
  rw [isCentralConfigWith_iff, isCentralConfigWith_iff, isCollisionFree_comp_linearIsometry_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [newtonianGrad_comp_linearIsometry, barycenter_comp_linearIsometry, Function.comp_apply,
    Function.comp_apply, ← map_sub, ← map_smul, ← map_add, map_eq_zero_iff ι ι.injective]

/-- **Linear-isometry invariance** of `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {m : Fin N → ℝ}
    {q : Fin N → F} :
    IsCentralConfig m (ι ∘ q) ↔ IsCentralConfig m q := by
  simp only [isCentralConfig_iff, isCentralConfigWith_comp_linearIsometry_iff]

end LinearIsometryInvariance

section PermutationInvariance

variable {N : ℕ} {E : Type*}

@[grind =]
lemma isCollisionFree_comp_equiv_iff (σ : Fin N ≃ Fin N) {q : Fin N → E} :
    IsCollisionFree (q ∘ σ) ↔ IsCollisionFree q := by
  simp only [isCollisionFree_iff, Function.comp_apply]
  exact ⟨fun h a b hab ↦ by simpa using h (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab),
    fun h a b hab ↦ h (σ a) (σ b) (σ.injective.ne hab)⟩

@[simp, grind =]
lemma newtonianGrad_comp_equiv [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : Fin N ≃ Fin N)
    (m : Fin N → ℝ) (q : Fin N → E) :
    newtonianGrad (m ∘ σ) (q ∘ σ) = newtonianGrad m q ∘ σ := by
  ext a
  simp only [newtonianGrad_apply, Function.comp_apply]
  refine Finset.sum_bij (fun b _ ↦ σ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun c hc ↦ ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
    exact σ.injective.ne hb
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
    exact fun h ↦ hc (by rw [← h, σ.apply_symm_apply])

/-- **Permutation invariance** of `Dynamics.IsCentralConfigWith`. -/
theorem isCentralConfigWith_comp_equiv_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin N ≃ Fin N) {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ} :
    IsCentralConfigWith (m ∘ σ) (q ∘ σ) lam ↔ IsCentralConfigWith m q lam := by
  rw [isCentralConfigWith_iff, isCentralConfigWith_iff, isCollisionFree_comp_equiv_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [newtonianGrad_comp_equiv, barycenter_comp_equiv, Function.comp_apply]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

/-- **Permutation invariance** of `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_comp_equiv_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin N ≃ Fin N) {m : Fin N → ℝ} {q : Fin N → E} :
    IsCentralConfig (m ∘ σ) (q ∘ σ) ↔ IsCentralConfig m q := by
  simp only [isCentralConfig_iff, isCentralConfigWith_comp_equiv_iff]

end PermutationInvariance

/-! ### Bridge to normalized central configurations and multiplier properties -/

section NormalizedBridge

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Parallel-axis identity** for the mass-weighted squared norm (moment of inertia): when the
total mass is nonzero, $\|q\|_M^2 = \|q - c(m, q)\|_M^2 + M \|c(m, q)\|^2$. -/
theorem massNormSq_eq_recenter_add {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) :
    massNormSq m q =
      massNormSq m (fun k ↦ q k - barycenter m q) + totalMass m * ‖barycenter m q‖ ^ 2 := by
  set q₀ : Fin N → E := fun k ↦ q k - barycenter m q
  set c : Fin N → E := fun _ ↦ barycenter m q
  have hq : q = q₀ + c := funext fun k ↦ (sub_add_cancel (q k) (barycenter m q)).symm
  have hcross : massInner m q₀ c = 0 := by
    rw [massInner_def]
    have hsum : (∑ k, m k * ⟪q₀ k, barycenter m q⟫_ℝ) =
        ⟪∑ k, m k • q₀ k, barycenter m q⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
    change (∑ k, m k * ⟪q₀ k, barycenter m q⟫_ℝ) = 0
    rw [hsum, sum_smul_sub_barycenter hm q, inner_zero_left]
  have hc : massNormSq m c = totalMass m * ‖barycenter m q‖ ^ 2 := by
    rw [massNormSq_eq_sum, totalMass_def, Finset.sum_mul]
  nth_rw 1 [hq]
  rw [massNormSq_add, hcross, hc]
  ring

/-- For $N \ge 2$ positive masses and any collision-free configuration $q$, the recentered
configuration $k \mapsto q_k - c(m, q)$ has strictly positive squared mass norm. -/
theorem massNormSq_recenter_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → E} (hq : IsCollisionFree q) :
    0 < massNormSq m (fun k ↦ q k - barycenter m q) := by
  refine (massNormSq_pos_iff hm).mpr fun h0 ↦ ?_
  have h00 : q ⟨0, by omega⟩ - barycenter m q = 0 := congr_fun h0 ⟨0, by omega⟩
  have h01 : q ⟨1, by omega⟩ - barycenter m q = 0 := congr_fun h0 ⟨1, by omega⟩
  exact hq.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
    ((sub_eq_zero.mp h00).trans (sub_eq_zero.mp h01).symm)

/-- For $N \ge 2$ positive masses and any collision-free configuration $q$, the recentered
configuration $k \mapsto q_k - c(m, q)$ has strictly positive mass norm. -/
theorem massNorm_recenter_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → E} (hq : IsCollisionFree q) :
    0 < massNorm m (fun k ↦ q k - barycenter m q) := by
  rw [massNorm_def]
  exact Real.sqrt_pos.mpr (massNormSq_recenter_pos hm hN hq)

/-- Every normalized central configuration of $N \ge 2$ positive masses has barycenter $0$. -/
theorem IsCentralConfiguration.barycenter_eq_zero {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {s : Fin N → E} (hs : IsCentralConfiguration m s) :
    barycenter m s = 0 := by
  rw [barycenter_def, hs.sum_smul_eq_zero hm hN, smul_zero]

/-- Every normalized central configuration of $N \ge 2$ positive masses is an unnormalized central
configuration with multiplier equal to its Newtonian potential $U(s)$. -/
theorem IsCentralConfiguration.isCentralConfigWith {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {s : Fin N → E} (hs : IsCentralConfiguration m s) :
    IsCentralConfigWith m s (newtonianPotential m s) := by
  refine ⟨hs.isCollisionFree, fun k ↦ ?_⟩
  rw [hs.barycenter_eq_zero hm hN, sub_zero]
  simpa [sphericalNewtonianGrad_apply] using congr_fun hs.sphericalNewtonianGrad_eq_zero k

/-- Every normalized central configuration of $N \ge 2$ positive masses is an unnormalized central
configuration. -/
theorem IsCentralConfiguration.isCentralConfig {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {s : Fin N → E} (hs : IsCentralConfiguration m s) :
    IsCentralConfig m s :=
  (hs.isCentralConfigWith hm hN).isCentralConfig

/-- **Recentering and normalization bridge**: recentering any unnormalized central configuration of
$N \ge 2$ positive masses at its barycenter and normalizing by its mass norm produces a normalized
`Dynamics.IsCentralConfiguration`. -/
theorem IsCentralConfigWith.isCentralConfiguration_recenter_normalize {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (hN : 2 ≤ N) {q : Fin N → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) :
    IsCentralConfiguration m
      ((massNorm m (fun k ↦ q k - barycenter m q))⁻¹ • (fun k ↦ q k - barycenter m q)) := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  set q₀ : Fin N → E := fun k ↦ q k - barycenter m q
  have hq₀ : IsCentralConfigWith m q₀ lam := by
    simpa [q₀, sub_eq_add_neg] using
      (isCentralConfigWith_add_const_iff hM (-barycenter m q)).mpr hq
  have hb₀ : barycenter m q₀ = 0 := barycenter_sub_barycenter hM q
  have hgrad : newtonianGrad m q₀ = -(lam • q₀) :=
    funext fun k ↦ by simpa [hb₀] using hq₀.newtonianGrad_eq k
  exact isCentralConfiguration_inv_massNorm_smul hm hN hq₀.isCollisionFree hgrad

/-- **Bidirectional recentering and normalization bridge**: for $N \ge 2$ positive masses, the
barycentric radial projection $\|q - c(m, q)\|_M^{-1}(q - c(m, q))$ is a normalized
`Dynamics.IsCentralConfiguration` if and only if $q$ is an unnormalized `Dynamics.IsCentralConfig`.
-/
theorem isCentralConfiguration_recenter_normalize_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → E} :
    IsCentralConfiguration m
        ((massNorm m (fun k ↦ q k - barycenter m q))⁻¹ • (fun k ↦ q k - barycenter m q)) ↔
      IsCentralConfig m q := by
  refine ⟨fun hs ↦ ?_, fun ⟨_, hq⟩ ↦ hq.isCentralConfiguration_recenter_normalize hm hN⟩
  set q₀ : Fin N → E := fun k ↦ q k - barycenter m q
  set r : ℝ := massNorm m q₀
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  have hr_inv_ne : r⁻¹ ≠ 0 := by
    intro h0
    have hzero : r⁻¹ • q₀ = fun _ ↦ (0 : E) := by rw [h0, zero_smul]; rfl
    exact not_isCollisionFree_const hN (0 : E) (hzero ▸ hs.isCollisionFree)
  have hr_ne : r ≠ 0 := fun h ↦ hr_inv_ne (by simp [h])
  have hq₀ : IsCentralConfig m q₀ := by
    have hsmul : q₀ = r • (r⁻¹ • q₀) := (smul_inv_smul₀ hr_ne q₀).symm
    rw [hsmul]
    exact (isCentralConfig_smul_iff hr_ne).mpr (hs.isCentralConfig hm hN)
  have hadd : (fun k ↦ q₀ k + barycenter m q) = q :=
    funext fun k ↦ sub_add_cancel (q k) (barycenter m q)
  rw [← hadd]
  exact (isCentralConfig_add_const_iff hM (barycenter m q)).mpr hq₀

/-- **Explicit multiplier formula**: for any unnormalized central configuration of $N \ge 2$
positive masses, $\lambda = U(q) / \|q - c(m, q)\|_M^2$. -/
theorem IsCentralConfigWith.lam_eq_div_massNormSq {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    lam = newtonianPotential m q / massNormSq m (fun k ↦ q k - barycenter m q) := by
  set q₀ : Fin N → E := fun k ↦ q k - barycenter m q
  have hI_pos : 0 < massNormSq m q₀ := massNormSq_recenter_pos hm hN hq.isCollisionFree
  have hconst : massInner m (newtonianGrad m q) (fun _ ↦ barycenter m q) = 0 := by
    rw [massInner_def]
    have hsum : (∑ k, m k * ⟪newtonianGrad m q k, barycenter m q⟫_ℝ) =
        ⟪∑ k, m k • newtonianGrad m q k, barycenter m q⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
    rw [hsum, sum_smul_newtonianGrad, inner_zero_left]
  have hzero : massInner m (newtonianGrad m q + lam • q₀) q₀ = 0 := by
    rw [show newtonianGrad m q + lam • q₀ = 0 from funext fun k ↦ hq.eq_zero k,
      massInner_zero_left]
  rw [massInner_add_left, massInner_smul_left, ← massNormSq_def] at hzero
  have hinner : massInner m (newtonianGrad m q) q₀ = -newtonianPotential m q := by
    change massInner m (newtonianGrad m q) (q - fun _ ↦ barycenter m q) = _
    rw [massInner_sub_right, massInner_newtonianGrad_self m hq.isCollisionFree, hconst, sub_zero]
  rw [hinner] at hzero
  exact eq_div_of_mul_eq hI_pos.ne' (by linarith)

/-- **Strict positivity of the multiplier**: every unnormalized central configuration of $N \ge 2$
positive masses has $\lambda > 0$. -/
theorem IsCentralConfigWith.lam_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) : 0 < lam := by
  rw [hq.lam_eq_div_massNormSq hm hN]
  exact div_pos (newtonianPotential_pos hm hN hq.isCollisionFree)
    (massNormSq_recenter_pos hm hN hq.isCollisionFree)

end NormalizedBridge

/-! ### Non-vacuity and non-tautology witnesses -/

section GeneralWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rewriting `Dynamics.newtonianGrad` as a sum over all indices `Fin N` (the diagonal term
vanishes identically since `q a - q a = 0`). -/
lemma newtonianGrad_apply_eq_sum_univ {N : ℕ} (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    newtonianGrad m q a = ∑ b : Fin N, (m b / ‖q a - q b‖ ^ 3) • (q b - q a) := by
  rw [newtonianGrad_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, smul_zero,
    zero_add]

private lemma exists_unit_vec [Nontrivial E] : ∃ v : E, ‖v‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

/-- For any unit vector $v \in E$, the symmetric equal-mass two-body configuration $![-v, v]$ is
an unnormalized central configuration with multiplier $\lambda = 1 / 4$. -/
theorem isCentralConfigWith_pair_neg_self {v : E} (hv : ‖v‖ = 1) :
    IsCentralConfigWith (fun _ : Fin 2 ↦ (1 : ℝ)) ![-v, v] (1 / 4) := by
  set m : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
  set q : Fin 2 → E := ![-v, v]
  have hq0 : q 0 = -v := rfl; have hq1 : q 1 = v := rfl
  have hnorm01 : ‖q 0 - q 1‖ = 2 := by
    rw [show q 0 - q 1 = -((2 : ℝ) • v) by rw [hq0, hq1]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have hnorm10 : ‖q 1 - q 0‖ = 2 := by rw [norm_sub_rev, hnorm01]
  have hbary : barycenter m q = 0 := by rw [barycenter_def, Fin.sum_univ_two]; simp [m, hq0, hq1]
  refine ⟨isCollisionFree_iff.mpr (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ heq ↦ by
      have h0 : ‖q 0 - q 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm01]⟩,
     Fin.forall_fin_two.mpr ⟨fun _ heq ↦ by
      have h0 : ‖q 1 - q 0‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm10], fun h ↦ absurd rfl h⟩⟩), Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_two, hnorm01, hbary, sub_self, smul_zero,
      zero_add, sub_zero, hq0, hq1]
    change ((1 : ℝ) / 2 ^ 3) • (v - -v) + (1 / 4 : ℝ) • -v = 0; module
  · rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_two, hnorm10, hbary, sub_self, smul_zero,
      add_zero, sub_zero, hq0, hq1]
    change ((1 : ℝ) / 2 ^ 3) • (-v - v) + (1 / 4 : ℝ) • v = 0; module

/-- For any unit vector $v \in E$, the asymmetric collinear three-body configuration
$![0, v, 4 v]$ is collision-free. -/
theorem isCollisionFree_triple_zero_one_four {v : E} (hv : ‖v‖ = 1) :
    IsCollisionFree ![0, v, (4 : ℝ) • v] := by
  have hv0 : v ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hv)
  have h40 : (4 : ℝ) • v ≠ 0 := smul_ne_zero (by norm_num) hv0
  have h41 : (4 : ℝ) • v ≠ v := fun h ↦
    hv0 ((smul_eq_zero.mp (show (3 : ℝ) • v = 0 by
      calc (3 : ℝ) • v = (4 : ℝ) • v - v := by module
        _ = 0 := sub_eq_zero.mpr h)).resolve_left (by norm_num))
  rw [isCollisionFree_iff]
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
  all_goals first
    | exact absurd rfl hab | exact hv0 | exact hv0.symm
    | exact h40 | exact h40.symm | exact h41 | exact h41.symm

/-- For any unit vector $v \in E$, the collision-free equal-mass configuration $![0, v, 4 v]$ is
**not** an unnormalized central configuration: bodies $0$ and $1$ force contradictory signs for the
multiplier $\lambda$. -/
theorem not_isCentralConfig_triple_zero_one_four {v : E} (hv : ‖v‖ = 1) :
    ¬ IsCentralConfig (fun _ : Fin 3 ↦ (1 : ℝ)) ![0, v, (4 : ℝ) • v] := by
  rintro ⟨lam, hlam⟩
  set m : Fin 3 → ℝ := fun _ ↦ (1 : ℝ)
  set q : Fin 3 → E := ![0, v, (4 : ℝ) • v]
  have hq0 : q 0 = 0 := rfl; have hq1 : q 1 = v := rfl; have hq2 : q 2 = (4 : ℝ) • v := rfl
  have hv0 : v ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hv)
  have hbary : barycenter m q = (5 / 3 : ℝ) • v := by
    rw [barycenter_def, totalMass_def, Fin.sum_univ_three, Fin.sum_univ_three, hq0, hq1, hq2]
    change (1 + 1 + 1 : ℝ)⁻¹ • ((1 : ℝ) • (0 : E) + (1 : ℝ) • v + (1 : ℝ) • (4 : ℝ) • v) =
      (5 / 3 : ℝ) • v
    module
  have hnorm01 : ‖q 0 - q 1‖ = 1 := by rw [hq0, hq1, zero_sub, norm_neg, hv]
  have hnorm02 : ‖q 0 - q 2‖ = 4 := by
    rw [hq0, hq2, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hv, mul_one]
  have hnorm10 : ‖q 1 - q 0‖ = 1 := by rw [norm_sub_rev, hnorm01]
  have hnorm12 : ‖q 1 - q 2‖ = 3 := by
    rw [show q 1 - q 2 = -((3 : ℝ) • v) by rw [hq1, hq2]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num), hv, mul_one]
  have heq0 := hlam.eq_zero 0
  rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three, hnorm01, hnorm02, hbary, sub_self,
    smul_zero, zero_add, hq0, hq1, hq2] at heq0
  have hc0 : (17 / 16 - 5 / 3 * lam) • v = 0 := by
    rw [← heq0]; change _ = ((1 : ℝ) / 1 ^ 3) • (v - 0) + ((1 : ℝ) / 4 ^ 3) • ((4 : ℝ) • v - 0) +
      lam • (0 - (5 / 3 : ℝ) • v); module
  have heq1 := hlam.eq_zero 1
  rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three, hnorm10, hnorm12, hbary, sub_self,
    smul_zero, add_zero, hq0, hq1, hq2] at heq1
  have hc1 : (-8 / 9 - 2 / 3 * lam) • v = 0 := by
    rw [← heq1]; change _ = ((1 : ℝ) / 1 ^ 3) • (0 - v) + ((1 : ℝ) / 3 ^ 3) • ((4 : ℝ) • v - v) +
      lam • (v - (5 / 3 : ℝ) • v); module
  linarith [(smul_eq_zero.mp hc0).resolve_right hv0, (smul_eq_zero.mp hc1).resolve_right hv0]

/-- Non-vacuity witness for `Dynamics.IsCentralConfig`: every nontrivial real normed space admits
a positive-mass two-body unnormalized central configuration. -/
theorem exists_isCentralConfig_fin_two [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E), (∀ k, 0 < m k) ∧ IsCentralConfig m q := by
  obtain ⟨v, hv⟩ := exists_unit_vec (E := E)
  exact ⟨fun _ ↦ 1, ![-v, v], fun _ ↦ zero_lt_one,
    (isCentralConfigWith_pair_neg_self hv).isCentralConfig⟩

/-- Non-tautology witness for `Dynamics.IsCentralConfig`: every nontrivial real normed space admits
a positive-mass collision-free three-body configuration that is not a central configuration. -/
theorem exists_not_isCentralConfig_fin_three [Nontrivial E] :
    ∃ (m : Fin 3 → ℝ) (q : Fin 3 → E),
      (∀ k, 0 < m k) ∧ IsCollisionFree q ∧ ¬ IsCentralConfig m q := by
  obtain ⟨v, hv⟩ := exists_unit_vec (E := E)
  exact ⟨fun _ ↦ 1, ![0, v, (4 : ℝ) • v], fun _ ↦ zero_lt_one,
    isCollisionFree_triple_zero_one_four hv, not_isCentralConfig_triple_zero_one_four hv⟩

end GeneralWitnesses

end Dynamics
