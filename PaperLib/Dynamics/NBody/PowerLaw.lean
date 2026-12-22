module

public import PaperLib.Dynamics.NBody.Basic

/-!
# Power-Law Central Configurations and Centered Cospherical Systems

Coordinate-free theory of homogeneous $\alpha$-power-law potentials, mass-metric gradients,
unnormalized power-law central configurations, and centered cospherical power-law central
configurations for the $N$-body problem on real normed and inner-product spaces, building on
`Dynamics.totalMass`, `Dynamics.barycenter`, `Dynamics.IsCollisionFree`, `Dynamics.massInner`,
`Dynamics.massNormSq`, `Dynamics.newtonianPotential`, `Dynamics.newtonianGrad`,
`Dynamics.IsCentralConfigWith`, and `Dynamics.IsCentralConfig` from
`PaperLib.Dynamics.NBody.Basic`.

## Main declarations

- `Dynamics.powerLawPotential`, `Dynamics.powerLawPotential_one`, `Dynamics.powerLawPotential_pos`,
  `Dynamics.two_mul_powerLawPotential_eq_sum_erase`, `Dynamics.powerLawGrad`,
  `Dynamics.powerLawGrad_one`, `Dynamics.sum_smul_powerLawGrad`: homogeneous $\alpha$-power-law
  potential and mass-metric gradient, $\alpha = 1$ specializations, positivity, double-sum formula,
  and Newton's third law.
- `Dynamics.powerLawPotential_smul_abs`, `Dynamics.powerLawGrad_smul_abs`,
  `Dynamics.powerLawPotential_comp_linearIsometry`, `Dynamics.powerLawGrad_comp_linearIsometry`,
  `Dynamics.powerLawPotential_comp_equiv`, `Dynamics.powerLawGrad_comp_equiv`,
  `Dynamics.massInner_powerLawGrad_self`, `Dynamics.massInner_powerLawGrad_sub_barycenter`:
  dilation, linear-isometry, permutation, and mass-scaling laws, plus Euler's homogeneity identity.
- `Dynamics.IsPowerLawCentralConfigWith`, `Dynamics.IsPowerLawCentralConfig`,
  `Dynamics.isPowerLawCentralConfigWith_one`, `Dynamics.isPowerLawCentralConfig_one`,
  `Dynamics.IsPowerLawCentralConfigWith.unique_lam`,
  `Dynamics.isPowerLawCentralConfigWith_iff_mul_mass`,
  `Dynamics.isPowerLawCentralConfigWith_iff_pairwise`,
  `Dynamics.IsPowerLawCentralConfigWith.lam_eq_mul_div_massNormSq`,
  `Dynamics.IsPowerLawCentralConfigWith.lam_pos`: unnormalized power-law central configurations,
  multiplier uniqueness/formula/positivity, and symmetry invariances.
- `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`,
  `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`,
  `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith.inv_smul_sub`,
  `Dynamics.isCenteredCosphericalPowerLawCentralConfigWith_inv_smul_sub_iff`,
  `Dynamics.isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff`,
  `Dynamics.isCenteredCosphericalPowerLawCentralConfig_comp_equiv_iff`,
  `Dynamics.inner_sub_unit_right`, `Dynamics.sum_div_rpow_eq_two_mul_div_of_unit_sphere`,
  `Dynamics.isCenteredCosphericalPowerLawCentralConfigWith_zero_one_iff`: centered cospherical
  systems, unit-sphere normalization, invariances, and unit-sphere automatic centering.
- `Dynamics.not_isCenteredCosphericalPowerLawCentralConfig_fin_one`,
  `Dynamics.isCenteredCosphericalPowerLawCentralConfigWith_pair_neg_self`,
  `Dynamics.isCenteredCosphericalPowerLawCentralConfig_pair_neg_self`,
  `Dynamics.not_isCenteredCosphericalPowerLawCentralConfig_fin_two_of_ne`,
  `Dynamics.exists_isCenteredCosphericalPowerLawCentralConfig_fin_two`: small-$N$ obstructions and
  antipodal two-body witnesses.

## References

* Zhengyang Tang, Shuqiang Zhu, *Perturbing Masses: A Study of Centered Co-Circular
  Configurations in Power-Law n-Body Problems*, arXiv:2310.20313 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Power-law self-potential and mass-metric gradient -/

private lemma sum_add_swap_filter_lt_pl {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, F a b := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ (fun _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ x : Fin N × Fin N,
      ((if x.1 < x.2 then F x.1 x.2 else 0) + if x.2 < x.1 then F x.1 x.2 else 0)) =
      ∑ x : Fin N × Fin N, if x.1 ≠ x.2 then F x.1 x.2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
    · simp [heq]
    · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
  rw [htrich, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp [ne_comm]) (fun _ _ ↦ rfl)

section PowerLawPotential

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Homogeneous $\alpha$-power-law self-potential
$U_{\alpha, m}(q) = \sum_{a < b} m_a m_b / \|q_a - q_b\|^\alpha$ on a real normed group $E$. -/
noncomputable def powerLawPotential (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ α

lemma powerLawPotential_def (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawPotential α m q =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ α := by rfl

/-- At $\alpha = 1$, `Dynamics.powerLawPotential` coincides with `Dynamics.newtonianPotential`. -/
@[simp, grind =]
lemma powerLawPotential_one (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawPotential 1 m q = newtonianPotential m q := by
  rw [powerLawPotential_def, newtonianPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.rpow_one]

@[simp, grind =]
lemma powerLawPotential_zero_mass (α : ℝ) (q : Fin N → E) :
    powerLawPotential α 0 q = 0 := by simp [powerLawPotential_def]

@[simp, grind =]
lemma powerLawPotential_neg (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawPotential α m (-q) = powerLawPotential α m q := by
  rw [powerLawPotential_def, powerLawPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub (q p.2) (q p.1), sub_neg_eq_add, neg_add_eq_sub,
      norm_neg]

/-- Nonnegativity of `Dynamics.powerLawPotential` for nonnegative masses and any $\alpha \in
\mathbb{R}$. -/
theorem powerLawPotential_nonneg (α : ℝ) {m : Fin N → ℝ} (hm : ∀ a, 0 ≤ m a) (q : Fin N → E) :
    0 ≤ powerLawPotential α m q := by
  rw [powerLawPotential_def]
  exact Finset.sum_nonneg fun p _ ↦
    div_nonneg (mul_nonneg (hm p.1) (hm p.2)) (Real.rpow_nonneg (norm_nonneg _) α)

/-- Strict positivity of `Dynamics.powerLawPotential` for $N \ge 2$ positive masses on any
collision-free configuration and any exponent $\alpha \in \mathbb{R}$. -/
theorem powerLawPotential_pos {α : ℝ} {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (hN : 2 ≤ N)
    {q : Fin N → E} (hq : IsCollisionFree q) :
    0 < powerLawPotential α m q := by
  rw [powerLawPotential_def]
  refine Finset.sum_pos (fun p hp ↦ ?_) ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.mk_lt_mk]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact div_pos (mul_pos (hm p.1) (hm p.2))
    (Real.rpow_pos_of_pos (hq.norm_sub_pos (ne_of_lt hp)) α)

/-- Symmetrized double-sum formula
$2 U_{\alpha, m}(q) = \sum_a \sum_{b \ne a} m_a m_b / \|q_a - q_b\|^\alpha$. -/
theorem two_mul_powerLawPotential_eq_sum_erase (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    2 * powerLawPotential α m q =
      ∑ a, ∑ b ∈ Finset.univ.erase a, m a * m b / ‖q a - q b‖ ^ α := by
  rw [powerLawPotential_def, Finset.mul_sum,
    ← sum_add_swap_filter_lt_pl (fun a b ↦ m a * m b / ‖q a - q b‖ ^ α)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_comm (m p.2) (m p.1), norm_sub_rev (q p.2) (q p.1)]
  ring

@[simp]
lemma powerLawPotential_add_const (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    powerLawPotential α m (fun j ↦ q j + c) = powerLawPotential α m q := by
  rw [powerLawPotential_def, powerLawPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [add_sub_add_right_eq_sub]

@[simp]
lemma powerLawPotential_sub_const (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    powerLawPotential α m (fun j ↦ q j - c) = powerLawPotential α m q := by
  simp [sub_eq_add_neg]

/-- Invariance of `Dynamics.powerLawPotential` under simultaneous permutation of masses and
positions. -/
@[simp, grind =]
theorem powerLawPotential_comp_equiv (σ : Fin N ≃ Fin N) (α : ℝ) (m : Fin N → ℝ)
    (q : Fin N → E) :
    powerLawPotential α (m ∘ σ) (q ∘ σ) = powerLawPotential α m q := by
  have htwo : 2 * powerLawPotential α (m ∘ σ) (q ∘ σ) = 2 * powerLawPotential α m q := by
    rw [two_mul_powerLawPotential_eq_sum_erase, two_mul_powerLawPotential_eq_sum_erase]
    simp only [Function.comp_apply]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
      (Equiv.sum_comp σ (fun c ↦ ∑ d ∈ Finset.univ.erase c, m c * m d / ‖q c - q d‖ ^ α))
    refine Finset.sum_bij (fun b _ ↦ σ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun c hc ↦ ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
      exact σ.injective.ne hb
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
      exact fun h ↦ hc (by rw [← h, σ.apply_symm_apply])
  linarith

@[simp, grind =]
lemma powerLawPotential_smul_mass (α c : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawPotential α (c • m) q = c ^ 2 * powerLawPotential α m q := by
  rw [powerLawPotential_def, powerLawPotential_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

end PowerLawPotential

section PowerLawPotentialIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup E] [Module ℝ E]

/-- Invariance of `Dynamics.powerLawPotential` under post-composition with a real linear isometry.
-/
@[simp, grind =]
theorem powerLawPotential_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (α : ℝ) (m : Fin N → ℝ)
    (q : Fin N → F) :
    powerLawPotential α m (ι ∘ q) = powerLawPotential α m q := by
  rw [powerLawPotential_def, powerLawPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, ι.norm_map]

end PowerLawPotentialIsometry

section PowerLawGrad

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mass-metric gradient
$(\nabla_M U_{\alpha, m}(q))_a = \alpha \sum_{b \ne a} (m_b / \|q_a - q_b\|^{\alpha + 2})(q_b -
q_a)$ of `Dynamics.powerLawPotential`. -/
noncomputable def powerLawGrad (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) : E :=
  α • ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ (α + 2)) • (q b - q a)

lemma powerLawGrad_def (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad α m q =
      fun a ↦ α • ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ (α + 2)) • (q b - q a) := by rfl

@[grind =]
lemma powerLawGrad_apply (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    powerLawGrad α m q a =
      α • ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ (α + 2)) • (q b - q a) := by rfl

/-- At $\alpha = 1$, `Dynamics.powerLawGrad` coincides with `Dynamics.newtonianGrad`. -/
@[simp, grind =]
lemma powerLawGrad_one (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad 1 m q = newtonianGrad m q := by
  ext a
  rw [powerLawGrad_apply, newtonianGrad_apply, one_smul]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [show ((1 : ℝ) + 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

@[simp, grind =]
lemma powerLawGrad_zero_exp (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad 0 m q = 0 := by ext a; simp [powerLawGrad_apply]

@[simp, grind =]
lemma powerLawGrad_zero_mass (α : ℝ) (q : Fin N → E) :
    powerLawGrad α 0 q = 0 := by ext a; simp [powerLawGrad_apply]

@[simp, grind =]
lemma powerLawGrad_neg (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad α m (-q) = -powerLawGrad α m q := by
  ext a
  simp only [powerLawGrad_apply, Pi.neg_apply, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hnorm : ‖-q a - -q b‖ = ‖q a - q b‖ := by
    rw [← neg_sub (q b) (q a), sub_neg_eq_add, neg_add_eq_sub, norm_neg]
  rw [hnorm, show -q b - -q a = -(q b - q a) by abel, smul_neg]

lemma powerLawGrad_apply_eq_sum_univ (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    powerLawGrad α m q a =
      α • ∑ b : Fin N, (m b / ‖q a - q b‖ ^ (α + 2)) • (q b - q a) := by
  rw [powerLawGrad_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, smul_zero,
    zero_add]

lemma smul_powerLawGrad_apply (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (k : Fin N) :
    m k • powerLawGrad α m q k =
      α • ∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ (α + 2)) • (q j - q k) := by
  rw [powerLawGrad_apply, smul_comm, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]

/-- **Newton's third law for the power-law gradient**: the mass-weighted sum of accelerations
$\sum_a m_a (\nabla_M U_{\alpha, m}(q))_a$ vanishes identically by pairwise antisymmetry. -/
theorem sum_smul_powerLawGrad (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    ∑ a, m a • powerLawGrad α m q a = 0 := by
  let F : Fin N → Fin N → E := fun a b ↦ (m a * m b / ‖q a - q b‖ ^ (α + 2)) • (q b - q a)
  have hdiag : ∀ a, F a a = 0 := fun a ↦ by simp [F]
  have hskew : ∀ a b, F b a = -F a b := fun a b ↦ by
    dsimp only [F]
    rw [mul_comm (m b) (m a), norm_sub_rev (q b) (q a), ← neg_sub (q b) (q a), smul_neg]
  have hrewrite : (∑ a, m a • powerLawGrad α m q a) = α • ∑ a, ∑ b, F a b := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_powerLawGrad_apply]
    congr 1
    rw [← add_zero (∑ b ∈ Finset.univ.erase a, F a b), ← hdiag a, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [hrewrite]
  have hneg : (∑ a, ∑ b, F a b) = -(∑ a, ∑ b, F a b) := by
    calc ∑ a, ∑ b, F a b
        = ∑ b, ∑ a, F a b := Finset.sum_comm
      _ = ∑ b, ∑ a, -F b a :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hskew b a
      _ = -(∑ a, ∑ b, F a b) := by simp only [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • (∑ a, ∑ b, F a b) = 0 := by
    rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _
  rw [(smul_eq_zero.mp htwo).resolve_left two_ne_zero, smul_zero]

@[simp]
lemma powerLawGrad_add_const (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    powerLawGrad α m (fun j ↦ q j + c) = powerLawGrad α m q := by
  ext a; simp only [powerLawGrad_apply, add_sub_add_right_eq_sub]

@[simp]
lemma powerLawGrad_sub_const (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    powerLawGrad α m (fun j ↦ q j - c) = powerLawGrad α m q := by
  simp [sub_eq_add_neg]

/-- Degree $-\alpha$ homogeneity of `Dynamics.powerLawPotential` under real dilations:
$U_{\alpha, m}(r q) = |r|^{-\alpha} U_{\alpha, m}(q)$. -/
theorem powerLawPotential_smul_abs (r α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawPotential α m (r • q) = |r| ^ (-α) * powerLawPotential α m q := by
  rw [powerLawPotential_def, powerLawPotential_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hnorm : ‖(r • q) p.1 - (r • q) p.2‖ = |r| * ‖q p.1 - q p.2‖ := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [hnorm, Real.mul_rpow (abs_nonneg r) (norm_nonneg _), Real.rpow_neg (abs_nonneg r),
    div_mul_eq_div_div, inv_mul_eq_div, div_right_comm]

/-- Degree $-\alpha$ homogeneity of `Dynamics.powerLawPotential` under positive dilations $r > 0$.
-/
theorem powerLawPotential_smul {r : ℝ} (hr : 0 < r) (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawPotential α m (r • q) = r ^ (-α) * powerLawPotential α m q := by
  simpa [abs_of_pos hr] using powerLawPotential_smul_abs r α m q

/-- Signed homogeneity of `Dynamics.powerLawGrad` under real dilations:
$(\nabla_M U_{\alpha, m}(r q))_a = |r|^{-(\alpha + 2)} r (\nabla_M U_{\alpha, m}(q))_a$. -/
theorem powerLawGrad_smul_abs (r α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad α m (r • q) = |r| ^ (-(α + 2)) • r • powerLawGrad α m q := by
  ext a
  simp only [powerLawGrad_apply, Pi.smul_apply]
  rw [smul_comm r α, smul_comm (|r| ^ (-(α + 2))) α]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hnorm : ‖r • q a - r • q b‖ = |r| * ‖q a - q b‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [hnorm, Real.mul_rpow (abs_nonneg r) (norm_nonneg _), ← smul_sub r (q b) (q a),
    Real.rpow_neg (abs_nonneg r), smul_smul, smul_smul, smul_smul]
  congr 1; rw [div_mul_eq_div_div]; ring

/-- Positive homogeneity of `Dynamics.powerLawGrad` under dilations $r > 0$:
$\nabla_M U_{\alpha, m}(r q) = r^{-(\alpha + 1)} \nabla_M U_{\alpha, m}(q)$. -/
theorem powerLawGrad_smul {r : ℝ} (hr : 0 < r) (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad α m (r • q) = r ^ (-(α + 1)) • powerLawGrad α m q := by
  rw [powerLawGrad_smul_abs, abs_of_pos hr, smul_smul]
  congr 1; nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; congr 1; ring

/-- Permutation equivariance of `Dynamics.powerLawGrad`. -/
@[simp, grind =]
theorem powerLawGrad_comp_equiv (σ : Fin N ≃ Fin N) (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad α (m ∘ σ) (q ∘ σ) = powerLawGrad α m q ∘ σ := by
  ext a
  simp only [powerLawGrad_apply, Function.comp_apply]
  congr 1
  refine Finset.sum_bij (fun b _ ↦ σ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun c hc ↦ ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
    exact σ.injective.ne hb
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
    exact fun h ↦ hc (by rw [← h, σ.apply_symm_apply])

@[simp, grind =]
lemma powerLawGrad_smul_mass (α c : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    powerLawGrad α (c • m) q = c • powerLawGrad α m q := by
  ext a
  rw [Pi.smul_apply, powerLawGrad_apply, powerLawGrad_apply, smul_comm c α]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, mul_div_assoc]

end PowerLawGrad

section PowerLawGradIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivariance of `Dynamics.powerLawGrad` under post-composition with a real linear isometry. -/
@[simp, grind =]
theorem powerLawGrad_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (α : ℝ) (m : Fin N → ℝ)
    (q : Fin N → F) :
    powerLawGrad α m (ι ∘ q) = ι ∘ powerLawGrad α m q := by
  ext a
  simp only [Function.comp_apply, powerLawGrad_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by rw [← map_sub, ι.norm_map, map_sub]

end PowerLawGradIsometry

section PowerLawEuler

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Euler's homogeneity identity** for `Dynamics.powerLawPotential`:
$\langle \nabla_M U_{\alpha, m}(q), q \rangle_M = -\alpha U_{\alpha, m}(q)$. -/
theorem massInner_powerLawGrad_self (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    massInner m (powerLawGrad α m q) q = -(α * powerLawPotential α m q) := by
  by_cases hα : α = 0
  · subst hα; simp
  simp only [massInner_def, powerLawGrad_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
  have hpull : (∑ x, ∑ i ∈ Finset.univ.erase x,
      m x * (α * (m i / ‖q x - q i‖ ^ (α + 2) * ⟪q i - q x, q x⟫_ℝ))) =
      α * ∑ x, ∑ i ∈ Finset.univ.erase x,
        m x * (m i / ‖q x - q i‖ ^ (α + 2) * ⟪q i - q x, q x⟫_ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  let G : Fin N → Fin N → ℝ := fun a b ↦
    m a * (m b / ‖q a - q b‖ ^ (α + 2) * ⟪q b - q a, q a⟫_ℝ)
  rw [hpull, ← sum_add_swap_filter_lt_pl G, powerLawPotential_def, ← mul_neg α,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [G]
  by_cases heq : q p.1 = q p.2
  · simp [heq, Real.zero_rpow hα]
  · have hpos : 0 < ‖q p.1 - q p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hsq_ne : ‖q p.1 - q p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have hrpow : ‖q p.1 - q p.2‖ ^ (α + 2) = ‖q p.1 - q p.2‖ ^ α * ‖q p.1 - q p.2‖ ^ 2 := by
      rw [Real.rpow_add hpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [norm_sub_rev (q p.2) (q p.1)]
    have hinner : ⟪q p.2 - q p.1, q p.1⟫_ℝ + ⟪q p.1 - q p.2, q p.2⟫_ℝ = -‖q p.1 - q p.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← neg_sub (q p.1) (q p.2), inner_neg_left]
      simp only [inner_sub_left, inner_sub_right]; ring
    calc m p.1 * (m p.2 / ‖q p.1 - q p.2‖ ^ (α + 2) * ⟪q p.2 - q p.1, q p.1⟫_ℝ) +
          m p.2 * (m p.1 / ‖q p.1 - q p.2‖ ^ (α + 2) * ⟪q p.1 - q p.2, q p.2⟫_ℝ)
        = m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ (α + 2) *
            (⟪q p.2 - q p.1, q p.1⟫_ℝ + ⟪q p.1 - q p.2, q p.2⟫_ℝ) := by ring
      _ = m p.1 * m p.2 / (‖q p.1 - q p.2‖ ^ α * ‖q p.1 - q p.2‖ ^ 2) *
            (-‖q p.1 - q p.2‖ ^ 2) := by rw [hrpow, hinner]
      _ = -(m p.1 * m p.2 / ‖q p.1 - q p.2‖ ^ α) := by
          rw [div_mul_eq_div_div, mul_neg, div_mul_cancel₀ _ hsq_ne]

lemma massInner_powerLawGrad_const (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    massInner m (powerLawGrad α m q) (fun _ ↦ c) = 0 := by
  rw [massInner_def]
  have hsum : (∑ k, m k * ⟪powerLawGrad α m q k, c⟫_ℝ) =
      ⟪∑ k, m k • powerLawGrad α m q k, c⟫_ℝ := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
  rw [hsum, sum_smul_powerLawGrad, inner_zero_left]

/-- Barycentric Euler homogeneity identity:
$\langle \nabla_M U_{\alpha, m}(q), q - c(m, q) \rangle_M = -\alpha U_{\alpha, m}(q)$. -/
theorem massInner_powerLawGrad_sub_barycenter (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    massInner m (powerLawGrad α m q) (fun k ↦ q k - barycenter m q) =
      -(α * powerLawPotential α m q) := by
  change massInner m (powerLawGrad α m q) (q - fun _ ↦ barycenter m q) = _
  rw [massInner_sub_right, massInner_powerLawGrad_self, massInner_powerLawGrad_const, sub_zero]

end PowerLawEuler

/-! ### Unnormalized power-law central configurations -/

section UnnormalizedPowerLawCentralConfig

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An unnormalized configuration $q : \mathrm{Fin}\, N \to E$ is an $\alpha$-power-law central
configuration with multiplier $\lambda \in \mathbb{R}$ for mass vector $m$ if it is collision-free
and satisfies $(\nabla_M U_{\alpha, m}(q))_k + \lambda (q_k - c(m, q)) = 0$ for every body $k$. -/
def IsPowerLawCentralConfigWith (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) : Prop :=
  IsCollisionFree q ∧ ∀ k, powerLawGrad α m q k + lam • (q k - barycenter m q) = 0

lemma isPowerLawCentralConfigWith_def (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) :
    IsPowerLawCentralConfigWith α m q lam =
      (IsCollisionFree q ∧ ∀ k, powerLawGrad α m q k + lam • (q k - barycenter m q) = 0) := by rfl

@[grind =]
lemma isPowerLawCentralConfigWith_iff {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α m q lam ↔
      IsCollisionFree q ∧ ∀ k, powerLawGrad α m q k + lam • (q k - barycenter m q) = 0 := by rfl

/-- An unnormalized configuration $q : \mathrm{Fin}\, N \to E$ is an $\alpha$-power-law central
configuration for mass vector $m$ if there exists $\lambda \in \mathbb{R}$ satisfying
`Dynamics.IsPowerLawCentralConfigWith α m q lam`. -/
def IsPowerLawCentralConfig (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) : Prop :=
  ∃ lam, IsPowerLawCentralConfigWith α m q lam

lemma isPowerLawCentralConfig_def (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    IsPowerLawCentralConfig α m q = ∃ lam, IsPowerLawCentralConfigWith α m q lam := by rfl

@[grind =]
lemma isPowerLawCentralConfig_iff {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} :
    IsPowerLawCentralConfig α m q ↔ ∃ lam, IsPowerLawCentralConfigWith α m q lam := by rfl

/-- At $\alpha = 1$, `Dynamics.IsPowerLawCentralConfigWith` coincides with
`Dynamics.IsCentralConfigWith`. -/
@[simp, grind =]
lemma isPowerLawCentralConfigWith_one :
    IsPowerLawCentralConfigWith (N := N) (E := E) 1 = IsCentralConfigWith := by
  ext m q lam; rw [isPowerLawCentralConfigWith_iff, isCentralConfigWith_iff, powerLawGrad_one]

@[grind =]
lemma isPowerLawCentralConfigWith_one_iff {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith 1 m q lam ↔ IsCentralConfigWith m q lam := by
  rw [isPowerLawCentralConfigWith_one]

/-- At $\alpha = 1$, `Dynamics.IsPowerLawCentralConfig` coincides with `Dynamics.IsCentralConfig`.
-/
@[simp, grind =]
lemma isPowerLawCentralConfig_one :
    IsPowerLawCentralConfig (N := N) (E := E) 1 = IsCentralConfig := by
  ext m q; rw [isPowerLawCentralConfig_iff, isCentralConfig_iff, isPowerLawCentralConfigWith_one]

@[grind =]
lemma isPowerLawCentralConfig_one_iff {m : Fin N → ℝ} {q : Fin N → E} :
    IsPowerLawCentralConfig 1 m q ↔ IsCentralConfig m q := by
  rw [isPowerLawCentralConfig_one]

lemma IsPowerLawCentralConfigWith.isCollisionFree {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E}
    {lam : ℝ} (hq : IsPowerLawCentralConfigWith α m q lam) : IsCollisionFree q := hq.1

lemma IsPowerLawCentralConfigWith.eq_zero {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ}
    (hq : IsPowerLawCentralConfigWith α m q lam) (k : Fin N) :
    powerLawGrad α m q k + lam • (q k - barycenter m q) = 0 := hq.2 k

lemma IsPowerLawCentralConfigWith.powerLawGrad_eq {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E}
    {lam : ℝ} (hq : IsPowerLawCentralConfigWith α m q lam) (k : Fin N) :
    powerLawGrad α m q k = -(lam • (q k - barycenter m q)) :=
  eq_neg_of_add_eq_zero_left (hq.2 k)

lemma IsPowerLawCentralConfigWith.isPowerLawCentralConfig {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E}
    {lam : ℝ} (hq : IsPowerLawCentralConfigWith α m q lam) :
    IsPowerLawCentralConfig α m q := ⟨lam, hq⟩

lemma IsPowerLawCentralConfig.isCollisionFree {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E}
    (hq : IsPowerLawCentralConfig α m q) : IsCollisionFree q := hq.choose_spec.isCollisionFree

/-- **Uniqueness of the power-law central-configuration multiplier**: for $N \ge 2$, any
unnormalized $\alpha$-power-law central configuration determines its multiplier $\lambda$ uniquely.
-/
theorem IsPowerLawCentralConfigWith.unique_lam (hN : 2 ≤ N) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {lam₁ lam₂ : ℝ} (h₁ : IsPowerLawCentralConfigWith α m q lam₁)
    (h₂ : IsPowerLawCentralConfigWith α m q lam₂) :
    lam₁ = lam₂ := by
  have hne : ∃ k : Fin N, q k - barycenter m q ≠ 0 := by
    by_contra h; push Not at h
    exact h₁.isCollisionFree.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
      ((sub_eq_zero.mp (h ⟨0, by omega⟩)).trans (sub_eq_zero.mp (h ⟨1, by omega⟩)).symm)
  obtain ⟨k, hk⟩ := hne
  have hsub : (lam₁ - lam₂) • (q k - barycenter m q) = 0 := by
    rw [sub_smul]
    simpa [add_sub_add_left_eq_sub] using congr_arg₂ (· - ·) (h₁.eq_zero k) (h₂.eq_zero k)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hk)

/-- **Mass-multiplied (force-balance) characterization** of unnormalized $\alpha$-power-law central
configurations when all masses are nonzero. -/
theorem isPowerLawCentralConfigWith_iff_mul_mass {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    {α : ℝ} {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α m q lam ↔
      IsCollisionFree q ∧
        ∀ k, α • (∑ j ∈ Finset.univ.erase k,
            (m k * m j / ‖q k - q j‖ ^ (α + 2)) • (q j - q k)) +
          (lam * m k) • (q k - barycenter m q) = 0 := by
  rw [isPowerLawCentralConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hmul : m k • (powerLawGrad α m q k + lam • (q k - barycenter m q)) =
      α • (∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ (α + 2)) • (q j - q k)) +
        (lam * m k) • (q k - barycenter m q) := by
    rw [smul_add, smul_powerLawGrad_apply, smul_smul, mul_comm (m k) lam]
  rw [← hmul, smul_eq_zero]
  exact (or_iff_right (hm k)).symm

/-- Pairwise rewriting of the power-law central-configuration residual when total mass is nonzero.
-/
theorem powerLawGrad_add_smul_sub_barycenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (α : ℝ)
    (q : Fin N → E) (lam : ℝ) (k : Fin N) :
    powerLawGrad α m q k + lam • (q k - barycenter m q) =
      ∑ j ∈ Finset.univ.erase k,
        (m j * (α / ‖q k - q j‖ ^ (α + 2) - lam / totalMass m)) • (q j - q k) := by
  have hbary : lam • (q k - barycenter m q) =
      ∑ j ∈ Finset.univ.erase k, (-(m j * (lam / totalMass m))) • (q j - q k) := by
    calc lam • (q k - barycenter m q)
        = (lam / totalMass m) • (totalMass m • (q k - barycenter m q)) := by
            rw [smul_smul, div_mul_cancel₀ _ hm]
      _ = (lam / totalMass m) • ∑ j, m j • (q k - q j) := by rw [totalMass_smul_sub_barycenter hm]
      _ = (lam / totalMass m) • ∑ j ∈ Finset.univ.erase k, m j • (q k - q j) := by
            congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, smul_zero,
              zero_add]
      _ = ∑ j ∈ Finset.univ.erase k, (-(m j * (lam / totalMass m))) • (q j - q k) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [smul_smul, ← neg_sub (q j) (q k), smul_neg, ← neg_smul, mul_comm]
  rw [powerLawGrad_apply, Finset.smul_sum, hbary, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← add_smul]; congr 1; ring

/-- **Pairwise (Albouy–Chenciner) characterization** of unnormalized $\alpha$-power-law central
configurations when the total mass is nonzero. -/
theorem isPowerLawCentralConfigWith_iff_pairwise {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {α : ℝ} {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α m q lam ↔
      IsCollisionFree q ∧
        ∀ k, ∑ j ∈ Finset.univ.erase k,
          (m j * (α / ‖q k - q j‖ ^ (α + 2) - lam / totalMass m)) • (q j - q k) = 0 := by
  simp only [isPowerLawCentralConfigWith_iff, powerLawGrad_add_smul_sub_barycenter hm]

/-- **Translation invariance** of `Dynamics.IsPowerLawCentralConfigWith` when total mass is nonzero.
-/
theorem isPowerLawCentralConfigWith_add_const_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {α : ℝ} {q : Fin N → E} (c : E) {lam : ℝ} :
    IsPowerLawCentralConfigWith α m (fun j ↦ q j + c) lam ↔
      IsPowerLawCentralConfigWith α m q lam := by
  simp only [isPowerLawCentralConfigWith_iff, isCollisionFree_add_const_iff,
    powerLawGrad_add_const, barycenter_add_const hm, add_sub_add_right_eq_sub]

/-- **Translation invariance** of `Dynamics.IsPowerLawCentralConfig` when total mass is nonzero. -/
theorem isPowerLawCentralConfig_add_const_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {α : ℝ} {q : Fin N → E} (c : E) :
    IsPowerLawCentralConfig α m (fun j ↦ q j + c) ↔ IsPowerLawCentralConfig α m q := by
  simp only [isPowerLawCentralConfig_iff, isPowerLawCentralConfigWith_add_const_iff hm]

/-- **Nonzero dilation equivariance** of `Dynamics.IsPowerLawCentralConfigWith`: scaling positions
by $r \ne 0$ rescales the multiplier by $|r|^{-(\alpha + 2)}$, i.e., $r q$ has multiplier $\lambda$
if and only if $q$ has multiplier $|r|^{\alpha + 2} \lambda$. -/
theorem isPowerLawCentralConfigWith_smul_ne_zero_iff {r : ℝ} (hr : r ≠ 0) {α : ℝ}
    {m : Fin N → ℝ} {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α m (r • q) lam ↔
      IsPowerLawCentralConfigWith α m q (|r| ^ (α + 2) * lam) := by
  rw [isPowerLawCentralConfigWith_iff, isPowerLawCentralConfigWith_iff,
    isCollisionFree_smul_iff hr]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have habs_pos : 0 < |r| := abs_pos.mpr hr
  have hrpow_pos : 0 < |r| ^ (-(α + 2)) := Real.rpow_pos_of_pos habs_pos _
  have hcancel : |r| ^ (-(α + 2)) * |r| ^ (α + 2) = 1 := by
    rw [← Real.rpow_add habs_pos, neg_add_cancel, Real.rpow_zero]
  have hrew : powerLawGrad α m (r • q) k + lam • ((r • q) k - barycenter m (r • q)) =
      (|r| ^ (-(α + 2)) * r) •
        (powerLawGrad α m q k + (|r| ^ (α + 2) * lam) • (q k - barycenter m q)) := by
    rw [powerLawGrad_smul_abs, barycenter_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ← smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    calc lam * r = 1 * (r * lam) := by ring
      _ = (|r| ^ (-(α + 2)) * |r| ^ (α + 2)) * (r * lam) := by rw [hcancel]
      _ = |r| ^ (-(α + 2)) * r * (|r| ^ (α + 2) * lam) := by ring
  rw [hrew, smul_eq_zero]
  exact or_iff_right (mul_ne_zero hrpow_pos.ne' hr)

/-- **Positive homothety equivariance** of `Dynamics.IsPowerLawCentralConfigWith`: scaling positions
by $r > 0$ rescales the multiplier by $r^{-(\alpha + 2)}$. -/
theorem isPowerLawCentralConfigWith_smul_iff {r : ℝ} (hr : 0 < r) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α m (r • q) lam ↔
      IsPowerLawCentralConfigWith α m q (r ^ (α + 2) * lam) := by
  simpa [abs_of_pos hr] using
    isPowerLawCentralConfigWith_smul_ne_zero_iff hr.ne' (α := α) (m := m) (q := q) (lam := lam)

/-- Forward nonzero dilation scaling of `Dynamics.IsPowerLawCentralConfigWith`: if $q$ has
multiplier $\lambda$, then $r q$ ($r \ne 0$) has multiplier $|r|^{-(\alpha + 2)} \lambda$. -/
theorem IsPowerLawCentralConfigWith.smul_ne_zero {r : ℝ} (hr : r ≠ 0) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {lam : ℝ} (hq : IsPowerLawCentralConfigWith α m q lam) :
    IsPowerLawCentralConfigWith α m (r • q) (|r| ^ (-(α + 2)) * lam) := by
  refine (isPowerLawCentralConfigWith_smul_ne_zero_iff hr).mpr ?_
  rwa [← mul_assoc, ← Real.rpow_add (abs_pos.mpr hr), add_neg_cancel, Real.rpow_zero, one_mul]

/-- **Nonzero dilation invariance** of `Dynamics.IsPowerLawCentralConfig`. -/
theorem isPowerLawCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsPowerLawCentralConfig α m (r • q) ↔ IsPowerLawCentralConfig α m q :=
  ⟨fun ⟨lam, h⟩ ↦ ⟨|r| ^ (α + 2) * lam, (isPowerLawCentralConfigWith_smul_ne_zero_iff hr).mp h⟩,
    fun ⟨lam, h⟩ ↦ ⟨|r| ^ (-(α + 2)) * lam, h.smul_ne_zero hr⟩⟩

/-- **Permutation invariance** of `Dynamics.IsPowerLawCentralConfigWith`. -/
theorem isPowerLawCentralConfigWith_comp_equiv_iff (σ : Fin N ≃ Fin N) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α (m ∘ σ) (q ∘ σ) lam ↔ IsPowerLawCentralConfigWith α m q lam := by
  rw [isPowerLawCentralConfigWith_iff, isPowerLawCentralConfigWith_iff,
    isCollisionFree_comp_equiv_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [powerLawGrad_comp_equiv, barycenter_comp_equiv, Function.comp_apply]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

/-- **Permutation invariance** of `Dynamics.IsPowerLawCentralConfig`. -/
theorem isPowerLawCentralConfig_comp_equiv_iff (σ : Fin N ≃ Fin N) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsPowerLawCentralConfig α (m ∘ σ) (q ∘ σ) ↔ IsPowerLawCentralConfig α m q := by
  simp only [isPowerLawCentralConfig_iff, isPowerLawCentralConfigWith_comp_equiv_iff]

/-- **Nonzero mass-scaling equivariance** of `Dynamics.IsPowerLawCentralConfigWith`: rescaling all
masses by $c \ne 0$ rescales the multiplier by $c$. -/
theorem isPowerLawCentralConfigWith_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {lam : ℝ} :
    IsPowerLawCentralConfigWith α (c • m) q lam ↔
      IsPowerLawCentralConfigWith α m q (c⁻¹ * lam) := by
  rw [isPowerLawCentralConfigWith_iff, isPowerLawCentralConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hrew : powerLawGrad α (c • m) q k + lam • (q k - barycenter (c • m) q) =
      c • (powerLawGrad α m q k + (c⁻¹ * lam) • (q k - barycenter m q)) := by
    rw [powerLawGrad_smul_mass, barycenter_smul_mass hc, Pi.smul_apply, smul_add, smul_smul,
      mul_inv_cancel_left₀ hc]
  rw [hrew, smul_eq_zero]; exact or_iff_right hc

/-- **Nonzero mass-scaling invariance** of `Dynamics.IsPowerLawCentralConfig`. -/
theorem isPowerLawCentralConfig_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsPowerLawCentralConfig α (c • m) q ↔ IsPowerLawCentralConfig α m q :=
  ⟨fun ⟨lam, h⟩ ↦ ⟨c⁻¹ * lam, (isPowerLawCentralConfigWith_smul_mass_iff hc).mp h⟩,
    fun ⟨lam, h⟩ ↦ ⟨c * lam, (isPowerLawCentralConfigWith_smul_mass_iff hc).mpr
      (by rwa [inv_mul_cancel_left₀ hc])⟩⟩

end UnnormalizedPowerLawCentralConfig

section PowerLawCentralConfigIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linear-isometry invariance** of `Dynamics.IsPowerLawCentralConfigWith`. -/
theorem isPowerLawCentralConfigWith_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {α : ℝ}
    {m : Fin N → ℝ} {q : Fin N → F} {lam : ℝ} :
    IsPowerLawCentralConfigWith α m (ι ∘ q) lam ↔ IsPowerLawCentralConfigWith α m q lam := by
  rw [isPowerLawCentralConfigWith_iff, isPowerLawCentralConfigWith_iff,
    isCollisionFree_comp_linearIsometry_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [powerLawGrad_comp_linearIsometry, barycenter_comp_linearIsometry, Function.comp_apply,
    Function.comp_apply, ← map_sub, ← map_smul, ← map_add, map_eq_zero_iff ι ι.injective]

/-- **Linear-isometry invariance** of `Dynamics.IsPowerLawCentralConfig`. -/
theorem isPowerLawCentralConfig_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {α : ℝ}
    {m : Fin N → ℝ} {q : Fin N → F} :
    IsPowerLawCentralConfig α m (ι ∘ q) ↔ IsPowerLawCentralConfig α m q := by
  simp only [isPowerLawCentralConfig_iff, isPowerLawCentralConfigWith_comp_linearIsometry_iff]

end PowerLawCentralConfigIsometry

section PowerLawMultiplier

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Explicit multiplier formula** for power-law central configurations: for $N \ge 2$ positive
masses, $\lambda = \alpha U_{\alpha, m}(q) / \|q - c(m, q)\|_M^2$. -/
theorem IsPowerLawCentralConfigWith.lam_eq_mul_div_massNormSq {α : ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (hN : 2 ≤ N) {q : Fin N → E} {lam : ℝ}
    (hq : IsPowerLawCentralConfigWith α m q lam) :
    lam = (α * powerLawPotential α m q) / massNormSq m (fun k ↦ q k - barycenter m q) := by
  set q₀ : Fin N → E := fun k ↦ q k - barycenter m q
  have hI_pos : 0 < massNormSq m q₀ := massNormSq_recenter_pos hm hN hq.isCollisionFree
  have hzero : massInner m (powerLawGrad α m q + lam • q₀) q₀ = 0 := by
    rw [show powerLawGrad α m q + lam • q₀ = 0 from funext fun k ↦ hq.eq_zero k,
      massInner_zero_left]
  rw [massInner_add_left, massInner_smul_left, ← massNormSq_def,
    massInner_powerLawGrad_sub_barycenter] at hzero
  exact eq_div_of_mul_eq hI_pos.ne' (by linarith)

/-- **Strict positivity of the power-law central-configuration multiplier**: for $\alpha > 0$ and
$N \ge 2$ positive masses, every unnormalized $\alpha$-power-law central configuration has
$\lambda > 0$. -/
theorem IsPowerLawCentralConfigWith.lam_pos {α : ℝ} (hα : 0 < α) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (hN : 2 ≤ N) {q : Fin N → E} {lam : ℝ}
    (hq : IsPowerLawCentralConfigWith α m q lam) :
    0 < lam := by
  rw [hq.lam_eq_mul_div_massNormSq hm hN]
  exact div_pos (mul_pos hα (powerLawPotential_pos hm hN hq.isCollisionFree))
    (massNormSq_recenter_pos hm hN hq.isCollisionFree)

end PowerLawMultiplier

/-! ### Centered cospherical power-law central configurations -/

section CenteredCosphericalPowerLaw

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A configuration $q : \mathrm{Fin}\, N \to E$ is a **centered cospherical $\alpha$-power-law
central configuration** with center $c_0 \in E$, radius $R \in \mathbb{R}$, and multiplier
$\lambda \in \mathbb{R}$ for mass vector $m$ if $R > 0$, every body lies at distance $R$ from
$c_0$, the barycenter $c(m, q)$ equals $c_0$, and $q$ satisfies
`Dynamics.IsPowerLawCentralConfigWith α m q lam`. -/
def IsCenteredCosphericalPowerLawCentralConfigWith (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E)
    (c₀ : E) (R lam : ℝ) : Prop :=
  0 < R ∧ (∀ k, dist (q k) c₀ = R) ∧ barycenter m q = c₀ ∧ IsPowerLawCentralConfigWith α m q lam

lemma isCenteredCosphericalPowerLawCentralConfigWith_def (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E)
    (c₀ : E) (R lam : ℝ) :
    IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam =
      (0 < R ∧ (∀ k, dist (q k) c₀ = R) ∧ barycenter m q = c₀ ∧
        IsPowerLawCentralConfigWith α m q lam) := by rfl

@[grind =]
lemma isCenteredCosphericalPowerLawCentralConfigWith_iff {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E}
    {c₀ : E} {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam ↔
      0 < R ∧ (∀ k, dist (q k) c₀ = R) ∧ barycenter m q = c₀ ∧
        IsPowerLawCentralConfigWith α m q lam := by rfl

/-- A configuration $q : \mathrm{Fin}\, N \to E$ is a **centered cospherical $\alpha$-power-law
central configuration** for mass vector $m$ if there exist $c_0 \in E$ and $R, \lambda \in
\mathbb{R}$ satisfying `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam`. -/
def IsCenteredCosphericalPowerLawCentralConfig (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) : Prop :=
  ∃ c₀ R lam, IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam

lemma isCenteredCosphericalPowerLawCentralConfig_def (α : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    IsCenteredCosphericalPowerLawCentralConfig α m q =
      ∃ c₀ R lam, IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam := by rfl

@[grind =]
lemma isCenteredCosphericalPowerLawCentralConfig_iff {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} :
    IsCenteredCosphericalPowerLawCentralConfig α m q ↔
      ∃ c₀ R lam, IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam := by rfl

lemma IsCenteredCosphericalPowerLawCentralConfigWith.radius_pos {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) : 0 < R := hq.1

lemma IsCenteredCosphericalPowerLawCentralConfigWith.dist_eq {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) (k : Fin N) :
    dist (q k) c₀ = R := hq.2.1 k

lemma IsCenteredCosphericalPowerLawCentralConfigWith.barycenter_eq {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) :
    barycenter m q = c₀ := hq.2.2.1

lemma IsCenteredCosphericalPowerLawCentralConfigWith.isPowerLawCentralConfigWith {α : ℝ}
    {m : Fin N → ℝ} {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) :
    IsPowerLawCentralConfigWith α m q lam := hq.2.2.2

lemma IsCenteredCosphericalPowerLawCentralConfigWith.isCollisionFree {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) :
    IsCollisionFree q := hq.isPowerLawCentralConfigWith.isCollisionFree

lemma IsCenteredCosphericalPowerLawCentralConfigWith.isCenteredCosphericalPowerLawCentralConfig
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) :
    IsCenteredCosphericalPowerLawCentralConfig α m q := ⟨c₀, R, lam, hq⟩

/-- **Translation equivariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith` when
the total mass is nonzero. -/
theorem isCenteredCosphericalPowerLawCentralConfigWith_add_const_iff {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {α : ℝ} {q : Fin N → E} {c₀ : E} (c : E) {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (fun k ↦ q k + c) (c₀ + c) R lam ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam := by
  simp only [isCenteredCosphericalPowerLawCentralConfigWith_iff, dist_add_right,
    barycenter_add_const hm, add_left_inj, isPowerLawCentralConfigWith_add_const_iff hm]

/-- **Translation invariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfig` when the
total mass is nonzero. -/
theorem isCenteredCosphericalPowerLawCentralConfig_add_const_iff {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {α : ℝ} {q : Fin N → E} (c : E) :
    IsCenteredCosphericalPowerLawCentralConfig α m (fun k ↦ q k + c) ↔
      IsCenteredCosphericalPowerLawCentralConfig α m q := by
  refine ⟨fun ⟨c₀, R, lam, h⟩ ↦ ⟨c₀ - c, R, lam, ?_⟩,
    fun ⟨c₀, R, lam, h⟩ ↦ ⟨c₀ + c, R, lam,
      (isCenteredCosphericalPowerLawCentralConfigWith_add_const_iff hm c).mpr h⟩⟩
  refine (isCenteredCosphericalPowerLawCentralConfigWith_add_const_iff hm c).mp ?_
  rwa [sub_add_cancel]

/-- **Nonzero dilation equivariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`.
-/
theorem isCenteredCosphericalPowerLawCentralConfigWith_smul_ne_zero_iff {r : ℝ} (hr : r ≠ 0)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} {c₀ : E} {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (r • q) (r • c₀) (|r| * R) lam ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R (|r| ^ (α + 2) * lam) := by
  have habs_pos : 0 < |r| := abs_pos.mpr hr
  rw [isCenteredCosphericalPowerLawCentralConfigWith_iff,
    isCenteredCosphericalPowerLawCentralConfigWith_iff, mul_pos_iff_of_pos_left habs_pos,
    barycenter_smul, (smul_right_injective E hr).eq_iff,
    isPowerLawCentralConfigWith_smul_ne_zero_iff hr]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  rw [Pi.smul_apply, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_right_inj' habs_pos.ne']

/-- **Positive dilation equivariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`.
-/
theorem isCenteredCosphericalPowerLawCentralConfigWith_smul_iff {r : ℝ} (hr : 0 < r) {α : ℝ}
    {m : Fin N → ℝ} {q : Fin N → E} {c₀ : E} {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (r • q) (r • c₀) (r * R) lam ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R (r ^ (α + 2) * lam) := by
  simpa [abs_of_pos hr] using
    isCenteredCosphericalPowerLawCentralConfigWith_smul_ne_zero_iff hr.ne'
      (α := α) (m := m) (q := q) (c₀ := c₀) (R := R) (lam := lam)

/-- **Nonzero dilation invariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`. -/
theorem isCenteredCosphericalPowerLawCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {α : ℝ}
    {m : Fin N → ℝ} {q : Fin N → E} :
    IsCenteredCosphericalPowerLawCentralConfig α m (r • q) ↔
      IsCenteredCosphericalPowerLawCentralConfig α m q := by
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  refine ⟨fun ⟨c₀, R, lam, h⟩ ↦ ⟨r⁻¹ • c₀, |r|⁻¹ * R, |r| ^ (α + 2) * lam, ?_⟩,
    fun ⟨c₀, R, lam, h⟩ ↦ ⟨r • c₀, |r| * R, |r| ^ (-(α + 2)) * lam, ?_⟩⟩
  · refine (isCenteredCosphericalPowerLawCentralConfigWith_smul_ne_zero_iff hr).mp ?_
    rwa [smul_inv_smul₀ hr, mul_inv_cancel_left₀ habs]
  · refine (isCenteredCosphericalPowerLawCentralConfigWith_smul_ne_zero_iff hr).mpr ?_
    rwa [← mul_assoc, ← Real.rpow_add (abs_pos.mpr hr), add_neg_cancel, Real.rpow_zero, one_mul]

/-- **Unit-sphere normalization**: if $q$ is a centered cospherical $\alpha$-power-law central
configuration with center $c_0$, radius $R$, and multiplier $\lambda$, then
$k \mapsto R^{-1}(q_k - c_0)$ is a centered cospherical $\alpha$-power-law central configuration
with center $0$, radius $1$, and multiplier $R^{\alpha + 2} \lambda$. -/
theorem IsCenteredCosphericalPowerLawCentralConfigWith.inv_smul_sub {α : ℝ} {m : Fin N → ℝ}
    {q : Fin N → E} {c₀ : E} {R lam : ℝ}
    (hq : IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam) :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (fun k ↦ R⁻¹ • (q k - c₀)) 0 1
      (R ^ (α + 2) * lam) := by
  have hR : 0 < R := hq.radius_pos
  have hR_inv : 0 < R⁻¹ := inv_pos.mpr hR
  set q' : Fin N → E := fun k ↦ q k - c₀
  have hbary_q' : barycenter m q' = 0 := by
    by_cases hM : totalMass m = 0
    · simp [barycenter_def, hM]
    · rw [barycenter_sub_const hM, hq.barycenter_eq, sub_self]
  have hcc_q' : IsPowerLawCentralConfigWith α m q' lam := by
    refine ⟨by simpa [q', sub_eq_add_neg] using
      (isCollisionFree_add_const_iff (-c₀)).mpr hq.isCollisionFree, fun k ↦ ?_⟩
    rw [show powerLawGrad α m q' k = powerLawGrad α m q k by simp [q'], hbary_q', sub_zero]
    simpa [q', hq.barycenter_eq] using hq.isPowerLawCentralConfigWith.eq_zero k
  change IsCenteredCosphericalPowerLawCentralConfigWith α m (R⁻¹ • q') 0 1 (R ^ (α + 2) * lam)
  refine ⟨zero_lt_one, fun k ↦ ?_, by rw [barycenter_smul, hbary_q', smul_zero], ?_⟩
  · rw [Pi.smul_apply, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_inv.le,
      show ‖q' k‖ = dist (q k) c₀ from (dist_eq_norm (q k) c₀).symm, hq.dist_eq k,
      inv_mul_cancel₀ hR.ne']
  · refine (isPowerLawCentralConfigWith_smul_iff hR_inv).mpr ?_
    rwa [← mul_assoc, ← Real.mul_rpow hR_inv.le hR.le, inv_mul_cancel₀ hR.ne', Real.one_rpow,
      one_mul]

/-- **Bidirectional unit-sphere normalization** when $M(m) \ne 0$ and $R > 0$:
$k \mapsto R^{-1}(q_k - c_0)$ is centered cospherical with data $(0, 1, R^{\alpha + 2}\lambda)$ if
and only if $q$ is centered cospherical with data $(c_0, R, \lambda)$. -/
theorem isCenteredCosphericalPowerLawCentralConfigWith_inv_smul_sub_iff {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {R : ℝ} (hR : 0 < R) {α : ℝ} {q : Fin N → E} {c₀ : E} {lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (fun k ↦ R⁻¹ • (q k - c₀)) 0 1
        (R ^ (α + 2) * lam) ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv_smul_sub⟩
  have h0 := (isCenteredCosphericalPowerLawCentralConfigWith_smul_iff hR
    (q := fun k ↦ R⁻¹ • (q k - c₀)) (c₀ := 0) (R := 1) (lam := lam)).mpr h
  have heq : (R • fun k ↦ R⁻¹ • (q k - c₀)) = fun k ↦ q k - c₀ :=
    funext fun k ↦ smul_inv_smul₀ hR.ne' (q k - c₀)
  rw [heq, smul_zero, mul_one] at h0
  simpa [sub_add_cancel] using
    (isCenteredCosphericalPowerLawCentralConfigWith_add_const_iff hm c₀).mpr h0

/-- **Permutation invariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`. -/
theorem isCenteredCosphericalPowerLawCentralConfigWith_comp_equiv_iff (σ : Fin N ≃ Fin N)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} {c₀ : E} {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α (m ∘ σ) (q ∘ σ) c₀ R lam ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam := by
  rw [isCenteredCosphericalPowerLawCentralConfigWith_iff,
    isCenteredCosphericalPowerLawCentralConfigWith_iff, barycenter_comp_equiv,
    isPowerLawCentralConfigWith_comp_equiv_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp only [Function.comp_apply]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

/-- **Permutation invariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`. -/
theorem isCenteredCosphericalPowerLawCentralConfig_comp_equiv_iff (σ : Fin N ≃ Fin N)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} :
    IsCenteredCosphericalPowerLawCentralConfig α (m ∘ σ) (q ∘ σ) ↔
      IsCenteredCosphericalPowerLawCentralConfig α m q := by
  simp only [isCenteredCosphericalPowerLawCentralConfig_iff,
    isCenteredCosphericalPowerLawCentralConfigWith_comp_equiv_iff]

/-- **Nonzero mass-scaling equivariance** of
`Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`. -/
theorem isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff {c : ℝ} (hc : c ≠ 0)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} {c₀ : E} {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α (c • m) q c₀ R lam ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R (c⁻¹ * lam) := by
  rw [isCenteredCosphericalPowerLawCentralConfigWith_iff,
    isCenteredCosphericalPowerLawCentralConfigWith_iff, barycenter_smul_mass hc,
    isPowerLawCentralConfigWith_smul_mass_iff hc]

/-- **Nonzero mass-scaling invariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`. -/
theorem isCenteredCosphericalPowerLawCentralConfig_smul_mass_iff {c : ℝ} (hc : c ≠ 0)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → E} :
    IsCenteredCosphericalPowerLawCentralConfig α (c • m) q ↔
      IsCenteredCosphericalPowerLawCentralConfig α m q :=
  ⟨fun ⟨c₀, R, lam, h⟩ ↦ ⟨c₀, R, c⁻¹ * lam,
      (isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff hc).mp h⟩,
    fun ⟨c₀, R, lam, h⟩ ↦ ⟨c₀, R, c * lam,
      (isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff hc).mpr
        (by rwa [inv_mul_cancel_left₀ hc])⟩⟩

end CenteredCosphericalPowerLaw

section CenteredCosphericalIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linear-isometry equivariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`.
-/
theorem isCenteredCosphericalPowerLawCentralConfigWith_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → F} {c₀ : F} {R lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (ι ∘ q) (ι c₀) R lam ↔
      IsCenteredCosphericalPowerLawCentralConfigWith α m q c₀ R lam := by
  rw [isCenteredCosphericalPowerLawCentralConfigWith_iff,
    isCenteredCosphericalPowerLawCentralConfigWith_iff, barycenter_comp_linearIsometry,
    ι.injective.eq_iff, isPowerLawCentralConfigWith_comp_linearIsometry_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  rw [Function.comp_apply, ι.dist_map]

/-- **Linear-isometry invariance** of `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`: because
any sphere center $c_0 = c(m, \iota \circ q) = \iota(c(m, q))$ automatically lies in the range of
$\iota$, centered cospherical centrality transfers unconditionally along any real linear isometry.
-/
theorem isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E)
    {α : ℝ} {m : Fin N → ℝ} {q : Fin N → F} :
    IsCenteredCosphericalPowerLawCentralConfig α m (ι ∘ q) ↔
      IsCenteredCosphericalPowerLawCentralConfig α m q := by
  refine ⟨fun ⟨c₀, R, lam, h⟩ ↦ ⟨barycenter m q, R, lam, ?_⟩,
    fun ⟨c₀, R, lam, h⟩ ↦ ⟨ι c₀, R, lam,
      (isCenteredCosphericalPowerLawCentralConfigWith_comp_linearIsometry_iff ι).mpr h⟩⟩
  refine (isCenteredCosphericalPowerLawCentralConfigWith_comp_linearIsometry_iff ι).mp ?_
  have hc₀ : ι (barycenter m q) = c₀ := by
    rw [← barycenter_comp_linearIsometry, h.barycenter_eq]
  rwa [hc₀]

end CenteredCosphericalIsometry

/-! ### Unit-sphere automatic-centering theorem -/

section UnitSphereAutoCentering

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chordal inner-product identity on the unit sphere: for unit vectors $u, v \in E$,
$\langle v - u, u \rangle = -\|v - u\|^2 / 2$. -/
theorem inner_sub_unit_right {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪v - u, u⟫_ℝ = -(‖v - u‖ ^ 2 / 2) := by
  have hsq : ‖v - u‖ ^ 2 = 2 - 2 * ⟪v, u⟫_ℝ := by rw [norm_sub_sq_real, hu, hv]; ring
  have hsub : ⟪v - u, u⟫_ℝ = ⟪v, u⟫_ℝ - 1 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]
  linarith

/-- Per-body inverse-power potential identity on the unit sphere: if $\|q_k\| = 1$ for all $k$, $q$
is collision-free, and $\sum_{j \ne k} (m_j / \|q_j - q_k\|^{\alpha + 2})(q_j - q_k) + (\lambda /
\alpha) q_k = 0$, then $\sum_{j \ne k} m_j / \|q_j - q_k\|^\alpha = 2 \lambda / \alpha$. -/
theorem sum_div_rpow_eq_two_mul_div_of_unit_sphere {α lam : ℝ} {m : Fin N → ℝ} {q : Fin N → E}
    (hq_cf : IsCollisionFree q) (hq_norm : ∀ k, ‖q k‖ = 1) (k : Fin N)
    (heq : (∑ j ∈ Finset.univ.erase k, (m j / ‖q j - q k‖ ^ (α + 2)) • (q j - q k)) +
      (lam / α) • q k = 0) :
    ∑ j ∈ Finset.univ.erase k, m j / ‖q j - q k‖ ^ α = 2 * lam / α := by
  have hinner := congr_arg (fun w ↦ ⟪w, q k⟫_ℝ) heq
  simp only [inner_zero_left, inner_add_left, sum_inner, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hq_norm k, one_pow, mul_one] at hinner
  have hsum_rew : (∑ j ∈ Finset.univ.erase k,
      (m j / ‖q j - q k‖ ^ (α + 2)) * ⟪q j - q k, q k⟫_ℝ) =
      -(1 / 2) * ∑ j ∈ Finset.univ.erase k, m j / ‖q j - q k‖ ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hd_pos : 0 < ‖q j - q k‖ := hq_cf.norm_sub_pos (Finset.ne_of_mem_erase hj)
    have hd_sq_ne : ‖q j - q k‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
    have hrpow : ‖q j - q k‖ ^ (α + 2) = ‖q j - q k‖ ^ α * ‖q j - q k‖ ^ 2 := by
      rw [Real.rpow_add hd_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [inner_sub_unit_right (hq_norm k) (hq_norm j), hrpow]
    calc (m j / (‖q j - q k‖ ^ α * ‖q j - q k‖ ^ 2)) * (-(‖q j - q k‖ ^ 2 / 2))
        = -(1 / 2) * ((m j / ‖q j - q k‖ ^ α) / ‖q j - q k‖ ^ 2 * ‖q j - q k‖ ^ 2) := by ring
      _ = -(1 / 2) * (m j / ‖q j - q k‖ ^ α) := by rw [div_mul_cancel₀ _ hd_sq_ne]
  rw [hsum_rew] at hinner; rw [mul_div_assoc]; linarith

/-- **Unit-sphere automatic-centering theorem**: for $\alpha > 0$, $N \ge 2$, positive masses $m$,
and unit-norm positions $\|q_k\| = 1$, $q$ is a centered cospherical $\alpha$-power-law central
configuration with center $0$, radius $1$, and multiplier $\lambda$ if and only if $q$ is
collision-free and satisfies
$\sum_{j \ne k} (m_j / \|q_j - q_k\|^{\alpha + 2})(q_j - q_k) + (\lambda / \alpha) q_k = 0$ for all
$k$ — vanishing of the barycenter follows automatically without assuming $c(m, q) = 0$. -/
theorem isCenteredCosphericalPowerLawCentralConfigWith_zero_one_iff {α : ℝ} (hα : 0 < α)
    (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {q : Fin N → E}
    (hq_norm : ∀ k, ‖q k‖ = 1) {lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m q 0 1 lam ↔
      IsCollisionFree q ∧
        ∀ k, (∑ j ∈ Finset.univ.erase k, (m j / ‖q j - q k‖ ^ (α + 2)) • (q j - q k)) +
          (lam / α) • q k = 0 := by
  constructor
  · intro h
    refine ⟨h.isCollisionFree, fun k ↦ ?_⟩
    have hk := h.isPowerLawCentralConfigWith.eq_zero k
    rw [h.barycenter_eq, sub_zero, powerLawGrad_apply] at hk
    have hscale := congr_arg (fun w ↦ α⁻¹ • w) hk
    rw [smul_zero, smul_add, inv_smul_smul₀ hα.ne', smul_smul, inv_mul_eq_div] at hscale
    have hsum_eq : (∑ b ∈ Finset.univ.erase k, (m b / ‖q k - q b‖ ^ (α + 2)) • (q b - q k)) =
        ∑ j ∈ Finset.univ.erase k, (m j / ‖q j - q k‖ ^ (α + 2)) • (q j - q k) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev (q k) (q j)]
    rwa [hsum_eq] at hscale
  · rintro ⟨hcf, heq⟩
    have hgrad : ∀ k, powerLawGrad α m q k + lam • q k = 0 := fun k ↦ by
      have hscale := congr_arg (fun w ↦ α • w) (heq k)
      rw [smul_zero, smul_add, smul_smul, mul_div_cancel₀ _ hα.ne'] at hscale
      have hsum_eq : (∑ j ∈ Finset.univ.erase k, (m j / ‖q j - q k‖ ^ (α + 2)) • (q j - q k)) =
          ∑ b ∈ Finset.univ.erase k, (m b / ‖q k - q b‖ ^ (α + 2)) • (q b - q k) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev (q j) (q k)]
      rwa [hsum_eq, ← powerLawGrad_apply] at hscale
    let k₀ : Fin N := ⟨0, by omega⟩
    have hk₁_mem : (⟨1, by omega⟩ : Fin N) ∈ Finset.univ.erase k₀ := by simp [k₀, Fin.ext_iff]
    have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase k₀, m j / ‖q j - q k₀‖ ^ α :=
      Finset.sum_pos (fun j hj ↦ div_pos (hm j)
        (Real.rpow_pos_of_pos (hcf.norm_sub_pos (Finset.ne_of_mem_erase hj)) α)) ⟨_, hk₁_mem⟩
    have htwo_lam : ∑ j ∈ Finset.univ.erase k₀, m j / ‖q j - q k₀‖ ^ α = 2 * lam / α :=
      sum_div_rpow_eq_two_mul_div_of_unit_sphere hcf hq_norm k₀ (heq k₀)
    have hlam_pos : 0 < lam := by
      have htwo_pos : 0 < 2 * lam := (div_pos_iff_of_pos_right hα).mp (htwo_lam ▸ hsum_pos)
      linarith
    have hsum_mom : ∑ k, m k • (powerLawGrad α m q k + lam • q k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hgrad k, smul_zero]
    rw [Finset.sum_congr rfl (fun k _ ↦ smul_add (m k) _ _), Finset.sum_add_distrib,
      sum_smul_powerLawGrad, zero_add] at hsum_mom
    have hpull_lam : (∑ k, m k • (lam • q k)) = lam • ∑ k, m k • q k := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_comm (m k) lam (q k)
    rw [hpull_lam] at hsum_mom
    have hmom_zero : ∑ k, m k • q k = 0 := (smul_eq_zero.mp hsum_mom).resolve_left hlam_pos.ne'
    have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
    have hbary : barycenter m q = 0 := (barycenter_eq_zero_iff hM).mpr hmom_zero
    refine ⟨zero_lt_one, fun k ↦ by rw [dist_zero_right, hq_norm k], hbary, hcf, fun k ↦ ?_⟩
    rw [hbary, sub_zero]; exact hgrad k

end UnitSphereAutoCentering

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **$N = 1$ impossibility**: for a single positive mass, no configuration is a centered
cospherical power-law central configuration because $c_0 = c(m, q) = q_0$ forces $R = 0$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_fin_one {α : ℝ} {m : Fin 1 → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin 1 → E} :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  rintro ⟨c₀, R, _, h⟩
  have hc₀ : c₀ = q 0 := by
    rw [← h.barycenter_eq, barycenter_def, totalMass_def, Fin.sum_univ_one, Fin.sum_univ_one,
      inv_smul_smul₀ (hm 0).ne']
  have hR0 : R = 0 := by rw [← h.dist_eq 0, hc₀, dist_self]
  exact h.radius_pos.ne' hR0

/-- Explicit antipodal two-body witness: for any nonzero vector $v \in E \setminus \{0\}$, mass
$m_0 \in \mathbb{R}$, and exponent $\alpha \in \mathbb{R}$, equal masses $m = (m_0, m_0)$ at
$![v, -v]$ form a centered cospherical $\alpha$-power-law central configuration with center $0$,
radius $\|v\|$, and multiplier $2 \alpha m_0 / (2 \|v\|)^{\alpha + 2}$. -/
theorem isCenteredCosphericalPowerLawCentralConfigWith_pair_neg_self {v : E} (hv : v ≠ 0)
    (m₀ α : ℝ) :
    IsCenteredCosphericalPowerLawCentralConfigWith α (fun _ : Fin 2 ↦ m₀) ![v, -v] 0 ‖v‖
      (2 * α * m₀ / (2 * ‖v‖) ^ (α + 2)) := by
  set m : Fin 2 → ℝ := fun _ ↦ m₀
  set q : Fin 2 → E := ![v, -v]
  have hq0 : q 0 = v := rfl
  have hq1 : q 1 = -v := rfl
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdiff01 : q 0 - q 1 = (2 : ℝ) • v := by rw [hq0, hq1]; module
  have hdiff10 : q 1 - q 0 = -((2 : ℝ) • v) := by rw [hq0, hq1]; module
  have hnorm01 : ‖q 0 - q 1‖ = 2 * ‖v‖ := by
    rw [hdiff01, norm_smul, Real.norm_of_nonneg zero_le_two]
  have hnorm10 : ‖q 1 - q 0‖ = 2 * ‖v‖ := by rw [norm_sub_rev, hnorm01]
  have hbary : barycenter m q = 0 := by rw [barycenter_def, Fin.sum_univ_two, hq0, hq1]; simp [m]
  have hcf : IsCollisionFree q := by
    refine isCollisionFree_iff.mpr (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨fun h ↦ absurd rfl h, fun _ heq ↦ ?_⟩, Fin.forall_fin_two.mpr
      ⟨fun _ heq ↦ ?_, fun h ↦ absurd rfl h⟩⟩)
    · have h0 : ‖q 0 - q 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm01, hv_pos]
    · have h0 : ‖q 1 - q 0‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm10, hv_pos]
  refine ⟨hv_pos, Fin.forall_fin_two.mpr ⟨by simp [hq0], by simp [hq1]⟩, hbary, hcf,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [powerLawGrad_apply_eq_sum_univ, Fin.sum_univ_two, sub_self, smul_zero, zero_add, hnorm01,
      hdiff10, hbary, sub_zero, hq0]
    change α • ((m₀ / (2 * ‖v‖) ^ (α + 2)) • -((2 : ℝ) • v)) +
      (2 * α * m₀ / (2 * ‖v‖) ^ (α + 2)) • v = 0
    module
  · rw [powerLawGrad_apply_eq_sum_univ, Fin.sum_univ_two, sub_self, smul_zero, add_zero, hnorm10,
      hdiff01, hbary, sub_zero, hq1]
    change α • ((m₀ / (2 * ‖v‖) ^ (α + 2)) • ((2 : ℝ) • v)) +
      (2 * α * m₀ / (2 * ‖v‖) ^ (α + 2)) • -v = 0
    module

/-- Equal masses $m = (m_0, m_0)$ at antipodal positions $![v, -v]$ ($v \ne 0$) form a centered
cospherical $\alpha$-power-law central configuration. -/
theorem isCenteredCosphericalPowerLawCentralConfig_pair_neg_self {v : E} (hv : v ≠ 0) {m₀ α : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfig α (fun _ : Fin 2 ↦ m₀) ![v, -v] :=
  (isCenteredCosphericalPowerLawCentralConfigWith_pair_neg_self hv m₀ α)
    |>.isCenteredCosphericalPowerLawCentralConfig

/-- **Unequal-mass $N = 2$ impossibility**: if $m_0, m_1 > 0$ and $m_0 \ne m_1$, no two-body
configuration is a centered cospherical power-law central configuration because barycentric
centering forces $m_0 \|q_0 - c_0\| = m_1 \|q_1 - c_0\|$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_fin_two_of_ne {α : ℝ} {m : Fin 2 → ℝ}
    (hm₀ : 0 < m 0) (hm₁ : 0 < m 1) (hne : m 0 ≠ m 1) {q : Fin 2 → E} :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  rintro ⟨c₀, R, _, h⟩
  have hM : totalMass m ≠ 0 := by rw [totalMass_def, Fin.sum_univ_two]; linarith
  have hsum := sum_smul_sub_barycenter hM q
  rw [h.barycenter_eq, Fin.sum_univ_two] at hsum
  have heq_vec : m 0 • (q 0 - c₀) = -(m 1 • (q 1 - c₀)) := eq_neg_of_add_eq_zero_left hsum
  have hnorm := congr_arg norm heq_vec
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hm₀.le, Real.norm_of_nonneg hm₁.le,
    ← dist_eq_norm, ← dist_eq_norm, h.dist_eq 0, h.dist_eq 1] at hnorm
  exact hne (mul_right_cancel₀ h.radius_pos.ne' hnorm)

/-- Non-vacuity witness: every nontrivial real normed space admits a positive-mass two-body
centered cospherical $\alpha$-power-law central configuration for every $\alpha \in \mathbb{R}$. -/
theorem exists_isCenteredCosphericalPowerLawCentralConfig_fin_two [Nontrivial E] (α : ℝ) :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E),
      (∀ k, 0 < m k) ∧ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ 1, ![v, -v], fun _ ↦ zero_lt_one,
    isCenteredCosphericalPowerLawCentralConfig_pair_neg_self hv⟩

end Witnesses

end Dynamics
