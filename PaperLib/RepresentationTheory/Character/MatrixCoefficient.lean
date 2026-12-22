module

public import PaperLib.RepresentationTheory.Character.GroupFourier

import Mathlib.Algebra.Order.Chebyshev

/-!
# Matrix-Coefficient Amplification and Schur's $L^2$ Identity

Opposite distributions, symmetric probability distributions, symmetrized alternating convolution
powers, uniform subgroup measures, Schur's matrix-coefficient $L^2$ identity, and matrix-coefficient
amplification for quasirandom unitary representations on finite groups.

## Main declarations

- `TauCeti.groupOpp`, `TauCeti.IsSymmetricProb`, `TauCeti.symGroupConvPow`,
  `TauCeti.uniformSubgroupProb`: opposite distribution, symmetric probability distributions (with
  nontrivial witnesses), symmetrized convolution powers, and uniform subgroup measures.
- `TauCeti.unitary_inner_of_norm`, `TauCeti.schur_matrix_coeff_l2`: unitary polarization and
  Schur's matrix-coefficient $L^2$ identity.
- `TauCeti.forall_finrank_le_of_isIrreducible_iff`, `TauCeti.sum_norm_inner_le_of_min_irrep_dim`,
  `TauCeti.matrix_coeff_avg_sq_le`, `TauCeti.matrix_coeff_avg_le`,
  `TauCeti.matrix_coeff_avg_le_of_norm_eq_one`: quasirandomness characterization and
  matrix-coefficient amplification bound for all powers of two $2^k$.
-/

public section

open scoped BigOperators InnerProductSpace

namespace TauCeti

/-! ### 1. Opposite Distribution, Symmetry, and Symmetrized Convolution Powers -/

section GroupOppAndSymmetry

/-- The opposite function $f^\circ(x) = f(x^{-1})$ on a type with inversion. -/
def groupOpp {G R : Type*} [Inv G] (f : G → R) : G → R := fun x ↦ f x⁻¹

/-- Unfolding formula for `TauCeti.groupOpp`. -/
theorem groupOpp_def {G R : Type*} [Inv G] (f : G → R) : groupOpp f = fun x ↦ f x⁻¹ := (rfl)

@[simp, grind =] theorem groupOpp_apply {G R : Type*} [Inv G] (f : G → R) (x : G) :
    groupOpp f x = f x⁻¹ := (rfl)

@[simp, grind =] theorem groupOpp_groupOpp {G R : Type*} [InvolutiveInv G] (f : G → R) :
    groupOpp (groupOpp f) = f := by funext x; simp [groupOpp_apply]

section Group
variable {G : Type*} [Group G] [Fintype G]

/-- Inversion reverses finite-group convolution: $(f \star g)^\circ = g^\circ \star f^\circ$. -/
theorem groupOpp_groupConv {R : Type*} [CommSemiring R] (f g : G → R) :
    groupOpp (groupConv f g) = groupConv (groupOpp g) (groupOpp f) := by
  funext x; rw [groupOpp_apply, groupConv_apply, groupConv_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y ↦ ?_
  simp only [Equiv.coe_mulLeft, groupOpp_apply, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  rw [mul_comm]

/-- The opposite of a probability distribution is a probability distribution. -/
theorem isProbDist_groupOpp {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    ProbabilityTheory.IsProbDist (groupOpp μ) := by
  simpa [groupOpp_def] using hμ.comp_equiv (Equiv.inv G)

/-- A probability distribution $\mu : G \to \mathbb{R}$ is symmetric if $\mu(x^{-1}) = \mu(x)$ for
all $x \in G$. -/
def IsSymmetricProb (μ : G → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist μ ∧ ∀ x : G, μ x⁻¹ = μ x

/-- Unfolding formula for `TauCeti.IsSymmetricProb`. -/
theorem isSymmetricProb_def (μ : G → ℝ) :
    IsSymmetricProb μ = (ProbabilityTheory.IsProbDist μ ∧ ∀ x : G, μ x⁻¹ = μ x) := (rfl)

@[simp, grind =] theorem isSymmetricProb_iff {μ : G → ℝ} :
    IsSymmetricProb μ ↔ ProbabilityTheory.IsProbDist μ ∧ ∀ x : G, μ x⁻¹ = μ x := (Iff.rfl)

/-- Underlying probability distribution witness of `TauCeti.IsSymmetricProb`. -/
theorem IsSymmetricProb.isProbDist {μ : G → ℝ} (hμ : IsSymmetricProb μ) :
    ProbabilityTheory.IsProbDist μ := hμ.1

/-- Inversion invariance of a symmetric probability distribution. -/
theorem IsSymmetricProb.inv_eq {μ : G → ℝ} (hμ : IsSymmetricProb μ) (x : G) : μ x⁻¹ = μ x := hμ.2 x

/-- The opposite distribution of a symmetric probability distribution equals itself. -/
theorem IsSymmetricProb.groupOpp_eq {μ : G → ℝ} (hμ : IsSymmetricProb μ) :
    groupOpp μ = μ := funext hμ.2

/-- For any probability distribution $\mu$, $\mu^\circ \star \mu$ is symmetric. -/
theorem isSymmetricProb_groupConv_groupOpp_self {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    IsSymmetricProb (groupConv (groupOpp μ) μ) :=
  ⟨isProbDist_groupConv (isProbDist_groupOpp hμ) hμ, fun x ↦ by
    simpa [groupOpp_apply, groupOpp_groupOpp] using congrFun (groupOpp_groupConv (groupOpp μ) μ) x⟩

/-- For any probability distribution $\mu$, $\mu \star \mu^\circ$ is symmetric. -/
theorem isSymmetricProb_groupConv_self_groupOpp {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    IsSymmetricProb (groupConv μ (groupOpp μ)) :=
  ⟨isProbDist_groupConv hμ (isProbDist_groupOpp hμ), fun x ↦ by
    simpa [groupOpp_apply, groupOpp_groupOpp] using congrFun (groupOpp_groupConv μ (groupOpp μ)) x⟩

/-- Self-convolution preserves `TauCeti.IsSymmetricProb`. -/
theorem isSymmetricProb_groupConv_self {μ : G → ℝ} (hμ : IsSymmetricProb μ) :
    IsSymmetricProb (groupConv μ μ) := by
  simpa [hμ.groupOpp_eq] using isSymmetricProb_groupConv_groupOpp_self hμ.isProbDist
end Group

/-- Nontrivial positive witness for `TauCeti.IsSymmetricProb`. -/
theorem exists_nontrivial_isSymmetricProb :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G) (μ : G → ℝ),
      IsSymmetricProb μ :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance,
    uniformProb (Multiplicative (ZMod 3)), isProbDist_uniformProb,
    fun _ ↦ by simp [uniformProb_apply]⟩

/-- Nontrivial negative witness for `TauCeti.IsSymmetricProb`. -/
theorem exists_nontrivial_not_isSymmetricProb :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G) (μ : G → ℝ),
      ProbabilityTheory.IsProbDist μ ∧ ¬ IsSymmetricProb μ := by
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance,
    Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℝ),
    ProbabilityTheory.isProbDist_pi_single _, fun h ↦ ?_⟩
  have h1 := h.inv_eq (Multiplicative.ofAdd (1 : ZMod 3))
  have hne : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 3) := by decide
  simp [Pi.single_eq_of_ne hne] at h1

end GroupOppAndSymmetry

section SymGroupConvPow
variable {G R : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Symmetrized alternating convolution powers $f^{(n)}$ on $G$: $f^{(0)} = \delta_1$,
$f^{(1)} = f^\circ$, $f^{(2m+1)} = f^{(2m)} \star f^\circ$, $f^{(2m+2)} = f^{(2m+1)} \star f$. -/
def symGroupConvPow [Semiring R] (f : G → R) : ℕ → G → R
  | 0 => Pi.single 1 1
  | n + 1 => if Even (n + 1) then groupConv (symGroupConvPow f n) f
             else groupConv (symGroupConvPow f n) (groupOpp f)

@[simp, grind =] theorem symGroupConvPow_zero [Semiring R] (f : G → R) :
    symGroupConvPow f 0 = Pi.single 1 1 := (rfl)

@[simp, grind =] theorem symGroupConvPow_one [Semiring R] (f : G → R) :
    symGroupConvPow f 1 = groupOpp f := by simp [symGroupConvPow]

@[simp, grind =] theorem symGroupConvPow_two [Semiring R] (f : G → R) :
    symGroupConvPow f 2 = groupConv (groupOpp f) f := by simp [symGroupConvPow]

/-- Odd-index recurrence $f^{(2m + 1)} = f^{(2m)} \star f^\circ$. -/
theorem symGroupConvPow_two_mul_add_one [Semiring R] (f : G → R) (m : ℕ) :
    symGroupConvPow f (2 * m + 1) = groupConv (symGroupConvPow f (2 * m)) (groupOpp f) := by
  simp [symGroupConvPow]

/-- Even-index recurrence $f^{(2m + 2)} = f^{(2m + 1)} \star f$. -/
theorem symGroupConvPow_two_mul_add_two [Semiring R] (f : G → R) (m : ℕ) :
    symGroupConvPow f (2 * m + 2) = groupConv (symGroupConvPow f (2 * m + 1)) f := by
  have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
  simp [symGroupConvPow, heven]

/-- Even symmetrized powers equal ordinary convolution powers of $f^\circ \star f$. -/
theorem symGroupConvPow_two_mul [Semiring R] (f : G → R) (m : ℕ) :
    symGroupConvPow f (2 * m) = groupConvPow (groupConv (groupOpp f) f) m := by
  induction m with
  | zero => simp [symGroupConvPow_zero, groupConvPow_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, symGroupConvPow_two_mul_add_two,
      symGroupConvPow_two_mul_add_one, ih, groupConv_assoc, groupConvPow_add, groupConvPow_one]

/-- Doubling identity for power-of-two symmetrized convolution powers ($k \ge 1$). -/
theorem symGroupConvPow_two_pow_succ [Semiring R] (f : G → R) {k : ℕ} (hk : 1 ≤ k) :
    symGroupConvPow f (2 ^ (k + 1)) =
      groupConv (symGroupConvPow f (2 ^ k)) (symGroupConvPow f (2 ^ k)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 ^ (1 + j + 1) = 2 * (2 ^ j + 2 ^ j) by ring, symGroupConvPow_two_mul,
    groupConvPow_add, ← symGroupConvPow_two_mul,
    show 2 * 2 ^ j = 2 ^ (1 + j) by rw [pow_add, pow_one]]

/-- Every symmetrized convolution power of a probability distribution is a probability dist. -/
theorem isProbDist_symGroupConvPow {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (n : ℕ) :
    ProbabilityTheory.IsProbDist (symGroupConvPow μ n) := by
  induction n with
  | zero => simpa [symGroupConvPow_zero] using ProbabilityTheory.isProbDist_pi_single (1 : G)
  | succ n ih =>
    unfold symGroupConvPow; split_ifs
    exacts [isProbDist_groupConv ih hμ, isProbDist_groupConv ih (isProbDist_groupOpp hμ)]

/-- Every even symmetrized convolution power $\mu^{(2m)}$ is symmetric. -/
theorem isSymmetricProb_symGroupConvPow_two_mul {μ : G → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (m : ℕ) :
    IsSymmetricProb (symGroupConvPow μ (2 * m)) := by
  rw [symGroupConvPow_two_mul]
  let ν := groupConv (groupOpp μ) μ
  have hν : IsSymmetricProb ν := isSymmetricProb_groupConv_groupOpp_self hμ
  induction m with
  | zero =>
    refine ⟨by simpa [groupConvPow_zero] using ProbabilityTheory.isProbDist_pi_single (1 : G),
      fun x ↦ ?_⟩
    rw [groupConvPow_zero]; by_cases hx : x = 1
    · subst hx; simp
    · simp [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne (inv_ne_one.mpr hx)]
  | succ m ih =>
    refine ⟨isProbDist_groupConvPow hν.isProbDist (m + 1), fun x ↦ ?_⟩
    have h1 := congrFun (groupOpp_groupConv ν (groupConvPow ν m)) x
    rw [groupOpp_apply, hν.groupOpp_eq, ih.groupOpp_eq] at h1
    have hcomm : groupConv (groupConvPow ν m) ν = groupConv ν (groupConvPow ν m) := by
      have hm1 := groupConvPow_add ν m 1; have h1m := groupConvPow_add ν 1 m
      rw [groupConvPow_one] at hm1 h1m; rw [← hm1, ← h1m, add_comm]
    rw [groupConvPow_succ, h1, hcomm]

/-- Every power-of-two symmetrized convolution power $\mu^{(2^k)}$ ($k \ge 1$) has the form
$\sigma^\circ \star \sigma$ for a probability distribution $\sigma$. -/
theorem exists_groupConv_groupOpp_self_symGroupConvPow_two_pow {μ : G → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ σ : G → ℝ, ProbabilityTheory.IsProbDist σ ∧
      symGroupConvPow μ (2 ^ k) = groupConv (groupOpp σ) σ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases j with
  | zero => exact ⟨μ, hμ, by simp⟩
  | succ j =>
    refine ⟨symGroupConvPow μ (2 ^ (1 + j)), isProbDist_symGroupConvPow hμ _, ?_⟩
    have hsym : IsSymmetricProb (symGroupConvPow μ (2 ^ (1 + j))) := by
      rw [show 2 ^ (1 + j) = 2 * 2 ^ j by rw [pow_add, pow_one]]
      exact isSymmetricProb_symGroupConvPow_two_mul hμ _
    rw [hsym.groupOpp_eq, show 1 + (j + 1) = (1 + j) + 1 by omega,
      symGroupConvPow_two_pow_succ μ (by omega)]
end SymGroupConvPow

section UniformSubgroupProb

/-- Uniform probability measure $\mu_H(x) = |H|^{-1} \mathbf{1}_{x \in H}$ on a subgroup $H$. -/
noncomputable def uniformSubgroupProb {G : Type*} [Group G] (H : Subgroup G) : G → ℝ :=
  Set.indicator (H : Set G) fun _ ↦ (Nat.card H : ℝ)⁻¹

/-- Unfolding formula for `TauCeti.uniformSubgroupProb`. -/
theorem uniformSubgroupProb_def {G : Type*} [Group G] (H : Subgroup G) :
    uniformSubgroupProb H = Set.indicator (H : Set G) fun _ ↦ (Nat.card H : ℝ)⁻¹ := (rfl)

@[simp, grind =] theorem uniformSubgroupProb_apply {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    uniformSubgroupProb H x = Set.indicator (H : Set G) (fun _ ↦ (Nat.card H : ℝ)⁻¹) x := (rfl)

@[simp, grind =] theorem uniformSubgroupProb_top {G : Type*} [Group G] [Fintype G] :
    uniformSubgroupProb (⊤ : Subgroup G) = uniformProb G := by
  funext x; simp [uniformSubgroupProb_apply, uniformProb_apply, Nat.card_eq_fintype_card]

/-- `TauCeti.uniformSubgroupProb H` is a symmetric probability distribution on a finite group. -/
theorem isSymmetricProb_uniformSubgroupProb {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    IsSymmetricProb (uniformSubgroupProb H) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Finset.univ.filter fun x : G ↦ x ∈ H).card = Fintype.card H :=
    (Fintype.card_subtype _).symm
  refine ⟨ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) x, ?_⟩,
    fun x ↦ by simp [uniformSubgroupProb_apply, Set.indicator_apply]⟩
  simp only [uniformSubgroupProb_apply, Set.indicator_apply, SetLike.mem_coe,
    Nat.card_eq_fintype_card, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, hcard, mul_inv_cancel₀ hpos.ne']

/-- `TauCeti.uniformSubgroupProb H` is a probability distribution on a finite group. -/
theorem isProbDist_uniformSubgroupProb {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    ProbabilityTheory.IsProbDist (uniformSubgroupProb H) :=
  (isSymmetricProb_uniformSubgroupProb H).isProbDist

end UniformSubgroupProb

/-! ### 2. Schur's Matrix-Coefficient $L^2$ Identity -/

section SchurMatrixCoeff

/-- A norm-preserving complex linear representation preserves the Hermitian inner product. -/
theorem unitary_inner_of_norm {G V : Type*} [Monoid G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) (hnorm : ∀ g v, ‖ρ g v‖ = ‖v‖) :
    ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ := fun g u v ↦
  (LinearIsometry.mk (ρ g) (hnorm g)).inner_map_map u v

/-- **Schur's matrix-coefficient $L^2$ identity**: for a finite-dimensional irreducible unitary
complex representation $\psi$ of $G$ and all $v, w \in V$,
$|G|^{-1} \sum_{x \in G} |\langle v, \psi(x) w \rangle|^2 =
(\dim_{\mathbb{C}} V)^{-1} \|v\|^2 \|w\|^2$. -/
theorem schur_matrix_coeff_l2 {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ψ : Representation ℂ G V) [ψ.IsIrreducible]
    (hunit : ∀ g u v, ⟪ψ g u, ψ g v⟫_ℂ = ⟪u, v⟫_ℂ) (v w : V) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖⟪v, ψ x w⟫_ℂ‖ ^ 2 =
      (Module.finrank ℂ V : ℝ)⁻¹ * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ V
  let M : G → Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℂ :=
    fun x a c ↦ LinearMap.toMatrix b.toBasis b.toBasis (ψ x) a c
  have hM : ∀ x a c, M x a c = ⟪b a, ψ x (b c)⟫_ℂ := fun x a c ↦ by
    simp [M, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hinner : ∀ x : G, ⟪v, ψ x w⟫_ℂ =
      ∑ a, ∑ c, star ⟪b a, v⟫_ℂ * ⟪b c, w⟫_ℂ * M x a c := fun x ↦ by
    conv_lhs => rw [← b.sum_repr' v, ← b.sum_repr' w]
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def, hM]; ring
  have horth : ∀ a c b' d,
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, M x a c * star (M x b' d) =
        if a = b' ∧ c = d then (Module.finrank ℂ V : ℂ)⁻¹ else 0 := fun a c b' d ↦ by
    simpa [M] using schur_orthogonality_matrix_entry_unitary (ι := Unit) (V := fun _ ↦ V)
      (κ := fun _ ↦ Fin (Module.finrank ℂ V)) (fun _ ↦ ψ)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hunit) (fun _ ↦ b)
      (i := ()) (j := ()) a c b' d
  have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj']
  let coeff := fun a c ↦ star ⟪b a, v⟫_ℂ * ⟪b c, w⟫_ℂ
  have hprod : ∀ x : G, ⟪v, ψ x w⟫_ℂ * star ⟪v, ψ x w⟫_ℂ =
      ∑ p : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
        ∑ q : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
          (coeff p.1 p.2 * star (coeff q.1 q.2)) * (M x p.1 p.2 * star (M x q.1 q.2)) := fun x ↦ by
    rw [hinner x, ← Fintype.sum_prod_type', star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [star_mul']; ring
  have hC : ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖⟪v, ψ x w⟫_ℂ‖ ^ 2 : ℂ) =
      ((Module.finrank ℂ V : ℝ)⁻¹ * ‖v‖ ^ 2 * ‖w‖ ^ 2 : ℂ) := by
    have hlhs : ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖⟪v, ψ x w⟫_ℂ‖ ^ 2 : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ⟪v, ψ x w⟫_ℂ * star ⟪v, ψ x w⟫_ℂ := by
      push_cast; congr 1; exact Finset.sum_congr rfl fun x _ ↦ hnorm _
    rw [hlhs]; simp_rw [hprod]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap : ∀ p : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
        ∑ x : G, ∑ q : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
          (Fintype.card G : ℂ)⁻¹ *
            (coeff p.1 p.2 * star (coeff q.1 q.2) * (M x p.1 p.2 * star (M x q.1 q.2))) =
          ∑ q : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
            coeff p.1 p.2 * star (coeff q.1 q.2) *
              ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, M x p.1 p.2 * star (M x q.1 q.2)) := fun p ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hswap, horth]
    have hdiag : ∀ p : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
        ∑ q : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
          coeff p.1 p.2 * star (coeff q.1 q.2) *
            (if p.1 = q.1 ∧ p.2 = q.2 then (Module.finrank ℂ V : ℂ)⁻¹ else 0) =
          (Module.finrank ℂ V : ℂ)⁻¹ *
            ((⟪b p.1, v⟫_ℂ * star ⟪b p.1, v⟫_ℂ) * (⟪b p.2, w⟫_ℂ * star ⟪b p.2, w⟫_ℂ)) := fun p ↦ by
      rw [Finset.sum_eq_single p]
      · simp only [and_self, ↓reduceIte, coeff, star_mul', star_star]; ring
      · intro q _ hqp
        simp [show ¬ (p.1 = q.1 ∧ p.2 = q.2) from fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1.symm h2.symm)]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    simp_rw [hdiag, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hparse : ∀ u : V, (∑ a, ⟪b a, u⟫_ℂ * star ⟪b a, u⟫_ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
      rw [← b.sum_sq_norm_inner_right u]; push_cast
      exact Finset.sum_congr rfl fun a _ ↦ (hnorm _).symm
    rw [hparse v, hparse w]; push_cast; ring
  exact Complex.ofReal_injective (by simpa using hC)

end SchurMatrixCoeff

/-! ### 3. Quasirandomness and Matrix-Coefficient Amplification -/

section MatrixCoeffAmplification

/-- Every irreducible subrepresentation of a finite-dimensional representation $\rho$ has dimension
at least $D$ iff every nonzero subrepresentation has dimension at least $D$. -/
theorem forall_finrank_le_of_isIrreducible_iff {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (D : ℝ) :
    (∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible →
        D ≤ (Module.finrank k S.toSubmodule : ℝ)) ↔
      (∀ S : Subrepresentation ρ, S ≠ ⊥ → D ≤ (Module.finrank k S.toSubmodule : ℝ)) := by
  refine ⟨fun h S hS ↦ ?_, fun h S hSirr ↦ h S fun hbot ↦ ?_⟩
  · obtain ⟨T, hTS, hTatom⟩ := Representation.exists_isAtom_le hS
    exact (h T (Representation.isIrreducible_toRepresentation_of_isAtom hTatom)).trans
      (Nat.cast_le.mpr
        (Submodule.finrank_mono (Subrepresentation.toSubmodule_le_toSubmodule.mpr hTS)))
  · have : Nontrivial S.toSubmodule := hSirr.nontrivial
    obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : S.toSubmodule)
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hx
    exact hne (Subtype.ext hx)

private lemma sum_norm_inner_le_of_min_irrep_dim_aux {H : Type*} [Group H] [Fintype H]
    {D : ℝ} (hD : 0 < D) :
    ∀ n : ℕ, ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), Module.finrank ℂ V = n →
      (∀ h u v, ⟪ρ h u, ρ h v⟫_ℂ = ⟪u, v⟫_ℂ) →
      (∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible →
        D ≤ (Module.finrank ℂ S.toSubmodule : ℝ)) →
      ∀ v w : V, (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v, ρ x w⟫_ℂ‖ ≤
        D ^ (-(1 / 2 : ℝ)) * ‖v‖ * ‖w‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ρ hdim hunit hmin v w
    by_cases hn0 : n = 0
    · subst hn0; have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      simp [Subsingleton.elim v 0]
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
      obtain ⟨S, _, hSirr⟩ := Representation.exists_isIrreducible_subrepresentation ρ
      have hSpos : 0 < Module.finrank ℂ S.toSubmodule := hSirr.finrank_pos
      let T : Subrepresentation ρ :=
        { toSubmodule := S.toSubmoduleᗮ
          apply_mem_toSubmodule := fun g x hx u hu ↦ by
            have h1 := hunit g⁻¹ u (ρ g x)
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
            rw [← h1]; exact hx (ρ g⁻¹ u) (S.apply_mem_toSubmodule g⁻¹ hu) }
      have hTdim : Module.finrank ℂ T.toSubmodule < n := by
        have := Submodule.finrank_add_finrank_orthogonal S.toSubmodule
        change Module.finrank ℂ S.toSubmoduleᗮ < n; omega
      let v₁ : S.toSubmodule :=
        ⟨S.toSubmodule.starProjection v, Submodule.starProjection_apply_mem _ v⟩
      let v₂ : T.toSubmodule :=
        ⟨S.toSubmoduleᗮ.starProjection v, Submodule.starProjection_apply_mem _ v⟩
      let w₁ : S.toSubmodule :=
        ⟨S.toSubmodule.starProjection w, Submodule.starProjection_apply_mem _ w⟩
      let w₂ : T.toSubmodule :=
        ⟨S.toSubmoduleᗮ.starProjection w, Submodule.starProjection_apply_mem _ w⟩
      have hv : v = (v₁ : V) + (v₂ : V) :=
        (S.toSubmodule.starProjection_add_starProjection_orthogonal v).symm
      have hw : w = (w₁ : V) + (w₂ : V) :=
        (S.toSubmodule.starProjection_add_starProjection_orthogonal w).symm
      have hv_norm : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
        simpa [← hv, ← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (v₁ : V) (v₂ : V) (v₂.property (v₁ : V) v₁.property)
      have hw_norm : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
        simpa [← hw, ← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (w₁ : V) (w₂ : V) (w₂.property (w₁ : V) w₁.property)
      have hsplit : ∀ x : H, ⟪v, ρ x w⟫_ℂ =
          ⟪v₁, S.toRepresentation x w₁⟫_ℂ + ⟪v₂, T.toRepresentation x w₂⟫_ℂ := fun x ↦ by
        have h12 : ⟪(v₁ : V), ρ x (w₂ : V)⟫_ℂ = 0 :=
            T.apply_mem_toSubmodule x w₂.property (v₁ : V) v₁.property
        have h21 : ⟪(v₂ : V), ρ x (w₁ : V)⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp (v₂.property (ρ x (w₁ : V)) (S.apply_mem_toSubmodule x w₁.property))
        conv_lhs => rw [hv, hw]
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, h12, h21, add_zero, zero_add]
        rfl
      have hterm1 : (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v₁, S.toRepresentation x w₁⟫_ℂ‖ ≤
          D ^ (-(1 / 2 : ℝ)) * ‖v₁‖ * ‖w₁‖ := by
        have hHpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun x : H ↦ ‖⟪v₁, S.toRepresentation x w₁⟫_ℂ‖)
        simp only [Finset.card_univ] at hcs
        have hl2 := schur_matrix_coeff_l2 S.toRepresentation (fun g a b ↦ hunit g a b) v₁ w₁
        have hinv : (Module.finrank ℂ S.toSubmodule : ℝ)⁻¹ ≤ D⁻¹ := inv_anti₀ hD (hmin S hSirr)
        have hsq : ((Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v₁, S.toRepresentation x w₁⟫_ℂ‖) ^ 2 ≤
            (D ^ (-(1 / 2 : ℝ)) * ‖v₁‖ * ‖w₁‖) ^ 2 := by
          have h1 : ((Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v₁, S.toRepresentation x w₁⟫_ℂ‖) ^ 2 ≤
              (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v₁, S.toRepresentation x w₁⟫_ℂ‖ ^ 2 := by
            rw [mul_pow, sq (Fintype.card H : ℝ)⁻¹, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((inv_mul_le_iff₀ hHpos).mpr (by simpa [mul_comm] using hcs))
              (inv_nonneg.mpr hHpos.le)
          have h2 : (D ^ (-(1 / 2 : ℝ)) * ‖v₁‖ * ‖w₁‖) ^ 2 = D⁻¹ * ‖v₁‖ ^ 2 * ‖w₁‖ ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (D ^ (-(1 / 2 : ℝ))) 2,
              ← Real.rpow_mul hD.le]; norm_num [Real.rpow_neg_one]
          rw [h2]; exact h1.trans (hl2.le.trans (by
            simpa [mul_assoc] using
              mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ ‖v₁‖ ^ 2 * ‖w₁‖ ^ 2)))
        exact le_of_sq_le_sq hsq (by positivity)
      have hminT : ∀ U : Subrepresentation T.toRepresentation, U.toRepresentation.IsIrreducible →
          D ≤ (Module.finrank ℂ U.toSubmodule : ℝ) := fun U hUirr ↦ by
        let U' : Subrepresentation ρ :=
          { toSubmodule := U.toSubmodule.map T.toSubmodule.subtype
            apply_mem_toSubmodule := by
              rintro g _ ⟨u, hu, rfl⟩
              exact ⟨T.toRepresentation g u, U.apply_mem_toSubmodule g hu, rfl⟩ }
        let e : U.toSubmodule ≃ₗ[ℂ] U'.toSubmodule :=
          (LinearEquiv.ofInjective (T.toSubmodule.subtype.comp U.toSubmodule.subtype)
            (Subtype.val_injective.comp Subtype.val_injective)).trans
            (LinearEquiv.ofEq _ _ (by ext x; simp [U', Submodule.mem_map]))
        rw [e.finrank_eq]
        exact hmin U'
          (Representation.isIrreducible_of_linearEquiv e (fun _ _ ↦ Subtype.ext rfl) hUirr)
      have hterm2 := ih _ hTdim T.toRepresentation rfl (fun g a b ↦ hunit g a b) hminT v₂ w₂
      have htri : (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v, ρ x w⟫_ℂ‖ ≤
          (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v₁, S.toRepresentation x w₁⟫_ℂ‖ +
            (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v₂, T.toRepresentation x w₂⟫_ℂ‖ := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ ↦ by rw [hsplit x]; exact norm_add_le _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hcomb : ‖v₁‖ * ‖w₁‖ + ‖v₂‖ * ‖w₂‖ ≤ ‖v‖ * ‖w‖ := by
        have hsq : (‖v₁‖ * ‖w₁‖ + ‖v₂‖ * ‖w₂‖) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
          rw [mul_pow, hv_norm, hw_norm]; nlinarith [sq_nonneg (‖v₁‖ * ‖w₂‖ - ‖v₂‖ * ‖w₁‖)]
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg v) (norm_nonneg w))
      have hDnn : 0 ≤ D ^ (-(1 / 2 : ℝ)) := by positivity
      calc
        (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v, ρ x w⟫_ℂ‖
            ≤ D ^ (-(1 / 2 : ℝ)) * (‖v₁‖ * ‖w₁‖ + ‖v₂‖ * ‖w₂‖) := by linarith
        _ ≤ D ^ (-(1 / 2 : ℝ)) * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hcomb hDnn
        _ = D ^ (-(1 / 2 : ℝ)) * ‖v‖ * ‖w‖ := by ring

/-- **Uniform average of matrix coefficients in a quasirandom unitary representation**: if every
irreducible subrepresentation of $\rho$ has dimension at least $D > 0$, then
$|H|^{-1} \sum_{x \in H} |\langle v, \rho(x) w \rangle| \le D^{-1/2}\|v\|\,\|w\|$. -/
theorem sum_norm_inner_le_of_min_irrep_dim {H V : Type*} [Group H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (hunit : ∀ h u v, ⟪ρ h u, ρ h v⟫_ℂ = ⟪u, v⟫_ℂ)
    {D : ℝ} (hD : 0 < D)
    (hdim : ∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible →
      D ≤ (Module.finrank ℂ S.toSubmodule : ℝ)) (v w : V) :
    (Fintype.card H : ℝ)⁻¹ * ∑ x : H, ‖⟪v, ρ x w⟫_ℂ‖ ≤ D ^ (-(1 / 2 : ℝ)) * ‖v‖ * ‖w‖ :=
  sum_norm_inner_le_of_min_irrep_dim_aux hD (Module.finrank ℂ V) ρ rfl hunit hdim v w

/-- **Cauchy–Schwarz squaring step for matrix coefficients**:
$(\sum_x |\langle v, \rho(x) w \rangle|\,\mu(x))^2 \le
\|v\|^2 \sum_x |\langle w, \rho(x) w \rangle|\,(\mu^\circ \star \mu)(x)$. -/
theorem matrix_coeff_avg_sq_le {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (v w : V) :
    (∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x) ^ 2 ≤
      ‖v‖ ^ 2 * ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * groupConv (groupOpp μ) μ x := by
  classical
  let c : G → ℂ := fun x ↦
    if ⟪v, ρ x w⟫_ℂ = 0 then 0 else star ⟪v, ρ x w⟫_ℂ / (‖⟪v, ρ x w⟫_ℂ‖ : ℂ)
  have hc_norm : ∀ x : G, ‖c x‖ ≤ 1 := fun x ↦ by
    dsimp only [c]; split_ifs with h0
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ x : G, c x * ⟪v, ρ x w⟫_ℂ = (‖⟪v, ρ x w⟫_ℂ‖ : ℂ) := fun x ↦ by
    dsimp only [c]; split_ifs with h0
    · simp [h0]
    · have hne : (‖⟪v, ρ x w⟫_ℂ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
  let u : V := ∑ x : G, (c x * (μ x : ℂ)) • ρ x w
  have hvu : ⟪v, u⟫_ℂ = ((∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x : ℝ) : ℂ) := by
    simp only [u, inner_sum, inner_smul_right, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_right_comm, hc_mul x]
  have hη_nn : 0 ≤ ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (norm_nonneg _) (hμ.nonneg x)
  have hcs : ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x ≤ ‖v‖ * ‖u‖ := by
    rw [show ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x = ‖⟪v, u⟫_ℂ‖ by
      rw [hvu, Complex.norm_real, Real.norm_of_nonneg hη_nn]]
    exact norm_inner_le_norm v u
  have hu_sq : ‖u‖ ^ 2 ≤ ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * groupConv (groupOpp μ) μ x := by
    have hu_inner : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg u)]
    rw [← hu_inner]
    have hexp : ⟪u, u⟫_ℂ = ∑ x : G, ∑ y : G,
        (star (c x) * c y * ((μ x * μ y : ℝ) : ℂ)) * ⟪w, ρ (x⁻¹ * y) w⟫_ℂ := by
      dsimp only [u]; rw [sum_inner]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, star_mul', Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
      have huxy : ⟪ρ x w, ρ y w⟫_ℂ = ⟪w, ρ (x⁻¹ * y) w⟫_ℂ := by
        have h1 := hunit x⁻¹ (ρ x w) (ρ y w)
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
          ← mul_apply_eq_comp, ← map_mul] at h1
        exact h1.symm
      rw [huxy]; ring
    rw [hexp]
    calc
      ‖∑ x : G, ∑ y : G, (star (c x) * c y * ((μ x * μ y : ℝ) : ℂ)) * ⟪w, ρ (x⁻¹ * y) w⟫_ℂ‖
          ≤ ∑ x : G, ∑ y : G,
              ‖(star (c x) * c y * ((μ x * μ y : ℝ) : ℂ)) * ⟪w, ρ (x⁻¹ * y) w⟫_ℂ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ x : G, ∑ y : G, μ x * μ y * ‖⟪w, ρ (x⁻¹ * y) w⟫_ℂ‖ := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            simp only [norm_mul, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (hμ.nonneg x) (hμ.nonneg y))]
            have hcc : ‖c x‖ * ‖c y‖ ≤ 1 := by
              nlinarith [hc_norm x, hc_norm y, norm_nonneg (c x), norm_nonneg (c y)]
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcc
              (mul_nonneg (mul_nonneg (hμ.nonneg x) (hμ.nonneg y)) (norm_nonneg _))
      _ = ∑ z : G, ‖⟪w, ρ z w⟫_ℂ‖ * groupConv (groupOpp μ) μ z := by
            have h1 : ∑ x : G, ∑ y : G, μ x * μ y * ‖⟪w, ρ (x⁻¹ * y) w⟫_ℂ‖ =
                ∑ x : G, ∑ z : G, μ x * μ (x * z) * ‖⟪w, ρ z w⟫_ℂ‖ :=
              Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y ↦ by
                simp [Equiv.coe_mulLeft, mul_inv_cancel_left]
            rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [groupConv_apply, Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ ?_
            simp only [Equiv.inv_apply, groupOpp_apply, inv_inv]; ring
  calc
    (∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x) ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hη_nn hcs 2
    _ ≤ ‖v‖ ^ 2 * ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * groupConv (groupOpp μ) μ x :=
      mul_le_mul_of_nonneg_left hu_sq (sq_nonneg _)

private lemma matrix_coeff_avg_pow_le {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (v w : V) (j : ℕ) :
    (∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x) ^ (2 ^ (j + 1)) ≤
      ‖v‖ ^ (2 ^ (j + 1)) * ‖w‖ ^ (2 ^ (j + 1) - 2) *
        ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * symGroupConvPow μ (2 ^ (j + 1)) x := by
  induction j with
  | zero => simpa [symGroupConvPow_two] using matrix_coeff_avg_sq_le ρ hunit hμ v w
  | succ j ih =>
    have hη_nn : 0 ≤ ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (norm_nonneg _) (hμ.nonneg x)
    have hsq := pow_le_pow_left₀ (pow_nonneg hη_nn _) ih 2
    rw [← pow_mul, ← pow_succ] at hsq
    have hge : 1 ≤ j + 1 := Nat.succ_pos j
    have hsym : IsSymmetricProb (symGroupConvPow μ (2 ^ (j + 1))) := by
      rw [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ', mul_comm]]
      exact isSymmetricProb_symGroupConvPow_two_mul hμ _
    have hstep := matrix_coeff_avg_sq_le ρ hunit hsym.isProbDist w w
    rw [hsym.groupOpp_eq, ← symGroupConvPow_two_pow_succ μ hge] at hstep
    have h2ge : 2 ≤ 2 ^ (j + 1) := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
    have hexp : 2 * (2 ^ (j + 1) - 2) + 2 = 2 ^ (j + 2) - 2 := by
      have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
      omega
    calc
      (∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x) ^ (2 ^ (j + 2))
          ≤ (‖v‖ ^ (2 ^ (j + 1))) ^ 2 * (‖w‖ ^ (2 ^ (j + 1) - 2)) ^ 2 *
              (∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * symGroupConvPow μ (2 ^ (j + 1)) x) ^ 2 := by
            simpa [mul_pow] using hsq
      _ ≤ ‖v‖ ^ (2 ^ (j + 2)) * ‖w‖ ^ (2 * (2 ^ (j + 1) - 2)) *
            (‖w‖ ^ 2 * ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * symGroupConvPow μ (2 ^ (j + 2)) x) := by
            rw [← pow_mul, ← pow_succ, ← pow_mul, mul_comm (2 ^ (j + 1) - 2) 2]
            exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ‖v‖ ^ (2 ^ (j + 2)) * ‖w‖ ^ (2 ^ (j + 2) - 2) *
            ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * symGroupConvPow μ (2 ^ (j + 2)) x := by
            rw [← hexp, pow_add]; ring

/-- **Matrix-coefficient amplification bound for quasirandom unitary representations**: if
$\mu^{(2^k)} \le K\,\mu_H$ pointwise and every irreducible $H$-subrepresentation of $\rho|_H$ has
dimension at least $D > 0$, then
$\sum_{x \in G} |\langle v, \rho(x) w \rangle|\,\mu(x) \le
K^{1/2^k}\,D^{-1/(2 \cdot 2^k)}\,\|v\|\,\|w\|$. -/
theorem matrix_coeff_avg_le {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (H : Subgroup G)
    {K D : ℝ} (hD : 0 < D) (k : ℕ)
    (hbound : ∀ x : G, symGroupConvPow μ (2 ^ k) x ≤ K * uniformSubgroupProb H x)
    (hdim : ∀ S : Subrepresentation (ρ.comp H.subtype), S.toRepresentation.IsIrreducible →
      D ≤ (Module.finrank ℂ S.toSubmodule : ℝ)) (v w : V) :
    ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x ≤
      K ^ (1 / (2 ^ k : ℝ)) * D ^ (-(1 / (2 * (2 ^ k : ℝ)))) * ‖v‖ * ‖w‖ := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (by
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hbound x
    rwa [(isProbDist_symGroupConvPow hμ (2 ^ k)).sum_eq_one, ← Finset.mul_sum,
      (isProbDist_uniformSubgroupProb H).sum_eq_one, mul_one] at hle)
  have hHavg : ∀ a b : V, ∑ x : G, ‖⟪a, ρ x b⟫_ℂ‖ * uniformSubgroupProb H x ≤
      D ^ (-(1 / 2 : ℝ)) * ‖a‖ * ‖b‖ := fun a b ↦ by
    have hsub : ∑ x : G, ‖⟪a, ρ x b⟫_ℂ‖ * uniformSubgroupProb H x =
        (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ‖⟪a, (ρ.comp H.subtype) h b⟫_ℂ‖ := by
      have hsum : ∑ h : H, ‖⟪a, (ρ.comp H.subtype) h b⟫_ℂ‖ =
          ∑ x ∈ Finset.univ.filter (· ∈ H), ‖⟪a, ρ x b⟫_ℂ‖ :=
        Finset.sum_bij (fun h _ ↦ (h : G))
          (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.property⟩)
          (fun _ _ _ _ eq ↦ Subtype.ext eq)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [uniformSubgroupProb_apply, Set.indicator_apply, SetLike.mem_coe,
        Nat.card_eq_fintype_card]
      split_ifs <;> simp [mul_comm]
    rw [hsub]
    exact sum_norm_inner_le_of_min_irrep_dim (ρ.comp H.subtype)
      (fun h u₁ u₂ ↦ hunit h u₁ u₂) hD hdim a b
  cases k with
  | zero =>
    have hμle : ∀ x : G, μ x ≤ K * uniformSubgroupProb H x := fun x ↦ by
      have hx := hbound x⁻¹
      rwa [pow_zero, symGroupConvPow_one, groupOpp_apply, inv_inv,
        (isSymmetricProb_uniformSubgroupProb H).inv_eq] at hx
    have h1 : ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x ≤
        K * ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * uniformSubgroupProb H x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ by
        have := mul_le_mul_of_nonneg_left (hμle x) (norm_nonneg ⟪v, ρ x w⟫_ℂ); linarith
    simpa [pow_zero, mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left (hHavg v w) hKpos.le)
  | succ j =>
    let m : ℕ := 2 ^ (j + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hη_nn : 0 ≤ ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (norm_nonneg _) (hμ.nonneg x)
    have hstep1 : ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * symGroupConvPow μ m x ≤
        K * (D ^ (-(1 / 2 : ℝ)) * ‖w‖ * ‖w‖) := by
      calc
        ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * symGroupConvPow μ m x
            ≤ ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * (K * uniformSubgroupProb H x) :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
        _ = K * ∑ x : G, ‖⟪w, ρ x w⟫_ℂ‖ * uniformSubgroupProb H x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ K * (D ^ (-(1 / 2 : ℝ)) * ‖w‖ * ‖w‖) := mul_le_mul_of_nonneg_left (hHavg w w) hKpos.le
    have h2le : 2 ≤ m := by
      simpa [m] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_pos j)
    have hmain : (∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x) ^ m ≤
        K * D ^ (-(1 / 2 : ℝ)) * (‖v‖ * ‖w‖) ^ m := by
      calc
        (∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x) ^ m
            ≤ ‖v‖ ^ m * ‖w‖ ^ (m - 2) * (K * (D ^ (-(1 / 2 : ℝ)) * ‖w‖ * ‖w‖)) :=
              (matrix_coeff_avg_pow_le ρ hunit hμ v w j).trans
                (mul_le_mul_of_nonneg_left hstep1 (by positivity))
        _ = K * D ^ (-(1 / 2 : ℝ)) * (‖v‖ ^ m * (‖w‖ ^ (m - 2) * ‖w‖ ^ 2)) := by ring
        _ = K * D ^ (-(1 / 2 : ℝ)) * (‖v‖ * ‖w‖) ^ m := by
              rw [← pow_add, Nat.sub_add_cancel h2le, mul_pow]
    have hrpow := Real.rpow_le_rpow (pow_nonneg hη_nn m) hmain (inv_nonneg.mpr hm_pos.le)
    have hvw_nn : 0 ≤ ‖v‖ * ‖w‖ := by positivity
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hη_nn, mul_inv_cancel₀ hm_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (pow_nonneg hvw_nn m),
      Real.mul_rpow hKpos.le (by positivity), ← Real.rpow_mul hD.le,
      ← Real.rpow_natCast (‖v‖ * ‖w‖) m, ← Real.rpow_mul hvw_nn, mul_inv_cancel₀ hm_pos.ne',
      Real.rpow_one] at hrpow
    have hDexp : -(1 / 2 : ℝ) * (m : ℝ)⁻¹ = -(1 / (2 * (2 ^ (j + 1) : ℝ))) := by
      simp only [m, Nat.cast_pow, Nat.cast_ofNat]; ring
    have hKexp : (m : ℝ)⁻¹ = 1 / (2 ^ (j + 1) : ℝ) := by
      simp only [m, Nat.cast_pow, Nat.cast_ofNat, one_div]
    rw [hDexp, hKexp] at hrpow; linarith

/-- Unit-vector specialization of `TauCeti.matrix_coeff_avg_le`. -/
theorem matrix_coeff_avg_le_of_norm_eq_one {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {μ : G → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (H : Subgroup G)
    {K D : ℝ} (hD : 0 < D) (k : ℕ)
    (hbound : ∀ x : G, symGroupConvPow μ (2 ^ k) x ≤ K * uniformSubgroupProb H x)
    (hdim : ∀ S : Subrepresentation (ρ.comp H.subtype), S.toRepresentation.IsIrreducible →
      D ≤ (Module.finrank ℂ S.toSubmodule : ℝ)) {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∑ x : G, ‖⟪v, ρ x w⟫_ℂ‖ * μ x ≤
      K ^ (1 / (2 ^ k : ℝ)) * D ^ (-(1 / (2 * (2 ^ k : ℝ)))) := by
  simpa [hv, hw] using matrix_coeff_avg_le ρ hunit hμ H hD k hbound hdim v w

end MatrixCoeffAmplification

end TauCeti
