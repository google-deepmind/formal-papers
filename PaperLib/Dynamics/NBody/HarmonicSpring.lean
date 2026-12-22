module

public import PaperLib.Dynamics.NBody.Conservation
public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pairwise Hookean Spring Systems and Normal-Mode Brake Orbits

Spectral normal-mode theory for pairwise quadratic Hooke spring $N$-body systems on the
center-of-mass subspace `Dynamics.centerOfMassSubspace` of an arbitrary real inner-product space,
together with standing-wave periodic normal-mode brake trajectories.

## Main declarations

- `Dynamics.pairwiseSpringPotential`, `Dynamics.pairwiseSpringOp`,
  `Dynamics.hasFDerivAt_pairwiseSpringPotential`, `Dynamics.sum_smul_pairwiseSpringOp`,
  `Dynamics.pairwiseSpringOp_mem_centerOfMassSubspace`, `Dynamics.massInner_pairwiseSpringOp`,
  `Dynamics.massInner_pairwiseSpringOp_comm`, `Dynamics.massInner_pairwiseSpringOp_self_pos`,
  `Dynamics.pairwiseSpringOp_ne_nonpos_smul`,
  `Dynamics.pairwiseSpringOp_eq_smul_of_offDiag_const`,
  `Dynamics.pairwiseSpringOp_eq_smul_of_const`,
  `Dynamics.exists_orthonormal_eigenbasis_pairwiseSpringOp_centerOfMassSubspace`,
  `Dynamics.exists_eigenbasis_pairwiseSpringOp_centerOfMassSubspace`: pairwise Hooke spring
  potential, mass-weighted stiffness operator, Fréchet gradient identity, mass-metric symmetry,
  strict positive definiteness and absence of nonpositive eigenvalues on the center-of-mass
  subspace, closed-form uniform-spring eigenvalue, and finite-dimensional spectral eigenbasis with
  strictly positive modal frequencies.
- `Dynamics.harmonicModeOrbit`, `Dynamics.hasDerivAt_harmonicModeOrbit`,
  `Dynamics.deriv_harmonicModeOrbit_zero`, `Dynamics.hasDerivAt_deriv_harmonicModeOrbit`,
  `Dynamics.periodic_harmonicModeOrbit`, `Dynamics.not_periodic_harmonicModeOrbit_of_mem_Ioo`,
  `Dynamics.harmonicModeOrbit_pi_div`, `Dynamics.harmonicModeOrbit_pi_div_two_mul`:
  standing-wave normal-mode brake trajectories, minimal positive period $2\pi / \omega$,
  half-period inversion, and quarter-period total collision at the origin.

## References

* Richard Montgomery, *Dropping Bodies*, arXiv:2207.02582 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Pairwise quadratic Hooke spring potential and stiffness operator -/

section PairwiseSpringPotential

private lemma sum_add_swap_filter_lt {N : ℕ} (F : Fin N → Fin N → ℝ) :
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
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext b
  simp [ne_comm]

section Seminormed

variable {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]

/-- Pairwise quadratic Hooke spring potential
$V_k(q) = \sum_{a < b} k_{ab} \|q_a - q_b\|^2$ on an $N$-body configuration space. -/
noncomputable def pairwiseSpringPotential (k : Fin N → Fin N → ℝ) (q : Fin N → E) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    k p.1 p.2 * ‖q p.1 - q p.2‖ ^ 2

/-- Definitional equality for `Dynamics.pairwiseSpringPotential`. -/
lemma pairwiseSpringPotential_def (k : Fin N → Fin N → ℝ) (q : Fin N → E) :
    pairwiseSpringPotential k q =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        k p.1 p.2 * ‖q p.1 - q p.2‖ ^ 2 := by rfl

@[simp, grind =]
lemma pairwiseSpringPotential_zero (k : Fin N → Fin N → ℝ) :
    pairwiseSpringPotential k (0 : Fin N → E) = 0 := by simp [pairwiseSpringPotential_def]

@[simp, grind =]
lemma pairwiseSpringPotential_zero_spring (q : Fin N → E) :
    pairwiseSpringPotential 0 q = 0 := by simp [pairwiseSpringPotential_def]

@[simp, grind =]
lemma pairwiseSpringPotential_function_const (k : Fin N → Fin N → ℝ) (c : E) :
    pairwiseSpringPotential k (Function.const (Fin N) c) = 0 := by
  simp [pairwiseSpringPotential_def]

/-- Evaluation of `Dynamics.pairwiseSpringPotential` on a spatially constant configuration. -/
lemma pairwiseSpringPotential_const (k : Fin N → Fin N → ℝ) (c : E) :
    pairwiseSpringPotential k (fun _ ↦ c) = 0 :=
  pairwiseSpringPotential_function_const k c

@[simp, grind =]
lemma pairwiseSpringPotential_neg (k : Fin N → Fin N → ℝ) (q : Fin N → E) :
    pairwiseSpringPotential k (-q) = pairwiseSpringPotential k q := by
  rw [pairwiseSpringPotential_def, pairwiseSpringPotential_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hn : ‖(-q) p.1 - (-q) p.2‖ = ‖q p.1 - q p.2‖ := by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub (q p.2) (q p.1), sub_neg_eq_add, neg_add_eq_sub,
      norm_neg]
  rw [hn]

@[simp, grind =]
lemma pairwiseSpringPotential_add_function_const (k : Fin N → Fin N → ℝ) (q : Fin N → E) (c : E) :
    pairwiseSpringPotential k (q + Function.const (Fin N) c) = pairwiseSpringPotential k q := by
  rw [pairwiseSpringPotential_def, pairwiseSpringPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [add_sub_add_right_eq_sub]

/-- Translation invariance of `Dynamics.pairwiseSpringPotential`. -/
lemma pairwiseSpringPotential_add_const (k : Fin N → Fin N → ℝ) (q : Fin N → E) (c : E) :
    pairwiseSpringPotential k (fun a ↦ q a + c) = pairwiseSpringPotential k q :=
  pairwiseSpringPotential_add_function_const k q c

/-- Double-sum representation $2 V_k(q) = \sum_{a, b} k_{ab} \|q_a - q_b\|^2$ for symmetric spring
constants. -/
theorem two_mul_pairwiseSpringPotential_eq_sum {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (q : Fin N → E) :
    2 * pairwiseSpringPotential k q = ∑ a, ∑ b, k a b * ‖q a - q b‖ ^ 2 := by
  have hdouble : 2 * pairwiseSpringPotential k q =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (k p.1 p.2 * ‖q p.1 - q p.2‖ ^ 2 + k p.2 p.1 * ‖q p.2 - q p.1‖ ^ 2) := by
    rw [pairwiseSpringPotential_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hk p.2 p.1, norm_sub_rev (q p.2) (q p.1), two_mul]
  rw [hdouble, sum_add_swap_filter_lt (fun a b ↦ k a b * ‖q a - q b‖ ^ 2)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, norm_zero]
  ring

/-- Permutation invariance of `Dynamics.pairwiseSpringPotential` for symmetric spring constants. -/
theorem pairwiseSpringPotential_comp_equiv {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (σ : Fin N ≃ Fin N) (q : Fin N → E) :
    pairwiseSpringPotential (fun a b ↦ k (σ a) (σ b)) (q ∘ σ) = pairwiseSpringPotential k q := by
  have hkσ : ∀ a b, k (σ a) (σ b) = k (σ b) (σ a) := fun a b ↦ hk (σ a) (σ b)
  have h2 : 2 * pairwiseSpringPotential (fun a b ↦ k (σ a) (σ b)) (q ∘ σ) =
      2 * pairwiseSpringPotential k q := by
    rw [two_mul_pairwiseSpringPotential_eq_sum hkσ, two_mul_pairwiseSpringPotential_eq_sum hk]
    refine Equiv.sum_comp σ (fun a ↦ ∑ b, k a b * ‖q a - q b‖ ^ 2) |>.symm.trans ?_ |> Eq.symm
    exact Finset.sum_congr rfl fun a _ ↦
      (Equiv.sum_comp σ (fun b ↦ k (σ a) b * ‖q (σ a) - q b‖ ^ 2)).symm
  linarith

@[simp, grind =]
lemma pairwiseSpringPotential_function_const_comp_equiv (κ : ℝ) (σ : Fin N ≃ Fin N)
    (q : Fin N → E) :
    pairwiseSpringPotential (Function.const (Fin N) (Function.const (Fin N) κ)) (q ∘ σ) =
      pairwiseSpringPotential (Function.const (Fin N) (Function.const (Fin N) κ)) q :=
  pairwiseSpringPotential_comp_equiv (k := Function.const (Fin N) (Function.const (Fin N) κ))
    (fun _ _ ↦ rfl) σ q

/-- Permutation invariance of `Dynamics.pairwiseSpringPotential` for uniform spring constant
$\kappa$. -/
lemma pairwiseSpringPotential_const_comp_equiv (κ : ℝ) (σ : Fin N ≃ Fin N) (q : Fin N → E) :
    pairwiseSpringPotential (fun _ _ ↦ κ) (q ∘ σ) = pairwiseSpringPotential (fun _ _ ↦ κ) q :=
  pairwiseSpringPotential_function_const_comp_equiv κ σ q

end Seminormed

@[simp, grind =]
lemma pairwiseSpringPotential_smul {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (k : Fin N → Fin N → ℝ) (r : ℝ) (q : Fin N → E) :
    pairwiseSpringPotential k (r • q) = r ^ 2 * pairwiseSpringPotential k q := by
  rw [pairwiseSpringPotential_def, pairwiseSpringPotential_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  ring_nf
  rw [sq_abs]
  ring

@[simp, grind =]
lemma pairwiseSpringPotential_comp_linearIsometry {N : ℕ} {F E : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [SeminormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →ₗᵢ[ℝ] E)
    (k : Fin N → Fin N → ℝ) (q : Fin N → F) :
    pairwiseSpringPotential k (ι ∘ q) = pairwiseSpringPotential k q := by
  rw [pairwiseSpringPotential_def, pairwiseSpringPotential_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← map_sub, ι.norm_map]

end PairwiseSpringPotential

section PairwiseSpringOp

section NormedSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mass-weighted Hooke stiffness continuous linear operator $A_{m,k}$ on $\mathrm{Fin}\, N \to E$,
given componentwise by $(A_{m,k} q)_a = (2 / m_a) \sum_{b \ne a} k_{ab} (q_a - q_b)$. -/
noncomputable def pairwiseSpringOp (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ) :
    (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun a ↦
    (2 / m a) • ∑ b ∈ Finset.univ.erase a,
      k a b • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) a -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) b)

/-- Definitional equality for `Dynamics.pairwiseSpringOp`. -/
lemma pairwiseSpringOp_def (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ) :
    pairwiseSpringOp (E := E) m k =
      ContinuousLinearMap.pi fun a ↦
        (2 / m a) • ∑ b ∈ Finset.univ.erase a,
          k a b • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) a -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) b) := by rfl

@[simp, grind =]
lemma pairwiseSpringOp_apply (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    pairwiseSpringOp m k q a =
      (2 / m a) • ∑ b ∈ Finset.univ.erase a, k a b • (q a - q b) := by
  simp [pairwiseSpringOp_def]

@[simp, grind =]
lemma pairwiseSpringOp_function_const (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ) (c : E) :
    pairwiseSpringOp m k (Function.const (Fin N) c) = 0 := by ext a; simp

/-- `Dynamics.pairwiseSpringOp` annihilates spatially constant configurations. -/
lemma pairwiseSpringOp_const (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ) (c : E) :
    pairwiseSpringOp m k (fun _ ↦ c) = 0 :=
  pairwiseSpringOp_function_const m k c

@[simp, grind =]
lemma pairwiseSpringOp_add_function_const (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ)
    (q : Fin N → E) (c : E) :
    pairwiseSpringOp m k (q + Function.const (Fin N) c) = pairwiseSpringOp m k q := by
  rw [map_add, pairwiseSpringOp_function_const, add_zero]

/-- Translation invariance of `Dynamics.pairwiseSpringOp`. -/
lemma pairwiseSpringOp_add_const (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ) (q : Fin N → E) (c : E) :
    pairwiseSpringOp m k (fun a ↦ q a + c) = pairwiseSpringOp m k q :=
  pairwiseSpringOp_add_function_const m k q c

/-- Permutation equivariance of `Dynamics.pairwiseSpringOp`. -/
lemma pairwiseSpringOp_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (k : Fin N → Fin N → ℝ)
    (q : Fin N → E) :
    pairwiseSpringOp (m ∘ σ) (fun a b ↦ k (σ a) (σ b)) (q ∘ σ) = pairwiseSpringOp m k q ∘ σ := by
  ext a
  simp only [pairwiseSpringOp_apply, Function.comp_apply]
  congr 1
  refine Finset.sum_bij (fun b _ ↦ σ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun c hc ↦ ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
    exact σ.injective.ne hb
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
    exact fun h ↦ hc (by rw [← h, σ.apply_symm_apply])

/-- **Newton's third law for Hooke springs**: for symmetric spring constants and nonzero masses,
the mass-weighted sum of `Dynamics.pairwiseSpringOp` vanishes identically. -/
theorem sum_smul_pairwiseSpringOp {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (hm : ∀ a, m a ≠ 0) (q : Fin N → E) :
    ∑ a, m a • pairwiseSpringOp m k q a = 0 := by
  let F : Fin N → Fin N → E := fun a b ↦ (2 * k a b) • (q a - q b)
  have hdiag : ∀ a, F a a = 0 := fun a ↦ by simp [F]
  have hskew : ∀ a b, F b a = -F a b := fun a b ↦ by
    dsimp only [F]; rw [hk b a, ← neg_sub (q a) (q b), smul_neg]
  have hrewrite : (∑ a, m a • pairwiseSpringOp m k q a) = ∑ a, ∑ b, F a b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pairwiseSpringOp_apply, smul_smul, mul_div_cancel₀ _ (hm a), Finset.smul_sum]
    have herase : (∑ b ∈ Finset.univ.erase a, (2 : ℝ) • k a b • (q a - q b)) =
        ∑ b ∈ Finset.univ.erase a, F a b :=
      Finset.sum_congr rfl fun b _ ↦ smul_smul 2 (k a b) (q a - q b)
    rw [herase, ← add_zero (∑ b ∈ Finset.univ.erase a, F a b), ← hdiag a, add_comm,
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
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- For symmetric spring constants and nonzero masses, `Dynamics.pairwiseSpringOp` maps every
configuration (and hence `Dynamics.centerOfMassSubspace` into itself) into
`Dynamics.centerOfMassSubspace`. -/
theorem pairwiseSpringOp_mem_centerOfMassSubspace {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (hm : ∀ a, m a ≠ 0) (q : Fin N → E) :
    pairwiseSpringOp m k q ∈ centerOfMassSubspace m E :=
  mem_centerOfMassSubspace_iff.mpr (sum_smul_pairwiseSpringOp hk hm q)

/-- **Uniform-spring closed-form eigenvalue**: when all bodies have equal nonzero mass $m_0 \ne 0$
and all pairwise spring constants equal $\kappa$, `Dynamics.pairwiseSpringOp` acts on
`Dynamics.centerOfMassSubspace` as scalar multiplication by $2 N \kappa / m_0$. -/
theorem pairwiseSpringOp_eq_smul_of_const {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (κ : ℝ) {q : Fin N → E}
    (hq : q ∈ centerOfMassSubspace (fun _ ↦ m₀) E) :
    pairwiseSpringOp (fun _ ↦ m₀) (fun _ _ ↦ κ) q = (2 * (N : ℝ) * κ / m₀) • q := by
  have hsum : ∑ b : Fin N, q b = 0 := by
    rw [mem_centerOfMassSubspace_iff, ← Finset.smul_sum] at hq
    exact (smul_eq_zero.mp hq).resolve_left hm₀
  ext a
  have herase : (∑ b ∈ Finset.univ.erase a, κ • (q a - q b)) = ∑ b : Fin N, κ • (q a - q b) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, smul_zero, zero_add]
  rw [pairwiseSpringOp_apply, Pi.smul_apply, herase, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hsum, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  ring

end NormedSpace

@[simp, grind =]
lemma pairwiseSpringOp_comp_linearIsometry {N : ℕ} {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ)
    (k : Fin N → Fin N → ℝ) (q : Fin N → F) :
    pairwiseSpringOp m k (ι ∘ q) = ι ∘ pairwiseSpringOp m k q := by
  ext a
  simp only [Function.comp_apply, pairwiseSpringOp_apply, map_smul, map_sum, map_sub]

end PairwiseSpringOp

/-! ### Mass-metric calculus, positivity, and spectral decomposition of `pairwiseSpringOp` -/

section PairwiseSpringInnerProduct

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise bilinear form identity for `Dynamics.pairwiseSpringOp` in the mass inner product:
$\langle A_{m,k} q, w \rangle_M = 2 \sum_{a < b} k_{ab} \langle q_a - q_b, w_a - w_b \rangle$. -/
theorem massInner_pairwiseSpringOp {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (hm : ∀ a, m a ≠ 0) (q w : Fin N → E) :
    massInner m (pairwiseSpringOp m k q) w =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        k p.1 p.2 * ⟪q p.1 - q p.2, w p.1 - w p.2⟫_ℝ := by
  rw [massInner_def]
  have hterm : (∑ a, m a * ⟪pairwiseSpringOp m k q a, w a⟫_ℝ) =
      ∑ a, ∑ b ∈ Finset.univ.erase a, 2 * k a b * ⟪q a - q b, w a⟫_ℝ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pairwiseSpringOp_apply, real_inner_smul_left, ← mul_assoc, mul_div_cancel₀ _ (hm a),
      sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_smul_left, mul_assoc]
  rw [hterm, ← sum_add_swap_filter_lt (fun a b ↦ 2 * k a b * ⟪q a - q b, w a⟫_ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hk p.2 p.1, ← neg_sub (q p.1) (q p.2), inner_neg_left, inner_sub_right]
  ring

/-- Symmetry of `Dynamics.pairwiseSpringOp` with respect to `Dynamics.massInner`. -/
theorem massInner_pairwiseSpringOp_comm {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (hm : ∀ a, m a ≠ 0) (q w : Fin N → E) :
    massInner m (pairwiseSpringOp m k q) w = massInner m q (pairwiseSpringOp m k w) := by
  rw [massInner_comm m q _, massInner_pairwiseSpringOp hk hm, massInner_pairwiseSpringOp hk hm]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm]

/-- Fréchet derivative of `Dynamics.pairwiseSpringPotential`: for symmetric spring constants and
nonzero masses, $dV_k(q)(\delta q) = \langle A_{m,k} q, \delta q \rangle_M$. -/
theorem hasFDerivAt_pairwiseSpringPotential {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hk : ∀ a b, k a b = k b a) (hm : ∀ a, m a ≠ 0) (q : Fin N → E) :
    HasFDerivAt (pairwiseSpringPotential k) (massInnerSL m (pairwiseSpringOp m k q)) q := by
  let projE := fun a : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) a
  have hpair : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      HasFDerivAt (fun y : Fin N → E ↦ k p.1 p.2 * ‖y p.1 - y p.2‖ ^ 2)
        ((2 * k p.1 p.2) • ((innerSL ℝ (q p.1 - q p.2)).comp (projE p.1 - projE p.2))) q := by
    intro p _
    have hsub : HasFDerivAt (fun y : Fin N → E ↦ y p.1 - y p.2) (projE p.1 - projE p.2) q :=
      (projE p.1 - projE p.2).hasFDerivAt
    have hsq := ((hasStrictFDerivAt_norm_sq (q p.1 - q p.2)).hasFDerivAt.comp q hsub).const_mul
      (k p.1 p.2)
    refine hsq.congr_fderiv ?_
    ext δq
    simp only [projE, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  refine (HasFDerivAt.sum hpair).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [pairwiseSpringPotential_def]) |>.congr_fderiv ?_
  ext δq
  simp only [projE, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, massInnerSL_apply,
    massInner_pairwiseSpringOp hk hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Strict positive definiteness on the center-of-mass subspace**: for strictly positive masses
and symmetric off-diagonally positive spring constants, every nonzero $q$ in
`Dynamics.centerOfMassSubspace` satisfies $\langle A_{m,k} q, q \rangle_M > 0$. -/
theorem massInner_pairwiseSpringOp_self_pos {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (hk_symm : ∀ a b, k a b = k b a)
    (hk_pos : ∀ a b, a ≠ b → 0 < k a b) {q : Fin N → E}
    (hq_mem : q ∈ centerOfMassSubspace m E) (hq_ne : q ≠ 0) :
    0 < massInner m (pairwiseSpringOp m k q) q := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin N, q a₀ ≠ 0 := Function.ne_iff.mp hq_ne
  have hdiff : ∃ b₀ : Fin N, q a₀ ≠ q b₀ := by
    by_contra hconst
    push Not at hconst
    have hsum : ∑ b : Fin N, m b • q b = (∑ b : Fin N, m b) • q a₀ := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [← hconst b]
    have hM_pos : 0 < ∑ b : Fin N, m b :=
      Finset.sum_pos (fun b _ ↦ hm b) ⟨a₀, Finset.mem_univ a₀⟩
    have hzero : (∑ b : Fin N, m b) • q a₀ = 0 := by
      rw [← hsum]; exact mem_centerOfMassSubspace_iff.mp hq_mem
    exact ha₀ ((smul_eq_zero.mp hzero).resolve_left hM_pos.ne')
  obtain ⟨b₀, hb₀⟩ := hdiff
  have hab₀ : a₀ ≠ b₀ := fun h ↦ hb₀ (congr_arg q h)
  let p₀ : Fin N × Fin N := if a₀ < b₀ then (a₀, b₀) else (b₀, a₀)
  have hp₀_lt : p₀.1 < p₀.2 := by
    rcases lt_or_gt_of_ne hab₀ with hlt | hgt
    · simp [p₀, hlt]
    · simp [p₀, lt_asymm hgt, hgt]
  have hp₀_sub : q p₀.1 - q p₀.2 ≠ 0 := by
    rcases lt_or_gt_of_ne hab₀ with hlt | hgt
    · simpa [p₀, hlt, sub_ne_zero] using hb₀
    · simpa [p₀, lt_asymm hgt, sub_ne_zero] using hb₀.symm
  rw [massInner_pairwiseSpringOp hk_symm (fun a ↦ (hm a).ne')]
  have hsum_pos : 0 < ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      k p.1 p.2 * ⟪q p.1 - q p.2, q p.1 - q p.2⟫_ℝ := by
    refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨p₀, by simp [hp₀_lt], ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact mul_nonneg (hk_pos p.1 p.2 (ne_of_lt hp)).le real_inner_self_nonneg
    · rw [real_inner_self_eq_norm_sq]
      exact mul_pos (hk_pos p₀.1 p₀.2 (ne_of_lt hp₀_lt)) (sq_pos_of_pos (norm_pos_iff.mpr hp₀_sub))
  linarith

/-- **Absence of nonpositive eigenvalues on the center-of-mass subspace**: for strictly positive
masses and symmetric off-diagonally positive spring constants, no nonzero vector in
`Dynamics.centerOfMassSubspace` satisfies $A_{m,k} q = \mu q$ with $\mu \le 0$. -/
theorem pairwiseSpringOp_ne_nonpos_smul {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (hk_symm : ∀ a b, k a b = k b a)
    (hk_pos : ∀ a b, a ≠ b → 0 < k a b) {q : Fin N → E}
    (hq_mem : q ∈ centerOfMassSubspace m E) (hq_ne : q ≠ 0) {μ : ℝ} (hμ : μ ≤ 0) :
    pairwiseSpringOp m k q ≠ μ • q := by
  intro heq
  have hpos := massInner_pairwiseSpringOp_self_pos hm hk_symm hk_pos hq_mem hq_ne
  rw [heq, massInner_smul_left, ← massNormSq_def] at hpos
  have hnonpos : μ * massNormSq m q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hμ (massNormSq_nonneg (fun a ↦ (hm a).le) q)
  linarith

end PairwiseSpringInnerProduct

section SpectralDecomposition

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Spectral normal-mode decomposition on the center-of-mass subspace**: when $E$ is
finite-dimensional, $m_a > 0$ for all $a$, and $k$ is symmetric with $k_{ab} > 0$ for $a \ne b$,
`Dynamics.centerOfMassSubspace` admits a linear basis of eigenvectors of `Dynamics.pairwiseSpringOp`
with strictly positive modal frequencies $\omega_i > 0$ satisfying $A_{m,k} b_i = \omega_i^2 b_i$.
-/
theorem exists_eigenbasis_pairwiseSpringOp_centerOfMassSubspace
    {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (hk_symm : ∀ a b, k a b = k b a)
    (hk_pos : ∀ a b, a ≠ b → 0 < k a b) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ (centerOfMassSubspace m E))) ℝ
          (centerOfMassSubspace m E))
      (ω : Fin (Module.finrank ℝ (centerOfMassSubspace m E)) → ℝ),
      (∀ i, 0 < ω i) ∧
        ∀ i, pairwiseSpringOp m k (b i : Fin N → E) = (ω i ^ 2) • (b i : Fin N → E) := by
  have hsqrt_ne : ∀ a, Real.sqrt (m a) ≠ 0 := fun a ↦ (Real.sqrt_pos.mpr (hm a)).ne'
  let D₀ : (Fin N → E) ≃ₗ[ℝ] (Fin N → E) :=
    { toFun := fun q a ↦ Real.sqrt (m a) • q a
      map_add' := fun q w ↦ by ext a; simp [smul_add]
      map_smul' := fun r q ↦ by ext a; exact smul_comm (Real.sqrt (m a)) r (q a)
      invFun := fun y a ↦ (Real.sqrt (m a))⁻¹ • y a
      left_inv := fun q ↦ by ext a; dsimp; rw [inv_smul_smul₀ (hsqrt_ne a)]
      right_inv := fun y ↦ by ext a; dsimp; rw [smul_inv_smul₀ (hsqrt_ne a)] }
  let D : (Fin N → E) ≃ₗ[ℝ] PiLp 2 (fun _ : Fin N ↦ E) :=
    D₀.trans (WithLp.linearEquiv 2 ℝ (Fin N → E)).symm
  have hD_inner : ∀ q w : Fin N → E, ⟪D q, D w⟫_ℝ = massInner m q w := by
    intro q w
    rw [PiLp.inner_apply, massInner_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ⟪Real.sqrt (m a) • q a, Real.sqrt (m a) • w a⟫_ℝ = m a * ⟪q a, w a⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, Real.sq_sqrt (hm a).le]
  let S := centerOfMassSubspace m E
  let W : Submodule ℝ (PiLp 2 (fun _ : Fin N ↦ E)) := S.map D.toLinearMap
  let eW : S ≃ₗ[ℝ] W := D.submoduleMap S
  have hW_fin : FiniteDimensional ℝ W := Module.Finite.equiv eW
  have hn : Module.finrank ℝ W = Module.finrank ℝ S := eW.symm.finrank_eq
  let A_S : S →ₗ[ℝ] S :=
    (pairwiseSpringOp m k).toLinearMap.restrict fun q _ ↦
      pairwiseSpringOp_mem_centerOfMassSubspace hk_symm (fun a ↦ (hm a).ne') q
  let B : W →ₗ[ℝ] W := eW.conj A_S
  have hB_coe : ∀ x : W, (B x : PiLp 2 (fun _ : Fin N ↦ E)) =
      D (pairwiseSpringOp m k (eW.symm x : Fin N → E)) := fun _ ↦ rfl
  have h_coe : ∀ x : W, (x : PiLp 2 (fun _ : Fin N ↦ E)) = D (eW.symm x : Fin N → E) := by
    intro x; simp [W, eW]
  have hB_symm : B.IsSymmetric := by
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hB_coe x, h_coe y, h_coe x, hB_coe y,
      hD_inner, hD_inner]
    exact massInner_pairwiseSpringOp_comm hk_symm (fun a ↦ (hm a).ne') _ _
  let u := hB_symm.eigenvectorBasis hn
  let lam := hB_symm.eigenvalues hn
  let b : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S := u.toBasis.map eW.symm
  have hb_eigen : ∀ i, pairwiseSpringOp m k (b i : Fin N → E) = lam i • (b i : Fin N → E) := by
    intro i
    have hu : B (u i) = lam i • u i := hB_symm.apply_eigenvectorBasis hn i
    have hAS : A_S (b i) = lam i • b i := by
      simpa [B, b, LinearEquiv.conj_apply] using congr_arg eW.symm hu
    exact congr_arg Subtype.val hAS
  have hlam_pos : ∀ i, 0 < lam i := by
    intro i
    by_contra hle
    push Not at hle
    have hbi_ne : (b i : Fin N → E) ≠ 0 := fun h ↦ b.ne_zero i (Subtype.ext h)
    exact pairwiseSpringOp_ne_nonpos_smul hm hk_symm hk_pos (b i).property hbi_ne hle (hb_eigen i)
  refine ⟨b, fun i ↦ Real.sqrt (lam i), fun i ↦ Real.sqrt_pos.mpr (hlam_pos i), fun i ↦ ?_⟩
  rw [Real.sq_sqrt (hlam_pos i).le]
  exact hb_eigen i

end SpectralDecomposition

/-! ### Normal-mode periodic brake trajectories -/

section HarmonicModeOrbit

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Standing-wave normal-mode brake trajectory $q(t) = \cos(\omega t) E_0$. -/
noncomputable def harmonicModeOrbit (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) : Fin N → E :=
  Real.cos (ω * t) • E₀

/-- Definitional equality for `Dynamics.harmonicModeOrbit`. -/
lemma harmonicModeOrbit_def (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) :
    harmonicModeOrbit ω E₀ t = Real.cos (ω * t) • E₀ := by rfl

@[simp, grind =]
lemma harmonicModeOrbit_apply (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) (a : Fin N) :
    harmonicModeOrbit ω E₀ t a = Real.cos (ω * t) • E₀ a := by rfl

@[simp, grind =]
lemma harmonicModeOrbit_zero_time (ω : ℝ) (E₀ : Fin N → E) :
    harmonicModeOrbit ω E₀ 0 = E₀ := by simp [harmonicModeOrbit_def]

@[simp, grind =]
lemma harmonicModeOrbit_zero_freq (E₀ : Fin N → E) (t : ℝ) :
    harmonicModeOrbit 0 E₀ t = E₀ := by simp [harmonicModeOrbit_def]

@[simp, grind =]
lemma harmonicModeOrbit_zero_mode (ω t : ℝ) :
    harmonicModeOrbit ω (0 : Fin N → E) t = 0 := by simp [harmonicModeOrbit_def]

@[simp, grind =]
lemma harmonicModeOrbit_neg_time (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) :
    harmonicModeOrbit ω E₀ (-t) = harmonicModeOrbit ω E₀ t := by
  simp [harmonicModeOrbit_def, mul_neg, Real.cos_neg]

lemma harmonicModeOrbit_mem_centerOfMassSubspace {m : Fin N → ℝ} (ω : ℝ) {E₀ : Fin N → E}
    (hE₀ : E₀ ∈ centerOfMassSubspace m E) (t : ℝ) :
    harmonicModeOrbit ω E₀ t ∈ centerOfMassSubspace m E :=
  (centerOfMassSubspace m E).smul_mem (Real.cos (ω * t)) hE₀

/-- Smoothness of `Dynamics.harmonicModeOrbit`. -/
theorem contDiff_harmonicModeOrbit (ω : ℝ) (E₀ : Fin N → E) :
    ContDiff ℝ (⊤ : ℕ∞) (harmonicModeOrbit ω E₀) :=
  (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const

/-- Time derivative of `Dynamics.harmonicModeOrbit`:
$q'(t) = -(\omega \sin(\omega t)) E_0$. -/
theorem hasDerivAt_harmonicModeOrbit (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) :
    HasDerivAt (harmonicModeOrbit ω E₀) ((-(ω * Real.sin (ω * t))) • E₀) t := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
  exact hcos.smul_const E₀

lemma deriv_harmonicModeOrbit (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) :
    deriv (harmonicModeOrbit ω E₀) t = (-(ω * Real.sin (ω * t))) • E₀ :=
  (hasDerivAt_harmonicModeOrbit ω E₀ t).deriv

/-- Brake initial condition $q'(0) = 0$ for `Dynamics.harmonicModeOrbit`. -/
@[simp, grind =]
theorem deriv_harmonicModeOrbit_zero (ω : ℝ) (E₀ : Fin N → E) :
    deriv (harmonicModeOrbit ω E₀) 0 = 0 := by simp [deriv_harmonicModeOrbit]

/-- Second derivative identity $q''(t) = -\omega^2 q(t)$ for `Dynamics.harmonicModeOrbit`. -/
theorem hasDerivAt_deriv_harmonicModeOrbit_smul (ω : ℝ) (E₀ : Fin N → E) (t : ℝ) :
    HasDerivAt (deriv (harmonicModeOrbit ω E₀)) (-(ω ^ 2) • harmonicModeOrbit ω E₀ t) t := by
  have hsin : HasDerivAt (fun s ↦ -(ω * Real.sin (ω * s))) (-(ω ^ 2 * Real.cos (ω * t))) t := by
    have h1 := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul ω
    exact h1.neg.congr_deriv (by ring)
  refine (hsin.smul_const E₀).congr_of_eventuallyEq
    (.of_forall fun s ↦ by dsimp; exact deriv_harmonicModeOrbit ω E₀ s) |>.congr_deriv ?_
  rw [harmonicModeOrbit_def, smul_smul, neg_mul]

/-- When $E_0$ is an eigenvector of `Dynamics.pairwiseSpringOp` with eigenvalue $\omega^2$,
`Dynamics.harmonicModeOrbit` solves the linear spring ODE $q''(t) = -A_{m,k} q(t)$ for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_harmonicModeOrbit {m : Fin N → ℝ} {k : Fin N → Fin N → ℝ}
    {ω : ℝ} {E₀ : Fin N → E} (hE₀ : pairwiseSpringOp m k E₀ = (ω ^ 2) • E₀) (t : ℝ) :
    HasDerivAt (deriv (harmonicModeOrbit ω E₀))
      (-pairwiseSpringOp m k (harmonicModeOrbit ω E₀ t)) t := by
  have hlin : -pairwiseSpringOp m k (harmonicModeOrbit ω E₀ t) =
      -(ω ^ 2) • harmonicModeOrbit ω E₀ t := by
    rw [harmonicModeOrbit_def, map_smul, hE₀, smul_comm, ← neg_smul]
  rw [hlin]
  exact hasDerivAt_deriv_harmonicModeOrbit_smul ω E₀ t

/-- Half-period spatial inversion $q(\pi / \omega) = -E_0$ for $\omega \ne 0$. -/
theorem harmonicModeOrbit_pi_div {ω : ℝ} (hω : ω ≠ 0) (E₀ : Fin N → E) :
    harmonicModeOrbit ω E₀ (Real.pi / ω) = -E₀ := by
  rw [harmonicModeOrbit_def, mul_div_cancel₀ _ hω, Real.cos_pi, neg_one_smul]

/-- Quarter-period total collision at the origin $q(\pi / (2\omega)) = 0$ for $\omega \ne 0$. -/
theorem harmonicModeOrbit_pi_div_two_mul {ω : ℝ} (hω : ω ≠ 0) (E₀ : Fin N → E) :
    harmonicModeOrbit ω E₀ (Real.pi / (2 * ω)) = 0 := by
  have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω]
  rw [harmonicModeOrbit_def, harg, Real.cos_pi_div_two, zero_smul]

/-- Periodicity of `Dynamics.harmonicModeOrbit` with period $2\pi / \omega$ for $\omega \ne 0$. -/
theorem periodic_harmonicModeOrbit {ω : ℝ} (hω : ω ≠ 0) (E₀ : Fin N → E) :
    Function.Periodic (harmonicModeOrbit ω E₀) (2 * Real.pi / ω) := by
  intro t
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hω]
  rw [harmonicModeOrbit_def, harmonicModeOrbit_def, harg, Real.cos_add_two_pi]

/-- **Minimal positive period** of `Dynamics.harmonicModeOrbit`: for $\omega > 0$ and $E_0 \ne 0$,
no $T' \in (0, 2\pi / \omega)$ is a period of `harmonicModeOrbit ω E₀`. -/
theorem not_periodic_harmonicModeOrbit_of_mem_Ioo {ω : ℝ} (hω : 0 < ω) {E₀ : Fin N → E}
    (hE₀ : E₀ ≠ 0) {T' : ℝ} (hT' : T' ∈ Set.Ioo 0 (2 * Real.pi / ω)) :
    ¬ Function.Periodic (harmonicModeOrbit ω E₀) T' := by
  intro hper
  have heval := hper 0
  rw [zero_add, harmonicModeOrbit_zero_time, harmonicModeOrbit_def] at heval
  have hsub : (Real.cos (ω * T') - 1) • E₀ = 0 := by rw [sub_smul, one_smul, heval, sub_self]
  have hcos : Real.cos (ω * T') = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hE₀)
  have hpos : 0 < ω * T' := mul_pos hω hT'.1
  have hlt : ω * T' < 2 * Real.pi := (lt_div_iff₀' hω).mp hT'.2
  have hzero : ω * T' = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp hcos
  exact hpos.ne' hzero

end HarmonicModeOrbit

end Dynamics
