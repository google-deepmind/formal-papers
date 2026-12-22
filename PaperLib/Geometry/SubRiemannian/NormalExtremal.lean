module

public import TauCeti.Geometry.Contact.Standard

/-!
# Sub-Riemannian Cometrics, Normal Extremals, Contact Non-Abnormality, and Martinet–Grushin Models

This module develops sub-Riemannian cometrics, horizontal gradients, Pontryagin normal Hamiltonian
trajectories, contact non-abnormality, and the canonical Montgomery–Martinet and Grushin models:

1. **Linear sub-Riemannian cometrics and Legendre–Fenchel control duality** (`LinearMap`):
   symmetric positive-semidefinite cometrics `β : Module.Dual ℝ V →ₗ[ℝ] V`
   (`LinearMap.IsSubRiemannianCometric`), finite frame cometrics `LinearMap.frameCometric`,
   cometric Cauchy–Schwarz, the three-way radical–annihilator equivalence, unconditional horizontal
   image `LinearMap.range (frameCometric v) = Submodule.span ℝ (Set.range v)`, minimal-norm control
   decomposition, uniqueness of optimal controls, and Legendre–Fenchel duality.
2. **Smooth horizontal gradients, kinetic Hamiltonians, and normal extremals** (`TauCeti`):
   horizontal subspaces `TauCeti.frameDistribution`, horizontal gradients `TauCeti.horizontalGrad`,
   kinetic Hamiltonians `TauCeti.subRiemannianHamiltonian`, normal Pontryagin trajectories
   `TauCeti.IsNormalSubRiemannianExtremalOn`, and Hamiltonian conservation on convex sets.
3. **Contact non-abnormality, Montgomery–Martinet abnormal line, and Grushin plane**
   (`TauCeti.SmoothForm`, `TauCeti`):
   absence of nontrivial abnormal horizontal curves for smooth contact forms and for
   `TauCeti.standardContactForm`, the step-three Martinet frame `TauCeti.martinetFrame` with its
   abnormal line `TauCeti.martinetCurve` and covector `TauCeti.martinetCovector`, and the
   rank-varying step-two Grushin plane `TauCeti.grushinFrame`.

## Main declarations
- `LinearMap.IsSubRiemannianCometric`, `LinearMap.frameCometric`:
  algebraic sub-Riemannian cometrics and finite frame cometrics on real vector spaces.
- `LinearMap.IsSubRiemannianCometric.sq_apply_le`,
  `LinearMap.IsSubRiemannianCometric.apply_self_eq_zero_iff`,
  `LinearMap.IsSubRiemannianCometric.apply_eq_zero_iff_forall_mem_range`:
  cometric Cauchy–Schwarz and radical–annihilator characterizations.
- `LinearMap.range_frameCometric`, `LinearMap.sum_sq_eq_frameCometric_add_sum_sub_sq`,
  `LinearMap.two_mul_apply_sub_apply_frameCometric_le`:
  horizontal image, minimal-norm control decomposition, and Legendre–Fenchel duality.
- `TauCeti.frameDistribution`, `TauCeti.horizontalGrad`, `TauCeti.subRiemannianHamiltonian`,
  `TauCeti.IsNormalSubRiemannianExtremalOn`:
  horizontal subspace, horizontal gradient, kinetic Hamiltonian, and normal extremal predicate.
- `TauCeti.IsNormalSubRiemannianExtremalOn.hasDerivAt_subRiemannianHamiltonian_zero`,
  `TauCeti.IsNormalSubRiemannianExtremalOn.subRiemannianHamiltonian_eq_of_convex`:
  vanishing derivative and conservation of the kinetic Hamiltonian along normal extremals.
- `TauCeti.SmoothForm.IsContactForm.mfderiv_apply_one_eq_zero_of_kerDistribution`,
  `TauCeti.SmoothForm.IsContactForm.eq_of_convex_of_kerDistribution`,
  `TauCeti.eq_of_convex_of_standardContactForm_abnormal`:
  absence of nontrivial abnormal curves on contact manifolds and on standard contact `ℝ³`.
- `TauCeti.martinetFrame`, `TauCeti.martinetCurve`, `TauCeti.martinetCovector`:
  Montgomery–Martinet step-three frame, abnormal horizontal line, and Pontryagin adjoint covector.
- `TauCeti.grushinFrame`:
  rank-varying step-two bracket-generating Grushin frame on `ℝ × ℝ`.
-/

@[expose] public section

open scoped Manifold Topology

namespace LinearMap

section Cometric

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real-linear map `β : Module.Dual ℝ V →ₗ[ℝ] V` is a **sub-Riemannian cometric** if it is
symmetric (`p (β q) = q (β p)`) and positive semidefinite (`0 ≤ p (β p)`). -/
def IsSubRiemannianCometric (β : Module.Dual ℝ V →ₗ[ℝ] V) : Prop :=
  (∀ p q : Module.Dual ℝ V, p (β q) = q (β p)) ∧ ∀ p : Module.Dual ℝ V, 0 ≤ p (β p)

/-- Pointwise symmetry and positive-semidefiniteness characterization of
`LinearMap.IsSubRiemannianCometric`. -/
@[simp, grind =]
theorem isSubRiemannianCometric_iff {β : Module.Dual ℝ V →ₗ[ℝ] V} :
    β.IsSubRiemannianCometric ↔
      (∀ p q : Module.Dual ℝ V, p (β q) = q (β p)) ∧ ∀ p : Module.Dual ℝ V, 0 ≤ p (β p) :=
  Iff.rfl

/-- Symmetry of a sub-Riemannian cometric: `p (β q) = q (β p)`. -/
theorem IsSubRiemannianCometric.symm {β : Module.Dual ℝ V →ₗ[ℝ] V}
    (hβ : β.IsSubRiemannianCometric) (p q : Module.Dual ℝ V) : p (β q) = q (β p) := hβ.1 p q

/-- Positive semidefiniteness of a sub-Riemannian cometric: `0 ≤ p (β p)`. -/
theorem IsSubRiemannianCometric.nonneg {β : Module.Dual ℝ V →ₗ[ℝ] V}
    (hβ : β.IsSubRiemannianCometric) (p : Module.Dual ℝ V) : 0 ≤ p (β p) := hβ.2 p

/-- The zero map `V* →ₗ[ℝ] V` is a sub-Riemannian cometric. -/
theorem isSubRiemannianCometric_zero :
    (0 : Module.Dual ℝ V →ₗ[ℝ] V).IsSubRiemannianCometric :=
  ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Sums of sub-Riemannian cometrics are sub-Riemannian cometrics. -/
theorem IsSubRiemannianCometric.add {β₁ β₂ : Module.Dual ℝ V →ₗ[ℝ] V}
    (h₁ : β₁.IsSubRiemannianCometric) (h₂ : β₂.IsSubRiemannianCometric) :
    (β₁ + β₂).IsSubRiemannianCometric :=
  ⟨fun p q ↦ by
    rw [LinearMap.add_apply, map_add, h₁.symm p q, h₂.symm p q, ← map_add, ← LinearMap.add_apply],
    fun p ↦ by rw [LinearMap.add_apply, map_add]; exact add_nonneg (h₁.nonneg p) (h₂.nonneg p)⟩

/-- Nonnegative scalar multiples of sub-Riemannian cometrics are sub-Riemannian cometrics. -/
theorem IsSubRiemannianCometric.smul {β : Module.Dual ℝ V →ₗ[ℝ] V}
    (hβ : β.IsSubRiemannianCometric) {c : ℝ} (hc : 0 ≤ c) :
    (c • β).IsSubRiemannianCometric :=
  ⟨fun p q ↦ by
    rw [LinearMap.smul_apply, map_smul, hβ.symm p q, ← map_smul, ← LinearMap.smul_apply],
    fun p ↦ by
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul]; exact mul_nonneg hc (hβ.nonneg p)⟩

/-- Non-tautology witness on `ℝ`: `p ↦ -p 1` is not a sub-Riemannian cometric. -/
theorem not_isSubRiemannianCometric_neg_evalOne :
    ¬ (-(LinearMap.applyₗ (R := ℝ) (1 : ℝ)) : Module.Dual ℝ ℝ →ₗ[ℝ] ℝ).IsSubRiemannianCometric := by
  intro h; have hle := h.nonneg LinearMap.id; simp at hle; linarith

/-- **Cometric Cauchy–Schwarz inequality**: `(p (β q)) ^ 2 ≤ p (β p) * q (β q)`. -/
theorem IsSubRiemannianCometric.sq_apply_le {β : Module.Dual ℝ V →ₗ[ℝ] V}
    (hβ : β.IsSubRiemannianCometric) (p q : Module.Dual ℝ V) :
    (p (β q)) ^ 2 ≤ p (β p) * q (β q) := by
  have hquad : ∀ t : ℝ, 0 ≤ p (β p) + 2 * t * p (β q) + t ^ 2 * q (β q) := fun t ↦ by
    have h0 := hβ.nonneg (p + t • q)
    have hexp : (p + t • q) (β (p + t • q)) =
        p (β p) + 2 * t * p (β q) + t ^ 2 * q (β q) := by
      rw [map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hβ.symm q p]
      ring
    rwa [hexp] at h0
  rcases (hβ.nonneg q).eq_or_lt with hq0 | hqpos
  · rw [← hq0, mul_zero]
    refine le_of_eq (sq_eq_zero_iff.mpr ?_)
    by_contra hpq
    have hval := hquad (-(p (β p) + 1) / (2 * p (β q)))
    rw [← hq0, mul_zero, add_zero] at hval
    have hmul : 2 * (-(p (β p) + 1) / (2 * p (β q))) * p (β q) = -(p (β p) + 1) := by
      field_simp [hpq]
    linarith
  · have hmul := mul_le_mul_of_nonneg_right (hquad (-p (β q) / q (β q))) hqpos.le
    have hsimp : (p (β p) + 2 * (-p (β q) / q (β q)) * p (β q) +
        (-p (β q) / q (β q)) ^ 2 * q (β q)) * q (β q) = p (β p) * q (β q) - (p (β q)) ^ 2 := by
      field_simp [hqpos.ne']; ring
    linarith

/-- **Radical identity for sub-Riemannian cometrics**: `p (β p) = 0` if and only if `β p = 0`. -/
theorem IsSubRiemannianCometric.apply_self_eq_zero_iff {β : Module.Dual ℝ V →ₗ[ℝ] V}
    (hβ : β.IsSubRiemannianCometric) (p : Module.Dual ℝ V) : p (β p) = 0 ↔ β p = 0 := by
  refine ⟨fun hp ↦ (Module.forall_dual_apply_eq_zero_iff ℝ (β p)).mp fun q ↦ ?_,
    fun hp ↦ by simp [hp]⟩
  have hcs := hβ.sq_apply_le q p
  rw [hp, mul_zero] at hcs
  exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- **Radical–annihilator identity**: `β p = 0` iff `p` annihilates `LinearMap.range β`. -/
theorem IsSubRiemannianCometric.apply_eq_zero_iff_forall_mem_range {β : Module.Dual ℝ V →ₗ[ℝ] V}
    (hβ : β.IsSubRiemannianCometric) (p : Module.Dual ℝ V) :
    β p = 0 ↔ ∀ u ∈ LinearMap.range β, p u = 0 :=
  ⟨by rintro hp _ ⟨q, rfl⟩; rw [hβ.symm p q, hp, map_zero],
    fun hann ↦ (hβ.apply_self_eq_zero_iff p).mp (hann (β p) ⟨p, rfl⟩)⟩

/-- Three-way equivalence between `p (β p) = 0` and annihilation of `LinearMap.range β`. -/
theorem IsSubRiemannianCometric.apply_self_eq_zero_iff_forall_mem_range
    {β : Module.Dual ℝ V →ₗ[ℝ] V} (hβ : β.IsSubRiemannianCometric) (p : Module.Dual ℝ V) :
    p (β p) = 0 ↔ ∀ u ∈ LinearMap.range β, p u = 0 :=
  (hβ.apply_self_eq_zero_iff p).trans (hβ.apply_eq_zero_iff_forall_mem_range p)

/-- The **frame cometric** `β_v : Module.Dual ℝ V →ₗ[ℝ] V` sending `p` to `∑ i, p (v i) • v i`. -/
noncomputable def frameCometric {ι : Type*} [Fintype ι] (v : ι → V) :
    Module.Dual ℝ V →ₗ[ℝ] V where
  toFun p := ∑ i, p (v i) • v i
  map_add' p q := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c p := by simp [mul_smul, Finset.smul_sum]

/-- Evaluation formula for `LinearMap.frameCometric`. -/
@[simp, grind =]
theorem frameCometric_apply {ι : Type*} [Fintype ι] (v : ι → V) (p : Module.Dual ℝ V) :
    frameCometric v p = ∑ i, p (v i) • v i := rfl

/-- Pairing a covector `q` with `frameCometric v p` gives `∑ i, p (v i) * q (v i)`. -/
@[grind =]
theorem apply_frameCometric_apply {ι : Type*} [Fintype ι] (v : ι → V)
    (p q : Module.Dual ℝ V) : q (frameCometric v p) = ∑ i, p (v i) * q (v i) := by
  simp [frameCometric_apply, map_sum, smul_eq_mul]

/-- Every finite frame cometric `frameCometric v` is a sub-Riemannian cometric. -/
theorem isSubRiemannianCometric_frameCometric {ι : Type*} [Fintype ι] (v : ι → V) :
    (frameCometric v).IsSubRiemannianCometric :=
  ⟨fun p q ↦ by simp only [apply_frameCometric_apply, mul_comm],
    fun p ↦ by rw [apply_frameCometric_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _⟩

/-- Non-vacuity witness on `ℝ × ℝ`: the horizontal projection cometric is nonzero. -/
theorem exists_nontrivial_isSubRiemannianCometric :
    ∃ β : Module.Dual ℝ (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), β ≠ 0 ∧ β.IsSubRiemannianCometric := by
  refine ⟨frameCometric (fun _ : Fin 1 ↦ ((1, 0) : ℝ × ℝ)), ?_,
    isSubRiemannianCometric_frameCometric _⟩
  intro h0; have h1 := congrArg (fun L ↦ (L (LinearMap.fst ℝ ℝ ℝ)).1) h0; simp at h1

/-- **Horizontal subspace of a frame cometric**: for every finite family `v : ι → V` in any real
vector space `V`, `LinearMap.range (frameCometric v) = Submodule.span ℝ (Set.range v)`. -/
theorem range_frameCometric {ι : Type*} [Fintype ι] (v : ι → V) :
    LinearMap.range (frameCometric v) = Submodule.span ℝ (Set.range v) := by
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range v)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact Submodule.sum_mem W fun i _ ↦
      Submodule.smul_mem W (p (v i)) (Submodule.subset_span ⟨i, rfl⟩)
  · have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    let w : ι → W := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    let T : Module.Dual ℝ W →ₗ[ℝ] W := frameCometric w
    have hinj : Function.Injective T := by
      intro q₁ q₂ hq
      have h0 : T (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
      have hsq : ∑ i, (q₁ - q₂) (w i) ^ 2 = 0 := by simpa [T, sq] using congrArg (q₁ - q₂) h0
      have hwi : ∀ i, (q₁ - q₂) (w i) = 0 := fun i ↦ by
        have hi := Finset.single_le_sum (fun j _ ↦ sq_nonneg ((q₁ - q₂) (w j))) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq hsq) (sq_nonneg _))
      have hspan : Submodule.span ℝ (Set.range w) = ⊤ := by
        apply Submodule.map_injective_of_injective W.injective_subtype
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
        have hr : W.subtype '' Set.range w = Set.range v := by ext x; simp [w]
        rw [hr]
      have hker : (⊤ : Submodule ℝ W) ≤ LinearMap.ker (q₁ - q₂) := by
        rw [← hspan, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hwi i
      ext u; exact sub_eq_zero.mp (hker trivial)
    have hsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (K := ℝ) (V := Module.Dual ℝ W) (V₂ := W) Subspace.dual_finrank_eq).mp hinj
    intro u hu
    obtain ⟨q, hq⟩ := hsurj ⟨u, hu⟩
    obtain ⟨p, hp⟩ := LinearMap.exists_extend q
    have hp_w : ∀ i, p (v i) = q (w i) := fun i ↦ by simpa [w] using LinearMap.congr_fun hp (w i)
    exact ⟨p, by simpa [T, frameCometric_apply, hp_w, w] using congrArg Subtype.val hq⟩

/-- **Orthogonal minimal-norm control decomposition**: if `∑ i, c i • v i = frameCometric v p₀`,
then `∑ i, c i ^ 2 = p₀ (frameCometric v p₀) + ∑ i, (c i - p₀ (v i)) ^ 2`. -/
theorem sum_sq_eq_frameCometric_add_sum_sub_sq {ι : Type*} [Fintype ι] {v : ι → V}
    {p₀ : Module.Dual ℝ V} {c : ι → ℝ} (hc : ∑ i, c i • v i = frameCometric v p₀) :
    ∑ i, c i ^ 2 = p₀ (frameCometric v p₀) + ∑ i, (c i - p₀ (v i)) ^ 2 := by
  have hpair : ∑ i, p₀ (v i) * c i = ∑ i, p₀ (v i) ^ 2 := by
    simpa [map_sum, map_smul, smul_eq_mul, mul_comm, sq] using congrArg p₀ hc
  have hexp : ∑ i, (c i ^ 2 - p₀ (v i) ^ 2 - (c i - p₀ (v i)) ^ 2) =
      2 * (∑ i, p₀ (v i) * c i - ∑ i, p₀ (v i) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpair, sub_self, mul_zero] at hexp
  simp only [Finset.sum_sub_distrib] at hexp
  have hp0 : p₀ (frameCometric v p₀) = ∑ i, p₀ (v i) ^ 2 := by simp [sq]
  linarith

/-- Every control realizing `frameCometric v p₀` has `ℓ²` energy at least
`p₀ (frameCometric v p₀)`. -/
theorem apply_frameCometric_le_sum_sq {ι : Type*} [Fintype ι] {v : ι → V}
    {p₀ : Module.Dual ℝ V} {c : ι → ℝ} (hc : ∑ i, c i • v i = frameCometric v p₀) :
    p₀ (frameCometric v p₀) ≤ ∑ i, c i ^ 2 := by
  rw [sum_sq_eq_frameCometric_add_sum_sub_sq hc]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- **Uniqueness of the minimal-norm horizontal control**: among controls `c : ι → ℝ` with
`∑ i, c i • v i = frameCometric v p₀`, `∑ i, c i ^ 2 = p₀ (frameCometric v p₀)` holds iff
`c = fun i ↦ p₀ (v i)`. -/
theorem sum_sq_eq_apply_frameCometric_iff {ι : Type*} [Fintype ι] {v : ι → V}
    {p₀ : Module.Dual ℝ V} {c : ι → ℝ} (hc : ∑ i, c i • v i = frameCometric v p₀) :
    ∑ i, c i ^ 2 = p₀ (frameCometric v p₀) ↔ c = fun i ↦ p₀ (v i) := by
  rw [sum_sq_eq_frameCometric_add_sum_sub_sq hc]
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum0 : ∑ i, (c i - p₀ (v i)) ^ 2 = 0 := by linarith
  ext i
  have hi := Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j - p₀ (v j))) (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq hsum0) (sq_nonneg _)))

/-- `p₀ (frameCometric v p₀)` depends only on `frameCometric v p₀`, not on the covector `p₀`. -/
theorem apply_frameCometric_eq_of_frameCometric_eq {ι : Type*} [Fintype ι] {v : ι → V}
    {p₀ q₀ : Module.Dual ℝ V} (h : frameCometric v p₀ = frameCometric v q₀) :
    p₀ (frameCometric v p₀) = q₀ (frameCometric v q₀) := by
  rw [h, (isSubRiemannianCometric_frameCometric v).symm p₀ q₀, ← h]

/-- **Legendre–Fenchel inequality for frame cometrics**:
`2 * p (frameCometric v p₀) - p (frameCometric v p) ≤ p₀ (frameCometric v p₀)`. -/
theorem two_mul_apply_sub_apply_frameCometric_le {ι : Type*} [Fintype ι] (v : ι → V)
    (p₀ p : Module.Dual ℝ V) :
    2 * p (frameCometric v p₀) - p (frameCometric v p) ≤ p₀ (frameCometric v p₀) := by
  have hnonneg := (isSubRiemannianCometric_frameCometric v).nonneg (p - p₀)
  have hexp : (p - p₀) (frameCometric v (p - p₀)) =
      p (frameCometric v p) - 2 * p (frameCometric v p₀) + p₀ (frameCometric v p₀) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      (isSubRiemannianCometric_frameCometric v).symm p₀ p]
    ring
  linarith

/-- **Legendre–Fenchel equality characterization**: equality holds iff
`frameCometric v p = frameCometric v p₀`. -/
theorem two_mul_apply_sub_apply_frameCometric_eq_iff {ι : Type*} [Fintype ι] (v : ι → V)
    (p₀ p : Module.Dual ℝ V) :
    2 * p (frameCometric v p₀) - p (frameCometric v p) = p₀ (frameCometric v p₀) ↔
      frameCometric v p = frameCometric v p₀ := by
  have hexp : (p - p₀) (frameCometric v (p - p₀)) =
      p₀ (frameCometric v p₀) - (2 * p (frameCometric v p₀) - p (frameCometric v p)) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      (isSubRiemannianCometric_frameCometric v).symm p₀ p]
    ring
  have hiff := (isSubRiemannianCometric_frameCometric v).apply_self_eq_zero_iff (p - p₀)
  refine ⟨fun heq ↦ sub_eq_zero.mp (map_sub (frameCometric v) p p₀ ▸ hiff.mp (by linarith)),
    fun hfeq ↦ ?_⟩
  have h0 : (p - p₀) (frameCometric v (p - p₀)) = 0 := hiff.mpr (by rw [map_sub, hfeq, sub_self])
  linarith

end Cometric

end LinearMap

namespace TauCeti

section HorizontalCalculus

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise **horizontal subspace** `D^X_x = span_ℝ {X i x | i : ι}` at `x : E`. -/
def frameDistribution (X : ι → E → E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (X · x))

/-- Definitional expansion of `TauCeti.frameDistribution`. -/
theorem frameDistribution_def (X : ι → E → E) (x : E) :
    frameDistribution X x = Submodule.span ℝ (Set.range (X · x)) := rfl

/-- Every frame vector `X i x` lies in `frameDistribution X x`. -/
@[simp]
theorem apply_mem_frameDistribution (X : ι → E → E) (x : E) (i : ι) :
    X i x ∈ frameDistribution X x := Submodule.subset_span ⟨i, rfl⟩

section FiniteFrame

variable [Fintype ι]

/-- **Horizontal gradient** `∇_H^X f (x) = ∑ i, df_x (X i x) • X i x` of `f : E → ℝ`. -/
noncomputable def horizontalGrad (X : ι → E → E) (f : E → ℝ) (x : E) : E :=
  ∑ i, fderiv ℝ f x (X i x) • X i x

/-- Evaluation formula for `TauCeti.horizontalGrad`. -/
@[simp, grind =]
theorem horizontalGrad_apply (X : ι → E → E) (f : E → ℝ) (x : E) :
    horizontalGrad X f x = ∑ i, fderiv ℝ f x (X i x) • X i x := rfl

/-- `horizontalGrad X f x` lies in `frameDistribution X x`. -/
theorem horizontalGrad_mem_frameDistribution (X : ι → E → E) (f : E → ℝ) (x : E) :
    horizontalGrad X f x ∈ frameDistribution X x :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (apply_mem_frameDistribution X x i)

/-- The horizontal gradient of a constant function vanishes identically. -/
theorem horizontalGrad_const (X : ι → E → E) (c : ℝ) (x : E) :
    horizontalGrad X (fun _ ↦ c) x = 0 := by simp [horizontalGrad_apply]

/-- Additivity of the horizontal gradient for functions differentiable at `x`. -/
theorem horizontalGrad_add (X : ι → E → E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    horizontalGrad X (f + g) x = horizontalGrad X f x + horizontalGrad X g x := by
  simp [horizontalGrad_apply, fderiv_add hf hg, add_smul, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of the horizontal gradient over `ℝ`. -/
theorem horizontalGrad_const_smul (X : ι → E → E) (c : ℝ) (f : E → ℝ) (x : E) :
    horizontalGrad X (c • f) x = c • horizontalGrad X f x := by
  have hfd : fderiv ℝ (c • f) x = c • fderiv ℝ f x := by
    simpa using congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x
  simp [horizontalGrad_apply, hfd, mul_smul, Finset.smul_sum]

/-- Linear combination rule `∇_H^X (a • f + b • g) (x) = a • ∇_H^X f (x) + b • ∇_H^X g (x)`. -/
theorem horizontalGrad_linear_comb (X : ι → E → E) (a b : ℝ) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    horizontalGrad X (a • f + b • g) x = a • horizontalGrad X f x + b • horizontalGrad X g x := by
  rw [horizontalGrad_add X (hf.const_smul a) (hg.const_smul b),
    horizontalGrad_const_smul, horizontalGrad_const_smul]

/-- **Leibniz product rule** for the horizontal gradient. -/
theorem horizontalGrad_mul (X : ι → E → E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    horizontalGrad X (f * g) x = f x • horizontalGrad X g x + g x • horizontalGrad X f x := by
  simp [horizontalGrad_apply, fderiv_mul hf hg, add_smul, mul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-- **Scalar chain rule** `∇_H^X (φ ∘ f) (x) = deriv φ (f x) • ∇_H^X f (x)`. -/
theorem horizontalGrad_comp (X : ι → E → E) {φ : ℝ → ℝ} {f : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : DifferentiableAt ℝ f x) :
    horizontalGrad X (φ ∘ f) x = deriv φ (f x) • horizontalGrad X f x := by
  have hcomp : ∀ v : E, fderiv ℝ (φ ∘ f) x v = deriv φ (f x) * fderiv ℝ f x v := fun v ↦ by
    rw [fderiv_comp x hφ hf, ContinuousLinearMap.comp_apply, hφ.hasDerivAt.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  simp [horizontalGrad_apply, hcomp, mul_smul, Finset.smul_sum]

/-- **Sub-Riemannian kinetic Hamiltonian** `H_X(x, p) = (1 / 2) * ∑ i, (p (X i x)) ^ 2`. -/
noncomputable def subRiemannianHamiltonian (X : ι → E → E) (x : E) (p : E →L[ℝ] ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (p (X i x)) ^ 2

/-- Evaluation formula for `TauCeti.subRiemannianHamiltonian`. -/
@[simp, grind =]
theorem subRiemannianHamiltonian_apply (X : ι → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    subRiemannianHamiltonian X x p = (1 / 2 : ℝ) * ∑ i, (p (X i x)) ^ 2 := rfl

/-- `subRiemannianHamiltonian` is everywhere nonnegative. -/
theorem subRiemannianHamiltonian_nonneg (X : ι → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    0 ≤ subRiemannianHamiltonian X x p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (p (X i x)))

/-- At zero covector `0`, the sub-Riemannian kinetic Hamiltonian vanishes. -/
theorem subRiemannianHamiltonian_zero_right (X : ι → E → E) (x : E) :
    subRiemannianHamiltonian X x 0 = 0 := by simp [subRiemannianHamiltonian_apply]

/-- Quadratic homogeneity of `subRiemannianHamiltonian` in `p`. -/
theorem subRiemannianHamiltonian_smul (X : ι → E → E) (x : E) (c : ℝ) (p : E →L[ℝ] ℝ) :
    subRiemannianHamiltonian X x (c • p) = c ^ 2 * subRiemannianHamiltonian X x p := by
  simp only [subRiemannianHamiltonian_apply, smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- **Annihilator characterization**: `H_X(x, p) = 0` iff `p` vanishes on
`frameDistribution X x`. -/
theorem subRiemannianHamiltonian_eq_zero_iff (X : ι → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    subRiemannianHamiltonian X x p = 0 ↔ ∀ w ∈ frameDistribution X x, p w = 0 := by
  rw [subRiemannianHamiltonian_apply, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · intro hsum
    have hpi : ∀ i, p (X i x) = 0 := fun i ↦ by
      have hi := Finset.single_le_sum (fun j _ ↦ sq_nonneg (p (X j x))) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq hsum) (sq_nonneg _))
    have hle : frameDistribution X x ≤ LinearMap.ker p.toLinearMap := by
      rw [frameDistribution_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hpi i
    exact fun w hw ↦ hle hw
  · exact fun hann ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [hann (X i x) (apply_mem_frameDistribution X x i), sq, mul_zero]

/-- **Horizontal eikonal identity**: `H_X(x, df_x) = (1 / 2) * df_x (∇_H^X f (x))`. -/
theorem subRiemannianHamiltonian_fderiv (X : ι → E → E) (f : E → ℝ) (x : E) :
    subRiemannianHamiltonian X x (fderiv ℝ f x) =
      (1 / 2 : ℝ) * fderiv ℝ f x (horizontalGrad X f x) := by
  simp [subRiemannianHamiltonian_apply, horizontalGrad_apply, map_sum, sq]

/-- **Vanishing criterion for `horizontalGrad`**: for `f` differentiable at `x`,
`horizontalGrad X f x = 0` iff `f` has Fréchet derivative at `x` vanishing on `D^X_x`. -/
theorem horizontalGrad_eq_zero_iff (X : ι → E → E) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    horizontalGrad X f x = 0 ↔
      HasFDerivAt f (fderiv ℝ f x) x ∧ ∀ w ∈ frameDistribution X x, fderiv ℝ f x w = 0 := by
  constructor
  · intro h0
    have hH : subRiemannianHamiltonian X x (fderiv ℝ f x) = 0 := by
      rw [subRiemannianHamiltonian_fderiv, h0, map_zero, mul_zero]
    exact ⟨hf.hasFDerivAt, (subRiemannianHamiltonian_eq_zero_iff X x (fderiv ℝ f x)).mp hH⟩
  · intro hann
    have hi : ∀ i, fderiv ℝ f x (X i x) = 0 :=
      fun i ↦ hann.2 (X i x) (apply_mem_frameDistribution X x i)
    simp [horizontalGrad_apply, hi]

/-- `(x, p)` is a **normal sub-Riemannian Hamiltonian extremal** on `s ⊆ ℝ` for `X` if at every
`t ∈ s`, `x`, `p`, and `X i` (at `x t`) are differentiable and satisfy Pontryagin's normal
Hamiltonian equations. -/
def IsNormalSubRiemannianExtremalOn (X : ι → E → E) (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ p t ∧
    (∀ i, DifferentiableAt ℝ (X i) (x t)) ∧
    deriv x t = ∑ i, p t (X i (x t)) • X i (x t) ∧
    ∀ w : E, deriv p t w = -∑ i, p t (X i (x t)) * p t (fderiv ℝ (X i) (x t) w)

/-- Pointwise Pontryagin equations characterization of
`TauCeti.IsNormalSubRiemannianExtremalOn`. -/
@[simp, grind =]
theorem isNormalSubRiemannianExtremalOn_iff {X : ι → E → E} {x : ℝ → E} {p : ℝ → E →L[ℝ] ℝ}
    {s : Set ℝ} :
    IsNormalSubRiemannianExtremalOn X x p s ↔
      ∀ t ∈ s, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ p t ∧
        (∀ i, DifferentiableAt ℝ (X i) (x t)) ∧
        deriv x t = ∑ i, p t (X i (x t)) • X i (x t) ∧
        ∀ w : E, deriv p t w = -∑ i, p t (X i (x t)) * p t (fderiv ℝ (X i) (x t) w) :=
  Iff.rfl

/-- Monotonicity of `IsNormalSubRiemannianExtremalOn` in the time domain `s`. -/
theorem IsNormalSubRiemannianExtremalOn.mono {X : ι → E → E} {x : ℝ → E} {p : ℝ → E →L[ℝ] ℝ}
    {s s' : Set ℝ} (h : IsNormalSubRiemannianExtremalOn X x p s) (hsub : s' ⊆ s) :
    IsNormalSubRiemannianExtremalOn X x p s' := fun t ht ↦ h t (hsub ht)

/-- Along any normal extremal on `s`, `deriv x t ∈ frameDistribution X (x t)` for all `t ∈ s`. -/
theorem IsNormalSubRiemannianExtremalOn.deriv_mem_frameDistribution {X : ι → E → E}
    {x : ℝ → E} {p : ℝ → E →L[ℝ] ℝ} {s : Set ℝ}
    (hext : IsNormalSubRiemannianExtremalOn X x p s) {t : ℝ} (ht : t ∈ s) :
    deriv x t ∈ frameDistribution X (x t) := by
  rw [(hext t ht).2.2.2.1]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (apply_mem_frameDistribution X (x t) i)

/-- **Pointwise conservation of the sub-Riemannian Hamiltonian**: along any normal Hamiltonian
trajectory `(x, p)` on `s`, `τ ↦ H_X(x τ, p τ)` has derivative `0` at every `t ∈ s`. -/
theorem IsNormalSubRiemannianExtremalOn.hasDerivAt_subRiemannianHamiltonian_zero {X : ι → E → E}
    {x : ℝ → E} {p : ℝ → E →L[ℝ] ℝ} {s : Set ℝ}
    (hext : IsNormalSubRiemannianExtremalOn X x p s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ subRiemannianHamiltonian X (x τ) (p τ)) 0 t := by
  obtain ⟨hx, hp, hX, hdx, hdp⟩ := hext t ht
  let u : ι → ℝ → ℝ := fun i τ ↦ p τ (X i (x τ))
  have hu : ∀ i, HasDerivAt (u i)
      (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t))) t := fun i ↦
    hp.hasDerivAt.clm_apply ((hX i).hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt)
  have husq : ∀ i, HasDerivAt (fun τ ↦ (u i τ) ^ 2)
      (2 * u i t * (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t)))) t := fun i ↦
    ((hu i).mul (hu i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp [sq])
      |>.congr_deriv (by ring)
  have hsum : HasDerivAt (fun τ ↦ ∑ i, (u i τ) ^ 2)
      (∑ i, 2 * u i t * (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t)))) t :=
    HasDerivAt.fun_sum fun i _ ↦ husq i
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hcancel : ∑ i, u i t * (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t))) =
      0 := by
    have hterm : ∀ i, u i t * (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t))) =
        -(∑ j, u i t * u j t * p t (fderiv ℝ (X j) (x t) (X i (x t)))) +
          ∑ j, u i t * u j t * p t (fderiv ℝ (X i) (x t) (X j (x t))) := fun i ↦ by
      rw [hdp (X i (x t)), hdx, map_sum, map_sum]
      simp only [u, map_smul, smul_eq_mul, mul_add, mul_neg, Finset.mul_sum]
      congr 1
      · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [neg_add_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    (1 / 2 : ℝ) * ∑ i, 2 * u i t *
        (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t)))
      = ∑ i, u i t * (deriv p t (X i (x t)) + p t (fderiv ℝ (X i) (x t) (deriv x t))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := hcancel

/-- **Conservation of the sub-Riemannian Hamiltonian on convex sets**: `H_X(x t, p t)` is constant
along any normal extremal on a convex subset `s ⊆ ℝ`. -/
theorem IsNormalSubRiemannianExtremalOn.subRiemannianHamiltonian_eq_of_convex {X : ι → E → E}
    {x : ℝ → E} {p : ℝ → E →L[ℝ] ℝ} {s : Set ℝ}
    (hext : IsNormalSubRiemannianExtremalOn X x p s) (hs : Convex ℝ s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    subRiemannianHamiltonian X (x t) (p t) = subRiemannianHamiltonian X (x t₀) (p t₀) := by
  have hderiv : ∀ τ ∈ s,
      HasDerivWithinAt (fun τ ↦ subRiemannianHamiltonian X (x τ) (p τ)) 0 s τ :=
    fun τ hτ ↦ (hext.hasDerivAt_subRiemannianHamiltonian_zero hτ).hasDerivWithinAt
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (C := 0) (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.mp (by simpa using hle)

/-- Non-vacuity and non-tautology witnesses for `IsNormalSubRiemannianExtremalOn` on `ℝ × ℝ`. -/
theorem exists_and_not_isNormalSubRiemannianExtremalOn :
    let X₀ : Fin 1 → (ℝ × ℝ) → (ℝ × ℝ) := fun _ _ ↦ (1, 0)
    (∃ (x : ℝ → ℝ × ℝ) (p : ℝ → (ℝ × ℝ) →L[ℝ] ℝ),
      deriv x 0 ≠ 0 ∧ IsNormalSubRiemannianExtremalOn X₀ x p Set.univ) ∧
    ∃ (x : ℝ → ℝ × ℝ) (p : ℝ → (ℝ × ℝ) →L[ℝ] ℝ),
      ¬ IsNormalSubRiemannianExtremalOn X₀ x p Set.univ := by
  dsimp only
  constructor
  · refine ⟨fun t ↦ (t, 0), fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ, ?_, ?_⟩
    · have hd : HasDerivAt (fun τ : ℝ ↦ (τ, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [hd.deriv]; simp
    · intro t _
      have hdx : HasDerivAt (fun τ : ℝ ↦ (τ, (0 : ℝ))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      refine ⟨hdx.differentiableAt, differentiableAt_const _, fun _ ↦ differentiableAt_const _,
        by rw [hdx.deriv]; simp, fun _ ↦ by simp⟩
  · refine ⟨fun t ↦ (0, t), fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ, fun h ↦ ?_⟩
    have h0 := (h 0 trivial).2.2.2.1
    have hdx : HasDerivAt (fun τ : ℝ ↦ ((0 : ℝ), τ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    rw [hdx.deriv] at h0
    have h2 := congrArg Prod.snd h0
    simp at h2

end FiniteFrame

end HorizontalCalculus

namespace SmoothForm

section ContactNonAbnormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- **Pointwise contact non-abnormality**: if `α` is a contact form and `γ` is horizontal at `t`
with `∀ w ∈ α.kerDistribution (γ t), dα(γ'(t), w) = 0`, then `mfderiv 𝓘(ℝ, ℝ) I γ t 1 = 0`. -/
theorem IsContactForm.mfderiv_apply_one_eq_zero_of_kerDistribution
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {γ : ℝ → M} {t : ℝ}
    (hhor : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∈ α.kerDistribution (γ t))
    (habn : ∀ w ∈ α.kerDistribution (γ t),
      mextDeriv α.val (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ), w] = 0) :
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) = 0 :=
  (isContactForm_iff.mp hα (γ t)).2 _ (mem_kerDistribution.mp hhor) fun w hw ↦
    habn w (mem_kerDistribution.mpr hw)

/-- **Absence of nontrivial abnormal curves on contact manifolds**: if `γ : ℝ → M` is
differentiable, horizontal, and satisfies the abnormal condition on a convex set `s ⊆ ℝ`, then `γ`
is constant on `s`. -/
theorem IsContactForm.eq_of_convex_of_kerDistribution
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {γ : ℝ → M} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : ∀ τ ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ)
    (hhor : ∀ τ ∈ s, mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ) ∈ α.kerDistribution (γ τ))
    (habn : ∀ τ ∈ s, ∀ w ∈ α.kerDistribution (γ τ),
      mextDeriv α.val (γ τ) ![mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ), w] = 0)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    γ t = γ t₀ := by
  have h0 : ∀ τ ∈ s, mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ) = 0 := fun τ hτ ↦
    hα.mfderiv_apply_one_eq_zero_of_kerDistribution (hhor τ hτ) (habn τ hτ)
  let g : s → M := fun x ↦ γ x.val
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨τ, hτ⟩
    have hmem_nhds : γ ⁻¹' (extChartAt I (γ τ)).source ∈ 𝓝 τ :=
      (hγ τ hτ).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (γ τ))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    have hsub : Subtype.val ⁻¹' (Metric.ball τ r) ∈ 𝓝 (⟨τ, hτ⟩ : s) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds τ hr)
    filter_upwards [hsub] with ⟨u, hu⟩ hur
    let φ := extChartAt I (γ τ)
    have hconv : Convex ℝ (s ∩ Metric.ball τ r) := hs.inter (convex_ball τ r)
    have hderiv : ∀ v ∈ s ∩ Metric.ball τ r,
        HasDerivWithinAt (φ ∘ γ) 0 (s ∩ Metric.ball τ r) v := by
      rintro v ⟨hv, hvr⟩
      have hsrc : γ v ∈ φ.source := hball hvr
      have hφv : MDifferentiableAt I 𝓘(ℝ, E) φ (γ v) :=
        mdifferentiableAt_extChartAt (by rwa [extChartAt_source I (γ τ)] at hsrc)
      have hdf : DifferentiableAt ℝ (φ ∘ γ) v :=
        mdifferentiableAt_iff_differentiableAt.mp (hφv.comp v (hγ v hv))
      have hfd1 : deriv (φ ∘ γ) v = 0 := by
        change fderiv ℝ (φ ∘ γ) v 1 = 0
        have hm1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ ∘ γ) v (1 : ℝ) =
            mfderiv I 𝓘(ℝ, E) φ (γ v) (mfderiv 𝓘(ℝ, ℝ) I γ v (1 : ℝ)) :=
          mfderiv_comp_apply v hφv (hγ v hv) (1 : ℝ)
        rw [h0 v hv, map_zero, mfderiv_eq_fderiv] at hm1
        exact hm1
      exact hfd1 ▸ hdf.hasDerivAt.hasDerivWithinAt
    have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (C := 0) (fun _ _ ↦ by simp) ⟨hτ, Metric.mem_ball_self hr⟩ ⟨hu, hur⟩
    exact φ.injOn (hball hur) (mem_extChartAt_source (γ τ)) (sub_eq_zero.mp (by simpa using hle))
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs.isPreconnected
  exact hloc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, ht₀⟩

end ContactNonAbnormal

end SmoothForm

/-- **Absence of nontrivial abnormal curves on standard contact `ℝ³`** (`dz - x dy`). -/
theorem eq_of_convex_of_standardContactForm_abnormal {γ : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : ∀ τ ∈ s, DifferentiableAt ℝ γ τ)
    (hhor : ∀ τ ∈ s,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ τ (1 : ℝ) ∈
        standardContactForm.kerDistribution (γ τ))
    (habn : ∀ τ ∈ s, ∀ w ∈ standardContactForm.kerDistribution (γ τ),
      mextDeriv standardContactForm.val (γ τ)
        ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ τ (1 : ℝ), w] = 0)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    γ t = γ t₀ :=
  isContactForm_standardContactForm.eq_of_convex_of_kerDistribution hs
    (fun τ hτ ↦ (hγ τ hτ).mdifferentiableAt) hhor habn ht ht₀

/-- **Montgomery–Martinet smooth frame** on `ℝ × ℝ × ℝ` spanning `ker(dz - (1 / 2) y^2 dx)`:
`martinetFrame 0 (x, y, z) = (1, 0, y^2 / 2)` and `martinetFrame 1 (x, y, z) = (0, 1, 0)`. -/
noncomputable def martinetFrame : Fin 2 → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)
  | 0 => fun p ↦ (1, 0, p.2.1 ^ 2 / 2)
  | 1 => fun _ ↦ (0, 1, 0)

/-- Definitional branching formula for `TauCeti.martinetFrame`. -/
theorem martinetFrame_def (i : Fin 2) (p : ℝ × ℝ × ℝ) :
    martinetFrame i p = if i = 0 then (1, 0, p.2.1 ^ 2 / 2) else (0, 1, 0) := by
  fin_cases i <;> rfl

/-- First Martinet frame vector field `martinetFrame 0 (x, y, z) = (1, 0, y ^ 2 / 2)`. -/
@[simp, grind =]
theorem martinetFrame_zero (p : ℝ × ℝ × ℝ) : martinetFrame 0 p = (1, 0, p.2.1 ^ 2 / 2) := rfl

/-- Second Martinet frame vector field `martinetFrame 1 (x, y, z) = (0, 1, 0)`. -/
@[simp, grind =]
theorem martinetFrame_one (p : ℝ × ℝ × ℝ) : martinetFrame 1 p = (0, 1, 0) := rfl

/-- Characterization of the Martinet distribution as `ker(dz - (1 / 2) y^2 dx)`. -/
theorem mem_frameDistribution_martinetFrame_iff (p v : ℝ × ℝ × ℝ) :
    v ∈ frameDistribution martinetFrame p ↔ v.2.2 = (p.2.1 ^ 2 / 2) * v.1 := by
  constructor
  · intro hv
    have hle : frameDistribution martinetFrame p ≤
        LinearMap.ker
          ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            (p.2.1 ^ 2 / 2) • LinearMap.fst ℝ ℝ (ℝ × ℝ)) := by
      rw [frameDistribution_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [LinearMap.mem_ker]
    exact sub_eq_zero.mp (hle hv)
  · intro hv
    have hdecomp : v = v.1 • martinetFrame 0 p + v.2.1 • martinetFrame 1 p := by
      rcases v with ⟨a, b, c⟩; dsimp at hv; ext <;> simp [hv, mul_comm]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (apply_mem_frameDistribution martinetFrame p 0))
      (Submodule.smul_mem _ _ (apply_mem_frameDistribution martinetFrame p 1))

/-- The Martinet distribution has constant rank `2` at every `p : ℝ × ℝ × ℝ`. -/
theorem finrank_frameDistribution_martinetFrame (p : ℝ × ℝ × ℝ) :
    Module.finrank ℝ (frameDistribution martinetFrame p) = 2 := by
  have hli : LinearIndependent ℝ (martinetFrame · p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
    · simpa [Fin.sum_univ_two] using congrArg (fun q ↦ q.2.1) hc
  rw [frameDistribution_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- Fréchet derivative of `martinetFrame 0` at `p`: `d(X_0)_p(w) = (0, 0, y * w_y)`. -/
theorem fderiv_martinetFrame_zero_apply (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ (martinetFrame 0) p w = (0, 0, p.2.1 * w.2.1) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) L p := L.hasFDerivAt
  have hsq' : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 / 2)
      ((1 / 2 : ℝ) • (p.2.1 • L + p.2.1 • L)) p :=
    ((hy.mul hy).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by dsimp; ring)
  have hX := (hasFDerivAt_const (1 : ℝ) p).prodMk ((hasFDerivAt_const (0 : ℝ) p).prodMk hsq')
  rw [show martinetFrame 0 = fun q : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ), q.2.1 ^ 2 / 2) from rfl,
    hX.fderiv]
  simp [L]; ring

/-- The Fréchet derivative of the constant field `martinetFrame 1` vanishes identically. -/
@[simp]
theorem fderiv_martinetFrame_one (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (martinetFrame 1) p = 0 := fderiv_const_apply (0, 1, 0)

/-- First Lie bracket `[X_0, X_1](p) = (0, 0, -y)` of the Martinet frame. -/
theorem lieBracket_martinetFrame (p : ℝ × ℝ × ℝ) :
    VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1) p = (0, 0, -p.2.1) := by
  rw [VectorField.lieBracket, fderiv_martinetFrame_one, zero_apply,
    fderiv_martinetFrame_zero_apply]
  simp

/-- `[X_0, X_1](p) = 0` iff `p` lies on the Martinet surface `{y = 0}`. -/
theorem lieBracket_martinetFrame_eq_zero_iff (p : ℝ × ℝ × ℝ) :
    VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1) p = 0 ↔ p.2.1 = 0 := by
  rw [lieBracket_martinetFrame]; simp

/-- Length-three iterated Lie bracket `[X_1, [X_0, X_1]](p) = (0, 0, -1)` of the Martinet frame. -/
theorem lieBracket_martinetFrame_iterated (p : ℝ × ℝ × ℝ) :
    VectorField.lieBracket ℝ (martinetFrame 1)
      (VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1)) p = (0, 0, -1) := by
  have heq : VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1) =
      fun q : ℝ × ℝ × ℝ ↦ (0, 0, -q.2.1) := funext lieBracket_martinetFrame
  rw [heq, VectorField.lieBracket, fderiv_martinetFrame_one, zero_apply, sub_zero]
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
      ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
        (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hL : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ ((0 : ℝ), (0 : ℝ), -q.2.1)) L p := L.hasFDerivAt
  rw [hL.fderiv]; simp [L]

/-- **Step-three bracket generation of the Martinet distribution** at every `p : ℝ × ℝ × ℝ`. -/
theorem span_martinetFrame_and_brackets (p : ℝ × ℝ × ℝ) :
    Submodule.span ℝ
      {martinetFrame 0 p, martinetFrame 1 p,
        VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1) p,
        VectorField.lieBracket ℝ (martinetFrame 1)
          (VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1)) p} = ⊤ := by
  let S : Set (ℝ × ℝ × ℝ) :=
    {martinetFrame 0 p, martinetFrame 1 p,
      VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1) p,
      VectorField.lieBracket ℝ (martinetFrame 1)
        (VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1)) p}
  rw [eq_top_iff]
  rintro ⟨a, b, c⟩ -
  have hX0 : martinetFrame 0 p ∈ Submodule.span ℝ S := Submodule.subset_span (Set.mem_insert _ _)
  have hX1 : martinetFrame 1 p ∈ Submodule.span ℝ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hX2 : VectorField.lieBracket ℝ (martinetFrame 1)
      (VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1)) p ∈ Submodule.span ℝ S :=
    Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hlin : (a, b, c) =
      a • martinetFrame 0 p + b • martinetFrame 1 p +
        (a * (p.2.1 ^ 2 / 2) - c) •
          VectorField.lieBracket ℝ (martinetFrame 1)
            (VectorField.lieBracket ℝ (martinetFrame 0) (martinetFrame 1)) p := by
    rw [lieBracket_martinetFrame_iterated]; ext <;> simp
  rw [hlin]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hX0) (Submodule.smul_mem _ _ hX1))
    (Submodule.smul_mem _ _ hX2)

/-- **Montgomery's abnormal Martinet line** `γ_Mart(t) = (t, 0, 0)` in `ℝ × ℝ × ℝ`. -/
def martinetCurve (t : ℝ) : ℝ × ℝ × ℝ := (t, 0, 0)

/-- Evaluation formula for `TauCeti.martinetCurve`. -/
@[simp, grind =]
theorem martinetCurve_apply (t : ℝ) : martinetCurve t = (t, 0, 0) := rfl

/-- **Martinet abnormal covector** `p_0 = dz : (ℝ × ℝ × ℝ) →L[ℝ] ℝ` sending `(x, y, z) ↦ z`. -/
noncomputable def martinetCovector : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Evaluation formula for `TauCeti.martinetCovector`. -/
@[simp, grind =]
theorem martinetCovector_apply (p : ℝ × ℝ × ℝ) : martinetCovector p = p.2.2 := rfl

/-- The Martinet covector `dz` is nonzero. -/
theorem martinetCovector_ne_zero : martinetCovector ≠ 0 := by
  intro h; have h1 := congrArg (fun L ↦ L (0, 0, 1)) h; simp at h1

/-- Constant velocity `deriv martinetCurve t = (1, 0, 0)` along Montgomery's Martinet line. -/
@[simp]
theorem deriv_martinetCurve (t : ℝ) : deriv martinetCurve t = (1, 0, 0) := by
  have h23 : HasDerivAt (fun τ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (0, 0) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))
  have hd : HasDerivAt martinetCurve (1, 0, 0) t := (hasDerivAt_id t).prodMk h23
  exact hd.deriv

/-- Along `martinetCurve`, the velocity is everywhere nonzero. -/
theorem deriv_martinetCurve_ne_zero (t : ℝ) : deriv martinetCurve t ≠ 0 := by
  rw [deriv_martinetCurve]; simp

/-- `martinetCurve` is everywhere horizontal for `martinetFrame`. -/
theorem deriv_martinetCurve_mem_frameDistribution (t : ℝ) :
    deriv martinetCurve t ∈ frameDistribution martinetFrame (martinetCurve t) := by
  rw [deriv_martinetCurve, mem_frameDistribution_martinetFrame_iff]; simp

/-- Along `martinetCurve`, `martinetCovector` annihilates the Martinet distribution (`H_X = 0`). -/
theorem subRiemannianHamiltonian_martinetCurve (t : ℝ) :
    subRiemannianHamiltonian martinetFrame (martinetCurve t) martinetCovector = 0 := by
  simp [subRiemannianHamiltonian_apply, Fin.sum_univ_two]

/-- **Pontryagin abnormal adjoint equation along the Martinet line** with controls `u_0 = 1`,
`u_1 = 0`. -/
theorem martinetCovector_abnormal_adjoint (t : ℝ) (w : ℝ × ℝ × ℝ) :
    deriv (fun _ : ℝ ↦ martinetCovector) t w =
      -(1 * martinetCovector (fderiv ℝ (martinetFrame 0) (martinetCurve t) w) +
        0 * martinetCovector (fderiv ℝ (martinetFrame 1) (martinetCurve t) w)) := by
  rw [deriv_const, zero_apply, fderiv_martinetFrame_zero_apply, fderiv_martinetFrame_one]; simp

/-- **Grushin frame** on `ℝ × ℝ`: `grushinFrame 0 = (1, 0)` and `grushinFrame 1 (x, y) = (0, x)`. -/
def grushinFrame : Fin 2 → (ℝ × ℝ) → (ℝ × ℝ)
  | 0 => fun _ ↦ (1, 0)
  | 1 => fun p ↦ (0, p.1)

/-- Definitional branching formula for `TauCeti.grushinFrame`. -/
theorem grushinFrame_def (i : Fin 2) (p : ℝ × ℝ) :
    grushinFrame i p = if i = 0 then (1, 0) else (0, p.1) := by fin_cases i <;> rfl

/-- First Grushin frame vector field `grushinFrame 0 (x, y) = (1, 0)`. -/
@[simp, grind =]
theorem grushinFrame_zero (p : ℝ × ℝ) : grushinFrame 0 p = (1, 0) := rfl

/-- Second Grushin frame vector field `grushinFrame 1 (x, y) = (0, x)`. -/
@[simp, grind =]
theorem grushinFrame_one (p : ℝ × ℝ) : grushinFrame 1 p = (0, p.1) := rfl

/-- Along `{x = 0}`, the Grushin horizontal distribution has dimension `1`. -/
theorem finrank_frameDistribution_grushinFrame_zero_fst (y : ℝ) :
    Module.finrank ℝ (frameDistribution grushinFrame (0, y)) = 1 := by
  have hspan : frameDistribution grushinFrame (0, y) = Submodule.span ℝ {(1, 0)} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (apply_mem_frameDistribution grushinFrame (0, y) 0))
    rw [frameDistribution_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span rfl
    · change ((0, 0) : ℝ × ℝ) ∈ Submodule.span ℝ {(1, 0)}; exact Submodule.zero_mem _
  rw [hspan, finrank_span_singleton (by simp : ((1, 0) : ℝ × ℝ) ≠ 0)]

/-- **Rank-varying characterization of the Grushin plane**: `finrank = 2` iff `p.1 ≠ 0`. -/
theorem finrank_frameDistribution_grushinFrame_eq_two_iff (p : ℝ × ℝ) :
    Module.finrank ℝ (frameDistribution grushinFrame p) = 2 ↔ p.1 ≠ 0 := by
  constructor
  · intro h hp0
    rcases p with ⟨x, y⟩; dsimp at hp0; subst hp0
    rw [finrank_frameDistribution_grushinFrame_zero_fst] at h; omega
  · intro hp0
    have hli : LinearIndependent ℝ (grushinFrame · p) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      · simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
      · have h2 : c 1 * p.1 = 0 := by simpa [Fin.sum_univ_two] using congrArg Prod.snd hc
        exact (mul_eq_zero.mp h2).resolve_right hp0
    rw [frameDistribution_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- The Fréchet derivative of the constant field `grushinFrame 0` vanishes identically. -/
@[simp]
theorem fderiv_grushinFrame_zero (p : ℝ × ℝ) :
    fderiv ℝ (grushinFrame 0) p = 0 := fderiv_const_apply (1, 0)

/-- Fréchet derivative of `grushinFrame 1` at `p`: `d(G_1)_p(w) = (0, w.1)`. -/
theorem fderiv_grushinFrame_one_apply (p w : ℝ × ℝ) :
    fderiv ℝ (grushinFrame 1) p w = (0, w.1) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL : HasFDerivAt (grushinFrame 1) L p := L.hasFDerivAt
  rw [hL.fderiv]; simp [L]

/-- Lie bracket `[G_0, G_1](p) = (0, 1)` of the Grushin vector fields via Fréchet derivatives. -/
theorem fderiv_grushinFrame_lieBracket (p : ℝ × ℝ) :
    (fderiv ℝ (grushinFrame 1) p) (grushinFrame 0 p) -
      (fderiv ℝ (grushinFrame 0) p) (grushinFrame 1 p) = (0, 1) := by
  rw [fderiv_grushinFrame_one_apply, fderiv_grushinFrame_zero, zero_apply, sub_zero]; rfl

/-- Equivalent `VectorField.lieBracket` form `[G_0, G_1](p) = (0, 1)` on the Grushin plane. -/
theorem lieBracket_grushinFrame (p : ℝ × ℝ) :
    VectorField.lieBracket ℝ (grushinFrame 0) (grushinFrame 1) p = (0, 1) :=
  fderiv_grushinFrame_lieBracket p

/-- **Step-two bracket generation of the Grushin plane** at every `p : ℝ × ℝ`. -/
theorem span_grushinFrame_and_bracket (p : ℝ × ℝ) :
    Submodule.span ℝ {grushinFrame 0 p, grushinFrame 1 p, (0, 1)} = ⊤ := by
  let S : Set (ℝ × ℝ) := {grushinFrame 0 p, grushinFrame 1 p, (0, 1)}
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have h0 : grushinFrame 0 p ∈ Submodule.span ℝ S := Submodule.subset_span (Set.mem_insert _ _)
  have h2 : ((0, 1) : ℝ × ℝ) ∈ Submodule.span ℝ S :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hlin : (a, b) = a • grushinFrame 0 p + b • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hlin]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h2)

end TauCeti
