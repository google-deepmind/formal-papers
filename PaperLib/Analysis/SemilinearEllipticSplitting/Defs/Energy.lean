module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Symmetry

/-!
# Mass Spheres, Focusing Schrödinger Energies, Weak Solutions, and the Nehari Manifold

Variational functionals and weak-solution predicates for stationary focusing nonlinear Schrödinger
equations $-\Delta u + \lambda u + V(x) u = |u|^{p-2} u$ on homogeneous Dirichlet Sobolev spaces
$H_0^1(\Omega) = W_0^{1,2}(\Omega)$ over open domains $\Omega \subseteq \mathbb{R}^N$.

## Main declarations

* `TauCeti.massSphere`: the $L^2(\Omega)$-mass sphere $S_\rho(\Omega)$, with non-vacuity, zero
  exclusion, oddness, zero-extension, translation, and fiber-dilation invariances.
* `TauCeti.autonomousEnergy`, `TauCeti.autonomousAction`: autonomous focusing energy $E_\infty$ and
  action $E_{\lambda,\infty}$ with zero, oddness, translation, zero-extension, and fiber-dilation
  formulas.
* `TauCeti.schrodingerEnergy`, `TauCeti.schrodingerAction`: potential-perturbed focusing energy $E$
  and action $E_\lambda$, additive decompositions over $E_\infty$ / $E_{\lambda,\infty}$, and
  nonnegative-potential monotonicity.
* `TauCeti.IsWeakSchrodingerSol`, `TauCeti.IsAutonomousLimitSol`, `TauCeti.IsMassNehariMember`,
  `TauCeti.IsWeakSchrodingerSol.nehari_eq`: weak Dirichlet solutions, autonomous whole-space
  solutions, Nehari manifold membership, the Nehari identity, and non-vacuity/separation witnesses.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Mass spheres, focusing Schrödinger energies, weak solutions, and the Nehari manifold -/

section EnergiesAndSolutions

variable {N : ℕ}

/-- The $L^2(\Omega)$-mass sphere $S_\rho(\Omega) = \{u \in H_0^1(\Omega) \mid
\|u\|_{L^2(\Omega)} = \rho\}$. -/
def massSphere (Omega : Opens ℝ^[N]) (ρ : ℝ) : Set H₀¹(Omega) :=
  {u : H₀¹(Omega) | ‖W1p.value (u : H¹(Omega))‖ = ρ}

/-- Definitional equality for `TauCeti.massSphere`. -/
theorem massSphere_def (Omega : Opens ℝ^[N]) (ρ : ℝ) :
    massSphere Omega ρ = {u : H₀¹(Omega) | ‖W1p.value (u : H¹(Omega))‖ = ρ} := by rfl

/-- Membership characterization for the $L^2(\Omega)$-mass sphere `TauCeti.massSphere`. -/
@[simp, grind =] theorem mem_massSphere_iff {Omega : Opens ℝ^[N]} {ρ : ℝ} {u : H₀¹(Omega)} :
    u ∈ massSphere Omega ρ ↔ ‖W1p.value (u : H¹(Omega))‖ = ρ := by rfl

/-- Non-vacuity witness: on every nonempty open set $\Omega \subseteq \mathbb{R}^N$ and $\rho > 0$,
$S_\rho(\Omega)$ is nonempty. -/
theorem exists_mem_massSphere {Omega : Opens ℝ^[N]} (hne : (Omega : Set ℝ^[N]).Nonempty) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ u : H₀¹(Omega), u ∈ massSphere Omega ρ := by
  obtain ⟨v, hv⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2) hne
  have hnorm_ne : ‖W1p.value (v : H¹(Omega))‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨(ρ / ‖W1p.value (v : H¹(Omega))‖) • v, ?_⟩
  rw [mem_massSphere_iff, Submodule.coe_smul, map_smul, norm_smul,
    Real.norm_of_nonneg (div_nonneg hρ.le (norm_nonneg _)), div_mul_cancel₀ _ hnorm_ne]

/-- For $\rho \ne 0$, the zero element does not belong to $S_\rho(\Omega)$. -/
theorem zero_notMem_massSphere (Omega : Opens ℝ^[N]) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (0 : H₀¹(Omega)) ∉ massSphere Omega ρ := by
  simp [mem_massSphere_iff, hρ.symm]

/-- Oddness invariance of `massSphere`. -/
@[grind =] theorem neg_mem_massSphere_iff {Omega : Opens ℝ^[N]} {ρ : ℝ} {u : H₀¹(Omega)} :
    -u ∈ massSphere Omega ρ ↔ u ∈ massSphere Omega ρ := by
  simp [mem_massSphere_iff]

/-- Zero-extension invariance of `massSphere`. -/
@[grind =] theorem extendByZeroL_mem_massSphere_iff {Omega Omega' : Opens ℝ^[N]}
    (hsub : Omega ≤ Omega') {ρ : ℝ} {u : H₀¹(Omega)} :
    W1p0.extendByZeroL hsub u ∈ massSphere Omega' ρ ↔ u ∈ massSphere Omega ρ := by
  simp [mem_massSphere_iff]

/-- Whole-space translation invariance of `massSphere`. -/
@[grind =] theorem translateUniv_mem_massSphere_iff (y : ℝ^[N]) {ρ : ℝ} {u : H₀¹(⊤Ω[N])} :
    W1p0.translateUniv y u ∈ massSphere ⊤Ω[N] ρ ↔ u ∈ massSphere ⊤Ω[N] ρ := by
  rw [mem_massSphere_iff, mem_massSphere_iff, W1p0.norm_value_translateUniv y u]

/-- Fiber-dilation invariance of `massSphere`. -/
@[grind =] theorem fiberDilateUniv_mem_massSphere_iff (t : ℝ) (ht : 0 < t) {ρ : ℝ}
    {u : H₀¹(⊤Ω[N])} :
    W1p0.fiberDilateUniv t ht u ∈ massSphere ⊤Ω[N] ρ ↔ u ∈ massSphere ⊤Ω[N] ρ := by
  rw [mem_massSphere_iff, mem_massSphere_iff, W1p0.norm_value_fiberDilateUniv t ht u]

/-- Autonomous focusing Schrödinger energy functional
$E_\infty(u; \Omega) = \frac{1}{2} \|\nabla u\|_{L^2(\Omega)}^2 - \frac{1}{p} \int_\Omega
|u(x)|^p \, dx$. -/
def autonomousEnergy (Omega : Opens ℝ^[N]) (p : ℝ) (u : H₀¹(Omega)) : ℝ :=
  (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 -
    (1 / p) * ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p

/-- Definitional equality for `TauCeti.autonomousEnergy`. -/
theorem autonomousEnergy_def (Omega : Opens ℝ^[N]) (p : ℝ) (u : H₀¹(Omega)) :
    autonomousEnergy Omega p u = (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 -
      (1 / p) * ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p := by rfl

private lemma coeFn_value_zero (Omega : Opens ℝ^[N]) :
    (W1p.value ((0 : H₀¹(Omega)) : H¹(Omega)) : ℝ^[N] → ℝ) =ᵐ[volume.restrict (Omega : Set ℝ^[N])]
      0 := by
  rw [Submodule.coe_zero, map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))

private lemma coeFn_value_neg {Omega : Opens ℝ^[N]} (u : H₀¹(Omega)) :
    (W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) : ℝ^[N] → ℝ) =ᵐ[volume.restrict Omega]
      -(W1p.value (u : H¹(Omega)) : ℝ^[N] → ℝ) := by
  simpa only [Submodule.coe_neg] using W1p.value_neg_ae (u : H¹(Omega))

/-- For $p > 0$, `TauCeti.autonomousEnergy` vanishes at $0 \in H_0^1(\Omega)$. -/
@[simp, grind =] theorem autonomousEnergy_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p) :
    autonomousEnergy Omega p 0 = 0 := by
  rw [autonomousEnergy_def, Submodule.coe_zero, map_zero, norm_zero, map_zero]
  have hae : (fun x ↦ |(0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x| ^ p)
      =ᵐ[volume.restrict (Omega : Set ℝ^[N])] 0 :=
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))).mono fun x hx ↦ by
      change |(0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x| ^ p = 0
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne']
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]; ring

/-- Evenness of `TauCeti.autonomousEnergy` under $u \mapsto -u$. -/
@[simp, grind =] theorem autonomousEnergy_neg (Omega : Opens ℝ^[N]) (p : ℝ) (u : H₀¹(Omega)) :
    autonomousEnergy Omega p (-u) = autonomousEnergy Omega p u := by
  rw [autonomousEnergy_def, autonomousEnergy_def, Submodule.coe_neg, map_neg, norm_neg]
  congr 2
  exact integral_congr_ae ((coeFn_value_neg u).mono fun x hx ↦ by
    change |W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x| ^ p = |W1p.value (u : H¹(Omega)) x| ^ p
    rw [hx, Pi.neg_apply, abs_neg])

private lemma energy_eq_of_parts {p a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (1 / 2 : ℝ) * a₁ ^ 2 - (1 / p) * b₁ = (1 / 2 : ℝ) * a₂ ^ 2 - (1 / p) * b₂ := by
  rw [ha, hb]

private lemma energy_fiber_alg {p t a₁ a₂ b₁ b₂ c : ℝ} (ha : a₁ = t * a₂) (hb : b₁ = c * b₂) :
    (1 / 2 : ℝ) * a₁ ^ 2 - (1 / p) * b₁ =
      (1 / 2 : ℝ) * t ^ 2 * a₂ ^ 2 - (1 / p) * c * b₂ := by
  rw [ha, hb]; ring

private lemma integral_abs_rpow_indicator {Omega : Opens ℝ^[N]} {p : ℝ} (hp : 0 < p)
    {f g : ℝ^[N] → ℝ} (hae : f =ᵐ[volume] (Omega : Set ℝ^[N]).indicator g) :
    (∫ x, |f x| ^ p) = ∫ x in Omega, |g x| ^ p := by
  have heq : (fun x ↦ |f x| ^ p) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (fun x ↦ |g x| ^ p) :=
    hae.mono fun x hx ↦ by
      dsimp only; rw [hx]
      by_cases hxΩ : x ∈ (Omega : Set ℝ^[N]) <;> simp [hxΩ, Real.zero_rpow hp.ne']
  rw [integral_congr_ae heq, integral_indicator Omega.isOpen.measurableSet]

private lemma integral_comp_smul_eucl {t : ℝ} (ht : 0 < t) (g : ℝ^[N] → ℝ) :
    (∫ x, g (t • x)) = t ^ (-(N : ℝ)) * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le), finrank_euclideanSpace_fin,
    smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma integral_abs_rpow_fiber {t : ℝ} (ht : 0 < t) (p : ℝ) {f g : ℝ^[N] → ℝ}
    (hae : f =ᵐ[volume] fun x ↦ t ^ ((N : ℝ) / 2) * g (t • x)) :
    (∫ x, |f x| ^ p) = t ^ ((N : ℝ) * (p - 2) / 2) * ∫ x, |g x| ^ p := by
  have heq : (fun x ↦ |f x| ^ p) =ᵐ[volume]
      fun x ↦ (t ^ ((N : ℝ) / 2)) ^ p * |g (t • x)| ^ p :=
    hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
        Real.mul_rpow (Real.rpow_nonneg ht.le _) (abs_nonneg _)]
  rw [integral_congr_ae heq, integral_const_mul,
    integral_comp_smul_eucl ht (fun x ↦ |g x| ^ p),
    ← mul_assoc ((t ^ ((N : ℝ) / 2)) ^ p), ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
    show (N : ℝ) / 2 * p + -(N : ℝ) = (N : ℝ) * (p - 2) / 2 by ring]

/-- Zero-extension invariance of `autonomousEnergy` for $p > 0$. -/
theorem autonomousEnergy_extendByZeroL_top {Omega : Opens ℝ^[N]} {p : ℝ} (hp : 0 < p)
    (u : H₀¹(Omega)) :
    autonomousEnergy ⊤Ω[N] p (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u) =
      autonomousEnergy Omega p u :=
  energy_eq_of_parts
    (W1p0.norm_gradient_extendByZeroL (E := ℝ^[N]) (mu := volume) (p := 2)
      (le_top : Omega ≤ ⊤Ω[N]) u)
    (by
      simp only [Opens.coe_top, setIntegral_univ]
      exact integral_abs_rpow_indicator hp
        (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u))

/-- Whole-space translation invariance of `autonomousEnergy`. -/
@[grind =] theorem autonomousEnergy_translateUniv (y : ℝ^[N]) (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p (W1p0.translateUniv y u) = autonomousEnergy ⊤Ω[N] p u :=
  energy_eq_of_parts (W1p0.norm_gradient_translateUniv y u)
    (by
      simp only [Opens.coe_top, setIntegral_univ]
      exact W1p0.integral_abs_rpow_translateUniv y p u)

/-- Exact fiber-dilation scaling formula for whole-space `autonomousEnergy`. -/
theorem autonomousEnergy_fiberDilateUniv (t : ℝ) (ht : 0 < t) (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p (W1p0.fiberDilateUniv t ht u) =
      (1 / 2 : ℝ) * t ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * t ^ ((N : ℝ) * (p - 2) / 2) * ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
  energy_fiber_alg (W1p0.norm_gradient_fiberDilateUniv t ht u)
    (by
      simp only [Opens.coe_top, setIntegral_univ]
      exact integral_abs_rpow_fiber ht p (W1p0.value_fiberDilateUniv_ae t ht u))

/-- Autonomous focusing Schrödinger action functional
$E_{\lambda,\infty}(u; \Omega) = E_\infty(u; \Omega) + \frac{\lambda}{2} \|u\|_{L^2(\Omega)}^2$. -/
def autonomousAction (Omega : Opens ℝ^[N]) (p lam : ℝ) (u : H₀¹(Omega)) : ℝ :=
  autonomousEnergy Omega p u + (lam / 2) * ‖W1p.value (u : H¹(Omega))‖ ^ 2

/-- Definitional equality for `TauCeti.autonomousAction`. -/
theorem autonomousAction_def (Omega : Opens ℝ^[N]) (p lam : ℝ) (u : H₀¹(Omega)) :
    autonomousAction Omega p lam u =
      autonomousEnergy Omega p u + (lam / 2) * ‖W1p.value (u : H¹(Omega))‖ ^ 2 := by rfl

/-- For $p > 0$, `TauCeti.autonomousAction` vanishes at $0 \in H_0^1(\Omega)$. -/
@[simp, grind =] theorem autonomousAction_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p)
    (lam : ℝ) : autonomousAction Omega p lam 0 = 0 := by
  simp [autonomousAction_def, autonomousEnergy_zero Omega hp]

/-- Evenness of `TauCeti.autonomousAction` under $u \mapsto -u$. -/
@[simp, grind =] theorem autonomousAction_neg (Omega : Opens ℝ^[N]) (p lam : ℝ) (u : H₀¹(Omega)) :
    autonomousAction Omega p lam (-u) = autonomousAction Omega p lam u := by
  rw [autonomousAction_def, autonomousAction_def, autonomousEnergy_neg, Submodule.coe_neg,
    map_neg, norm_neg]

private lemma action_eq_of_parts {lam e₁ e₂ n₁ n₂ : ℝ} (he : e₁ = e₂) (hn : n₁ = n₂) :
    e₁ + (lam / 2) * n₁ ^ 2 = e₂ + (lam / 2) * n₂ ^ 2 := by
  rw [he, hn]

/-- Whole-space translation invariance of `autonomousAction`. -/
@[grind =] theorem autonomousAction_translateUniv (y : ℝ^[N]) (p lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousAction ⊤Ω[N] p lam (W1p0.translateUniv y u) = autonomousAction ⊤Ω[N] p lam u :=
  action_eq_of_parts (autonomousEnergy_translateUniv y p u) (W1p0.norm_value_translateUniv y u)

/-- Zero-extension invariance of `autonomousAction` for $p > 0$. -/
theorem autonomousAction_extendByZeroL_top {Omega : Opens ℝ^[N]} {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (u : H₀¹(Omega)) :
    autonomousAction ⊤Ω[N] p lam (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u) =
      autonomousAction Omega p lam u :=
  action_eq_of_parts (autonomousEnergy_extendByZeroL_top hp u)
    (W1p0.norm_value_extendByZeroL (E := ℝ^[N]) (mu := volume) (p := 2) (le_top : Omega ≤ ⊤Ω[N]) u)

/-- On $S_\rho(\Omega)$, `autonomousAction` differs from `autonomousEnergy` by
$\frac{\lambda}{2} \rho^2$. -/
theorem autonomousAction_of_mem_massSphere {Omega : Opens ℝ^[N]} {p lam ρ : ℝ} {u : H₀¹(Omega)}
    (hu : u ∈ massSphere Omega ρ) :
    autonomousAction Omega p lam u = autonomousEnergy Omega p u + (lam / 2) * ρ ^ 2 := by
  rw [autonomousAction_def, mem_massSphere_iff.mp hu]

/-- Potential-perturbed focusing Schrödinger energy functional
$E(u) = \frac{1}{2} \|\nabla u\|_{L^2(\Omega)}^2 + \frac{1}{2} \int_\Omega V u^2 \, dx -
\frac{1}{p} \int_\Omega |u|^p \, dx$. -/
def schrodingerEnergy (Omega : Opens ℝ^[N]) (p : ℝ) (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) : ℝ :=
  (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 +
    (1 / 2 : ℝ) * (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) -
    (1 / p) * ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p

/-- Definitional equality for `TauCeti.schrodingerEnergy`. -/
theorem schrodingerEnergy_def (Omega : Opens ℝ^[N]) (p : ℝ) (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) :
    schrodingerEnergy Omega p V u = (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 +
      (1 / 2 : ℝ) * (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) -
      (1 / p) * ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p := by rfl

/-- Decomposition $E(u) = E_\infty(u; \Omega) + \frac{1}{2} \int_\Omega V(x) u(x)^2 \, dx$. -/
theorem schrodingerEnergy_eq_autonomousEnergy_add (Omega : Opens ℝ^[N]) (p : ℝ) (V : ℝ^[N] → ℝ)
    (u : H₀¹(Omega)) :
    schrodingerEnergy Omega p V u = autonomousEnergy Omega p u +
      (1 / 2 : ℝ) * ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 := by
  rw [schrodingerEnergy_def, autonomousEnergy_def]; ring

/-- With zero potential $V = 0$, `TauCeti.schrodingerEnergy` reduces to
`TauCeti.autonomousEnergy`. -/
@[simp, grind =] theorem schrodingerEnergy_zero_pot (Omega : Opens ℝ^[N]) (p : ℝ)
    (u : H₀¹(Omega)) : schrodingerEnergy Omega p 0 u = autonomousEnergy Omega p u := by
  simp [schrodingerEnergy_eq_autonomousEnergy_add]

/-- For $p > 0$, `TauCeti.schrodingerEnergy` vanishes at $0 \in H_0^1(\Omega)$. -/
@[simp, grind =] theorem schrodingerEnergy_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p)
    (V : ℝ^[N] → ℝ) : schrodingerEnergy Omega p V 0 = 0 := by
  rw [schrodingerEnergy_eq_autonomousEnergy_add, autonomousEnergy_zero Omega hp]
  have hae : (fun x ↦ V x * (W1p.value ((0 : H₀¹(Omega)) : H¹(Omega)) x) ^ 2)
      =ᵐ[volume.restrict Omega] 0 :=
    (coeFn_value_zero Omega).mono fun x hx ↦ by
      change V x * (W1p.value ((0 : H₀¹(Omega)) : H¹(Omega)) x) ^ 2 = 0; rw [hx]; simp
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]; ring

/-- Evenness of `TauCeti.schrodingerEnergy` under $u \mapsto -u$. -/
@[simp, grind =] theorem schrodingerEnergy_neg (Omega : Opens ℝ^[N]) (p : ℝ) (V : ℝ^[N] → ℝ)
    (u : H₀¹(Omega)) : schrodingerEnergy Omega p V (-u) = schrodingerEnergy Omega p V u := by
  rw [schrodingerEnergy_eq_autonomousEnergy_add, schrodingerEnergy_eq_autonomousEnergy_add,
    autonomousEnergy_neg]
  congr 2
  exact integral_congr_ae ((coeFn_value_neg u).mono fun x hx ↦ by
    change V x * (W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x) ^ 2 =
      V x * (W1p.value (u : H¹(Omega)) x) ^ 2
    rw [hx, Pi.neg_apply, neg_sq])

/-- When $V(x) \ge 0$ a.e. on $\Omega$, $E_\infty(u; \Omega) \le E(u)$ for $u \in H_0^1(\Omega)$. -/
theorem autonomousEnergy_le_schrodingerEnergy {Omega : Opens ℝ^[N]} (p : ℝ) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) (u : H₀¹(Omega)) :
    autonomousEnergy Omega p u ≤ schrodingerEnergy Omega p V u := by
  rw [schrodingerEnergy_eq_autonomousEnergy_add]
  linarith [integral_nonneg_of_ae
    (hV.mono fun x hx ↦ mul_nonneg hx (sq_nonneg (W1p.value (u : H¹(Omega)) x)))]

/-- Potential-perturbed focusing Schrödinger action functional
$E_\lambda(u) = E(u) + \frac{\lambda}{2} \|u\|_{L^2(\Omega)}^2$. -/
def schrodingerAction (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) : ℝ :=
  schrodingerEnergy Omega p V u + (lam / 2) * ‖W1p.value (u : H¹(Omega))‖ ^ 2

/-- Definitional equality for `TauCeti.schrodingerAction`. -/
theorem schrodingerAction_def (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) :
    schrodingerAction Omega p lam V u =
      schrodingerEnergy Omega p V u + (lam / 2) * ‖W1p.value (u : H¹(Omega))‖ ^ 2 := by rfl

/-- Decomposition $E_\lambda(u) = E_{\lambda,\infty}(u; \Omega) + \frac{1}{2} \int_\Omega
V(x) u(x)^2 \, dx$. -/
theorem schrodingerAction_eq_autonomousAction_add (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ)
    (u : H₀¹(Omega)) :
    schrodingerAction Omega p lam V u = autonomousAction Omega p lam u +
      (1 / 2 : ℝ) * ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 := by
  rw [schrodingerAction_def, schrodingerEnergy_eq_autonomousEnergy_add, autonomousAction_def]; ring

/-- With zero potential $V = 0$, `TauCeti.schrodingerAction` reduces to
`TauCeti.autonomousAction`. -/
@[simp, grind =] theorem schrodingerAction_zero_pot (Omega : Opens ℝ^[N]) (p lam : ℝ)
    (u : H₀¹(Omega)) : schrodingerAction Omega p lam 0 u = autonomousAction Omega p lam u := by
  simp [schrodingerAction_def, autonomousAction_def]

/-- For $p > 0$, `TauCeti.schrodingerAction` vanishes at $0 \in H_0^1(\Omega)$. -/
@[simp, grind =] theorem schrodingerAction_zero (Omega : Opens ℝ^[N]) {p : ℝ} (hp : 0 < p)
    (lam : ℝ) (V : ℝ^[N] → ℝ) : schrodingerAction Omega p lam V 0 = 0 := by
  simp [schrodingerAction_def, schrodingerEnergy_zero Omega hp]

/-- Evenness of `TauCeti.schrodingerAction` under $u \mapsto -u$. -/
@[simp, grind =] theorem schrodingerAction_neg (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ)
    (u : H₀¹(Omega)) :
    schrodingerAction Omega p lam V (-u) = schrodingerAction Omega p lam V u := by
  rw [schrodingerAction_def, schrodingerAction_def, schrodingerEnergy_neg, Submodule.coe_neg,
    map_neg, norm_neg]

/-- When $V(x) \ge 0$ a.e. on $\Omega$, $E_{\lambda,\infty}(u; \Omega) \le E_\lambda(u)$. -/
theorem autonomousAction_le_schrodingerAction {Omega : Opens ℝ^[N]} (p lam : ℝ) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) (u : H₀¹(Omega)) :
    autonomousAction Omega p lam u ≤ schrodingerAction Omega p lam V u := by
  rw [autonomousAction_def, schrodingerAction_def]
  linarith [autonomousEnergy_le_schrodingerEnergy p hV u]

/-- On $S_\rho(\Omega)$, `schrodingerAction` differs from `schrodingerEnergy` by
$\frac{\lambda}{2} \rho^2$. -/
theorem schrodingerAction_of_mem_massSphere {Omega : Opens ℝ^[N]} {p lam ρ : ℝ} {V : ℝ^[N] → ℝ}
    {u : H₀¹(Omega)} (hu : u ∈ massSphere Omega ρ) :
    schrodingerAction Omega p lam V u = schrodingerEnergy Omega p V u + (lam / 2) * ρ ^ 2 := by
  rw [schrodingerAction_def, mem_massSphere_iff.mp hu]

/-- Weak homogeneous Dirichlet solution $u \in H_0^1(\Omega)$ of
$-\Delta u + \lambda u + V(x) u = |u|^{p-2} u$ in $\Omega$. -/
def IsWeakSchrodingerSol (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) :
    Prop :=
  ∀ v : H₀¹(Omega),
    Integrable (fun x ↦ V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
      (volume.restrict Omega) ∧
    Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
      W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
    ⟪W1p.gradient (u : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
        lam * ⟪W1p.value (u : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
        (∫ x in Omega, V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) =
      ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
        W1p.value (v : H¹(Omega)) x

/-- Definitional equality for `TauCeti.IsWeakSchrodingerSol`. -/
theorem isWeakSchrodingerSol_def (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ)
    (u : H₀¹(Omega)) :
    IsWeakSchrodingerSol Omega p lam V u = ∀ v : H₀¹(Omega),
      Integrable (fun x ↦ V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
        W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      ⟪W1p.gradient (u : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) =
        ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
          W1p.value (v : H¹(Omega)) x := by rfl

/-- Characterization of `TauCeti.IsWeakSchrodingerSol` via testing against all
$v \in H_0^1(\Omega)$. -/
@[simp, grind =] theorem isWeakSchrodingerSol_iff {Omega : Opens ℝ^[N]} {p lam : ℝ}
    {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)} :
    IsWeakSchrodingerSol Omega p lam V u ↔ ∀ v : H₀¹(Omega),
      Integrable (fun x ↦ V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
        W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) ∧
      ⟪W1p.gradient (u : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) =
        ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
          W1p.value (v : H¹(Omega)) x := by rfl

/-- Set-integral weak formulation of `TauCeti.IsWeakSchrodingerSol`. -/
theorem IsWeakSchrodingerSol.integral_eq {Omega : Opens ℝ^[N]} {p lam : ℝ} {V : ℝ^[N] → ℝ}
    {u : H₀¹(Omega)} (h : IsWeakSchrodingerSol Omega p lam V u) (v : H₀¹(Omega)) :
    (∫ x in Omega, ⟪W1p.gradient (u : H¹(Omega)) x, W1p.gradient (v : H¹(Omega)) x⟫_ℝ) +
      lam * (∫ x in Omega, W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) +
      (∫ x in Omega, V x * W1p.value (u : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x) =
    ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
      W1p.value (v : H¹(Omega)) x := by
  have hv := (h v).2.2
  rwa [W1p.inner_gradient_eq_setIntegral, W1p.inner_value_eq_setIntegral] at hv

/-- The zero element $0 \in H_0^1(\Omega)$ is a weak solution for every $p, \lambda, V$. -/
theorem isWeakSchrodingerSol_zero (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ) :
    IsWeakSchrodingerSol Omega p lam V 0 := by
  intro v
  rw [Submodule.coe_zero, map_zero, map_zero, inner_zero_left, inner_zero_left]
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))
  have h1 : (fun x ↦ V x * (0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x *
        W1p.value (v : H¹(Omega)) x) =ᵐ[volume.restrict (Omega : Set ℝ^[N])] 0 :=
    hz.mono fun x hx ↦ by
      change V x * (0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x *
        W1p.value (v : H¹(Omega)) x = 0
      rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  have h2 : (fun x ↦ |(0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x| ^ (p - 2) *
        (0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x * W1p.value (v : H¹(Omega)) x)
      =ᵐ[volume.restrict (Omega : Set ℝ^[N])] 0 :=
    hz.mono fun x hx ↦ by
      change |(0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x| ^ (p - 2) *
        (0 : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N]))) x * W1p.value (v : H¹(Omega)) x = 0
      rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  refine ⟨(integrable_zero _ _ _).congr h1.symm, (integrable_zero _ _ _).congr h2.symm, ?_⟩
  rw [integral_congr_ae h1, integral_congr_ae h2, Pi.zero_def, integral_zero]; ring

private lemma integrable_and_setIntegral_neg_pot {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V f g h : α → ℝ} (hint : Integrable (fun x ↦ V x * f x * h x) μ)
    (hae : ∀ᵐ x ∂μ, g x = -f x) :
    Integrable (fun x ↦ V x * g x * h x) μ ∧
      (∫ x, V x * g x * h x ∂μ) = -(∫ x, V x * f x * h x ∂μ) := by
  have heq : (fun x ↦ V x * g x * h x) =ᵐ[μ] fun x ↦ -(V x * f x * h x) :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx]; ring
  exact ⟨hint.neg.congr heq.symm, (integral_congr_ae heq).trans (integral_neg _)⟩

private lemma integrable_and_setIntegral_neg_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} {f g h : α → ℝ} (hint : Integrable (fun x ↦ |f x| ^ (p - 2) * f x * h x) μ)
    (hae : ∀ᵐ x ∂μ, g x = -f x) :
    Integrable (fun x ↦ |g x| ^ (p - 2) * g x * h x) μ ∧
      (∫ x, |g x| ^ (p - 2) * g x * h x ∂μ) = -(∫ x, |f x| ^ (p - 2) * f x * h x ∂μ) := by
  have heq : (fun x ↦ |g x| ^ (p - 2) * g x * h x) =ᵐ[μ]
      fun x ↦ -(|f x| ^ (p - 2) * f x * h x) :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx, abs_neg]; ring
  exact ⟨hint.neg.congr heq.symm, (integral_congr_ae heq).trans (integral_neg _)⟩

private lemma neg_weak_eq_alg {lam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ} (ha : a₁ = -a₂) (hb : b₁ = -b₂)
    (hc : c₁ = -c₂) (hd : d₁ = -d₂) (h0 : a₂ + lam * b₂ + c₂ = d₂) : a₁ + lam * b₁ + c₁ = d₁ := by
  rw [ha, hb, hc, hd, mul_neg, ← neg_add, ← neg_add, h0]

private lemma inner_gradient_neg_left {Omega : Opens ℝ^[N]} (u v : H₀¹(Omega)) :
    ⟪W1p.gradient ((-u : H₀¹(Omega)) : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ =
      -⟪W1p.gradient (u : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ := by
  rw [Submodule.coe_neg, map_neg, inner_neg_left]

private lemma inner_value_neg_left {Omega : Opens ℝ^[N]} (u v : H₀¹(Omega)) :
    ⟪W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ =
      -⟪W1p.value (u : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ := by
  rw [Submodule.coe_neg, map_neg, inner_neg_left]

private lemma value_neg_pointwise_ae {Omega : Opens ℝ^[N]} (u : H₀¹(Omega)) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
      W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x = -W1p.value (u : H¹(Omega)) x := by
  rw [Submodule.coe_neg]
  exact W1p.value_neg_ae (mu := volume) (Omega := Omega) (p := 2) (u : H¹(Omega))

private lemma neg_weak_part1 {Omega : Opens ℝ^[N]} {p lam : ℝ} {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)}
    (h : IsWeakSchrodingerSol Omega p lam V u) (v : H₀¹(Omega)) :
    Integrable (fun x ↦ V x * W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x *
      W1p.value (v : H¹(Omega)) x) (volume.restrict Omega) :=
  (integrable_and_setIntegral_neg_pot (h v).1 (value_neg_pointwise_ae u)).1

private lemma neg_weak_part2 {Omega : Opens ℝ^[N]} {p lam : ℝ} {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)}
    (h : IsWeakSchrodingerSol Omega p lam V u) (v : H₀¹(Omega)) :
    Integrable (fun x ↦ |W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x| ^ (p - 2) *
      W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x)
      (volume.restrict Omega) :=
  (integrable_and_setIntegral_neg_rpow (h v).2.1 (value_neg_pointwise_ae u)).1

private lemma neg_weak_part3 {Omega : Opens ℝ^[N]} {p lam : ℝ} {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)}
    (h : IsWeakSchrodingerSol Omega p lam V u) (v : H₀¹(Omega)) :
    ⟪W1p.gradient ((-u : H₀¹(Omega)) : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ +
        lam * ⟪W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ +
        (∫ x in Omega, V x * W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x *
          W1p.value (v : H¹(Omega)) x) =
      ∫ x in Omega, |W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x| ^ (p - 2) *
        W1p.value ((-u : H₀¹(Omega)) : H¹(Omega)) x * W1p.value (v : H¹(Omega)) x :=
  neg_weak_eq_alg (inner_gradient_neg_left u v) (inner_value_neg_left u v)
    (integrable_and_setIntegral_neg_pot (h v).1 (value_neg_pointwise_ae u)).2
    (integrable_and_setIntegral_neg_rpow (h v).2.1 (value_neg_pointwise_ae u)).2
    (h v).2.2

/-- Oddness symmetry: if $u \in H_0^1(\Omega)$ solves $-\Delta u + \lambda u + V u = |u|^{p-2} u$
weakly in $\Omega$, then so does $-u$. -/
theorem IsWeakSchrodingerSol.neg {Omega : Opens ℝ^[N]} {p lam : ℝ} {V : ℝ^[N] → ℝ}
    {u : H₀¹(Omega)} (h : IsWeakSchrodingerSol Omega p lam V u) :
    IsWeakSchrodingerSol Omega p lam V (-u) :=
  fun v ↦ ⟨neg_weak_part1 h v, neg_weak_part2 h v, neg_weak_part3 h v⟩

/-- Autonomous whole-space weak solution $u \in H^1(\mathbb{R}^N)$ of
$-\Delta u + \lambda u = |u|^{p-2} u$ on $\mathbb{R}^N$. -/
def IsAutonomousLimitSol (p lam : ℝ) (u : H₀¹(⊤Ω[N])) : Prop :=
  IsWeakSchrodingerSol ⊤Ω[N] p lam 0 u

/-- Definitional equality for `TauCeti.IsAutonomousLimitSol`. -/
theorem isAutonomousLimitSol_def (p lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    IsAutonomousLimitSol p lam u = IsWeakSchrodingerSol ⊤Ω[N] p lam 0 u := by rfl

/-- Characterization of `TauCeti.IsAutonomousLimitSol` as a zero-potential whole-space
`TauCeti.IsWeakSchrodingerSol`. -/
@[grind =] theorem isAutonomousLimitSol_iff {p lam : ℝ} {u : H₀¹(⊤Ω[N])} :
    IsAutonomousLimitSol p lam u ↔ IsWeakSchrodingerSol ⊤Ω[N] p lam 0 u := by rfl

/-- The zero element $0 \in H^1(\mathbb{R}^N)$ is an autonomous whole-space solution for every
$p, \lambda \in \mathbb{R}$. -/
theorem isAutonomousLimitSol_zero (p lam : ℝ) :
    IsAutonomousLimitSol p lam (0 : H₀¹(⊤Ω[N])) :=
  isWeakSchrodingerSol_zero ⊤Ω[N] p lam 0

/-- Oddness symmetry for autonomous whole-space solutions. -/
theorem IsAutonomousLimitSol.neg {p lam : ℝ} {u : H₀¹(⊤Ω[N])}
    (h : IsAutonomousLimitSol p lam u) : IsAutonomousLimitSol p lam (-u) :=
  IsWeakSchrodingerSol.neg h

private lemma inner_l2_eq_of_ae_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y : ℝ^[N]) (f₁ g₁ f₂ g₂ : Lp F 2 (volume.restrict ⊤Ω[N]))
    (hf : (f₁ : ℝ^[N] → F) =ᵐ[volume] fun x ↦ f₂ (x - y))
    (hg : (g₁ : ℝ^[N] → F) =ᵐ[volume] fun x ↦ g₂ (x - y)) : ⟪f₁, g₁⟫_ℝ = ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume] fun x ↦ ⟪f₂ (x - y), g₂ (x - y)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by change ⟪f₁ x, g₁ x⟫_ℝ = _; rw [hxf, hxg])
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ)

private lemma integrable_and_integral_sub_right {p : ℝ} {f₁ g₁ f₂ g₂ : ℝ^[N] → ℝ} {y : ℝ^[N]}
    (hf : f₁ =ᵐ[volume] fun x ↦ f₂ (x - y)) (hg : g₁ =ᵐ[volume] fun x ↦ g₂ (x - y))
    (hint : Integrable (fun x ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x) volume) :
    Integrable (fun x ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) volume ∧
      (∫ x, |f₁ x| ^ (p - 2) * f₁ x * g₁ x) = ∫ x, |f₂ x| ^ (p - 2) * f₂ x * g₂ x := by
  have hae : (fun x ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) =ᵐ[volume]
      (fun x ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x) ∘ fun x ↦ x - y :=
    hf.mp (hg.mono fun x hxg hxf ↦ by dsimp only [Function.comp_apply]; rw [hxf, hxg])
  refine ⟨((measurePreserving_sub_right volume y).integrable_comp_of_integrable hint).congr
    hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x)

private lemma tr_weak_eq_alg {lam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc1 : c₁ = 0) (hc2 : c₂ = 0) (hd : d₁ = d₂) (h0 : a₂ + lam * b₂ + c₂ = d₂) :
    a₁ + lam * b₁ + c₁ = d₁ := by
  rw [ha, hb, hc1, hd]; rw [hc2] at h0; exact h0

private lemma eq_translateUniv_neg (y : ℝ^[N]) (v : H₀¹(⊤Ω[N])) :
    v = W1p0.translateUniv y (W1p0.translateUniv (-y) v) := by
  simpa only [W1p0.translateUniv_symm] using
    ((W1p0.translateUniv y).apply_symm_apply v).symm

private lemma value_eq_ae_translateUniv_neg (y : ℝ^[N]) (v : H₀¹(⊤Ω[N])) :
    (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (W1p0.translateUniv (-y) v : H¹(⊤Ω[N])) (x - y) := by
  have heq : (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =
      W1p.value (W1p0.translateUniv y (W1p0.translateUniv (-y) v) : H¹(⊤Ω[N])) :=
    congrArg (fun w : H₀¹(⊤Ω[N]) ↦ (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
      (eq_translateUniv_neg y v)
  rw [heq]
  exact W1p0.value_translateUniv_ae y (W1p0.translateUniv (-y) v)

private lemma gradient_eq_ae_translateUniv_neg (y : ℝ^[N]) (v : H₀¹(⊤Ω[N])) :
    (W1p.gradient (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ W1p.gradient (W1p0.translateUniv (-y) v : H¹(⊤Ω[N])) (x - y) := by
  have heq : (W1p.gradient (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =
      W1p.gradient (W1p0.translateUniv y (W1p0.translateUniv (-y) v) : H¹(⊤Ω[N])) :=
    congrArg (fun w : H₀¹(⊤Ω[N]) ↦ (W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]))
      (eq_translateUniv_neg y v)
  rw [heq]
  exact W1p0.gradient_translateUniv_ae y (W1p0.translateUniv (-y) v)

private lemma tr_weak_part2 {p lam : ℝ} {u : H₀¹(⊤Ω[N])}
    (h : IsAutonomousLimitSol p lam u) (y : ℝ^[N]) (v : H₀¹(⊤Ω[N])) :
    Integrable (fun x ↦ |W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x)
      (volume.restrict ⊤Ω[N]) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
  exact (integrable_and_integral_sub_right (W1p0.value_translateUniv_ae y u)
    (value_eq_ae_translateUniv_neg y v)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using
      (h (W1p0.translateUniv (-y) v)).2.1)).1

private lemma tr_weak_part3 {p lam : ℝ} {u : H₀¹(⊤Ω[N])}
    (h : IsAutonomousLimitSol p lam u) (y : ℝ^[N]) (v : H₀¹(⊤Ω[N])) :
    ⟪W1p.gradient (W1p0.translateUniv y u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
        lam * ⟪W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
        (∫ x in (⊤Ω[N] : Set ℝ^[N]), (0 : ℝ^[N] → ℝ) x *
          W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]),
        |W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x :=
  tr_weak_eq_alg
    (inner_l2_eq_of_ae_sub y _ _ _ _ (W1p0.gradient_translateUniv_ae y u)
      (gradient_eq_ae_translateUniv_neg y v))
    (inner_l2_eq_of_ae_sub y _ _ _ _ (W1p0.value_translateUniv_ae y u)
      (value_eq_ae_translateUniv_neg y v))
    (by simp only [Pi.zero_apply, zero_mul, integral_zero])
    (by simp only [Pi.zero_apply, zero_mul, integral_zero])
    (by
      simp only [Opens.coe_top, setIntegral_univ]
      exact (integrable_and_integral_sub_right (W1p0.value_translateUniv_ae y u)
        (value_eq_ae_translateUniv_neg y v)
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using
          (h (W1p0.translateUniv (-y) v)).2.1)).2)
    (h (W1p0.translateUniv (-y) v)).2.2

/-- Spatial translation invariance of autonomous whole-space solutions. -/
theorem IsAutonomousLimitSol.translateUniv {p lam : ℝ} {u : H₀¹(⊤Ω[N])}
    (h : IsAutonomousLimitSol p lam u) (y : ℝ^[N]) :
    IsAutonomousLimitSol p lam (W1p0.translateUniv y u) :=
  fun v ↦
    ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero ℝ^[N] ℝ _,
      tr_weak_part2 h y v, tr_weak_part3 h y v⟩

/-- **Nehari identity for weak Schrödinger solutions** ($p > 2$). -/
theorem IsWeakSchrodingerSol.nehari_eq {Omega : Opens ℝ^[N]} {p lam : ℝ} (hp : 2 < p)
    {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)} (h : IsWeakSchrodingerSol Omega p lam V u) :
    Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) ∧
    Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p) (volume.restrict Omega) ∧
    ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (u : H¹(Omega))‖ ^ 2 +
        (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) =
      ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p := by
  obtain ⟨hV_int, hp_int, heq⟩ := h u
  have hV_ae : (fun x ↦ V x * W1p.value (u : H¹(Omega)) x * W1p.value (u : H¹(Omega)) x)
      =ᵐ[volume.restrict Omega] fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2 :=
    Eventually.of_forall fun _ ↦ by dsimp only; ring
  have hp_ae : (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ (p - 2) * W1p.value (u : H¹(Omega)) x *
        W1p.value (u : H¹(Omega)) x) =ᵐ[volume.restrict Omega]
      fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p :=
    Eventually.of_forall fun x ↦ by
      dsimp only
      by_cases hx0 : W1p.value (u : H¹(Omega)) x = 0
      · simp [hx0, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx0),
          sub_add_cancel]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    integral_congr_ae hV_ae, integral_congr_ae hp_ae] at heq
  exact ⟨hV_int.congr hV_ae, hp_int.congr hp_ae, heq⟩

/-- Membership of $u \in H_0^1(\Omega)$ in the Nehari manifold $\mathcal{N}_\lambda(\Omega; V)$. -/
def IsMassNehariMember (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) :
    Prop :=
  u ≠ 0 ∧
    Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) ∧
    Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p) (volume.restrict Omega) ∧
    ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (u : H¹(Omega))‖ ^ 2 +
        (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) =
      ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p

/-- Definitional equality for `TauCeti.IsMassNehariMember`. -/
theorem isMassNehariMember_def (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ)
    (u : H₀¹(Omega)) :
    IsMassNehariMember Omega p lam V u = (u ≠ 0 ∧
      Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p) (volume.restrict Omega) ∧
      ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (u : H¹(Omega))‖ ^ 2 +
          (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) =
        ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p) := by rfl

/-- Characterization of Nehari manifold membership `TauCeti.IsMassNehariMember`. -/
@[simp, grind =] theorem isMassNehariMember_iff {Omega : Opens ℝ^[N]} {p lam : ℝ}
    {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)} :
    IsMassNehariMember Omega p lam V u ↔ u ≠ 0 ∧
      Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p) (volume.restrict Omega) ∧
      ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (u : H¹(Omega))‖ ^ 2 +
          (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) =
        ∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p := by rfl

/-- Every nonzero weak Schrödinger solution $u \in H_0^1(\Omega)$ for $p > 2$ belongs to the
Nehari manifold $\mathcal{N}_\lambda(\Omega; V)$. -/
theorem IsWeakSchrodingerSol.isMassNehariMember {Omega : Opens ℝ^[N]} {p lam : ℝ} (hp : 2 < p)
    {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)} (hsol : IsWeakSchrodingerSol Omega p lam V u) (hu : u ≠ 0) :
    IsMassNehariMember Omega p lam V u := ⟨hu, hsol.nehari_eq hp⟩

/-- The zero element never belongs to the Nehari manifold $\mathcal{N}_\lambda(\Omega; V)$. -/
theorem not_isMassNehariMember_zero (Omega : Opens ℝ^[N]) (p lam : ℝ) (V : ℝ^[N] → ℝ) :
    ¬ IsMassNehariMember Omega p lam V 0 := fun h ↦ h.1 rfl

/-- Non-vacuity witness: on any nonempty open set $\Omega \subseteq \mathbb{R}^N$ and $p > 0$,
there exist $\lambda \in \mathbb{R}$ and $u \in H_0^1(\Omega)$ in
$\mathcal{N}_\lambda(\Omega; 0)$. -/
theorem exists_isMassNehariMember_zero_pot {Omega : Opens ℝ^[N]}
    (hne : (Omega : Set ℝ^[N]).Nonempty) {p : ℝ} (hp : 0 < p) :
    ∃ (lam : ℝ) (u : H₀¹(Omega)), IsMassNehariMember Omega p lam 0 u := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Omega.isOpen.mem_nhds hx₀)
  let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let u : H₀¹(Omega) :=
    ⟨W1p.ofTestFunctionₗ volume Omega 2 phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hphi_ae : (W1p.value (u : H¹(Omega)) : ℝ^[N] → ℝ) =ᵐ[volume.restrict Omega] g :=
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) phi
  have hu_ne : u ≠ 0 := by
    intro h0
    have hphi0 : phi = 0 := W1p.ofTestFunctionₗ_injective (mu := volume) (Omega := Omega) (p := 2)
      (by simpa [u] using congrArg Subtype.val h0)
    linarith [show g x₀ = 0 by simpa [phi] using congrArg (fun q : 𝓓(Omega, ℝ) ↦ q x₀) hphi0]
  have hval_ne : W1p.value (u : H¹(Omega)) ≠ 0 := fun h0 ↦ hu_ne <|
    W1p0.ext_value (mu := volume) (p := 2) (by rwa [Submodule.coe_zero, map_zero])
  have hint_g : Integrable (fun x ↦ |g x| ^ p) (volume.restrict Omega) :=
    ((hg.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (hgc.comp_left (g := fun s : ℝ ↦ |s| ^ p)
        (by rw [abs_zero, Real.zero_rpow hp.ne']))).integrableOn
  have hint_u : Integrable (fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p) (volume.restrict Omega) :=
    hint_g.congr (hphi_ae.symm.mono fun x hx ↦ congrArg (fun s : ℝ ↦ |s| ^ p) hx)
  let lam : ℝ :=
    ((∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p) - ‖W1p.gradient (u : H¹(Omega))‖ ^ 2) /
      ‖W1p.value (u : H¹(Omega))‖ ^ 2
  refine ⟨lam, u, hu_ne, by simp, hint_u, ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hval_ne)), add_sub_cancel]

/-- Separation witness: on any nonempty open set $\Omega \subseteq \mathbb{R}^N$ and for $p > 2$
and $V$, there exist $\lambda \in \mathbb{R}$ and $u \ne 0$ failing `IsWeakSchrodingerSol`. -/
theorem exists_not_isWeakSchrodingerSol {Omega : Opens ℝ^[N]} (hne : (Omega : Set ℝ^[N]).Nonempty)
    {p : ℝ} (hp : 2 < p) (V : ℝ^[N] → ℝ) :
    ∃ (lam : ℝ) (u : H₀¹(Omega)), u ≠ 0 ∧ ¬ IsWeakSchrodingerSol Omega p lam V u := by
  obtain ⟨u, hu_sph⟩ := exists_mem_massSphere hne zero_lt_one
  have hu_ne : u ≠ 0 := fun h0 ↦ zero_notMem_massSphere Omega one_ne_zero (h0 ▸ hu_sph)
  let lam : ℝ :=
    (∫ x in Omega, |W1p.value (u : H¹(Omega)) x| ^ p) -
      (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) + 1
  refine ⟨lam, u, hu_ne, fun hsol ↦ ?_⟩
  obtain ⟨_, _, hneh⟩ := hsol.nehari_eq hp
  rw [mem_massSphere_iff.mp hu_sph, one_pow, mul_one] at hneh
  dsimp [lam] at hneh
  linarith [sq_nonneg ‖W1p.gradient (u : H¹(Omega))‖]

/-- Separation witness: for every $p > 2$, there exist $\lambda \in \mathbb{R}$ and
$u \in H^1(\mathbb{R}^N) \setminus \{0\}$ failing `TauCeti.IsAutonomousLimitSol`. -/
theorem exists_not_isAutonomousLimitSol {p : ℝ} (hp : 2 < p) :
    ∃ (lam : ℝ) (u : H₀¹(⊤Ω[N])), u ≠ 0 ∧ ¬ IsAutonomousLimitSol p lam u :=
  exists_not_isWeakSchrodingerSol (Omega := ⊤Ω[N]) Set.univ_nonempty hp 0

end EnergiesAndSolutions

end TauCeti
