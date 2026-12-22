module

public import PaperLib.Analysis.Sobolev.Rellich

/-!
# Whole-Space Biharmonic Plate Energy Solutions, Primitives, and Uniqueness

This module develops the foundational energy-solution framework for the homogeneous whole-space
biharmonic plate equation $u_{tt} + \Delta^2 u = 0$ on an arbitrary finite-dimensional real inner
product space $E$ equipped with Lebesgue measure `volume`:

1. **Energy solution predicate** (`TauCeti.PDE.IsPlateEnergySolution`):
   a curve $u : \mathbb{R} \to W^{2,2}(E)$ with continuous trajectory, differentiable
   $L^2$-valued displacement $t \mapsto u(t)$, continuous velocity $t \mapsto u_t(t)$ in $L^2(E)$,
   initial conditions $u(0) = u_0$ and $u_t(0) = u_1$, and weak fourth-order evolution identity
   $\frac{\mathrm{d}}{\mathrm{d}t}\langle u_t(t), \psi\rangle_{L^2} = -\langle \Delta_w u(t),
   \Delta_w \psi\rangle_{L^2}$ for all $\psi \in W^{2,2}(E)$ and $t \in \mathbb{R}$, closed under
   real vector-space operations (`zero`, `add`, `neg`, `sub`, `smul`).
2. **Plate energy functional** (`TauCeti.PDE.plateEnergy`):
   $\mathcal{E}(u, t) = \frac{1}{2}\bigl(\|u_t(t)\|_{L^2}^2 + \|\Delta_w u(t)\|_{L^2}^2\bigr)$.
3. **Temporal primitive and Section 2 energy identity** (`TauCeti.PDE.platePrimitive`,
   `TauCeti.PDE.platePrimitive_energy_identity`):
   for $U(t) = \int_0^t u(s)\,\mathrm{d}s \in W^{2,2}(E)$, integrating the weak evolution equation
   against any $\psi \in W^{2,2}(E)$ and testing with $\psi = u(t)$ yields
   $\frac{1}{2}\bigl(\|u(t)\|_{L^2}^2 + \|\Delta_w U(t)\|_{L^2}^2\bigr)
   = \frac{1}{2}\|u_0\|_{L^2}^2 + \langle u_1, U(t)\rangle_{L^2}$ for every $t \in \mathbb{R}$.
4. **Unconditional uniqueness** (`TauCeti.PDE.eq_zero_of_isPlateEnergySolution_zero`,
   `TauCeti.PDE.eq_of_isPlateEnergySolution`):
   uniqueness of whole-space energy solutions for all $t \in \mathbb{R}$ directly from the
   primitive energy identity and $W^{2,2}$-value injectivity.

## Main declarations

* `TauCeti.PDE.IsPlateEnergySolution`, `TauCeti.PDE.isPlateEnergySolution_def`,
  `TauCeti.PDE.IsPlateEnergySolution.continuous`,
  `TauCeti.PDE.IsPlateEnergySolution.differentiable_value`,
  `TauCeti.PDE.IsPlateEnergySolution.hasDerivAt_value`,
  `TauCeti.PDE.IsPlateEnergySolution.continuous_deriv_value`,
  `TauCeti.PDE.IsPlateEnergySolution.at_zero`,
  `TauCeti.PDE.IsPlateEnergySolution.deriv_at_zero`,
  `TauCeti.PDE.IsPlateEnergySolution.hasDerivAt_inner_velocity`,
  `TauCeti.PDE.IsPlateEnergySolution.zero`, `TauCeti.PDE.IsPlateEnergySolution.add`,
  `TauCeti.PDE.IsPlateEnergySolution.neg`, `TauCeti.PDE.IsPlateEnergySolution.sub`,
  `TauCeti.PDE.IsPlateEnergySolution.smul`.
* `TauCeti.PDE.plateEnergy`, `TauCeti.PDE.plateEnergy_def`,
  `TauCeti.PDE.plateEnergy_nonneg`, `TauCeti.PDE.plateEnergy_zero_of_isPlateEnergySolution`.
* `TauCeti.PDE.platePrimitive`, `TauCeti.PDE.platePrimitive_def`,
  `TauCeti.PDE.platePrimitive_zero`, `TauCeti.PDE.hasDerivAt_platePrimitive`,
  `TauCeti.PDE.value_platePrimitive`, `TauCeti.PDE.weakLaplacianCLM_platePrimitive`,
  `TauCeti.PDE.inner_deriv_value_add_inner_weakLaplacianCLM_platePrimitive`,
  `TauCeti.PDE.platePrimitive_energy_identity`.
* `TauCeti.PDE.eq_zero_of_isPlateEnergySolution_zero`,
  `TauCeti.PDE.eq_of_isPlateEnergySolution`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma value_two_zero :
    Wkp.value 2 (0 : Wkp (volume : Measure E) ⊤ 2 2) = 0 := by
  rw [← Wkp.valueL_apply, map_zero]

/-! ### Energy Solution Predicate and Vector-Space Structure -/

section EnergySolution

/-- An **energy solution** of the homogeneous whole-space biharmonic plate equation
$u_{tt} + \Delta^2 u = 0$ on $E$ with initial data $(u_0, u_1) \in W^{2,2}(E) \times L^2(E)$:
$u \in C(\mathbb{R}; W^{2,2}(E))$ with $u \in C^1(\mathbb{R}; L^2(E))$, initial data $u(0) = u_0$
and $u_t(0) = u_1$, and weak PDE
$\frac{\mathrm{d}}{\mathrm{d}t}\langle u_t(t), \psi\rangle_{L^2}
= -\langle \Delta_w u(t), \Delta_w \psi\rangle_{L^2}$ for all $\psi \in W^{2,2}(E)$ and
$t \in \mathbb{R}$. -/
def IsPlateEnergySolution
    (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2)
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) : Prop :=
  Continuous u ∧
    Differentiable ℝ (fun s ↦ Wkp.value 2 (u s)) ∧
    Continuous (fun t ↦ deriv (fun s ↦ Wkp.value 2 (u s)) t) ∧
    u 0 = u₀ ∧
    deriv (fun s ↦ Wkp.value 2 (u s)) 0 = u₁ ∧
    ∀ (ψ : Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ),
      HasDerivAt
        (fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 (u τ)) s, Wkp.value 2 ψ⟫_ℝ)
        (-⟪Wkp.weakLaplacianCLM (u t), Wkp.weakLaplacianCLM ψ⟫_ℝ) t

/-- Definitional unfolding of `TauCeti.PDE.IsPlateEnergySolution`. -/
theorem isPlateEnergySolution_def
    (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2)
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    IsPlateEnergySolution u u₀ u₁ ↔
      Continuous u ∧
        Differentiable ℝ (fun s ↦ Wkp.value 2 (u s)) ∧
        Continuous (fun t ↦ deriv (fun s ↦ Wkp.value 2 (u s)) t) ∧
        u 0 = u₀ ∧
        deriv (fun s ↦ Wkp.value 2 (u s)) 0 = u₁ ∧
        ∀ (ψ : Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ),
          HasDerivAt
            (fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 (u τ)) s, Wkp.value 2 ψ⟫_ℝ)
            (-⟪Wkp.weakLaplacianCLM (u t), Wkp.weakLaplacianCLM ψ⟫_ℝ) t :=
  Iff.rfl

section Projections

variable {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
  {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
  {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}

/-- A plate energy solution is continuous into $W^{2,2}(E)$. -/
theorem IsPlateEnergySolution.continuous (hu : IsPlateEnergySolution u u₀ u₁) : Continuous u :=
  hu.1

/-- The $L^2$-value curve of a plate energy solution is differentiable on $\mathbb{R}$. -/
theorem IsPlateEnergySolution.differentiable_value (hu : IsPlateEnergySolution u u₀ u₁) :
    Differentiable ℝ (fun s ↦ Wkp.value 2 (u s)) :=
  hu.2.1

/-- At every time $t$, the $L^2$-value curve of a plate energy solution has derivative equal to
`deriv (fun s ↦ Wkp.value 2 (u s)) t`. -/
theorem IsPlateEnergySolution.hasDerivAt_value (hu : IsPlateEnergySolution u u₀ u₁) (t : ℝ) :
    HasDerivAt (fun s ↦ Wkp.value 2 (u s)) (deriv (fun s ↦ Wkp.value 2 (u s)) t) t :=
  (hu.differentiable_value t).hasDerivAt

/-- The $L^2$-velocity curve of a plate energy solution is continuous on $\mathbb{R}$. -/
theorem IsPlateEnergySolution.continuous_deriv_value (hu : IsPlateEnergySolution u u₀ u₁) :
    Continuous (fun t ↦ deriv (fun s ↦ Wkp.value 2 (u s)) t) :=
  hu.2.2.1

/-- A plate energy solution satisfies the initial displacement condition $u(0) = u_0$. -/
theorem IsPlateEnergySolution.at_zero (hu : IsPlateEnergySolution u u₀ u₁) : u 0 = u₀ :=
  hu.2.2.2.1

/-- A plate energy solution satisfies the initial velocity condition $u_t(0) = u_1$. -/
theorem IsPlateEnergySolution.deriv_at_zero (hu : IsPlateEnergySolution u u₀ u₁) :
    deriv (fun s ↦ Wkp.value 2 (u s)) 0 = u₁ :=
  hu.2.2.2.2.1

/-- Weak PDE identity for a plate energy solution tested against $\psi \in W^{2,2}(E)$ at
time $t \in \mathbb{R}$. -/
theorem IsPlateEnergySolution.hasDerivAt_inner_velocity
    (hu : IsPlateEnergySolution u u₀ u₁) (ψ : Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 (u τ)) s, Wkp.value 2 ψ⟫_ℝ)
      (-⟪Wkp.weakLaplacianCLM (u t), Wkp.weakLaplacianCLM ψ⟫_ℝ) t :=
  hu.2.2.2.2.2 ψ t

end Projections

/-- The zero trajectory $u \equiv 0$ is a plate energy solution with zero initial data. -/
theorem IsPlateEnergySolution.zero :
    IsPlateEnergySolution
      (0 : ℝ → Wkp (volume : Measure E) ⊤ 2 2) 0 0 := by
  have hval : (fun s : ℝ ↦ Wkp.value 2 ((0 : ℝ → Wkp (volume : Measure E) ⊤ 2 2) s)) =
      fun _ ↦ 0 := by
    ext1 s; exact value_two_zero
  refine ⟨continuous_const, ?_, ?_, rfl, ?_, fun ψ t ↦ ?_⟩
  · rw [hval]; exact differentiable_const 0
  · rw [hval]; simp only [deriv_const']; exact continuous_const
  · rw [hval]; simp only [deriv_const']
  · rw [hval]
    simp only [deriv_const', inner_zero_left, Pi.zero_apply, map_zero, neg_zero]
    exact hasDerivAt_const t (0 : ℝ)

/-- The sum of two plate energy solutions is a plate energy solution for the summed data. -/
theorem IsPlateEnergySolution.add
    {u v : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ v₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ v₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (hv : IsPlateEnergySolution v v₀ v₁) :
    IsPlateEnergySolution (u + v) (u₀ + v₀) (u₁ + v₁) := by
  have hval : (fun s ↦ Wkp.value 2 ((u + v) s)) =
      (fun s ↦ Wkp.value 2 (u s) + Wkp.value 2 (v s)) := by
    ext1 s; exact Wkp.value_add 2 (u s) (v s)
  have hderiv (t : ℝ) : deriv (fun s ↦ Wkp.value 2 ((u + v) s)) t =
      deriv (fun s ↦ Wkp.value 2 (u s)) t + deriv (fun s ↦ Wkp.value 2 (v s)) t := by
    rw [hval]
    exact ((hu.hasDerivAt_value t).add (hv.hasDerivAt_value t)).deriv
  refine ⟨hu.continuous.add hv.continuous, ?_, ?_, ?_, ?_, fun ψ t ↦ ?_⟩
  · rw [hval]; exact hu.differentiable_value.add hv.differentiable_value
  · simp_rw [hderiv]; exact hu.continuous_deriv_value.add hv.continuous_deriv_value
  · simp [hu.at_zero, hv.at_zero]
  · simp_rw [hderiv, hu.deriv_at_zero, hv.deriv_at_zero]
  · have hsum_inner :
        (fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 ((u + v) τ)) s, Wkp.value 2 ψ⟫_ℝ) =
          fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 (u τ)) s, Wkp.value 2 ψ⟫_ℝ +
            ⟪deriv (fun τ ↦ Wkp.value 2 (v τ)) s, Wkp.value 2 ψ⟫_ℝ := by
      ext1 s; simp_rw [hderiv]; exact inner_add_left _ _ _
    rw [hsum_inner]
    have hlap : -⟪Wkp.weakLaplacianCLM ((u + v) t), Wkp.weakLaplacianCLM ψ⟫_ℝ =
        -⟪Wkp.weakLaplacianCLM (u t), Wkp.weakLaplacianCLM ψ⟫_ℝ +
          -⟪Wkp.weakLaplacianCLM (v t), Wkp.weakLaplacianCLM ψ⟫_ℝ := by
      simp only [Pi.add_apply, map_add, inner_add_left]; ring
    rw [hlap]
    exact (hu.hasDerivAt_inner_velocity ψ t).add (hv.hasDerivAt_inner_velocity ψ t)

/-- Real scalar multiples of a plate energy solution are plate energy solutions for scaled data. -/
theorem IsPlateEnergySolution.smul
    (c : ℝ) {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) :
    IsPlateEnergySolution (c • u) (c • u₀) (c • u₁) := by
  have hval : (fun s ↦ Wkp.value 2 ((c • u) s)) = fun s ↦ c • Wkp.value 2 (u s) := by
    ext1 s; exact Wkp.value_smul 2 c (u s)
  have hderiv (t : ℝ) : deriv (fun s ↦ Wkp.value 2 ((c • u) s)) t =
      c • deriv (fun s ↦ Wkp.value 2 (u s)) t := by
    rw [hval]
    exact ((hu.hasDerivAt_value t).const_smul c).deriv
  refine ⟨hu.continuous.const_smul c, ?_, ?_, ?_, ?_, fun ψ t ↦ ?_⟩
  · rw [hval]; exact hu.differentiable_value.const_smul c
  · simp_rw [hderiv]; exact hu.continuous_deriv_value.const_smul c
  · simp [hu.at_zero]
  · simp_rw [hderiv, hu.deriv_at_zero]
  · have hinner :
        (fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 ((c • u) τ)) s, Wkp.value 2 ψ⟫_ℝ) =
          fun s ↦ c * ⟪deriv (fun τ ↦ Wkp.value 2 (u τ)) s, Wkp.value 2 ψ⟫_ℝ := by
      ext1 s; simp_rw [hderiv]; exact inner_smul_left _ _ _
    rw [hinner]
    have hlap : -⟪Wkp.weakLaplacianCLM ((c • u) t), Wkp.weakLaplacianCLM ψ⟫_ℝ =
        c * -⟪Wkp.weakLaplacianCLM (u t), Wkp.weakLaplacianCLM ψ⟫_ℝ := by
      simp only [Pi.smul_apply, map_smul, inner_smul_left, conj_trivial]; ring
    rw [hlap]
    exact (hu.hasDerivAt_inner_velocity ψ t).const_mul c

/-- Negation of a plate energy solution is a plate energy solution for the negated data. -/
theorem IsPlateEnergySolution.neg
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) :
    IsPlateEnergySolution (-u) (-u₀) (-u₁) := by
  simpa using hu.smul (-1 : ℝ)

/-- Difference of two plate energy solutions is a plate energy solution for the subtracted data. -/
theorem IsPlateEnergySolution.sub
    {u v : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ v₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ v₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (hv : IsPlateEnergySolution v v₀ v₁) :
    IsPlateEnergySolution (u - v) (u₀ - v₀) (u₁ - v₁) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end EnergySolution

/-! ### Plate Energy Functional -/

section Energy

/-- The **biharmonic plate energy** of a curve $u : \mathbb{R} \to W^{2,2}(E)$ at time $t$:
$\mathcal{E}(u, t) = \frac{1}{2}\bigl(\|u_t(t)\|_{L^2}^2 + \|\Delta_w u(t)\|_{L^2}^2\bigr)$. -/
def plateEnergy (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖deriv (fun s ↦ Wkp.value 2 (u s)) t‖ ^ 2 + ‖Wkp.weakLaplacianCLM (u t)‖ ^ 2)

/-- Definitional unfolding of `TauCeti.PDE.plateEnergy`. -/
theorem plateEnergy_def (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    plateEnergy u t =
      (1 / 2 : ℝ) *
        (‖deriv (fun s ↦ Wkp.value 2 (u s)) t‖ ^ 2 + ‖Wkp.weakLaplacianCLM (u t)‖ ^ 2) :=
  rfl

/-- The plate energy is always nonnegative. -/
theorem plateEnergy_nonneg (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    0 ≤ plateEnergy u t := by
  rw [plateEnergy_def]; positivity

/-- Initial plate energy expressed in terms of the Cauchy data $(u_0, u_1)$. -/
theorem plateEnergy_zero_of_isPlateEnergySolution
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) :
    plateEnergy u 0 = (1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖Wkp.weakLaplacianCLM u₀‖ ^ 2) := by
  rw [plateEnergy_def, hu.deriv_at_zero, hu.at_zero]

end Energy

/-! ### Temporal Primitive, Primitive Energy Identity, and Unconditional Uniqueness -/

section PrimitiveAndUniqueness

/-- The Bochner **temporal primitive** $U(t) = \int_0^t u(s)\,\mathrm{d}s \in W^{2,2}(E)$. -/
def platePrimitive (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    Wkp (volume : Measure E) ⊤ 2 2 :=
  ∫ s in (0 : ℝ)..t, u s

/-- Definitional unfolding of `TauCeti.PDE.platePrimitive`. -/
theorem platePrimitive_def (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    platePrimitive u t = ∫ s in (0 : ℝ)..t, u s :=
  rfl

/-- The temporal primitive vanishes at $t = 0$. -/
@[simp, grind =]
theorem platePrimitive_zero (u : ℝ → Wkp (volume : Measure E) ⊤ 2 2) :
    platePrimitive u 0 = 0 := by
  rw [platePrimitive_def, intervalIntegral.integral_same]

/-- Differentiability of `platePrimitive u` in $W^{2,2}(E)$ for any continuous curve $u$. -/
theorem hasDerivAt_platePrimitive
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (platePrimitive u) (u t) t := by
  rw [show platePrimitive u = fun r ↦ ∫ s in (0 : ℝ)..r, u s from funext (platePrimitive_def u)]
  exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
    hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

/-- Taking the $L^2$-value commutes with the temporal primitive. -/
theorem value_platePrimitive
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2} (hu : Continuous u) (t : ℝ) :
    Wkp.value 2 (platePrimitive u t) = ∫ s in (0 : ℝ)..t, Wkp.value 2 (u s) := by
  rw [platePrimitive_def, ← Wkp.valueL_apply,
    ← (Wkp.valueL (mu := volume) (Omega := ⊤) (p := 2) 2).intervalIntegral_comp_comm
      (hu.intervalIntegrable 0 t)]
  congr 1; ext1 s; exact Wkp.valueL_apply 2 (u s)

/-- Taking the weak Laplacian commutes with the temporal primitive. -/
theorem weakLaplacianCLM_platePrimitive
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2} (hu : Continuous u) (t : ℝ) :
    Wkp.weakLaplacianCLM (platePrimitive u t) =
      ∫ s in (0 : ℝ)..t, Wkp.weakLaplacianCLM (u s) := by
  rw [platePrimitive_def,
    ← (Wkp.weakLaplacianCLM (E := E) (mu := volume) (Omega := ⊤)
      (p := 2)).intervalIntegral_comp_comm (hu.intervalIntegrable 0 t)]

/-- Integrated weak formulation of the biharmonic plate equation on $[0, t]$ (and for $t < 0$):
$\langle u_t(t), \psi\rangle_{L^2} + \langle \Delta_w U(t), \Delta_w \psi\rangle_{L^2}
= \langle u_1, \psi\rangle_{L^2}$. -/
theorem inner_deriv_value_add_inner_weakLaplacianCLM_platePrimitive
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁)
    (ψ : Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    ⟪deriv (fun s ↦ Wkp.value 2 (u s)) t, Wkp.value 2 ψ⟫_ℝ +
        ⟪Wkp.weakLaplacianCLM (platePrimitive u t), Wkp.weakLaplacianCLM ψ⟫_ℝ =
      ⟪u₁, Wkp.value 2 ψ⟫_ℝ := by
  have hcont_rhs : Continuous fun s : ℝ ↦
      -⟪Wkp.weakLaplacianCLM (u s), Wkp.weakLaplacianCLM ψ⟫_ℝ :=
    ((Wkp.weakLaplacianCLM (E := E) (mu := volume) (Omega := ⊤)
      (p := 2)).continuous.comp hu.continuous).inner continuous_const |>.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hu.hasDerivAt_inner_velocity ψ s) (hcont_rhs.intervalIntegrable 0 t)
  have hint_eq :
      (∫ s in (0 : ℝ)..t, -⟪Wkp.weakLaplacianCLM (u s), Wkp.weakLaplacianCLM ψ⟫_ℝ) =
        -⟪Wkp.weakLaplacianCLM (platePrimitive u t), Wkp.weakLaplacianCLM ψ⟫_ℝ := by
    rw [intervalIntegral.integral_neg]
    congr 1
    have hcomm :
        (∫ s in (0 : ℝ)..t, ⟪Wkp.weakLaplacianCLM ψ, Wkp.weakLaplacianCLM (u s)⟫_ℝ) =
          ⟪Wkp.weakLaplacianCLM ψ, ∫ s in (0 : ℝ)..t, Wkp.weakLaplacianCLM (u s)⟫_ℝ :=
      (innerSL ℝ (Wkp.weakLaplacianCLM ψ)).intervalIntegral_comp_comm
        (((Wkp.weakLaplacianCLM (E := E) (mu := volume) (Omega := ⊤)
          (p := 2)).continuous.comp hu.continuous).intervalIntegrable 0 t)
    simpa only [real_inner_comm, weakLaplacianCLM_platePrimitive hu.continuous t] using hcomm
  rw [hint_eq, hu.deriv_at_zero] at hftc
  linarith

/-- **Temporal primitive energy identity** for whole-space biharmonic plate energy solutions:
for every $t \in \mathbb{R}$,
$\frac{1}{2}\bigl(\|u(t)\|_{L^2}^2 + \|\Delta_w U(t)\|_{L^2}^2\bigr)
= \frac{1}{2}\|u_0\|_{L^2}^2 + \langle u_1, U(t)\rangle_{L^2}$. -/
theorem platePrimitive_energy_identity
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (t : ℝ) :
    (1 / 2 : ℝ) *
        (‖Wkp.value 2 (u t)‖ ^ 2 + ‖Wkp.weakLaplacianCLM (platePrimitive u t)‖ ^ 2) =
      (1 / 2 : ℝ) * ‖Wkp.value 2 u₀‖ ^ 2 + ⟪u₁, Wkp.value 2 (platePrimitive u t)⟫_ℝ := by
  let Φ : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) *
        (‖Wkp.value 2 (u s)‖ ^ 2 + ‖Wkp.weakLaplacianCLM (platePrimitive u s)‖ ^ 2) -
      ⟪u₁, Wkp.value 2 (platePrimitive u s)⟫_ℝ
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ 0 s := by
    have hval_sq : HasDerivAt (fun τ ↦ ‖Wkp.value 2 (u τ)‖ ^ 2)
        (2 * ⟪deriv (fun τ ↦ Wkp.value 2 (u τ)) s, Wkp.value 2 (u s)⟫_ℝ) s := by
      have hi := (hu.hasDerivAt_value s).inner ℝ (hu.hasDerivAt_value s)
      simp_rw [real_inner_self_eq_norm_sq] at hi
      refine hi.congr_deriv ?_
      rw [real_inner_comm (Wkp.value 2 (u s))]; ring
    have hprim_lap : HasDerivAt (fun τ ↦ Wkp.weakLaplacianCLM (platePrimitive u τ))
        (Wkp.weakLaplacianCLM (u s)) s :=
      (Wkp.weakLaplacianCLM (E := E) (mu := volume) (Omega := ⊤)
        (p := 2)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_platePrimitive hu.continuous s)
    have hlap_sq : HasDerivAt (fun τ ↦ ‖Wkp.weakLaplacianCLM (platePrimitive u τ)‖ ^ 2)
        (2 * ⟪Wkp.weakLaplacianCLM (platePrimitive u s), Wkp.weakLaplacianCLM (u s)⟫_ℝ) s := by
      have hi := hprim_lap.inner ℝ hprim_lap
      simp_rw [real_inner_self_eq_norm_sq] at hi
      refine hi.congr_deriv ?_
      rw [real_inner_comm (Wkp.weakLaplacianCLM (platePrimitive u s))]; ring
    have hprim_val : HasDerivAt (fun τ ↦ Wkp.value 2 (platePrimitive u τ))
        (Wkp.value 2 (u s)) s := by
      simp_rw [← Wkp.valueL_apply]
      exact (Wkp.valueL (mu := volume) (Omega := ⊤) (p := 2) 2).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_platePrimitive hu.continuous s)
    have hinner_u1 : HasDerivAt (fun τ ↦ ⟪u₁, Wkp.value 2 (platePrimitive u τ)⟫_ℝ)
        ⟪u₁, Wkp.value 2 (u s)⟫_ℝ s := by
      have hi := (hasDerivAt_const s u₁).inner ℝ hprim_val
      simpa only [inner_zero_left, add_zero] using hi
    have hcomb := (((hval_sq.add hlap_sq).const_mul (1 / 2 : ℝ)).sub hinner_u1)
    refine hcomb.congr_deriv ?_
    have hid := inner_deriv_value_add_inner_weakLaplacianCLM_platePrimitive hu (u s) s
    linarith
  have hΦ_diff : Differentiable ℝ Φ := fun s ↦ (hΦ_deriv s).differentiableAt
  have hΦ_eq : Φ t = Φ 0 :=
    is_const_of_deriv_eq_zero hΦ_diff (fun s ↦ (hΦ_deriv s).deriv) t 0
  have hΦ_zero : Φ 0 = (1 / 2 : ℝ) * ‖Wkp.value 2 u₀‖ ^ 2 := by
    simp only [Φ, platePrimitive_zero, hu.at_zero, map_zero, norm_zero, zero_pow two_ne_zero,
      add_zero, value_two_zero, inner_zero_right, sub_zero]
  rw [hΦ_zero] at hΦ_eq
  dsimp only [Φ] at hΦ_eq
  linarith

/-- **Unconditional zero-data uniqueness**: any plate energy solution with zero initial data
$(u_0, u_1) = (0, 0)$ vanishes identically on $\mathbb{R}$. -/
theorem eq_zero_of_isPlateEnergySolution_zero
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    (hu : IsPlateEnergySolution u 0 0) :
    u = 0 := by
  ext1 t
  have hid := platePrimitive_energy_identity hu t
  simp only [value_two_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
    inner_zero_left, add_zero] at hid
  have hval0 : Wkp.value 2 (u t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg ‖Wkp.value 2 (u t)‖,
      sq_nonneg ‖Wkp.weakLaplacianCLM (platePrimitive u t)‖]))
  exact Wkp.ext 2 (by rw [Pi.zero_apply, value_two_zero]; exact hval0)

/-- **Unconditional uniqueness**: any two plate energy solutions sharing the same initial data
$(u_0, u_1) \in W^{2,2}(E) \times L^2(E)$ coincide identically on $\mathbb{R}$. -/
theorem eq_of_isPlateEnergySolution
    {u v : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (hv : IsPlateEnergySolution v u₀ u₁) :
    u = v :=
  sub_eq_zero.mp (eq_zero_of_isPlateEnergySolution_zero (by simpa using hu.sub hv))

end PrimitiveAndUniqueness

end TauCeti.PDE
