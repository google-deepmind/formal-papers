module

public import PaperLib.Analysis.RadonTransform.RealPlanar

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Forward Beam Transform, Attenuated X-Ray Transform, and Backward Transport

Real-valued attenuated X-ray transform and backward transport primitives on
`EuclideanSpace ℝ (Fin n)` for arbitrary $n \in \mathbb{N}$:
- `MeasureTheory.beamTransform`, `MeasureTheory.attenuatedXRayTransform`,
  `MeasureTheory.transportBackward`: forward ray integral, attenuated X-ray transform, backward
  transport integral, linearity, monotonicity, translation laws, and 2D Radon specialization.
- Transport splitting
  (`attenuatedXRayTransform_eq_exp_neg_beamTransform_mul_transportBackward_add`) and open/closed
  convex boundary reductions, plus integrating-factor FTC (`integral_mul_exp_neg_integral_eq`),
  a priori bound (`transportBackward_le_div`), sharpness (`transportBackward_const`), and
  unit-ball witnesses.

## References

* Tommi Heikkilä, Tapio Helin, Sean Holman, Shubham R. Jathar, Jesse Railo, *Singular Stability
  Estimates for Passive Gamma Emission Tomography of Spent Nuclear Fuel*, arXiv:2610.26276
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Set
open scoped Topology

section BeamTransform

variable {n : ℕ}

/-- The forward beam transform $D a(x, \theta) = \int_0^\infty a(x + \rho \theta)\,d\rho$. -/
noncomputable def beamTransform (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ρ in Set.Ioi (0 : ℝ), a (x + ρ • θ)

/-- Function-level unfolding of `MeasureTheory.beamTransform`. -/
theorem beamTransform_def (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    beamTransform a = fun x θ : EuclideanSpace ℝ (Fin n) ↦
      ∫ ρ in Set.Ioi (0 : ℝ), a (x + ρ • θ) := by rfl

/-- Pointwise evaluation of `MeasureTheory.beamTransform`. -/
@[simp, grind =]
theorem beamTransform_apply (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    beamTransform a x θ = ∫ ρ in Set.Ioi (0 : ℝ), a (x + ρ • θ) := by rfl

/-- The forward beam transform of the zero attenuation vanishes identically. -/
theorem beamTransform_zero (x θ : EuclideanSpace ℝ (Fin n)) :
    beamTransform (0 : EuclideanSpace ℝ (Fin n) → ℝ) x θ = 0 := by simp [beamTransform_apply]

/-- Negating the attenuation negates `beamTransform`. -/
theorem beamTransform_neg (a : EuclideanSpace ℝ (Fin n) → ℝ) (x θ : EuclideanSpace ℝ (Fin n)) :
    beamTransform (-a) x θ = -beamTransform a x θ := by
  simpa [beamTransform_apply] using
    integral_neg (μ := volume.restrict (Set.Ioi (0 : ℝ))) (fun ρ : ℝ ↦ a (x + ρ • θ))

/-- Scalar homogeneity of `beamTransform` in the attenuation. -/
theorem beamTransform_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    beamTransform (c • a) x θ = c * beamTransform a x θ := by
  simpa [beamTransform_apply, Pi.smul_apply, smul_eq_mul] using
    integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) c (fun ρ : ℝ ↦ a (x + ρ • θ))

/-- Additivity of `beamTransform` along integrable forward rays. -/
theorem beamTransform_add {a₁ a₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IntegrableOn (fun ρ : ℝ ↦ a₁ (x + ρ • θ)) (Set.Ioi 0) volume)
    (h₂ : IntegrableOn (fun ρ : ℝ ↦ a₂ (x + ρ • θ)) (Set.Ioi 0) volume) :
    beamTransform (a₁ + a₂) x θ = beamTransform a₁ x θ + beamTransform a₂ x θ :=
  integral_add h₁ h₂

/-- Subtractivity of `beamTransform` along integrable forward rays. -/
theorem beamTransform_sub {a₁ a₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IntegrableOn (fun ρ : ℝ ↦ a₁ (x + ρ • θ)) (Set.Ioi 0) volume)
    (h₂ : IntegrableOn (fun ρ : ℝ ↦ a₂ (x + ρ • θ)) (Set.Ioi 0) volume) :
    beamTransform (a₁ - a₂) x θ = beamTransform a₁ x θ - beamTransform a₂ x θ :=
  integral_sub h₁ h₂

/-- Nonnegativity of `beamTransform` when the attenuation is nonnegative on the forward ray. -/
theorem beamTransform_nonneg {a : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ ρ > (0 : ℝ), 0 ≤ a (x + ρ • θ)) : 0 ≤ beamTransform a x θ :=
  setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ ha ρ hρ

/-- Monotonicity of `beamTransform` along integrable forward rays. -/
theorem beamTransform_mono {a₁ a₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IntegrableOn (fun ρ : ℝ ↦ a₁ (x + ρ • θ)) (Set.Ioi 0) volume)
    (h₂ : IntegrableOn (fun ρ : ℝ ↦ a₂ (x + ρ • θ)) (Set.Ioi 0) volume)
    (hle : ∀ ρ > (0 : ℝ), a₁ (x + ρ • θ) ≤ a₂ (x + ρ • θ)) :
    beamTransform a₁ x θ ≤ beamTransform a₂ x θ :=
  setIntegral_mono_on h₁ h₂ measurableSet_Ioi fun ρ hρ ↦ hle ρ hρ

/-- If $a$ vanishes on $\{x + \rho \theta : \rho > 0\}$, then $D a(x, \theta) = 0$. -/
theorem beamTransform_eq_zero_of_forward_vanishes {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)} (ha : ∀ ρ > (0 : ℝ), a (x + ρ • θ) = 0) :
    beamTransform a x θ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ha ρ hρ

private lemma setIntegral_Ioi_split {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Set.Ioi a) volume) :
    (∫ u in Set.Ioi a, g u) = (∫ u in a..b, g u) + ∫ u in Set.Ioi b, g u := by
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hu ↦ (le_or_gt u b).imp (⟨hu, ·⟩) id, fun h ↦ h.elim And.left (lt_of_le_of_lt hab)⟩
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi (hg.mono_set fun _ h ↦ h.1)
    (hg.mono_set fun _ h ↦ lt_of_le_of_lt hab h), intervalIntegral.integral_of_le hab]

/-- Forward ray translation law:
$D a(x + s \theta, \theta) = D a(x, \theta) - \int_0^s a(x + u \theta)\,du$. -/
theorem beamTransform_add_smul (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (ha : IntegrableOn (fun ρ : ℝ ↦ a (x + ρ • θ)) (Set.Ioi (min 0 s)) volume) :
    beamTransform a (x + s • θ) θ = beamTransform a x θ - ∫ u in (0 : ℝ)..s, a (x + u • θ) := by
  have hshift : beamTransform a (x + s • θ) θ = ∫ u in Set.Ioi s, a (x + u • θ) := by
    rw [beamTransform_apply]
    have hpre : (fun ρ : ℝ ↦ s + ρ) ⁻¹' Set.Ioi s = Set.Ioi (0 : ℝ) := by ext ρ; simp
    have h := (measurePreserving_add_left (volume : Measure ℝ) s).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft s).measurableEmbedding (fun u : ℝ ↦ a (x + u • θ)) (Set.Ioi s)
    rw [hpre] at h; refine Eq.trans ?_ h; congr 1 with ρ; rw [add_assoc, add_smul]
  rw [hshift, beamTransform_apply]
  rcases le_total 0 s with hs | hs
  · linarith [setIntegral_Ioi_split hs (min_eq_left hs ▸ ha)]
  · have hsplit := setIntegral_Ioi_split hs (min_eq_right hs ▸ ha)
    rw [intervalIntegral.integral_symm 0 s] at hsplit; linarith

/-- Backward ray translation law:
$D a(y - s \theta, \theta) = \int_0^s a(y - \sigma \theta)\,d\sigma + D a(y, \theta)$. -/
theorem beamTransform_sub_smul (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (y θ : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (ha : IntegrableOn (fun ρ : ℝ ↦ a (y + ρ • θ)) (Set.Ioi (min 0 (-s))) volume) :
    beamTransform a (y - s • θ) θ = (∫ σ in (0 : ℝ)..s, a (y - σ • θ)) + beamTransform a y θ := by
  rw [sub_eq_add_neg, ← neg_smul, beamTransform_add_smul a y θ (-s) ha]
  have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (fun u ↦ a (y + u • θ))
  simp only [neg_zero, neg_smul, ← sub_eq_add_neg] at hc
  rw [intervalIntegral.integral_symm (-s) 0, ← hc]; ring

end BeamTransform

section AttenuatedXRayTransform

variable {n : ℕ}

/-- The attenuated X-ray transform
$R_a f(x, \theta) = \int_{\mathbb{R}} f(x + t \theta)\,e^{-D a(x + t \theta, \theta)}\,dt$. -/
noncomputable def attenuatedXRayTransform (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t : ℝ, f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ)

/-- Function-level unfolding of `MeasureTheory.attenuatedXRayTransform`. -/
theorem attenuatedXRayTransform_def (a f : EuclideanSpace ℝ (Fin n) → ℝ) :
    attenuatedXRayTransform a f = fun x θ : EuclideanSpace ℝ (Fin n) ↦
      ∫ t : ℝ, f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ) := by rfl

/-- Pointwise evaluation of `MeasureTheory.attenuatedXRayTransform`. -/
@[simp, grind =]
theorem attenuatedXRayTransform_apply (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    attenuatedXRayTransform a f x θ =
      ∫ t : ℝ, f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ) := by rfl

/-- The attenuated X-ray transform of the zero source function vanishes identically. -/
theorem attenuatedXRayTransform_zero_right (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    attenuatedXRayTransform a (0 : EuclideanSpace ℝ (Fin n) → ℝ) x θ = 0 := by
  simp [attenuatedXRayTransform_apply]

/-- Negating the source function negates `attenuatedXRayTransform`. -/
theorem attenuatedXRayTransform_neg (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    attenuatedXRayTransform a (-f) x θ = -attenuatedXRayTransform a f x θ := by
  simp only [attenuatedXRayTransform_apply, Pi.neg_apply, neg_mul, integral_neg]

/-- Scalar homogeneity of `attenuatedXRayTransform` in the source function. -/
theorem attenuatedXRayTransform_smul (c : ℝ) (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    attenuatedXRayTransform a (c • f) x θ = c * attenuatedXRayTransform a f x θ := by
  simp only [attenuatedXRayTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- Additivity of `attenuatedXRayTransform` in the source function under ray integrability. -/
theorem attenuatedXRayTransform_add {a f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ)))
    (hg : Integrable (fun t : ℝ ↦ g (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ))) :
    attenuatedXRayTransform a (f + g) x θ =
      attenuatedXRayTransform a f x θ + attenuatedXRayTransform a g x θ := by
  simp only [attenuatedXRayTransform_apply, Pi.add_apply, add_mul]; exact integral_add hf hg

/-- Subtractivity of `attenuatedXRayTransform` in the source function under ray integrability. -/
theorem attenuatedXRayTransform_sub {a f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ)))
    (hg : Integrable (fun t : ℝ ↦ g (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ))) :
    attenuatedXRayTransform a (f - g) x θ =
      attenuatedXRayTransform a f x θ - attenuatedXRayTransform a g x θ := by
  simp only [attenuatedXRayTransform_apply, Pi.sub_apply, sub_mul]; exact integral_sub hf hg

/-- Nonnegativity of `attenuatedXRayTransform` when the source function is nonnegative. -/
theorem attenuatedXRayTransform_nonneg {a f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (x θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ attenuatedXRayTransform a f x θ :=
  integral_nonneg fun _ ↦ mul_nonneg (hf _) (Real.exp_pos _).le

/-- Monotonicity of `attenuatedXRayTransform` in the source function under ray integrability. -/
theorem attenuatedXRayTransform_mono {a f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ)))
    (hg : Integrable (fun t : ℝ ↦ g (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ)))
    (hfg : ∀ z, f z ≤ g z) :
    attenuatedXRayTransform a f x θ ≤ attenuatedXRayTransform a g x θ :=
  integral_mono hf hg fun _ ↦ mul_le_mul_of_nonneg_right (hfg _) (Real.exp_pos _).le

/-- Translation invariance of `attenuatedXRayTransform` along $\theta$:
$R_a f(x + s \theta, \theta) = R_a f(x, \theta)$. -/
theorem attenuatedXRayTransform_add_smul (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    attenuatedXRayTransform a f (x + s • θ) θ = attenuatedXRayTransform a f x θ := by
  rw [attenuatedXRayTransform_apply, attenuatedXRayTransform_apply,
    show (fun t : ℝ ↦ f ((x + s • θ) + t • θ) *
      Real.exp (-beamTransform a ((x + s • θ) + t • θ) θ)) =
      fun t : ℝ ↦ f (x + (s + t) • θ) * Real.exp (-beamTransform a (x + (s + t) • θ) θ) by
        ext t; rw [add_assoc, add_smul]]
  exact integral_add_left_eq_self
    (fun u : ℝ ↦ f (x + u • θ) * Real.exp (-beamTransform a (x + u • θ) θ)) s

/-- Backward translation invariance of `attenuatedXRayTransform` along $\theta$:
$R_a f(x - s \theta, \theta) = R_a f(x, \theta)$. -/
theorem attenuatedXRayTransform_sub_smul (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    attenuatedXRayTransform a f (x - s • θ) θ = attenuatedXRayTransform a f x θ := by
  rw [sub_eq_add_neg, ← neg_smul, attenuatedXRayTransform_add_smul]

end AttenuatedXRayTransform

section TransportBackward

variable {n : ℕ}

/-- Backward transport integral
$u(x, \theta) = \int_0^\infty f(x - s \theta)\,e^{-\int_0^s a(x - \sigma \theta)\,d\sigma}\,ds$.
-/
noncomputable def transportBackward (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), f (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))

/-- Function-level unfolding of `MeasureTheory.transportBackward`. -/
theorem transportBackward_def (a f : EuclideanSpace ℝ (Fin n) → ℝ) :
    transportBackward a f = fun x θ : EuclideanSpace ℝ (Fin n) ↦
      ∫ s in Set.Ioi (0 : ℝ),
        f (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ)) := by rfl

/-- Pointwise evaluation of `MeasureTheory.transportBackward`. -/
@[simp, grind =]
theorem transportBackward_apply (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    transportBackward a f x θ =
      ∫ s in Set.Ioi (0 : ℝ),
        f (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ)) := by rfl

/-- The backward transport integral of the zero source function vanishes identically. -/
theorem transportBackward_zero (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    transportBackward a (0 : EuclideanSpace ℝ (Fin n) → ℝ) x θ = 0 := by
  simp [transportBackward_apply]

/-- Negating the source function negates `transportBackward`. -/
theorem transportBackward_neg (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    transportBackward a (-f) x θ = -transportBackward a f x θ := by
  simp only [transportBackward_apply, Pi.neg_apply, neg_mul]
  exact integral_neg (μ := volume.restrict (Set.Ioi (0 : ℝ))) _

/-- Scalar homogeneity of `transportBackward` in the source function. -/
theorem transportBackward_smul (c : ℝ) (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    transportBackward a (c • f) x θ = c * transportBackward a f x θ := by
  simp only [transportBackward_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) c _

/-- Additivity of `transportBackward` in the source function under half-ray integrability. -/
theorem transportBackward_add {a f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (hf : IntegrableOn
      (fun s : ℝ ↦ f (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))) (Set.Ioi 0))
    (hg : IntegrableOn
      (fun s : ℝ ↦ g (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))) (Set.Ioi 0)) :
    transportBackward a (f + g) x θ = transportBackward a f x θ + transportBackward a g x θ := by
  simp only [transportBackward_apply, Pi.add_apply, add_mul]; exact integral_add hf hg

/-- Subtractivity of `transportBackward` in the source function under half-ray integrability. -/
theorem transportBackward_sub {a f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (hf : IntegrableOn
      (fun s : ℝ ↦ f (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))) (Set.Ioi 0))
    (hg : IntegrableOn
      (fun s : ℝ ↦ g (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))) (Set.Ioi 0)) :
    transportBackward a (f - g) x θ = transportBackward a f x θ - transportBackward a g x θ := by
  simp only [transportBackward_apply, Pi.sub_apply, sub_mul]; exact integral_sub hf hg

/-- Nonnegativity of `transportBackward` when $f$ is nonnegative on the backward ray. -/
theorem transportBackward_nonneg {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ s > (0 : ℝ), 0 ≤ f (x - s • θ)) :
    0 ≤ transportBackward a f x θ :=
  setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (hf s hs) (Real.exp_pos _).le

/-- Monotonicity of `transportBackward` under half-ray integrability. -/
theorem transportBackward_mono {a f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (hf : IntegrableOn
      (fun s : ℝ ↦ f (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))) (Set.Ioi 0))
    (hg : IntegrableOn
      (fun s : ℝ ↦ g (x - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, a (x - σ • θ))) (Set.Ioi 0))
    (hfg : ∀ s > (0 : ℝ), f (x - s • θ) ≤ g (x - s • θ)) :
    transportBackward a f x θ ≤ transportBackward a g x θ :=
  setIntegral_mono_on hf hg measurableSet_Ioi fun s hs ↦
    mul_le_mul_of_nonneg_right (hfg s hs) (Real.exp_pos _).le

private lemma setIntegral_Iio_eq_Ioi_neg (g : ℝ → ℝ) :
    (∫ t in Set.Iio (0 : ℝ), g t) = ∫ s in Set.Ioi (0 : ℝ), g (-s) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio 0 = Set.Ioi (0 : ℝ) := by ext s; simp
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Iio 0)
  rw [hpre] at h; exact h.symm

/-- Change of variables $t = -s$ writing `transportBackward` over $(-\infty, 0)$:
$u(x, \theta) = \int_{-\infty}^0 f(x + t\theta)\,
e^{-\int_t^0 a(x + (t - \rho)\theta)\,d\rho}\,dt$. -/
theorem transportBackward_eq_Iio (a f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    transportBackward a f x θ =
      ∫ t in Set.Iio (0 : ℝ), f (x + t • θ) * Real.exp (-∫ ρ in t..0, a (x + (t - ρ) • θ)) := by
  rw [transportBackward_apply, setIntegral_Iio_eq_Ioi_neg]
  congr 1 with s
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun σ : ℝ ↦ a (x - σ • θ)) (-s) (a := -s) (b := 0)
  simp only [sub_self, zero_sub, neg_neg] at hcomp
  have hsub : (∫ ρ in (-s)..0, a (x + (-s - ρ) • θ)) = ∫ σ in (0 : ℝ)..s, a (x - σ • θ) := by
    refine Eq.trans ?_ hcomp; congr 1 with ρ
    rw [show x + (-s - ρ) • θ = x - (ρ - -s) • θ by module]
  rw [hsub, neg_smul, sub_eq_add_neg]

end TransportBackward

section TransportSplitting

variable {n : ℕ}

private lemma integral_univ_eq_Iio_add_Ioi {g : ℝ → ℝ} (hg : Integrable g volume) :
    (∫ t : ℝ, g t) = (∫ t in Set.Iio 0, g t) + ∫ t in Set.Ioi 0, g t := by
  have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] Set.univ :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ))))
      fun t ht ↦ by
        simp only [Set.mem_singleton_iff] at ht
        exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_gt_of_ne ht⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Ioi hg.integrableOn hg.integrableOn]

/-- Transport splitting identity relating `attenuatedXRayTransform` and `transportBackward`:
$R_a f(y, \theta) = e^{-D a(y, \theta)}\, u(y, \theta) +
\int_0^\infty f(y + t\theta)\,e^{-D a(y + t\theta, \theta)}\,dt$. -/
theorem attenuatedXRayTransform_eq_exp_neg_beamTransform_mul_transportBackward_add
    {a f : EuclideanSpace ℝ (Fin n) → ℝ} {y θ : EuclideanSpace ℝ (Fin n)}
    (ha : Integrable (fun ρ : ℝ ↦ a (y + ρ • θ)) volume)
    (hf : Integrable (fun t : ℝ ↦ f (y + t • θ) * Real.exp (-beamTransform a (y + t • θ) θ))) :
    attenuatedXRayTransform a f y θ =
      Real.exp (-beamTransform a y θ) * transportBackward a f y θ +
        ∫ t in Set.Ioi (0 : ℝ), f (y + t • θ) * Real.exp (-beamTransform a (y + t • θ) θ) := by
  rw [attenuatedXRayTransform_apply, integral_univ_eq_Iio_add_Ioi hf]; congr 1
  rw [setIntegral_Iio_eq_Ioi_neg, transportBackward_apply, ← integral_const_mul
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (Real.exp (-beamTransform a y θ))]
  congr 1 with s
  have hsub := beamTransform_sub_smul a y θ s ha.integrableOn
  rw [neg_smul, ← sub_eq_add_neg, hsub, neg_add, Real.exp_add]; ring

/-- When $a$ and $f$ vanish on $\{x + t\theta : t > 0\}$, `attenuatedXRayTransform` reduces to
`transportBackward`. -/
theorem attenuatedXRayTransform_eq_transportBackward_of_forward_vanishes
    {a f : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (ha_van : ∀ ρ > (0 : ℝ), a (x + ρ • θ) = 0)
    (hf_van : ∀ t > (0 : ℝ), f (x + t • θ) = 0)
    (ha : Integrable (fun ρ : ℝ ↦ a (x + ρ • θ)) volume)
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ))) :
    attenuatedXRayTransform a f x θ = transportBackward a f x θ := by
  rw [attenuatedXRayTransform_eq_exp_neg_beamTransform_mul_transportBackward_add ha hf,
    beamTransform_eq_zero_of_forward_vanishes ha_van, neg_zero, Real.exp_zero, one_mul,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hf_van t ht], add_zero]

private lemma scaled_pos_lt_of_min {δ t α : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hα_pos : 0 < α) (hα_le : α ≤ δ / (2 * t)) : 0 < α * t ∧ α * t < δ := by
  refine ⟨mul_pos hα_pos ht, ?_⟩
  have h1 : α * t ≤ (δ / (2 * t)) * t := mul_le_mul_of_nonneg_right hα_le ht.le
  have h2 : (δ / (2 * t)) * t = δ / 2 := by field_simp [ht.ne']
  linarith

/-- For open convex $\Omega \subset \mathbb{R}^n$ and $x \in \partial\Omega$, local exit
$x + s\theta \notin \Omega$ for small $s > 0$ implies $x + t\theta \notin \Omega$ for all $t > 0$.
-/
theorem forall_add_smul_notMem_of_isOpen_convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex ℝ Ω) (hopen : IsOpen Ω) {x θ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hloc : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, x + s • θ ∉ Ω) :
    ∀ t > (0 : ℝ), x + t • θ ∉ Ω := by
  obtain ⟨δ, hδ, hno⟩ := hloc; intro t ht hmem
  let α : ℝ := min (δ / (2 * t)) 1
  have hα_pos : 0 < α := lt_min (div_pos hδ (mul_pos two_pos ht)) zero_lt_one
  have h_in := hΩ.add_smul_mem_interior' (frontier_subset_closure hx)
    (hopen.interior_eq ▸ hmem) ⟨hα_pos, min_le_right _ _⟩
  rw [smul_smul, hopen.interior_eq] at h_in
  exact hno (α * t) (scaled_pos_lt_of_min hδ ht hα_pos (min_le_left _ _)) h_in

/-- For closed convex $\Omega \subset \mathbb{R}^n$ and $x \in \partial\Omega$, local exit
$x + s\theta \notin \Omega$ for small $s > 0$ implies $x + t\theta \notin \Omega$ for all $t > 0$.
-/
theorem forall_add_smul_notMem_of_isClosed_convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex ℝ Ω) (hclosed : IsClosed Ω) {x θ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hloc : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, x + s • θ ∉ Ω) :
    ∀ t > (0 : ℝ), x + t • θ ∉ Ω := by
  obtain ⟨δ, hδ, hno⟩ := hloc; intro t ht hmem
  have hx_mem : x ∈ Ω := hclosed.closure_eq ▸ frontier_subset_closure hx
  let α : ℝ := min (δ / (2 * t)) (1 / 2)
  have hα_pos : 0 < α := lt_min (div_pos hδ (mul_pos two_pos ht)) (by norm_num)
  have hcomb := hΩ hx_mem hmem (sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num)))
    hα_pos.le (sub_add_cancel 1 α)
  rw [show (1 - α) • x + α • (x + t • θ) = x + (α * t) • θ by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]] at hcomb
  exact hno (α * t) (scaled_pos_lt_of_min hδ ht hα_pos (min_le_left _ _)) hcomb

/-- If $a, f$ vanish outside $\Omega$ and $\{x + t\theta : t > 0\} \cap \Omega = \emptyset$, then
$R_a f(x, \theta) = u(x, \theta)$. -/
theorem attenuatedXRayTransform_eq_transportBackward_of_disjoint_ray
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x θ : EuclideanSpace ℝ (Fin n)}
    (ha_supp : ∀ y ∉ Ω, a y = 0) (hf_supp : ∀ y ∉ Ω, f y = 0)
    (hout : ∀ t > (0 : ℝ), x + t • θ ∉ Ω)
    (ha : Integrable (fun ρ : ℝ ↦ a (x + ρ • θ)) volume)
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ))) :
    attenuatedXRayTransform a f x θ = transportBackward a f x θ :=
  attenuatedXRayTransform_eq_transportBackward_of_forward_vanishes
    (fun ρ hρ ↦ ha_supp _ (hout ρ hρ)) (fun t ht ↦ hf_supp _ (hout t ht)) ha hf

/-- Open convex boundary specialization of the transport splitting identity. -/
theorem attenuatedXRayTransform_eq_transportBackward_of_convex
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω) (hopen : IsOpen Ω)
    {a f : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hloc : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, x + s • θ ∉ Ω)
    (ha_supp : ∀ y ∉ Ω, a y = 0) (hf_supp : ∀ y ∉ Ω, f y = 0)
    (ha : Integrable (fun ρ : ℝ ↦ a (x + ρ • θ)) volume)
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ))) :
    attenuatedXRayTransform a f x θ = transportBackward a f x θ :=
  attenuatedXRayTransform_eq_transportBackward_of_disjoint_ray ha_supp hf_supp
    (forall_add_smul_notMem_of_isOpen_convex hΩ hopen hx hloc) ha hf

/-- Closed convex boundary specialization of the transport splitting identity. -/
theorem attenuatedXRayTransform_eq_transportBackward_of_convex_closed
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω) (hclosed : IsClosed Ω)
    {a f : EuclideanSpace ℝ (Fin n) → ℝ} {x θ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hloc : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, x + s • θ ∉ Ω)
    (ha_supp : ∀ y ∉ Ω, a y = 0) (hf_supp : ∀ y ∉ Ω, f y = 0)
    (ha : Integrable (fun ρ : ℝ ↦ a (x + ρ • θ)) volume)
    (hf : Integrable (fun t : ℝ ↦ f (x + t • θ) * Real.exp (-beamTransform a (x + t • θ) θ))) :
    attenuatedXRayTransform a f x θ = transportBackward a f x θ :=
  attenuatedXRayTransform_eq_transportBackward_of_disjoint_ray ha_supp hf_supp
    (forall_add_smul_notMem_of_isClosed_convex hΩ hclosed hx hloc) ha hf

end TransportSplitting

section UniformAPrioriBound

variable {n : ℕ}

private lemma exp_neg_integral_ac {g : ℝ → ℝ} {T : ℝ} (hg : IntervalIntegrable g volume 0 T) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ -Real.exp (-∫ σ in (0 : ℝ)..s, g σ)) 0 T := by
  let A : ℝ → ℝ := fun s ↦ ∫ σ in (0 : ℝ)..s, g σ
  have hA_ac := hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA_ac.continuousOn
  have hmaps : MapsTo A (uIcc 0 T) (Set.Icc (-M) M) := fun s hs ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using hM s hs)
  have hcd : ContDiff ℝ 1 (fun u : ℝ ↦ -Real.exp (-u)) :=
    (Real.contDiff_exp.comp contDiff_neg).neg
  obtain ⟨K, hK⟩ := hcd.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (-M) M) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmaps hA_ac

private lemma exp_neg_integral_ae_deriv {g : ℝ → ℝ} {T : ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      deriv (fun t : ℝ ↦ -Real.exp (-∫ σ in (0 : ℝ)..t, g σ)) s =
        g s * Real.exp (-∫ σ in (0 : ℝ)..s, g σ) := by
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg] with s hs_deriv hs_mem
  let A : ℝ → ℝ := fun t ↦ ∫ σ in (0 : ℝ)..t, g σ
  have hAs := hs_deriv (uIoc_subset_uIcc hs_mem) 0 left_mem_uIcc
  have hφ : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-A s)) (A s) := by
    simpa using ((Real.hasDerivAt_exp (-A s)).comp (A s) (hasDerivAt_id (A s)).neg).fun_neg
  have hFs : HasDerivAt (fun t : ℝ ↦ -Real.exp (-∫ σ in (0 : ℝ)..t, g σ))
      (Real.exp (-A s) * g s) s := hφ.comp s hAs
  rw [hFs.deriv, mul_comm]

/-- Exact FTC identity for the integrating factor: for any interval integrable $g$ on $0..T$,
$\int_0^T g(s)\,e^{-\int_0^s g(\sigma)\,d\sigma}\,ds = 1 - e^{-\int_0^T g(\sigma)\,d\sigma}$. -/
theorem integral_mul_exp_neg_integral_eq {g : ℝ → ℝ} {T : ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ∫ s in (0 : ℝ)..T, g s * Real.exp (-∫ σ in (0 : ℝ)..s, g σ) =
      1 - Real.exp (-∫ σ in (0 : ℝ)..T, g σ) := by
  have hftc := (exp_neg_integral_ac hg).integral_deriv_eq_sub
  rw [← intervalIntegral.integral_congr_ae (exp_neg_integral_ae_deriv hg), hftc]
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero]; ring

/-- Constant-bound version of the a priori backward transport estimate: if $0 \le C$,
$0 \le f(y - s\theta) \le C\,a(y - s\theta)$ a.e. on $(0, \infty)$, and $a(y - \cdot \theta)$
is interval integrable on $[0, T]$ for all $T \ge 0$, then $0 \le u(y, \theta) \le C$. -/
theorem transportBackward_le_const {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y θ : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C)
    (hf_ae : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi 0),
      0 ≤ f (y - s • θ) ∧ f (y - s • θ) ≤ C * a (y - s • θ))
    (ha_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun s : ℝ ↦ a (y - s • θ)) volume 0 T) :
    0 ≤ transportBackward a f y θ ∧ transportBackward a f y θ ≤ C := by
  let g : ℝ → ℝ := fun s ↦ a (y - s • θ)
  let h : ℝ → ℝ := fun s ↦ f (y - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, g σ)
  change 0 ≤ ∫ s in Set.Ioi (0 : ℝ), h s ∧ (∫ s in Set.Ioi (0 : ℝ), h s) ≤ C
  by_cases hint : IntegrableOn h (Set.Ioi 0) volume
  · refine ⟨integral_nonneg_of_ae <| hf_ae.mono fun _ hs ↦
      mul_nonneg hs.1 (Real.exp_pos _).le, ?_⟩
    let G : ℕ → ℝ → ℝ := fun N s ↦ (Set.Ioc (0 : ℝ) (N : ℝ)).indicator h s
    have hG_bound : ∀ N : ℕ, ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ‖G N s‖ ≤ ‖h s‖ :=
      fun N ↦ Filter.Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Set.Ioc (0 : ℝ) (N : ℝ) <;> simp [G, hs]
    have hG_lim : ∀ᵐ s ∂volume.restrict (Set.Ioi 0),
        Tendsto (fun N : ℕ ↦ G N s) atTop (𝓝 (h s)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge s
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hsN : s ∈ Set.Ioc (0 : ℝ) (N : ℝ) := ⟨hs, hN₀.trans (Nat.cast_le.mpr hN)⟩
      exact (Set.indicator_of_mem hsN h).symm
    have htend := tendsto_integral_of_dominated_convergence (fun s ↦ ‖h s‖)
      (fun N ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint.norm hG_bound hG_lim
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun N : ℕ ↦ ?_)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [show (∫ s in Set.Ioi (0 : ℝ), G N s) = ∫ s in (0 : ℝ)..(N : ℝ), h s by
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
        ← intervalIntegral.integral_of_le hN0]]
    have hk_ae : (fun s : ℝ ↦ g s * Real.exp (-∫ σ in (0 : ℝ)..s, g σ)) =ᵐ[
        volume.restrict (Set.Ioc 0 (N : ℝ))]
        deriv (fun s : ℝ ↦ -Real.exp (-∫ σ in (0 : ℝ)..s, g σ)) := by
      filter_upwards [ae_restrict_of_ae (exp_neg_integral_ae_deriv (ha_int (N : ℝ) hN0)),
        ae_restrict_mem measurableSet_Ioc] with s hs_deriv hs_mem
      exact (hs_deriv ((uIoc_of_le hN0).symm ▸ hs_mem)).symm
    have hk_int : IntegrableOn (fun s : ℝ ↦ C * (g s * Real.exp (-∫ σ in (0 : ℝ)..s, g σ)))
        (Set.Ioc 0 (N : ℝ)) volume :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hN0).mp
        (exp_neg_integral_ac (ha_int (N : ℝ) hN0)).intervalIntegrable_deriv).congr
        hk_ae.symm).const_mul C
    have h_mono : (∫ s in (0 : ℝ)..(N : ℝ), h s) ≤
        ∫ s in (0 : ℝ)..(N : ℝ), C * (g s * Real.exp (-∫ σ in (0 : ℝ)..s, g σ)) := by
      rw [intervalIntegral.integral_of_le hN0, intervalIntegral.integral_of_le hN0]
      refine setIntegral_mono_ae_restrict (hint.mono_set Set.Ioc_subset_Ioi_self) hk_int ?_
      filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) hf_ae]
        with s hs
      calc h s ≤ (C * g s) * Real.exp (-∫ σ in (0 : ℝ)..s, g σ) :=
            mul_le_mul_of_nonneg_right hs.2 (Real.exp_pos _).le
        _ = C * (g s * Real.exp (-∫ σ in (0 : ℝ)..s, g σ)) := by ring
    refine h_mono.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_mul_exp_neg_integral_eq (ha_int (N : ℝ) hN0)]
    have hexp : 1 - Real.exp (-∫ σ in (0 : ℝ)..(N : ℝ), g σ) ≤ 1 := by
      linarith [Real.exp_pos (-∫ σ in (0 : ℝ)..(N : ℝ), g σ)]
    exact (mul_le_mul_of_nonneg_left hexp hC).trans_eq (mul_one C)
  · rw [integral_undef hint]; exact ⟨le_rfl, hC⟩

/-- A priori uniform bound for `transportBackward` (a.e. form):
$0 \le u(y, \theta) \le f_{\max} / a_{\min}$. -/
theorem transportBackward_le_div_ae {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y θ : EuclideanSpace ℝ (Fin n)} {aMin fMax : ℝ} (haMin : 0 < aMin) (hfMax : 0 ≤ fMax)
    (hf_ae : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi 0),
      0 ≤ f (y - s • θ) ∧ f (y - s • θ) ≤ (fMax / aMin) * a (y - s • θ))
    (ha_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun s : ℝ ↦ a (y - s • θ)) volume 0 T) :
    0 ≤ transportBackward a f y θ ∧ transportBackward a f y θ ≤ fMax / aMin :=
  transportBackward_le_const (div_nonneg hfMax haMin.le) hf_ae ha_int

/-- A priori uniform bound for `transportBackward` (pointwise form on $[0, \infty)$):
$0 \le u(y, \theta) \le f_{\max} / a_{\min}$. -/
theorem transportBackward_le_div {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y θ : EuclideanSpace ℝ (Fin n)} {aMin fMax : ℝ} (haMin : 0 < aMin) (hfMax : 0 ≤ fMax)
    (hf_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ f (y - s • θ))
    (hf_le : ∀ s ≥ (0 : ℝ), f (y - s • θ) ≤ (fMax / aMin) * a (y - s • θ))
    (ha_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun s : ℝ ↦ a (y - s • θ)) volume 0 T) :
    0 ≤ transportBackward a f y θ ∧ transportBackward a f y θ ≤ fMax / aMin :=
  transportBackward_le_div_ae haMin hfMax
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ⟨hf_nonneg s hs.le, hf_le s hs.le⟩)
    ha_int

/-- A priori uniform bound for `transportBackward` when $s \mapsto a(y - s\theta)$ is integrable
on $(0, \infty)$. -/
theorem transportBackward_le_div_of_integrableOn {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y θ : EuclideanSpace ℝ (Fin n)} {aMin fMax : ℝ} (haMin : 0 < aMin) (hfMax : 0 ≤ fMax)
    (hf_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ f (y - s • θ))
    (hf_le : ∀ s ≥ (0 : ℝ), f (y - s • θ) ≤ (fMax / aMin) * a (y - s • θ))
    (ha_int : IntegrableOn (fun s : ℝ ↦ a (y - s • θ)) (Set.Ioi 0) volume) :
    0 ≤ transportBackward a f y θ ∧ transportBackward a f y θ ≤ fMax / aMin :=
  transportBackward_le_div haMin hfMax hf_nonneg hf_le fun _ hT ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (ha_int.mono_set Set.Ioc_subset_Ioi_self)

/-- A priori uniform bound for `transportBackward` from $a_{\min} \le a(y - s\theta)$ and
$0 \le f(y - s\theta) \le f_{\max}$. -/
theorem transportBackward_le_div_of_bounds {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y θ : EuclideanSpace ℝ (Fin n)} {aMin fMax : ℝ} (haMin : 0 < aMin) (hfMax : 0 ≤ fMax)
    (ha_lower : ∀ s ≥ (0 : ℝ), aMin ≤ a (y - s • θ))
    (hf_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ f (y - s • θ))
    (hf_upper : ∀ s ≥ (0 : ℝ), f (y - s • θ) ≤ fMax)
    (ha_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun s : ℝ ↦ a (y - s • θ)) volume 0 T) :
    0 ≤ transportBackward a f y θ ∧ transportBackward a f y θ ≤ fMax / aMin := by
  refine transportBackward_le_div haMin hfMax hf_nonneg (fun s hs ↦ ?_) ha_int
  calc f (y - s • θ) ≤ fMax := hf_upper s hs
    _ = (fMax / aMin) * aMin := by field_simp [haMin.ne']
    _ ≤ (fMax / aMin) * a (y - s • θ) :=
      mul_le_mul_of_nonneg_left (ha_lower s hs) (div_nonneg hfMax haMin.le)

/-- Sharpness evaluation: for constant $a \equiv a_{\min} > 0$ and $f \equiv f_{\max}$,
`transportBackward` attains the exact upper bound $f_{\max} / a_{\min}$. -/
theorem transportBackward_const {aMin : ℝ} (haMin : 0 < aMin) (fMax : ℝ)
    (y θ : EuclideanSpace ℝ (Fin n)) :
    transportBackward (fun _ ↦ aMin) (fun _ ↦ fMax) y θ = fMax / aMin := by
  rw [transportBackward_apply,
    show (fun s : ℝ ↦ fMax * Real.exp (-∫ _ in (0 : ℝ)..s, aMin)) =
      fun s : ℝ ↦ (fMax / aMin) * (aMin * Real.exp (-aMin * s)) by
        ext s; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s aMin,
          neg_mul]; field_simp [haMin.ne'],
    integral_const_mul]
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -Real.exp (-aMin * t))
      (aMin * Real.exp (-aMin * s)) s := fun s _ ↦ by
    simpa [mul_comm] using
      ((Real.hasDerivAt_exp (-aMin * s)).comp s ((hasDerivAt_id s).const_mul (-aMin))).fun_neg
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-aMin * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr haMin))).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((exp_neg_integrableOn_Ioi 0 haMin).const_mul aMin) htend]
  simp only [mul_zero, Real.exp_zero, sub_neg_eq_add, zero_add, mul_one]

end UniformAPrioriBound

section ZeroAttenuationAndRadon

variable {n : ℕ}

/-- Zero-attenuation specialization: $R_0 f(x, \theta) = \int_{\mathbb{R}} f(x + t\theta)\,dt$. -/
theorem attenuatedXRayTransform_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    attenuatedXRayTransform 0 f x θ = ∫ t : ℝ, f (x + t • θ) := by
  simp [attenuatedXRayTransform_apply]

/-- Reversing the direction leaves the zero-attenuation X-ray transform invariant. -/
theorem attenuatedXRayTransform_zero_neg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x θ : EuclideanSpace ℝ (Fin n)) :
    attenuatedXRayTransform 0 f x (-θ) = attenuatedXRayTransform 0 f x θ := by
  rw [attenuatedXRayTransform_zero, attenuatedXRayTransform_zero,
    show (fun t : ℝ ↦ f (x + t • (-θ))) = fun t : ℝ ↦ f (x + (-t) • θ) by
      ext t; rw [smul_neg, neg_smul]]
  exact integral_neg_eq_self (fun t : ℝ ↦ f (x + t • θ)) volume

/-- In dimension $n = 2$, the zero-attenuation X-ray transform along $(s \omega, \omega^\perp)$
recovers `MeasureTheory.realRadonTransform`. -/
theorem attenuatedXRayTransform_zero_two_eq_realRadonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    attenuatedXRayTransform 0 f (s • ω.val) (perpUnit2 ω.val) = realRadonTransform f ω s := by
  rw [attenuatedXRayTransform_zero, realRadonTransform_apply]

end ZeroAttenuationAndRadon

section Witnesses

variable {n : ℕ}

private lemma add_smul_mem_ball_iff {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) (t ρ : ℝ) :
    (t + ρ) • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      ρ ∈ Set.Ioo (-1 - t) (1 - t) := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_lt,
    Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma indicator_ball_line_eq {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) (t : ℝ) :
    (fun ρ : ℝ ↦ Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ ↦ (1 : ℝ)) (t • θ + ρ • θ)) =
      Set.indicator (Set.Ioo (-1 - t) (1 - t)) (fun _ ↦ (1 : ℝ)) := by
  ext ρ; rw [← add_smul]
  by_cases hm : ρ ∈ Set.Ioo (-1 - t) (1 - t) <;> simp [add_smul_mem_ball_iff hθ t ρ, hm]

/-- Forward beam transform of $\mathbf{1}_{B(0, 1)}$ for unit $\theta$ at $x = t\theta$ with
$t \ge 1$: $D\chi(t\theta, \theta) = 0$. -/
theorem beamTransform_indicator_ball_of_one_le {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    beamTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      (t • θ) θ = 0 := by
  refine beamTransform_eq_zero_of_forward_vanishes fun ρ hρ ↦ ?_
  rw [← add_smul, Set.indicator_of_notMem]; rw [add_smul_mem_ball_iff hθ]
  intro hmem; linarith [hmem.2, show (0 : ℝ) < ρ from hρ]

/-- Forward beam transform of $\mathbf{1}_{B(0, 1)}$ for unit $\theta$ at $x = t\theta$ with
$-1 \le t \le 1$: $D\chi(t\theta, \theta) = 1 - t$. -/
theorem beamTransform_indicator_ball_of_mem_Icc {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    beamTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      (t • θ) θ = 1 - t := by
  rw [beamTransform_apply, indicator_ball_line_eq hθ t, setIntegral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    show Set.Ioi (0 : ℝ) ∩ Set.Ioo (-1 - t) (1 - t) = Set.Ioo 0 (1 - t) by
      ext ρ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨by linarith [ht.1], h2⟩⟩⟩,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

/-- Forward beam transform of $\mathbf{1}_{B(0, 1)}$ for unit $\theta$ at $x = t\theta$ with
$t \le -1$: $D\chi(t\theta, \theta) = 2$. -/
theorem beamTransform_indicator_ball_of_le_neg_one {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : t ≤ -1) :
    beamTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      (t • θ) θ = 2 := by
  rw [beamTransform_apply, indicator_ball_line_eq hθ t, setIntegral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Set.inter_eq_right.mpr fun _ hρ ↦ by rw [Set.mem_Ioi]; linarith [(Set.mem_Ioo.mp hρ).1, ht],
    Real.volume_Ioo, show (1 - t) - (-1 - t) = 2 by ring, ENNReal.toReal_ofReal (by norm_num)]

/-- Concrete center witness for `beamTransform` on $B(0, 1)$: $D(\mathbf{1}_{B(0, 1)})(0, \theta)
= 1$ when $\|\theta\| = 1$. -/
theorem beamTransform_indicator_ball_center {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    beamTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      0 θ = 1 := by
  simpa using beamTransform_indicator_ball_of_mem_Icc hθ (t := 0) ⟨by norm_num, by norm_num⟩

/-- Concrete center witness for `transportBackward` on $B(0, 1)$: $u(0, \theta) = 1 - e^{-1}$
when $\|\theta\| = 1$. -/
theorem transportBackward_indicator_ball_center {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    transportBackward
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      0 θ = 1 - Real.exp (-1) := by
  rw [transportBackward_apply]
  let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ))
  have hχ_mem : ∀ s : ℝ, -s • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ |s| < 1 :=
    fun s ↦ by simp [Metric.mem_ball, norm_smul, hθ]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ χ (0 - s • θ) * Real.exp (-∫ σ in (0 : ℝ)..s, χ (0 - σ • θ)))
      (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun s : ℝ ↦ Real.exp (-s))) (Set.Ioi 0) := by
    intro s hs; rw [Set.mem_Ioi] at hs; simp only [zero_sub, ← neg_smul]; dsimp only [χ]
    by_cases hs1 : s < 1
    · rw [Set.indicator_of_mem ((hχ_mem s).mpr (abs_lt.mpr ⟨by linarith, hs1⟩)),
        Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) 1 from ⟨hs, hs1⟩), one_mul]
      have hc : Set.EqOn (fun σ : ℝ ↦ χ (-σ • θ)) (fun _ ↦ (1 : ℝ)) (uIcc 0 s) := fun σ hσ ↦ by
        rw [uIcc_of_le hs.le] at hσ
        exact Set.indicator_of_mem ((hχ_mem σ).mpr (abs_lt.mpr ⟨by linarith [hσ.1],
          by linarith [hσ.2, hs1]⟩)) _
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one]
    · have hnot : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hs1 h.2
      rw [Set.indicator_of_notMem (mt (hχ_mem s).mp (not_lt.mpr ((not_lt.mp hs1).trans
        (le_abs_self s)))), Set.indicator_of_notMem hnot, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) Real.exp
  rw [neg_zero, integral_exp, Real.exp_zero] at hcomp; linarith

/-- Concrete center witness for `attenuatedXRayTransform` on $B(0, 1)$:
$R_{\mathbf{1}_{B(0, 1)}}(\mathbf{1}_{B(0, 1)})(0, \theta) = 1 - e^{-2}$ when $\|\theta\| = 1$. -/
theorem attenuatedXRayTransform_indicator_ball_center {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : ‖θ‖ = 1) :
    attenuatedXRayTransform
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ)))
      0 θ = 1 - Real.exp (-2) := by
  rw [attenuatedXRayTransform_apply]
  let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun _ ↦ (1 : ℝ))
  have heq : (fun t : ℝ ↦ χ (0 + t • θ) * Real.exp (-beamTransform χ (0 + t • θ) θ)) =
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun t : ℝ ↦ Real.exp (t - 1)) := by
    ext t; simp only [zero_add]; dsimp only [χ]
    have hmem : t • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
        t ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using add_smul_mem_ball_iff hθ 0 t
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht, one_mul,
        beamTransform_indicator_ball_of_mem_Icc hθ (Set.Ioo_subset_Icc_self ht), neg_sub]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht, zero_mul]
  rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcomp := intervalIntegral.integral_comp_sub_right (a := (-1 : ℝ)) (b := 1) Real.exp 1
  simp only [integral_exp, sub_self, Real.exp_zero] at hcomp
  rw [hcomp, show (-1 : ℝ) - 1 = -2 by norm_num]

/-- Concrete planar ($n = 2$) witness on $B(0, 1) \subset \mathbb{R}^2$ along $\omega^\perp$ at
the origin, verifying both attenuated and zero-attenuation values. -/
theorem attenuatedXRayTransform_indicator_ball_two
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    beamTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)))
        0 (perpUnit2 ω.val) = 1 ∧
      attenuatedXRayTransform
        (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)))
        (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)))
        0 (perpUnit2 ω.val) = 1 - Real.exp (-2) ∧
      attenuatedXRayTransform 0
        (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)))
        0 (perpUnit2 ω.val) = 2 := by
  have hperp : ‖perpUnit2 ω.val‖ = 1 := by simp
  refine ⟨beamTransform_indicator_ball_center hperp,
    attenuatedXRayTransform_indicator_ball_center hperp, ?_⟩
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))
  rw [show attenuatedXRayTransform 0 χ 0 (perpUnit2 ω.val) =
      attenuatedXRayTransform 0 χ ((0 : ℝ) • ω.val) (perpUnit2 ω.val) by simp,
    attenuatedXRayTransform_zero_two_eq_realRadonTransform,
    realRadonTransform_eq_re_radonTransform,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (χ x : ℂ)) =
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℂ)) by
        ext x; dsimp only [χ]
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hx],
    radonTransform_indicator_unitBall_two_of_abs_le ω.val (by simp) (s := 0) (by norm_num)]
  norm_num

/-- Convex boundary witness on $B(0, 1) \subset \mathbb{R}^2$ at
$x = \theta = \mathrm{unitCircleMap}(0) \in \partial B(0, 1)$: the forward ray exits immediately,
and $R_\chi \chi(x, x) = u(x, x) = 1 - e^{-2}$. -/
theorem attenuatedXRayTransform_indicator_ball_frontier_two :
    let θ := (unitCircleMap 0).val
    let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))
    attenuatedXRayTransform χ χ θ θ = transportBackward χ χ θ θ ∧
      attenuatedXRayTransform χ χ θ θ = 1 - Real.exp (-2) := by
  dsimp only
  let θ := (unitCircleMap 0).val
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))
  have hθ : ‖θ‖ = 1 := by simp [θ]
  have hshift : attenuatedXRayTransform χ χ θ θ = 1 - Real.exp (-2) := by
    have h1 := attenuatedXRayTransform_add_smul χ χ 0 θ 1
    rw [zero_add, one_smul] at h1
    exact h1.trans (attenuatedXRayTransform_indicator_ball_center hθ)
  have hx_fr : θ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]; exact hθ
  have hloc : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      θ + s • θ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    refine ⟨1, zero_lt_one, fun s hs hm ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, show θ + s • θ = (1 + s) • θ by rw [add_smul, one_smul],
      norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])] at hm
    linarith [hs.1]
  have hmem_iff : ∀ t : ℝ, (1 + t) • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      t ∈ Set.Ioo (-2 : ℝ) 0 := fun t ↦ by rw [add_smul_mem_ball_iff hθ 1 t]; norm_num
  have ha_int : Integrable (fun ρ : ℝ ↦ χ (θ + ρ • θ)) volume := by
    have heq := indicator_ball_line_eq hθ 1
    rw [one_smul, show (-1 - (1 : ℝ)) = -2 by norm_num, sub_self] at heq; rw [heq]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
      measurableSet_Ioo
  have hf_int : Integrable (fun t : ℝ ↦ χ (θ + t • θ) * Real.exp (-beamTransform χ (θ + t • θ) θ))
      volume := by
    have heq : (fun t : ℝ ↦ χ (θ + t • θ) * Real.exp (-beamTransform χ (θ + t • θ) θ)) =
        Set.indicator (Set.Ioo (-2 : ℝ) 0) Real.exp := by
      ext t; rw [show θ + t • θ = (1 + t) • θ by rw [add_smul, one_smul]]; dsimp only [χ]
      by_cases hm : t ∈ Set.Ioo (-2 : ℝ) 0
      · rw [Set.indicator_of_mem ((hmem_iff t).mpr hm), Set.indicator_of_mem hm, one_mul,
          beamTransform_indicator_ball_of_mem_Icc hθ ⟨by linarith [hm.1], by linarith [hm.2]⟩,
          show -(1 - (1 + t)) = t by ring]
      · rw [Set.indicator_of_notMem (mt (hmem_iff t).mp hm), Set.indicator_of_notMem hm, zero_mul]
    rw [heq]
    exact (Real.continuous_exp.continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  exact ⟨attenuatedXRayTransform_eq_transportBackward_of_convex
    (convex_ball _ _) Metric.isOpen_ball hx_fr hloc
    (fun y hy ↦ Set.indicator_of_notMem hy _) (fun y hy ↦ Set.indicator_of_notMem hy _)
    ha_int hf_int, hshift⟩

end Witnesses

end MeasureTheory
