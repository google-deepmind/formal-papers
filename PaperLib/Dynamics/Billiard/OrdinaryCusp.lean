module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Order

/-!
# Ordinary Cusps and Analytic Local Normal Forms

Local smooth diffeomorphism definitions of $m$-cusps and ordinary ($2$-)cusps for parametrized
plane curves in $\mathbb{R}^2$ and projective curves in $\mathbb{RP}^2$, invariance under affine
transformations, parameter translations, and nowhere-vanishing projective rescalings, the analytic
even/odd power-series decomposition at a cubic zero, the local normal form theorem showing that
analytic curves with $\Gamma'(s_0) = 0$ and $\det(\Gamma''(s_0), \Gamma'''(s_0)) \neq 0$ (and
projective curves with non-vanishing triple product) have ordinary cusps, and positive/negative
witnesses separating ordinary cusps from regular curves.

## Main declarations

* `Dynamics.IsMCuspAt`, `Dynamics.isMCuspAt_def`, `Dynamics.isMCuspAt_iff`,
  `Dynamics.IsOrdinaryCuspAt`, `Dynamics.isOrdinaryCuspAt_def`, `Dynamics.isOrdinaryCuspAt_iff`,
  `Dynamics.IsProjectiveMCuspAt`, `Dynamics.isProjectiveMCuspAt_def`,
  `Dynamics.isProjectiveMCuspAt_iff`, `Dynamics.IsProjectiveOrdinaryCuspAt`,
  `Dynamics.isProjectiveOrdinaryCuspAt_def`, `Dynamics.isProjectiveOrdinaryCuspAt_iff`.
* `Dynamics.isMCuspAt_of_linearEquiv_add`, `Dynamics.isMCuspAt_linearEquiv_add_iff`,
  `Dynamics.isMCuspAt_comp_add_iff`, `Dynamics.isMCuspAt_comp_add_zero_iff`,
  `Dynamics.isProjectiveMCuspAt_of_isMCuspAt_affine`, `Dynamics.isProjectiveMCuspAt_smul`,
  `Dynamics.isProjectiveMCuspAt_const_smul`.
* `Dynamics.analytic_even_odd_cusp_decomp`, `Dynamics.isOrdinaryCuspAt_of_analytic`,
  `Dynamics.isProjectiveOrdinaryCuspAt_of_analytic`.
* `Dynamics.isOrdinaryCuspAt_semiCubical`, `Dynamics.isProjectiveOrdinaryCuspAt_semiCubical`,
  `Dynamics.not_isOrdinaryCuspAt_of_deriv_ne_zero`, `Dynamics.not_isOrdinaryCuspAt_line`,
  `Dynamics.not_isProjectiveOrdinaryCuspAt_line`.

## References

* Gil Bor, Mark Spivakovsky, Serge Tabachnikov, *Cusps of caustics by reflection in ellipses*,
  arXiv:2406.11074 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace Dynamics

/-! ### Affine and Projective $m$-Cusps -/

/-- A parametrized plane curve $\Gamma : \mathbb{R} \to \mathbb{R}^2$ has an $m$-cusp at $s_0$ if
there exist open neighborhoods $I \ni s_0$, $U \ni \Gamma(s_0)$, $V \ni 0$ and a smooth
diffeomorphism $\Phi : U \to V$ with inverse $\Psi : V \to U$ such that $\Phi(\Gamma(s_0)) = 0$,
$\Gamma(I) \subseteq U$, and $\Phi(\Gamma(I)) = \{w \in V \mid w_1^m = w_0^{m+1}\}$. -/
def IsMCuspAt (m : ℕ) (Γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : Prop :=
  ∃ (I : Set ℝ) (U V : Set (EuclideanSpace ℝ (Fin 2)))
    (Φ Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
    IsOpen I ∧ s₀ ∈ I ∧ IsOpen U ∧ Γ s₀ ∈ U ∧ IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
    ContDiffOn ℝ ∞ Φ U ∧ ContDiffOn ℝ ∞ Ψ V ∧
    MapsTo Φ U V ∧ MapsTo Ψ V U ∧
    LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
    Φ (Γ s₀) = 0 ∧ MapsTo Γ I U ∧
    Φ '' (Γ '' I) = {w ∈ V | w 1 ^ m = w 0 ^ (m + 1)}

/-- Definitional expansion of `Dynamics.IsMCuspAt`. -/
theorem isMCuspAt_def (m : ℕ) (Γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    IsMCuspAt m Γ s₀ =
      (∃ (I : Set ℝ) (U V : Set (EuclideanSpace ℝ (Fin 2)))
        (Φ Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsOpen I ∧ s₀ ∈ I ∧ IsOpen U ∧ Γ s₀ ∈ U ∧ IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
        ContDiffOn ℝ ∞ Φ U ∧ ContDiffOn ℝ ∞ Ψ V ∧
        MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        Φ (Γ s₀) = 0 ∧ MapsTo Γ I U ∧
        Φ '' (Γ '' I) = {w ∈ V | w 1 ^ m = w 0 ^ (m + 1)}) :=
  rfl

@[simp, grind =]
theorem isMCuspAt_iff {m : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ} :
    IsMCuspAt m Γ s₀ ↔
      ∃ (I : Set ℝ) (U V : Set (EuclideanSpace ℝ (Fin 2)))
        (Φ Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsOpen I ∧ s₀ ∈ I ∧ IsOpen U ∧ Γ s₀ ∈ U ∧ IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
        ContDiffOn ℝ ∞ Φ U ∧ ContDiffOn ℝ ∞ Ψ V ∧
        MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        Φ (Γ s₀) = 0 ∧ MapsTo Γ I U ∧
        Φ '' (Γ '' I) = {w ∈ V | w 1 ^ m = w 0 ^ (m + 1)} :=
  Iff.rfl

/-- An ordinary (semi-cubical) cusp of a plane curve $\Gamma : \mathbb{R} \to \mathbb{R}^2$ at
$s_0$ is a $2$-cusp. -/
def IsOrdinaryCuspAt (Γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : Prop :=
  IsMCuspAt 2 Γ s₀

/-- Definitional expansion of `Dynamics.IsOrdinaryCuspAt`. -/
theorem isOrdinaryCuspAt_def (Γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    IsOrdinaryCuspAt Γ s₀ = IsMCuspAt 2 Γ s₀ :=
  rfl

@[simp, grind =]
theorem isOrdinaryCuspAt_iff {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ} :
    IsOrdinaryCuspAt Γ s₀ ↔ IsMCuspAt 2 Γ s₀ :=
  Iff.rfl

/-- A parametrized homogeneous curve $E : \mathbb{R} \to \mathbb{R}^3$ has a projective $m$-cusp
at $s_0$ if there is an affine chart determined by a linear functional $v \mapsto u \cdot v$
non-vanishing at $E(s_0)$ together with a linear isomorphism
$A : \mathbb{R}^3 \simeq \mathbb{R}^2 \times \mathbb{R}$ satisfying $(A v)_2 = u \cdot v$ in
which the affine projection $s \mapsto (A((u \cdot E(s))^{-1} E(s)))_1$ has an $m$-cusp at $s_0$. -/
def IsProjectiveMCuspAt (m : ℕ) (E : ℝ → Fin 3 → ℝ) (s₀ : ℝ) : Prop :=
  ∃ (u : Fin 3 → ℝ) (A : (Fin 3 → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)),
    dotProduct u (E s₀) ≠ 0 ∧ (∀ v, (A v).2 = dotProduct u v) ∧
    IsMCuspAt m (fun s ↦ (A ((dotProduct u (E s))⁻¹ • E s)).1) s₀

/-- Definitional expansion of `Dynamics.IsProjectiveMCuspAt`. -/
theorem isProjectiveMCuspAt_def (m : ℕ) (E : ℝ → Fin 3 → ℝ) (s₀ : ℝ) :
    IsProjectiveMCuspAt m E s₀ =
      (∃ (u : Fin 3 → ℝ) (A : (Fin 3 → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)),
        dotProduct u (E s₀) ≠ 0 ∧ (∀ v, (A v).2 = dotProduct u v) ∧
        IsMCuspAt m (fun s ↦ (A ((dotProduct u (E s))⁻¹ • E s)).1) s₀) :=
  rfl

@[simp, grind =]
theorem isProjectiveMCuspAt_iff {m : ℕ} {E : ℝ → Fin 3 → ℝ} {s₀ : ℝ} :
    IsProjectiveMCuspAt m E s₀ ↔
      ∃ (u : Fin 3 → ℝ) (A : (Fin 3 → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)),
        dotProduct u (E s₀) ≠ 0 ∧ (∀ v, (A v).2 = dotProduct u v) ∧
        IsMCuspAt m (fun s ↦ (A ((dotProduct u (E s))⁻¹ • E s)).1) s₀ :=
  Iff.rfl

/-- A projective ordinary cusp of a homogeneous curve $E : \mathbb{R} \to \mathbb{R}^3$ at $s_0$
is a projective $2$-cusp. -/
def IsProjectiveOrdinaryCuspAt (E : ℝ → Fin 3 → ℝ) (s₀ : ℝ) : Prop :=
  IsProjectiveMCuspAt 2 E s₀

/-- Definitional expansion of `Dynamics.IsProjectiveOrdinaryCuspAt`. -/
theorem isProjectiveOrdinaryCuspAt_def (E : ℝ → Fin 3 → ℝ) (s₀ : ℝ) :
    IsProjectiveOrdinaryCuspAt E s₀ = IsProjectiveMCuspAt 2 E s₀ :=
  rfl

@[simp, grind =]
theorem isProjectiveOrdinaryCuspAt_iff {E : ℝ → Fin 3 → ℝ} {s₀ : ℝ} :
    IsProjectiveOrdinaryCuspAt E s₀ ↔ IsProjectiveMCuspAt 2 E s₀ :=
  Iff.rfl

/-! ### Affine, Translation, and Projective Chart Invariance -/

/-- An $m$-cusp is preserved under any invertible affine transformation $w \mapsto L(w) + c$ of
$\mathbb{R}^2$. -/
theorem isMCuspAt_of_linearEquiv_add {m : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (hΓ : IsMCuspAt m Γ s₀) :
    IsMCuspAt m (fun s ↦ L (Γ s) + c) s₀ := by
  obtain ⟨I, U, V, Φ, Ψ, hI, hs₀, hU, hΓs₀, hV, h0V, hΦ, hΨ, hΦmap, hΨmap, hLI, hRI, hΦ0, hΓmap,
    himg⟩ := hΓ
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := L.toContinuousLinearEquiv
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ e w + c
  let Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ e.symm (w - c)
  have hT_cd : ContDiff ℝ ∞ T := e.contDiff.add contDiff_const
  have hTinv_cd : ContDiff ℝ ∞ Tinv := e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hTinvT : ∀ w, Tinv (T w) = w := fun w ↦ by simp [T, Tinv]
  have hTTinv : ∀ w, T (Tinv w) = w := fun w ↦ by simp [T, Tinv]
  refine ⟨I, Tinv ⁻¹' U, V, Φ ∘ Tinv, T ∘ Ψ, hI, hs₀, hU.preimage hTinv_cd.continuous,
    by simpa [Tinv, e] using hΓs₀, hV, h0V,
    hΦ.comp hTinv_cd.contDiffOn (mapsTo_preimage Tinv U), hT_cd.contDiffOn.comp hΨ hΨmap,
    fun _ hw ↦ hΦmap hw, fun v hv ↦ by change Tinv (T (Ψ v)) ∈ U; rw [hTinvT]; exact hΨmap hv,
    fun w hw ↦ by change T (Ψ (Φ (Tinv w))) = w; rw [hLI hw, hTTinv],
    fun v hv ↦ by change Φ (Tinv (T (Ψ v))) = v; rw [hTinvT, hRI hv],
    by change Φ (Tinv (T (Γ s₀))) = 0; rw [hTinvT, hΦ0],
    fun s hs ↦ by change Tinv (T (Γ s)) ∈ U; rw [hTinvT]; exact hΓmap hs, ?_⟩
  rw [← himg]
  ext w
  simp only [Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨Γ s, ⟨s, hs, rfl⟩, by change Φ (Γ s) = Φ (Tinv (T (Γ s))); rw [hTinvT]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨T (Γ s), ⟨s, hs, rfl⟩, by rw [hTinvT]⟩

/-- Invertible affine transformations preserve and reflect $m$-cusps. -/
theorem isMCuspAt_linearEquiv_add_iff {m : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    IsMCuspAt m (fun s ↦ L (Γ s) + c) s₀ ↔ IsMCuspAt m Γ s₀ := by
  refine ⟨fun h ↦ ?_, isMCuspAt_of_linearEquiv_add L c⟩
  convert isMCuspAt_of_linearEquiv_add L.symm (-L.symm c) h using 1
  ext s i
  simp [map_add]

private lemma isMCuspAt_comp_add_of {m : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ a : ℝ}
    (h : IsMCuspAt m Γ (s₀ + a)) : IsMCuspAt m (fun s ↦ Γ (s + a)) s₀ := by
  obtain ⟨I, U, V, Φ, Ψ, hI, hs₀, hU, hΓs₀, hV, h0V, hΦ, hΨ, hΦmap, hΨmap, hLI, hRI, hΦ0, hΓmap,
    himg⟩ := h
  refine ⟨(fun s ↦ s + a) ⁻¹' I, U, V, Φ, Ψ, hI.preimage (continuous_id.add continuous_const),
    hs₀, hU, hΓs₀, hV, h0V, hΦ, hΨ, hΦmap, hΨmap, hLI, hRI, hΦ0, fun _ hs ↦ hΓmap hs, ?_⟩
  rw [← himg]; congr 1; ext w
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s + a, hs, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨s - a, by simpa using hs, by simpa⟩⟩

/-- An $m$-cusp is invariant under parameter translation $s \mapsto s + a$. -/
theorem isMCuspAt_comp_add_iff {m : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ a : ℝ} :
    IsMCuspAt m (fun s ↦ Γ (s + a)) s₀ ↔ IsMCuspAt m Γ (s₀ + a) := by
  refine ⟨fun h ↦ ?_, isMCuspAt_comp_add_of⟩
  have h' := isMCuspAt_comp_add_of (Γ := fun s ↦ Γ (s + a)) (s₀ := s₀ + a) (a := -a)
    (by simpa only [add_neg_cancel_right] using h)
  simpa only [add_neg_cancel_right, neg_add_cancel_right] using h'

/-- Shifting the cusp parameter to $0$ preserves and reflects `Dynamics.IsMCuspAt`. -/
theorem isMCuspAt_comp_add_zero_iff {m : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ} :
    IsMCuspAt m (fun s ↦ Γ (s + s₀)) 0 ↔ IsMCuspAt m Γ s₀ := by
  simpa using (isMCuspAt_comp_add_iff (m := m) (Γ := Γ) (s₀ := 0) (a := s₀))

/-- An affine $m$-cusp in the standard $z = 1$ chart yields a projective $m$-cusp. -/
theorem isProjectiveMCuspAt_of_isMCuspAt_affine {m : ℕ} {E : ℝ → Fin 3 → ℝ} {s₀ : ℝ}
    (h2 : E s₀ 2 ≠ 0)
    (hcusp : IsMCuspAt m (fun s ↦ WithLp.toLp 2 ![E s 0 / E s 2, E s 1 / E s 2]) s₀) :
    IsProjectiveMCuspAt m E s₀ := by
  let u : Fin 3 → ℝ := ![0, 0, 1]
  let A : (Fin 3 → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { toFun := fun v ↦ (WithLp.toLp 2 ![v 0, v 1], v 2)
      invFun := fun p ↦ ![p.1 0, p.1 1, p.2]
      map_add' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp) rfl
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ Prod.ext (by ext i; fin_cases i <;> simp) rfl }
  have hu_dot : ∀ v : Fin 3 → ℝ, dotProduct u v = v 2 := fun v ↦ by
    simp [u, dotProduct, Fin.sum_univ_three]
  refine ⟨u, A, by simpa [hu_dot] using h2, fun v ↦ by simp [A, hu_dot], ?_⟩
  convert hcusp using 1
  ext s i
  fin_cases i <;> simp [A, hu_dot, div_eq_inv_mul]

/-- Projective $m$-cusps are invariant under multiplying the homogeneous lift $E$ by any
nowhere-vanishing scalar function $c : \mathbb{R} \to \mathbb{R}$. -/
theorem isProjectiveMCuspAt_smul {m : ℕ} {E : ℝ → Fin 3 → ℝ} {c : ℝ → ℝ} {s₀ : ℝ}
    (hc : ∀ s, c s ≠ 0) :
    IsProjectiveMCuspAt m (fun s ↦ c s • E s) s₀ ↔ IsProjectiveMCuspAt m E s₀ := by
  have hnorm : ∀ (u : Fin 3 → ℝ) (s : ℝ),
      (dotProduct u (c s • E s))⁻¹ • (c s • E s) = (dotProduct u (E s))⁻¹ • E s := fun u s ↦ by
    rw [dotProduct_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ (hc s), mul_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, A, hu, hA, hcusp⟩
    rw [dotProduct_smul, smul_eq_mul] at hu
    exact ⟨u, A, right_ne_zero_of_mul hu, hA, by simpa only [hnorm] using hcusp⟩
  · rintro ⟨u, A, hu, hA, hcusp⟩
    exact ⟨u, A, by rw [dotProduct_smul, smul_eq_mul]; exact mul_ne_zero (hc s₀) hu,
      hA, by simpa only [hnorm] using hcusp⟩

/-- Projective $m$-cusps are invariant under nonzero constant scalar multiplication. -/
theorem isProjectiveMCuspAt_const_smul {m : ℕ} {E : ℝ → Fin 3 → ℝ} {c : ℝ} {s₀ : ℝ} (hc : c ≠ 0) :
    IsProjectiveMCuspAt m (fun s ↦ c • E s) s₀ ↔ IsProjectiveMCuspAt m E s₀ :=
  isProjectiveMCuspAt_smul (fun _ ↦ hc)

/-! ### Analytic Even/Odd Power-Series Decomposition -/

private lemma ofScalars_even_shift_radius {c : ℕ → ℝ} {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hsumm : Summable (fun n ↦ ‖c n‖ * (ρ : ℝ) ^ n)) (m : ℕ) :
    ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ c (2 * k + m))).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have hcomp : Summable (fun k : ℕ ↦ ‖c (2 * k + m)‖ * (ρ : ℝ) ^ (2 * k + m)) :=
    hsumm.comp_injective (fun j k hjk ↦ by omega)
  refine (hcomp.mul_left (((ρ : ℝ) ^ m)⁻¹)).congr fun k ↦ ?_
  have hne : (ρ : ℝ) ^ m ≠ 0 := pow_ne_zero m (NNReal.coe_pos.mpr hρ).ne'
  simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_pow]
  rw [pow_add, pow_mul]
  field_simp [hne]

private lemma ball_sq_subset_eball {ρ : ℝ≥0} {R : ℝ≥0∞} (hρ : 0 < ρ)
    (hR : ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ R) :
    Metric.ball (0 : ℝ) ((ρ : ℝ) ^ 2) ⊆ Metric.eball 0 R := fun x hx ↦ by
  rw [Metric.mem_eball, edist_dist]
  have hdist : dist x 0 < (ρ : ℝ) ^ 2 := by simpa [Metric.mem_ball] using hx
  have hcast : ENNReal.ofReal ((ρ : ℝ) ^ 2) = ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  have hlt : ENNReal.ofReal (dist x 0) < ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hcast]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (NNReal.coe_pos.mpr hρ) 2)).mpr hdist
  exact lt_of_lt_of_le hlt hR

/-- Any real-analytic function $f : \mathbb{R} \to \mathbb{R}$ at $0$ satisfying
$f(0) = f'(0) = f''(0) = 0$ and $f'''(0) \neq 0$ splits on a ball $t^2 < r$ as
$f(t) = (t^2)^2 h_0(t^2) + t^3 h_1(t^2)$ with $h_0, h_1$ smooth on $(-r, r)$ and $h_1(0) \neq 0$. -/
theorem analytic_even_odd_cusp_decomp {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0) (hf2 : iteratedDeriv 2 f 0 = 0)
    (hf3 : iteratedDeriv 3 f 0 ≠ 0) :
    ∃ r > 0, ∃ h₀ h₁ : ℝ → ℝ,
      ContDiffOn ℝ ∞ h₀ (Metric.ball 0 r) ∧
      ContDiffOn ℝ ∞ h₁ (Metric.ball 0 r) ∧
      h₁ 0 ≠ 0 ∧
      ∀ t : ℝ, t ^ 2 < r → f t = (t ^ 2) ^ 2 * h₀ (t ^ 2) + t ^ 3 * h₁ (t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ iteratedDeriv n f 0 / n.factorial
  have hc0 : c 0 = 0 := by simp [c, hf0]
  have hc1 : c 1 = 0 := by simp [c, hf1]
  have hc2 : c 2 = 0 := by simp [c, hf2]
  have hc3 : c 3 ≠ 0 := div_ne_zero hf3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3))
  obtain ⟨R, hR⟩ := hf.hasFPowerSeriesAt
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hρ_pos' : (0 : ℝ≥0) < ρ := by exact_mod_cast hρ_pos
  have hρ_coe_pos : (0 : ℝ) < (ρ : ℝ) := NNReal.coe_pos.mpr hρ_pos'
  have hsumm : Summable (fun n ↦ ‖c n‖ * (ρ : ℝ) ^ n) := by
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_mul_pow (lt_of_lt_of_le hρ_lt hR.r_le)
  let a : ℕ → ℝ := fun k ↦ c (2 * k + 4)
  let b : ℕ → ℝ := fun k ↦ c (2 * k + 3)
  let p₀ : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  let p₁ : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hp₀_rad : ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ p₀.radius := ofScalars_even_shift_radius hρ_pos' hsumm 4
  have hp₁_rad : ((ρ ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ p₁.radius := ofScalars_even_shift_radius hρ_pos' hsumm 3
  have hr_pos_nn : (0 : ℝ≥0) < ρ ^ 2 := pow_pos hρ_pos' 2
  have hp₀_pos : 0 < p₀.radius := lt_of_lt_of_le (by exact_mod_cast hr_pos_nn) hp₀_rad
  have hp₁_pos : 0 < p₁.radius := lt_of_lt_of_le (by exact_mod_cast hr_pos_nn) hp₁_rad
  have hsub₀ := ball_sq_subset_eball hρ_pos' hp₀_rad
  have hsub₁ := ball_sq_subset_eball hρ_pos' hp₁_rad
  refine ⟨(ρ : ℝ) ^ 2, pow_pos hρ_coe_pos 2, p₀.sum, p₁.sum,
    ((p₀.hasFPowerSeriesOnBall hp₀_pos).analyticOnNhd.contDiffOn_of_completeSpace).mono hsub₀,
    ((p₁.hasFPowerSeriesOnBall hp₁_pos).analyticOnNhd.contDiffOn_of_completeSpace).mono hsub₁,
    by change FormalMultilinearSeries.ofScalarsSum b 0 ≠ 0; simpa [b] using hc3, ?_⟩
  intro t ht
  have ht_abs : |t| < (ρ : ℝ) := by
    have : |t| ^ 2 < (ρ : ℝ) ^ 2 := by simpa [sq_abs] using ht
    nlinarith [abs_nonneg t, hρ_coe_pos]
  have ht_eball : t ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    have hlt : ENNReal.ofReal |t| < (ρ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ_coe_pos).mpr ht_abs
    exact lt_trans hlt hρ_lt
  have ht2_ball : t ^ 2 ∈ Metric.ball (0 : ℝ) ((ρ : ℝ) ^ 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)]
    exact ht
  have hsum_f : HasSum (fun n ↦ c n * t ^ n) (f t) := by
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hR.hasSum ht_eball
  have hsum_shift : HasSum (fun m ↦ c (m + 3) * t ^ (m + 3)) (f t) := by
    simpa [Finset.sum_range_succ, hc0, hc1, hc2] using (hasSum_nat_add_iff' 3).mpr hsum_f
  have hsum_p₀ : HasSum (fun k ↦ a k * (t ^ 2) ^ k) (p₀.sum (t ^ 2)) := by
    simpa only [zero_add, p₀, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      (p₀.hasFPowerSeriesOnBall hp₀_pos).hasSum (hsub₀ ht2_ball)
  have hsum_p₁ : HasSum (fun k ↦ b k * (t ^ 2) ^ k) (p₁.sum (t ^ 2)) := by
    simpa only [zero_add, p₁, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      (p₁.hasFPowerSeriesOnBall hp₁_pos).hasSum (hsub₁ ht2_ball)
  have hsum_even :
      HasSum (fun k ↦ c (2 * k + 3) * t ^ (2 * k + 3)) (t ^ 3 * p₁.sum (t ^ 2)) := by
    refine (hsum_p₁.mul_left (t ^ 3)).congr_fun fun k ↦ ?_
    simp only [b]
    rw [← pow_mul, ← mul_assoc, mul_comm (t ^ 3), mul_assoc, ← pow_add, add_comm 3]
  have hsum_odd :
      HasSum (fun k ↦ c (2 * k + 1 + 3) * t ^ (2 * k + 1 + 3))
        ((t ^ 2) ^ 2 * p₀.sum (t ^ 2)) := by
    refine (hsum_p₀.mul_left ((t ^ 2) ^ 2)).congr_fun fun k ↦ ?_
    simp only [a]
    have hexp : 2 * k + 1 + 3 = 2 * k + 4 := by omega
    rw [hexp, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (t ^ (2 * 2)), mul_assoc,
      ← pow_add, add_comm 4]
  have heq := hsum_shift.unique (HasSum.even_add_odd hsum_even hsum_odd)
  linarith

/-! ### Analytic Ordinary Cusp Normal Form Theorems -/

private lemma clm_iteratedDeriv_comp_left {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] (g : F →L[ℝ] G) {f : ℝ → F}
    {x : ℝ} {n : ℕ} (hf : AnalyticAt ℝ f x) :
    iteratedDeriv n (g ∘ f) x = g (iteratedDeriv n f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_left (hf.contDiffAt (n := (n : WithTop ℕ∞))) le_rfl]
  rfl

private lemma analyticAt_real_sqrt_one : AnalyticAt ℝ Real.sqrt 1 := by
  have h1 : AnalyticAt ℝ (fun x : ℝ ↦ (1 + x) ^ ((2 : ℝ)⁻¹)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (2 : ℝ)⁻¹)).analyticAt
  have hsub : AnalyticAt ℝ (fun y : ℝ ↦ y - 1) 1 := analyticAt_id.fun_sub analyticAt_const
  have hcomp : AnalyticAt ℝ ((fun x : ℝ ↦ (1 + x) ^ ((2 : ℝ)⁻¹)) ∘ (fun y : ℝ ↦ y - 1)) 1 :=
    AnalyticAt.comp (g := fun x : ℝ ↦ (1 + x) ^ ((2 : ℝ)⁻¹)) (f := fun y : ℝ ↦ y - 1)
      (by simpa using h1) hsub
  refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [add_sub_cancel, Real.sqrt_eq_rpow, one_div]

/-- Reparametrization and even/odd normal form extraction for a normalized analytic cusp at $0$. -/
private lemma analytic_cusp_reparam {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : AnalyticAt ℝ γ 0) (hγ0 : γ 0 = 0) (hγ1 : deriv γ 0 = 0)
    (hγ20 : iteratedDeriv 2 γ 0 0 = 2) (hγ21 : iteratedDeriv 2 γ 0 1 = 0)
    (hγ31 : iteratedDeriv 3 γ 0 1 ≠ 0) :
    ∃ r > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ τ σ h₀ h₁ : ℝ → ℝ,
      ContDiffOn ℝ ∞ h₀ (Metric.ball 0 r) ∧ ContDiffOn ℝ ∞ h₁ (Metric.ball 0 r) ∧ h₁ 0 ≠ 0 ∧
      τ 0 = 0 ∧ ContinuousOn τ (Metric.ball 0 η) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) η, σ (τ t) = t ∧ γ t 0 = (τ t) ^ 2) ∧
      (∀ u ∈ Metric.ball (0 : ℝ) δ₀, τ (σ u) = u ∧ σ u ∈ Metric.ball 0 η) ∧
      (∀ u : ℝ, u ^ 2 < r → γ (σ u) 1 = (u ^ 2) ^ 2 * h₀ (u ^ 2) + u ^ 3 * h₁ (u ^ 2)) := by
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let X : ℝ → ℝ := proj₀ ∘ γ
  let Y : ℝ → ℝ := proj₁ ∘ γ
  have hX : AnalyticAt ℝ X 0 := (proj₀.analyticAt (γ 0)).comp hγ
  have hY : AnalyticAt ℝ Y 0 := (proj₁.analyticAt (γ 0)).comp hγ
  have hX0 : X 0 = 0 := by simp [X, proj₀, hγ0]
  have hY0 : Y 0 = 0 := by simp [Y, proj₁, hγ0]
  have hX1 : deriv X 0 = 0 := by
    simpa [X, proj₀, iteratedDeriv_one, hγ1] using clm_iteratedDeriv_comp_left proj₀ (n := 1) hγ
  have hY1 : deriv Y 0 = 0 := by
    simpa [Y, proj₁, iteratedDeriv_one, hγ1] using clm_iteratedDeriv_comp_left proj₁ (n := 1) hγ
  have hX2 : iteratedDeriv 2 X 0 = 2 := by
    simpa [X, proj₀, hγ20] using clm_iteratedDeriv_comp_left proj₀ (n := 2) hγ
  have hY2 : iteratedDeriv 2 Y 0 = 0 := by
    simpa [Y, proj₁, hγ21] using clm_iteratedDeriv_comp_left proj₁ (n := 2) hγ
  have hY3 : iteratedDeriv 3 Y 0 ≠ 0 := by
    rw [clm_iteratedDeriv_comp_left proj₁ (n := 3) hγ]; exact hγ31
  obtain ⟨B, hB, hX_taylor⟩ := hX.exists_eq_sum_add_pow_mul 3
  let A : ℝ → ℝ := fun t ↦ 1 + t * B t
  have hA : AnalyticAt ℝ A 0 := analyticAt_const.fun_add (analyticAt_id.fun_mul hB)
  have hA0 : A 0 = 1 := by simp [A]
  have hX_eq : ∀ t, X t = t ^ 2 * A t := fun t ↦ by
    have ht := hX_taylor t
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, hX0, hX1, hX2, Nat.factorial, smul_eq_mul] at ht
    simp only [A]; linarith
  let τ : ℝ → ℝ := fun t ↦ t * Real.sqrt (A t)
  have hsqrtA : AnalyticAt ℝ (fun t ↦ Real.sqrt (A t)) 0 :=
    (by simpa [hA0] using analyticAt_real_sqrt_one : AnalyticAt ℝ Real.sqrt (A 0)).comp hA
  have hτ : AnalyticAt ℝ τ 0 := analyticAt_id.fun_mul hsqrtA
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_deriv : HasDerivAt τ 1 0 := by
    simpa [τ, hA0] using (hasDerivAt_id' (0 : ℝ)).fun_mul hsqrtA.differentiableAt.hasDerivAt
  have hτ' : deriv τ 0 = 1 := hτ_deriv.deriv
  have hτ'_ne : deriv τ 0 ≠ 0 := by rw [hτ']; exact one_ne_zero
  let σ : ℝ → ℝ := hτ.hasStrictDerivAt.localInverse τ (deriv τ 0) 0 hτ'_ne
  have hσ : AnalyticAt ℝ σ 0 := by simpa [hτ0] using hτ.analyticAt_localInverse hτ'_ne
  have hστ : ∀ᶠ t in 𝓝 0, σ (τ t) = t :=
    hτ.hasStrictDerivAt.eventually_left_inverse (f := τ) (f' := deriv τ 0) (a := 0) hτ'_ne
  have hτσ : ∀ᶠ u in 𝓝 0, τ (σ u) = u := by
    simpa [hτ0] using
      hτ.hasStrictDerivAt.eventually_right_inverse (f := τ) (f' := deriv τ 0) (a := 0) hτ'_ne
  have hσ0 : σ 0 = 0 := by simpa [hτ0] using hστ.self_of_nhds
  have hσ_deriv : HasDerivAt σ 1 0 := by
    have hs := hτ.hasStrictDerivAt.to_localInverse (f := τ) (f' := deriv τ 0) (a := 0) hτ'_ne
    simpa [σ, hτ0, hτ'] using hs.hasDerivAt
  let f : ℝ → ℝ := Y ∘ σ
  have hf : AnalyticAt ℝ f 0 :=
    (by simpa [hσ0] using hY : AnalyticAt ℝ Y (σ 0)).comp hσ
  obtain ⟨RY, hRY, hY_taylor⟩ := hY.exists_eq_sum_add_pow_mul 4
  obtain ⟨Rσ, hRσ, hσ_taylor⟩ := hσ.exists_eq_sum_add_pow_mul 2
  have hY_eq : ∀ t, Y t = t ^ 3 * (iteratedDeriv 3 Y 0 / 6 + t * RY t) := fun t ↦ by
    have ht := hY_taylor t
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, hY0, hY1, hY2, Nat.factorial, smul_eq_mul] at ht
    norm_num at ht; linarith
  have hσ_eq : ∀ u, σ u = u * (1 + u * Rσ u) := fun u ↦ by
    have hu := hσ_taylor u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, hσ0, hσ_deriv.deriv, Nat.factorial,
      smul_eq_mul] at hu
    norm_num at hu; linarith
  let G : ℝ → ℝ := fun u ↦ (1 + u * Rσ u) ^ 3 * (iteratedDeriv 3 Y 0 / 6 + σ u * RY (σ u))
  have hG : AnalyticAt ℝ G 0 :=
    ((analyticAt_const.fun_add (analyticAt_id.fun_mul hRσ)).pow 3).fun_mul
      (analyticAt_const.fun_add (hσ.fun_mul
        ((by simpa [hσ0] using hRY : AnalyticAt ℝ RY (σ 0)).comp hσ)))
  have hG0 : G 0 ≠ 0 := by
    simp only [G, zero_mul, add_zero, one_pow, one_mul, hσ0]
    exact div_ne_zero hY3 (by norm_num)
  have hf_ord : analyticOrderAt f 0 = (3 : ℕ) := by
    rw [hf.analyticOrderAt_eq_natCast]
    refine ⟨G, hG, hG0, Eventually.of_forall fun u ↦ ?_⟩
    simp only [f, G, Function.comp_apply, sub_zero, smul_eq_mul]
    rw [hY_eq (σ u)]; nth_rw 1 [hσ_eq u]; ring
  have hf_derivs := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hf_ord
  obtain ⟨r, hr_pos, h₀, h₁, hh₀, hh₁, hh₁0, hf_decomp⟩ :=
    analytic_even_odd_cusp_decomp hf (by simpa using hf_derivs.1 0 (by omega))
      (by simpa [iteratedDeriv_one] using hf_derivs.1 1 (by omega))
      (hf_derivs.1 2 (by omega)) hf_derivs.2
  have hA_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < A t :=
    hA.continuousAt.eventually (by rw [hA0]; exact Ioi_mem_nhds zero_lt_one)
  obtain ⟨η, hη_pos, hη_spec⟩ :=
    Metric.eventually_nhds_iff.mp (hA_pos_ev.and (hστ.and hτ.eventually_continuousAt))
  have hσ_ball_ev : ∀ᶠ u in 𝓝 (0 : ℝ), σ u ∈ Metric.ball 0 η :=
    hσ.continuousAt.eventually (by rw [hσ0]; exact Metric.ball_mem_nhds (0 : ℝ) hη_pos)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := Metric.eventually_nhds_iff.mp (hτσ.and hσ_ball_ev)
  refine ⟨r, hr_pos, η, hη_pos, δ₀, hδ₀_pos, τ, σ, h₀, h₁, hh₀, hh₁, hh₁0, hτ0,
    fun t ht ↦ (hη_spec ht).2.2.continuousWithinAt, fun t ht ↦ ?_,
    fun u hu ↦ hδ₀_spec hu, fun u hu ↦ hf_decomp u hu⟩
  have hηt := hη_spec ht
  refine ⟨hηt.2.1, ?_⟩
  change X t = (τ t) ^ 2
  rw [hX_eq t]
  simp only [τ, mul_pow, Real.sq_sqrt hηt.1.le]

private lemma semiCubical_param {x y : ℝ} (h : y ^ 2 = x ^ 3) :
    ∃ u : ℝ, u ^ 2 = x ∧ u ^ 3 = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := by simpa [hx] using h
    exact ⟨0, by simp [hx], by simp [hy]⟩
  · refine ⟨y / x, ?_, ?_⟩
    · rw [div_pow, h]; field_simp [hx]
    · have h2 : (y / x) ^ 2 = x := by rw [div_pow, h]; field_simp [hx]
      calc (y / x) ^ 3 = (y / x) ^ 2 * (y / x) := by ring
        _ = x * (y / x) := by rw [h2]
        _ = y := mul_div_cancel₀ y hx

/-- Explicit smooth diffeomorphism straightening a reparametrized analytic cusp to $w_1^2 = w_0^3$.
-/
private lemma isOrdinaryCuspAt_of_reparam_decomp {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {r η δ₀ : ℝ} {τ σ h₀ h₁ : ℝ → ℝ} (hγ0 : γ 0 = 0)
    (hr_pos : 0 < r) (hη_pos : 0 < η) (hδ₀_pos : 0 < δ₀)
    (hh₀ : ContDiffOn ℝ ∞ h₀ (Metric.ball 0 r)) (hh₁ : ContDiffOn ℝ ∞ h₁ (Metric.ball 0 r))
    (hh₁0 : h₁ 0 ≠ 0) (hτ0 : τ 0 = 0) (hτ_cont : ContinuousOn τ (Metric.ball 0 η))
    (hη_spec : ∀ t ∈ Metric.ball (0 : ℝ) η, σ (τ t) = t ∧ γ t 0 = (τ t) ^ 2)
    (hδ₀_spec : ∀ u ∈ Metric.ball (0 : ℝ) δ₀, τ (σ u) = u ∧ σ u ∈ Metric.ball 0 η)
    (hf_decomp : ∀ u : ℝ, u ^ 2 < r → γ (σ u) 1 = (u ^ 2) ^ 2 * h₀ (u ^ 2) + u ^ 3 * h₁ (u ^ 2)) :
    IsOrdinaryCuspAt γ 0 := by
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hh₁_cont0 : ContinuousAt h₁ 0 :=
    hh₁.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp (hh₁_cont0.eventually_ne hh₁0)
  let δ : ℝ := min δ₀ (min (Real.sqrt (min r r₁) / 2) 1)
  have hmin_pos : 0 < min r r₁ := lt_min hr_pos hr₁_pos
  have hδ_pos : 0 < δ :=
    lt_min hδ₀_pos (lt_min (half_pos (Real.sqrt_pos.mpr hmin_pos)) zero_lt_one)
  have hδ2_lt_min : δ ^ 2 < min r r₁ := by
    have hsq : δ ^ 2 ≤ (Real.sqrt (min r r₁) / 2) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (min r r₁)])
        (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [div_pow, Real.sq_sqrt hmin_pos.le] at hsq; linarith
  have hδ2_lt_r : δ ^ 2 < r := lt_of_lt_of_le hδ2_lt_min (min_le_left _ _)
  have hh₁_ne : ∀ x : ℝ, |x| < δ ^ 2 → h₁ x ≠ 0 := fun x hx ↦
    hr₁_spec (by
      simpa [Real.dist_eq] using lt_trans hx (lt_of_lt_of_le hδ2_lt_min (min_le_right _ _)))
  let I : Set ℝ := Metric.ball 0 η ∩ τ ⁻¹' Metric.ball 0 δ
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {w | |w 0| < δ ^ 2}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {w | |w 0| < δ ^ 2 ∧ |w 1| < δ ^ 3}
  let Φ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![w 0, (w 1 - w 0 ^ 2 * h₀ (w 0)) / h₁ (w 0)]
  let Ψ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![w 0, w 1 * h₁ (w 0) + w 0 ^ 2 * h₀ (w 0)]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := W ∩ Φ₁ ⁻¹' V
  have h0I : (0 : ℝ) ∈ I :=
    ⟨Metric.mem_ball_self hη_pos, by rw [Set.mem_preimage, hτ0]; exact Metric.mem_ball_self hδ_pos⟩
  have hW_open : IsOpen W := by
    rw [show W = proj₀ ⁻¹' Metric.ball 0 (δ ^ 2) by ext w; simp [W, proj₀, Metric.mem_ball]]
    exact Metric.isOpen_ball.preimage proj₀.continuous
  have hV_open : IsOpen V := by
    rw [show V = proj₀ ⁻¹' Metric.ball 0 (δ ^ 2) ∩ proj₁ ⁻¹' Metric.ball 0 (δ ^ 3) by
      ext w; simp [V, proj₀, proj₁, Metric.mem_ball]]
    exact (Metric.isOpen_ball.preimage proj₀.continuous).inter
      (Metric.isOpen_ball.preimage proj₁.continuous)
  have h0V : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := by simp [V, pow_pos hδ_pos]
  have hW_maps_r : MapsTo (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) W (Metric.ball 0 r) :=
    fun _ hw ↦ by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_trans hw hδ2_lt_r
  have hΦ₁_cd_W : ContDiffOn ℝ ∞ Φ₁ W := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact proj₀.contDiff.contDiffOn
    · exact ((proj₁.contDiff.contDiffOn).sub ((proj₀.contDiff.contDiffOn.pow 2).mul
        (hh₀.comp proj₀.contDiff.contDiffOn hW_maps_r))).div
        (hh₁.comp proj₀.contDiff.contDiffOn hW_maps_r) (fun w hw ↦ hh₁_ne (w 0) hw)
  have hΨ₁_cd_V : ContDiffOn ℝ ∞ Ψ₁ V := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact proj₀.contDiff.contDiffOn
    · have hV_maps_r : MapsTo (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) V (Metric.ball 0 r) :=
        hW_maps_r.mono_left (fun _ hw ↦ hw.1)
      exact ((proj₁.contDiff.contDiffOn).mul (hh₁.comp proj₀.contDiff.contDiffOn hV_maps_r)).add
        ((proj₀.contDiff.contDiffOn.pow 2).mul (hh₀.comp proj₀.contDiff.contDiffOn hV_maps_r))
  have hΦ₁0 : Φ₁ (γ 0) = 0 := by ext i; fin_cases i <;> simp [Φ₁, hγ0]
  have hRI : RightInvOn Ψ₁ Φ₁ V := fun v hv ↦ by
    ext i; fin_cases i
    · simp [Φ₁, Ψ₁]
    · simp only [Φ₁, Ψ₁, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right]
      exact mul_div_cancel_right₀ (v 1) (hh₁_ne (v 0) hv.1)
  have hLI : LeftInvOn Ψ₁ Φ₁ U := fun w hw ↦ by
    ext i; fin_cases i
    · simp [Φ₁, Ψ₁]
    · simp only [Φ₁, Ψ₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_mul_cancel₀ _ (hh₁_ne (w 0) hw.1), sub_add_cancel]; simp
  have hτ_bds : ∀ t ∈ I, (τ t) ^ 2 < δ ^ 2 ∧ |(τ t) ^ 3| < δ ^ 3 := fun t ht ↦ by
    have hlt : |τ t| < δ := by simpa [Metric.mem_ball] using ht.2
    have h2 : (τ t) ^ 2 < δ ^ 2 := by
      have : |τ t| ^ 2 < δ ^ 2 := by nlinarith [abs_nonneg (τ t), hδ_pos]
      simpa [sq_abs] using this
    exact ⟨h2, by simpa [abs_pow] using pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)⟩
  have hΦ₁_γ : ∀ t ∈ I, Φ₁ (γ t) = WithLp.toLp 2 ![(τ t) ^ 2, (τ t) ^ 3] := fun t ht ↦ by
    have hηt := hη_spec t ht.1
    have h2 := (hτ_bds t ht).1
    have hY_t : γ t 1 = ((τ t) ^ 2) ^ 2 * h₀ ((τ t) ^ 2) + (τ t) ^ 3 * h₁ ((τ t) ^ 2) := by
      simpa [hηt.1] using hf_decomp (τ t) (lt_trans h2 hδ2_lt_r)
    have hne : h₁ ((τ t) ^ 2) ≠ 0 :=
      hh₁_ne ((τ t) ^ 2) (by simpa [abs_of_nonneg (sq_nonneg (τ t))] using h2)
    ext i; fin_cases i
    · simp [Φ₁, hηt.2]
    · simp only [Φ₁, hηt.2, hY_t, add_sub_cancel_left]
      exact mul_div_cancel_right₀ _ hne
  have hΦ₁_memV : ∀ t ∈ I, Φ₁ (γ t) ∈ V := fun t ht ↦ by
    rw [hΦ₁_γ t ht]
    exact ⟨by simpa [abs_of_nonneg (sq_nonneg (τ t))] using (hτ_bds t ht).1, (hτ_bds t ht).2⟩
  refine ⟨I, U, V, Φ₁, Ψ₁, hτ_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball,
    h0I, hΦ₁_cd_W.continuousOn.isOpen_inter_preimage hW_open hV_open,
    ⟨by simp [W, hγ0, pow_pos hδ_pos], by simpa [hΦ₁0] using h0V⟩, hV_open, h0V,
    hΦ₁_cd_W.mono inter_subset_left, hΨ₁_cd_V, fun _ hw ↦ hw.2,
    fun v hv ↦ ⟨by simpa [W, Ψ₁] using hv.1, by change Φ₁ (Ψ₁ v) ∈ V; rw [hRI hv]; exact hv⟩,
    hLI, hRI, hΦ₁0,
    fun t ht ↦ ⟨by
      simpa [W, (hη_spec t ht.1).2, abs_of_nonneg (sq_nonneg (τ t))] using (hτ_bds t ht).1,
      hΦ₁_memV t ht⟩, ?_⟩
  ext w; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨hΦ₁_memV t ht, ?_⟩
    rw [hΦ₁_γ t ht]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rintro ⟨hwV, hcusp_eq⟩
    obtain ⟨u, hu2, hu3⟩ := semiCubical_param hcusp_eq
    have hu_abs : |u| < δ := by
      have hsq : |u| ^ 2 < δ ^ 2 := by
        rw [sq_abs, hu2]; exact lt_of_le_of_lt (le_abs_self (w 0)) hwV.1
      nlinarith [abs_nonneg u, hδ_pos]
    have hδ₀u := hδ₀_spec u (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hu_abs (min_le_left _ _))
    have hσu_I : σ u ∈ I :=
      ⟨hδ₀u.2, by
        rw [Set.mem_preimage, hδ₀u.1, Metric.mem_ball, Real.dist_eq, sub_zero]; exact hu_abs⟩
    refine ⟨γ (σ u), ⟨σ u, hσu_I, rfl⟩, ?_⟩
    rw [hΦ₁_γ (σ u) hσu_I, hδ₀u.1, hu2, hu3]
    ext i; fin_cases i <;> simp

/-- **Affine analytic ordinary cusp theorem**: if $\Gamma : \mathbb{R} \to \mathbb{R}^2$ is
real-analytic at $s_0$ with $\Gamma'(s_0) = 0$ and linearly independent second and third
derivatives ($\det(\Gamma''(s_0), \Gamma'''(s_0)) \neq 0$), then $\Gamma$ has an ordinary cusp
at $s_0$. -/
theorem isOrdinaryCuspAt_of_analytic {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hΓ : AnalyticAt ℝ Γ s₀) (hΓ' : deriv Γ s₀ = 0)
    (hdet : iteratedDeriv 2 Γ s₀ 0 * iteratedDeriv 3 Γ s₀ 1 -
      iteratedDeriv 2 Γ s₀ 1 * iteratedDeriv 3 Γ s₀ 0 ≠ 0) :
    IsOrdinaryCuspAt Γ s₀ := by
  rw [isOrdinaryCuspAt_iff, ← isMCuspAt_comp_add_zero_iff]
  let Γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Γ (t + s₀)
  have hadd : AnalyticAt ℝ (fun t : ℝ ↦ t + s₀) 0 := analyticAt_id.fun_add analyticAt_const
  have hΓ₁ : AnalyticAt ℝ Γ₁ 0 :=
    AnalyticAt.comp (g := Γ) (f := fun t : ℝ ↦ t + s₀) (by simpa using hΓ) hadd
  have hiter : ∀ n, iteratedDeriv n Γ₁ 0 = iteratedDeriv n Γ s₀ := fun n ↦ by
    simpa [Γ₁] using congr_fun (iteratedDeriv_comp_add_const n Γ s₀) 0
  have hΓ₁' : deriv Γ₁ 0 = 0 := by simpa [iteratedDeriv_one, hΓ'] using hiter 1
  let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • iteratedDeriv 2 Γ₁ 0
  let v : EuclideanSpace ℝ (Fin 2) := (1 / 6 : ℝ) • iteratedDeriv 3 Γ₁ 0
  let Δ : ℝ := u 0 * v 1 - u 1 * v 0
  have hΔ : Δ ≠ 0 := by
    have hΔ_eq : Δ = (1 / 12 : ℝ) *
        (iteratedDeriv 2 Γ s₀ 0 * iteratedDeriv 3 Γ s₀ 1 -
          iteratedDeriv 2 Γ s₀ 1 * iteratedDeriv 3 Γ s₀ 0) := by
      simp only [Δ, u, v, hiter 2, hiter 3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hΔ_eq]
    exact mul_ne_zero (by norm_num) hdet
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun w ↦ WithLp.toLp 2 ![w 0 * u 0 + w 1 * v 0, w 0 * u 1 + w 1 * v 1]
      invFun := fun w ↦ WithLp.toLp 2 ![(v 1 * w 0 - v 0 * w 1) / Δ, (-u 1 * w 0 + u 0 * w 1) / Δ]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun _ ↦ by
        ext i; fin_cases i <;> (simp; field_simp [hΔ]; simp only [Δ]; ring)
      right_inv := fun _ ↦ by
        ext i; fin_cases i <;> (simp; field_simp [hΔ]; simp only [Δ]; ring) }
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ L.symm (Γ₁ t - Γ₁ 0)
  have hΓ₁_eq : Γ₁ = fun t ↦ L (γ t) + Γ₁ 0 := by ext t i; simp [γ]
  change IsMCuspAt 2 Γ₁ 0
  rw [hΓ₁_eq]
  apply isMCuspAt_of_linearEquiv_add L (Γ₁ 0)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := L.symm.toContinuousLinearEquiv
  have hγ_ana : AnalyticAt ℝ γ 0 :=
    (e.toContinuousLinearMap.analyticAt _).comp (hΓ₁.fun_sub analyticAt_const)
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ_iter : ∀ n ≥ 1, iteratedDeriv n γ 0 = L.symm (iteratedDeriv n Γ₁ 0) := fun n hn ↦ by
    have hsub : AnalyticAt ℝ (fun t ↦ Γ₁ t - Γ₁ 0) 0 := hΓ₁.fun_sub analyticAt_const
    have h1 := clm_iteratedDeriv_comp_left e.toContinuousLinearMap (n := n) hsub
    have h2 : iteratedDeriv n (fun t ↦ Γ₁ t - Γ₁ 0) 0 = iteratedDeriv n Γ₁ 0 := by
      rw [iteratedDeriv_fun_sub (hΓ₁.contDiffAt (n := (n : WithTop ℕ∞))) contDiffAt_const,
        iteratedDeriv_const]
      simp [show n ≠ 0 by omega]
    simpa [γ, e, Function.comp_def, h2] using h1
  have hγ1 : deriv γ 0 = 0 := by simpa [iteratedDeriv_one, hΓ₁'] using hγ_iter 1 le_rfl
  have hγ2 : iteratedDeriv 2 γ 0 = WithLp.toLp 2 ![2, 0] := by
    rw [hγ_iter 2 (by omega)]
    have h2u : iteratedDeriv 2 Γ₁ 0 = L (WithLp.toLp 2 ![2, 0]) := by
      ext i; fin_cases i <;> simp [L, u]
    rw [h2u, L.symm_apply_apply]
  have hγ3 : iteratedDeriv 3 γ 0 = WithLp.toLp 2 ![0, 6] := by
    rw [hγ_iter 3 (by omega)]
    have h6v : iteratedDeriv 3 Γ₁ 0 = L (WithLp.toLp 2 ![0, 6]) := by
      ext i; fin_cases i <;> simp [L, v]
    rw [h6v, L.symm_apply_apply]
  obtain ⟨r, hr, η, hη, δ₀, hδ₀, τ, σ, h₀, h₁, hh₀, hh₁, hh₁0, hτ0, hτc, hηs, hδs, hdec⟩ :=
    analytic_cusp_reparam hγ_ana hγ0 hγ1 (by simp [hγ2]) (by simp [hγ2]) (by simp [hγ3])
  exact isOrdinaryCuspAt_of_reparam_decomp hγ0 hr hη hδ₀ hh₀ hh₁ hh₁0 hτ0 hτc hηs hδs hdec

private lemma crossProduct_cramer_identity (e₀ e₁ e₂ v : Fin 3 → ℝ) :
    dotProduct (crossProduct e₁ e₂) v • e₀ +
      dotProduct (crossProduct e₂ e₀) v • e₁ +
      dotProduct (crossProduct e₀ e₁) v • e₂ =
      dotProduct e₂ (crossProduct e₀ e₁) • v := by
  ext i
  fin_cases i <;>
    simp [dotProduct, crossProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

private lemma dotProduct_crossProduct_self_left (a b : Fin 3 → ℝ) :
    dotProduct (crossProduct a b) a = 0 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

private lemma dotProduct_crossProduct_self_right (a b : Fin 3 → ℝ) :
    dotProduct (crossProduct a b) b = 0 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

private lemma dotProduct_crossProduct_cycle (a b c : Fin 3 → ℝ) :
    dotProduct (crossProduct a b) c = dotProduct (crossProduct b c) a := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- **Projective analytic ordinary cusp theorem**: if $E : \mathbb{R} \to \mathbb{R}^3$ is
real-analytic at $s_0$, $u \cdot E(s_0) \neq 0$, and the affine-normalized lift
$\widetilde{E}(s) = (u \cdot E(s))^{-1} E(s)$ satisfies $\widetilde{E}'(s_0) = 0$ and
$\widetilde{E}(s_0) \cdot (\widetilde{E}''(s_0) \times \widetilde{E}'''(s_0)) \neq 0$, then $E$
has a projective ordinary cusp at $s_0$. -/
theorem isProjectiveOrdinaryCuspAt_of_analytic {E : ℝ → Fin 3 → ℝ} {s₀ : ℝ} {u : Fin 3 → ℝ}
    (hE : AnalyticAt ℝ E s₀) (hu : dotProduct u (E s₀) ≠ 0)
    (hE' : deriv (fun s ↦ (dotProduct u (E s))⁻¹ • E s) s₀ = 0)
    (hdet : dotProduct ((dotProduct u (E s₀))⁻¹ • E s₀)
      (crossProduct
        (iteratedDeriv 2 (fun s ↦ (dotProduct u (E s))⁻¹ • E s) s₀)
        (iteratedDeriv 3 (fun s ↦ (dotProduct u (E s))⁻¹ • E s) s₀)) ≠ 0) :
    IsProjectiveOrdinaryCuspAt E s₀ := by
  let Etilde : ℝ → Fin 3 → ℝ := fun s ↦ (dotProduct u (E s))⁻¹ • E s
  let dotL : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (LinearMap.mk₂ ℝ (fun a b : Fin 3 → ℝ ↦ dotProduct a b)
      (fun a b c ↦ add_dotProduct a b c) (fun r a b ↦ smul_dotProduct r a b)
      (fun a b c ↦ dotProduct_add a b c)
      (fun r a b ↦ dotProduct_smul r a b) u).toContinuousLinearMap
  have huE_ana : AnalyticAt ℝ (fun s ↦ dotProduct u (E s)) s₀ := (dotL.analyticAt (E s₀)).comp hE
  have hEtilde_ana : AnalyticAt ℝ Etilde s₀ := (huE_ana.inv hu).fun_smul hE
  have hdot_ev : (fun s ↦ dotProduct u (Etilde s)) =ᶠ[𝓝 s₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [huE_ana.continuousAt.eventually_ne hu] with s hs
    simp only [Etilde, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hs]
  let e₀ : Fin 3 → ℝ := iteratedDeriv 2 Etilde s₀
  let e₁ : Fin 3 → ℝ := iteratedDeriv 3 Etilde s₀
  let e₂ : Fin 3 → ℝ := Etilde s₀
  have hu_e₂ : dotProduct u e₂ = 1 := by
    simp only [e₂, Etilde, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hu_e₀ : dotProduct u e₀ = 0 := by
    have h1 := clm_iteratedDeriv_comp_left dotL (n := 2) hEtilde_ana
    have h2 : iteratedDeriv 2 (fun s ↦ dotProduct u (Etilde s)) s₀ = 0 := by
      rw [hdot_ev.iteratedDeriv_eq 2, iteratedDeriv_const]; simp
    simpa [e₀, dotL, Function.comp_def, h2] using h1.symm
  have hu_e₁ : dotProduct u e₁ = 0 := by
    have h1 := clm_iteratedDeriv_comp_left dotL (n := 3) hEtilde_ana
    have h2 : iteratedDeriv 3 (fun s ↦ dotProduct u (Etilde s)) s₀ = 0 := by
      rw [hdot_ev.iteratedDeriv_eq 3, iteratedDeriv_const]; simp
    simpa [e₁, dotL, Function.comp_def, h2] using h1.symm
  let Δ : ℝ := dotProduct e₂ (crossProduct e₀ e₁)
  have hΔ : Δ ≠ 0 := hdet
  have hu_cross : ∀ v : Fin 3 → ℝ, dotProduct (crossProduct e₀ e₁) v = Δ * dotProduct u v := by
    intro v
    have hcr := congrArg (dotProduct u) (crossProduct_cramer_identity e₀ e₁ e₂ v)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_e₀, hu_e₁, hu_e₂, mul_zero,
      zero_add, mul_one] at hcr
    exact hcr
  have h00 : dotProduct (crossProduct e₁ e₂) e₀ = Δ := by
    rw [dotProduct_crossProduct_cycle, dotProduct_crossProduct_cycle, dotProduct_comm]
  have h11 : dotProduct (crossProduct e₂ e₀) e₁ = Δ := by
    rw [dotProduct_crossProduct_cycle, dotProduct_comm]
  let A : (Fin 3 → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { toFun := fun v ↦
        (WithLp.toLp 2 ![dotProduct (crossProduct e₁ e₂) v / Δ,
          dotProduct (crossProduct e₂ e₀) v / Δ], dotProduct u v)
      invFun := fun p ↦ p.1 0 • e₀ + p.1 1 • e₁ + p.2 • e₂
      map_add' := fun _ _ ↦
        Prod.ext (by ext i; fin_cases i <;> simp [dotProduct_add, add_div])
          (by simp [dotProduct_add])
      map_smul' := fun _ _ ↦
        Prod.ext (by ext i; fin_cases i <;> simp [dotProduct_smul, mul_div_assoc])
          (by simp [dotProduct_smul])
      left_inv := fun v ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcr' : (dotProduct (crossProduct e₁ e₂) v / Δ) • e₀ +
            (dotProduct (crossProduct e₂ e₀) v / Δ) • e₁ + (dotProduct u v) • e₂ =
            Δ⁻¹ • (dotProduct (crossProduct e₁ e₂) v • e₀ +
              dotProduct (crossProduct e₂ e₀) v • e₁ + dotProduct (crossProduct e₀ e₁) v • e₂) := by
          rw [hu_cross v]; simp only [smul_add, smul_smul, div_eq_inv_mul]
          rw [inv_mul_cancel_left₀ hΔ]
        rw [hcr', crossProduct_cramer_identity, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
      right_inv := fun p ↦ by
        ext i
        · fin_cases i
          · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h00,
              dotProduct_crossProduct_self_left, dotProduct_crossProduct_self_right,
              mul_zero, add_zero]
            exact mul_div_cancel_right₀ (p.1 0) hΔ
          · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h11,
              dotProduct_crossProduct_self_left, dotProduct_crossProduct_self_right,
              mul_zero, zero_add, add_zero]
            exact mul_div_cancel_right₀ (p.1 1) hΔ
        · simp [dotProduct_add, dotProduct_smul, hu_e₀, hu_e₁, hu_e₂] }
  refine ⟨u, A, hu, fun _ ↦ rfl, ?_⟩
  let fstA : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp A.toLinearMap).toContinuousLinearMap
  let Γ : ℝ → EuclideanSpace ℝ (Fin 2) := fstA ∘ Etilde
  have hΓ_ana : AnalyticAt ℝ Γ s₀ := (fstA.analyticAt (Etilde s₀)).comp hEtilde_ana
  have hΓ_iter : ∀ n, iteratedDeriv n Γ s₀ = (A (iteratedDeriv n Etilde s₀)).1 := fun n ↦
    clm_iteratedDeriv_comp_left fstA (n := n) hEtilde_ana
  have hΓ' : deriv Γ s₀ = 0 := by
    have h1 := hΓ_iter 1
    rw [iteratedDeriv_one, iteratedDeriv_one, hE', map_zero] at h1
    exact h1
  have hΓ2 : iteratedDeriv 2 Γ s₀ = WithLp.toLp 2 ![1, 0] := by
    rw [hΓ_iter 2]; ext i; fin_cases i
    · simp only [A, e₀, h00, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      exact div_self hΔ
    · simp [A, e₀, dotProduct_crossProduct_self_right]
  have hΓ3 : iteratedDeriv 3 Γ s₀ = WithLp.toLp 2 ![0, 1] := by
    rw [hΓ_iter 3]; ext i; fin_cases i
    · simp [A, e₁, dotProduct_crossProduct_self_left]
    · simp only [A, e₁, h11, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      exact div_self hΔ
  have hdet' : iteratedDeriv 2 Γ s₀ 0 * iteratedDeriv 3 Γ s₀ 1 -
      iteratedDeriv 2 Γ s₀ 1 * iteratedDeriv 3 Γ s₀ 0 ≠ 0 := by
    rw [hΓ2, hΓ3]; norm_num
  exact isOrdinaryCuspAt_of_analytic hΓ_ana hΓ' hdet'

/-! ### Positive and Negative Witnesses -/

/-- Positive witness: the standard semi-cubical parabola $t \mapsto (t^2, t^3)$ has an ordinary
cusp at $t = 0$. -/
theorem isOrdinaryCuspAt_semiCubical :
    IsOrdinaryCuspAt (fun t : ℝ ↦ WithLp.toLp 2 ![t ^ 2, t ^ 3]) 0 := by
  refine ⟨univ, univ, univ, id, id, isOpen_univ, mem_univ 0, isOpen_univ, mem_univ _,
    isOpen_univ, mem_univ _, contDiffOn_id, contDiffOn_id, mapsTo_univ _ _, mapsTo_univ _ _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, by ext i; fin_cases i <;> simp, mapsTo_univ _ _, ?_⟩
  ext w
  simp only [image_id, mem_image, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · intro hw
    obtain ⟨u, hu2, hu3⟩ := semiCubical_param hw
    exact ⟨u, by ext i; fin_cases i <;> simp [hu2, hu3]⟩

/-- Positive projective witness: the homogeneous semi-cubical parabola $t \mapsto (t^2, t^3, 1)$
has a projective ordinary cusp at $t = 0$. -/
theorem isProjectiveOrdinaryCuspAt_semiCubical :
    IsProjectiveOrdinaryCuspAt (fun t : ℝ ↦ ![t ^ 2, t ^ 3, 1]) 0 := by
  apply isProjectiveMCuspAt_of_isMCuspAt_affine (by simp)
  simpa using isOrdinaryCuspAt_semiCubical

/-- Negative characterization: a curve differentiable at $s_0$ with non-vanishing velocity
$\Gamma'(s_0) \neq 0$ cannot have an ordinary cusp at $s_0$. -/
theorem not_isOrdinaryCuspAt_of_deriv_ne_zero {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hΓ : DifferentiableAt ℝ Γ s₀) (hΓ' : deriv Γ s₀ ≠ 0) :
    ¬ IsOrdinaryCuspAt Γ s₀ := by
  rintro ⟨I, U, V, Φ, Ψ, hI, hs₀, hU, hΓs₀, hV, h0V, hΦ, hΨ, _hΦmap, _hΨmap, hLI, _hRI, hΦ0,
    _hΓmap, himg⟩
  have hΦ_diff : DifferentiableAt ℝ Φ (Γ s₀) :=
    (hΦ.contDiffAt (hU.mem_nhds hΓs₀)).differentiableAt (by simp)
  have hΨ_diff : DifferentiableAt ℝ Ψ 0 :=
    (hΨ.contDiffAt (hV.mem_nhds h0V)).differentiableAt (by simp)
  have hΨΦ_ev : (Ψ ∘ Φ) =ᶠ[𝓝 (Γ s₀)] id := by
    filter_upwards [hU.mem_nhds hΓs₀] with w hw using hLI hw
  have hcomp_fderiv :
      (fderiv ℝ Ψ 0).comp (fderiv ℝ Φ (Γ s₀)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have h1 := hΨΦ_ev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp (Γ s₀) (by simpa [hΦ0] using hΨ_diff) hΦ_diff, hΦ0] at h1
    exact h1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := Φ ∘ Γ
  have hγ_deriv : HasDerivAt γ (fderiv ℝ Φ (Γ s₀) (deriv Γ s₀)) s₀ :=
    hΦ_diff.hasFDerivAt.comp_hasDerivAt s₀ hΓ.hasDerivAt
  have hv_ne : fderiv ℝ Φ (Γ s₀) (deriv Γ s₀) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun L ↦ L (deriv Γ s₀)) hcomp_fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero] at this
    exact hΓ' this.symm
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let x : ℝ → ℝ := proj₀ ∘ γ
  let y : ℝ → ℝ := proj₁ ∘ γ
  have hx_deriv : HasDerivAt x ((fderiv ℝ Φ (Γ s₀) (deriv Γ s₀)) 0) s₀ :=
    proj₀.hasFDerivAt.comp_hasDerivAt s₀ hγ_deriv
  have hy_deriv : HasDerivAt y ((fderiv ℝ Φ (Γ s₀) (deriv Γ s₀)) 1) s₀ :=
    proj₁.hasFDerivAt.comp_hasDerivAt s₀ hγ_deriv
  have hx0 : x s₀ = 0 := by simp [x, proj₀, γ, hΦ0]
  have hy0 : y s₀ = 0 := by simp [y, proj₁, γ, hΦ0]
  have hrel : ∀ s ∈ I, y s ^ 2 = x s ^ 3 := fun s hs ↦ by
    have hmem : γ s ∈ {w ∈ V | w 1 ^ 2 = w 0 ^ 3} := by
      rw [← himg]; exact ⟨Γ s, ⟨s, hs, rfl⟩, rfl⟩
    exact hmem.2
  have hx_nonneg : ∀ s ∈ I, 0 ≤ x s := fun s hs ↦ by
    by_contra hlt; push Not at hlt
    have h3 : x s ^ 3 < 0 := Odd.pow_neg (by decide) hlt
    linarith [hrel s hs, sq_nonneg (y s)]
  have hmin : IsLocalMin x s₀ := by
    filter_upwards [hI.mem_nhds hs₀] with s hs using by simpa [hx0] using hx_nonneg s hs
  have hv0 : (fderiv ℝ Φ (Γ s₀) (deriv Γ s₀)) 0 = 0 := hmin.hasDerivAt_eq_zero hx_deriv
  have hslope_x : Tendsto (fun s ↦ (s - s₀)⁻¹ * x s) (𝓝[≠] s₀) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp (hv0 ▸ hx_deriv)).congr fun s ↦ by
      simp [slope_def_field, hx0, div_eq_inv_mul]
  have hslope_y :
      Tendsto (fun s ↦ (s - s₀)⁻¹ * y s) (𝓝[≠] s₀)
        (𝓝 ((fderiv ℝ Φ (Γ s₀) (deriv Γ s₀)) 1)) :=
    (hasDerivAt_iff_tendsto_slope.mp hy_deriv).congr fun s ↦ by
      simp [slope_def_field, hy0, div_eq_inv_mul]
  have hx_tendsto : Tendsto x (𝓝[≠] s₀) (𝓝 0) := by
    simpa [hx0] using hx_deriv.continuousAt.continuousWithinAt.tendsto
  have hsq_lim2 : Tendsto (fun s ↦ ((s - s₀)⁻¹ * y s) ^ 2) (𝓝[≠] s₀) (𝓝 0) := by
    have hprod : Tendsto (fun s ↦ ((s - s₀)⁻¹ * x s) ^ 2 * x s) (𝓝[≠] s₀) (𝓝 (0 ^ 2 * 0)) :=
      (hslope_x.pow 2).mul hx_tendsto
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hI.mem_nhds hs₀)] with s hs
    calc ((s - s₀)⁻¹ * x s) ^ 2 * x s = (s - s₀)⁻¹ ^ 2 * x s ^ 3 := by ring
      _ = (s - s₀)⁻¹ ^ 2 * y s ^ 2 := by rw [← hrel s hs]
      _ = ((s - s₀)⁻¹ * y s) ^ 2 := by ring
  have hv1 : (fderiv ℝ Φ (Γ s₀) (deriv Γ s₀)) 1 = 0 :=
    sq_eq_zero_iff.mp (tendsto_nhds_unique (hslope_y.pow 2) hsq_lim2)
  exact hv_ne (by ext i; fin_cases i <;> assumption)

/-- Negative witness: the regular line $t \mapsto (t, 0)$ does not have an ordinary cusp at
$t = 0$. -/
theorem not_isOrdinaryCuspAt_line :
    ¬ IsOrdinaryCuspAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) 0 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (WithLp.toLp 2 ![1, 0])
  have hfun : (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) = L := by
    ext t i; fin_cases i <;> simp [L]
  rw [hfun]
  refine not_isOrdinaryCuspAt_of_deriv_ne_zero L.differentiableAt ?_
  have hd : deriv L 0 = WithLp.toLp 2 ![1, 0] := by simp [L]
  rw [hd]
  intro h0
  have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
  norm_num at this

/-- Negative projective witness: the projective line $t \mapsto (t, 0, 1)$ does not have a
projective ordinary cusp at $t = 0$. -/
theorem not_isProjectiveOrdinaryCuspAt_line :
    ¬ IsProjectiveOrdinaryCuspAt (fun t : ℝ ↦ ![t, 0, 1]) 0 := by
  rintro ⟨u, A, hu, hA, hcusp⟩
  have hu2 : u 2 ≠ 0 := by simpa [dotProduct, Fin.sum_univ_three] using hu
  let g : ℝ → ℝ := fun t ↦ (u 0 * t + u 2)⁻¹
  let p : ℝ → Fin 3 → ℝ := fun t ↦ t • ![1, 0, 0] + ![0, 0, 1]
  let f : ℝ → Fin 3 → ℝ := fun t ↦ g t • p t
  have hp_eq : ∀ t, p t = ![t, 0, 1] := fun t ↦ by ext i; fin_cases i <;> simp [p]
  have hf_eq : (fun t ↦ (dotProduct u ![t, 0, 1])⁻¹ • ![t, 0, 1]) = f := by
    ext t i
    fin_cases i <;> simp [f, g, hp_eq, dotProduct, Fin.sum_univ_three]
  have hg_deriv : HasDerivAt g (-(u 0) / u 2 ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ u 0 * t + u 2) (u 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (u 0)).add_const (u 2)
    simpa [g] using hlin.fun_inv (by simpa using hu2)
  have hp_deriv : HasDerivAt p ![1, 0, 0] 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const (![1, 0, 0] : Fin 3 → ℝ)).add_const
      (![0, 0, 1] : Fin 3 → ℝ)
  have hf_deriv : HasDerivAt f ((-(u 0) / u 2 ^ 2) • ![0, 0, 1] + (u 2)⁻¹ • ![1, 0, 0]) 0 := by
    simpa [f, g, p] using hg_deriv.fun_smul hp_deriv
  let fstA : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp A.toLinearMap).toContinuousLinearMap
  have hγ_eq : (fun s ↦ (A ((dotProduct u ![s, 0, 1])⁻¹ • ![s, 0, 1])).1) = fstA ∘ f := by
    ext s i
    change (A ((fun t ↦ (dotProduct u ![t, 0, 1])⁻¹ • ![t, 0, 1]) s)).1 i = (A (f s)).1 i
    rw [hf_eq]
  rw [hγ_eq] at hcusp
  let v : Fin 3 → ℝ := (-(u 0) / u 2 ^ 2) • ![0, 0, 1] + (u 2)⁻¹ • ![1, 0, 0]
  have hγ_deriv : HasDerivAt (fstA ∘ f) (A v).1 0 := fstA.hasFDerivAt.comp_hasDerivAt 0 hf_deriv
  refine not_isOrdinaryCuspAt_of_deriv_ne_zero hγ_deriv.differentiableAt ?_ hcusp
  rw [hγ_deriv.deriv]
  intro hA1
  have hA2 : (A v).2 = 0 := by
    rw [hA v]
    simp [v, dotProduct, Fin.sum_univ_three]
    field_simp [hu2]; ring
  have hAv : A v = 0 := Prod.ext hA1 hA2
  have hv0 : v = 0 := A.injective (by simpa using hAv)
  have hv0_0 := congrFun hv0 0
  simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply,
    mul_zero, zero_add, mul_one] at hv0_0
  exact inv_ne_zero hu2 hv0_0

end Dynamics
