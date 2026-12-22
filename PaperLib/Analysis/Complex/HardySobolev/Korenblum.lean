/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySobolev.Algebra
public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.Complex.HardySpace.SingularInner
public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Meta.Megatheorem
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Korenblum's Closed-Ideal Classification in $\mathcal{S}^2(\mathbb{D})$ and $\mathcal{S}_0^2$

This module formalizes inner functions associated with a closed subset
$K \subseteq \partial\mathbb{D}$ (`PaperLib.Complex.IsAssociatedInner`), the Korenblum ideals
$I_{\mathcal{S}^2}(G; K)$ and $I_{\mathcal{S}_0^2}(G; K)$
(`PaperLib.Complex.HardySobolevSpace.korenblumIdeal`,
`PaperLib.Complex.HardySobolevSpace.korenblumZeroSubmodule`), unconditional proofs under standard
Lean axioms that every $I_{\mathcal{S}^2}(G; K)$ and $I_{\mathcal{S}_0^2}(G; K)$ is a closed ideal,
the boundary-uniqueness vanishing theorem when $K$ has positive arc-length measure (together with a
concrete nonzero witness when $K = \{1\}$ has arc-length measure zero), and the canonical
missing-pillar `megatheorem` for Korenblum's 1972 characterization of closed ideals of
$\mathcal{S}^2(\mathbb{D})$ together with its `@[megatheorem_corollary]` consequences for
$\mathcal{S}_0^2(\mathbb{D})$.

## Main definitions

* `PaperLib.Complex.IsAssociatedInner`: inner functions $G \in H^\infty(\mathbb{T})$ associated
  with a closed set $K \subseteq \partial\mathbb{D}$.
* `PaperLib.Complex.HardySobolevSpace.korenblumSubmodule`,
  `PaperLib.Complex.HardySobolevSpace.korenblumIdeal`,
  `PaperLib.Complex.HardySobolevSpace.korenblumZeroSubmodule`:
  Korenblum ideals in $\mathcal{S}^2(\mathbb{D})$ and $\mathcal{S}_0^2(\mathbb{D})$.

## Main results

* `PaperLib.Complex.isAssociatedInner_def`, `PaperLib.Complex.isAssociatedInner_iff`,
  `PaperLib.Complex.isAssociatedInner_one`, `PaperLib.Complex.isAssociatedInner_fourierLp_one`,
  `PaperLib.Complex.IsAssociatedInner.mono`, `PaperLib.Complex.not_isAssociatedInner_zero`:
  characterization, monotonicity, and basic positive/negative witnesses for `IsAssociatedInner`.
* `PaperLib.Complex.HardySobolevSpace.mem_korenblumSubmodule_iff`,
  `PaperLib.Complex.HardySobolevSpace.mul_mem_korenblumSubmodule`,
  `PaperLib.Complex.HardySobolevSpace.mem_korenblumIdeal_iff`,
  `PaperLib.Complex.HardySobolevSpace.isClosed_korenblumSubmodule`,
  `PaperLib.Complex.HardySobolevSpace.isClosedIdeal_korenblumSubmodule`,
  `PaperLib.Complex.HardySobolevSpace.mem_korenblumZeroSubmodule_iff`,
  `PaperLib.Complex.HardySobolevSpace.isClosedIdeal_korenblumZeroSubmodule`,
  `PaperLib.Complex.HardySobolevSpace.korenblumSubmodule_one_empty`,
  `PaperLib.Complex.HardySobolevSpace.korenblumSubmodule_eq_bot_of_measure_pos`,
  `PaperLib.Complex.HardySobolevSpace.korenblumSubmodule_one_sphere`:
  unconditional closed-ideal, whole-space, and positive-measure vanishing properties of Korenblum
  ideals.
* `PaperLib.Complex.HardySobolevSpace.korenblum_closed_ideals`:
  Korenblum's 1972 classification theorem (`megatheorem`) for closed ideals of
  $\mathcal{S}^2(\mathbb{D})$.
* `PaperLib.Complex.HardySobolevSpace.isClosedIdeal_iff_exists_korenblumSubmodule`,
  `PaperLib.Complex.HardySobolevSpace.isClosedIdeal_zeroSubspace_iff_exists_korenblumZeroSubmodule`:
  standard `@[megatheorem_corollary]` consequences.
* `PaperLib.Complex.HardySobolevSpace.korenblumZeroSubmodule_one_singleton_ne_bot`,
  `PaperLib.Complex.HardySobolevSpace.not_isClosed_span_monomial_sharpness`:
  unmarked base-case and sharpness witnesses proved under standard Lean axioms.

## References

* B. I. Korenblum, *Invariant subspaces of the shift operator in weighted Hilbert space*,
  Mat. Sb. (N.S.) **89(131)** (1972), 110–137, `doi:10.1070/sm1972v018n01abeh001617`.
* B. I. Korenblum, *Closed ideals in the ring $A^n$*, Funktsional. Anal. i Prilozhen. **6**
  (1972), no. 3, 38–52, `doi:10.1007/bf01077876`.
* R. G. Douglas, H. S. Shapiro, and A. L. Shields, *Cyclic vectors and invariant subspaces for the
  backward shift operator*, Ann. Inst. Fourier (Grenoble) **20** (1970), no. 1, 37–76,
  `doi:10.5802/aif.338`.
* H. Hedenmalm, B. Korenblum, and K. Zhu, *Theory of Bergman Spaces*, Graduate Texts in
  Mathematics **199**, Springer, 2000, `doi:10.1007/978-1-4612-0497-8`.
* K. Zhu, *Operator Theory in Function Spaces*, 2nd ed., Mathematical Surveys and Monographs
  **138**, American Mathematical Society, 2007, `doi:10.1090/surv/138`.
* J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Graduate Texts in Mathematics **236**,
  Springer, 2007, `doi:10.1007/0-387-49763-3`.
* Željko Čučković, Bhupendra Paudyal, *Invariant subspaces of the shift plus complex Volterra
  operator*, arXiv:1501.05985 (2015) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open _root_.Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace PaperLib.Complex

/-! ### Section 1: Inner Functions Associated with a Closed Subset of $\partial\mathbb{D}$ -/

section AssociatedInner

/-- An inner multiplier $G \in H^\infty(\mathbb{T})$ is *associated with* a closed subset
$K \subseteq \partial\mathbb{D}$ if:
1. every accumulation point in $\partial\mathbb{D}$ of the zero set
   $\{z \in \mathbb{D} : F_{T_G e_0}(z) = 0\}$ lies in $K$; and
2. in the canonical Blaschke--singular factorization $G = b \cdot s$, the singular inner factor $s$
   has Herglotz representation $F_{T_s e_0}(w) = u \exp(-\mu.\mathrm{herglotzTransform}(w))$ for
   a finite Borel measure $\mu$ on `Circle` singular with respect to
   `TauCeti.HardySpace.circleHaarMeasure` and supported on $K$
   ($\mu(\{z \in \mathrm{Circle} : (z : \mathbb{C}) \notin K\}) = 0$). -/
@[expose]
def IsAssociatedInner (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  TauCeti.IsInnerMultiplier G ∧
    (∀ ζ ∈ sphere (0 : ℂ) 1,
      ζ ∈ closure {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        (TauCeti.toeplitz G (TauCeti.hardyBasis 0)).diskFunction z = 0} → ζ ∈ K) ∧
    ∃ (b s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u : Circle) (μ : Measure Circle),
      TauCeti.IsBlaschkeMultiplier b ∧ TauCeti.IsSingularInnerMultiplier s ∧ G = b * s ∧
        IsFiniteMeasure μ ∧ μ ⟂ₘ TauCeti.HardySpace.circleHaarMeasure ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          (TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction w =
            (u : ℂ) * _root_.Complex.exp (-μ.herglotzTransform w)) ∧
        μ {z : Circle | (z : ℂ) ∉ K} = 0

/-- Definitional formula for `PaperLib.Complex.IsAssociatedInner`. -/
theorem isAssociatedInner_def (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsAssociatedInner K G =
      (TauCeti.IsInnerMultiplier G ∧
        (∀ ζ ∈ sphere (0 : ℂ) 1,
          ζ ∈ closure {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
            (TauCeti.toeplitz G (TauCeti.hardyBasis 0)).diskFunction z = 0} → ζ ∈ K) ∧
        ∃ (b s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u : Circle) (μ : Measure Circle),
          TauCeti.IsBlaschkeMultiplier b ∧ TauCeti.IsSingularInnerMultiplier s ∧ G = b * s ∧
            IsFiniteMeasure μ ∧ μ ⟂ₘ TauCeti.HardySpace.circleHaarMeasure ∧
            (∀ w ∈ ball (0 : ℂ) 1,
              (TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction w =
                (u : ℂ) * _root_.Complex.exp (-μ.herglotzTransform w)) ∧
            μ {z : Circle | (z : ℂ) ∉ K} = 0) :=
  rfl

/-- Definitional characterization of `PaperLib.Complex.IsAssociatedInner`. -/
@[grind =]
theorem isAssociatedInner_iff {K : Set ℂ} {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsAssociatedInner K G ↔
      TauCeti.IsInnerMultiplier G ∧
        (∀ ζ ∈ sphere (0 : ℂ) 1,
          ζ ∈ closure {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
            (TauCeti.toeplitz G (TauCeti.hardyBasis 0)).diskFunction z = 0} → ζ ∈ K) ∧
        ∃ (b s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u : Circle) (μ : Measure Circle),
          TauCeti.IsBlaschkeMultiplier b ∧ TauCeti.IsSingularInnerMultiplier s ∧ G = b * s ∧
            IsFiniteMeasure μ ∧ μ ⟂ₘ TauCeti.HardySpace.circleHaarMeasure ∧
            (∀ w ∈ ball (0 : ℂ) 1,
              (TauCeti.toeplitz s (TauCeti.hardyBasis 0)).diskFunction w =
                (u : ℂ) * _root_.Complex.exp (-μ.herglotzTransform w)) ∧
            μ {z : Circle | (z : ℂ) ∉ K} = 0 :=
  Iff.rfl

/-- The constant inner multiplier `1` is associated with every set `K ⊆ ∂𝔻` (including `∅`). -/
theorem isAssociatedInner_one (K : Set ℂ) :
    IsAssociatedInner K (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  refine ⟨TauCeti.isInnerMultiplier_one, ?_, 1, 1, 1, 0, TauCeti.isBlaschkeMultiplier_one,
    TauCeti.isSingularInnerMultiplier_one, (mul_one 1).symm, inferInstance,
    Measure.MutuallySingular.zero_left, ?_, by simp⟩
  · intro ζ _ hζ
    have hempty : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        (TauCeti.toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
          (TauCeti.hardyBasis 0)).diskFunction z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      rw [show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = algebraMap ℂ _ 1 from
        (map_one _).symm, TauCeti.toeplitz_algebraMap]
      simp
    rw [hempty, closure_empty] at hζ
    exact hζ.elim
  · intro w _
    rw [show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = algebraMap ℂ _ 1 from
      (map_one _).symm, TauCeti.toeplitz_algebraMap, Measure.herglotzTransform_def]
    simp

/-- The coordinate inner multiplier `fourierLp ∞ 1` ($z$) is associated with every set `K`
(its only zero in $\mathbb{D}$ is $0$, with no accumulation points on $\partial\mathbb{D}$). -/
theorem isAssociatedInner_fourierLp_one (K : Set ℂ) :
    IsAssociatedInner K (AddCircle.fourierLp (T := 1) ∞ 1) := by
  refine ⟨TauCeti.isInnerMultiplier_fourierLp_natCast 1, ?_, AddCircle.fourierLp (T :=
      1) ∞ 1, 1, 1, 0,
    TauCeti.isBlaschkeMultiplier_fourierLp_one, TauCeti.isSingularInnerMultiplier_one,
    (mul_one _).symm, inferInstance, Measure.MutuallySingular.zero_left, ?_, by simp⟩
  · intro ζ hζ hcl
    have hsing : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
          (TauCeti.hardyBasis 0)).diskFunction z = 0} = {0} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
        TauCeti.toeplitz_fourierLp_one_hardyBasis, TauCeti.HardySpace.diskFunction_hardyBasis,
        zero_add, pow_one]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ mem_ball_self zero_lt_one, h⟩⟩
    rw [hsing, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl
    rw [hcl, mem_sphere_zero_iff_norm, norm_zero] at hζ
    exact absurd hζ zero_ne_one
  · intro w _
    rw [show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = algebraMap ℂ _ 1 from
      (map_one _).symm, TauCeti.toeplitz_algebraMap, Measure.herglotzTransform_def]
    simp

/-- Monotonicity of `IsAssociatedInner` in the closed boundary set `K`. -/
theorem IsAssociatedInner.mono {K₁ K₂ : Set ℂ} {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : IsAssociatedInner K₁ G) (hK : K₁ ⊆ K₂) : IsAssociatedInner K₂ G := by
  rcases hG with ⟨hin, hacc, b, s, u, μ, hb, hs, hmul, hfin, hsing, hrep, hsupp⟩
  refine ⟨hin, fun ζ hζ hcl ↦ hK (hacc ζ hζ hcl), b, s, u, μ, hb, hs, hmul, hfin, hsing, hrep, ?_⟩
  refine measure_mono_null (t := {z : Circle | (z : ℂ) ∉ K₁}) ?_ hsupp
  intro z hz h1
  exact hz (hK h1)

/-- Negative witness: `0` is not associated with any set `K`. -/
theorem not_isAssociatedInner_zero (K : Set ℂ) :
    ¬ IsAssociatedInner K (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  fun h ↦ TauCeti.not_isInnerMultiplier_zero h.1

end AssociatedInner

/-! ### Section 2: Korenblum Ideals in $\mathcal{S}^2$ and $\mathcal{S}_0^2$ -/

namespace HardySobolevSpace

section KorenblumIdeals

/-- The Korenblum subspace $I_{\mathcal{S}^2}(G; K) \subseteq \mathcal{S}^2(\mathbb{D})$
consisting of all $f \in \mathcal{S}^2(\mathbb{D})$ divisible by $G$ in $H^2(\mathbb{D})$
(i.e. `f.toHardy ∈ (TauCeti.toeplitz G).range`) and vanishing continuously on $K$. -/
@[expose]
def korenblumSubmodule (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (K : Set ℂ) :
    Submodule ℂ HardySobolevSpace where
  carrier := {f : HardySobolevSpace |
    (∃ h : TauCeti.HardySpace, f.toHardy = TauCeti.toeplitz G h) ∧
      ∀ ζ ∈ K, ∀ hζ : ζ ∈ closedBall (0 : ℂ) 1,
        (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζ⟩ = 0}
  add_mem' {f g} hf hg := by
    refine ⟨?_, fun ζ hζK hζc ↦ ?_⟩
    · rcases hf.1 with ⟨h₁, hh₁⟩
      rcases hg.1 with ⟨h₂, hh₂⟩
      exact ⟨h₁ + h₂, by rw [toHardy_add, hh₁, hh₂, map_add]⟩
    · change (toDiskAlgebraAlgHom (f + g) : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
      rw [map_add]
      change (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ +
        (g.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
      rw [hf.2 ζ hζK hζc, hg.2 ζ hζK hζc, add_zero]
  zero_mem' := by
    refine ⟨⟨0, by simp⟩, fun ζ _ hζc ↦ ?_⟩
    change (toDiskAlgebraAlgHom 0 : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
    rw [map_zero]
    rfl
  smul_mem' c {f} hf := by
    refine ⟨?_, fun ζ hζK hζc ↦ ?_⟩
    · rcases hf.1 with ⟨h, hh⟩
      exact ⟨c • h, by rw [toHardy_smul, hh, map_smul]⟩
    · change (toDiskAlgebraAlgHom (c • f) : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
      rw [map_smul]
      change c * (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
      rw [hf.2 ζ hζK hζc, mul_zero]

/-- Membership characterization for `korenblumSubmodule`. -/
@[grind =]
theorem mem_korenblumSubmodule_iff {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {K : Set ℂ}
    {f : HardySobolevSpace} :
    f ∈ korenblumSubmodule G K ↔
      (∃ h : TauCeti.HardySpace, f.toHardy = TauCeti.toeplitz G h) ∧
        ∀ ζ ∈ K, ∀ hζ : ζ ∈ closedBall (0 : ℂ) 1,
          (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζ⟩ = 0 :=
  Iff.rfl

/-- For any analytic multiplier $G \in H^\infty(\mathbb{T})$, `korenblumSubmodule G K` is stable
under multiplication by all of `HardySobolevSpace`. -/
theorem mul_mem_korenblumSubmodule {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : G ∈ TauCeti.hardyMultiplierAlgebra) (K : Set ℂ)
    (a : HardySobolevSpace) {f : HardySobolevSpace} (hf : f ∈ korenblumSubmodule G K) :
    a * f ∈ korenblumSubmodule G K := by
  refine ⟨?_, fun ζ hζK hζc ↦ ?_⟩
  · rcases hf.1 with ⟨h, hh⟩
    refine ⟨TauCeti.toeplitz (toHardyMultiplier a) h, ?_⟩
    rw [toHardy_mul, hh]
    have h1 := TauCeti.toeplitz_comp_of_analytic (toHardyMultiplier a) G
      ((TauCeti.mem_hardyMultiplierAlgebra_iff G).mp hG)
    have h2 := TauCeti.toeplitz_comp_of_analytic G (toHardyMultiplier a)
      ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp (toHardyMultiplier_mem a))
    have h3 : TauCeti.toeplitz (toHardyMultiplier a) ∘L TauCeti.toeplitz G =
        TauCeti.toeplitz G ∘L TauCeti.toeplitz (toHardyMultiplier a) := by
      rw [h1, mul_comm, ← h2]
    exact congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T h) h3
  · change (toDiskAlgebraAlgHom (a * f) : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
    rw [map_mul]
    change (a.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ *
      (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζc⟩ = 0
    rw [hf.2 ζ hζK hζc, mul_zero]

/-- `korenblumSubmodule G K` packaged as an `Ideal HardySobolevSpace` whenever
$G \in H^\infty(\mathbb{T})$. -/
@[expose]
def korenblumIdeal {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : G ∈ TauCeti.hardyMultiplierAlgebra) (K : Set ℂ) : Ideal HardySobolevSpace where
  carrier := (korenblumSubmodule G K : Set HardySobolevSpace)
  add_mem' := (korenblumSubmodule G K).add_mem'
  zero_mem' := (korenblumSubmodule G K).zero_mem'
  smul_mem' a _ hf := mul_mem_korenblumSubmodule hG K a hf

/-- Membership characterization for `korenblumIdeal`. -/
@[simp, grind =]
theorem mem_korenblumIdeal_iff {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : G ∈ TauCeti.hardyMultiplierAlgebra) (K : Set ℂ) {f : HardySobolevSpace} :
    f ∈ korenblumIdeal hG K ↔ f ∈ korenblumSubmodule G K :=
  Iff.rfl

/-- For every inner multiplier $G$ and every set $K \subseteq \partial\mathbb{D}$,
`korenblumSubmodule G K` is topologically closed in `HardySobolevSpace`. -/
theorem isClosed_korenblumSubmodule {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : TauCeti.IsInnerMultiplier G) (K : Set ℂ) :
    IsClosed (korenblumSubmodule G K : Set HardySobolevSpace) := by
  have h1 : IsClosed {f : HardySobolevSpace |
      ∃ h : TauCeti.HardySpace, f.toHardy = TauCeti.toeplitz G h} := by
    have heq : {f : HardySobolevSpace |
        ∃ h : TauCeti.HardySpace, f.toHardy = TauCeti.toeplitz G h} =
        toHardyCLM ⁻¹' ((TauCeti.toeplitz G).range : Set TauCeti.HardySpace) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        LinearMap.mem_range, toHardyCLM_apply]
      exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩⟩
    rw [heq]
    exact (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hG).preimage toHardyCLM.continuous
  have h2 : IsClosed {f : HardySobolevSpace |
      ∀ ζ ∈ K, ∀ hζ : ζ ∈ closedBall (0 : ℂ) 1,
        (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζ⟩ = 0} := by
    have heq : {f : HardySobolevSpace |
        ∀ ζ ∈ K, ∀ hζ : ζ ∈ closedBall (0 : ℂ) 1,
          (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζ⟩ = 0} =
        ⋂ ζ ∈ K, ⋂ (hζ : ζ ∈ closedBall (0 : ℂ) 1),
          {f : HardySobolevSpace |
            (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζ⟩ = 0} := by
      ext f; simp
    rw [heq]
    refine isClosed_biInter fun ζ _ ↦ isClosed_iInter fun hζ ↦ ?_
    let ev : DiskAlgebra →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun g ↦ (g : C(closedBall (0 : ℂ) 1, ℂ)) ⟨ζ, hζ⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun g ↦ by rw [one_mul]; exact norm_diskAlgebra_apply_le g _
    exact isClosed_eq (ev.continuous.comp toDiskAlgebraCLM.continuous) continuous_const
  exact h1.inter h2

/-- Every Korenblum subspace `korenblumSubmodule G K` for an inner multiplier $G$ is a closed ideal
of `HardySobolevSpace`. -/
theorem isClosedIdeal_korenblumSubmodule {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : TauCeti.IsInnerMultiplier G) (K : Set ℂ) :
    NonUnitalAlgebra.IsClosedIdeal ℂ (korenblumSubmodule G K) :=
  (NonUnitalAlgebra.isClosedIdeal_iff_left ℂ).mpr
    ⟨isClosed_korenblumSubmodule hG K, fun a _ hf ↦
      mul_mem_korenblumSubmodule hG.mem_hardyMultiplierAlgebra K a hf⟩

/-- The Korenblum ideal $I_{\mathcal{S}_0^2}(G; K) = I_{\mathcal{S}^2}(G; K) \cap
\mathcal{S}_0^2(\mathbb{D})$ viewed as a submodule of `zeroSubspace`. -/
@[expose]
def korenblumZeroSubmodule (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (K : Set ℂ) :
    Submodule ℂ zeroSubspace :=
  (korenblumSubmodule G K).comap zeroSubspace.subtype

/-- Membership characterization for `korenblumZeroSubmodule`. -/
@[simp, grind =]
theorem mem_korenblumZeroSubmodule_iff {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {K : Set ℂ}
    {f : zeroSubspace} :
    f ∈ korenblumZeroSubmodule G K ↔ (f : HardySobolevSpace) ∈ korenblumSubmodule G K :=
  Iff.rfl

/-- Every Korenblum zero-subspace `korenblumZeroSubmodule G K` for an inner multiplier $G$ is a
closed ideal of the non-unital Banach algebra `zeroSubspace` ($\mathcal{S}_0^2(\mathbb{D})$). -/
theorem isClosedIdeal_korenblumZeroSubmodule {G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hG : TauCeti.IsInnerMultiplier G) (K : Set ℂ) :
    NonUnitalAlgebra.IsClosedIdeal ℂ (korenblumZeroSubmodule G K) :=
  (NonUnitalAlgebra.isClosedIdeal_iff_left ℂ).mpr
    ⟨(isClosed_korenblumSubmodule hG K).preimage continuous_subtypeVal,
      fun a _ hf ↦ mul_mem_korenblumSubmodule hG.mem_hardyMultiplierAlgebra K a.val hf⟩

/-- The whole space $\mathcal{S}^2(\mathbb{D})$ is realized as $I_{\mathcal{S}^2}(1; \emptyset)$. -/
theorem korenblumSubmodule_one_empty :
    korenblumSubmodule (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ∅ = ⊤ := by
  refine top_unique fun f _ ↦ ?_
  refine ⟨⟨f.toHardy, ?_⟩, fun _ h ↦ h.elim⟩
  rw [show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = algebraMap ℂ _ 1 from
    (map_one _).symm, TauCeti.toeplitz_algebraMap]
  simp

/-- **Positive arc-length measure vanishing theorem** (F. and M. Riesz boundary uniqueness):
if $K \subseteq \partial\mathbb{D}$ has positive normalized arc-length measure
`Complex.unitCircleMeasure K ≠ 0`, then $I_{\mathcal{S}^2}(G; K) = \{0\}$ for every $G$. -/
theorem korenblumSubmodule_eq_bot_of_measure_pos
    (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_pos : unitCircleMeasure K ≠ 0) :
    korenblumSubmodule G K = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  have hf_nz : f.toHardy ≠ 0 := fun h0 ↦ hne (ext h0)
  have hae_nz := TauCeti.HardySpace.ae_ne_zero hf_nz
  have hL2_eq_ae : ((f.toHardy : TauCeti.HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ))
        ⟨(AddCircle.toCircle t : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩ := by
    have h1 : f.toHardy = TauCeti.toeplitz (toHardyMultiplier f) (TauCeti.hardyBasis 0) :=
      (toeplitz_toHardyMultiplier_zero f).symm
    have h2 : ((TauCeti.toeplitz (toHardyMultiplier f) (TauCeti.hardyBasis 0) :
        TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
        Lp.multiplicationOperator (toHardyMultiplier f) (TauCeti.hardyBasis 0) :=
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (toHardyMultiplier_mem f) _
    rw [h1, h2]
    filter_upwards [Lp.multiplicationOperator_ae (toHardyMultiplier f)
        ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      AddCircle.coeFn_fourierLp (T := 1) 2 0,
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
        (boundaryContinuousMap f)] with t hmul h0 hcont
    rw [hmul, TauCeti.coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
        AddCircle.fourier_zero,
      smul_eq_mul, mul_one]
    exact hcont
  have hpre_zero : (AddCircle.haarAddCircle (T := 1))
      ((fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' K) = 0 := by
    refine measure_mono_null (t := {t : UnitAddCircle |
      ((f.toHardy : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = 0 ∨
      ((f.toHardy : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t ≠
        (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ))
          ⟨(AddCircle.toCircle t : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩})
      ?_ ?_
    · intro t ht
      by_cases heq : ((f.toHardy : TauCeti.HardySpace) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ))
            ⟨(AddCircle.toCircle t : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
      · left
        rw [heq]
        exact hf.2 (AddCircle.toCircle t : ℂ) ht
          (by rw [mem_closedBall_zero_iff, Circle.norm_coe])
      · exact Or.inr heq
    · have hnull1 : (AddCircle.haarAddCircle (T := 1)) {t : UnitAddCircle |
          ((f.toHardy : TauCeti.HardySpace) :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = 0} = 0 := by
        simpa [ae_iff] using hae_nz
      have hnull2 : (AddCircle.haarAddCircle (T := 1)) {t : UnitAddCircle |
          ((f.toHardy : TauCeti.HardySpace) :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t ≠
            (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ))
              ⟨(AddCircle.toCircle t : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩} =
          0 := by
        exact ae_iff.mp hL2_eq_ae
      exact measure_union_null hnull1 hnull2
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := 1) := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hK_zero : unitCircleMeasure K = 0 := by
    rw [← map_toCircle_volume_eq_unitCircleMeasure]
    have hmeas : Measurable (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
    by_cases hKm : MeasurableSet K
    · rw [Measure.map_apply hmeas hKm, hvol_eq]; exact hpre_zero
    · have hsub_null :
          Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
            (volume : Measure UnitAddCircle) K ≤
          (volume : Measure UnitAddCircle)
            ((fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' K) := by
        have hcomp : ∀ s, MeasurableSet s → K ⊆ s →
            Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
              (volume : Measure UnitAddCircle) K ≤
            (volume : Measure UnitAddCircle)
              ((fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' s) := by
          intro s hs hKs
          exact (measure_mono hKs).trans_eq (Measure.map_apply hmeas hs)
        have hpre_m : MeasurableSet
            (toMeasurable (AddCircle.haarAddCircle (T := 1))
              ((fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' K)) :=
          measurableSet_toMeasurable _ _
        let N : Set UnitAddCircle :=
          toMeasurable (AddCircle.haarAddCircle (T := 1))
            ((fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' K)
        have hN_zero : (AddCircle.haarAddCircle (T := 1)) N = 0 := by
          rw [measure_toMeasurable]; exact hpre_zero
        let S : Set ℂ := (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) '' N
        have hhe : MeasurableEmbedding (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) := by
          have heq : (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) =
              (fun z : Circle ↦ (z : ℂ)) ∘
                AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) := by
            funext t; simp [AddCircle.homeomorphCircle_apply]
          rw [heq]
          have hc : IsClosed (Submonoid.unitSphere ℂ : Set ℂ) := by
            simpa [Submonoid.unitSphere] using isClosed_sphere (x := (0 : ℂ)) (ε := 1)
          exact hc.isClosedEmbedding_subtypeVal.measurableEmbedding.comp
            (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).measurableEmbedding
        have hS_meas : MeasurableSet S := hhe.measurableSet_image.mpr hpre_m
        have hK_sub_S : K ⊆ S := by
          intro z hzK
          have hz_sph : z ∈ sphere (0 : ℂ) 1 := hK_sub hzK
          let c : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz_sph⟩
          let t : UnitAddCircle :=
            (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm c
          have ht_eq : (AddCircle.toCircle t : ℂ) = z := by
            rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0) t]
            exact congrArg (fun u : Circle ↦ (u : ℂ))
              ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).apply_symm_apply c)
          refine ⟨t, subset_toMeasurable _ _ ?_, ht_eq⟩
          change (AddCircle.toCircle t : ℂ) ∈ K
          rwa [ht_eq]
        have hpre_S : (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' S = N :=
          Set.preimage_image_eq N hhe.injective
        exact (hcomp S hS_meas hK_sub_S).trans_eq (by rw [hpre_S, hvol_eq, hN_zero, ← hpre_zero,
          ← hvol_eq])
      have hle0 : Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
          (volume : Measure UnitAddCircle) K ≤ 0 :=
        hsub_null.trans_eq (by rw [hvol_eq, hpre_zero])
      exact le_antisymm hle0 bot_le
  exact hK_pos hK_zero

/-- The zero ideal $\{0\}$ is realized as $I_{\mathcal{S}^2}(1; \partial\mathbb{D})$. -/
theorem korenblumSubmodule_one_sphere :
    korenblumSubmodule (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (sphere (0 : ℂ) 1) = ⊥ :=
  korenblumSubmodule_eq_bot_of_measure_pos 1 Set.Subset.rfl <| by
    have hprob := isProbabilityMeasure_unitCircleMeasure
    have hfull : unitCircleMeasure (sphere (0 : ℂ) 1) = 1 := by
      have hcompl : unitCircleMeasure (sphere (0 : ℂ) 1)ᶜ = 0 := by
        rw [← unitCircleSet_def]
        exact ae_iff.mp ae_mem_unitCircleSet
      have hunion := measure_add_measure_compl (μ := unitCircleMeasure)
        (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).measurableSet
      rw [hcompl, add_zero, measure_univ] at hunion
      exact hunion
    rw [hfull]
    exact one_ne_zero

end KorenblumIdeals

/-! ### Section 3: Korenblum's Closed-Ideal Classification Megatheorem & Corollaries -/

section KorenblumMegatheorem

/-- **Korenblum's Closed-Ideal Classification Theorem** (B. I. Korenblum, *Invariant subspaces of
the shift operator in weighted Hilbert space*, *Mat. Sb. (N.S.)* **89(131)** (1972), 110–137,
Theorem 1, `doi:10.1070/sm1972v018n01abeh001617`): every closed ideal $J$ of the Hardy–Sobolev
Banach algebra $\mathcal{S}^2(\mathbb{D})$ (`PaperLib.Complex.HardySobolevSpace`) is of the form
$J = I_{\mathcal{S}^2}(G; K)$ for some closed subset $K \subseteq \partial\mathbb{D}$ and some
inner function $G \in H^\infty(\mathbb{T})$ associated with $K$. -/
megatheorem korenblum_closed_ideals (J : Submodule ℂ HardySobolevSpace)
    (hJ : NonUnitalAlgebra.IsClosedIdeal ℂ J) :
    ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsAssociatedInner K G ∧
        J = korenblumSubmodule G K

/-- Full equivalence form of Korenblum's theorem: a subspace $J$ of $\mathcal{S}^2(\mathbb{D})$
is a closed ideal if and only if $J = I_{\mathcal{S}^2}(G; K)$ for some closed
$K \subseteq \partial\mathbb{D}$ and inner function $G$ associated with $K$. -/
@[megatheorem_corollary]
theorem isClosedIdeal_iff_exists_korenblumSubmodule (J : Submodule ℂ HardySobolevSpace) :
    NonUnitalAlgebra.IsClosedIdeal ℂ J ↔
      ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsAssociatedInner K G ∧
          J = korenblumSubmodule G K :=
  ⟨korenblum_closed_ideals J, by
    rintro ⟨K, G, _, _, hG, rfl⟩
    exact isClosedIdeal_korenblumSubmodule hG.1 K⟩

/-- Classification of closed ideals of $\mathcal{S}_0^2(\mathbb{D})$: a subspace $J$ of
`zeroSubspace` is a closed ideal of $\mathcal{S}_0^2(\mathbb{D})$ if and only if
$J = I_{\mathcal{S}_0^2}(G; K)$ for some closed $K \subseteq \partial\mathbb{D}$ and inner
function $G$ associated with $K$. -/
@[megatheorem_corollary]
theorem isClosedIdeal_zeroSubspace_iff_exists_korenblumZeroSubmodule
    (J : Submodule ℂ zeroSubspace) :
    NonUnitalAlgebra.IsClosedIdeal ℂ J ↔
      ∃ (K : Set ℂ) (G : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsClosed K ∧ K ⊆ sphere (0 : ℂ) 1 ∧ IsAssociatedInner K G ∧
          J = korenblumZeroSubmodule G K := by
  constructor
  · intro hJ
    let J' : Submodule ℂ HardySobolevSpace := J.map zeroSubspace.subtype
    have hJ'_closed : IsClosed (J' : Set HardySobolevSpace) := by
      have h := (AlgHom.isClosed_ker_ideal_iff evalZeroAlgHom continuous_evalZeroAlgHom J).mp hJ.1
      have hset : (J' : Set HardySobolevSpace) =
          ((↑) : zeroSubspace → HardySobolevSpace) '' (J : Set zeroSubspace) := rfl
      rw [hset]
      exact h
    have hJ'_mul : ∀ a : HardySobolevSpace, ∀ x ∈ J', a * x ∈ J' := by
      have hsub := (AlgHom.submodule_ker_ideal_iff evalZeroAlgHom J).mp
        fun h j hj ↦ (hJ.2 h j hj).1
      rcases hsub with ⟨I, _, hI_eq⟩
      intro a x hx
      have hxI : x ∈ I := by
        rw [← SetLike.mem_coe, hI_eq]
        exact hx
      have haxI : a * x ∈ I := I.mul_mem_left a hxI
      rw [← SetLike.mem_coe, hI_eq] at haxI
      exact haxI
    obtain ⟨K, G, hKcl, hKsub, hG, hJ'_eq⟩ :=
      korenblum_closed_ideals J' ((NonUnitalAlgebra.isClosedIdeal_iff_left ℂ).mpr
        ⟨hJ'_closed, hJ'_mul⟩)
    refine ⟨K, G, hKcl, hKsub, hG, ?_⟩
    ext f
    rw [mem_korenblumZeroSubmodule_iff, ← hJ'_eq]
    simp only [J', Submodule.mem_map, Submodule.coe_subtype]
    exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, hg, hgf⟩ ↦ Subtype.ext hgf ▸ hg⟩
  · rintro ⟨K, G, _, _, hG, rfl⟩
    exact isClosedIdeal_korenblumZeroSubmodule hG.1 K

end KorenblumMegatheorem

/-! ### Section 4: Unmarked Base-Case and Sharpness Witnesses (under standard Lean axioms) -/

section StandardAxiomsWitnesses

/-- **Unmarked base-case witness (nonzero Korenblum ideal on a null singleton)**: for
$K = \{1\} \subseteq \partial\mathbb{D}$ (which is closed and has normalized arc-length measure
zero) and $G = 1$ (associated with $K$), the nonzero function
$f(z) = z(1 - z) = z - z^2 \in \mathcal{S}_0^2(\mathbb{D})$ belongs to
$I_{\mathcal{S}_0^2}(1; \{1\})$. Hence $I_{\mathcal{S}_0^2}(1; \{1\}) \ne \{0\}$. -/
theorem korenblumZeroSubmodule_one_singleton_ne_bot :
    IsClosed ({(1 : ℂ)} : Set ℂ) ∧
      ({(1 : ℂ)} : Set ℂ) ⊆ sphere (0 : ℂ) 1 ∧
      unitCircleMeasure ({(1 : ℂ)} : Set ℂ) = 0 ∧
      IsAssociatedInner ({(1 : ℂ)} : Set ℂ) (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ∧
      korenblumZeroSubmodule (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {(1 : ℂ)} ≠ ⊥ := by
  refine ⟨isClosed_singleton, by simp, ?_, isAssociatedInner_one _, ?_⟩
  · rw [← map_toCircle_volume_eq_unitCircleMeasure]
    have hmeas : Measurable (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
    rw [Measure.map_apply hmeas (measurableSet_singleton (1 : ℂ))]
    have hpre : (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' {(1 : ℂ)} = {0} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro ht
        have hc : AddCircle.toCircle t = 1 := Circle.ext ht
        have h1 : (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) t =
            (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) 0 := by
          simp [AddCircle.homeomorphCircle_apply, hc]
        exact (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).injective h1
      · rintro rfl
        simp
    rw [hpre, ← AddCircle.volume_preimage_coe_eq_zero_iff]
    have hrange : (((↑) : ℝ → UnitAddCircle) ⁻¹' {0}) = Set.range (fun n : ℤ ↦ (n : ℝ)) := by
      ext x; simp [AddSubgroup.mem_zmultiples_iff]
    rw [hrange]
    exact (Set.countable_range _).measure_zero volume
  · intro hbot
    let f : HardySobolevSpace := monomial 1 - monomial 2
    have hf0 : f ∈ zeroSubspace := by
      rw [mem_zeroSubspace_iff, toHardy_sub,
        TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
        toHardy_monomial, toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis,
        TauCeti.HardySpace.diskFunction_hardyBasis]
      norm_num
    have hf_mem : (⟨f, hf0⟩ : zeroSubspace) ∈
        korenblumZeroSubmodule (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {(1 : ℂ)} := by
      rw [mem_korenblumZeroSubmodule_iff, mem_korenblumSubmodule_iff]
      refine ⟨⟨f.toHardy, ?_⟩, fun ζ hζ hζc ↦ ?_⟩
      · rw [show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = algebraMap ℂ _ 1 from
          (map_one _).symm, TauCeti.toeplitz_algebraMap]
        simp
      · rw [Set.mem_singleton_iff] at hζ
        subst hζ
        have hmono : ∀ n : ℕ, (monomial n).toDiskAlgebra = diskCoord ^ n := fun n ↦
          eq_of_eqOn_ball_diskAlgebra fun z ↦ by
            rw [toDiskAlgebra_apply_of_mem_ball _ z.property, toHardy_monomial,
              TauCeti.HardySpace.diskFunction_hardyBasis]
            have hpow : ∀ k : ℕ, (diskCoord ^ k : DiskAlgebra).val
                ⟨z.val, ball_subset_closedBall z.property⟩ = z.val ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ j ih =>
                rw [pow_succ]
                change (diskCoord ^ j : DiskAlgebra).val ⟨z.val, ball_subset_closedBall
                    z.property⟩ *
                  diskCoord.val ⟨z.val, ball_subset_closedBall z.property⟩ = z.val ^ (j + 1)
                rw [ih, coe_diskCoord_apply, pow_succ]
            exact (hpow n).symm
        change (toDiskAlgebraAlgHom (monomial 1 - monomial 2) :
          C(closedBall (0 : ℂ) 1, ℂ)) ⟨1, hζc⟩ = 0
        rw [map_sub]
        change ((monomial 1).toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨1, hζc⟩ -
          ((monomial 2).toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨1, hζc⟩ = 0
        rw [hmono 1, hmono 2]
        have h1 : (diskCoord ^ 1 : DiskAlgebra).val ⟨1, hζc⟩ = 1 := by
          rw [pow_one, coe_diskCoord_apply]
        have h2 : (diskCoord ^ 2 : DiskAlgebra).val ⟨1, hζc⟩ = 1 := by
          rw [pow_two]
          change diskCoord.val ⟨1, hζc⟩ * diskCoord.val ⟨1, hζc⟩ = 1
          rw [coe_diskCoord_apply, mul_one]
        rw [h1, h2, sub_self]
    rw [hbot, Submodule.mem_bot] at hf_mem
    have hcoeff := congrArg (fun g : zeroSubspace ↦ TauCeti.hardyBasis.repr g.val.toHardy 1) hf_mem
    simp only [ZeroMemClass.coe_zero, toHardy_zero, map_zero] at hcoeff
    change TauCeti.hardyBasis.repr (TauCeti.hardyBasis 1 - TauCeti.hardyBasis 2) 1 = 0 at hcoeff
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, HilbertBasis.repr_self, HilbertBasis.repr_self,
      lp.single_apply, lp.single_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : ℕ) ≠ 2), sub_zero] at hcoeff
    exact one_ne_zero hcoeff

/-- **Sharpness witness (under standard Lean axioms)**: the closure hypothesis in
`korenblum_closed_ideals` is essential—the dense polynomial subspace
`Submodule.span ℂ (Set.range monomial)` is a proper non-closed ideal of the polynomial subring
that is NOT equal to any closed Korenblum ideal `korenblumSubmodule G K` (in fact, it is not even
closed in `HardySobolevSpace`, since $\sum_{n=0}^\infty 2^{-n} z^n \notin
\mathrm{span}\{z^n : n \in \mathbb{N}\}$). -/
theorem not_isClosed_span_monomial_sharpness :
    ¬ IsClosed (Submodule.span ℂ (Set.range monomial) : Set HardySobolevSpace) := by
  intro hcl
  have htop : Submodule.span ℂ (Set.range monomial) = ⊤ := by
    have heq : (Submodule.span ℂ (Set.range monomial)).topologicalClosure =
        Submodule.span ℂ (Set.range monomial) := by
      ext x
      change x ∈ closure (Submodule.span ℂ (Set.range monomial) : Set HardySobolevSpace) ↔ _
      rw [hcl.closure_eq]
      rfl
    rw [← heq]
    exact dense_span_monomial
  let c : ℕ → ℂ := fun n ↦ ((2 : ℂ)⁻¹) ^ n
  have hc_mem : Memℓp c 2 := by
    refine memℓp_gen ?_
    have hgeom : Summable fun n : ℕ ↦ ((1 / 4 : ℝ)) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hgeom.congr fun n ↦ by
      dsimp only [c]
      rw [norm_pow, norm_inv, _root_.Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
      norm_num
  let g : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_mem⟩
  let f : HardySobolevSpace := ofZeroDeriv 0 g
  have hf_mem : f ∈ Submodule.span ℂ (Set.range monomial) := by rw [htop]; trivial
  have hfin : ∃ N : ℕ, ∀ n ≥ N, TauCeti.hardyBasis.repr f.toHardy n = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf_mem
    · rintro _ ⟨k, rfl⟩
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      rw [toHardy_monomial, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_eq_of_ne (by omega)]
    · exact ⟨0, fun n _ ↦ by simp⟩
    · rintro u v _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [toHardy_add, map_add, FunLike.coe_add, Pi.add_apply,
        hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn), add_zero]
    · rintro a u _ ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [toHardy_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, hN n hn, smul_zero]
  obtain ⟨N, hN⟩ := hfin
  have h0 := hN (N + 1) (Nat.le_succ N)
  dsimp only [f] at h0
  rw [ofZeroDeriv_toHardy, zero_smul, zero_add,
    PaperLib.HardySpace.hardyBasis_repr_volterraOp_succ] at h0
  have hgN : TauCeti.hardyBasis.repr g N = c N := by
    dsimp only [g]
    rw [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  rw [hgN] at h0
  have hne1 : c N ≠ 0 := pow_ne_zero N (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
  have hne2 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  exact div_ne_zero hne1 hne2 h0

end StandardAxiomsWitnesses

end HardySobolevSpace

end PaperLib.Complex
