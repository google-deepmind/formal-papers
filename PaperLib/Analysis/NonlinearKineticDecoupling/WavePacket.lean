module

public import PaperLib.Analysis.NonlinearKineticDecoupling.VlasovGevrey
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Wave-Packet, Torus-Tiling, and Cap-Tube Infrastructure for Decoupling

Under standard Lean axioms, harmonic-analytic, measure-theoretic, and geometric infrastructure for
Bourgain–Demeter
$\ell^2$ decoupling on truncated elliptic paraboloids and compact moment curves
`EuclideanSpace.momentCurve`: coordinate splitting, paraboloid caps and Frenet tubes, extension
operators, smooth radial bumps, dilated Schwartz wave packets, frequency envelopes, injective
partition extension, box-to-torus pushforward identities, cap/Frenet ball containment, torus shear
bounds, character orthogonality moments, and Galilean wave-packet bounds.

## Main declarations

- Geometry & operators: `euclidInit`, `euclidLast`, `euclidSnoc`, `unitFreqCube`,
  `truncatedParaboloid`, `paraboloidExtensionOp`, `paraboloidFreqCube`, `paraboloidCapPartition`,
  `paraboloidCapNbhd`, `paraboloidNbhd`, `momentInterval`, `momentIntervalPartition`,
  `momentCurveFrenetTube`, `momentCurveExtensionOp`.
- Wave packets & envelopes: `bourgainDemeterRadialBump`, `bourgainDemeterWavePacket`,
  `BourgainDemeterIsFreqEnvelope`, `bourgainDemeterExistsFreqEnvelope`.
- Partition & torus pushforward: `bourgainDemeterPartitionExtend`, `bourgainDemeterEuclidSnocLIE`,
  `bourgainDemeterMeasurePreserving_euclidSnoc`, `bourgainDemeterIntegral_euclidBox_toUnitAddTorus`.
- Cap & Frenet geometry: `bourgainDemeterBall_subset_paraboloidCapNbhd`,
  `bourgainDemeterIteratedDeriv_momentCurve`, `bourgainDemeterMomentCurve_taylor`,
  `bourgainDemeterFrenetSolve`, `bourgainDemeterBall_subset_momentCurveFrenetTube`.
- Torus shear & orthogonality: `bourgainDemeterLintegral_Icc_unitAddCircle_mul`,
  `bourgainDemeterLintegral_euclidBox_toUnitAddTorus`, `bourgainDemeterLintegral_shear_box_le`,
  `bourgainDemeterIntegral_norm_pow_two_mul_mFourier_sum`,
  `bourgainDemeterLintegral_box_prod_Icc_unitAddCircle`,
  `bourgainDemeterBoxIntegral_le_eLpNorm_pow`, `bourgainDemeterShearWavePacket_norm_ge`
  (all in namespace `MeasureTheory`).
-/

@[expose] public section

namespace MeasureTheory

section ParaboloidMomentAndTorusDefs

open Complex Real
open scoped RealInnerProductSpace

/-- First $d - 1$ spatial-frequency coordinates of $x \in \mathbb{R}^d$, in $\mathbb{R}^{d-1}$. -/
noncomputable def euclidInit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.val, by omega⟩

lemma euclidInit_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclidInit x = WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.val, by omega⟩ := rfl

@[simp, grind =] lemma euclidInit_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) :
    euclidInit x i = x ⟨i.val, by omega⟩ := rfl

/-- Last coordinate $x_d \in \mathbb{R}$ of $x \in \mathbb{R}^d$ ($0$ when $d = 0$). -/
noncomputable def euclidLast {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 0 < d then x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ else 0

lemma euclidLast_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclidLast x = if hd : 0 < d then x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ else 0 := rfl

@[simp, grind =] lemma euclidLast_zero (x : EuclideanSpace ℝ (Fin 0)) : euclidLast x = 0 := by
  simp [euclidLast]

lemma euclidLast_of_pos {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLast x = x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by simp [euclidLast, hd]

/-- Concatenation $(x', x_d) \in \mathbb{R}^d$ of $x' \in \mathbb{R}^{d-1}$ with $x_d$. -/
noncomputable def euclidSnoc {d : ℕ} (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if hi : i.val < d - 1 then x' ⟨i.val, hi⟩ else xd

lemma euclidSnoc_def {d : ℕ} (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) :
    euclidSnoc x' xd = WithLp.toLp 2 fun i : Fin d ↦
      if hi : i.val < d - 1 then x' ⟨i.val, hi⟩ else xd := rfl

lemma euclidSnoc_apply {d : ℕ} (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) (i : Fin d) :
    euclidSnoc x' xd i = if hi : i.val < d - 1 then x' ⟨i.val, hi⟩ else xd := rfl

@[simp, grind =] lemma euclidInit_euclidSnoc {d : ℕ} (x' : EuclideanSpace ℝ (Fin (d - 1)))
    (xd : ℝ) : euclidInit (euclidSnoc x' xd) = x' := by ext i; simp [euclidInit, euclidSnoc]

@[simp, grind =] lemma euclidLast_euclidSnoc {d : ℕ} (hd : 0 < d)
    (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) :
    euclidLast (euclidSnoc x' xd) = xd := by simp [euclidLast, hd, euclidSnoc]

/-- Closed unit frequency hypercube $[-1, 1]^m \subset \mathbb{R}^m$. -/
def unitFreqCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {ξ : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ i ∈ Set.Icc (-1 : ℝ) 1}

lemma unitFreqCube_def (m : ℕ) :
    unitFreqCube m = {ξ : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ i ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =] lemma mem_unitFreqCube_iff {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} :
    ξ ∈ unitFreqCube m ↔ ∀ i : Fin m, ξ i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Truncated elliptic paraboloid
$\mathbb{P}^{d-1} = \{(\xi, \lVert \xi \rVert^2) \in \mathbb{R}^d : \xi \in [-1, 1]^{d-1}\}$. -/
def truncatedParaboloid (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ζ | euclidInit ζ ∈ unitFreqCube (d - 1) ∧ euclidLast ζ = ‖euclidInit ζ‖ ^ 2}

lemma truncatedParaboloid_def (d : ℕ) : truncatedParaboloid d =
    {ζ | euclidInit ζ ∈ unitFreqCube (d - 1) ∧ euclidLast ζ = ‖euclidInit ζ‖ ^ 2} := rfl

@[simp, grind =] lemma mem_truncatedParaboloid_iff {d : ℕ} {ζ : EuclideanSpace ℝ (Fin d)} :
    ζ ∈ truncatedParaboloid d ↔
      euclidInit ζ ∈ unitFreqCube (d - 1) ∧ euclidLast ζ = ‖euclidInit ζ‖ ^ 2 := Iff.rfl

/-- Fourier extension operator $E_{\mathbb{P}^{d-1}} g(x', x_d) = \int_{[-1, 1]^{d-1}} g(\xi)
e^{2\pi i (\langle x', \xi \rangle + x_d \lVert \xi \rVert^2)} \, d\xi$. -/
noncomputable def paraboloidExtensionOp {d : ℕ} (g : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
    (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) : ℂ :=
  ∫ ξ in unitFreqCube (d - 1),
    g ξ * Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ x' ξ + xd * ‖ξ‖ ^ 2 : ℝ) : ℂ))

@[simp, grind =] lemma paraboloidExtensionOp_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
    (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) :
    paraboloidExtensionOp g x' xd = ∫ ξ in unitFreqCube (d - 1),
      g ξ * Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ x' ξ + xd * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := rfl

/-- Axis-parallel closed frequency cube in $\mathbb{R}^{d-1}$ of side length $\delta^{1/2}$
indexed by $m \in \{0, \dots, 2 M - 1\}^{d-1}$ for $M = \lfloor \delta^{-1/2} \rfloor$. -/
noncomputable def paraboloidFreqCube (d : ℕ) (δ : ℝ)
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  let M : ℝ := (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)
  {ξ | ∀ i, ξ i ∈ Set.Icc (((m i : ℝ) - M) * δ ^ (1 / 2 : ℝ))
    (((m i : ℝ) + 1 - M) * δ ^ (1 / 2 : ℝ))}

lemma paraboloidFreqCube_def (d : ℕ) (δ : ℝ)
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) :
    paraboloidFreqCube d δ m = let M : ℝ := (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)
      {ξ | ∀ i, ξ i ∈ Set.Icc (((m i : ℝ) - M) * δ ^ (1 / 2 : ℝ))
        (((m i : ℝ) + 1 - M) * δ ^ (1 / 2 : ℝ))} := rfl

@[simp, grind =] lemma mem_paraboloidFreqCube_iff {d : ℕ} {δ : ℝ}
    {m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))}
    {ξ : EuclideanSpace ℝ (Fin (d - 1))} :
    ξ ∈ paraboloidFreqCube d δ m ↔ ∀ i : Fin (d - 1),
      ξ i ∈ Set.Icc (((m i : ℝ) - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ))
        (((m i : ℝ) + 1 - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ)) := Iff.rfl

/-- Canonical finite collection $\Theta_\delta$ of $(2 M)^{d-1}$ cubes of side length
$\delta^{1/2}$ covering $[-1, 1]^{d-1}$ for $M = \lfloor \delta^{-1/2} \rfloor$. -/
noncomputable def paraboloidCapPartition (d : ℕ) (δ : ℝ) :
    Finset (Set (EuclideanSpace ℝ (Fin (d - 1)))) := by
  classical exact Finset.univ.image (paraboloidFreqCube d δ)

lemma mem_paraboloidCapPartition_iff {d : ℕ} {δ : ℝ} {θ : Set (EuclideanSpace ℝ (Fin (d - 1)))} :
    θ ∈ paraboloidCapPartition d δ ↔
      ∃ m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ)))),
        paraboloidFreqCube d δ m = θ := by classical simp [paraboloidCapPartition]

/-- Vertical $\delta$-neighborhood $\mathcal{N}_\delta(\mathbb{P}^{d-1}_\theta)$ above $\theta$. -/
def paraboloidCapNbhd (d : ℕ) (δ : ℝ) (θ : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ζ | euclidInit ζ ∈ θ ∧ |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ}

lemma paraboloidCapNbhd_def (d : ℕ) (δ : ℝ) (θ : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    paraboloidCapNbhd d δ θ =
      {ζ | euclidInit ζ ∈ θ ∧ |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ} := rfl

@[simp, grind =] lemma mem_paraboloidCapNbhd_iff {d : ℕ} {δ : ℝ}
    {θ : Set (EuclideanSpace ℝ (Fin (d - 1)))} {ζ : EuclideanSpace ℝ (Fin d)} :
    ζ ∈ paraboloidCapNbhd d δ θ ↔
      euclidInit ζ ∈ θ ∧ |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ := Iff.rfl

/-- Full $\delta$-vertical neighborhood $\mathcal{N}_\delta(\mathbb{P}^{d-1}) =
\bigcup_{\theta \in \Theta_\delta} \mathcal{N}_\delta(\mathbb{P}^{d-1}_\theta)$. -/
def paraboloidNbhd (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ θ ∈ paraboloidCapPartition d δ, paraboloidCapNbhd d δ θ

lemma paraboloidNbhd_def (d : ℕ) (δ : ℝ) :
    paraboloidNbhd d δ = ⋃ θ ∈ paraboloidCapPartition d δ, paraboloidCapNbhd d δ θ := rfl

@[simp, grind =] lemma mem_paraboloidNbhd_iff {d : ℕ} {δ : ℝ} {ζ : EuclideanSpace ℝ (Fin d)} :
    ζ ∈ paraboloidNbhd d δ ↔
      (∃ θ ∈ paraboloidCapPartition d δ, euclidInit ζ ∈ θ) ∧
        |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ := by
  simp only [paraboloidNbhd, Set.mem_iUnion, mem_paraboloidCapNbhd_iff]
  exact ⟨fun ⟨θ, hθ, h1, h2⟩ ↦ ⟨⟨θ, hθ, h1⟩, h2⟩, fun ⟨⟨θ, hθ, h1⟩, h2⟩ ↦ ⟨θ, hθ, h1, h2⟩⟩

lemma paraboloidCapNbhd_subset_paraboloidNbhd {d : ℕ} {δ : ℝ}
    {θ : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hθ : θ ∈ paraboloidCapPartition d δ) :
    paraboloidCapNbhd d δ θ ⊆ paraboloidNbhd d δ :=
  fun _ hζ ↦ mem_paraboloidNbhd_iff.mpr ⟨⟨θ, hθ, hζ.1⟩, hζ.2⟩

/-- Elementary closed interval $[m \delta^{1/k}, (m + 1) \delta^{1/k}] \subseteq [0, 1]$ for
$K = \lfloor \delta^{-1/k} \rfloor$. -/
noncomputable def momentInterval (k : ℕ) (δ : ℝ)
    (m : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ)))))) : Set ℝ :=
  Set.Icc ((m : ℝ) * δ ^ (1 / (k : ℝ))) (((m : ℝ) + 1) * δ ^ (1 / (k : ℝ)))

lemma momentInterval_def (k : ℕ) (δ : ℝ) (m : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ)))))) :
    momentInterval k δ m =
      Set.Icc ((m : ℝ) * δ ^ (1 / (k : ℝ))) (((m : ℝ) + 1) * δ ^ (1 / (k : ℝ))) := rfl

@[simp, grind =] lemma mem_momentInterval_iff {k : ℕ} {δ : ℝ}
    {m : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ)))))} {t : ℝ} :
    t ∈ momentInterval k δ m ↔
      t ∈ Set.Icc ((m : ℝ) * δ ^ (1 / (k : ℝ))) (((m : ℝ) + 1) * δ ^ (1 / (k : ℝ))) := Iff.rfl

/-- Canonical partition $\mathcal{I}_\delta$ of $[0, 1]$ into $\lfloor \delta^{-1/k} \rfloor$
closed subintervals of length $\delta^{1/k}$. -/
noncomputable def momentIntervalPartition (k : ℕ) (δ : ℝ) : Finset (Set ℝ) := by
  classical exact Finset.univ.image (momentInterval k δ)

lemma mem_momentIntervalPartition_iff {k : ℕ} {δ : ℝ} {I : Set ℝ} :
    I ∈ momentIntervalPartition k δ ↔
      ∃ m : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ))))), momentInterval k δ m = I := by
  classical simp [momentIntervalPartition]

/-- Anisotropic Frenet tube $\mathcal{U}_\delta(\Gamma_k(I))$ around `EuclideanSpace.momentCurve k`
over $I \subseteq \mathbb{R}$ with midpoint $t_I = (\inf I + \sup I) / 2$. -/
noncomputable def momentCurveFrenetTube (k : ℕ) (δ : ℝ) (I : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  let tMid : ℝ := (sInf I + sSup I) / 2
  {x | ∃ c : Fin k → ℝ, (∀ j : Fin k, |c j| ≤ δ ^ (((j.val + 1 : ℕ) : ℝ) / (k : ℝ))) ∧
    x = EuclideanSpace.momentCurve k tMid +
      ∑ j : Fin k, c j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) tMid}

lemma momentCurveFrenetTube_def (k : ℕ) (δ : ℝ) (I : Set ℝ) :
    momentCurveFrenetTube k δ I = let tMid : ℝ := (sInf I + sSup I) / 2
      {x | ∃ c : Fin k → ℝ, (∀ j : Fin k, |c j| ≤ δ ^ (((j.val + 1 : ℕ) : ℝ) / (k : ℝ))) ∧
        x = EuclideanSpace.momentCurve k tMid +
          ∑ j : Fin k, c j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) tMid} := rfl

@[simp, grind =] lemma mem_momentCurveFrenetTube_iff {k : ℕ} {δ : ℝ} {I : Set ℝ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ momentCurveFrenetTube k δ I ↔ ∃ c : Fin k → ℝ,
      (∀ j : Fin k, |c j| ≤ δ ^ (((j.val + 1 : ℕ) : ℝ) / (k : ℝ))) ∧
      x = EuclideanSpace.momentCurve k ((sInf I + sSup I) / 2) +
        ∑ j : Fin k, c j •
          iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) ((sInf I + sSup I) / 2) :=
              Iff.rfl

/-- Fourier extension operator $E_{\Gamma_k} g(x) = \int_{[0, 1]} g(t)
e^{2\pi i \langle x, \Gamma_k(t) \rangle} \, dt$ for `EuclideanSpace.momentCurve k`. -/
noncomputable def momentCurveExtensionOp {k : ℕ} (g : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin k)) : ℂ :=
  ∫ t in Set.Icc (0 : ℝ) 1, g t * Complex.exp (2 * Real.pi * Complex.I *
    ((inner ℝ x (EuclideanSpace.momentCurve k t) : ℝ) : ℂ))

@[simp, grind =] lemma momentCurveExtensionOp_apply {k : ℕ} (g : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin k)) :
    momentCurveExtensionOp g x = ∫ t in Set.Icc (0 : ℝ) 1, g t * Complex.exp
      (2 * Real.pi * Complex.I * ((inner ℝ x (EuclideanSpace.momentCurve k t) : ℝ) : ℂ)) := rfl

@[simp, grind =] lemma intModeToEuclid_neg {d : ℕ} (k : Fin d → ℤ) :
    intModeToEuclid (-k) = -intModeToEuclid k := by
  ext i; simp [intModeToEuclid_apply]

end ParaboloidMomentAndTorusDefs

section WavePacketAndFreqEnvelope

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-- Smooth radial bump centered at $0 \in \mathbb{R}^m$ with inner radius $r / 4$ and outer
support radius $r / 2$. -/
noncomputable def bourgainDemeterRadialBump (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) where
  rIn := r / 4
  rOut := r / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

@[simp, grind =] lemma bourgainDemeterRadialBump_rIn (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (bourgainDemeterRadialBump m hr).rIn = r / 4 := rfl

@[simp, grind =] lemma bourgainDemeterRadialBump_rOut (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (bourgainDemeterRadialBump m hr).rOut = r / 2 := rfl

/-- Translating by $\zeta$ and dilating by $\delta^{-1} > 0$ preserves compact support. -/
lemma bourgainDemeterShiftScale_hasCompactSupport {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ : HasCompactSupport Φ) {δ : ℝ} (hδ : 0 < δ) (ζ : EuclideanSpace ℝ (Fin m)) :
    HasCompactSupport (fun ξ ↦ ((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • (ξ - ζ))) :=
  (hΦ.comp_homeomorph ((Homeomorph.subRight ζ).trans
    (Homeomorph.smul (Units.mk0 δ⁻¹ (inv_ne_zero hδ.ne'))))).mul_left

/-- Modulated and $\delta$-dilated Schwartz wave packet on $\mathbb{R}^m$ with Fourier transform
$\xi \mapsto \delta^{-m} \Phi(\delta^{-1} (\xi - \zeta))$. -/
noncomputable def bourgainDemeterWavePacket {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ_supp : HasCompactSupport Φ) (hΦ_smooth : ContDiff ℝ ∞ Φ)
    {δ : ℝ} (hδ : 0 < δ) (ζ : EuclideanSpace ℝ (Fin m)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  𝓕⁻ ((bourgainDemeterShiftScale_hasCompactSupport hΦ_supp hδ ζ).toSchwartzMap (by fun_prop))

lemma bourgainDemeterWavePacket_def {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ_supp : HasCompactSupport Φ) (hΦ_smooth : ContDiff ℝ ∞ Φ)
    {δ : ℝ} (hδ : 0 < δ) (ζ : EuclideanSpace ℝ (Fin m)) :
    bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ =
      𝓕⁻ ((bourgainDemeterShiftScale_hasCompactSupport hΦ_supp hδ ζ).toSchwartzMap
        (by fun_prop)) := rfl

/-- Pointwise formula for the Schwartz Fourier transform of `bourgainDemeterWavePacket`. -/
lemma bourgainDemeterWavePacket_fourier_apply {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ_supp : HasCompactSupport Φ) (hΦ_smooth : ContDiff ℝ ∞ Φ)
    {δ : ℝ} (hδ : 0 < δ) (ζ ξ : EuclideanSpace ℝ (Fin m)) :
    (𝓕 (bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ) :
      𝓢(EuclideanSpace ℝ (Fin m), ℂ)) ξ = ((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • (ξ - ζ)) := by
  rw [bourgainDemeterWavePacket, fourier_fourierInv_eq]; rfl

/-- If $\mathrm{tsupport}\, \Phi \subseteq B(0, r)$, then the Fourier transform of
`bourgainDemeterWavePacket` has topological support inside $B(\zeta, \delta r)$. -/
lemma bourgainDemeterWavePacket_tsupport_fourier_subset {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ_supp : HasCompactSupport Φ) (hΦ_smooth : ContDiff ℝ ∞ Φ) {r : ℝ}
    (hr_supp : tsupport Φ ⊆ Metric.ball 0 r) {δ : ℝ} (hδ : 0 < δ)
    (ζ : EuclideanSpace ℝ (Fin m)) :
    tsupport ((𝓕 (bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ) :
      𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : EuclideanSpace ℝ (Fin m) → ℂ) ⊆
      Metric.ball ζ (δ * r) := by
  rw [show ((𝓕 (bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ) :
      𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : EuclideanSpace ℝ (Fin m) → ℂ) =
      fun ξ ↦ ((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • (ξ - ζ)) from
    funext fun ξ ↦ bourgainDemeterWavePacket_fourier_apply hΦ_supp hΦ_smooth hδ ζ ξ]
  have hsub : tsupport (fun ξ ↦ ((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • (ξ - ζ))) ⊆
      (fun w : EuclideanSpace ℝ (Fin m) ↦ δ⁻¹ • (w - ζ)) ⁻¹' tsupport Φ :=
    closure_minimal (fun w hw ↦ subset_tsupport Φ (right_ne_zero_of_mul hw))
      ((isClosed_tsupport Φ).preimage (by fun_prop))
  intro ξ hξ
  have hlt : ‖δ⁻¹ • (ξ - ζ)‖ < r := by simpa [Metric.mem_ball] using hr_supp (hsub hξ)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ] at hlt
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖ξ - ζ‖ = δ * (δ⁻¹ * ‖ξ - ζ‖) := by rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    _ < δ * r := mul_lt_mul_of_pos_left hlt hδ

/-- Pointwise space-domain formula for `bourgainDemeterWavePacket`. -/
@[simp, grind =] lemma bourgainDemeterWavePacket_apply {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ_supp : HasCompactSupport Φ) (hΦ_smooth : ContDiff ℝ ∞ Φ)
    {δ : ℝ} (hδ : 0 < δ) (ζ y : EuclideanSpace ℝ (Fin m)) :
    bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ y =
      Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ ζ y : ℝ) : ℂ)) * 𝓕⁻ Φ (δ • y) := by
  rw [bourgainDemeterWavePacket, SchwartzMap.fourierInv_coe]
  change 𝓕⁻ (fun ξ ↦ ((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • (ξ - ζ))) y = _
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have h1 := integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (fun ξ : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (↑(2 * π * ⟪ξ, y⟫) * I) • (((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • (ξ - ζ)))) ζ
  have h2 := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun w : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (↑(2 * π * ⟪w + ζ, y⟫) * I) • (((δ⁻¹ ^ m : ℝ) : ℂ) * Φ (δ⁻¹ • w))) δ
    (hR := hδ.le)
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
  have h2' := congr_arg ((δ ^ m : ℝ) • ·) h2
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero m hδ.ne'), one_smul] at h2'
  rw [← h1]; simp_rw [add_sub_cancel_right]; rw [← h2', ← integral_smul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [inv_smul_smul₀ hδ.ne', Complex.real_smul, smul_eq_mul]
  have hexp : Complex.exp (↑(2 * π * ⟪δ • x + ζ, y⟫) * I) =
      Complex.exp (2 * π * I * ((⟪ζ, y⟫ : ℝ) : ℂ)) *
        Complex.exp (↑(2 * π * ⟪x, δ • y⟫) * I) := by
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    congr 1; push_cast; ring
  have hc : ((δ ^ m : ℝ) : ℂ) * ((δ⁻¹ ^ m : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow]
  rw [hexp]
  linear_combination Complex.exp (2 * π * I * ((⟪ζ, y⟫ : ℝ) : ℂ)) *
    Complex.exp (↑(2 * π * ⟪x, δ • y⟫) * I) * Φ x * hc

/-- Exact $L^p$ scaling identity for `bourgainDemeterWavePacket`: dilating at frequency scale
$\delta > 0$ multiplies the $L^p(\mathbb{R}^m)$ norm by $\delta^{-m/p}$. -/
lemma bourgainDemeterWavePacket_norm_toLp {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ_supp : HasCompactSupport Φ) (hΦ_smooth : ContDiff ℝ ∞ Φ)
    {δ : ℝ} (hδ : 0 < δ) (ζ : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp : 0 < p) :
    ‖(bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ).toLp (ENNReal.ofReal p) volume‖ =
      δ ^ (-(m : ℝ) / p) *
        ‖(bourgainDemeterWavePacket hΦ_supp hΦ_smooth zero_lt_one 0).toLp
          (ENNReal.ofReal p) volume‖ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [SchwartzMap.norm_toLp' hp0 ENNReal.ofReal_ne_top,
    SchwartzMap.norm_toLp' hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp_rw [show ∀ y : EuclideanSpace ℝ (Fin m),
      ‖bourgainDemeterWavePacket hΦ_supp hΦ_smooth hδ ζ y‖ =
        ‖bourgainDemeterWavePacket hΦ_supp hΦ_smooth zero_lt_one 0 (δ • y)‖ from fun y ↦ by
    rw [bourgainDemeterWavePacket_apply hΦ_supp hΦ_smooth hδ ζ y,
      bourgainDemeterWavePacket_apply hΦ_supp hΦ_smooth zero_lt_one 0 (δ • y)]
    simp [show ‖Complex.exp (2 * π * I * ((⟪ζ, y⟫ : ℝ) : ℂ))‖ = 1 by
      rw [show 2 * (π : ℂ) * I * ((⟪ζ, y⟫ : ℝ) : ℂ) = ((2 * π * ⟪ζ, y⟫ : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I], one_smul]]
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin m) ↦
      ‖bourgainDemeterWavePacket hΦ_supp hΦ_smooth zero_lt_one 0 y‖ ^ p) δ (hR := hδ.le)
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsc
  rw [hsc, Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hδ.le m))
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  rw [← Real.rpow_natCast δ m, ← Real.rpow_neg hδ.le, ← Real.rpow_mul hδ.le, div_eq_mul_inv]

/-- Every vector $z \in [-1, 1]^m$ has Euclidean norm at most $m$. -/
lemma bourgainDemeterNorm_le_of_mem_unitFreqCube {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ unitFreqCube m) : ‖z‖ ≤ (m : ℝ) := by
  refine nonneg_le_nonneg_of_sq_le_sq (Nat.cast_nonneg m) ?_
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin m, ‖z i‖ ^ 2 ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hz i).1, (hz i).2]
    _ = (m : ℝ) := by simp
    _ ≤ (m : ℝ) ^ 2 := by rcases m with _ | m' <;> [simp; (push_cast; nlinarith)]

private lemma bourgainDemeterRadialBump_integral_pos (m : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < ∫ x : EuclideanSpace ℝ (Fin m),
      (bourgainDemeterRadialBump m hr : EuclideanSpace ℝ (Fin m) → ℝ) x := by
  let χ := bourgainDemeterRadialBump m hr
  have hχ_sm : ContDiff ℝ ∞ (χ : EuclideanSpace ℝ (Fin m) → ℝ) := χ.contDiff (n := (⊤ : ℕ∞))
  exact integral_pos_of_integrable_nonneg_ne_zero hχ_sm.continuous
    (hχ_sm.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport) (fun _ ↦ χ.nonneg)
    (by rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]; exact one_ne_zero)

/-- Smooth compactly supported frequency profile $\Phi \in C_c^\infty(B(0, r); \mathbb{C})$ with
$\lVert \mathcal{F}^{-1} \Phi(z) \rVert \ge 1$ on $[-1, 1]^m$. -/
def BourgainDemeterIsFreqEnvelope (m : ℕ) (r : ℝ) (Φ : EuclideanSpace ℝ (Fin m) → ℂ) : Prop :=
  HasCompactSupport Φ ∧ ContDiff ℝ ∞ Φ ∧ tsupport Φ ⊆ Metric.ball 0 r ∧
    ∀ z ∈ unitFreqCube m, 1 ≤ ‖𝓕⁻ Φ z‖

@[simp, grind =] lemma bourgainDemeterIsFreqEnvelope_iff {m : ℕ} {r : ℝ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℂ} :
    BourgainDemeterIsFreqEnvelope m r Φ ↔ HasCompactSupport Φ ∧ ContDiff ℝ ∞ Φ ∧
      tsupport Φ ⊆ Metric.ball 0 r ∧ ∀ z ∈ unitFreqCube m, 1 ≤ ‖𝓕⁻ Φ z‖ := Iff.rfl

lemma BourgainDemeterIsFreqEnvelope.hasCompactSupport {m : ℕ} {r : ℝ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℂ} :
    BourgainDemeterIsFreqEnvelope m r Φ → HasCompactSupport Φ | ⟨h, _⟩ => h

lemma BourgainDemeterIsFreqEnvelope.contDiff {m : ℕ} {r : ℝ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ} :
    BourgainDemeterIsFreqEnvelope m r Φ → ContDiff ℝ ∞ Φ | ⟨_, h, _⟩ => h

lemma BourgainDemeterIsFreqEnvelope.tsupport_subset_ball {m : ℕ} {r : ℝ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℂ} :
    BourgainDemeterIsFreqEnvelope m r Φ → tsupport Φ ⊆ Metric.ball 0 r | ⟨_, _, h, _⟩ => h

lemma BourgainDemeterIsFreqEnvelope.one_le_norm_fourierInv {m : ℕ} {r : ℝ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℂ} :
    BourgainDemeterIsFreqEnvelope m r Φ → ∀ z ∈ unitFreqCube m, 1 ≤ ‖𝓕⁻ Φ z‖ | ⟨_, _, _, h⟩ => h

private lemma bourgainDemeterRadialBump_exists_scale (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ a : Set.Ioc (0 : ℝ) 1, ∀ z ∈ unitFreqCube m,
      (∫ x, (bourgainDemeterRadialBump m hr : EuclideanSpace ℝ (Fin m) → ℝ) x) / 2 ≤
        ‖𝓕⁻ (fun x : EuclideanSpace ℝ (Fin m) ↦
          ((bourgainDemeterRadialBump m hr : EuclideanSpace ℝ (Fin m) →
              ℝ) x : ℂ)) (a.val • z)‖ := by
  let χ := bourgainDemeterRadialBump m hr
  have hc0 : 0 < ∫ x, (χ : EuclideanSpace ℝ (Fin m) → ℝ) x :=
    bourgainDemeterRadialBump_integral_pos m hr
  let χC : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦ (χ x : ℂ)
  have hψ_cont : Continuous (𝓕⁻ χC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (Continuous.comp continuous_neg (continuous_fst.inner continuous_snd))
      ((χ.contDiff (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport
        χ.hasCompactSupport).ofReal
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := 0))
    ((∫ x, χ x) / 2) (by positivity)
  let a : ℝ := min 1 (η / (2 * ((m : ℝ) + 1)))
  have ha_pos : 0 < a := lt_min zero_lt_one (by positivity)
  refine ⟨⟨a, ha_pos, min_le_left _ _⟩, fun z hz ↦ ?_⟩
  have hclose := hη (show dist (a • z) 0 < η by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
    calc a * ‖z‖ ≤ (η / (2 * ((m : ℝ) + 1))) * (m : ℝ) :=
          mul_le_mul (min_le_right _ _) (bourgainDemeterNorm_le_of_mem_unitFreqCube hz)
            (norm_nonneg _) (by positivity)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
          nlinarith [Nat.cast_nonneg (α := ℝ) m])
  rw [dist_eq_norm, show 𝓕⁻ χC 0 = ((∫ x, χ x : ℝ) : ℂ) by
    rw [Real.fourierInv_eq']
    simp only [inner_zero_right, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul, χC]
    exact integral_ofReal] at hclose
  have h0 : ‖((∫ x, χ x : ℝ) : ℂ)‖ = ∫ x, χ x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
  linarith [norm_sub_norm_le (((∫ x, χ x : ℝ) : ℂ)) (𝓕⁻ χC (a • z)),
    norm_sub_rev (𝓕⁻ χC (a • z)) (((∫ x, χ x : ℝ) : ℂ))]

/-- For every $m \in \mathbb{N}$ and $r > 0$, there exists an admissible frequency envelope
$\Phi \in C_c^\infty(B(0, r); \mathbb{C})$ on $\mathbb{R}^m$. -/
theorem bourgainDemeterExistsFreqEnvelope (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ Φ : EuclideanSpace ℝ (Fin m) → ℂ, BourgainDemeterIsFreqEnvelope m r Φ := by
  let χ := bourgainDemeterRadialBump m hr
  have hc0 : 0 < ∫ x, (χ : EuclideanSpace ℝ (Fin m) → ℝ) x :=
    bourgainDemeterRadialBump_integral_pos m hr
  let χC : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦ (χ x : ℂ)
  have hχC_supp : HasCompactSupport χC := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  obtain ⟨⟨a, ha_pos, ha_le⟩, ha_low⟩ := bourgainDemeterRadialBump_exists_scale m hr
  let W := bourgainDemeterWavePacket hχC_supp hχC_sm ha_pos 0
  let Φ0 : EuclideanSpace ℝ (Fin m) → ℂ := (𝓕 W : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
  have hΦ0_eq : Φ0 = fun ξ ↦ ((a⁻¹ ^ m : ℝ) : ℂ) * χC (a⁻¹ • (ξ - 0)) :=
    funext fun ξ ↦ bourgainDemeterWavePacket_fourier_apply hχC_supp hχC_sm ha_pos 0 ξ
  refine ⟨fun ξ ↦ ((2 / ∫ x, χ x : ℝ) : ℂ) * Φ0 ξ,
    ⟨(hΦ0_eq ▸ bourgainDemeterShiftScale_hasCompactSupport hχC_supp ha_pos 0).mul_left,
      contDiff_const.mul ((𝓕 W : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)).smooth (⊤ : ℕ∞)), ?_, ?_⟩⟩
  · refine (closure_minimal (fun w hw ↦ subset_tsupport _ (right_ne_zero_of_mul hw))
      (isClosed_tsupport _)).trans ((bourgainDemeterWavePacket_tsupport_fourier_subset (r := r)
        hχC_supp hχC_sm ?_ ha_pos 0).trans (Metric.ball_subset_ball (by nlinarith)))
    refine (closure_minimal (fun w hw ↦ subset_tsupport _ (Complex.ofReal_ne_zero.mp hw))
      (isClosed_tsupport _)).trans ?_
    rw [χ.tsupport_eq]; exact Metric.closedBall_subset_ball (by simp [χ]; linarith)
  · intro z hz
    rw [show 𝓕⁻ (fun ξ ↦ ((2 / ∫ x, χ x : ℝ) : ℂ) * Φ0 ξ) z = ((2 / ∫ x, χ x : ℝ) : ℂ) * W z by
        dsimp only [W]
        rw [hΦ0_eq, bourgainDemeterWavePacket, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
          Real.fourierInv_eq', ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        change _ = _ * (_ • (((a⁻¹ ^ m : ℝ) : ℂ) * χC (a⁻¹ • (ξ - 0))))
        simp only [smul_eq_mul]; ring,
      bourgainDemeterWavePacket_apply hχC_supp hχC_sm ha_pos 0 z, inner_zero_left, ofReal_zero,
      mul_zero, Complex.exp_zero, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc (1 : ℝ) = (2 / ∫ x, χ x) * ((∫ x, χ x) / 2) := by field_simp [hc0.ne']
      _ ≤ (2 / ∫ x, χ x) * ‖𝓕⁻ χC (a • z)‖ :=
        mul_le_mul_of_nonneg_left (ha_low z hz) (by positivity)

/-- Non-vacuity witness: existence of a nonzero frequency envelope on $\mathbb{R}^2$. -/
lemma bourgainDemeterExists_isFreqEnvelope_fin2 :
    ∃ Φ : {Φ : EuclideanSpace ℝ (Fin 2) → ℂ // Φ ≠ 0}, BourgainDemeterIsFreqEnvelope 2 1 Φ.val := by
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope 2 zero_lt_one
  refine ⟨⟨Φ, fun h0 ↦ ?_⟩, hΦ⟩
  have h1 := hΦ.one_le_norm_fourierInv 0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  simp [h0, Real.fourierInv_eq] at h1; linarith

/-- Non-triviality witness: the zero function on $\mathbb{R}^2$ is not a frequency envelope. -/
lemma bourgainDemeterExists_not_isFreqEnvelope_fin2 :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℂ, ¬ BourgainDemeterIsFreqEnvelope 2 1 Φ :=
  ⟨0, fun h ↦ by
    have h1 := h.one_le_norm_fourierInv 0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    simp [Real.fourierInv_eq] at h1; linarith⟩

end WavePacketAndFreqEnvelope

section PartitionAndTorus

open Complex Real
open scoped ENNReal SchwartzMap RealInnerProductSpace Pointwise

section PartitionExtend
variable {α β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero-extension of $g : \alpha \to \mathcal{S}(E, \mathbb{C})$ along $\iota : \alpha \to \beta$
from a finite index set $S \subseteq \alpha$. -/
noncomputable def bourgainDemeterPartitionExtend (S : Finset α) (ι : α → β)
    (g : α → 𝓢(E, ℂ)) (b : β) : 𝓢(E, ℂ) := by
  classical exact if h : ∃ a ∈ S, ι a = b then g (Classical.choose h) else 0

@[simp, grind =] lemma bourgainDemeterPartitionExtend_empty (ι : α → β) (g : α → 𝓢(E, ℂ))
    (b : β) : bourgainDemeterPartitionExtend (∅ : Finset α) ι g b = 0 := by
  classical simp [bourgainDemeterPartitionExtend]

@[simp, grind =] lemma bourgainDemeterPartitionExtend_zero (S : Finset α) (ι : α → β) (b : β) :
    bourgainDemeterPartitionExtend S ι (0 : α → 𝓢(E, ℂ)) b = 0 := by
  classical simp [bourgainDemeterPartitionExtend]

/-- Evaluating `bourgainDemeterPartitionExtend` at $\iota(a)$ recovers $g(a)$ when $\iota$ is
injective on $S$. -/
lemma bourgainDemeterPartitionExtend_apply_mem {S : Finset α} {ι : α → β} (hι : Set.InjOn ι S)
    (g : α → 𝓢(E, ℂ)) {a : α} (ha : a ∈ S) :
    bourgainDemeterPartitionExtend S ι g (ι a) = g a := by
  classical rw [bourgainDemeterPartitionExtend]; split_ifs with h
  · exact congr_arg g (hι (Classical.choose_spec h).1 ha (Classical.choose_spec h).2)
  · exact absurd ⟨a, ha, rfl⟩ h

/-- Every value of `bourgainDemeterPartitionExtend` equals $g(a)$ for some $a \in S$ with
$\iota(a) = b$ or vanishes. -/
lemma bourgainDemeterPartitionExtend_eq_or_zero (S : Finset α) (ι : α → β) (g : α → 𝓢(E, ℂ))
    (b : β) :
    (∃ a : {a : S // ι a.val = b}, bourgainDemeterPartitionExtend S ι g b = g a.val) ∨
      bourgainDemeterPartitionExtend S ι g b = 0 := by
  classical rw [bourgainDemeterPartitionExtend]; split_ifs with h
  · exact Or.inl ⟨⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩,
      (Classical.choose_spec h).2⟩, rfl⟩
  · exact Or.inr rfl

/-- Outside $\iota(S)$, `bourgainDemeterPartitionExtend` vanishes. -/
lemma bourgainDemeterPartitionExtend_eq_zero_of_forall_ne {S : Finset α} {ι : α → β}
    (g : α → 𝓢(E, ℂ)) {b : β} (hb : ∀ a ∈ S, ι a ≠ b) :
    bourgainDemeterPartitionExtend S ι g b = 0 := by
  classical rw [bourgainDemeterPartitionExtend]; split_ifs with h
  · obtain ⟨a, ha, rfl⟩ := h; exact absurd rfl (hb a ha)
  · rfl

private lemma bourgainDemeterPartitionExtend_sum {M : Type*} [AddCommMonoid M]
    {S : Finset α} {P : Finset β} {ι : α → β} (hι : Set.InjOn ι S) (hmem : ∀ a ∈ S, ι a ∈ P)
    (F : β → M) (hzero : ∀ b ∈ P, (∀ a ∈ S, ι a ≠ b) → F b = 0) :
    ∑ b ∈ P, F b = ∑ a ∈ S, F (ι a) := by
  classical
  rw [← Finset.sum_image (f := F) (g := ι) (fun a₁ ha₁ a₂ ha₂ h ↦ hι ha₁ ha₂ h)]
  exact (Finset.sum_subset (Finset.image_subset_iff.mpr hmem) fun b hb hnot ↦
    hzero b hb fun a ha heq ↦ hnot (Finset.mem_image.mpr ⟨a, ha, heq⟩)).symm

/-- Summing `bourgainDemeterPartitionExtend` over $P \supseteq \iota(S)$ recovers
$\sum_{a \in S} g(a)$. -/
lemma bourgainDemeterPartitionExtend_sum_eq {S : Finset α} {P : Finset β} {ι : α → β}
    (hι : Set.InjOn ι S) (hmem : ∀ a ∈ S, ι a ∈ P) (g : α → 𝓢(E, ℂ)) :
    ∑ b ∈ P, bourgainDemeterPartitionExtend S ι g b = ∑ a ∈ S, g a :=
  (bourgainDemeterPartitionExtend_sum hι hmem _ fun _ _ hnone ↦
    bourgainDemeterPartitionExtend_eq_zero_of_forall_ne g hnone).trans
      (Finset.sum_congr rfl fun _ ha ↦ bourgainDemeterPartitionExtend_apply_mem hι g ha)

/-- Summing squared $L^q(\mu)$ norms of `bourgainDemeterPartitionExtend` over $P \supseteq \iota(S)$
recovers $\sum_{a \in S} \lVert g(a) \rVert_{L^q(\mu)}^2$. -/
lemma bourgainDemeterPartitionExtend_sum_norm_sq [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.HasTemperateGrowth] (q : ℝ≥0∞) {S : Finset α} {P : Finset β} {ι : α → β}
    (hι : Set.InjOn ι S) (hmem : ∀ a ∈ S, ι a ∈ P) (g : α → 𝓢(E, ℂ)) :
    ∑ b ∈ P, ‖(bourgainDemeterPartitionExtend S ι g b).toLp q μ‖ ^ 2 =
      ∑ a ∈ S, ‖(g a).toLp q μ‖ ^ 2 := by
  rw [bourgainDemeterPartitionExtend_sum hι hmem]
  · exact Finset.sum_congr rfl fun _ ha ↦ by rw [bourgainDemeterPartitionExtend_apply_mem hι g ha]
  · intro _ _ hnone
    have hz : (0 : 𝓢(E, ℂ)).toLp q μ = 0 := by
      rcases eq_or_ne q 0 with rfl | hq
      · exact SchwartzMap.toLp_zero _
      · exact Lp.ext (((0 : 𝓢(E, ℂ)).coeFn_toLp hq μ).trans (Lp.coeFn_zero ℂ q μ).symm)
    rw [bourgainDemeterPartitionExtend_eq_zero_of_forall_ne g hnone, hz, Lp.norm_zero,
      zero_pow two_ne_zero]

end PartitionExtend

/-- Canonical $L^2$ linear isometric equivalence $\mathbb{R}^{d-1} \times \mathbb{R} \simeq
\mathbb{R}^d$ splitting off the final coordinate when $d > 0$. -/
noncomputable def bourgainDemeterEuclidSnocLIE {d : ℕ} (hd : 0 < d) :
    WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun p := euclidSnoc p.ofLp.1 p.ofLp.2
  invFun x := WithLp.toLp 2 (euclidInit x, euclidLast x)
  map_add' p q := by
    ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, euclidSnoc_apply]
    split_ifs <;> simp
  map_smul' c p := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply, euclidSnoc_apply]
    split_ifs <;> simp
  left_inv p := congr_arg (WithLp.toLp 2) (Prod.ext (euclidInit_euclidSnoc p.ofLp.1 p.ofLp.2)
    (euclidLast_euclidSnoc hd p.ofLp.1 p.ofLp.2))
  right_inv x := by
    ext i; dsimp only; rw [euclidSnoc_apply]; split_ifs with hi
    · exact euclidInit_apply x ⟨i.val, hi⟩
    · rw [euclidLast_of_pos hd]; exact congr_arg x (Fin.ext (by dsimp; omega))
  norm_map' p := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    let iLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    have hbij : ∑ i : Fin (d - 1), ‖p.fst.ofLp i‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase iLast, ‖(euclidSnoc p.ofLp.1 p.ofLp.2).ofLp i‖ ^ 2 :=
      Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin d))
        (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congr_arg Fin.val h; dsimp [iLast] at this; omega, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
        (fun i hi ↦ ⟨⟨i.val, by have hne : i.val ≠ d - 1 :=
          fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ by simp [euclidSnoc_apply, j.isLt])
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ iLast), ← hbij]; simp [euclidSnoc_apply, iLast]

@[simp, grind =] lemma bourgainDemeterEuclidSnocLIE_apply {d : ℕ} (hd : 0 < d)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)) :
    bourgainDemeterEuclidSnocLIE hd p = euclidSnoc p.ofLp.1 p.ofLp.2 := rfl

@[simp, grind =] lemma bourgainDemeterEuclidSnocLIE_symm_apply {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (bourgainDemeterEuclidSnocLIE hd).symm x = WithLp.toLp 2 (euclidInit x, euclidLast x) := rfl

/-- Appending a final real coordinate via `euclidSnoc` is volume-preserving for every $d > 0$. -/
lemma bourgainDemeterMeasurePreserving_euclidSnoc {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ euclidSnoc p.1 p.2)
      (volume.prod volume) volume :=
  (bourgainDemeterEuclidSnocLIE hd).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (d - 1))) ℝ)

private lemma measurable_toUnitAddTorus_div {m : ℕ} (L : Fin m → ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
      toUnitAddTorus (WithLp.toLp 2 fun i ↦ x i / L i)) :=
  Measurable.of_eval fun i ↦ (@QuotientAddGroup.continuous_mk ℝ _ _ _).measurable.comp
    (((EuclideanSpace.proj i).continuous.measurable).div_const (L i))

private lemma bourgainDemeterMap_restrict_Icc_unitAddCircle_mul {L : ℝ} (hL : 0 < L) (M : ℕ) :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) ((M : ℝ) * L))).map
      (fun t : ℝ ↦ ((t / L : ℝ) : UnitAddCircle)) =
      ENNReal.ofReal ((M : ℝ) * L) • (volume : Measure UnitAddCircle) := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, smul_apply, smul_eq_mul]
  have h1D : ∀ k : ℕ, ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (k : ℝ)))
      ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' A) =
      ENNReal.ofReal (k : ℝ) * (volume : Measure UnitAddCircle) A := fun k ↦ by
    induction k with
    | zero => simp [Measure.restrict_singleton]
    | succ k ih =>
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        show Set.Ioc (0 : ℝ) ((k + 1 : ℕ) : ℝ) = Set.Ioc 0 (k : ℝ) ∪ Set.Ioc (k : ℝ) (k + 1) by
          push_cast; exact (Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg k) (by linarith)).symm,
        Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        FunLike.coe_add, Pi.add_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc, ih,
        ← Measure.map_apply (by fun_prop) hA,
        show ((volume : Measure ℝ).restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))).map
            (QuotientAddGroup.mk : ℝ → UnitAddCircle) = volume by
          simpa using (UnitAddCircle.measurePreserving_mk (k : ℝ)).map_eq,
        Nat.cast_add, Nat.cast_one, ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
        ENNReal.ofReal_one, add_mul, one_mul]
  have hpre : (fun t : ℝ ↦ ((t / L : ℝ) : UnitAddCircle)) ⁻¹' A ∩
      Set.Icc (0 : ℝ) ((M : ℝ) * L) =
      L • ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' A ∩ Set.Icc (0 : ℝ) (M : ℝ)) := by
    ext t; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, smul_eq_mul, div_eq_inv_mul]
    exact ⟨fun ⟨hA', h0, h1⟩ ↦ ⟨hA', mul_nonneg (inv_nonneg.mpr hL.le) h0,
        (inv_mul_le_iff₀ hL).mpr (by linarith)⟩,
      fun ⟨hA', h0, h1⟩ ↦ ⟨hA', nonneg_of_mul_nonneg_right h0 (inv_pos.mpr hL),
        by linarith [(inv_mul_le_iff₀ hL).mp h1]⟩⟩
  rw [Measure.restrict_apply (hA.preimage (by fun_prop)), hpre,
    Measure.addHaar_smul_of_nonneg volume hL.le, Module.finrank_self, pow_one,
    ← Measure.restrict_apply (hA.preimage (by fun_prop)), h1D M,
    ← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_comm L]

private lemma bourgainDemeterMap_restrict_euclidBox_toUnitAddTorus {m : ℕ} {L : Fin m → ℝ}
    (hL : ∀ i, 0 < L i) (M : Fin m → ℕ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) ((M i : ℝ) * L i)}).map
      (fun x : EuclideanSpace ℝ (Fin m) ↦ toUnitAddTorus (WithLp.toLp 2 fun i ↦ x i / L i)) =
      (∏ i : Fin m, ENNReal.ofReal ((M i : ℝ) * L i)) •
        (volume : Measure (UnitAddTorus (Fin m))) := by
  let e := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hbox : {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) ((M i : ℝ) * L i)} =
      e ⁻¹' Set.univ.pi (fun i : Fin m ↦ Set.Icc (0 : ℝ) ((M i : ℝ) * L i)) := by
    ext x; simp [e, Pi.le_def, forall_and]
  have hm1 : Measurable
      (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ ((y i / L i : ℝ) : UnitAddCircle)) := by fun_prop
  rw [hbox, show (fun x : EuclideanSpace ℝ (Fin m) ↦
        toUnitAddTorus (WithLp.toLp 2 fun i ↦ x i / L i)) =
      (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ ((y i / L i : ℝ) : UnitAddCircle)) ∘ e from rfl,
    ← Measure.map_map hm1 e.measurable,
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).restrict_preimage_emb
      e.measurableEmbedding _).map_eq]
  change ((Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict _).map _ =
    _ • Measure.pi fun _ : Fin m ↦ (volume : Measure UnitAddCircle)
  rw [Measure.restrict_pi_pi]
  let ν : Fin m → Measure UnitAddCircle :=
    fun i ↦ Real.toNNReal ((M i : ℝ) * L i) • (volume : Measure UnitAddCircle)
  have hν_eq : ∀ i, ν i = ENNReal.ofReal ((M i : ℝ) * L i) • (volume : Measure UnitAddCircle) :=
    fun i ↦ by ext A _; simp [ν, ENNReal.ofReal]
  refine ((Measure.pi_eq (μ := ν) fun s hs ↦ ?_).symm).trans (Measure.pi_eq (μ := ν) fun s _ ↦ by
    simp_rw [hν_eq]; simp [Measure.pi_pi, Finset.prod_mul_distrib])
  have hpre : (fun y : Fin m → ℝ ↦ fun i : Fin m ↦ ((y i / L i : ℝ) : UnitAddCircle)) ⁻¹'
      Set.univ.pi s =
      Set.univ.pi fun i ↦ (fun t : ℝ ↦ ((t / L i : ℝ) : UnitAddCircle)) ⁻¹' s i := by ext y; simp
  rw [Measure.map_apply hm1 (.univ_pi hs), hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := congr_arg (fun μ ↦ μ (s i))
    (bourgainDemeterMap_restrict_Icc_unitAddCircle_mul (hL i) (M i))
  rw [Measure.map_apply (by fun_prop : Measurable fun t : ℝ ↦ ((t / L i : ℝ) : UnitAddCircle))
    (hs i)] at hi
  rw [hi, hν_eq i, smul_apply, smul_eq_mul]

/-- Integrating a torus observable $G : \mathbb{T}^m \to \mathbb{R}$ pulled back along anisotropic
coordinate rescaling $x_i \mapsto x_i / L_i$ over $\prod_{i=1}^m [0, M_i L_i]$ multiplies its torus
integral by $\prod_{i=1}^m (M_i L_i)$. -/
theorem bourgainDemeterIntegral_euclidBox_toUnitAddTorus {m : ℕ} {L : Fin m → ℝ}
    (hL : ∀ i, 0 < L i) (M : Fin m → ℕ) {G : UnitAddTorus (Fin m) → ℝ}
    (hG : AEStronglyMeasurable G volume) :
    (∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) ((M i : ℝ) * L i)},
      G (toUnitAddTorus (WithLp.toLp 2 fun i ↦ x i / L i))) =
      (∏ i : Fin m, ((M i : ℝ) * L i)) * ∫ z : UnitAddTorus (Fin m), G z := by
  have hmap := bourgainDemeterMap_restrict_euclidBox_toUnitAddTorus hL M
  have hG' : AEStronglyMeasurable G (((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
      {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) ((M i : ℝ) * L i)}).map
      fun x ↦ toUnitAddTorus (WithLp.toLp 2 fun i ↦ x i / L i)) := by
    rw [hmap]; exact hG.mono_ac Measure.smul_absolutelyContinuous
  rw [← integral_map (measurable_toUnitAddTorus_div L).aemeasurable hG', hmap,
    integral_smul_measure, smul_eq_mul,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hL i).le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hL i).le)]

end PartitionAndTorus

section CapAndFrenetGeometry

open Complex Real
open scoped ENNReal RealInnerProductSpace

/-- Pythagorean splitting of $\lVert \zeta - (\xi_0, \tau_0) \rVert^2$ for $d > 0$. -/
lemma bourgainDemeterEuclidSnoc_sub_norm_sq {d : ℕ} (hd : 0 < d)
    (ζ : EuclideanSpace ℝ (Fin d)) (ξ₀ : EuclideanSpace ℝ (Fin (d - 1))) (τ₀ : ℝ) :
    ‖euclidInit ζ - ξ₀‖ ^ 2 + |euclidLast ζ - τ₀| ^ 2 = ‖ζ - euclidSnoc ξ₀ τ₀‖ ^ 2 := by
  let p : WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :=
    WithLp.toLp 2 (euclidInit ζ - ξ₀, euclidLast ζ - τ₀)
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 p
  rw [← (bourgainDemeterEuclidSnocLIE hd).norm_map p,
    show bourgainDemeterEuclidSnocLIE hd p = ζ - euclidSnoc ξ₀ τ₀ by
      rw [show p = (bourgainDemeterEuclidSnocLIE hd).symm ζ - WithLp.toLp 2 (ξ₀, τ₀) from rfl,
        map_sub, LinearIsometryEquiv.apply_symm_apply, bourgainDemeterEuclidSnocLIE_apply]] at hnorm
  simpa [p, Real.norm_eq_abs] using hnorm.symm

/-- Any Euclidean ball of radius $\delta / (16 d)$ centered at $(\xi_0, \lVert \xi_0 \rVert^2)$
with $\xi_0 \in [-1, 1]^{d-1}$ at $\ell^\infty$-distance at least $\delta^{1/2} / 2$ from
$\theta^c$ lies inside $\mathcal{N}_\delta(\mathbb{P}^{d-1}_\theta)$. -/
theorem bourgainDemeterBall_subset_paraboloidCapNbhd {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {θ : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    {ξ₀ : EuclideanSpace ℝ (Fin (d - 1))} (hξ₀ : ξ₀ ∈ unitFreqCube (d - 1))
    (hθ : ∀ ξ' : EuclideanSpace ℝ (Fin (d - 1)),
      (∀ i, |ξ' i - ξ₀ i| ≤ δ ^ (1 / 2 : ℝ) / 2) → ξ' ∈ θ) :
    Metric.ball (euclidSnoc ξ₀ (‖ξ₀‖ ^ 2)) (δ / (16 * (d : ℝ))) ⊆ paraboloidCapNbhd d δ θ := by
  intro ζ hζ
  have hdR_pos : (0 : ℝ) < 16 * (d : ℝ) := by positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdist : ‖ζ - euclidSnoc ξ₀ (‖ξ₀‖ ^ 2)‖ < δ / (16 * (d : ℝ)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hζ
  have hsq := bourgainDemeterEuclidSnoc_sub_norm_sq (by omega : 0 < d) ζ ξ₀ (‖ξ₀‖ ^ 2)
  have hinit_lt : ‖euclidInit ζ - ξ₀‖ < δ / (16 * (d : ℝ)) :=
    lt_of_le_of_lt (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by nlinarith [sq_nonneg |euclidLast ζ - ‖ξ₀‖ ^ 2|])) hdist
  have hlast_lt : |euclidLast ζ - ‖ξ₀‖ ^ 2| < δ / (16 * (d : ℝ)) :=
    lt_of_le_of_lt (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖euclidInit ζ - ξ₀‖])) hdist
  have hδ_sqrt : δ ≤ δ ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
  refine ⟨hθ (euclidInit ζ) fun i ↦ ?_, ?_⟩
  · have hi : |euclidInit ζ i - ξ₀ i| ≤ ‖euclidInit ζ - ξ₀‖ := by
      simpa using PiLp.norm_apply_le (euclidInit ζ - ξ₀) i
    linarith [div_le_div_of_nonneg_left hδ0.le (by positivity : (0 : ℝ) < 16)
      (by linarith : (16 : ℝ) ≤ 16 * (d : ℝ))]
  · have hξ₀_norm : ‖ξ₀‖ ≤ (d : ℝ) :=
      (bourgainDemeterNorm_le_of_mem_unitFreqCube hξ₀).trans (by exact_mod_cast Nat.sub_le d 1)
    have hbd1 : δ / (16 * (d : ℝ)) ≤ 1 := by rw [div_le_iff₀ hdR_pos]; linarith
    have hsum_norm : ‖euclidInit ζ‖ + ‖ξ₀‖ ≤ 2 * (d : ℝ) + 1 := by
      linarith [norm_sub_norm_le (euclidInit ζ) ξ₀]
    have hdiff_sq : |‖euclidInit ζ‖ ^ 2 - ‖ξ₀‖ ^ 2| < δ / 2 := calc
      |‖euclidInit ζ‖ ^ 2 - ‖ξ₀‖ ^ 2|
          = (‖euclidInit ζ‖ + ‖ξ₀‖) * |‖euclidInit ζ‖ - ‖ξ₀‖| := by
            rw [show ‖euclidInit ζ‖ ^ 2 - ‖ξ₀‖ ^ 2 =
                (‖euclidInit ζ‖ + ‖ξ₀‖) * (‖euclidInit ζ‖ - ‖ξ₀‖) by ring,
              abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (2 * (d : ℝ) + 1) * ‖euclidInit ζ - ξ₀‖ :=
            mul_le_mul hsum_norm (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
        _ < (2 * (d : ℝ) + 1) * (δ / (16 * (d : ℝ))) :=
            mul_lt_mul_of_pos_left hinit_lt (by positivity)
        _ ≤ δ / 2 := by rw [mul_div_assoc', div_le_div_iff₀ hdR_pos two_pos]; nlinarith
    have htri := abs_sub_le (euclidLast ζ) (‖ξ₀‖ ^ 2) (‖euclidInit ζ‖ ^ 2)
    rw [abs_sub_comm (‖ξ₀‖ ^ 2)] at htri
    linarith [div_le_div_of_nonneg_left hδ0.le two_pos (by linarith : (2 : ℝ) ≤ 16 * d)]

private lemma bourgainDemeterDescFactorial_le_factorial (n m : ℕ) :
    n.descFactorial m ≤ n.factorial := by
  by_cases h : m ≤ n
  · exact Nat.le_of_dvd (Nat.factorial_pos n)
      ⟨(n - m).factorial, by linarith [Nat.factorial_mul_descFactorial h]⟩
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; exact Nat.zero_le _

/-- Explicit coordinate formula for the $j$-th derivative $\Gamma_k^{(j)}(t)$ of
`EuclideanSpace.momentCurve k`. -/
theorem bourgainDemeterIteratedDeriv_momentCurve (k j : ℕ) (t : ℝ) :
    iteratedDeriv j (EuclideanSpace.momentCurve k) t =
      WithLp.toLp 2 fun i : Fin k ↦ ((i.val + 1).descFactorial j : ℝ) * t ^ (i.val + 1 - j) := by
  induction j generalizing t with
  | zero => ext i; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    refine ((WithLp.linearEquiv 2 ℝ
      (Fin k → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_pi.mpr fun i ↦ ?_)).deriv
    by_cases hij : j < i.val + 1
    · obtain ⟨m, hm⟩ : ∃ m, i.val + 1 - j = m + 1 := ⟨i.val - j, by omega⟩
      rw [hm, show i.val + 1 - (j + 1) = m by omega, Nat.descFactorial_succ, hm]
      convert (hasDerivAt_pow (m + 1) t).const_mul ((i.val + 1).descFactorial j : ℝ) using 1
      push_cast; ring
    · have h0 : i.val + 1 - j = 0 := by omega
      have h1 : (i.val + 1).descFactorial (j + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, h1]; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul]
      exact hasDerivAt_const t _

/-- Exact polynomial Taylor expansion of `EuclideanSpace.momentCurve k` around $t_0 \in \mathbb{R}$.
-/
theorem bourgainDemeterMomentCurve_taylor (k : ℕ) (t₀ s : ℝ) :
    EuclideanSpace.momentCurve k s = EuclideanSpace.momentCurve k t₀ + ∑ j : Fin k,
      (((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) : ℝ) •
        iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀ := by
  ext i
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [EuclideanSpace.momentCurve_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    bourgainDemeterIteratedDeriv_momentCurve]
  rw [show s ^ (i.val + 1) = ((s - t₀) + t₀) ^ (i.val + 1) by ring, add_pow,
    show Finset.range (i.val + 2) = insert 0 ((Finset.range (i.val + 1)).image Nat.succ) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      rcases m with _ | m'
      · simp
      · simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or,
          Nat.add_right_cancel_iff, exists_eq_right]; omega,
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]; congr 1
  rw [show ∑ j : Fin k, ((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) *
        (((i.val + 1).descFactorial (j.val + 1) : ℝ) * t₀ ^ (i.val + 1 - (j.val + 1))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val + 1),
        ((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) *
          (((i.val + 1).descFactorial (j.val + 1) : ℝ) * t₀ ^ (i.val + 1 - (j.val + 1))) by
      refine (Finset.sum_filter_of_ne fun j _ hne ↦ ?_).symm
      by_contra hlt
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)] at hne; exact hne (by simp)]
  refine Finset.sum_bij (fun m hm ↦ (⟨m, by have := Finset.mem_range.mp hm; omega⟩ : Fin k))
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
    (fun _ _ _ _ h ↦ congr_arg Fin.val h)
    (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩) fun m _ ↦ ?_
  dsimp only [Nat.succ_eq_add_one]
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]; ring

private lemma bourgainDemeterFrenetBound_geom {k r : ℕ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin k)} (hr : r + 1 ≤ k) {d : Fin k → ℝ}
    (hd_lt : ∀ m : Fin k, m.val < r → |d m| ≤ (2 : ℝ) ^ m.val * ‖w‖)
    (hd_ge : ∀ m : Fin k, r ≤ m.val → d m = 0) :
    |(((r + 1).factorial : ℝ)⁻¹) * (w ⟨r, hr⟩ -
      (∑ j : Fin k, d j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀) ⟨r, hr⟩)| ≤
      (2 : ℝ) ^ r * ‖w‖ := by
  let ir : Fin k := ⟨r, hr⟩
  let S : EuclideanSpace ℝ (Fin k) :=
    ∑ j : Fin k, d j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀
  have hsum : S ir = ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < r),
      d m * (((r + 1).descFactorial (m.val + 1) : ℝ) * t₀ ^ (r + 1 - (m.val + 1))) := by
    dsimp only [S]; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      bourgainDemeterIteratedDeriv_momentCurve, ir]
    refine (Finset.sum_filter_of_ne fun m _ hne ↦ ?_).symm
    by_contra hge; exact hne (by rw [hd_ge m (not_lt.mp hge), zero_mul])
  have hs : |S ir| ≤ ((r + 1).factorial : ℝ) * (((2 : ℝ) ^ r - 1) * ‖w‖) := by
    rw [hsum, ← show ∑ m ∈ Finset.range r, (2 : ℝ) ^ m = (2 : ℝ) ^ r - 1 by
        linarith [geom_sum_mul (2 : ℝ) r], Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun m : Fin k ↦ ((r + 1).factorial : ℝ) * ((2 : ℝ) ^ m.val * ‖w‖))
      fun m hm ↦ ?_).trans (le_of_eq (Finset.sum_bij (fun m _ ↦ m.val)
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, lt_trans (Finset.mem_range.mp hn) hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        (fun _ _ ↦ rfl))))
    rw [abs_mul, abs_mul, abs_of_nonneg (a := ((r + 1).descFactorial (m.val + 1) : ℝ))
      (Nat.cast_nonneg _), abs_of_nonneg (a := t₀ ^ (r + 1 - (m.val + 1))) (pow_nonneg ht₀.1 _)]
    have hdf : ((r + 1).descFactorial (m.val + 1) : ℝ) * t₀ ^ (r + 1 - (m.val + 1)) ≤
        ((r + 1).factorial : ℝ) := by
      have h1 : ((r + 1).descFactorial (m.val + 1) : ℝ) ≤ ((r + 1).factorial : ℝ) := by
        exact_mod_cast bourgainDemeterDescFactorial_le_factorial (r + 1) (m.val + 1)
      have h2 : t₀ ^ (r + 1 - (m.val + 1)) ≤ 1 := pow_le_one₀ ht₀.1 ht₀.2
      nlinarith [Nat.cast_nonneg (α := ℝ) ((r + 1).descFactorial (m.val + 1))]
    exact (mul_le_mul (hd_lt m (Finset.mem_filter.mp hm).2) hdf
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht₀.1 _)) (by positivity)).trans_eq (by ring)
  have hw : |w ir| ≤ ((r + 1).factorial : ℝ) * ‖w‖ := by
    have h1 : |w ir| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w ir
    have hf1 : (1 : ℝ) ≤ ((r + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r + 1)
    nlinarith [norm_nonneg w]
  have habs : |w ir - S ir| ≤ ((r + 1).factorial : ℝ) * ((2 : ℝ) ^ r * ‖w‖) := by
    linarith [show |w ir - S ir| ≤ |w ir| + |S ir| by
      simpa [sub_zero, abs_neg] using abs_sub_le (w ir) 0 (S ir)]
  rw [abs_mul, abs_of_pos (a := (((r + 1).factorial : ℝ)⁻¹))
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul])

/-- Lower-triangular Frenet basis expansion of $w \in \mathbb{R}^k$ along
$\Gamma_k^{(1)}(t_0), \dots, \Gamma_k^{(k)}(t_0)$ for $t_0 \in [0, 1]$ with quantitative
coefficient bounds $\lvert d_j \rvert \le 2^{j-1} \lVert w \rVert$. -/
theorem bourgainDemeterFrenetSolve {k : ℕ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin k)) :
    ∃ d : {d : Fin k → ℝ // ∀ j : Fin k, |d j| ≤ (2 : ℝ) ^ j.val * ‖w‖},
      w = ∑ j : Fin k, d.val j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀ := by
  suffices h : ∀ r : ℕ, r ≤ k → ∃ d : Fin k → ℝ,
      (∀ j : Fin k, (j.val < r → |d j| ≤ (2 : ℝ) ^ j.val * ‖w‖) ∧ (r ≤ j.val → d j = 0)) ∧
      ∀ i : Fin k, i.val < r →
        w i = (∑ j : Fin k, d j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀) i by
    obtain ⟨d, hd_bnd, hd_eq⟩ := h k le_rfl
    exact ⟨⟨d, fun j ↦ (hd_bnd j).1 j.isLt⟩, by ext i; exact hd_eq i i.isLt⟩
  intro r hr; induction r with
  | zero => exact ⟨0, fun _ ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ rfl⟩,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨d, hd_bnd, hd_eq⟩ := ih (Nat.le_of_succ_le hr)
    let ir : Fin k := ⟨r, hr⟩
    let S : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) :=
      fun f ↦ ∑ j : Fin k, f j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀
    let c : ℝ := (((r + 1).factorial : ℝ)⁻¹) * (w ir - (S d) ir)
    let d' : Fin k → ℝ := fun j ↦ d j + if j = ir then c else 0
    have hS : S d' = S d + c • iteratedDeriv (r + 1) (EuclideanSpace.momentCurve k) t₀ := by
      dsimp only [S, d']; simp_rw [add_smul]; rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single ir (fun _ _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ ir) h)]; simp [ir]
    refine ⟨d', fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩, fun i hi ↦ ?_⟩
    · dsimp only [d']; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hjne : j ≠ ir := fun e ↦ by have := congr_arg Fin.val e; dsimp [ir] at this; omega
        simp only [hjne, ↓reduceIte, add_zero]; exact (hd_bnd j).1 hlt
      · simp only [show j = ir from Fin.ext heq, ↓reduceIte,
          (hd_bnd ir).2 (show r ≤ ir.val from le_rfl), zero_add, show ir.val = r from rfl]
        exact bourgainDemeterFrenetBound_geom ht₀ hr (fun m ↦ (hd_bnd m).1) (fun m ↦ (hd_bnd m).2)
    · dsimp only [d']
      have hjne : j ≠ ir := fun e ↦ by have := congr_arg Fin.val e; dsimp [ir] at this; omega
      simp only [hjne, ↓reduceIte, add_zero]; exact (hd_bnd j).2 (Nat.le_of_succ_le hj)
    · change w i = (S d') i
      rw [hS, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        bourgainDemeterIteratedDeriv_momentCurve]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have h0 : (i.val + 1).descFactorial (r + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp only [h0, Nat.cast_zero, zero_mul, mul_zero, add_zero]; exact hd_eq i hlt
      · rw [show i = ir from Fin.ext heq]
        simp only [ir, tsub_self, pow_zero, mul_one, Nat.descFactorial_self, c]
        have hfac : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac]; ring

/-- Any Euclidean ball of radius $\delta / 2^{k+1}$ centered at $\Gamma_k(s)$ for $s$ within
$\delta^{1/k} / 2$ of the midpoint $t_0 = (a + b) / 2 \in [0, 1]$ of $[a, b]$ lies inside
$\mathcal{U}_\delta(\Gamma_k([a, b]))$. -/
theorem bourgainDemeterBall_subset_momentCurveFrenetTube {k : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {a b s : ℝ} (hab : a ≤ b)
    (ht₀ : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 1)
    (hs : |s - (a + b) / 2| ≤ δ ^ (1 / (k : ℝ)) / 2) :
    Metric.ball (EuclideanSpace.momentCurve k s) (δ / (2 : ℝ) ^ (k + 1)) ⊆
      momentCurveFrenetTube k δ (Set.Icc a b) := by
  intro x hx
  let t₀ : ℝ := (a + b) / 2
  have hw_lt : ‖x - EuclideanSpace.momentCurve k s‖ < δ / (2 : ℝ) ^ (k + 1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  obtain ⟨⟨d, hd_bnd⟩, hd_eq⟩ := bourgainDemeterFrenetSolve ht₀ (x - EuclideanSpace.momentCurve k s)
  refine ⟨fun j ↦ ((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) + d j, fun j ↦ ?_, ?_⟩
  · have hfac1 : (1 : ℝ) ≤ ((j.val + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (j.val + 1)
    have htaylor_j : |(s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)| ≤
        δ ^ (((j.val + 1 : ℕ) : ℝ) / (k : ℝ)) / 2 := by
      rw [abs_div, abs_pow,
        abs_of_pos (a := ((j.val + 1).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      refine ((div_le_self (by positivity) hfac1).trans
        (pow_le_pow_left₀ (abs_nonneg _) hs _)).trans ?_
      rw [div_pow, ← Real.rpow_natCast (δ ^ (1 / (k : ℝ))), ← Real.rpow_mul hδ0.le,
        one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) two_pos
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos j.val))
    have hd_j : |d j| ≤ δ ^ (((j.val + 1 : ℕ) : ℝ) / (k : ℝ)) / 2 := by
      have hd1 : |d j| ≤ δ / 2 := calc
        |d j| ≤ (2 : ℝ) ^ j.val * ‖x - EuclideanSpace.momentCurve k s‖ := hd_bnd j
        _ ≤ (2 : ℝ) ^ j.val * (δ / (2 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hw_lt.le (by positivity)
        _ ≤ δ / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            calc (2 : ℝ) ^ j.val * δ * 2 = δ * (2 : ℝ) ^ (j.val + 1) := by rw [pow_succ]; ring
              _ ≤ δ * (2 : ℝ) ^ (k + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hδ0.le
      have hδ_exp : δ ≤ δ ^ (((j.val + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        conv_lhs => rw [← Real.rpow_one δ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
          ((div_le_one (by exact_mod_cast Nat.zero_lt_of_lt j.isLt)).mpr (by exact_mod_cast j.isLt))
      linarith
    linarith [abs_add_le ((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) (d j)]
  · dsimp only; rw [csInf_Icc hab, csSup_Icc hab]
    calc x = EuclideanSpace.momentCurve k s + (x - EuclideanSpace.momentCurve k s) := by abel
      _ = (EuclideanSpace.momentCurve k t₀ + ∑ j : Fin k,
            (((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) : ℝ) •
              iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀) +
          ∑ j : Fin k, d j • iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀ := by
            rw [← bourgainDemeterMomentCurve_taylor k t₀ s, ← hd_eq]
      _ = EuclideanSpace.momentCurve k t₀ + ∑ j : Fin k,
            (((s - t₀) ^ (j.val + 1) / ((j.val + 1).factorial : ℝ)) + d j) •
              iteratedDeriv (j.val + 1) (EuclideanSpace.momentCurve k) t₀ := by
            rw [add_assoc, ← Finset.sum_add_distrib]; simp_rw [add_smul]

end CapAndFrenetGeometry

section TorusShearAndOrthogonality

open Complex Real FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap RealInnerProductSpace

/-- Lebesgue integral over $[0, M L]$ of a measurable circle observable $g : \mathbb{T} \to
[0, \infty]$ pulled back along $t \mapsto t / L$ equals $M L$ times its integral over $[0, 1]$. -/
theorem bourgainDemeterLintegral_Icc_unitAddCircle_mul {L : ℝ} (hL : 0 < L) (M : ℕ)
    {g : UnitAddCircle → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Set.Icc (0 : ℝ) ((M : ℝ) * L), g ((t / L : ℝ) : UnitAddCircle)) =
      ENNReal.ofReal ((M : ℝ) * L) * ∫⁻ t in Set.Icc (0 : ℝ) 1, g (t : UnitAddCircle) := by
  have hmap1 : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).map
      (fun t : ℝ ↦ (t : UnitAddCircle)) = volume := by
    simpa [div_one] using bourgainDemeterMap_restrict_Icc_unitAddCircle_mul zero_lt_one 1
  rw [← lintegral_map hg (by fun_prop), bourgainDemeterMap_restrict_Icc_unitAddCircle_mul hL M,
    lintegral_smul_measure, smul_eq_mul, ← hmap1, lintegral_map hg (by fun_prop)]

/-- Lebesgue integral over $\prod_{i=1}^m [0, M_i L_i]$ of a measurable torus observable
$G : \mathbb{T}^m \to [0, \infty]$ pulled back along $x_i \mapsto x_i / L_i$ equals
$\prod_{i=1}^m (M_i L_i)$ times $\int_{\mathbb{T}^m} G$. -/
theorem bourgainDemeterLintegral_euclidBox_toUnitAddTorus {m : ℕ} {L : Fin m → ℝ}
    (hL : ∀ i, 0 < L i) (M : Fin m → ℕ) {G : UnitAddTorus (Fin m) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x in {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) ((M i : ℝ) * L i)},
      G (toUnitAddTorus (WithLp.toLp 2 fun i ↦ x i / L i))) =
      (∏ i : Fin m, ENNReal.ofReal ((M i : ℝ) * L i)) * ∫⁻ z : UnitAddTorus (Fin m), G z := by
  rw [← lintegral_map hG (measurable_toUnitAddTorus_div L),
    bourgainDemeterMap_restrict_euclidBox_toUnitAddTorus hL M, lintegral_smul_measure, smul_eq_mul]

/-- Shear-invariance lower bound: the $L^p$ Lebesgue integral of a continuous profile $G$ on
$\mathbb{R}^d$ dominates its integral over the sheared box $\{(v' - 2 v_d \xi_0, v_d) :
(v', v_d) \in [0, L]^d\}$. -/
theorem bourgainDemeterLintegral_shear_box_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (G : EuclideanSpace ℝ (Fin d) → ℂ) (hG : Continuous G)
    (ξ₀ : EuclideanSpace ℝ (Fin (d - 1))) (L : ℝ) :
    (∫⁻ vd in Set.Icc (0 : ℝ) L,
      ∫⁻ v' in {v' : EuclideanSpace ℝ (Fin (d - 1)) | ∀ i, v' i ∈ Set.Icc (0 : ℝ) L},
        ENNReal.ofReal (‖G (euclidSnoc (v' - (2 * vd) • ξ₀) vd)‖ ^ p)) ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖G y‖ ^ p) := by
  have hmp := bourgainDemeterMeasurePreserving_euclidSnoc (d := d) (by omega)
  have hmG : Measurable fun y ↦ ENNReal.ofReal (‖G y‖ ^ p) := by fun_prop
  have hmP : Measurable fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
      ENNReal.ofReal (‖G (euclidSnoc q.1 q.2)‖ ^ p) := hmG.comp hmp.measurable
  rw [← hmp.lintegral_comp hmG, MeasureTheory.lintegral_prod_symm _ hmP.aemeasurable]
  refine (lintegral_mono fun vd ↦ ?_).trans (setLIntegral_le_lintegral (Set.Icc 0 L) _)
  rw [← lintegral_sub_right_eq_self
    (fun y' : EuclideanSpace ℝ (Fin (d - 1)) ↦ ENNReal.ofReal (‖G (euclidSnoc y' vd)‖ ^ p))
    ((2 * vd) • ξ₀)]
  exact setLIntegral_le_lintegral _ _

/-- Character orthogonality on $\mathbb{T}^k$: the $2s$-th moment of a finite exponential sum
$\sum_{a \in S} e^{2\pi i \langle \gamma(a), z \rangle}$ equals the number of pairs of $s$-tuples
in $S^s \times S^s$ with equal sum of frequencies. -/
theorem bourgainDemeterIntegral_norm_pow_two_mul_mFourier_sum {α : Type*} {k s : ℕ}
    (S : Finset α) (γ : α → Fin k → ℤ) :
    (∫ z : UnitAddTorus (Fin k), ‖∑ a ∈ S, UnitAddTorus.mFourier (γ a) z‖ ^ (2 * s)) =
      ((((Fintype.piFinset fun _ : Fin s ↦ S) ×ˢ (Fintype.piFinset fun _ : Fin s ↦ S)).filter
        fun p ↦ ∑ i : Fin s, γ (p.1 i) = ∑ i : Fin s, γ (p.2 i)).card : ℝ) := by
  classical
  let P := Fintype.piFinset fun _ : Fin s ↦ S
  have hprod_mF : ∀ (r : ℕ) (n : Fin r → Fin k → ℤ) (z : UnitAddTorus (Fin k)),
      ∏ i : Fin r, UnitAddTorus.mFourier (n i) z =
        UnitAddTorus.mFourier (∑ i : Fin r, n i) z := fun r ↦ by
    induction r with
    | zero => intro _ _; simp [UnitAddTorus.mFourier_zero]
    | succ _ ih =>
      intro _ _; rw [Fin.prod_univ_succ, Fin.sum_univ_succ, UnitAddTorus.mFourier_add, ih]
  have hpow : ∀ (f : α → ℂ), (∑ a ∈ S, f a) ^ s = ∑ x ∈ P, ∏ i : Fin s, f (x i) := fun f ↦ by
    rw [show (∑ a ∈ S, f a) ^ s = ∏ _ : Fin s, ∑ a ∈ S, f a by simp, Finset.prod_univ_sum]
  have hexpand : ∀ z : UnitAddTorus (Fin k),
      ((‖∑ a ∈ S, UnitAddTorus.mFourier (γ a) z‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ p ∈ P ×ˢ P, UnitAddTorus.mFourier
          ((∑ i : Fin s, γ (p.1 i)) - (∑ i : Fin s, γ (p.2 i))) z := fun z ↦ by
    rw [show ((‖∑ a ∈ S, UnitAddTorus.mFourier (γ a) z‖ ^ (2 * s) : ℝ) : ℂ) =
        (∑ a ∈ S, UnitAddTorus.mFourier (γ a) z) ^ s *
          (∑ a ∈ S, UnitAddTorus.mFourier (-γ a) z) ^ s by
      rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow, map_sum]
      simp_rw [← UnitAddTorus.mFourier_neg], hpow, hpow, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [hprod_mF, hprod_mF, ← UnitAddTorus.mFourier_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hf : Integrable (fun z : UnitAddTorus (Fin k) ↦
      ‖∑ a ∈ S, UnitAddTorus.mFourier (γ a) z‖ ^ (2 * s)) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  refine Complex.ofReal_inj.mp ?_
  calc ((∫ z : UnitAddTorus (Fin k), ‖∑ a ∈ S, UnitAddTorus.mFourier (γ a) z‖ ^ (2 * s) : ℝ) : ℂ)
      = ∫ z : UnitAddTorus (Fin k),
          ((‖∑ a ∈ S, UnitAddTorus.mFourier (γ a) z‖ ^ (2 * s) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hf).symm
    _ = ∑ p ∈ P ×ˢ P, ∫ z : UnitAddTorus (Fin k), UnitAddTorus.mFourier
          ((∑ i : Fin s, γ (p.1 i)) - (∑ i : Fin s, γ (p.2 i))) z := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hexpand), integral_finsetSum _ fun _ _ ↦
          (UnitAddTorus.mFourier _).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)]
    _ = ((((Fintype.piFinset fun _ : Fin s ↦ S) ×ˢ (Fintype.piFinset fun _ : Fin s ↦ S)).filter
          fun p ↦ ∑ i : Fin s, γ (p.1 i) = ∑ i : Fin s, γ (p.2 i)).card : ℂ) := by
        simp_rw [TauCeti.UnitAddTorus.integral_mFourier, sub_eq_zero]; rw [Finset.sum_boole]

/-- Iterated Lebesgue integral over $[0, R]^m \times [0, R]$ of a measurable space-time torus
observable $U : \mathbb{T}^m \times \mathbb{T} \to [0, \infty]$ pulled back along
$(v' / L_1, v_d / L_2)$ with $M_1 L_1 = M_2 L_2 = R$ equals $R^{m+1}$ times its integral over
$\mathbb{T}^m \times [0, 1]$. -/
theorem bourgainDemeterLintegral_box_prod_Icc_unitAddCircle {m : ℕ} {L₁ L₂ R : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {M₁ M₂ : ℕ}
    (hR₁ : (M₁ : ℝ) * L₁ = R) (hR₂ : (M₂ : ℝ) * L₂ = R)
    {U : UnitAddTorus (Fin m) → UnitAddCircle → ℝ≥0∞}
    (hU : Measurable (Function.uncurry U)) :
    (∫⁻ vd in Set.Icc (0 : ℝ) R,
      ∫⁻ v' in {v' : EuclideanSpace ℝ (Fin m) | ∀ i, v' i ∈ Set.Icc (0 : ℝ) R},
        U (toUnitAddTorus (WithLp.toLp 2 fun i ↦ v' i / L₁)) ((vd / L₂ : ℝ) : UnitAddCircle)) =
      ENNReal.ofReal (R ^ (m + 1)) *
        ∫⁻ z : UnitAddTorus (Fin m) × ℝ, U z.1 (z.2 : UnitAddCircle)
          ∂(volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hR_nn : 0 ≤ R := hR₂ ▸ mul_nonneg (Nat.cast_nonneg _) hL₂.le
  subst hR₂
  have hmS : Measurable (fun s : UnitAddCircle ↦ ∫⁻ x' : UnitAddTorus (Fin m), U x' s) :=
    hU.lintegral_prod_left'
  have hinner : ∀ vd : ℝ,
      (∫⁻ v' in {v' : EuclideanSpace ℝ (Fin m) | ∀ i, v' i ∈ Set.Icc (0 : ℝ) ((M₂ : ℝ) * L₂)},
        U (toUnitAddTorus (WithLp.toLp 2 fun i ↦ v' i / L₁)) ((vd / L₂ : ℝ) : UnitAddCircle)) =
      ENNReal.ofReal (((M₂ : ℝ) * L₂) ^ m) *
        ∫⁻ x' : UnitAddTorus (Fin m), U x' ((vd / L₂ : ℝ) : UnitAddCircle) := fun vd ↦ by
    have hgs : Measurable (fun x' : UnitAddTorus (Fin m) ↦ U x' ((vd / L₂ : ℝ) : UnitAddCircle)) :=
      hU.comp (measurable_id.prodMk measurable_const)
    rw [show {v' : EuclideanSpace ℝ (Fin m) | ∀ i, v' i ∈ Set.Icc (0 : ℝ) ((M₂ : ℝ) * L₂)} =
        {v' : EuclideanSpace ℝ (Fin m) | ∀ i, v' i ∈ Set.Icc (0 : ℝ) ((M₁ : ℝ) * L₁)} by
        simp only [hR₁],
      bourgainDemeterLintegral_euclidBox_toUnitAddTorus (fun _ ↦ hL₁) (fun _ ↦ M₁) hgs]
    simp_rw [hR₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hR_nn]
  have hqP : Measurable fun z : UnitAddTorus (Fin m) × ℝ ↦ U z.1 (z.2 : UnitAddCircle) :=
    hU.comp (measurable_fst.prodMk ((@QuotientAddGroup.continuous_mk ℝ _ _ _).measurable.comp
      measurable_snd))
  rw [lintegral_congr hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    bourgainDemeterLintegral_Icc_unitAddCircle_mul hL₂ M₂ hmS, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hR_nn m), ← pow_succ,
    MeasureTheory.lintegral_prod_symm _ hqP.aemeasurable]

/-- Nonnegative box integral bounded by the global $L^r$ norm power of a dominating Schwartz
profile on $\mathbb{R}^k$. -/
theorem bourgainDemeterBoxIntegral_le_eLpNorm_pow {k r : ℕ} (hr : 1 ≤ r) {R : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (H : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hpt : ∀ x ∈ {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) R}, f x ≤ ‖H x‖ ^ r) :
    (∫ x in {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) R}, f x) ≤
      (eLpNorm (H : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal (r : ℝ)) volume).toReal ^ r := by
  let box : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) R}
  have hmeas : MeasurableSet box :=
    (show box = ⋂ j : Fin k, (EuclideanSpace.proj j) ⁻¹' Set.Icc (0 : ℝ) R by ext x; simp [box]) ▸
      MeasurableSet.iInter fun j ↦
        measurableSet_Icc.preimage (EuclideanSpace.proj j).continuous.measurable
  by_cases hint : IntegrableOn f box volume
  · have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hpow : (eLpNorm (H : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal (r : ℝ)) volume) ^ r =
        ∫⁻ x, ENNReal.ofReal (‖H x‖ ^ r) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
        ENNReal.ofReal_ne_top H.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← Real.rpow_natCast,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
    have hle := ENNReal.toReal_mono
      (ENNReal.pow_ne_top (H.memLp (ENNReal.ofReal (r : ℝ))
        (ENNReal.ofReal_pos.mpr hr0).ne' volume).eLpNorm_lt_top.ne)
      ((ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf_nn)).trans_le
        (((setLIntegral_mono' hmeas fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx)).trans
          (setLIntegral_le_lintegral box _)).trans_eq hpow.symm))
    rwa [ENNReal.toReal_ofReal (integral_nonneg hf_nn), ENNReal.toReal_pow] at hle
  · rw [integral_undef hint]; positivity

/-- Pointwise Galilean shear domination on $[0, \delta^{-1}]^d$ for a paraboloid wave-packet sum
centered at $(2N)^{-1} n + (8N)^{-1} \mathbf{1}$. -/
theorem bourgainDemeterShearWavePacket_norm_ge {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {r : ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ} (hΦ : BourgainDemeterIsFreqEnvelope d r Φ)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset (Fin (d - 1) → ℤ)) (a : (Fin (d - 1) → ℤ) → ℂ)
    {vd : ℝ} (hvd : vd ∈ Set.Icc (0 : ℝ) δ⁻¹)
    {v' : EuclideanSpace ℝ (Fin (d - 1))} (hv' : ∀ i, v' i ∈ Set.Icc (0 : ℝ) δ⁻¹) :
    ‖∑ n ∈ S, a n * UnitAddTorus.mFourier n
        (toUnitAddTorus (WithLp.toLp 2 fun i ↦ v' i / (2 * (N : ℝ)))) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((vd / (4 * (N : ℝ) ^ 2)) * ‖intModeToEuclid n‖ ^ 2 : ℝ) : ℂ))‖ ≤
      ‖(∑ n ∈ S, a n • bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ
        (euclidSnoc
          (WithLp.toLp 2 fun i ↦ (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ)))
          (‖(WithLp.toLp 2 fun i : Fin (d - 1) ↦
            (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ)))‖ ^ 2)) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (euclidSnoc (v' - (2 * vd) •
          (WithLp.toLp 2 fun _ : Fin (d - 1) ↦ 1 / (8 * (N : ℝ)))) vd)‖ := by
  have hd_pos : 0 < d := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let ξ₀ : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun _ ↦ 1 / (8 * (N : ℝ))
  let ξ : (Fin (d - 1) → ℤ) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun n ↦ WithLp.toLp 2 fun i ↦ (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ))
  let y : EuclideanSpace ℝ (Fin d) := euclidSnoc (v' - (2 * vd) • ξ₀) vd
  have hy_cube : δ • y ∈ unitFreqCube d := by
    intro j
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; dsimp only [y]; rw [euclidSnoc_apply]
    split_ifs with hj
    · have hvj := hv' ⟨j.val, hj⟩
      rw [show (v' - (2 * vd) • ξ₀) ⟨j.val, hj⟩ = v' ⟨j.val, hj⟩ - vd / (4 * (N : ℝ)) by
        simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ξ₀]
        field_simp [hN0.ne']; ring]
      have h1 : δ * vd ≤ 1 := by
        simpa [mul_inv_cancel₀ hδ.ne'] using mul_le_mul_of_nonneg_left hvd.2 hδ.le
      have hvd_le : δ * (vd / (4 * (N : ℝ))) ≤ 1 / (4 * (N : ℝ)) :=
        (by ring : δ * (vd / (4 * (N : ℝ))) = (δ * vd) / (4 * (N : ℝ))) ▸
          div_le_div_of_nonneg_right h1 (by positivity)
      have h14 : 1 / (4 * (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hvj_le : δ * v' ⟨j.val, hj⟩ ≤ 1 := by
        simpa [mul_inv_cancel₀ hδ.ne'] using mul_le_mul_of_nonneg_left hvj.2 hδ.le
      exact ⟨by linarith [mul_nonneg hδ.le hvj.1],
        by linarith [mul_nonneg hδ.le (div_nonneg hvd.1 (by positivity : (0 : ℝ) ≤ 4 * N))]⟩
    · exact ⟨by linarith [mul_nonneg hδ.le hvd.1],
        by simpa [mul_inv_cancel₀ hδ.ne'] using mul_le_mul_of_nonneg_left hvd.2 hδ.le⟩
  have hG_eq : (∑ n ∈ S, a n • bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ
      (euclidSnoc (ξ n) (‖ξ n‖ ^ 2)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y =
      (∑ n ∈ S, a n * UnitAddTorus.mFourier n (toUnitAddTorus ((2 * (N : ℝ))⁻¹ • v')) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((vd / (4 * (N : ℝ) ^ 2)) * ‖intModeToEuclid n‖ ^ 2 : ℝ) : ℂ))) *
      (Complex.exp (2 * Real.pi * Complex.I *
        ((inner ℝ ξ₀ v' - vd * ‖ξ₀‖ ^ 2 : ℝ) : ℂ)) * 𝓕⁻ Φ (δ • y)) := by
    rw [sum_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_apply, smul_eq_mul, bourgainDemeterWavePacket_apply]
    have hphase : inner ℝ (euclidSnoc (ξ n) (‖ξ n‖ ^ 2)) y =
        inner ℝ (intModeToEuclid n) ((2 * (N : ℝ))⁻¹ • v') +
          (vd / (4 * (N : ℝ) ^ 2)) * ‖intModeToEuclid n‖ ^ 2 +
          (inner ℝ ξ₀ v' - vd * ‖ξ₀‖ ^ 2) := by
      have hsnoc' : inner ℝ (euclidSnoc (ξ n) (‖ξ n‖ ^ 2)) y =
          inner ℝ (ξ n) (v' - (2 * vd) • ξ₀) + vd * ‖ξ n‖ ^ 2 := by
        simpa [WithLp.prod_inner_apply, y] using (bourgainDemeterEuclidSnocLIE hd_pos).inner_map_map
          (WithLp.toLp 2 (ξ n, ‖ξ n‖ ^ 2)) (WithLp.toLp 2 (v' - (2 * vd) • ξ₀, vd))
      rw [hsnoc', show ξ n = (2 * (N : ℝ))⁻¹ • intModeToEuclid n + ξ₀ by
        ext i; simp [ξ, ξ₀, div_eq_inv_mul], norm_add_sq_real]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * N)),
        mul_pow, real_inner_self_eq_norm_sq]
      field_simp [hN0.ne']; ring
    have hmF : UnitAddTorus.mFourier n (toUnitAddTorus ((2 * (N : ℝ))⁻¹ • v')) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((inner ℝ (intModeToEuclid n) ((2 * (N : ℝ))⁻¹ • v') : ℝ) : ℂ)) := by
      have hneg := mFourier_neg_toUnitAddTorus (-n) ((2 * (N : ℝ))⁻¹ • v')
      rw [neg_neg, intModeToEuclid_neg, inner_neg_left, Complex.ofReal_neg] at hneg
      rw [hneg]; congr 1; ring
    rw [hphase, hmF]; push_cast; rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]; ring
  change _ ≤ ‖(∑ n ∈ S, a n • bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ
    (euclidSnoc (ξ n) (‖ξ n‖ ^ 2)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y‖
  rw [show WithLp.toLp 2 (fun i ↦ v' i / (2 * (N : ℝ))) = (2 * (N : ℝ))⁻¹ • v' by
      ext i; simp [div_eq_inv_mul],
    hG_eq, norm_mul, norm_mul,
    show ‖Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ ξ₀ v' - vd * ‖ξ₀‖ ^ 2 : ℝ) : ℂ))‖ = 1 by
      rw [show 2 * Real.pi * Complex.I * ((inner ℝ ξ₀ v' - vd * ‖ξ₀‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * (inner ℝ ξ₀ v' - vd * ‖ξ₀‖ ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I], one_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hΦ.one_le_norm_fourierInv _ hy_cube)

end TorusShearAndOrthogonality

end MeasureTheory
