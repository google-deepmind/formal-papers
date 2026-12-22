module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.SetTheory.Descriptive.BorelHierarchy

import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Dynamics.Ergodic.ConservativeRecurrence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Boundary Analytic Extension and Unrestricted Disk Limits of Inner and Blaschke Elements

This module develops boundary limit and analytic continuation theory on the unit circle
$\partial \mathbb{D} = S(0, 1) \subset \mathbb{C}$ for general planar functions and for inner and
Blaschke elements of $H^\infty_b(B(0, 1))$ under standard Lean axioms.

We formulate finite radial limits (`Complex.HasFiniteRadialLimitAt`), unrestricted approach limits
from the open unit disk (`Complex.HasUnrestrictedDiskLimitAt`), and analytic continuation across
boundary subsets (`Complex.ExtendsAnalyticallyAcross`), prove that the unit-circle unrestricted
divergence locus belongs to $\boldsymbol{\Sigma}^0_2(\mathbb{C})$ ($F_\sigma$), show that every
unrestricted disk limit of an inner element is unimodular, and prove Hoffman's theorem
characterizing analytic continuation and unrestricted disk limits of Blaschke elements via the
closure of `Complex.blaschkeElementZeros`.

## Main declarations

- **Finite radial and unrestricted disk limits**:
  `Complex.HasFiniteRadialLimitAt`, `Complex.hasRadialBoundaryLimitAt_iff_hasFiniteRadialLimitAt`,
  `Complex.HasUnrestrictedDiskLimitAt`,
  `Complex.HasUnrestrictedDiskLimitAt.hasFiniteRadialLimitAt`,
  `Complex.isBoldfaceSigma0_two_not_exists_hasUnrestrictedDiskLimitAt`,
  `Complex.isBoldfaceSigma0_two_of_no_radial_and_compl_unrestricted`.
- **Analytic continuation and Hoffman's Blaschke extension theorem**:
  `Complex.ExtendsAnalyticallyAcross`, `Complex.blaschkeElementZeros`,
  `Complex.IsInnerElement.norm_eq_one_of_hasUnrestrictedDiskLimitAt`,
  `Complex.IsBlaschkeElement.extendsAnalyticallyAcross_of_disjoint_closure_zeros`,
  `Complex.IsBlaschkeElement.extendsAnalyticallyAcross_compl_closure_zeros`,
  `Complex.IsBlaschkeElement.exists_hasUnrestrictedDiskLimitAt_iff_notMem_closure`,
  `Complex.IsBlaschkeElement.extendsAnalyticallyAcross_singleton_iff_notMem_closure`.

## References

* Arthur Danielyan, Spyros Pasias, *On a boundary property of Blaschke products*,
  arXiv:2110.10297 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Finite radial limits on $\mathbb{C}$ -/

/-- A planar map $f : \mathbb{C} \to \mathbb{C}$ has *finite radial limit* $L \in \mathbb{C}$ at
$\zeta \in \mathbb{C}$ if $f(r \zeta) \to L$ as $r \to 1^-$. -/
def HasFiniteRadialLimitAt (f : ℂ → ℂ) (ζ : ℂ) (L : ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 L)

/-- Explicit propositional formula for `Complex.HasFiniteRadialLimitAt`. -/
theorem hasFiniteRadialLimitAt_def (f : ℂ → ℂ) (ζ L : ℂ) :
    HasFiniteRadialLimitAt f ζ L =
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by rfl

/-- Definitional characterization of `Complex.HasFiniteRadialLimitAt`. -/
@[simp, grind =] theorem hasFiniteRadialLimitAt_iff {f : ℂ → ℂ} {ζ L : ℂ} :
    HasFiniteRadialLimitAt f ζ L ↔
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by rfl

/-- Finite radial limits at any point $\zeta \in \mathbb{C}$ are unique. -/
theorem HasFiniteRadialLimitAt.unique {f : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (h₁ : HasFiniteRadialLimitAt f ζ L₁) (h₂ : HasFiniteRadialLimitAt f ζ L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- At any $\zeta \in S(0, 1)$, `Complex.HasFiniteRadialLimitAt` depends only on the values of
the map inside the open unit disk $B(0, 1)$. -/
theorem HasFiniteRadialLimitAt.congr_ball {f g : ℂ → ℂ} {ζ L : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hEq : EqOn f g (ball (0 : ℂ) 1))
    (hf : HasFiniteRadialLimitAt f ζ L) : HasFiniteRadialLimitAt g ζ L := by
  rw [hasFiniteRadialLimitAt_iff] at hf ⊢
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  apply hEq
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
    mem_sphere_zero_iff_norm.mp hζ, mul_one]
  exact hr.2

/-- Constant functions have finite radial limit equal to their constant value. -/
theorem HasFiniteRadialLimitAt.const (ζ L : ℂ) :
    HasFiniteRadialLimitAt (fun _ : ℂ ↦ L) ζ L := tendsto_const_nhds

/-- Pointwise sums preserve finite radial limits. -/
theorem HasFiniteRadialLimitAt.add {f g : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hf : HasFiniteRadialLimitAt f ζ L₁) (hg : HasFiniteRadialLimitAt g ζ L₂) :
    HasFiniteRadialLimitAt (fun z ↦ f z + g z) ζ (L₁ + L₂) := Tendsto.add hf hg

/-- Pointwise differences preserve finite radial limits. -/
theorem HasFiniteRadialLimitAt.sub {f g : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hf : HasFiniteRadialLimitAt f ζ L₁) (hg : HasFiniteRadialLimitAt g ζ L₂) :
    HasFiniteRadialLimitAt (fun z ↦ f z - g z) ζ (L₁ - L₂) := Tendsto.sub hf hg

/-- Pointwise products preserve finite radial limits. -/
theorem HasFiniteRadialLimitAt.mul {f g : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hf : HasFiniteRadialLimitAt f ζ L₁) (hg : HasFiniteRadialLimitAt g ζ L₂) :
    HasFiniteRadialLimitAt (fun z ↦ f z * g z) ζ (L₁ * L₂) := Tendsto.mul hf hg

/-- Scalar multiples preserve finite radial limits. -/
theorem HasFiniteRadialLimitAt.smul (c : ℂ) {f : ℂ → ℂ} {ζ L : ℂ}
    (hf : HasFiniteRadialLimitAt f ζ L) :
    HasFiniteRadialLimitAt (c • f) ζ (c * L) := tendsto_const_nhds.mul hf

/-- If $f - g$ has radial limit $0$ at $\zeta$, then $f$ and $g$ have the exact same finite
radial limits at $\zeta$. -/
theorem hasFiniteRadialLimitAt_sub_zero_iff {f g : ℂ → ℂ} {ζ L : ℂ}
    (hdiff : HasFiniteRadialLimitAt (fun z ↦ f z - g z) ζ 0) :
    HasFiniteRadialLimitAt f ζ L ↔ HasFiniteRadialLimitAt g ζ L :=
  ⟨fun hf ↦ by simpa [sub_sub_cancel] using hf.sub hdiff,
    fun hg ↦ by simpa [sub_add_cancel] using hdiff.add hg⟩

/-- If $f - g$ has radial limit $0$ at $\zeta$ and $g$ has no finite radial limit at $\zeta$,
then $f$ also has no finite radial limit at $\zeta$. -/
theorem not_exists_hasFiniteRadialLimitAt_of_sub_zero {f g : ℂ → ℂ} {ζ : ℂ}
    (hdiff : HasFiniteRadialLimitAt (fun z ↦ f z - g z) ζ 0)
    (hg : ¬ ∃ L : ℂ, HasFiniteRadialLimitAt g ζ L) :
    ¬ ∃ L : ℂ, HasFiniteRadialLimitAt f ζ L :=
  fun ⟨L, hf⟩ ↦ hg ⟨L, (hasFiniteRadialLimitAt_sub_zero_iff hdiff).mp hf⟩

/-- Equivalence between `Complex.HasRadialBoundaryLimitAt` on `UnitAddCircle` for bundled
$H^\infty_b(B(0, 1))$ elements and `Complex.HasFiniteRadialLimitAt` on the unit circle. -/
theorem hasRadialBoundaryLimitAt_iff_hasFiniteRadialLimitAt
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {t : UnitAddCircle} {L : ℂ} :
    HasRadialBoundaryLimitAt f t L ↔
      HasFiniteRadialLimitAt (bcfZeroExtend f.val) (AddCircle.toCircle t : ℂ) L := by
  rw [hasRadialBoundaryLimitAt_iff, hasFiniteRadialLimitAt_iff]

/-! ### Unrestricted boundary limits from the open unit disk -/

/-- A planar map $f : \mathbb{C} \to \mathbb{C}$ has *unrestricted disk limit* $L \in \mathbb{C}$
at $\zeta \in \mathbb{C}$ if $f(z) \to L$ as $z \to \zeta$ within $B(0, 1)$. -/
def HasUnrestrictedDiskLimitAt (f : ℂ → ℂ) (ζ : ℂ) (L : ℂ) : Prop :=
  Tendsto f (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 L)

/-- Explicit propositional formula for `Complex.HasUnrestrictedDiskLimitAt`. -/
theorem hasUnrestrictedDiskLimitAt_def (f : ℂ → ℂ) (ζ L : ℂ) :
    HasUnrestrictedDiskLimitAt f ζ L = Tendsto f (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 L) := by rfl

/-- Definitional characterization of `Complex.HasUnrestrictedDiskLimitAt`. -/
@[simp, grind =] theorem hasUnrestrictedDiskLimitAt_iff {f : ℂ → ℂ} {ζ L : ℂ} :
    HasUnrestrictedDiskLimitAt f ζ L ↔ Tendsto f (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 L) := by rfl

private lemma nhdsWithin_ball_neBot_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]
  exact sphere_subset_closedBall hζ

/-- At any boundary point $\zeta \in S(0, 1)$, unrestricted disk limits are unique. -/
theorem HasUnrestrictedDiskLimitAt.unique {f : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (h₁ : HasUnrestrictedDiskLimitAt f ζ L₁) (h₂ : HasUnrestrictedDiskLimitAt f ζ L₂) :
    L₁ = L₂ := by
  have := nhdsWithin_ball_neBot_of_mem_sphere hζ
  exact tendsto_nhds_unique h₁ h₂

/-- `Complex.HasUnrestrictedDiskLimitAt` depends only on the restriction of $f$ to $B(0, 1)$. -/
theorem HasUnrestrictedDiskLimitAt.congr_ball {f g : ℂ → ℂ} {ζ L : ℂ}
    (hEq : EqOn f g (ball (0 : ℂ) 1)) (hf : HasUnrestrictedDiskLimitAt f ζ L) :
    HasUnrestrictedDiskLimitAt g ζ L := by
  rw [hasUnrestrictedDiskLimitAt_iff] at hf ⊢
  exact hf.congr' (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hEq))

/-- Every unrestricted disk limit at $\zeta \in S(0, 1)$ implies the same finite radial limit at
$\zeta$. -/
theorem HasUnrestrictedDiskLimitAt.hasFiniteRadialLimitAt {f : ℂ → ℂ} {ζ L : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (h : HasUnrestrictedDiskLimitAt f ζ L) :
    HasFiniteRadialLimitAt f ζ L := by
  rw [hasFiniteRadialLimitAt_iff]
  have hγ_cont : Continuous (fun r : ℝ ↦ (r : ℂ) * ζ) :=
    Complex.continuous_ofReal.mul continuous_const
  refine h.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using (hγ_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      mem_sphere_zero_iff_norm.mp hζ, mul_one]
    exact hr.2

/-- Continuity within any superset $U \supseteq B(0, 1)$ at $\zeta$ yields the unrestricted disk
limit $f(\zeta)$ at $\zeta$. -/
theorem hasUnrestrictedDiskLimitAt_of_continuousWithinAt {f : ℂ → ℂ} {U : Set ℂ} {ζ : ℂ}
    (hsub : ball (0 : ℂ) 1 ⊆ U) (hc : ContinuousWithinAt f U ζ) :
    HasUnrestrictedDiskLimitAt f ζ (f ζ) := hc.mono hsub

/-- Continuity at $\zeta$ yields the unrestricted disk limit $f(\zeta)$ at $\zeta$. -/
theorem hasUnrestrictedDiskLimitAt_of_continuousAt {f : ℂ → ℂ} {ζ : ℂ}
    (hc : ContinuousAt f ζ) : HasUnrestrictedDiskLimitAt f ζ (f ζ) :=
  hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Constant functions have unrestricted disk limit equal to their constant value. -/
theorem HasUnrestrictedDiskLimitAt.const (ζ L : ℂ) :
    HasUnrestrictedDiskLimitAt (fun _ : ℂ ↦ L) ζ L := tendsto_const_nhds

/-- Pointwise sums preserve unrestricted disk limits. -/
theorem HasUnrestrictedDiskLimitAt.add {f g : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hf : HasUnrestrictedDiskLimitAt f ζ L₁) (hg : HasUnrestrictedDiskLimitAt g ζ L₂) :
    HasUnrestrictedDiskLimitAt (fun z ↦ f z + g z) ζ (L₁ + L₂) := Tendsto.add hf hg

/-- Pointwise differences preserve unrestricted disk limits. -/
theorem HasUnrestrictedDiskLimitAt.sub {f g : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hf : HasUnrestrictedDiskLimitAt f ζ L₁) (hg : HasUnrestrictedDiskLimitAt g ζ L₂) :
    HasUnrestrictedDiskLimitAt (fun z ↦ f z - g z) ζ (L₁ - L₂) := Tendsto.sub hf hg

/-- Pointwise products preserve unrestricted disk limits. -/
theorem HasUnrestrictedDiskLimitAt.mul {f g : ℂ → ℂ} {ζ L₁ L₂ : ℂ}
    (hf : HasUnrestrictedDiskLimitAt f ζ L₁) (hg : HasUnrestrictedDiskLimitAt g ζ L₂) :
    HasUnrestrictedDiskLimitAt (fun z ↦ f z * g z) ζ (L₁ * L₂) := Tendsto.mul hf hg

/-- Scalar multiples preserve unrestricted disk limits. -/
theorem HasUnrestrictedDiskLimitAt.smul (c : ℂ) {f : ℂ → ℂ} {ζ L : ℂ}
    (hf : HasUnrestrictedDiskLimitAt f ζ L) :
    HasUnrestrictedDiskLimitAt (c • f) ζ (c * L) := tendsto_const_nhds.mul hf

/-! ### $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) structure of the unrestricted divergence locus -/

private def diskOscOpen (f : ℂ → ℂ) (k : ℕ) : Set ℂ :=
  {ζ : ℂ | ∃ δ > 0, ∀ z₁ ∈ ball (0 : ℂ) 1 ∩ ball ζ δ,
    ∀ z₂ ∈ ball (0 : ℂ) 1 ∩ ball ζ δ, dist (f z₁) (f z₂) < 1 / ((k : ℝ) + 1)}

private lemma isOpen_diskOscOpen (f : ℂ → ℂ) (k : ℕ) : IsOpen (diskOscOpen f k) := by
  rw [Metric.isOpen_iff]
  rintro ζ ⟨δ, hδ, hosc⟩
  refine ⟨δ / 2, half_pos hδ, fun ζ' hζ' ↦ ⟨δ / 2, half_pos hδ, ?_⟩⟩
  have hsub : ball (0 : ℂ) 1 ∩ ball ζ' (δ / 2) ⊆ ball (0 : ℂ) 1 ∩ ball ζ δ := by
    rintro z ⟨hz0, hz'⟩
    exact ⟨hz0, mem_ball.mpr ((dist_triangle z ζ' ζ).trans_lt
      ((add_lt_add (mem_ball.mp hz') (mem_ball.mp hζ')).trans_eq (add_halves δ)))⟩
  exact fun z₁ hz₁ z₂ hz₂ ↦ hosc z₁ (hsub hz₁) z₂ (hsub hz₂)

private lemma exists_hasUnrestrictedDiskLimitAt_iff_forall_mem_diskOscOpen
    (f : ℂ → ℂ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L) ↔ ∀ k : ℕ, ζ ∈ diskOscOpen f k := by
  constructor
  · rintro ⟨L, hL⟩ k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hε : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨δ, hδ, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL _ hε
    refine ⟨δ, hδ, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    calc dist (f z₁) (f z₂) ≤ dist (f z₁) L + dist L (f z₂) := dist_triangle _ _ _
      _ = dist (f z₁) L + dist (f z₂) L := by rw [dist_comm L]
      _ < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) :=
          add_lt_add (hdist hz₁.1 (mem_ball.mp hz₁.2)) (hdist hz₂.1 (mem_ball.mp hz₂.2))
      _ = 1 / ((k : ℝ) + 1) := by
          rw [← add_div, div_eq_div_iff (mul_ne_zero two_ne_zero hpos.ne') hpos.ne']
          ring
  · intro hk
    have hne : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := nhdsWithin_ball_neBot_of_mem_sphere hζ
    have hcauchy : Cauchy (Filter.map f (𝓝[ball (0 : ℂ) 1] ζ)) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
      obtain ⟨δ, hδ, hosc⟩ := hk k
      refine ⟨f '' (ball (0 : ℂ) 1 ∩ ball ζ δ),
        Filter.image_mem_map (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ hδ))), ?_⟩
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      exact (hosc z₁ hz₁ z₂ hz₂).trans hkε
    exact cauchy_map_iff_exists_tendsto.mp hcauchy

/-- For any function $f : \mathbb{C} \to \mathbb{C}$, the set of boundary points on $S(0, 1)$ at
which $f$ fails to possess an unrestricted disk limit belongs to
$\boldsymbol{\Sigma}^0_2(\mathbb{C})$ (i.e. is an $F_\sigma$ subset of $\mathbb{C}$). -/
theorem isBoldfaceSigma0_two_not_exists_hasUnrestrictedDiskLimitAt (f : ℂ → ℂ) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2
      {ζ : ℂ | ζ ∈ sphere (0 : ℂ) 1 ∧ ¬ ∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L} := by
  rw [PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun k ↦ sphere (0 : ℂ) 1 ∩ (diskOscOpen f k)ᶜ,
    fun k ↦ isClosed_sphere.inter (isOpen_diskOscOpen f k).isClosed_compl, ?_⟩
  ext ζ
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨hζ, hnot⟩
    rw [exists_hasUnrestrictedDiskLimitAt_iff_forall_mem_diskOscOpen f hζ, not_forall] at hnot
    obtain ⟨k, hk⟩ := hnot
    exact ⟨k, hζ, hk⟩
  · rintro ⟨k, hζ, hk⟩
    exact ⟨hζ, fun hex ↦
      hk ((exists_hasUnrestrictedDiskLimitAt_iff_forall_mem_diskOscOpen f hζ).mp hex k)⟩

/-- If $E \subseteq S(0, 1)$ is the exact boundary set on which $f$ lacks an unrestricted disk
limit, then $E \in \boldsymbol{\Sigma}^0_2(\mathbb{C})$. -/
theorem isBoldfaceSigma0_two_of_compl_hasUnrestrictedDiskLimitAt {f : ℂ → ℂ} {E : Set ℂ}
    (hE : E ⊆ sphere (0 : ℂ) 1)
    (hno : ∀ ζ ∈ E, ¬ ∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L)
    (hcompl : ∀ ζ ∈ sphere (0 : ℂ) 1 \ E, ∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 E := by
  have hEq :
      E = {ζ : ℂ | ζ ∈ sphere (0 : ℂ) 1 ∧ ¬ ∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L} := by
    ext ζ
    refine ⟨fun hζE ↦ ⟨hE hζE, hno ζ hζE⟩, fun ⟨hζS, hnot⟩ ↦ ?_⟩
    by_contra hζE
    exact hnot (hcompl ζ ⟨hζS, hζE⟩)
  rw [hEq]
  exact isBoldfaceSigma0_two_not_exists_hasUnrestrictedDiskLimitAt f

/-- If $E \subseteq S(0, 1)$ has the property that $f$ has no finite radial limit at any point of
$E$ while $f$ has an unrestricted disk limit at every point of $S(0, 1) \setminus E$, then
$E \in \boldsymbol{\Sigma}^0_2(\mathbb{C})$. -/
theorem isBoldfaceSigma0_two_of_no_radial_and_compl_unrestricted {f : ℂ → ℂ} {E : Set ℂ}
    (hE : E ⊆ sphere (0 : ℂ) 1)
    (hno : ∀ ζ ∈ E, ¬ ∃ L : ℂ, HasFiniteRadialLimitAt f ζ L)
    (hcompl : ∀ ζ ∈ sphere (0 : ℂ) 1 \ E, ∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L) :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 E :=
  isBoldfaceSigma0_two_of_compl_hasUnrestrictedDiskLimitAt hE
    (fun ζ hζE ⟨L, hL⟩ ↦ hno ζ hζE ⟨L, hL.hasFiniteRadialLimitAt (hE hζE)⟩) hcompl

/-! ### Analytic continuation across a boundary subset -/

/-- A map $f : \mathbb{C} \to \mathbb{C}$ *extends analytically across* $A \subseteq \mathbb{C}$
from the open unit disk $B(0, 1)$ if there exist an open set $U \supseteq B(0, 1) \cup A$ and a
holomorphic function $F$ on $U$ agreeing with $f$ on $B(0, 1)$. -/
def ExtendsAnalyticallyAcross (f : ℂ → ℂ) (A : Set ℂ) : Prop :=
  ∃ (U : Set ℂ) (F : ℂ → ℂ),
    IsOpen U ∧ ball (0 : ℂ) 1 ∪ A ⊆ U ∧ DifferentiableOn ℂ F U ∧ EqOn F f (ball (0 : ℂ) 1)

/-- Explicit propositional formula for `Complex.ExtendsAnalyticallyAcross`. -/
theorem extendsAnalyticallyAcross_def (f : ℂ → ℂ) (A : Set ℂ) :
    ExtendsAnalyticallyAcross f A =
      (∃ (U : Set ℂ) (F : ℂ → ℂ),
        IsOpen U ∧ ball (0 : ℂ) 1 ∪ A ⊆ U ∧ DifferentiableOn ℂ F U ∧
          EqOn F f (ball (0 : ℂ) 1)) := by rfl

/-- Definitional characterization of `Complex.ExtendsAnalyticallyAcross`. -/
@[simp, grind =] theorem extendsAnalyticallyAcross_iff {f : ℂ → ℂ} {A : Set ℂ} :
    ExtendsAnalyticallyAcross f A ↔
      ∃ (U : Set ℂ) (F : ℂ → ℂ),
        IsOpen U ∧ ball (0 : ℂ) 1 ∪ A ⊆ U ∧ DifferentiableOn ℂ F U ∧
          EqOn F f (ball (0 : ℂ) 1) := by rfl

/-- Analytic continuation across $B$ implies analytic continuation across any subset $A \subseteq
B$. -/
theorem ExtendsAnalyticallyAcross.mono {f : ℂ → ℂ} {A B : Set ℂ}
    (h : ExtendsAnalyticallyAcross f B) (hAB : A ⊆ B) : ExtendsAnalyticallyAcross f A := by
  rcases h with ⟨U, F, hU, hsub, hF, hEq⟩
  exact ⟨U, F, hU, (union_subset_union_right _ hAB).trans hsub, hF, hEq⟩

/-- `Complex.ExtendsAnalyticallyAcross` depends only on the values of $f$ on $B(0, 1)$. -/
theorem ExtendsAnalyticallyAcross.congr_ball {f g : ℂ → ℂ} {A : Set ℂ}
    (h : ExtendsAnalyticallyAcross f A) (hEq : EqOn f g (ball (0 : ℂ) 1)) :
    ExtendsAnalyticallyAcross g A := by
  rcases h with ⟨U, F, hU, hsub, hF, hFf⟩
  exact ⟨U, F, hU, hsub, hF, hFf.trans hEq⟩

/-- If $f$ extends analytically across $A$, then $f$ admits an unrestricted disk limit at every
point $\zeta \in A$. -/
theorem ExtendsAnalyticallyAcross.exists_hasUnrestrictedDiskLimitAt {f : ℂ → ℂ} {A : Set ℂ}
    (h : ExtendsAnalyticallyAcross f A) {ζ : ℂ} (hζA : ζ ∈ A) :
    ∃ L : ℂ, HasUnrestrictedDiskLimitAt f ζ L := by
  rcases h with ⟨U, F, hU, hsub, hF, hEq⟩
  have hc : ContinuousAt F ζ :=
    (hF.differentiableAt (hU.mem_nhds (hsub (Or.inr hζA)))).continuousAt
  exact ⟨F ζ, (hasUnrestrictedDiskLimitAt_of_continuousAt hc).congr_ball hEq⟩

/-- Every constant function extends analytically across any set $A \subseteq \mathbb{C}$. -/
theorem ExtendsAnalyticallyAcross.const (c : ℂ) (A : Set ℂ) :
    ExtendsAnalyticallyAcross (fun _ : ℂ ↦ c) A :=
  ⟨univ, fun _ ↦ c, isOpen_univ, subset_univ _, differentiableOn_const c, fun _ _ ↦ rfl⟩

/-- Pointwise sums preserve analytic continuation across $A$. -/
theorem ExtendsAnalyticallyAcross.add {f g : ℂ → ℂ} {A : Set ℂ}
    (hf : ExtendsAnalyticallyAcross f A) (hg : ExtendsAnalyticallyAcross g A) :
    ExtendsAnalyticallyAcross (fun z ↦ f z + g z) A := by
  rcases hf with ⟨U₁, F₁, hU₁, hsub₁, hF₁, hEq₁⟩; rcases hg with ⟨U₂, F₂, hU₂, hsub₂, hF₂, hEq₂⟩
  exact ⟨U₁ ∩ U₂, fun z ↦ F₁ z + F₂ z, hU₁.inter hU₂, subset_inter hsub₁ hsub₂,
    (hF₁.mono inter_subset_left).add (hF₂.mono inter_subset_right),
    fun z hz ↦ by simp [hEq₁ hz, hEq₂ hz]⟩

/-- Pointwise differences preserve analytic continuation across $A$. -/
theorem ExtendsAnalyticallyAcross.sub {f g : ℂ → ℂ} {A : Set ℂ}
    (hf : ExtendsAnalyticallyAcross f A) (hg : ExtendsAnalyticallyAcross g A) :
    ExtendsAnalyticallyAcross (fun z ↦ f z - g z) A := by
  rcases hf with ⟨U₁, F₁, hU₁, hsub₁, hF₁, hEq₁⟩; rcases hg with ⟨U₂, F₂, hU₂, hsub₂, hF₂, hEq₂⟩
  exact ⟨U₁ ∩ U₂, fun z ↦ F₁ z - F₂ z, hU₁.inter hU₂, subset_inter hsub₁ hsub₂,
    (hF₁.mono inter_subset_left).sub (hF₂.mono inter_subset_right),
    fun z hz ↦ by simp [hEq₁ hz, hEq₂ hz]⟩

/-- Scalar multiples preserve analytic continuation across $A$. -/
theorem ExtendsAnalyticallyAcross.smul (c : ℂ) {f : ℂ → ℂ} {A : Set ℂ}
    (hf : ExtendsAnalyticallyAcross f A) : ExtendsAnalyticallyAcross (c • f) A := by
  rcases hf with ⟨U, F, hU, hsub, hF, hEq⟩
  exact ⟨U, fun z ↦ c * F z, hU, hsub, (differentiableOn_const c).mul hF,
    fun z hz ↦ by simp [Pi.smul_apply, hEq hz]⟩

/-- Pointwise products preserve analytic continuation across $A$. -/
theorem ExtendsAnalyticallyAcross.mul {f g : ℂ → ℂ} {A : Set ℂ}
    (hf : ExtendsAnalyticallyAcross f A) (hg : ExtendsAnalyticallyAcross g A) :
    ExtendsAnalyticallyAcross (fun z ↦ f z * g z) A := by
  rcases hf with ⟨U₁, F₁, hU₁, hsub₁, hF₁, hEq₁⟩; rcases hg with ⟨U₂, F₂, hU₂, hsub₂, hF₂, hEq₂⟩
  exact ⟨U₁ ∩ U₂, fun z ↦ F₁ z * F₂ z, hU₁.inter hU₂, subset_inter hsub₁ hsub₂,
    (hF₁.mono inter_subset_left).mul (hF₂.mono inter_subset_right),
    fun z hz ↦ by simp [hEq₁ hz, hEq₂ hz]⟩

/-! ### Zero set, unimodular unrestricted limits, and Hoffman's Blaschke extension theorem -/

/-- The interior zero set $\{z \in B(0, 1) \mid B(z) = 0\} \subset \mathbb{C}$ of an element
$B \in H^\infty_b(B(0, 1))$. -/
def blaschkeElementZeros (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Set ℂ :=
  {z : ℂ | ∃ hz : z ∈ ball (0 : ℂ) 1, B.val ⟨z, hz⟩ = 0}

/-- Explicit set-builder formula for `Complex.blaschkeElementZeros`. -/
theorem blaschkeElementZeros_def (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    blaschkeElementZeros B = {z : ℂ | ∃ hz : z ∈ ball (0 : ℂ) 1, B.val ⟨z, hz⟩ = 0} := by rfl

/-- Membership characterization for `Complex.blaschkeElementZeros`. -/
@[simp, grind =] theorem mem_blaschkeElementZeros_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {z : ℂ} :
    z ∈ blaschkeElementZeros B ↔ ∃ hz : z ∈ ball (0 : ℂ) 1, B.val ⟨z, hz⟩ = 0 := by rfl

/-- Every point of `Complex.blaschkeElementZeros` lies in the open unit disk $B(0, 1)$. -/
theorem blaschkeElementZeros_subset_ball (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    blaschkeElementZeros B ⊆ ball (0 : ℂ) 1 := fun _ ⟨hz, _⟩ ↦ hz

/-- The closure of `Complex.blaschkeElementZeros` is contained in $\overline{B}(0, 1)$. -/
theorem closure_blaschkeElementZeros_subset_closedBall
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    closure (blaschkeElementZeros B) ⊆ closedBall (0 : ℂ) 1 :=
  closure_minimal ((blaschkeElementZeros_subset_ball B).trans ball_subset_closedBall)
    isClosed_closedBall

/-- `Complex.bcfZeroExtend` vanishes at every point of `Complex.blaschkeElementZeros`. -/
theorem bcfZeroExtend_eq_zero_of_mem_blaschkeElementZeros
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} {z : ℂ} (hz : z ∈ blaschkeElementZeros B) :
    bcfZeroExtend B.val z = 0 := by
  rcases hz with ⟨hzB, h0⟩; rw [bcfZeroExtend_of_mem B.val hzB, h0]

/-- Zero set of a bundled finite Blaschke product `Complex.finiteBlaschkeHInfty`. -/
theorem blaschkeElementZeros_finiteBlaschkeHInfty (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    blaschkeElementZeros (finiteBlaschkeHInfty u hA) = {z : ℂ | z ∈ A} := by
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  ext z
  simp only [mem_blaschkeElementZeros_iff, coe_finiteBlaschkeHInfty_apply, mem_ofPred_eq]
  exact ⟨fun ⟨hz, h0⟩ ↦ (blaschkeProduct_eq_zero_iff u hA' hz).mp h0,
    fun hzA ↦ ⟨mem_ball_zero_iff.mpr (hA z hzA),
      (blaschkeProduct_eq_zero_iff u hA' (mem_ball_zero_iff.mpr (hA z hzA))).mpr hzA⟩⟩

/-- Zero set of a bundled infinite Blaschke product `Complex.blaschkeSeqHInfty`. -/
theorem blaschkeElementZeros_blaschkeSeqHInfty {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) :
    blaschkeElementZeros (blaschkeSeqHInfty u hz) = Set.range z := by
  ext w
  simp only [mem_blaschkeElementZeros_iff, Set.mem_range]
  refine ⟨fun ⟨hw, h0⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨w, hw⟩).mp h0
    exact ⟨k, rfl⟩
  · subst hk
    exact ⟨hz.1 k, (coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩⟩

/-- Every unrestricted disk limit $d \in \mathbb{C}$ of an inner element
$B \in H^\infty_b(B(0, 1))$ at a boundary point $\zeta \in S(0, 1)$ satisfies $\|d\| = 1$. -/
theorem IsInnerElement.norm_eq_one_of_hasUnrestrictedDiskLimitAt
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B) {ζ d : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hlim : HasUnrestrictedDiskLimitAt (bcfZeroExtend B.val) ζ d) : ‖d‖ = 1 := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
  have hae : ∀ᵐ w ∂unitCircleMeasure, w ∈ unitCircleSet ∧
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B.val ((r : ℂ) * w)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    ae_mem_unitCircleSet.and (ae_unitCircleMeasure_iff_ae_unitAddCircle.mpr
      hB.ae_tendsto_norm_radial_one)
  have hpos : 0 < unitCircleMeasure (ball ζ (δ / 2)) :=
    unitCircleMeasure_ball_pos (unitCircleSet_def.symm ▸ hζ) (half_pos hδ)
  have hne : (ball ζ (δ / 2) ∩ {w : ℂ | w ∈ unitCircleSet ∧
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B.val ((r : ℂ) * w)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1)}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hpos.ne' (measure_mono_null
      ((Set.disjoint_iff_inter_eq_empty.mpr hemp).subset_compl_right) (ae_iff.mp hae))
  rcases hne with ⟨w, hw_ball, hw_unit, hw_rad⟩
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (unitCircleSet_def ▸ hw_unit)
  have hlt1 : max (0 : ℝ) (1 - δ / 2) < 1 := max_lt zero_lt_one (by linarith)
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      |‖bcfZeroExtend B.val ((r : ℂ) * w)‖ - ‖d‖| ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsLT hlt1] with r hr
    have hr0 : 0 < r := (le_max_left 0 _).trans_lt hr.1
    have hr_sub : 1 - r < δ / 2 := by linarith [(le_max_right 0 (1 - δ / 2)).trans_lt hr.1]
    have hmem_ball : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hw_norm,
        mul_one]
      exact hr.2
    have hdist_ζ : dist ((r : ℂ) * w) ζ < δ := by
      calc dist ((r : ℂ) * w) ζ ≤ dist ((r : ℂ) * w) w + dist w ζ := dist_triangle _ _ _
        _ = ‖((r : ℂ) - 1) * w‖ + dist w ζ := by rw [dist_eq_norm]; ring_nf
        _ = (1 - r) + dist w ζ := by
            rw [norm_mul, hw_norm, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
        _ < δ / 2 + δ / 2 := add_lt_add hr_sub (mem_ball.mp hw_ball)
        _ = δ := add_halves δ
    exact (abs_norm_sub_norm_le _ _).trans
      (by rw [← dist_eq_norm]; exact (hclose hmem_ball hdist_ζ).le)
  have hle : |1 - ‖d‖| ≤ ε / 2 :=
    le_of_tendsto ((hw_rad.sub tendsto_const_nhds).abs) hev
  rw [Real.dist_eq, abs_sub_comm]; linarith

/-- Every unrestricted disk limit $d \in \mathbb{C}$ of a Blaschke element $B \in
H^\infty_b(B(0, 1))$ at $\zeta \in S(0, 1)$ satisfies $\|d\| = 1$. -/
theorem IsBlaschkeElement.norm_eq_one_of_hasUnrestrictedDiskLimitAt
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) {ζ d : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hlim : HasUnrestrictedDiskLimitAt (bcfZeroExtend B.val) ζ d) : ‖d‖ = 1 :=
  hB.isInnerElement.norm_eq_one_of_hasUnrestrictedDiskLimitAt hζ hlim

/-- If an inner element $B \in H^\infty_b(B(0, 1))$ admits an unrestricted disk limit at
$\zeta \in S(0, 1)$, then $\zeta$ cannot lie in the closure of
`Complex.blaschkeElementZeros B`. -/
theorem IsInnerElement.notMem_closure_blaschkeElementZeros_of_hasUnrestrictedDiskLimitAt
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B) {ζ d : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hlim : HasUnrestrictedDiskLimitAt (bcfZeroExtend B.val) ζ d) :
    ζ ∉ closure (blaschkeElementZeros B) := by
  intro hmem
  have hne : (𝓝[blaschkeElementZeros B] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hlim_d : Tendsto (bcfZeroExtend B.val) (𝓝[blaschkeElementZeros B] ζ) (𝓝 d) :=
    hlim.mono_left (nhdsWithin_mono ζ (blaschkeElementZeros_subset_ball B))
  have hlim_0 : Tendsto (bcfZeroExtend B.val) (𝓝[blaschkeElementZeros B] ζ) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall
      fun _ hz ↦ (bcfZeroExtend_eq_zero_of_mem_blaschkeElementZeros hz).symm))
  have hd0 : d = 0 := tendsto_nhds_unique hlim_d hlim_0
  have hd1 : ‖d‖ = 1 := hB.norm_eq_one_of_hasUnrestrictedDiskLimitAt hζ hlim
  simp [hd0] at hd1

/-- If a Blaschke element $B \in H^\infty_b(B(0, 1))$ admits an unrestricted disk limit at
$\zeta \in S(0, 1)$, then $\zeta \notin \overline{Z(B)}$. -/
theorem IsBlaschkeElement.notMem_closure_blaschkeElementZeros_of_hasUnrestrictedDiskLimitAt
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) {ζ d : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hlim : HasUnrestrictedDiskLimitAt (bcfZeroExtend B.val) ζ d) :
    ζ ∉ closure (blaschkeElementZeros B) :=
  hB.isInnerElement.notMem_closure_blaschkeElementZeros_of_hasUnrestrictedDiskLimitAt hζ hlim

private lemma isOpen_setOf_forall_mem_conj_mul_ne_one {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ closedBall (0 : ℂ) 1) :
    IsOpen {w : ℂ | ∀ ζ ∈ K, starRingEnd ℂ ζ * w ≠ 1} := by
  rw [Metric.isOpen_iff]
  intro w₀ hw₀
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ _ h ↦ False.elim h⟩
  · have hg_cont : ContinuousOn (fun ζ : ℂ ↦ ‖1 - starRingEnd ℂ ζ * w₀‖) K :=
      (continuous_const.sub (continuous_conj.mul continuous_const)).norm.continuousOn
    obtain ⟨ζ₀, hζ₀K, hmin⟩ := hK_comp.exists_isMinOn hKne hg_cont
    have hm_pos : 0 < ‖1 - starRingEnd ℂ ζ₀ * w₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hw₀ ζ₀ hζ₀K).symm)
    set m : ℝ := ‖1 - starRingEnd ℂ ζ₀ * w₀‖
    refine ⟨m / 2, half_pos hm_pos, fun w hw ζ hζK h_eq ↦ ?_⟩
    have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK_sub hζK)
    have hm_le : m ≤ ‖1 - starRingEnd ℂ ζ * w₀‖ := hmin hζK
    have hdiff : ‖(1 - starRingEnd ℂ ζ * w₀) - (1 - starRingEnd ℂ ζ * w)‖ < m / 2 := by
      rw [show (1 - starRingEnd ℂ ζ * w₀) - (1 - starRingEnd ℂ ζ * w) =
          starRingEnd ℂ ζ * (w - w₀) by ring, norm_mul, norm_conj]
      calc ‖ζ‖ * ‖w - w₀‖ ≤ 1 * ‖w - w₀‖ :=
            mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _)
        _ = dist w w₀ := by rw [one_mul, dist_eq_norm]
        _ < m / 2 := mem_ball.mp hw
    rw [h_eq, sub_self, sub_zero] at hdiff
    linarith

private lemma differentiableOn_normalizedBlaschkeFactor_of_conj_mul_ne_one
    (a : ℂ) {U : Set ℂ} (hU : ∀ w ∈ U, starRingEnd ℂ a * w ≠ 1) :
    DifferentiableOn ℂ (normalizedBlaschkeFactor a) U := by
  by_cases ha0 : a = 0
  · rw [show normalizedBlaschkeFactor a = id from funext fun z ↦ by
      simp [normalizedBlaschkeFactor_def, ha0]]
    exact differentiableOn_id
  · rw [show normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) from
      funext fun z ↦ by
        rw [normalizedBlaschkeFactor_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    exact (differentiableOn_const _).mul (((differentiableOn_const a).sub differentiableOn_id).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun w hw ↦ sub_ne_zero.mpr (hU w hw).symm)

private lemma norm_normalizedBlaschkeFactor_sub_one_le_of_bounds
    {a w : ℂ} {R δ : ℝ} (ha0 : a ≠ 0) (ha1 : ‖a‖ ≤ 1)
    (hwR : ‖w‖ ≤ R) (hδ : 0 < δ) (hden_ge : δ ≤ ‖1 - starRingEnd ℂ a * w‖) :
    ‖normalizedBlaschkeFactor a w - 1‖ ≤ ((1 + R) / δ) * (1 - ‖a‖) := by
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * w‖ := hδ.trans_le hden_ge
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * w‖ ≤ 1 + R :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  have ha_nonneg : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha1
  have hR_nonneg : 0 ≤ R := (norm_nonneg w).trans hwR
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nonneg, div_le_iff₀ hden_pos]
  calc (1 - ‖a‖) * ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * w‖
      ≤ (1 - ‖a‖) * (1 + R) := mul_le_mul_of_nonneg_left hnum_le ha_nonneg
    _ = (((1 + R) / δ) * (1 - ‖a‖)) * δ := by field_simp [hδ.ne']
    _ ≤ (((1 + R) / δ) * (1 - ‖a‖)) * ‖1 - starRingEnd ℂ a * w‖ :=
        mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (div_nonneg (by linarith) hδ.le) ha_nonneg)

private lemma differentiableOn_blaschkeSeqMap_outside_reflected_closure
    (u : Circle) {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) :
    DifferentiableOn ℂ (blaschkeSeqMap u z)
      {w : ℂ | ∀ ζ ∈ closure (Set.range z), starRingEnd ℂ ζ * w ≠ 1} := by
  set K : Set ℂ := closure (Set.range z)
  set U : Set ℂ := {w : ℂ | ∀ ζ ∈ K, starRingEnd ℂ ζ * w ≠ 1}
  have hK_sub : K ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (Set.range_subset_iff.mpr fun k ↦ ball_subset_closedBall (hz.1 k))
      isClosed_closedBall
  have hK_comp : IsCompact K := IsCompact.of_isClosed_subset (isCompact_closedBall 0 1)
    isClosed_closure hK_sub
  have hU_open : IsOpen U := isOpen_setOf_forall_mem_conj_mul_ne_one hK_comp hK_sub
  have hfac_diff : ∀ k : ℕ, DifferentiableOn ℂ (normalizedBlaschkeFactor (z k)) U := fun k ↦
    differentiableOn_normalizedBlaschkeFactor_of_conj_mul_ne_one (z k) fun w hw ↦
      hw (z k) (subset_closure ⟨k, rfl⟩)
  have hloc : HasProdLocallyUniformlyOn (fun k w ↦ normalizedBlaschkeFactor (z k) w)
      (fun w ↦ ∏' k, normalizedBlaschkeFactor (z k) w) U := by
    refine hasProdLocallyUniformlyOn_of_forall_compact hU_open fun C hC_sub hC_comp ↦ ?_
    let g : ℕ → ℂ → ℂ := fun k w ↦ normalizedBlaschkeFactor (z k) w - 1
    have hcts : ∀ k, ContinuousOn (g k) C := fun k ↦
      ((hfac_diff k).continuousOn.mono hC_sub).sub continuousOn_const
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simpa [g] using Summable.hasProdUniformlyOn_one_add isCompact_empty (hz.2.mul_left 0)
        (Filter.Eventually.of_forall fun _ _ hw ↦ False.elim hw) hcts
    · obtain ⟨w_max, _, hmax⟩ := hC_comp.exists_isMaxOn hCne continuous_norm.continuousOn
      set R : ℝ := ‖w_max‖
      have hKne : K.Nonempty := ⟨z 0, subset_closure ⟨0, rfl⟩⟩
      have hp_cont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖1 - starRingEnd ℂ p.1 * p.2‖) (K ×ˢ C) :=
        (continuous_const.sub ((continuous_conj.comp continuous_fst).mul
          continuous_snd)).norm.continuousOn
      obtain ⟨p₀, hp₀, hmin⟩ := (hK_comp.prod hC_comp).exists_isMinOn (hKne.prod hCne) hp_cont
      have hδ_pos : 0 < ‖1 - starRingEnd ℂ p₀.1 * p₀.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hC_sub hp₀.2 p₀.1 hp₀.1).symm)
      set δ : ℝ := ‖1 - starRingEnd ℂ p₀.1 * p₀.2‖
      have hbound : ∀ᶠ k : ℕ in cofinite, ∀ w ∈ C,
          ‖g k w‖ ≤ ((1 + R) / δ) * (1 - ‖z k‖) := by
        filter_upwards [hz.2.tendsto_cofinite_zero.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk w hwC
        have hzk0 : z k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk; linarith
        have hmin_kw : δ ≤ ‖1 - starRingEnd ℂ (z k) * w‖ :=
          isMinOn_iff.mp hmin (z k, w) ⟨subset_closure ⟨k, rfl⟩, hwC⟩
        exact norm_normalizedBlaschkeFactor_sub_one_le_of_bounds hzk0
          (mem_ball_zero_iff.mp (hz.1 k)).le (hmax hwC) hδ_pos hmin_kw
      simpa [g] using Summable.hasProdUniformlyOn_one_add hC_comp
        (hz.2.mul_left ((1 + R) / δ)) hbound hcts
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  have hprod_diff : DifferentiableOn ℂ (fun w ↦ ∏' k, normalizedBlaschkeFactor (z k) w) U :=
    TendstoLocallyUniformlyOn.differentiableOn hloc
      (Filter.Eventually.of_forall fun s ↦ DifferentiableOn.fun_finsetProd fun k _ ↦ hfac_diff k)
      hU_open
  exact (differentiableOn_const (u : ℂ)).mul hprod_diff

/-- **Hoffman's Blaschke Analytic Continuation Theorem**: every Blaschke element
$B \in H^\infty_b(B(0, 1))$ extends analytically across any boundary subset $A \subseteq S(0, 1)$
disjoint from the closure of `Complex.blaschkeElementZeros B`. -/
theorem IsBlaschkeElement.extendsAnalyticallyAcross_of_disjoint_closure_zeros
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) {A : Set ℂ}
    (hA : A ⊆ sphere (0 : ℂ) 1)
    (hdisj : Disjoint A (closure (blaschkeElementZeros B))) :
    ExtendsAnalyticallyAcross (bcfZeroExtend B.val) A := by
  rcases hB with ⟨u, M, hM, rfl⟩ | ⟨u, z, hz, rfl⟩
  · have hM' : IsUnitDiscBlaschkeZeros M := isUnitDiscBlaschkeZeros_iff.mpr hM
    refine ⟨{w : ℂ | ∀ a ∈ M, starRingEnd ℂ a * w ≠ 1}, blaschkeProduct u M,
      isOpen_setOf_conj_mul_ne_one M,
      (union_subset ball_subset_closedBall (hA.trans sphere_subset_closedBall)).trans
        (closedBall_subset_setOf_conj_mul_ne_one hM'),
      (analyticOnNhd_blaschkeProduct u M).differentiableOn, fun w hw ↦ ?_⟩
    rw [bcfZeroExtend_of_mem _ hw, coe_finiteBlaschkeHInfty_apply]
  · set K : Set ℂ := closure (Set.range z)
    have hK_eq : K = closure (blaschkeElementZeros (blaschkeSeqHInfty u hz)) := by
      rw [blaschkeElementZeros_blaschkeSeqHInfty]
    have hK_sub : K ⊆ closedBall (0 : ℂ) 1 :=
      hK_eq ▸ closure_blaschkeElementZeros_subset_closedBall _
    have hK_comp : IsCompact K := IsCompact.of_isClosed_subset (isCompact_closedBall 0 1)
      isClosed_closure hK_sub
    refine ⟨{w : ℂ | ∀ ζ ∈ K, starRingEnd ℂ ζ * w ≠ 1}, blaschkeSeqMap u z,
      isOpen_setOf_forall_mem_conj_mul_ne_one hK_comp hK_sub, ?_,
      differentiableOn_blaschkeSeqMap_outside_reflected_closure u hz, fun w hw ↦ ?_⟩
    · refine union_subset (fun w hw ζ hζK h_eq ↦ ?_) (fun w hwA ζ hζK h_eq ↦ ?_)
      · have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK_sub hζK)
        have hprod : ‖starRingEnd ℂ ζ * w‖ < 1 := by
          rw [norm_mul, norm_conj]
          exact (mul_le_mul_of_nonneg_right hζ1 (norm_nonneg w)).trans_lt (by simpa using hw1)
        rw [h_eq, norm_one] at hprod; exact lt_irrefl 1 hprod
      · have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hA hwA)
        have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
        have hw1 : starRingEnd ℂ w * w = 1 := by
          rw [Complex.conj_mul', hw_norm, Complex.ofReal_one, one_pow]
        have hζeq : ζ = w :=
          (starRingEnd ℂ).injective (mul_right_cancel₀ hw_ne (h_eq.trans hw1.symm))
        exact hdisj.le_bot ⟨hwA, hK_eq ▸ hζeq ▸ hζK⟩
    · rw [bcfZeroExtend_of_mem _ hw, coe_blaschkeSeqHInfty_apply]

/-- Every Blaschke element $B \in H^\infty_b(B(0, 1))$ extends analytically across the complement
$S(0, 1) \setminus \overline{Z(B)}$ of the closure of its interior zero set. -/
theorem IsBlaschkeElement.extendsAnalyticallyAcross_compl_closure_zeros
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) :
    ExtendsAnalyticallyAcross (bcfZeroExtend B.val)
      (sphere (0 : ℂ) 1 \ closure (blaschkeElementZeros B)) :=
  hB.extendsAnalyticallyAcross_of_disjoint_closure_zeros sdiff_subset disjoint_sdiff_left

/-- For a Blaschke element $B \in H^\infty_b(B(0, 1))$ and a boundary point $\zeta \in S(0, 1)$,
$B$ admits an unrestricted disk limit at $\zeta$ if and only if $\zeta \notin \overline{Z(B)}$. -/
theorem IsBlaschkeElement.exists_hasUnrestrictedDiskLimitAt_iff_notMem_closure
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (∃ d : ℂ, HasUnrestrictedDiskLimitAt (bcfZeroExtend B.val) ζ d) ↔
      ζ ∉ closure (blaschkeElementZeros B) :=
  ⟨fun ⟨_, hd⟩ ↦ hB.notMem_closure_blaschkeElementZeros_of_hasUnrestrictedDiskLimitAt hζ hd,
    fun hnot ↦ hB.extendsAnalyticallyAcross_compl_closure_zeros.exists_hasUnrestrictedDiskLimitAt
      ⟨hζ, hnot⟩⟩

/-- For a Blaschke element $B \in H^\infty_b(B(0, 1))$ and a boundary point $\zeta \in S(0, 1)$,
$B$ extends analytically across $\{\zeta\}$ if and only if $\zeta \notin \overline{Z(B)}$. -/
theorem IsBlaschkeElement.extendsAnalyticallyAcross_singleton_iff_notMem_closure
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ExtendsAnalyticallyAcross (bcfZeroExtend B.val) {ζ} ↔
      ζ ∉ closure (blaschkeElementZeros B) := by
  refine ⟨fun hext ↦ ?_, fun hnot ↦
    hB.extendsAnalyticallyAcross_compl_closure_zeros.mono
      (singleton_subset_iff.mpr ⟨hζ, hnot⟩)⟩
  obtain ⟨d, hd⟩ := hext.exists_hasUnrestrictedDiskLimitAt (mem_singleton ζ)
  exact hB.notMem_closure_blaschkeElementZeros_of_hasUnrestrictedDiskLimitAt hζ hd

end Complex

end
