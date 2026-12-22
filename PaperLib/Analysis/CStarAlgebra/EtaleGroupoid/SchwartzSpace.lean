/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.TwoNorm

/-!
# Length Functions, Schwartz Spaces, and the Rapid Decay Property

Given a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module
develops groupoid length functions, weighted Sobolev–Schwartz norms and spaces, $(1 + L)^{\pm p}$
rescaling onto $\ell^2(\Sigma; G)$, and the rapid decay embedding into $C_r^*(\Sigma; G)$
following Hou (2017) and Weygandt (2024).

## Main declarations

* `CStarAlgebra.EtaleGroupoid.IsLengthFunction`, `CStarAlgebra.EtaleGroupoid.schwartzWeight`
* `CStarAlgebra.EtaleGroupoid.schwartzSourceSum`, `CStarAlgebra.EtaleGroupoid.schwartzRangeSum`,
  `CStarAlgebra.EtaleGroupoid.schwartzFiberNorm`,
  `CStarAlgebra.EtaleGroupoid.HasFiniteSchwartzNorm`, `CStarAlgebra.EtaleGroupoid.schwartzNorm`,
  `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.schwartzNorm`
* `CStarAlgebra.EtaleGroupoid.SchwartzSobolevSpace`,
  `CStarAlgebra.EtaleGroupoid.SchwartzSpace`,
  `CStarAlgebra.EtaleGroupoid.schwartzSpace_eq_biInter_pos`
* `CStarAlgebra.EtaleGroupoid.weightCompactSection`,
  `CStarAlgebra.EtaleGroupoid.unweightCompactSection`,
  `CStarAlgebra.EtaleGroupoid.weightVanishingSection`,
  `CStarAlgebra.EtaleGroupoid.schwartzNorm_eq_twoNorm_mul_weight`,
  `CStarAlgebra.EtaleGroupoid.mem_l2Section_weightVanishingSection`
* `CStarAlgebra.EtaleGroupoid.HasRapidDecay`,
  `CStarAlgebra.EtaleGroupoid.exists_reducedCStar_fourierCoeff_eq_of_hasRapidDecay`

## References

* Chengjun Hou, *Spectral invariant subalgebras of reduced groupoid $C^*$-algebras*,
  J. Operator Theory **78** (2017), no. 2, 387–414.
* Jeroen Weygandt, *Groupoid rapid decay and coarse geometry*, Math. Scand. **130** (2024),
  no. 3, 509–540.
* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open Filter CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section LengthFunctions

variable {G : Type*} [Category G] [IsGroupoid G]

/-- A length function $L \colon G \to [0, \infty)$ on a groupoid $G$: non-negative, vanishing on
units $G^{(0)}$, symmetric under inversion, and subadditive on composable pairs. -/
structure IsLengthFunction (L : Quiver.Total G → ℝ) : Prop where
  /-- Non-negativity $L(\gamma) \ge 0$. -/
  nonneg : ∀ γ : Quiver.Total G, 0 ≤ L γ
  /-- Vanishing on units $L(x) = 0$ for $x \in G^{(0)}$. -/
  unit_zero : ∀ x : G, L (gunit x) = 0
  /-- Inversion symmetry $L(\gamma^{-1}) = L(\gamma)$. -/
  symm : ∀ γ : Quiver.Total G, L (ginv γ) = L γ
  /-- Subadditivity $L(\alpha\beta) \le L(\alpha) + L(\beta)$ on composable pairs. -/
  subadd : ∀ (α β : Quiver.Total G) (h : α.left = β.right), L (gmul α β h) ≤ L α + L β

/-- Definitional characterization of `IsLengthFunction`. -/
theorem isLengthFunction_def (L : Quiver.Total G → ℝ) :
    IsLengthFunction L ↔
      (∀ γ : Quiver.Total G, 0 ≤ L γ) ∧ (∀ x : G, L (gunit x) = 0) ∧
      (∀ γ : Quiver.Total G, L (ginv γ) = L γ) ∧
      (∀ (α β : Quiver.Total G) (h : α.left = β.right), L (gmul α β h) ≤ L α + L β) :=
  ⟨fun h ↦ ⟨h.nonneg, h.unit_zero, h.symm, h.subadd⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Logical equivalence for `IsLengthFunction`. -/
theorem isLengthFunction_iff {L : Quiver.Total G → ℝ} :
    IsLengthFunction L ↔
      (∀ γ : Quiver.Total G, 0 ≤ L γ) ∧ (∀ x : G, L (gunit x) = 0) ∧
      (∀ γ : Quiver.Total G, L (ginv γ) = L γ) ∧
      (∀ (α β : Quiver.Total G) (h : α.left = β.right), L (gmul α β h) ≤ L α + L β) :=
  isLengthFunction_def L

/-- The zero function is a length function on any groupoid. -/
theorem isLengthFunction_zero : IsLengthFunction (fun _ : Quiver.Total G ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩

/-- Pointwise sum of two length functions is a length function. -/
theorem IsLengthFunction.add {L₁ L₂ : Quiver.Total G → ℝ}
    (h₁ : IsLengthFunction L₁) (h₂ : IsLengthFunction L₂) :
    IsLengthFunction (fun γ ↦ L₁ γ + L₂ γ) where
  nonneg γ := add_nonneg (h₁.nonneg γ) (h₂.nonneg γ)
  unit_zero x := by simp [h₁.unit_zero x, h₂.unit_zero x]
  symm γ := by simp [h₁.symm γ, h₂.symm γ]
  subadd α β h := by linarith [h₁.subadd α β h, h₂.subadd α β h]

/-- Non-negative scalar multiple of a length function is a length function. -/
theorem IsLengthFunction.smul {c : ℝ} (hc : 0 ≤ c) {L : Quiver.Total G → ℝ}
    (hL : IsLengthFunction L) :
    IsLengthFunction (fun γ ↦ c * L γ) where
  nonneg γ := mul_nonneg hc (hL.nonneg γ)
  unit_zero x := by simp [hL.unit_zero x]
  symm γ := by simp [hL.symm γ]
  subadd α β h := by nlinarith [hL.subadd α β h]

/-- Polynomial weight $(1 + L(\gamma))^p$ associated to $L \colon G \to \mathbb{R}$ and
$p \in \mathbb{N}$. -/
def schwartzWeight (L : Quiver.Total G → ℝ) (p : ℕ) (γ : Quiver.Total G) : ℝ := (1 + L γ) ^ p

omit [IsGroupoid G] in
/-- Unapplied definitional formula for `schwartzWeight`. -/
theorem schwartzWeight_def (L : Quiver.Total G → ℝ) (p : ℕ) :
    schwartzWeight L p = fun γ ↦ (1 + L γ) ^ p := by rfl

omit [IsGroupoid G] in
/-- Evaluation formula for `schwartzWeight`. -/
@[simp] theorem schwartzWeight_apply (L : Quiver.Total G → ℝ) (p : ℕ) (γ : Quiver.Total G) :
    schwartzWeight L p γ = (1 + L γ) ^ p := by rfl

omit [IsGroupoid G] in
/-- Order-zero `schwartzWeight` is identically `1`. -/
theorem schwartzWeight_zero (L : Quiver.Total G → ℝ) (γ : Quiver.Total G) :
    schwartzWeight L 0 γ = 1 := by simp [schwartzWeight_apply]

omit [IsGroupoid G] in
/-- Strict positivity of `schwartzWeight` when $L \ge 0$. -/
theorem schwartzWeight_pos {L : Quiver.Total G → ℝ} (hL : ∀ γ, 0 ≤ L γ) (p : ℕ)
    (γ : Quiver.Total G) : 0 < schwartzWeight L p γ := by
  rw [schwartzWeight_apply]; exact pow_pos (by linarith [hL γ]) p

/-- Value of `schwartzWeight` on units when $L$ is a length function. -/
theorem IsLengthFunction.schwartzWeight_gunit {L : Quiver.Total G → ℝ}
    (hL : IsLengthFunction L) (p : ℕ) (x : G) :
    schwartzWeight L p (gunit x) = 1 := by simp [hL.unit_zero x]

/-- Inversion symmetry of `schwartzWeight` when $L$ is a length function. -/
theorem IsLengthFunction.schwartzWeight_ginv {L : Quiver.Total G → ℝ}
    (hL : IsLengthFunction L) (p : ℕ) (γ : Quiver.Total G) :
    schwartzWeight L p (ginv γ) = schwartzWeight L p γ := by simp [hL.symm γ]

end LengthFunctions

/-! ### Weighted Sobolev–Schwartz Norms and Spaces -/

section SchwartzDefinitions

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- Source-fiber weighted square sum
$\sum_{\gamma \in G_x} \|f(\gamma)\|^2 (1 + L(\gamma))^{2p}$. -/
noncomputable def schwartzSourceSum (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) : ℝ :=
  ∑' η : SourceFiber G x, ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)

/-- Definitional formula for `schwartzSourceSum`. -/
theorem schwartzSourceSum_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) :
    schwartzSourceSum E L p f x =
      ∑' η : SourceFiber G x, ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) := by rfl

/-- Range-fiber weighted square sum
$\sum_{\gamma \in G^x} \|f(\gamma)\|^2 (1 + L(\gamma))^{2p}$. -/
noncomputable def schwartzRangeSum (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) : ℝ :=
  ∑' α : RangeFiber G x, ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)

/-- Definitional formula for `schwartzRangeSum`. -/
theorem schwartzRangeSum_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) :
    schwartzRangeSum E L p f x =
      ∑' α : RangeFiber G x, ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) := by rfl

/-- Fiberwise weighted $\ell^2$-norm at $x \in G^{(0)}$. -/
noncomputable def schwartzFiberNorm (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) : ℝ :=
  Real.sqrt (max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x))

/-- Definitional formula for `schwartzFiberNorm`. -/
theorem schwartzFiberNorm_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) :
    schwartzFiberNorm E L p f x =
      Real.sqrt (max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x)) := by rfl

/-- Predicate asserting that `f ∈ C_0(Σ; G)` has summable weighted source- and range-fiber square
sums uniformly bounded across `G^{(0)}`. -/
@[expose] def HasFiniteSchwartzNorm (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) : Prop :=
  (∀ x : G, Summable fun η : SourceFiber G x ↦ ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) ∧
  (∀ x : G, Summable fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) ∧
  BddAbove (Set.range fun x : G ↦ max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x))

/-- Definitional characterization of `HasFiniteSchwartzNorm`. -/
theorem hasFiniteSchwartzNorm_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) :
    HasFiniteSchwartzNorm E L p f ↔
      (∀ x : G, Summable fun η : SourceFiber G x ↦ ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) ∧
      (∀ x : G, Summable fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) ∧
      BddAbove (Set.range fun x : G ↦
        max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x)) :=
  Iff.rfl

/-- The weighted Sobolev–Schwartz norm $\|f\|_{2,p,L}$. -/
noncomputable def schwartzNorm (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) : ℝ :=
  Real.sqrt (sSup (Set.range fun x : G ↦
    max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x)))

/-- Definitional formula for `schwartzNorm`. -/
theorem schwartzNorm_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) :
    schwartzNorm E L p f = Real.sqrt (sSup (Set.range fun x : G ↦
      max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x))) := by rfl

/-- The weighted Sobolev–Schwartz norm $\|f\|_{2,p,L}$ on `CompactlySupportedSection E`. -/
noncomputable def CompactlySupportedSection.schwartzNorm {E : Twist G}
    (L : Quiver.Total G → ℝ) (p : ℕ) (f : CompactlySupportedSection E) : ℝ :=
  EtaleGroupoid.schwartzNorm E L p f.toVanishingAtInfinitySection

/-- Definitional formula for `CompactlySupportedSection.schwartzNorm`. -/
theorem CompactlySupportedSection.schwartzNorm_def {E : Twist G}
    (L : Quiver.Total G → ℝ) (p : ℕ) (f : CompactlySupportedSection E) :
    f.schwartzNorm L p = EtaleGroupoid.schwartzNorm E L p f.toVanishingAtInfinitySection := by rfl

/-- The $p$-th Sobolev–Schwartz space $H^{2,L,p}(\Sigma; G) \subseteq C_0(\Sigma; G)$, defined as
the $\|\cdot\|_{2,p,L}$-closure of $C_c(\Sigma; G)$ inside $C_0(\Sigma; G)$. -/
@[expose] def SchwartzSobolevSpace (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) :
    Set (VanishingAtInfinitySection E) :=
  {f : VanishingAtInfinitySection E | HasFiniteSchwartzNorm E L p f ∧
    ∀ ε > 0, ∃ g : CompactlySupportedSection E,
      schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε}

/-- Definitional formula for `SchwartzSobolevSpace`. -/
theorem schwartzSobolevSpace_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) :
    SchwartzSobolevSpace E L p =
      {f : VanishingAtInfinitySection E | HasFiniteSchwartzNorm E L p f ∧
        ∀ ε > 0, ∃ g : CompactlySupportedSection E,
          schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε} := rfl

/-- Membership characterization for `SchwartzSobolevSpace`. -/
theorem mem_schwartzSobolevSpace_iff {E : Twist G} {L : Quiver.Total G → ℝ} {p : ℕ}
    {f : VanishingAtInfinitySection E} :
    f ∈ SchwartzSobolevSpace E L p ↔ HasFiniteSchwartzNorm E L p f ∧
      ∀ ε > 0, ∃ g : CompactlySupportedSection E,
        schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε := Iff.rfl

/-- The Schwartz space $H^{2,L}(\Sigma; G) = \bigcap_{p \in \mathbb{N}} H^{2,L,p}(\Sigma; G)
\subseteq C_0(\Sigma; G)$. -/
@[expose] def SchwartzSpace (E : Twist G) (L : Quiver.Total G → ℝ) :
    Set (VanishingAtInfinitySection E) := ⋂ p : ℕ, SchwartzSobolevSpace E L p

/-- Definitional formula for `SchwartzSpace`. -/
theorem schwartzSpace_def (E : Twist G) (L : Quiver.Total G → ℝ) :
    SchwartzSpace E L = ⋂ p : ℕ, SchwartzSobolevSpace E L p := rfl

/-- Membership characterization for `SchwartzSpace`. -/
theorem mem_schwartzSpace_iff {E : Twist G} {L : Quiver.Total G → ℝ}
    {f : VanishingAtInfinitySection E} :
    f ∈ SchwartzSpace E L ↔ ∀ p : ℕ, f ∈ SchwartzSobolevSpace E L p := Set.mem_iInter

/-- Non-negativity of `schwartzSourceSum`. -/
theorem schwartzSourceSum_nonneg (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) : 0 ≤ schwartzSourceSum E L p f x := by
  exact tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)

/-- Non-negativity of `schwartzRangeSum`. -/
theorem schwartzRangeSum_nonneg (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) : 0 ≤ schwartzRangeSum E L p f x := by
  exact tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)

/-- Non-negativity of `schwartzFiberNorm`. -/
theorem schwartzFiberNorm_nonneg (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) (x : G) : 0 ≤ schwartzFiberNorm E L p f x := by
  exact Real.sqrt_nonneg _

/-- Non-negativity of `schwartzNorm`. -/
theorem schwartzNorm_nonneg (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) : 0 ≤ schwartzNorm E L p f := by exact Real.sqrt_nonneg _

/-- Non-negativity of `CompactlySupportedSection.schwartzNorm`. -/
theorem CompactlySupportedSection.schwartzNorm_nonneg {E : Twist G}
    (L : Quiver.Total G → ℝ) (p : ℕ) (f : CompactlySupportedSection E) :
    0 ≤ f.schwartzNorm L p := by
  exact EtaleGroupoid.schwartzNorm_nonneg E L p f.toVanishingAtInfinitySection

/-- Vanishing of `schwartzSourceSum` at `0`. -/
@[simp] theorem schwartzSourceSum_zero (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) (x : G) :
    schwartzSourceSum E L p 0 x = 0 := by simp [schwartzSourceSum]

/-- Vanishing of `schwartzRangeSum` at `0`. -/
@[simp] theorem schwartzRangeSum_zero (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) (x : G) :
    schwartzRangeSum E L p 0 x = 0 := by simp [schwartzRangeSum]

/-- Vanishing of `schwartzFiberNorm` at `0`. -/
@[simp] theorem schwartzFiberNorm_zero (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) (x : G) :
    schwartzFiberNorm E L p 0 x = 0 := by simp [schwartzFiberNorm]

/-- Each fiberwise weighted norm is bounded by `schwartzNorm E L p f`. -/
theorem schwartzFiberNorm_le_schwartzNorm {E : Twist G} {L : Quiver.Total G → ℝ} {p : ℕ}
    {f : VanishingAtInfinitySection E} (hf : HasFiniteSchwartzNorm E L p f) (x : G) :
    schwartzFiberNorm E L p f x ≤ schwartzNorm E L p f := by
  exact Real.sqrt_le_sqrt (le_csSup hf.2.2 ⟨x, rfl⟩)

/-- Upper bound criterion for `schwartzNorm` from fiberwise bounds. -/
theorem schwartzNorm_le_of_forall_fiberNorm_le {E : Twist G} {L : Quiver.Total G → ℝ} {p : ℕ}
    {f : VanishingAtInfinitySection E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : G, schwartzFiberNorm E L p f x ≤ C) :
    schwartzNorm E L p f ≤ C := by
  by_cases hne : Nonempty G
  · refine Real.sqrt_le_iff.mpr ⟨hC, csSup_le (Set.range_nonempty _) ?_⟩
    rintro _ ⟨x, rfl⟩; exact (Real.sqrt_le_iff.mp (h x)).2
  · have hemp : (Set.range fun x : G ↦
        max (schwartzSourceSum E L p f x) (schwartzRangeSum E L p f x)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ ↦ hne ⟨x⟩
    simp [schwartzNorm, hemp, hC]

/-- Vanishing of `schwartzNorm` at `0`. -/
@[simp] theorem schwartzNorm_zero (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) :
    schwartzNorm E L p 0 = 0 :=
  le_antisymm (schwartzNorm_le_of_forall_fiberNorm_le le_rfl fun _ ↦ by simp)
    (schwartzNorm_nonneg E L p 0)

/-- Vanishing of `CompactlySupportedSection.schwartzNorm` at `0`. -/
@[simp] theorem CompactlySupportedSection.schwartzNorm_zero (E : Twist G)
    (L : Quiver.Total G → ℝ) (p : ℕ) :
    (0 : CompactlySupportedSection E).schwartzNorm L p = 0 := by
  have h0 : (0 : CompactlySupportedSection E).toVanishingAtInfinitySection = 0 := by ext; rfl
  simp [CompactlySupportedSection.schwartzNorm_def, h0]

/-- Symmetry of `schwartzNorm` under negation. -/
@[simp] theorem schwartzNorm_neg (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) :
    schwartzNorm E L p (-f) = schwartzNorm E L p f := by
  simp [schwartzNorm, schwartzSourceSum, schwartzRangeSum]

/-- The zero section has finite Schwartz norm. -/
theorem hasFiniteSchwartzNorm_zero (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) :
    HasFiniteSchwartzNorm E L p 0 :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩

/-- Supremum-norm domination $\|f\|_\infty \le \|f\|_{2,p,L}$ for non-negative $L$. -/
theorem supNorm_le_schwartzNorm {E : Twist G} {L : Quiver.Total G → ℝ}
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ)
    {f : VanishingAtInfinitySection E} (hf : HasFiniteSchwartzNorm E L p f) :
    ‖f‖ ≤ schwartzNorm E L p f := by
  refine VanishingAtInfinitySection.norm_le_of_forall_apply_le (schwartzNorm_nonneg E L p f)
    fun γ ↦ ?_
  let η : SourceFiber G γ.left := ⟨γ, rfl⟩
  have hterm : ‖f γ‖ ^ 2 ≤ schwartzSourceSum E L p f γ.left :=
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith [hL γ]))).trans
      ((hf.1 γ.left).le_tsum η fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
  have hsqrt : ‖f γ‖ ≤ schwartzFiberNorm E L p f γ.left := by
    rw [schwartzFiberNorm, Real.le_sqrt (norm_nonneg _)
      (le_max_of_le_left (schwartzSourceSum_nonneg E L p f _))]
    exact hterm.trans (le_max_left _ _)
  exact hsqrt.trans (schwartzFiberNorm_le_schwartzNorm hf γ.left)

/-- Groupoid $2$-norm domination $\|f\|_2 \le \|f\|_{2,p,L}$ for non-negative $L$. -/
theorem twoNorm_le_schwartzNorm {E : Twist G} {L : Quiver.Total G → ℝ}
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ)
    {f : VanishingAtInfinitySection E} (hf : HasFiniteSchwartzNorm E L p f) :
    twoNorm E f ≤ schwartzNorm E L p f := by
  refine twoNorm_le_of_forall_fiberTwoNorm_le (schwartzNorm_nonneg E L p f) fun x ↦ ?_
  have hsrc : sourceTwoSum E f x ≤ schwartzSourceSum E L p f x := by
    rw [sourceTwoSum_def, schwartzSourceSum_def]
    have hpt : ∀ η : SourceFiber G x, ‖f η.val‖ ^ 2 ≤ ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) :=
      fun η ↦ le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith [hL η.val]))
    exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hf.1 x)).tsum_le_tsum hpt (hf.1 x)
  have hrng : rangeTwoSum E f x ≤ schwartzRangeSum E L p f x := by
    rw [rangeTwoSum_def, schwartzRangeSum_def]
    have hpt : ∀ α : RangeFiber G x, ‖f α.val‖ ^ 2 ≤ ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) :=
      fun α ↦ le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith [hL α.val]))
    exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hf.2.1 x)).tsum_le_tsum
      hpt (hf.2.1 x)
  rw [fiberTwoNorm_def]
  exact (Real.sqrt_le_sqrt (max_le_max hsrc hrng)).trans (schwartzFiberNorm_le_schwartzNorm hf x)

/-- Monotonicity $\|f\|_{2,p,L} \le \|f\|_{2,q,L}$ for $p \le q$ and non-negative $L$. -/
theorem schwartzNorm_mono {E : Twist G} {L : Quiver.Total G → ℝ}
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) {p q : ℕ} (hpq : p ≤ q)
    {f : VanishingAtInfinitySection E} (hf : HasFiniteSchwartzNorm E L q f) :
    HasFiniteSchwartzNorm E L p f ∧ schwartzNorm E L p f ≤ schwartzNorm E L q f := by
  have hpow : ∀ γ : Quiver.Total G, (1 + L γ) ^ (2 * p) ≤ (1 + L γ) ^ (2 * q) := fun γ ↦
    pow_le_pow_right₀ (by linarith [hL γ]) (Nat.mul_le_mul_left 2 hpq)
  have hsrc : ∀ x : G, Summable (fun η : SourceFiber G x ↦ ‖f η.val‖ ^ 2 * (1 +
      L η.val) ^ (2 * p)) ∧
      schwartzSourceSum E L p f x ≤ schwartzSourceSum E L q f x := fun x ↦ by
    have hpt : ∀ η : SourceFiber G x,
        ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) ≤ ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * q) :=
      fun η ↦ mul_le_mul_of_nonneg_left (hpow η.val) (sq_nonneg _)
    have hs := Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)) hpt (hf.1 x)
    exact ⟨hs, hs.tsum_le_tsum hpt (hf.1 x)⟩
  have hrng : ∀ x : G, Summable (fun α : RangeFiber G x ↦ ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) ∧
      schwartzRangeSum E L p f x ≤ schwartzRangeSum E L q f x := fun x ↦ by
    have hpt : ∀ α : RangeFiber G x,
        ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) ≤ ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * q) :=
      fun α ↦ mul_le_mul_of_nonneg_left (hpow α.val) (sq_nonneg _)
    have hr := Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)) hpt (hf.2.1 x)
    exact ⟨hr, hr.tsum_le_tsum hpt (hf.2.1 x)⟩
  have hfib : ∀ x : G, schwartzFiberNorm E L p f x ≤ schwartzNorm E L q f := fun x ↦
    (Real.sqrt_le_sqrt (max_le_max (hsrc x).2 (hrng x).2)).trans
      (schwartzFiberNorm_le_schwartzNorm hf x)
  refine ⟨⟨fun x ↦ (hsrc x).1, fun x ↦ (hrng x).1, ⟨schwartzNorm E L q f ^ 2, ?_⟩⟩,
    schwartzNorm_le_of_forall_fiberNorm_le (schwartzNorm_nonneg E L q f) hfib⟩
  rintro _ ⟨x, rfl⟩; exact (Real.sqrt_le_iff.mp (hfib x)).2

end SchwartzDefinitions

/-! ### Triangle Inequality, Compactly Supported Sections, and Weight Rescaling -/

section SchwartzTriangle

private lemma sqrt_tsum_sq_add_le_aux {ι : Type*} (u v : ι → ℝ)
    (hu : Summable fun i ↦ u i ^ 2) (hv : Summable fun i ↦ v i ^ 2) :
    Summable (fun i ↦ (u i + v i) ^ 2) ∧
      Real.sqrt (∑' i, (u i + v i) ^ 2) ≤
        Real.sqrt (∑' i, u i ^ 2) + Real.sqrt (∑' i, v i ^ 2) := by
  have huv_prod : Summable fun i ↦ 2 * (u i * v i) := by
    have hbound : ∀ i, ‖u i * v i‖ ≤ u i ^ 2 + v i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]
    exact ((hu.add hv).of_norm_bounded hbound).mul_left 2
  have hsum : Summable fun i ↦ (u i + v i) ^ 2 := by
    have heq : (fun i ↦ (u i + v i) ^ 2) = fun i ↦ (u i ^ 2 + v i ^ 2) + 2 * (u i * v i) := by
      ext; ring
    exact heq ▸ (hu.add hv).add huv_prod
  refine ⟨hsum, Real.sqrt_le_iff.mpr ⟨by positivity, hsum.tsum_le_of_sum_le fun s ↦ ?_⟩⟩
  have hsq : ∑ i ∈ s, u i * v i ≤
      Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s u v)
  have hfin : ∑ i ∈ s, (u i + v i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, u i ^ 2) + Real.sqrt (∑ i ∈ s, v i ^ 2)) ^ 2 := by
    calc ∑ i ∈ s, (u i + v i) ^ 2
        = ∑ i ∈ s, u i ^ 2 + ∑ i ∈ s, v i ^ 2 + 2 * ∑ i ∈ s, u i * v i := by
          simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
      _ ≤ (Real.sqrt (∑ i ∈ s, u i ^ 2) + Real.sqrt (∑ i ∈ s, v i ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; linarith
  exact hfin.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr (add_le_add
    (Real.sqrt_le_sqrt (hu.sum_le_tsum s fun _ _ ↦ sq_nonneg _))
    (Real.sqrt_le_sqrt (hv.sum_le_tsum s fun _ _ ↦ sq_nonneg _))))

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] {E : Twist G}

private lemma schwartzSourceSum_add_le {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) (x : G) :
    Summable (fun η : SourceFiber G x ↦ ‖(f + g) η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) ∧
      Real.sqrt (schwartzSourceSum E L p (f + g) x) ≤
        Real.sqrt (schwartzSourceSum E L p f x) + Real.sqrt (schwartzSourceSum E L p g x) := by
  have hsq : ∀ (u : VanishingAtInfinitySection E) (η : SourceFiber G x),
      (‖u η.val‖ * |(1 + L η.val) ^ p|) ^ 2 = ‖u η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) :=
          fun u η ↦ by
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm p 2]
  have hu : Summable fun η : SourceFiber G x ↦ (‖f η.val‖ * |(1 + L η.val) ^ p|) ^ 2 :=
    (funext (hsq f)).symm ▸ hf.1 x
  have hv : Summable fun η : SourceFiber G x ↦ (‖g η.val‖ * |(1 + L η.val) ^ p|) ^ 2 :=
    (funext (hsq g)).symm ▸ hg.1 x
  obtain ⟨hsum, hle⟩ := sqrt_tsum_sq_add_le_aux _ _ hu hv
  have hpt : ∀ η : SourceFiber G x, ‖(f + g) η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) ≤
      (‖f η.val‖ * |(1 + L η.val) ^ p| + ‖g η.val‖ * |(1 + L η.val) ^ p|) ^ 2 := fun η ↦ by
    rw [← hsq (f + g) η, ← add_mul, VanishingAtInfinitySection.add_apply]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (abs_nonneg _))
  have hsum' := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)) hpt hsum
  refine ⟨hsum', ?_⟩
  rw [schwartzSourceSum_def, schwartzSourceSum_def, schwartzSourceSum_def,
    ← funext (hsq f), ← funext (hsq g)]
  exact (Real.sqrt_le_sqrt (hsum'.tsum_le_tsum hpt hsum)).trans hle

private lemma schwartzRangeSum_add_le {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) (x : G) :
    Summable (fun α : RangeFiber G x ↦ ‖(f + g) α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) ∧
      Real.sqrt (schwartzRangeSum E L p (f + g) x) ≤
        Real.sqrt (schwartzRangeSum E L p f x) + Real.sqrt (schwartzRangeSum E L p g x) := by
  have hsq : ∀ (u : VanishingAtInfinitySection E) (α : RangeFiber G x),
      (‖u α.val‖ * |(1 + L α.val) ^ p|) ^ 2 = ‖u α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) :=
          fun u α ↦ by
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm p 2]
  have hu : Summable fun α : RangeFiber G x ↦ (‖f α.val‖ * |(1 + L α.val) ^ p|) ^ 2 :=
    (funext (hsq f)).symm ▸ hf.2.1 x
  have hv : Summable fun α : RangeFiber G x ↦ (‖g α.val‖ * |(1 + L α.val) ^ p|) ^ 2 :=
    (funext (hsq g)).symm ▸ hg.2.1 x
  obtain ⟨hsum, hle⟩ := sqrt_tsum_sq_add_le_aux _ _ hu hv
  have hpt : ∀ α : RangeFiber G x, ‖(f + g) α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) ≤
      (‖f α.val‖ * |(1 + L α.val) ^ p| + ‖g α.val‖ * |(1 + L α.val) ^ p|) ^ 2 := fun α ↦ by
    rw [← hsq (f + g) α, ← add_mul, VanishingAtInfinitySection.add_apply]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (abs_nonneg _))
  have hsum' := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)) hpt hsum
  refine ⟨hsum', ?_⟩
  rw [schwartzRangeSum_def, schwartzRangeSum_def, schwartzRangeSum_def,
    ← funext (hsq f), ← funext (hsq g)]
  exact (Real.sqrt_le_sqrt (hsum'.tsum_le_tsum hpt hsum)).trans hle

/-- Pointwise triangle inequality for `schwartzFiberNorm`. -/
theorem schwartzFiberNorm_add_le {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) (x : G) :
    schwartzFiberNorm E L p (f + g) x ≤
      schwartzFiberNorm E L p f x + schwartzFiberNorm E L p g x := by
  rcases max_choice (schwartzSourceSum E L p (f + g) x) (schwartzRangeSum E L p (f + g) x)
    with hm | hm <;> rw [schwartzFiberNorm, hm]
  · exact (schwartzSourceSum_add_le hf hg x).2.trans (add_le_add
      (Real.sqrt_le_sqrt (le_max_left _ _)) (Real.sqrt_le_sqrt (le_max_left _ _)))
  · exact (schwartzRangeSum_add_le hf hg x).2.trans (add_le_add
      (Real.sqrt_le_sqrt (le_max_right _ _)) (Real.sqrt_le_sqrt (le_max_right _ _)))

/-- Closure of `HasFiniteSchwartzNorm` under addition. -/
theorem hasFiniteSchwartzNorm_add {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) :
    HasFiniteSchwartzNorm E L p (f + g) := by
  refine ⟨fun x ↦ (schwartzSourceSum_add_le hf hg x).1,
    fun x ↦ (schwartzRangeSum_add_le hf hg x).1,
    ⟨(schwartzNorm E L p f + schwartzNorm E L p g) ^ 2, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact (Real.sqrt_le_iff.mp ((schwartzFiberNorm_add_le hf hg x).trans
    (add_le_add (schwartzFiberNorm_le_schwartzNorm hf x)
      (schwartzFiberNorm_le_schwartzNorm hg x)))).2

/-- Triangle inequality for `schwartzNorm`. -/
theorem schwartzNorm_add_le {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) :
    schwartzNorm E L p (f + g) ≤ schwartzNorm E L p f + schwartzNorm E L p g :=
  schwartzNorm_le_of_forall_fiberNorm_le
    (add_nonneg (schwartzNorm_nonneg E L p f) (schwartzNorm_nonneg E L p g)) fun x ↦
    (schwartzFiberNorm_add_le hf hg x).trans
      (add_le_add (schwartzFiberNorm_le_schwartzNorm hf x)
        (schwartzFiberNorm_le_schwartzNorm hg x))

/-- Closure of `HasFiniteSchwartzNorm` under negation. -/
theorem hasFiniteSchwartzNorm_neg {L : Quiver.Total G → ℝ} {p : ℕ}
    {f : VanishingAtInfinitySection E} (hf : HasFiniteSchwartzNorm E L p f) :
    HasFiniteSchwartzNorm E L p (-f) := by
  simpa [HasFiniteSchwartzNorm, schwartzSourceSum, schwartzRangeSum] using hf

/-- Closure of `HasFiniteSchwartzNorm` under subtraction. -/
theorem hasFiniteSchwartzNorm_sub {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) :
    HasFiniteSchwartzNorm E L p (f - g) := by
  rw [sub_eq_add_neg]; exact hasFiniteSchwartzNorm_add hf (hasFiniteSchwartzNorm_neg hg)

/-- Subadditivity of `schwartzNorm` on differences. -/
theorem schwartzNorm_sub_le {L : Quiver.Total G → ℝ} {p : ℕ}
    {f g : VanishingAtInfinitySection E}
    (hf : HasFiniteSchwartzNorm E L p f) (hg : HasFiniteSchwartzNorm E L p g) :
    schwartzNorm E L p (f - g) ≤ schwartzNorm E L p f + schwartzNorm E L p g := by
  rw [sub_eq_add_neg, ← schwartzNorm_neg E L p g]
  exact schwartzNorm_add_le hf (hasFiniteSchwartzNorm_neg hg)

/-- Closure of `HasFiniteSchwartzNorm` and scalar homogeneity of `schwartzNorm`. -/
theorem schwartzNorm_smul {L : Quiver.Total G → ℝ} {p : ℕ} (c : ℂ)
    {f : VanishingAtInfinitySection E} (hf : HasFiniteSchwartzNorm E L p f) :
    HasFiniteSchwartzNorm E L p (c • f) ∧
      schwartzNorm E L p (c • f) = ‖c‖ * schwartzNorm E L p f := by
  have hfin : ∀ (z : ℂ) {u : VanishingAtInfinitySection E}, HasFiniteSchwartzNorm E L p u →
      HasFiniteSchwartzNorm E L p (z • u) ∧
        schwartzNorm E L p (z • u) ≤ ‖z‖ * schwartzNorm E L p u := fun z {u} hu ↦ by
    have hs : ∀ x : G,
        Summable (fun η : SourceFiber G x ↦ ‖(z • u) η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) ∧
          schwartzSourceSum E L p (z • u) x = ‖z‖ ^ 2 * schwartzSourceSum E L p u x := fun x ↦ by
      have heq : (fun η : SourceFiber G x ↦ ‖(z • u) η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) =
          fun η ↦ ‖z‖ ^ 2 * (‖u η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) := by
        ext η; rw [VanishingAtInfinitySection.smul_apply, norm_smul, mul_pow, mul_assoc]
      exact ⟨heq ▸ (hu.1 x).mul_left (‖z‖ ^ 2), by
        rw [schwartzSourceSum_def, schwartzSourceSum_def, heq, (hu.1 x).tsum_mul_left (‖z‖ ^ 2)]⟩
    have hr : ∀ x : G,
        Summable (fun α : RangeFiber G x ↦ ‖(z • u) α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) ∧
          schwartzRangeSum E L p (z • u) x = ‖z‖ ^ 2 * schwartzRangeSum E L p u x := fun x ↦ by
      have heq : (fun α : RangeFiber G x ↦ ‖(z • u) α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) =
          fun α ↦ ‖z‖ ^ 2 * (‖u α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) := by
        ext α; rw [VanishingAtInfinitySection.smul_apply, norm_smul, mul_pow, mul_assoc]
      exact ⟨heq ▸ (hu.2.1 x).mul_left (‖z‖ ^ 2), by
        rw [schwartzRangeSum_def, schwartzRangeSum_def, heq, (hu.2.1 x).tsum_mul_left (‖z‖ ^ 2)]⟩
    have hfib : ∀ x : G, schwartzFiberNorm E L p (z • u) x ≤ ‖z‖ * schwartzNorm E L p u :=
      fun x ↦ by
        rw [schwartzFiberNorm, (hs x).2, (hr x).2, ← mul_max_of_nonneg _ _ (sq_nonneg ‖z‖),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg z)]
        exact mul_le_mul_of_nonneg_left (schwartzFiberNorm_le_schwartzNorm hu x) (norm_nonneg z)
    refine ⟨⟨fun x ↦ (hs x).1, fun x ↦ (hr x).1, ⟨(‖z‖ * schwartzNorm E L p u) ^ 2, ?_⟩⟩,
      schwartzNorm_le_of_forall_fiberNorm_le
        (mul_nonneg (norm_nonneg z) (schwartzNorm_nonneg E L p u)) hfib⟩
    rintro _ ⟨x, rfl⟩; exact (Real.sqrt_le_iff.mp (hfib x)).2
  refine ⟨(hfin c hf).1, le_antisymm (hfin c hf).2 ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv : f = c⁻¹ • (c • f) := by ext γ; simp [inv_smul_smul₀ hc]
    have h1 : schwartzNorm E L p f ≤ ‖c‖⁻¹ * schwartzNorm E L p (c • f) := by
      conv_lhs => rw [hinv]
      simpa [norm_inv] using (hfin c⁻¹ (hfin c hf).1).2
    exact (mul_le_mul_of_nonneg_left h1 hpos.le).trans_eq (mul_inv_cancel_left₀ hpos.ne' _)

end SchwartzTriangle

section SchwartzCompactAndRescaling

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] {E : Twist G}

/-- Multiplication of a compactly supported section by the continuous weight $(1 + L)^p$. -/
noncomputable def weightCompactSection (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (hLcont : Continuous L) (g : CompactlySupportedSection E) : CompactlySupportedSection E :=
  CompactlySupportedSection.smulRealContinuousMap
    ⟨schwartzWeight L p, (continuous_const.add hLcont).pow p⟩ g

/-- Pointwise formula for `weightCompactSection`. -/
@[simp] theorem weightCompactSection_apply (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (hLcont : Continuous L) (g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    weightCompactSection E L p hLcont g γ = (((1 + L γ) ^ p : ℝ) : ℂ) • g γ := by
  rw [weightCompactSection, CompactlySupportedSection.smulRealContinuousMap_apply]
  change (schwartzWeight L p γ : ℂ) • g γ = _; rw [schwartzWeight_apply]

/-- Support containment for `weightCompactSection`. -/
theorem sectionSupport_weightCompactSection_subset (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (hLcont : Continuous L) (g : CompactlySupportedSection E) :
    sectionSupport E (weightCompactSection E L p hLcont g).toFun ⊆ sectionSupport E g.toFun :=
  (CompactlySupportedSection.sectionSupport_smulRealContinuousMap_subset _ g).trans
    Set.inter_subset_right

/-- Multiplication of a compactly supported section by the inverse weight $(1 + L)^{-p}$. -/
noncomputable def unweightCompactSection (E : Twist G) (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (h : CompactlySupportedSection E) : CompactlySupportedSection E :=
  have hcont_pow : Continuous fun γ : Quiver.Total G ↦ (1 + L γ) ^ p :=
    (continuous_const.add hLcont).pow p
  CompactlySupportedSection.smulRealContinuousMap
    ⟨fun γ ↦ ((1 + L γ) ^ p)⁻¹,
      hcont_pow.inv₀ fun γ ↦ (pow_pos (by linarith [hL γ]) p).ne'⟩ h

/-- Pointwise formula for `unweightCompactSection`. -/
@[simp] theorem unweightCompactSection_apply (E : Twist G) (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (h : CompactlySupportedSection E) (γ : Quiver.Total G) :
    unweightCompactSection E L hL p hLcont h γ = ((((1 + L γ) ^ p)⁻¹ : ℝ) : ℂ) • h γ := by
  exact CompactlySupportedSection.smulRealContinuousMap_apply _ h γ

/-- Support containment for `unweightCompactSection`. -/
theorem sectionSupport_unweightCompactSection_subset (E : Twist G) (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (h : CompactlySupportedSection E) :
    sectionSupport E (unweightCompactSection E L hL p hLcont h).toFun ⊆
      sectionSupport E h.toFun :=
  (CompactlySupportedSection.sectionSupport_smulRealContinuousMap_subset _ h).trans
    Set.inter_subset_right

variable [IsEtaleGroupoid G]

/-- Every compactly supported section has finite Schwartz norm for any continuous $L$. -/
theorem CompactlySupportedSection.hasFiniteSchwartzNorm {L : Quiver.Total G → ℝ}
    (hLcont : Continuous L) (p : ℕ) (f : CompactlySupportedSection E) :
    HasFiniteSchwartzNorm E L p f.toVanishingAtInfinitySection := by
  let K := sectionSupport E f.toFun
  have hK : IsCompact K := f.hasCompactSupport_toFun
  have hcont_w : Continuous (schwartzWeight L p) := (continuous_const.add hLcont).pow p
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ K, |schwartzWeight L p γ| ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨γ₀, _, hmax⟩ := hK.exists_isMaxOn hKne hcont_w.norm.continuousOn
      exact ⟨‖schwartzWeight L p γ₀‖, norm_nonneg _, fun γ hγK ↦ hmax hγK⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, le_rfl, fun γ hγK ↦ by simp [hKne] at hγK⟩
  have hs0 : ∀ x : G, ∀ η : SourceFiber G x,
      η ∉ CompactlySupportedSection.sourceSupportFinset f x →
        ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) = 0 := fun x η hη ↦ by
    have hf0 : f η.val = 0 := by
      by_contra hne
      exact hη (CompactlySupportedSection.mem_sourceSupportFinset_of_apply_ne_zero hne)
    simp [hf0]
  have hr0 : ∀ x : G, ∀ α : RangeFiber G x,
      α ∉ CompactlySupportedSection.rangeSupportFinset f x →
        ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) = 0 := fun x α hα ↦ by
    have hf0 : f α.val = 0 := by
      by_contra hne
      exact hα (CompactlySupportedSection.mem_rangeSupportFinset_of_apply_ne_zero hne)
    simp [hf0]
  have hpt : ∀ γ : Quiver.Total G, ‖f γ‖ ^ 2 * (1 + L γ) ^ (2 * p) ≤ M ^ 2 * ‖f γ‖ ^ 2 := by
    intro γ
    by_cases hγK : γ ∈ K
    · have hw : (1 + L γ) ^ (2 * p) ≤ M ^ 2 := by
        have hsq := (sq_le_sq₀ (abs_nonneg _) hM0).mpr (hM γ hγK)
        rwa [sq_abs, schwartzWeight_apply, ← pow_mul, mul_comm p 2] at hsq
      exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (mul_comm _ _)
    · have hf0 : f γ = 0 := by by_contra hne; exact hγK (subset_closure hne)
      simp [hf0]
  refine ⟨fun x ↦ summable_of_ne_finset_zero (hs0 x),
    fun x ↦ summable_of_ne_finset_zero (hr0 x), ⟨(M * f.iNorm) ^ 2, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; refine max_le ?_ ?_
  · change (∑' η : SourceFiber G x, ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p)) ≤ (M * f.iNorm) ^ 2
    rw [tsum_eq_sum (hs0 x)]
    refine ((le_of_le_of_eq (Finset.sum_le_sum fun η _ ↦ hpt η.val)
      (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _) (sq_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) f.iNorm_nonneg).mpr
          (CompactlySupportedSection.sourceL1Norm_le_iNorm f x)) (sq_nonneg _)).trans_eq (by ring))
  · change (∑' α : RangeFiber G x, ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p)) ≤ (M * f.iNorm) ^ 2
    rw [tsum_eq_sum (hr0 x)]
    refine ((le_of_le_of_eq (Finset.sum_le_sum fun α _ ↦ hpt α.val)
      (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _) (sq_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) f.iNorm_nonneg).mpr
          (CompactlySupportedSection.rangeL1Norm_le_iNorm f x)) (sq_nonneg _)).trans_eq (by ring))

/-- Every compactly supported section belongs to `SchwartzSobolevSpace E L p`. -/
theorem CompactlySupportedSection.mem_schwartzSobolevSpace {L : Quiver.Total G → ℝ}
    (hLcont : Continuous L) (p : ℕ) (f : CompactlySupportedSection E) :
    f.toVanishingAtInfinitySection ∈ SchwartzSobolevSpace E L p :=
  ⟨f.hasFiniteSchwartzNorm hLcont p, fun _ hε ↦ ⟨f, by simpa using hε⟩⟩

/-- Every compactly supported section belongs to `SchwartzSpace E L`. -/
theorem CompactlySupportedSection.mem_schwartzSpace {L : Quiver.Total G → ℝ}
    (hLcont : Continuous L) (f : CompactlySupportedSection E) :
    f.toVanishingAtInfinitySection ∈ SchwartzSpace E L :=
  Set.mem_iInter.mpr fun p ↦ f.mem_schwartzSobolevSpace hLcont p

/-- Antitonicity $H^{2,L,q}(\Sigma; G) \subseteq H^{2,L,p}(\Sigma; G)$ for $p \le q$. -/
theorem schwartzSobolevSpace_antitone {L : Quiver.Total G → ℝ}
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (hLcont : Continuous L) {p q : ℕ} (hpq : p ≤ q) :
    SchwartzSobolevSpace E L q ⊆ SchwartzSobolevSpace E L p := fun f ⟨hf_fin, hf_approx⟩ ↦
  ⟨(schwartzNorm_mono hL hpq hf_fin).1, fun ε hε ↦ by
    obtain ⟨g, hg⟩ := hf_approx ε hε
    exact ⟨g, (schwartzNorm_mono hL hpq
      (hasFiniteSchwartzNorm_sub hf_fin (g.hasFiniteSchwartzNorm hLcont q))).2.trans_lt hg⟩⟩

/-- Equality $\bigcap_{p \in \mathbb{N}} H^{2,L,p}(\Sigma; G) =
\bigcap_{p \ge 1} H^{2,L,p}(\Sigma; G)$ for any continuous non-negative $L$. -/
theorem schwartzSpace_eq_biInter_pos {L : Quiver.Total G → ℝ}
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (hLcont : Continuous L) :
    SchwartzSpace E L = ⋂ (p : ℕ) (_ : 1 ≤ p), SchwartzSobolevSpace E L p := by
  ext f; simp only [mem_schwartzSpace_iff, Set.mem_iInter]
  refine ⟨fun h p _ ↦ h p, fun h p ↦ ?_⟩
  rcases p.eq_zero_or_pos with rfl | hp
  · exact schwartzSobolevSpace_antitone hL hLcont (Nat.zero_le 1) (h 1 le_rfl)
  · exact h p hp

/-- Weighted $C_0(\Sigma; G)$ section $(1 + L)^p \cdot f$ for $f \in H^{2,L,p}(\Sigma; G)$. -/
noncomputable def weightVanishingSection (E : Twist G) (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (f : VanishingAtInfinitySection E) (hf : f ∈ SchwartzSobolevSpace E L p) :
    VanishingAtInfinitySection E where
  toFun γ := (schwartzWeight L p γ : ℂ) • f γ
  continuous_toFun := f.continuous_toFun.smul_continuousMap
    ⟨fun γ ↦ (schwartzWeight L p γ : ℂ),
      Complex.continuous_ofReal.comp ((continuous_const.add hLcont).pow p)⟩
  tendsto_norm_cocompact := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun _ ↦ ha.trans_le (norm_nonneg _),
      fun ε hε ↦ ?_⟩
    obtain ⟨g, hg⟩ := hf.2 (ε / 2) (half_pos hε)
    have hmem : (sectionSupport E g.toFun)ᶜ ∈ cocompact (Quiver.Total G) :=
      Filter.mem_cocompact.mpr ⟨sectionSupport E g.toFun, g.hasCompactSupport_toFun, Set.Subset.rfl⟩
    filter_upwards [hmem] with γ hγK
    have hg0 : g γ = 0 := by by_contra hne; exact hγK (subset_closure hne)
    have hfg_apply : (f - g.toVanishingAtInfinitySection) γ = f γ := by
      change f γ - g γ = f γ; rw [hg0, sub_zero]
    have hnorm_eq : ‖(schwartzWeight L p γ : ℂ) • f γ‖ =
        ‖(f - g.toVanishingAtInfinitySection) γ‖ * (1 + L γ) ^ p := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, schwartzWeight_apply,
        abs_of_nonneg (pow_nonneg (by linarith [hL γ]) p), hfg_apply, mul_comm]
    let η : SourceFiber G γ.left := ⟨γ, rfl⟩
    have hfg_fin : HasFiniteSchwartzNorm E L p (f - g.toVanishingAtInfinitySection) :=
      hasFiniteSchwartzNorm_sub hf.1 (g.hasFiniteSchwartzNorm hLcont p)
    have hsq_le : (‖(f - g.toVanishingAtInfinitySection) γ‖ * (1 + L γ) ^ p) ^ 2 ≤
        schwartzSourceSum E L p (f - g.toVanishingAtInfinitySection) γ.left := by
      have heq : (‖(f - g.toVanishingAtInfinitySection) γ‖ * (1 + L γ) ^ p) ^ 2 =
          ‖(f - g.toVanishingAtInfinitySection) γ‖ ^ 2 * (1 + L γ) ^ (2 * p) := by
        rw [mul_pow, ← pow_mul, mul_comm p 2]
      exact heq ▸ (hfg_fin.1 γ.left).le_tsum η fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _)
    have h1 : ‖(f - g.toVanishingAtInfinitySection) γ‖ * (1 + L γ) ^ p ≤
        schwartzFiberNorm E L p (f - g.toVanishingAtInfinitySection) γ.left := by
      rw [schwartzFiberNorm, Real.le_sqrt
        (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [hL γ]) p))
        (le_max_of_le_left (schwartzSourceSum_nonneg E L p _ _))]
      exact hsq_le.trans (le_max_left _ _)
    rw [hnorm_eq]
    exact (h1.trans (schwartzFiberNorm_le_schwartzNorm hfg_fin γ.left)).trans_lt
      (hg.trans (by linarith))

/-- Pointwise evaluation formula for `weightVanishingSection`. -/
@[simp] theorem weightVanishingSection_apply (E : Twist G) (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (f : VanishingAtInfinitySection E) (hf : f ∈ SchwartzSobolevSpace E L p)
    (γ : Quiver.Total G) :
    weightVanishingSection E L hL p hLcont f hf γ = (((1 + L γ) ^ p : ℝ) : ℂ) • f γ := by
  change (schwartzWeight L p γ : ℂ) • f γ = (((1 + L γ) ^ p : ℝ) : ℂ) • f γ
  rw [schwartzWeight_apply]

/-- Weighting by $(1 + L)^p > 0$ preserves open support. -/
@[simp] theorem sectionOpenSupport_weightVanishingSection (E : Twist G) (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (f : VanishingAtInfinitySection E) (hf : f ∈ SchwartzSobolevSpace E L p) :
    sectionOpenSupport E (weightVanishingSection E L hL p hLcont f hf).toFun =
      sectionOpenSupport E f.toFun := by
  ext γ; simp only [mem_sectionOpenSupport_iff]
  rw [show (weightVanishingSection E L hL p hLcont f hf).toFun γ =
    weightVanishingSection E L hL p hLcont f hf γ from rfl, weightVanishingSection_apply]
  have hne : (((1 + L γ) ^ p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (by linarith [hL γ]) p).ne'
  exact smul_ne_zero_iff.trans (and_iff_right_of_imp fun _ ↦ hne)

/-- Rescaling identity $\|f\|_{2,p,L} = \|(1 + L)^p \cdot f\|_2$ on $H^{2,L,p}(\Sigma; G)$. -/
theorem schwartzNorm_eq_twoNorm_mul_weight (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (f : VanishingAtInfinitySection E) (hf : f ∈ SchwartzSobolevSpace E L p) :
    schwartzNorm E L p f = twoNorm E (weightVanishingSection E L hL p hLcont f hf) := by
  have hpt : ∀ γ : Quiver.Total G,
      ‖weightVanishingSection E L hL p hLcont f hf γ‖ ^ 2 =
        ‖f γ‖ ^ 2 * (1 + L γ) ^ (2 * p) := fun γ ↦ by
    rw [weightVanishingSection_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by linarith [hL γ]) p), mul_pow, mul_comm, ← pow_mul,
      mul_comm p 2]
  have hs : ∀ x : G, sourceTwoSum E (weightVanishingSection E L hL p hLcont f hf) x =
      schwartzSourceSum E L p f x := fun x ↦ by
    rw [sourceTwoSum_def, schwartzSourceSum_def]; exact tsum_congr fun η ↦ hpt η.val
  have hr : ∀ x : G, rangeTwoSum E (weightVanishingSection E L hL p hLcont f hf) x =
      schwartzRangeSum E L p f x := fun x ↦ by
    rw [rangeTwoSum_def, schwartzRangeSum_def]; exact tsum_congr fun α ↦ hpt α.val
  rw [schwartzNorm_def, twoNorm_def]; simp only [hs, hr]

/-- For $f \in H^{2,L,p}(\Sigma; G)$, the weighted section $(1 + L)^p \cdot f$ belongs to
`L2Section E` and satisfies $\|(f - (1 + L)^{-p} h)\|_{2,p,L} = \|(1 + L)^p f - h\|_2$ for every
$h \in C_c(\Sigma; G)$. -/
theorem mem_l2Section_weightVanishingSection (L : Quiver.Total G → ℝ)
    (hL : ∀ γ : Quiver.Total G, 0 ≤ L γ) (p : ℕ) (hLcont : Continuous L)
    (f : VanishingAtInfinitySection E) (hf : f ∈ SchwartzSobolevSpace E L p) :
    weightVanishingSection E L hL p hLcont f hf ∈ L2Section E ∧
      ∀ h : CompactlySupportedSection E,
        schwartzNorm E L p
            (f - (unweightCompactSection E L hL p hLcont h).toVanishingAtInfinitySection) =
          twoNorm E
            (weightVanishingSection E L hL p hLcont f hf - h.toVanishingAtInfinitySection) := by
  let wf := weightVanishingSection E L hL p hLcont f hf
  have hpt : ∀ (u : VanishingAtInfinitySection E) (γ : Quiver.Total G),
      ‖(((1 + L γ) ^ p : ℝ) : ℂ) • u γ‖ ^ 2 = ‖u γ‖ ^ 2 * (1 + L γ) ^ (2 * p) := fun u γ ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by linarith [hL γ]) p), mul_pow, mul_comm, ← pow_mul,
      mul_comm p 2]
  have hnorm_eq : ∀ (u v : VanishingAtInfinitySection E),
      (∀ γ, ‖u γ‖ ^ 2 = ‖v γ‖ ^ 2 * (1 + L γ) ^ (2 * p)) →
      twoNorm E u = schwartzNorm E L p v := fun u v huv ↦ by
    have hs : ∀ x : G, sourceTwoSum E u x = schwartzSourceSum E L p v x := fun x ↦ by
      rw [sourceTwoSum_def, schwartzSourceSum_def]; exact tsum_congr fun η ↦ huv η.val
    have hr : ∀ x : G, rangeTwoSum E u x = schwartzRangeSum E L p v x := fun x ↦ by
      rw [rangeTwoSum_def, schwartzRangeSum_def]; exact tsum_congr fun α ↦ huv α.val
    rw [twoNorm_def, schwartzNorm_def]; simp only [hs, hr]
  refine ⟨mem_l2Section_iff.mpr ⟨⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩, fun ε hε ↦ ?_⟩, fun h ↦ ?_⟩
  · have heq : (fun η : SourceFiber G x ↦ ‖wf η.val‖ ^ 2) =
        fun η ↦ ‖f η.val‖ ^ 2 * (1 + L η.val) ^ (2 * p) := by
      ext η; simpa [wf, weightVanishingSection_apply] using hpt f η.val
    exact heq ▸ hf.1.1 x
  · have heq : (fun α : RangeFiber G x ↦ ‖wf α.val‖ ^ 2) =
        fun α ↦ ‖f α.val‖ ^ 2 * (1 + L α.val) ^ (2 * p) := by
      ext α; simpa [wf, weightVanishingSection_apply] using hpt f α.val
    exact heq ▸ hf.1.2.1 x
  · obtain ⟨B, hB⟩ := hf.1.2.2
    refine ⟨B, ?_⟩; rintro _ ⟨x, rfl⟩
    have hs : sourceTwoSum E wf x = schwartzSourceSum E L p f x := by
      rw [sourceTwoSum_def, schwartzSourceSum_def]
      exact tsum_congr fun η ↦ by simpa [wf, weightVanishingSection_apply] using hpt f η.val
    have hr : rangeTwoSum E wf x = schwartzRangeSum E L p f x := by
      rw [rangeTwoSum_def, schwartzRangeSum_def]
      exact tsum_congr fun α ↦ by simpa [wf, weightVanishingSection_apply] using hpt f α.val
    change max (sourceTwoSum E wf x) (rangeTwoSum E wf x) ≤ B
    rw [hs, hr]; exact hB ⟨x, rfl⟩
  · obtain ⟨g, hg⟩ := hf.2 ε hε
    refine ⟨weightCompactSection E L p hLcont g, (hnorm_eq _ _ fun γ ↦ ?_).trans_lt hg⟩
    have hsub : (wf - (weightCompactSection E L p hLcont g).toVanishingAtInfinitySection) γ =
        (((1 + L γ) ^ p : ℝ) : ℂ) • (f - g.toVanishingAtInfinitySection) γ := by
      simp [wf, weightVanishingSection_apply, smul_sub]
    rw [hsub]; exact hpt (f - g.toVanishingAtInfinitySection) γ
  · refine (hnorm_eq _ _ fun γ ↦ ?_).symm
    have hpos : 0 < (1 + L γ) ^ p := pow_pos (by linarith [hL γ]) p
    have hmul_inv : (((1 + L γ) ^ p : ℝ) : ℂ) * ((((1 + L γ) ^ p)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
    have hsub : (wf - h.toVanishingAtInfinitySection) γ =
        (((1 + L γ) ^ p : ℝ) : ℂ) •
          (f - (unweightCompactSection E L hL p hLcont h).toVanishingAtInfinitySection) γ := by
      simp only [VanishingAtInfinitySection.sub_apply,
        CompactlySupportedSection.toVanishingAtInfinitySection_apply,
        unweightCompactSection_apply, wf, weightVanishingSection_apply]
      rw [smul_sub, smul_smul, hmul_inv, one_smul]
    rw [hsub, hpt _ γ]

end SchwartzCompactAndRescaling

/-! ### Rapid Decay Property and Embedding into $C_r^*(\Sigma; G)$ -/

section RapidDecay

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

/-- The rapid decay property of Hou (2017) and Weygandt (2024): a twist `E : Twist G` has the
rapid decay property with respect to a length function `L` if there exist $c > 0$ and $p \ge 1$
such that $\|g\|_r \le c \|g\|_{2,p,L}$ for all $g \in C_c(\Sigma; G)$. -/
@[expose] def HasRapidDecay (E : Twist G) (L : Quiver.Total G → ℝ) : Prop :=
  ∃ (c : ℝ) (p : ℕ), 0 < c ∧ 1 ≤ p ∧
    ∀ g : CompactlySupportedSection E, g.reducedNorm ≤ c * g.schwartzNorm L p

/-- Definitional formula for `HasRapidDecay`. -/
theorem hasRapidDecay_def (E : Twist G) (L : Quiver.Total G → ℝ) :
    HasRapidDecay E L ↔ ∃ (c : ℝ) (p : ℕ), 0 < c ∧ 1 ≤ p ∧
      ∀ g : CompactlySupportedSection E, g.reducedNorm ≤ c * g.schwartzNorm L p := Iff.rfl

/-- Logical equivalence for `HasRapidDecay`. -/
theorem hasRapidDecay_iff {E : Twist G} {L : Quiver.Total G → ℝ} :
    HasRapidDecay E L ↔ ∃ (c : ℝ) (p : ℕ), 0 < c ∧ 1 ≤ p ∧
      ∀ g : CompactlySupportedSection E, g.reducedNorm ≤ c * g.schwartzNorm L p := Iff.rfl

/-- Canonical bounded injective embedding of $H^{2,L,p}(\Sigma; G)$ into $C_r^*(\Sigma; G)$ under
a $(c, p)$-rapid decay bound (Weygandt 2024, Proposition 2.13): every
$f \in H^{2,L,p}(\Sigma; G)$ is the Fourier-coefficient section `fourierCoeff a` of a unique
$a \in C_r^*(\Sigma; G)$, satisfying $\|a\| \le c \|f\|_{2,p,L}$ and
$\|a - \Pi(g)\| \le c \|f - g\|_{2,p,L}$ for all $g \in C_c(\Sigma; G)$. -/
theorem exists_reducedCStar_fourierCoeff_eq_of_hasRapidDecay {E : Twist G}
    {L : Quiver.Total G → ℝ} (hL : IsLengthFunction L) (hLcont : Continuous L)
    {c : ℝ} {p : ℕ} (hc : 0 < c)
    (hrd : ∀ g : CompactlySupportedSection E, g.reducedNorm ≤ c * g.schwartzNorm L p)
    {f : VanishingAtInfinitySection E} (hf : f ∈ SchwartzSobolevSpace E L p) :
    ∃! a : ReducedGroupoidCStar E, fourierCoeff a = f ∧ ‖a‖ ≤ c * schwartzNorm E L p f ∧
      ∀ g : CompactlySupportedSection E,
        ‖a - toReducedGroupoidCStar E g‖ ≤
          c * schwartzNorm E L p (f - g.toVanishingAtInfinitySection) := by
  have hex : ∀ n : ℕ, ∃ g : CompactlySupportedSection E,
      schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hf.2 (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg using hex
  have hsub_le : ∀ g₁ g₂ : CompactlySupportedSection E,
      (g₁ - g₂).schwartzNorm L p ≤
        schwartzNorm E L p (f - g₂.toVanishingAtInfinitySection) +
          schwartzNorm E L p (f - g₁.toVanishingAtInfinitySection) := fun g₁ g₂ ↦ by
    have hdiff_eq : (g₁ - g₂).toVanishingAtInfinitySection =
        (f - g₂.toVanishingAtInfinitySection) - (f - g₁.toVanishingAtInfinitySection) := by
      ext γ; simp [CompactlySupportedSection.sub_apply]
    rw [CompactlySupportedSection.schwartzNorm_def, hdiff_eq]
    exact schwartzNorm_sub_le
      (hasFiniteSchwartzNorm_sub hf.1 (g₂.hasFiniteSchwartzNorm hLcont p))
      (hasFiniteSchwartzNorm_sub hf.1 (g₁.hasFiniteSchwartzNorm hLcont p))
  have hcauchy : CauchySeq fun n : ℕ ↦ toReducedGroupoidCStar E (g n) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (mul_pos two_pos hc))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, ← CompactlySupportedSection.reducedNorm_def]
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    calc (g m - g n).reducedNorm
        ≤ c * (g m - g n).schwartzNorm L p := hrd (g m - g n)
      _ ≤ c * (schwartzNorm E L p (f - (g n).toVanishingAtInfinitySection) +
            schwartzNorm E L p (f - (g m).toVanishingAtInfinitySection)) :=
          mul_le_mul_of_nonneg_left (hsub_le (g m) (g n)) hc.le
      _ < c * (2 * (1 / ((N : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left (by linarith [hg m, hg n]) hc
      _ < c * (2 * (ε / (2 * c))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hN two_pos) hc
      _ = ε := by field_simp [hc.ne']
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbound : ∀ g₀ : CompactlySupportedSection E,
      ‖a - toReducedGroupoidCStar E g₀‖ ≤
        c * schwartzNorm E L p (f - g₀.toVanishingAtInfinitySection) := fun g₀ ↦ by
    let s₀ := schwartzNorm E L p (f - g₀.toVanishingAtInfinitySection)
    have htend_rhs : Tendsto (fun n : ℕ ↦ c * (s₀ + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (c * s₀)) := by
      have h0 : Tendsto (fun n : ℕ ↦ s₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s₀ + 0)) :=
        (tendsto_const_nhds (x := s₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h0; exact (tendsto_const_nhds (x := c)).mul h0
    refine le_of_tendsto_of_tendsto' (tendsto_norm.comp (ha.sub tendsto_const_nhds))
      htend_rhs fun n ↦ ?_
    change ‖toReducedGroupoidCStar E (g n) - toReducedGroupoidCStar E g₀‖ ≤ _
    rw [← map_sub, ← CompactlySupportedSection.reducedNorm_def]
    exact (hrd (g n - g₀)).trans ((mul_le_mul_of_nonneg_left (hsub_le (g n) g₀) hc.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [hg n]) hc.le))
  have hfc : fourierCoeff a = f := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨g₀, hg₀⟩ := hf.2 (ε / (2 * (c + 1))) (by positivity)
    have hfin_diff := hasFiniteSchwartzNorm_sub hf.1 (g₀.hasFiniteSchwartzNorm hLcont p)
    have h1 : ‖fourierCoeff a - g₀.toVanishingAtInfinitySection‖ ≤
        c * schwartzNorm E L p (f - g₀.toVanishingAtInfinitySection) := by
      have hmap : fourierCoeff a - g₀.toVanishingAtInfinitySection =
          fourierCoeff (a - toReducedGroupoidCStar E g₀) := by
        rw [map_sub, fourierCoeff_toReducedGroupoidCStar]
      exact hmap ▸ (norm_fourierCoeff_le (a - toReducedGroupoidCStar E g₀)).trans (hbound g₀)
    have h2 := supNorm_le_schwartzNorm hL.nonneg p hfin_diff
    have h1_lt : c * schwartzNorm E L p (f - g₀.toVanishingAtInfinitySection) < ε / 2 :=
      ((mul_le_mul_of_nonneg_right (by linarith : c ≤ c + 1)
        (schwartzNorm_nonneg _ _ _ _)).trans_lt
        (mul_lt_mul_of_pos_left hg₀ (by positivity))).trans_eq
        (by field_simp [show c + 1 ≠ 0 by positivity])
    have h2_lt : schwartzNorm E L p (f - g₀.toVanishingAtInfinitySection) < ε / 2 :=
      hg₀.trans_le (by gcongr; linarith)
    calc ‖fourierCoeff a - f‖
        = ‖(fourierCoeff a - g₀.toVanishingAtInfinitySection) -
            (f - g₀.toVanishingAtInfinitySection)‖ := by congr 1; abel
      _ ≤ ‖fourierCoeff a - g₀.toVanishingAtInfinitySection‖ +
            ‖f - g₀.toVanishingAtInfinitySection‖ := norm_sub_le _ _
      _ ≤ ε := by linarith
  have hnorm_a : ‖a‖ ≤ c * schwartzNorm E L p f := by
    have h0 : (0 : CompactlySupportedSection E).toVanishingAtInfinitySection = 0 := by ext; rfl
    simpa [h0] using hbound 0
  exact ⟨a, ⟨hfc, hnorm_a, hbound⟩, fun b hb ↦ fourierCoeff_injective (hb.1.trans hfc.symm)⟩

end RapidDecay

end CStarAlgebra.EtaleGroupoid
