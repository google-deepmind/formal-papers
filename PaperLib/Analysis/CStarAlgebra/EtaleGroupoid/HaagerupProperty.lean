/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.PositiveDefiniteMultiplier
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

import PaperLib.Analysis.CompletelyMonotone.Schoenberg

/-!
# Locally Proper Negative Type Functions and the Haagerup Property

Given a locally compact Hausdorff étale groupoid `G`, this module formalizes locally proper
negative type functions and the groupoid Haagerup approximation property following
Kwaśniewski–Li–Skalski:

1. **Net and sequential Haagerup properties (`HasGroupoidHaagerupProperty`,
   `HasSequentialGroupoidHaagerupProperty`, `hasGroupoidHaagerupProperty_iff_sequential`)**:
   approximation of $1$ uniformly on compact subsets of $G$ by continuous normalized
   positive-definite functions that vanish at infinity on $G_K^K = s^{-1}(K) \cap r^{-1}(K)$ for
   every compact $K \subseteq G^{(0)}$, and equivalence between the directed-net and sequential
   formulations on $\sigma$-compact locally compact Hausdorff étale groupoids.
2. **Locally proper negative type functions (`IsLocallyProperNegativeType`,
   `haagerup_iff_locallyProperNegativeType`,
   `hasGroupoidHaagerupProperty_iff_locallyProperNegativeType`)**:
   equivalence between the Haagerup property and the existence of a continuous normalized
   conditionally negative definite function $\psi \colon G \to \mathbb{R}$ for which
   $(\psi, s, r) \colon G \to \mathbb{R} \times G^{(0)} \times G^{(0)}$ is proper.
3. **Non-triviality criteria (`IsLocallyProperNegativeType.ne_zero_of_not_isCompact_fiber`,
   `IsLocallyProperNegativeType.exists_ne_zero`,
   `HasGroupoidHaagerupProperty.exists_ne_zero_isLocallyProperNegativeType`)**:
   any locally proper negative type function is non-zero when some compact $K \subseteq G^{(0)}$
   has non-compact $G_K^K$, and whenever $G^{(0)} \neq G$ one can perturb $\psi$ by the clopen
   complement indicator $1 - \mathbf{1}_{G^{(0)}}$ to obtain a non-zero locally proper negative
   type function.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.HasGroupoidHaagerupProperty`,
  `CStarAlgebra.EtaleGroupoid.HasSequentialGroupoidHaagerupProperty`,
  `CStarAlgebra.EtaleGroupoid.hasGroupoidHaagerupProperty_iff_sequential`
* `CStarAlgebra.EtaleGroupoid.IsLocallyProperNegativeType`,
  `CStarAlgebra.EtaleGroupoid.haagerup_iff_locallyProperNegativeType`,
  `CStarAlgebra.EtaleGroupoid.hasGroupoidHaagerupProperty_iff_locallyProperNegativeType`
* `CStarAlgebra.EtaleGroupoid.IsLocallyProperNegativeType.ne_zero_of_not_isCompact_fiber`,
  `CStarAlgebra.EtaleGroupoid.IsLocallyProperNegativeType.exists_ne_zero`,
  `CStarAlgebra.EtaleGroupoid.exists_ne_zero_isLocallyProperNegativeType`

## References

* B. K. Kwaśniewski, X. Li, and A. Skalski, *The Haagerup property for twisted groupoid dynamical
  systems*, J. Funct. Anal. 283 (2022), no. 6, Paper No. 109584, Definition 5.1 and
  Proposition 5.4.
* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg, and A. Valette, *Groups with the Haagerup
  Property*, Progress in Mathematics 197, Birkhäuser, 2001.
* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ComplexOrder
open Filter CategoryTheory Matrix

namespace CStarAlgebra.EtaleGroupoid

/-! ### Haagerup Approximation Properties and Locally Proper Negative Type -/

/-- The *Haagerup property* for a topological groupoid $G$ (Kwaśniewski–Li–Skalski, Definition 5.1):
existence of a directed net $(k_i)_{i \in I}$ of continuous normalized positive-definite functions
on $G$ that vanish at infinity on $G_K^K = s^{-1}(K) \cap r^{-1}(K)$ for every compact
$K \subseteq G^{(0)}$ and converge uniformly to $1$ on compact subsets of $G$. -/
def HasGroupoidHaagerupProperty.{u, v} (G : Type u) [Category.{v} G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  ∃ (I : Type (max u v)) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
    (k : I → Quiver.Total G → ℂ),
    (∀ i : I, IsGroupoidPositiveDefinite (k i)) ∧
    (∀ i : I, Continuous (k i)) ∧
    (∀ (i : I) (x : G), k i (gunit x) = 1) ∧
    (∀ (i : I) (K : Set G), IsCompact K →
      Tendsto (k i)
        (cocompact (Quiver.Total G) ⊓
          𝓟 (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K))
        (𝓝 0)) ∧
    (∀ K : Set (Quiver.Total G), IsCompact K →
      TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K)

/-- Definitional formula for `HasGroupoidHaagerupProperty`. -/
theorem hasGroupoidHaagerupProperty_def.{u, v} (G : Type u) [Category.{v} G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    HasGroupoidHaagerupProperty G ↔
      ∃ (I : Type (max u v)) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
        (k : I → Quiver.Total G → ℂ),
        (∀ i : I, IsGroupoidPositiveDefinite (k i)) ∧
        (∀ i : I, Continuous (k i)) ∧
        (∀ (i : I) (x : G), k i (gunit x) = 1) ∧
        (∀ (i : I) (K : Set G), IsCompact K →
          Tendsto (k i)
            (cocompact (Quiver.Total G) ⊓
              𝓟 (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K))
            (𝓝 0)) ∧
        (∀ K : Set (Quiver.Total G), IsCompact K →
          TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K) := by rfl

/-- Characterization of `HasGroupoidHaagerupProperty`. -/
@[simp] theorem hasGroupoidHaagerupProperty_iff.{u, v} (G : Type u) [Category.{v} G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    HasGroupoidHaagerupProperty G ↔
      ∃ (I : Type (max u v)) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
        (k : I → Quiver.Total G → ℂ),
        (∀ i : I, IsGroupoidPositiveDefinite (k i)) ∧
        (∀ i : I, Continuous (k i)) ∧
        (∀ (i : I) (x : G), k i (gunit x) = 1) ∧
        (∀ (i : I) (K : Set G), IsCompact K →
          Tendsto (k i)
            (cocompact (Quiver.Total G) ⊓
              𝓟 (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K))
            (𝓝 0)) ∧
        (∀ K : Set (Quiver.Total G), IsCompact K →
          TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K) := by rfl

/-- The *sequential Haagerup property* for a topological groupoid $G$. -/
def HasSequentialGroupoidHaagerupProperty (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  ∃ k : ℕ → Quiver.Total G → ℂ,
    (∀ n : ℕ, IsGroupoidPositiveDefinite (k n)) ∧
    (∀ n : ℕ, Continuous (k n)) ∧
    (∀ (n : ℕ) (x : G), k n (gunit x) = 1) ∧
    (∀ (n : ℕ) (K : Set G), IsCompact K →
      Tendsto (k n)
        (cocompact (Quiver.Total G) ⊓
          𝓟 (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K))
        (𝓝 0)) ∧
    (∀ K : Set (Quiver.Total G), IsCompact K →
      TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K)

/-- Definitional formula for `HasSequentialGroupoidHaagerupProperty`. -/
theorem hasSequentialGroupoidHaagerupProperty_def (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    HasSequentialGroupoidHaagerupProperty G ↔
      ∃ k : ℕ → Quiver.Total G → ℂ,
        (∀ n : ℕ, IsGroupoidPositiveDefinite (k n)) ∧
        (∀ n : ℕ, Continuous (k n)) ∧
        (∀ (n : ℕ) (x : G), k n (gunit x) = 1) ∧
        (∀ (n : ℕ) (K : Set G), IsCompact K →
          Tendsto (k n)
            (cocompact (Quiver.Total G) ⊓
              𝓟 (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K))
            (𝓝 0)) ∧
        (∀ K : Set (Quiver.Total G), IsCompact K →
          TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K) := by rfl

/-- Characterization of `HasSequentialGroupoidHaagerupProperty`. -/
@[simp] theorem hasSequentialGroupoidHaagerupProperty_iff (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    HasSequentialGroupoidHaagerupProperty G ↔
      ∃ k : ℕ → Quiver.Total G → ℂ,
        (∀ n : ℕ, IsGroupoidPositiveDefinite (k n)) ∧
        (∀ n : ℕ, Continuous (k n)) ∧
        (∀ (n : ℕ) (x : G), k n (gunit x) = 1) ∧
        (∀ (n : ℕ) (K : Set G), IsCompact K →
          Tendsto (k n)
            (cocompact (Quiver.Total G) ⊓
              𝓟 (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K))
            (𝓝 0)) ∧
        (∀ K : Set (Quiver.Total G), IsCompact K →
          TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K) := by rfl

/-- A *locally proper negative type* function on a topological groupoid $G$
(Kwaśniewski–Li–Skalski, Proposition 5.4): a continuous, unit-normalized ($\psi|_{G^{(0)}} = 0$),
conditionally negative definite function $\psi \colon G \to \mathbb{R}$ for which
$(\psi, s, r) \colon G \to \mathbb{R} \times G^{(0)} \times G^{(0)}$ is a proper map. -/
structure IsLocallyProperNegativeType {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (ψ : Quiver.Total G → ℝ) : Prop where
  /-- Continuity on $G$. -/
  continuous : Continuous ψ
  /-- Vanishing on the unit space $G^{(0)}$. -/
  unit_zero : ∀ x : G, ψ (gunit x) = 0
  /-- Conditional negative definiteness along source fibers. -/
  cnd : IsGroupoidConditionallyNegDef ψ
  /-- Properness of $(\psi, s, r) \colon G \to \mathbb{R} \times G^{(0)} \times G^{(0)}$. -/
  locallyProper : IsProperMap fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right)

/-- Definitional formula for `IsLocallyProperNegativeType`. -/
theorem isLocallyProperNegativeType_def {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (ψ : Quiver.Total G → ℝ) :
    IsLocallyProperNegativeType ψ ↔
      Continuous ψ ∧ (∀ x : G, ψ (gunit x) = 0) ∧ IsGroupoidConditionallyNegDef ψ ∧
        IsProperMap fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `IsLocallyProperNegativeType`. -/
@[simp] theorem isLocallyProperNegativeType_iff {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (ψ : Quiver.Total G → ℝ) :
    IsLocallyProperNegativeType ψ ↔
      Continuous ψ ∧ (∀ x : G, ψ (gunit x) = 0) ∧ IsGroupoidConditionallyNegDef ψ ∧
        IsProperMap fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right) :=
  isLocallyProperNegativeType_def ψ

/-- The sequential Haagerup property unconditionally implies the directed-net Haagerup property. -/
theorem HasSequentialGroupoidHaagerupProperty.hasGroupoidHaagerupProperty.{u, v}
    {G : Type u} [Category.{v} G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)]
    (h : HasSequentialGroupoidHaagerupProperty G) :
    HasGroupoidHaagerupProperty G := by
  obtain ⟨k, hkpd, hkcont, hkunit, hkc0, hkunif⟩ := h
  let _ : Preorder (ULift.{max u v} ℕ) := Preorder.lift ULift.down
  have hdir : IsDirected (ULift.{max u v} ℕ) (· ≤ ·) :=
    ⟨fun a b ↦ ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩⟩
  refine ⟨ULift.{max u v} ℕ, inferInstance, hdir, ⟨ULift.up 0⟩, fun i ↦ k i.down,
    fun i ↦ hkpd i.down, fun i ↦ hkcont i.down, fun i x ↦ hkunit i.down x,
    fun i K hKc ↦ hkc0 i.down K hKc, fun K hKc ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hkunif K hKc) ε hε)
  exact Filter.eventually_atTop.mpr ⟨ULift.up N, fun i hi γ hγ ↦ hN i.down hi γ hγ⟩

section HaagerupEquivalence

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] in
/-- On a $\sigma$-compact locally compact Hausdorff étale groupoid, the directed-net Haagerup
property implies the sequential Haagerup property via diagonal extraction along a compact
exhaustion. -/
theorem HasGroupoidHaagerupProperty.hasSequentialGroupoidHaagerupProperty
    [SigmaCompactSpace (Quiver.Total G)] (h : HasGroupoidHaagerupProperty G) :
    HasSequentialGroupoidHaagerupProperty G := by
  rcases h with ⟨I, _, _, _, k, hkpd, hkcont, hkunit, hkc0, hkunif⟩
  let K_exh := CompactExhaustion.choice (Quiver.Total G)
  have hex : ∀ n : ℕ, ∃ i : I, ∀ γ ∈ K_exh n, dist (1 : ℂ) (k i γ) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ (Metric.tendstoUniformlyOn_iff.mp
      (hkunif (K_exh n) (K_exh.isCompact n)) (1 / ((n : ℝ) + 1)) (by positivity)).exists
  choose idx hidx using hex
  refine ⟨fun n ↦ k (idx n), fun n ↦ hkpd (idx n), fun n ↦ hkcont (idx n),
    fun n x ↦ hkunit (idx n) x, fun n K hKc ↦ hkc0 (idx n) K hKc, fun K hKc ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hKN₀⟩ := K_exh.exists_superset_of_isCompact hKc
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun n hn γ hγK ↦ ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans hn
  exact (hidx n γ (K_exh.subset hn₀ (hKN₀ hγK))).trans_le
    ((by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1)).trans hN₁.le)

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] in
/-- Equivalence of the directed-net and sequential Haagerup properties on $\sigma$-compact locally
compact Hausdorff étale groupoids. -/
theorem hasGroupoidHaagerupProperty_iff_sequential [SigmaCompactSpace (Quiver.Total G)] :
    HasGroupoidHaagerupProperty G ↔ HasSequentialGroupoidHaagerupProperty G :=
  ⟨HasGroupoidHaagerupProperty.hasSequentialGroupoidHaagerupProperty,
    HasSequentialGroupoidHaagerupProperty.hasGroupoidHaagerupProperty⟩

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
/-- Every locally proper negative type function $\psi$ on $G$ induces the sequential Haagerup
property via $k_n(\gamma) = \mathrm{e}^{-\psi(\gamma)/(n+1)}$ (Kwaśniewski–Li–Skalski,
Proposition 5.4). -/
theorem IsLocallyProperNegativeType.hasSequentialGroupoidHaagerupProperty
    {ψ : Quiver.Total G → ℝ} (hψ : IsLocallyProperNegativeType ψ) :
    HasSequentialGroupoidHaagerupProperty G := by
  let k : ℕ → Quiver.Total G → ℂ := fun n γ ↦ (Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) : ℂ)
  refine ⟨k, fun n ↦ isGroupoidPositiveDefinite_exp_neg hψ.cnd (by positivity),
    fun n ↦ Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul hψ.continuous)),
    fun n x ↦ by simp [k, hψ.unit_zero x], fun n K hKc ↦ ?_, fun K hKc ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let R : ℝ := max (|Real.log (ε / 2)| * ((n : ℝ) + 1) + 1) 1
    have hF_comp : IsCompact
        ((fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right)) ⁻¹'
          (Set.Icc (-R) R ×ˢ (K ×ˢ K))) :=
      hψ.locallyProper.isCompact_preimage (isCompact_Icc.prod (hKc.prod hKc))
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.mem_cocompact.mpr
      ⟨(fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right)) ⁻¹'
        (Set.Icc (-R) R ×ˢ (K ×ˢ K)), hF_comp, Set.Subset.rfl⟩] with γ hγ_out hγK
    rw [dist_zero_right]
    rw [Set.mem_compl_iff, Set.mem_preimage, Set.mem_prod, Set.mem_prod, Set.mem_Icc,
      not_and_or] at hγ_out
    have hψ_gt : R < ψ γ := by
      rcases hγ_out with h1 | h2
      · by_cases hge : -R ≤ ψ γ
        · exact not_le.mp fun hle ↦ h1 ⟨hge, hle⟩
        · have : 0 < R := by positivity
          linarith [hψ.cnd.nonneg hψ.unit_zero γ]
      · exact False.elim (h2 ⟨hγK.1, hγK.2⟩)
    simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_lt : Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) < ε / 2 := by
      rw [← Real.log_lt_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]
      have hlog_le : -|Real.log (ε / 2)| ≤ Real.log (ε / 2) := neg_abs_le _
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hR1 : |Real.log (ε / 2)| * ((n : ℝ) + 1) + 1 ≤ R := le_max_left _ 1
      have hdiv : |Real.log (ε / 2)| < (1 / ((n : ℝ) + 1)) * ψ γ := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpos_n]; linarith
      linarith
    linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ K, ψ γ ≤ M := by
      by_cases hKne : K.Nonempty
      · obtain ⟨γ₀, _, hmax⟩ := hKc.exists_isMaxOn hKne hψ.continuous.continuousOn
        exact ⟨ψ γ₀, hψ.cnd.nonneg hψ.unit_zero γ₀, fun γ hγK ↦ hmax hγK⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨0, le_rfl, fun γ hγK ↦ by simp [hKne] at hγK⟩
    have hMpos : (0 : ℝ) < M + 1 := by linarith [hM.1]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hMpos)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn γ hγK ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hdiff : k n γ - 1 = ((Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) - 1 : ℝ) : ℂ) := by simp [k]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hψ.cnd.nonneg hψ.unit_zero γ, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hge := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)) * ψ γ)
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    calc 1 - Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ)
        ≤ (1 / ((n : ℝ) + 1)) * ψ γ := by linarith
      _ ≤ (1 / ((N : ℝ) + 1)) * (M + 1) :=
          mul_le_mul hn' (by linarith [hM.2 γ hγK]) (hψ.cnd.nonneg hψ.unit_zero γ) (by positivity)
      _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hN hMpos
      _ = ε := div_mul_cancel₀ ε hMpos.ne'

/-- On a $\sigma$-compact locally compact Hausdorff étale groupoid, the sequential Haagerup
property implies the existence of a locally proper negative type function
$\psi = \sum_{m=0}^\infty (1 - \mathrm{Re}\,k_{n_m})$ (Kwaśniewski–Li–Skalski, Proposition 5.4). -/
theorem HasSequentialGroupoidHaagerupProperty.exists_isLocallyProperNegativeType
    [SigmaCompactSpace (Quiver.Total G)] (h : HasSequentialGroupoidHaagerupProperty G) :
    ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ := by
  have : T2Space G := t2Space_obj
  have : LocallyCompactSpace G := locallyCompactSpace_obj
  obtain ⟨k, hkpd, hkcont, hkunit, hkc0, hkunif⟩ := h
  let K_exh := CompactExhaustion.choice (Quiver.Total G)
  have hex : ∀ m : ℕ, ∃ n : ℕ, ∀ γ ∈ K_exh m, ‖k n γ - 1‖ < (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp
      (hkunif (K_exh m) (K_exh.isCompact m)) ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)).exists
    exact ⟨n, fun γ hγ ↦ by simpa [dist_comm, dist_eq_norm] using hn γ hγ⟩
  choose n_seq hn_seq using hex
  have hnorm_le1 : ∀ (m : ℕ) (γ : Quiver.Total G), ‖k (n_seq m) γ‖ ≤ 1 :=
    fun m γ ↦ (hkpd (n_seq m)).norm_le_one_of_unit_eq_one (hkunit (n_seq m)) γ
  have hterm_nonneg : ∀ (m : ℕ) (γ : Quiver.Total G), 0 ≤ 1 - (k (n_seq m) γ).re :=
    fun m γ ↦ by linarith [(Complex.re_le_norm (k (n_seq m) γ)).trans (hnorm_le1 m γ)]
  have hterm_le2 : ∀ (m : ℕ) (γ : Quiver.Total G), 1 - (k (n_seq m) γ).re ≤ 2 := fun m γ ↦ by
    have h1 := (Complex.abs_re_le_norm (k (n_seq m) γ)).trans (hnorm_le1 m γ)
    linarith [(abs_le.mp h1).1]
  have hterm_K : ∀ (m : ℕ) (γ : Quiver.Total G), γ ∈ K_exh m →
      1 - (k (n_seq m) γ).re ≤ (1 / 2 : ℝ) ^ (m + 1) := fun m γ hγ ↦ by
    calc 1 - (k (n_seq m) γ).re = (1 - k (n_seq m) γ).re := by simp
      _ ≤ ‖1 - k (n_seq m) γ‖ := Complex.re_le_norm _
      _ = ‖k (n_seq m) γ - 1‖ := norm_sub_rev _ _
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) := (hn_seq m γ hγ).le
  have hsumm : ∀ γ : Quiver.Total G, Summable fun m : ℕ ↦ 1 - (k (n_seq m) γ).re := fun γ ↦ by
    obtain ⟨M, hγM⟩ := K_exh.exists_mem γ
    rw [← summable_nat_add_iff M]
    refine Summable.of_nonneg_of_le (fun i ↦ hterm_nonneg (i + M) γ) (fun i ↦ ?_)
      (summable_geometric_two.comp_injective (add_left_injective (M + 1)))
    exact (hterm_K (i + M) γ (K_exh.subset (by omega) hγM)).trans_eq
      (by dsimp only [Function.comp_apply]; ring)
  let ψ : Quiver.Total G → ℝ := fun γ ↦ ∑' m : ℕ, (1 - (k (n_seq m) γ).re)
  have hcont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro γ₀
    obtain ⟨M, hγ₀M⟩ := K_exh.exists_mem γ₀
    have hnhds : K_exh (M + 1) ∈ 𝓝 γ₀ :=
      mem_interior_iff_mem_nhds.mp (K_exh.subset_interior_succ M hγ₀M)
    have hunif_M : TendstoUniformlyOn
        (fun N : ℕ ↦ fun γ : Quiver.Total G ↦ ∑ m ∈ Finset.range N, (1 - (k (n_seq m) γ).re))
        ψ atTop (K_exh (M + 1)) := by
      refine tendstoUniformlyOn_tsum_nat
        (u := fun m : ℕ ↦ if m ≤ M then 2 else (1 / 2 : ℝ) ^ (m + 1)) ?_ fun m γ hγ ↦ ?_
      · rw [← summable_nat_add_iff (M + 1)]
        have heq : (fun i : ℕ ↦
            if i + (M + 1) ≤ M then (2 : ℝ) else (1 / 2 : ℝ) ^ (i + (M + 1) + 1)) =
            fun i : ℕ ↦ (1 / 2 : ℝ) ^ (M + 2 + i) := by
          ext i
          rw [ite_eq_right_iff.mpr fun h ↦ (by omega : ¬ i + (M + 1) ≤ M) h |>.elim]
          ring_nf
        rw [heq]; exact summable_geometric_two.comp_injective (add_right_injective (M + 2))
      · rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg m γ)]
        by_cases hm : m ≤ M
        · simp [hm, hterm_le2 m γ]
        · simp only [hm, ↓reduceIte]
          exact hterm_K m γ (K_exh.subset (by omega) hγ)
    have hpart_cont : ∀ N : ℕ, Continuous
        (fun γ : Quiver.Total G ↦ ∑ m ∈ Finset.range N, (1 - (k (n_seq m) γ).re)) := fun N ↦ by
      induction N with
      | zero => simp [continuous_const]
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (continuous_const.sub (Complex.continuous_re.comp (hkcont (n_seq N))))
    exact (hunif_M.continuousOn
      ((Filter.Eventually.of_forall fun N ↦ (hpart_cont N).continuousOn).frequently))
      |>.continuousAt hnhds
  have hunit : ∀ x : G, ψ (gunit x) = 0 := fun x ↦ by simp [ψ, hkunit]
  have hcnd : IsGroupoidConditionallyNegDef ψ := by
    refine ⟨fun γ ↦ tsum_congr fun m ↦ by rw [(hkpd (n_seq m)).conj_ginv γ]; simp,
      fun x n γ c hc ↦ ?_⟩
    have hpart : ∀ N : ℕ, ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        (∑ m ∈ Finset.range N, (1 - (k (n_seq m)
          (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property]))).re)) ≤ 0 :=
      fun N ↦ by
        let P : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m ↦ Matrix.of fun i j : Fin n ↦
          k (n_seq m) (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property]))
        have hK_cnd : TauCeti.IsConditionallyNegDef
            (fun i j : Fin n ↦ ∑ m ∈ Finset.range N, (1 - (P m i j).re)) :=
          TauCeti.IsConditionallyNegDef.sum fun m _ ↦
            TauCeti.isConditionallyNegDef_const_sub_re ((hkpd (n_seq m)).posSemidef x n γ) 1
        exact hK_cnd.fin_sum_nonpos id hc
    have htends : Tendsto (fun N : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        (∑ m ∈ Finset.range N, (1 - (k (n_seq m)
          (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property]))).re)))
        atTop (𝓝 (∑ i : Fin n, ∑ j : Fin n, c i * c j *
          ψ (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property])))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        ((hsumm _).hasSum.tendsto_sum_nat).const_mul (c i * c j)
    exact le_of_tendsto' htends hpart
  have hproper : IsProperMap fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont.prodMk (continuous_source.prodMk continuous_target), fun C hCc ↦ ?_⟩
    let K := ((fun p : ℝ × G × G ↦ p.2.1) '' C) ∪ ((fun p : ℝ × G × G ↦ p.2.2) '' C)
    have hKc : IsCompact K := (hCc.image (continuous_fst.comp continuous_snd)).union
      (hCc.image (continuous_snd.comp continuous_snd))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ C, p.1 ≤ R := by
      by_cases hCne : C.Nonempty
      · obtain ⟨p₀, _, hmax⟩ := hCc.exists_isMaxOn hCne continuous_fst.continuousOn
        exact ⟨max p₀.1 0, le_max_right _ 0, fun p hpC ↦ (hmax hpC).trans (le_max_left _ 0)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        exact ⟨0, le_rfl, fun p hpC ↦ by simp [hCne] at hpC⟩
    let M := Nat.floor (2 * R) + 1
    have hM_gt : R < (M : ℝ) / 2 := by
      have hfl : 2 * R < (Nat.floor (2 * R) : ℝ) + 1 := Nat.lt_floor_add_one (2 * R)
      have hM_cast : (M : ℝ) = (Nat.floor (2 * R) : ℝ) + 1 := by simp [M]
      linarith
    have hFm : ∀ m : ℕ, ∃ F : Set (Quiver.Total G), IsCompact F ∧
        ∀ γ : Quiver.Total G, γ.left ∈ K → γ.right ∈ K → γ ∉ F →
          1 / 2 ≤ 1 - (k (n_seq m) γ).re := fun m ↦ by
      have hmem := (hkc0 (n_seq m) K hKc).eventually
        (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      rw [Filter.eventually_inf_principal] at hmem
      obtain ⟨F, hFc, hFsub⟩ := Filter.mem_cocompact.mp hmem
      refine ⟨F, hFc, fun γ hγl hγr hγF ↦ ?_⟩
      have hball := hFsub hγF ⟨hγl, hγr⟩
      rw [dist_zero_right] at hball
      linarith [(Complex.re_le_norm _).trans_lt hball]
    choose F hFc hFbound using hFm
    let F_all := ⋃ m ∈ Finset.range M, F m
    have hFall_comp : IsCompact F_all := (Finset.range M).isCompact_biUnion fun m _ ↦ hFc m
    refine hFall_comp.of_isClosed_subset
      (hCc.isClosed.preimage (hcont.prodMk (continuous_source.prodMk continuous_target)))
      fun γ hγC ↦ ?_
    by_contra hγ_not_F
    have hγl : γ.left ∈ K := Or.inl ⟨(ψ γ, γ.left, γ.right), hγC, rfl⟩
    have hγr : γ.right ∈ K := Or.inr ⟨(ψ γ, γ.left, γ.right), hγC, rfl⟩
    have hfin_le : ∑ m ∈ Finset.range M, (1 - (k (n_seq m) γ).re) ≤ ψ γ :=
      (hsumm γ).sum_le_tsum (Finset.range M) fun m _ ↦ hterm_nonneg m γ
    have hfin_ge : (M : ℝ) / 2 ≤ ∑ m ∈ Finset.range M, (1 - (k (n_seq m) γ).re) := by
      calc (M : ℝ) / 2 = ∑ _ ∈ Finset.range M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ m ∈ Finset.range M, (1 - (k (n_seq m) γ).re) :=
            Finset.sum_le_sum fun m hm ↦
              hFbound m γ hγl hγr fun hγFm ↦ hγ_not_F (Set.mem_biUnion hm hγFm)
    linarith [hR.2 _ hγC]
  exact ⟨ψ, ⟨hcont, hunit, hcnd, hproper⟩⟩

/-- **Kwaśniewski–Li–Skalski Equivalence (sequential form)**: on a $\sigma$-compact locally compact
Hausdorff étale groupoid $G$, the sequential Haagerup property holds if and only if $G$ admits a
locally proper negative type function. -/
theorem haagerup_iff_locallyProperNegativeType [SigmaCompactSpace (Quiver.Total G)] :
    HasSequentialGroupoidHaagerupProperty G ↔
      ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ :=
  ⟨HasSequentialGroupoidHaagerupProperty.exists_isLocallyProperNegativeType,
    fun ⟨_, hψ⟩ ↦ hψ.hasSequentialGroupoidHaagerupProperty⟩

/-- **Kwaśniewski–Li–Skalski Equivalence (directed-net form)**: on a $\sigma$-compact locally
compact Hausdorff étale groupoid $G$, the Haagerup property holds if and only if $G$ admits a
locally proper negative type function. -/
theorem hasGroupoidHaagerupProperty_iff_locallyProperNegativeType
    [SigmaCompactSpace (Quiver.Total G)] :
    HasGroupoidHaagerupProperty G ↔
      ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ :=
  hasGroupoidHaagerupProperty_iff_sequential.trans haagerup_iff_locallyProperNegativeType

/-! ### Non-Zero Locally Proper Negative Type Refinements -/

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
/-- If $G$ admits a compact subset $K \subseteq G^{(0)}$ whose restricted subgroupoid $G_K^K$ is
non-compact, then every locally proper negative type function on $G$ is non-zero. -/
theorem IsLocallyProperNegativeType.ne_zero_of_not_isCompact_fiber
    {ψ : Quiver.Total G → ℝ} (hψ : IsLocallyProperNegativeType ψ) {K : Set G} (hKc : IsCompact K)
    (hnoncomp : ¬ IsCompact (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K)) :
    ψ ≠ 0 := by
  intro hψ0; apply hnoncomp
  have heq : (Quiver.Total.left ⁻¹' K ∩ Quiver.Total.right ⁻¹' K) =
      (fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right)) ⁻¹' ({0} ×ˢ (K ×ˢ K)) := by
    ext γ; simp [hψ0]
  rw [heq]
  exact hψ.locallyProper.isCompact_preimage (isCompact_singleton.prod (hKc.prod hKc))

/-- Whenever $G^{(0)} \neq G$, adding the clopen complement indicator $1 - \mathbf{1}_{G^{(0)}}$
upgrades any locally proper negative type function on $G$ to a **non-zero** locally proper
negative type function. -/
theorem IsLocallyProperNegativeType.exists_ne_zero {ψ : Quiver.Total G → ℝ}
    (hψ : IsLocallyProperNegativeType ψ)
    (hne : Set.range (gunit : G → Quiver.Total G) ≠ Set.univ) :
    ∃ ψ' : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ' ∧ ψ' ≠ 0 := by
  classical
  have : T2Space G := t2Space_obj
  have : LocallyCompactSpace G := locallyCompactSpace_obj
  let ψ₀ : Quiver.Total G → ℝ := fun γ ↦ if γ ∈ unitSpace G then 0 else 1
  have hψ₀_cont : Continuous ψ₀ := by
    rw [continuous_iff_continuousAt]; intro γ
    by_cases hγ : γ ∈ unitSpace G
    · refine (continuousAt_const : ContinuousAt (fun _ : Quiver.Total G ↦ (0 : ℝ)) γ).congr
        (Filter.eventuallyEq_of_mem (isClopen_unitSpace.isOpen.mem_nhds hγ) fun η hη ↦ ?_)
      dsimp only [ψ₀]; exact (ite_eq_left_iff.mpr fun h ↦ (h hη).elim).symm
    · refine (continuousAt_const : ContinuousAt (fun _ : Quiver.Total G ↦ (1 : ℝ)) γ).congr
        (Filter.eventuallyEq_of_mem (isClopen_unitSpace.compl.isOpen.mem_nhds hγ) fun η hη ↦ ?_)
      have hη' : η ∉ unitSpace G := hη
      dsimp only [ψ₀]; exact (ite_eq_right_iff.mpr fun h ↦ (hη' h).elim).symm
  have hψ₀_cnd : IsGroupoidConditionallyNegDef ψ₀ := by
    refine ⟨fun γ ↦ ?_, fun x n γ c hc ↦ ?_⟩
    · have hiff : ginv γ ∈ unitSpace G ↔ γ ∈ unitSpace G := by
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨y, ?_⟩
          calc gunit y = ginv (gunit y) := (ginv_gunit y).symm
            _ = ginv (ginv γ) := by rw [hy]
            _ = γ := ginv_ginv γ
        · rintro ⟨y, rfl⟩; exact ⟨y, (ginv_gunit y).symm⟩
      dsimp only [ψ₀]; exact ite_cond_congr (propext hiff)
    · have hprod_unit : ∀ i j : Fin n,
          gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property]) ∈ unitSpace G ↔
            γ i = γ j := fun i j ↦ by
        constructor
        · rintro ⟨y, hy⟩
          apply Subtype.ext
          have hcancel := gmul_eq_cancel_right hy.symm
          have hy_eq : y = (γ j).val.right := by
            have := congrArg Quiver.Total.left hy
            simpa [gunit_left, gmul_left, ginv_left] using this
          subst hy_eq
          calc (γ i).val = gmul (gunit (γ j).val.right) (ginv (ginv (γ j).val)) _ := hcancel
            _ = gmul (gunit (γ j).val.right) (γ j).val rfl := gmul_congr rfl (ginv_ginv _) _ rfl
            _ = (γ j).val := gunit_gmul (γ j).val rfl
        · intro hij; rw [hij]; exact ⟨(γ j).val.right, (gmul_ginv_cancel _).symm⟩
      let S : Finset (SourceFiber G x) := Finset.univ.image γ
      have hval : ∀ i j : Fin n,
          ψ₀ (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property])) =
            1 - ∑ η ∈ S, (if γ i = η then (1 : ℝ) else 0) * (if γ j = η then 1 else 0) :=
        fun i j ↦ by
          rw [Finset.sum_eq_single (γ i)]
          · simp only [ψ₀, hprod_unit i j, ↓reduceIte, one_mul]
            by_cases hij : γ i = γ j
            · simp [hij]
            · have hji : ¬ γ j = γ i := Ne.symm hij
              simp [hij, hji]
          · intro η _ hηi; simp [Ne.symm hηi]
          · intro hi; exact absurd (Finset.mem_image_of_mem γ (Finset.mem_univ i)) hi
      simp_rw [hval, mul_sub, mul_one, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, c i * c j = 0 := by
        calc ∑ i, ∑ j, c i * c j = (∑ i, c i) * (∑ j, c j) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 0 := by rw [hc, zero_mul]
      have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
          ∑ η ∈ S, (if γ i = η then (1 : ℝ) else 0) * (if γ j = η then 1 else 0) := by
        have heq : (∑ i : Fin n, ∑ j : Fin n, c i * c j *
            ∑ η ∈ S, (if γ i = η then (1 : ℝ) else 0) * (if γ j = η then 1 else 0)) =
            ∑ η ∈ S, (∑ i : Fin n, c i * (if γ i = η then 1 else 0)) ^ 2 := by
          simp_rw [Finset.mul_sum]
          trans ∑ i : Fin n, ∑ η ∈ S, ∑ j : Fin n,
              c i * c j * ((if γ i = η then (1 : ℝ) else 0) * (if γ j = η then 1 else 0))
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  let ψ' : Quiver.Total G → ℝ := fun γ ↦ ψ γ + ψ₀ γ
  have hψ'_cont : Continuous ψ' := hψ.continuous.add hψ₀_cont
  have hproper : IsProperMap fun γ : Quiver.Total G ↦ (ψ' γ, γ.left, γ.right) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hψ'_cont.prodMk (continuous_source.prodMk continuous_target), fun C hCc ↦ ?_⟩
    let K := ((fun p : ℝ × G × G ↦ p.2.1) '' C) ∪ ((fun p : ℝ × G × G ↦ p.2.2) '' C)
    have hKc : IsCompact K := (hCc.image (continuous_fst.comp continuous_snd)).union
      (hCc.image (continuous_snd.comp continuous_snd))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ C, p.1 ≤ R := by
      by_cases hCne : C.Nonempty
      · obtain ⟨p₀, _, hmax⟩ := hCc.exists_isMaxOn hCne continuous_fst.continuousOn
        exact ⟨max p₀.1 0, le_max_right _ 0, fun p hpC ↦ (hmax hpC).trans (le_max_left _ 0)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        exact ⟨0, le_rfl, fun p hpC ↦ by simp [hCne] at hpC⟩
    have hbox : IsCompact
        ((fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right)) ⁻¹'
           (Set.Icc 0 R ×ˢ (K ×ˢ K))) :=
      hψ.locallyProper.isCompact_preimage (isCompact_Icc.prod (hKc.prod hKc))
    refine hbox.of_isClosed_subset
      (hCc.isClosed.preimage (hψ'_cont.prodMk (continuous_source.prodMk continuous_target)))
      fun γ hγC ↦ ?_
    have h0_nonneg : 0 ≤ ψ₀ γ := by dsimp [ψ₀]; split_ifs <;> norm_num
    refine ⟨⟨hψ.cnd.nonneg hψ.unit_zero γ, ?_⟩,
      Or.inl ⟨(ψ' γ, γ.left, γ.right), hγC, rfl⟩,
      Or.inr ⟨(ψ' γ, γ.left, γ.right), hγC, rfl⟩⟩
    linarith [hR.2 _ hγC]
  refine ⟨ψ', ⟨hψ'_cont, fun x ↦ by
    have hx : gunit x ∈ unitSpace G := ⟨x, rfl⟩
    dsimp [ψ', ψ₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, hψ.unit_zero x, add_zero],
    hψ.cnd.add hψ₀_cnd, hproper⟩, fun h0 ↦ ?_⟩
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Quiver.Total G, γ₀ ∉ unitSpace G := by
    by_contra hall; push Not at hall; apply hne
    ext γ; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hall γ⟩
  have hval := congrFun h0 γ₀
  simp only [Pi.zero_apply, ψ', ψ₀, hγ₀, ↓reduceIte] at hval
  linarith [hψ.cnd.nonneg hψ.unit_zero γ₀]

/-- If $G$ admits a locally proper negative type function and $G^{(0)} \neq G$, then $G$ admits a
**non-zero** locally proper negative type function. -/
theorem exists_ne_zero_isLocallyProperNegativeType
    (h : ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ)
    (hne : Set.range (gunit : G → Quiver.Total G) ≠ Set.univ) :
    ∃ ψ' : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ' ∧ ψ' ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := h
  exact hψ.exists_ne_zero hne

/-- On a $\sigma$-compact locally compact Hausdorff étale groupoid $G$ with $G^{(0)} \neq G$, the
Haagerup property guarantees the existence of a **non-zero** locally proper negative type
function. -/
theorem HasGroupoidHaagerupProperty.exists_ne_zero_isLocallyProperNegativeType
    [SigmaCompactSpace (Quiver.Total G)] (h : HasGroupoidHaagerupProperty G)
    (hne : Set.range (gunit : G → Quiver.Total G) ≠ Set.univ) :
    ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ ∧ ψ ≠ 0 :=
  CStarAlgebra.EtaleGroupoid.exists_ne_zero_isLocallyProperNegativeType
    (hasGroupoidHaagerupProperty_iff_locallyProperNegativeType.mp h) hne

end HaagerupEquivalence

end CStarAlgebra.EtaleGroupoid
