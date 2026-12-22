module

public import PaperLib.Dynamics.SoficMeanDimension.Defs
public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Sofic Metric Mean Dimension and Dynamical Generation

This module develops Hanfeng Li's lower and upper sofic metric mean dimensions
$\underline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$ and
$\overline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$, intrinsic sofic metric mean dimension
$\mathrm{mdim}_{\Sigma,\mathrm{M}}(X)$, continuous pseudometric functions, and dynamically
generating continuous pseudometrics. It establishes the dynamical-generation optimization theorem
(`[Li13, Lem 4.4 / Prop 4.5]`): for any continuous action of a countable discrete group $G$ on a
compact topological space $X$ and any sequential sofic approximation $\Sigma$,
`Dynamics.soficMetricMeanDim G X d σ` equals the infimum of
`Dynamics.soficLowerMetricMeanDimWith G d σ ρ'` over all dynamically generating continuous
pseudometrics $\rho'$ (`Dynamics.soficMetricMeanDim_eq_iInf_isDynamicallyGenerating`).

## Main declarations

- `TopologicalSpace.IsContinuousPseudometricFn`,
  `TopologicalSpace.IsCompatibleMetric.of_isContinuousPseudometricFn_eq_zero`,
  `Dynamics.IsDynamicallyGenerating`: continuous real-valued pseudometrics, compact definiteness
  upgrade to compatible metrics, and dynamically generating continuous pseudometrics.
- `Dynamics.IsSeparatedWith`, `Dynamics.sepCardWith`, `Dynamics.ennLogNat`,
  `Dynamics.divENNWithBot`, `Dynamics.divENNWithBotENN`: separated subsets, maximum separated
  cardinality in `ℕ∞`, extended logarithm in `WithBot ℝ≥0∞`, and `WithBot ℝ≥0∞` quotients.
- `Dynamics.soficScaleEntropyWith`, `Dynamics.soficScaleEntropy`,
  `Dynamics.soficLowerMetricMeanDimWith`, `Dynamics.soficUpperMetricMeanDimWith`,
  `Dynamics.soficMetricMeanDim`: scale entropies and metric mean dimensions in `WithBot ℝ≥0∞`.
- `Dynamics.soficMetricMeanDim_eq_iInf_isDynamicallyGenerating`: equivalence between minimizing
  lower sofic metric mean dimension over compatible metrics and over dynamically generating
  continuous pseudometrics.

## References

* Xianqiang Li, Zhuowei Liu, *A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the
  Sofic Approximation*, arXiv:2607.21398 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Continuous pseudometric functions and dynamical generation -/

namespace TopologicalSpace

section ContinuousPseudometricFn

variable {X : Type*} [TopologicalSpace X]

/-- A function $\rho : X \to X \to \mathbb{R}$ is a *continuous pseudometric* on `X` if it
satisfies the pseudometric axioms and is jointly continuous on `X × X`. -/
structure IsContinuousPseudometricFn (ρ : X → X → ℝ) : Prop where
  /-- Nonnegativity of $\rho$. -/
  nonneg : ∀ x y, 0 ≤ ρ x y
  /-- Diagonal vanishing of $\rho$. -/
  dist_self : ∀ x, ρ x x = 0
  /-- Symmetry of $\rho$. -/
  dist_comm : ∀ x y, ρ x y = ρ y x
  /-- Triangle inequality for $\rho$. -/
  dist_triangle : ∀ x y z, ρ x z ≤ ρ x y + ρ y z
  /-- Joint continuity of $\rho$ on $X \times X$. -/
  continuous : Continuous fun p : X × X ↦ ρ p.1 p.2

theorem isContinuousPseudometricFn_iff {ρ : X → X → ℝ} :
    IsContinuousPseudometricFn ρ ↔
      (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
        (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧ Continuous fun p : X × X ↦ ρ p.1 p.2 :=
  ⟨fun h ↦ ⟨h.nonneg, h.dist_self, h.dist_comm, h.dist_triangle, h.continuous⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem IsContinuousPseudometricFn.of_isCompatibleMetric {ρ : X → X → ℝ}
    (hρ : IsCompatibleMetric ρ) : IsContinuousPseudometricFn ρ where
  nonneg := hρ.nonneg
  dist_self := hρ.dist_self
  dist_comm := hρ.dist_comm
  dist_triangle := hρ.dist_triangle
  continuous := hρ.continuous

/-- On a compact space `X`, a continuous pseudometric separating distinct points is a compatible
metric (`TopologicalSpace.IsCompatibleMetric`). -/
theorem IsCompatibleMetric.of_isContinuousPseudometricFn_eq_zero [CompactSpace X]
    {ρ : X → X → ℝ} (hρ : IsContinuousPseudometricFn ρ) (heq0 : ∀ {x y : X}, ρ x y = 0 → x = y) :
    IsCompatibleMetric ρ where
  nonneg := hρ.nonneg
  dist_self := hρ.dist_self
  dist_comm := hρ.dist_comm
  dist_triangle := hρ.dist_triangle
  eq_of_dist_eq_zero := heq0
  isOpen_iff s := by
    refine ⟨fun hs x hx ↦ ?_, fun hball ↦ ?_⟩
    · rcases sᶜ.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
        by_contra hny
        have hmem : y ∈ sᶜ := hny
        rw [hemp] at hmem
        exact hmem.elim
      · have hcont : Continuous fun y : X ↦ ρ y x :=
          hρ.continuous.comp (continuous_id.prodMk continuous_const)
        obtain ⟨y₀, hy₀c, hy₀min⟩ :=
          hs.isClosed_compl.isCompact.exists_isMinOn hne hcont.continuousOn
        have hne_yx : y₀ ≠ x := fun hxy ↦ hy₀c (hxy ▸ hx)
        have hr_pos : 0 < ρ y₀ x :=
          lt_of_le_of_ne (hρ.nonneg y₀ x) (Ne.symm fun h0 ↦ hne_yx (heq0 h0))
        refine ⟨ρ y₀ x, hr_pos, fun y hy ↦ ?_⟩
        by_contra hny
        exact hy.not_ge (isMinOn_iff.mp hy₀min y hny)
    · have hs_eq : s = ⋃ (x : X) (hx : x ∈ s), {y : X | ρ y x < (hball x hx).choose} := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun hy ↦ ⟨y, hy, ?_⟩, fun ⟨x, hx, hlt⟩ ↦ (hball x hx).choose_spec.2 y hlt⟩
        rw [hρ.dist_self]
        exact (hball y hy).choose_spec.1
      rw [hs_eq]
      refine isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ ?_
      exact isOpen_lt (hρ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const

end ContinuousPseudometricFn

end TopologicalSpace

namespace Dynamics

section DynamicallyGenerating

/-- A pseudometric $\rho$ on a $G$-space $X$ is *dynamically generating* if for every $x \ne y$
there exists $g \in G$ with $\rho(g \cdot x, g \cdot y) > 0$. -/
def IsDynamicallyGenerating (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, 0 < ρ (g • x) (g • y)

theorem isDynamicallyGenerating_def (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ) :
    IsDynamicallyGenerating G ρ = (∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, 0 < ρ (g • x) (g • y)) := by rfl

@[simp, grind =]
theorem isDynamicallyGenerating_iff (G : Type*) {X : Type*} [SMul G X] {ρ : X → X → ℝ} :
    IsDynamicallyGenerating G ρ ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ g : G, 0 < ρ (g • x) (g • y) := by
  exact Iff.rfl

theorem IsDynamicallyGenerating.of_isCompatibleMetric (G : Type*) {X : Type*}
    [Monoid G] [MulAction G X] [TopologicalSpace X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) : IsDynamicallyGenerating G ρ := by
  intro x y hxy
  refine ⟨1, ?_⟩
  rw [one_smul, one_smul]
  exact hρ.dist_pos.mpr hxy

end DynamicallyGenerating

/-! ### 2. Separated sets, extended logarithms, and `WithBot ℝ≥0∞` limit helpers -/

section SeparatedCardinality

variable {Y : Type*}

/-- A subset $E \subseteq Y$ is $(\rho', \varepsilon)$-separated if $\rho'(x, y) > \varepsilon$
for all distinct $x, y \in E$. -/
def IsSeparatedWith (ρ' : Y → Y → ℝ) (ε : ℝ) (E : Set Y) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x ≠ y → ε < ρ' x y

theorem isSeparatedWith_def (ρ' : Y → Y → ℝ) (ε : ℝ) (E : Set Y) :
    IsSeparatedWith ρ' ε E = (∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x ≠ y → ε < ρ' x y) := by rfl

@[simp, grind =]
theorem isSeparatedWith_iff {ρ' : Y → Y → ℝ} {ε : ℝ} {E : Set Y} :
    IsSeparatedWith ρ' ε E ↔ ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → x ≠ y → ε < ρ' x y := by
  exact Iff.rfl

/-- Maximum cardinality $N_\varepsilon(S, \rho') \in \mathbb{N}_\infty$ of a finite
$(\rho', \varepsilon)$-separated subset of $S \subseteq Y$. -/
noncomputable def sepCardWith (ρ' : Y → Y → ℝ) (ε : ℝ) (S : Set Y) : ℕ∞ :=
  ⨆ (E : Finset Y) (_ : (E : Set Y) ⊆ S) (_ : IsSeparatedWith ρ' ε (E : Set Y)), (E.card : ℕ∞)

theorem sepCardWith_def (ρ' : Y → Y → ℝ) (ε : ℝ) (S : Set Y) :
    sepCardWith ρ' ε S =
      ⨆ (E : Finset Y) (_ : (E : Set Y) ⊆ S) (_ : IsSeparatedWith ρ' ε (E : Set Y)),
        (E.card : ℕ∞) := by rfl

@[simp, grind =]
theorem sepCardWith_empty (ρ' : Y → Y → ℝ) (ε : ℝ) : sepCardWith ρ' ε (∅ : Set Y) = 0 := by
  rw [sepCardWith_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun E hES ↦ iSup_le fun _ ↦ ?_)
  have hE : E = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hES)
  simp [hE]

theorem sepCardWith_mono_set {ρ' : Y → Y → ℝ} {ε : ℝ} {S₁ S₂ : Set Y} (hsub : S₁ ⊆ S₂) :
    sepCardWith ρ' ε S₁ ≤ sepCardWith ρ' ε S₂ :=
  iSup₂_le fun E hES ↦ iSup_le fun hsep ↦
    le_iSup₂_of_le E (hES.trans hsub) (le_iSup_of_le hsep le_rfl)

theorem sepCardWith_anti_scale {ρ' : Y → Y → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (S : Set Y) :
    sepCardWith ρ' ε₂ S ≤ sepCardWith ρ' ε₁ S :=
  iSup₂_le fun E hES ↦ iSup_le fun hsep ↦
    le_iSup₂_of_le E hES (le_iSup_of_le (fun _ hx _ hy hne ↦ hε.trans_lt (hsep hx hy hne)) le_rfl)

theorem finset_card_le_sepCardWith {ρ' : Y → Y → ℝ} {ε : ℝ} {S : Set Y} {E : Finset Y}
    (hES : (E : Set Y) ⊆ S) (hsep : IsSeparatedWith ρ' ε (E : Set Y)) :
    (E.card : ℕ∞) ≤ sepCardWith ρ' ε S :=
  le_iSup₂_of_le E hES (le_iSup_of_le hsep le_rfl)

theorem one_le_sepCardWith_of_nonempty (ρ' : Y → Y → ℝ) (ε : ℝ) {S : Set Y} (hS : S.Nonempty) :
    1 ≤ sepCardWith ρ' ε S := by
  classical
  obtain ⟨y, hy⟩ := hS
  have h1 : (({y} : Finset Y).card : ℕ∞) ≤ sepCardWith ρ' ε S :=
    finset_card_le_sepCardWith (by simpa using hy)
      (fun a ha b hb hne ↦ False.elim (hne (by simp_all)))
  simpa using h1

private lemma exists_finset_card_bound_of_compact_continuousPseudometric
    [TopologicalSpace Y] {ρ' : Y → Y → ℝ} (hρ' : TopologicalSpace.IsContinuousPseudometricFn ρ')
    {S : Set Y} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ E : Finset Y, (E : Set Y) ⊆ S → IsSeparatedWith ρ' ε (E : Set Y) → E.card ≤ M := by
  classical
  let B : Y → Set Y := fun x ↦ {y : Y | ρ' y x < ε / 2}
  have hB_open : ∀ x : Y, IsOpen (B x) := fun x ↦
    isOpen_lt (hρ'.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hB_cov : S ⊆ ⋃ x ∈ S, B x := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, by change ρ' x x < ε / 2; rw [hρ'.dist_self]; positivity⟩
  obtain ⟨t_set, _, ht_fin, ht_cov⟩ :=
    hS.elim_finite_subcover_image (fun x _ ↦ hB_open x) hB_cov
  let t : Finset Y := ht_fin.toFinset
  refine ⟨t.card, fun E hES hsep ↦ ?_⟩
  have hex : ∀ x ∈ E, ∃ c ∈ t, x ∈ B c := fun x hx ↦ by
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov (hES hx))
    exact ⟨c, ht_fin.mem_toFinset.mpr hct, hxc⟩
  choose c hct hxc using fun x : E ↦ hex x.val x.property
  refine (Finset.card_eq_sum_ones E).trans_le ?_
  have hinj : ∀ x₁ x₂ : E, c x₁ = c x₂ → x₁ = x₂ := fun x₁ x₂ heq ↦ by
    by_contra hne
    have h1 : ρ' x₁.val (c x₁) < ε / 2 := hxc x₁
    have h2 : ρ' x₂.val (c x₁) < ε / 2 := heq ▸ hxc x₂
    have h3 : ρ' (c x₁) x₂.val < ε / 2 := by rw [hρ'.dist_comm]; exact h2
    have htri := hρ'.dist_triangle x₁.val (c x₁) x₂.val
    have hgt := hsep x₁.property x₂.property (Subtype.coe_ne_coe.mpr hne)
    linarith
  have hcard_le : E.attach.card ≤ t.card :=
    Finset.card_le_card_of_injOn c (fun x _ ↦ hct x) fun x₁ _ x₂ _ h ↦ hinj x₁ x₂ h
  simpa using hcard_le

private lemma exists_maximal_isSeparatedWith_of_compact
    [TopologicalSpace Y] {ρ' : Y → Y → ℝ} (hρ' : TopologicalSpace.IsContinuousPseudometricFn ρ')
    {S : Set Y} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset Y, (E : Set Y) ⊆ S ∧ IsSeparatedWith ρ' ε (E : Set Y) ∧
      (E.card : ℕ∞) = sepCardWith ρ' ε S ∧
      ∀ y ∈ S, ∃ x ∈ E, ρ' y x ≤ ε := by
  classical
  obtain ⟨M, hM⟩ := exists_finset_card_bound_of_compact_continuousPseudometric hρ' hS hε
  let Nset : Set ℕ := {n : ℕ | ∃ E : Finset Y, (E : Set Y) ⊆ S ∧
    IsSeparatedWith ρ' ε (E : Set Y) ∧ E.card = n}
  have hN_ne : Nset.Nonempty :=
    ⟨0, ∅, by simp, fun _ h ↦ by simp at h, Finset.card_empty⟩
  have hN_bdd : BddAbove Nset := ⟨M, fun n ⟨E, hES, hsep, hn⟩ ↦ hn ▸ hM E hES hsep⟩
  let m := sSup Nset
  have hm_mem : m ∈ Nset := Nat.sSup_mem hN_ne hN_bdd
  obtain ⟨E, hES, hsep, hEcard⟩ := hm_mem
  refine ⟨E, hES, hsep, ?_, fun y hy ↦ ?_⟩
  · refine le_antisymm (finset_card_le_sepCardWith hES hsep) (iSup₂_le fun E' hE'S ↦ iSup_le
      fun hsep' ↦ ?_)
    have hmem : E'.card ∈ Nset := ⟨E', hE'S, hsep', rfl⟩
    exact Nat.cast_le.mpr (hEcard.symm ▸ le_csSup hN_bdd hmem)
  · by_cases hyE : y ∈ E
    · exact ⟨y, hyE, by rw [hρ'.dist_self]; exact hε.le⟩
    · by_contra hfar
      push Not at hfar
      have hsep_ins : IsSeparatedWith ρ' ε ((insert y E : Finset Y) : Set Y) := by
        intro a ha b hb hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haE <;> rcases hb with rfl | hbE
        · exact (hne rfl).elim
        · exact hfar b hbE
        · rw [hρ'.dist_comm]; exact hfar a haE
        · exact hsep haE hbE hne
      have hsub_ins : ((insert y E : Finset Y) : Set Y) ⊆ S := by
        simp only [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hy, hES⟩
      have hmem_ins : (insert y E).card ∈ Nset := ⟨insert y E, hsub_ins, hsep_ins, rfl⟩
      have hle_m : (insert y E).card ≤ m := le_csSup hN_bdd hmem_ins
      rw [Finset.card_insert_of_notMem hyE, hEcard] at hle_m
      omega

end SeparatedCardinality

section ExtendedLogAndQuotients

/-- Extended natural logarithm on `ℕ∞`, mapping `0 ↦ ⊥`, `⊤ ↦ ⊤`, and `m ≥ 1 ↦ ↑(ENNReal.ofReal
(Real.log m))` in `WithBot ℝ≥0∞`. -/
noncomputable def ennLogNat (n : ℕ∞) : WithBot ℝ≥0∞ :=
  if n = 0 then ⊥
  else if n = ⊤ then ⊤
  else ((ENNReal.ofReal (Real.log (n.toNat : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞)

theorem ennLogNat_def (n : ℕ∞) :
    ennLogNat n = if n = 0 then ⊥ else if n = ⊤ then ⊤
      else ((ENNReal.ofReal (Real.log (n.toNat : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞) := by rfl

@[simp, grind =]
theorem ennLogNat_zero : ennLogNat 0 = ⊥ := by rfl

@[simp, grind =]
theorem ennLogNat_top : ennLogNat ⊤ = ⊤ := by simp [ennLogNat_def]

@[simp, grind =]
theorem ennLogNat_one : ennLogNat 1 = (0 : WithBot ℝ≥0∞) := by
  simp [ennLogNat_def]

theorem ennLogNat_natCast {m : ℕ} (hm : 0 < m) :
    ennLogNat (m : ℕ∞) = ((ENNReal.ofReal (Real.log (m : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  simp [ennLogNat_def, hm.ne', ENat.natCast_ne_top]

theorem monotone_ennLogNat : Monotone ennLogNat := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · rcases eq_or_ne b ⊤ with rfl | hb_top
    · simp
    · have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top hb_top hab
      have hb0 : b ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr ha0) hab).ne'
      obtain ⟨ma, rfl⟩ := ENat.ne_top_iff_exists.mp ha_top
      obtain ⟨mb, rfl⟩ := ENat.ne_top_iff_exists.mp hb_top
      have hma : 0 < ma := by exact_mod_cast pos_iff_ne_zero.mpr ha0
      have hmb : 0 < mb := by exact_mod_cast pos_iff_ne_zero.mpr hb0
      rw [ennLogNat_natCast hma, ennLogNat_natCast hmb, WithBot.coe_le_coe]
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log (Nat.cast_pos.mpr hma)
        (Nat.cast_le.mpr (Nat.cast_le.mp hab)))

/-- Divides an element of `WithBot ℝ≥0∞` by a natural number `d : ℕ`, keeping `⊥` fixed. -/
noncomputable def divENNWithBot (w : WithBot ℝ≥0∞) (d : ℕ) : WithBot ℝ≥0∞ :=
  w.map fun r ↦ r / (d : ℝ≥0∞)

theorem divENNWithBot_def (w : WithBot ℝ≥0∞) (d : ℕ) :
    divENNWithBot w d = w.map fun r ↦ r / (d : ℝ≥0∞) := by rfl

@[simp, grind =]
theorem divENNWithBot_bot (d : ℕ) : divENNWithBot ⊥ d = ⊥ := by rfl

@[simp, grind =]
theorem divENNWithBot_coe (r : ℝ≥0∞) (d : ℕ) :
    divENNWithBot (r : WithBot ℝ≥0∞) d = ((r / (d : ℝ≥0∞)) : WithBot ℝ≥0∞) := by rfl

theorem divENNWithBot_mono_left {w₁ w₂ : WithBot ℝ≥0∞} (hw : w₁ ≤ w₂) (d : ℕ) :
    divENNWithBot w₁ d ≤ divENNWithBot w₂ d := by
  rcases w₁ with _ | r₁
  · exact bot_le
  · rcases w₂ with _ | r₂
    · exact absurd hw (not_le_of_gt (WithBot.bot_lt_coe r₁))
    · exact WithBot.coe_le_coe.mpr (ENNReal.div_le_div_right (WithBot.coe_le_coe.mp hw) _)

/-- Divides an element of `WithBot ℝ≥0∞` by `c : ℝ≥0∞`, keeping `⊥` fixed. -/
noncomputable def divENNWithBotENN (w : WithBot ℝ≥0∞) (c : ℝ≥0∞) : WithBot ℝ≥0∞ :=
  w.map fun r ↦ r / c

theorem divENNWithBotENN_def (w : WithBot ℝ≥0∞) (c : ℝ≥0∞) :
    divENNWithBotENN w c = w.map fun r ↦ r / c := by rfl

@[simp, grind =]
theorem divENNWithBotENN_bot (c : ℝ≥0∞) : divENNWithBotENN ⊥ c = ⊥ := by rfl

@[simp, grind =]
theorem divENNWithBotENN_coe (r c : ℝ≥0∞) :
    divENNWithBotENN (r : WithBot ℝ≥0∞) c = ((r / c) : WithBot ℝ≥0∞) := by rfl

theorem divENNWithBotENN_mono_left {w₁ w₂ : WithBot ℝ≥0∞} (hw : w₁ ≤ w₂) (c : ℝ≥0∞) :
    divENNWithBotENN w₁ c ≤ divENNWithBotENN w₂ c := by
  rcases w₁ with _ | r₁
  · exact bot_le
  · rcases w₂ with _ | r₂
    · exact absurd hw (not_le_of_gt (WithBot.bot_lt_coe r₁))
    · exact WithBot.coe_le_coe.mpr (ENNReal.div_le_div_right (WithBot.coe_le_coe.mp hw) _)

private lemma withBot_coe_add (a b : ℝ≥0∞) :
    ((a : WithBot ℝ≥0∞) + (b : WithBot ℝ≥0∞)) = ((a + b : ℝ≥0∞) : WithBot ℝ≥0∞) := rfl

private lemma withBot_lt_zero_iff_eq_bot (z : WithBot ℝ≥0∞) : z < (0 : WithBot ℝ≥0∞) ↔ z = ⊥ := by
  rcases eq_or_ne z ⊥ with rfl | hz
  · exact iff_of_true (WithBot.bot_lt_coe 0) rfl
  · obtain ⟨r, rfl⟩ := WithBot.ne_bot_iff_exists.mp hz
    change (r : WithBot ℝ≥0∞) < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) ↔ _
    rw [WithBot.coe_lt_coe]
    exact iff_of_false (not_lt_of_ge (zero_le : 0 ≤ r)) WithBot.coe_ne_bot

private lemma withBot_limsup_add_const_le {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → WithBot ℝ≥0∞) {c : ℝ≥0∞} (_hc : c ≠ ⊤) :
    Filter.limsup (fun x ↦ u x + (c : WithBot ℝ≥0∞)) l ≤
      Filter.limsup u l + (c : WithBot ℝ≥0∞) := by
  rcases eq_or_ne (Filter.limsup u l) ⊥ with hL | hL_ne
  · have hlt : ∀ᶠ x in l, u x < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) :=
      Filter.eventually_lt_of_limsup_lt (hL.symm ▸ WithBot.bot_lt_coe 0)
    have heq : (fun x ↦ u x + (c : WithBot ℝ≥0∞)) =ᶠ[l] fun _ ↦ ⊥ :=
      hlt.mono fun x hx ↦ by
        change u x + (c : WithBot ℝ≥0∞) = ⊥
        rw [(withBot_lt_zero_iff_eq_bot (u x)).mp hx]
        rfl
    rw [Filter.limsup_congr heq, Filter.limsup_const]
    exact bot_le
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hL_ne
    rw [← ha]
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · rw [withBot_coe_add, top_add, WithBot.coe_top]
      exact le_top
    · rw [withBot_coe_add]
      rcases eq_or_ne (Filter.limsup (fun x ↦ u x + (c : WithBot ℝ≥0∞)) l) ⊥ with hR | hR_ne
      · rw [hR]
        exact bot_le
      · obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hR_ne
        rw [← hr, WithBot.coe_le_coe]
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        have ha_lt : ((a : ℝ≥0∞) : WithBot ℝ≥0∞) < ((a + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          WithBot.coe_lt_coe.mpr (ENNReal.lt_add_right ha_top (ENNReal.coe_ne_zero.mpr hδ.ne'))
        have hev : ∀ᶠ x in l, u x < ((a + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          Filter.eventually_lt_of_limsup_lt (ha.symm.trans_lt ha_lt)
        have hle : Filter.limsup (fun x ↦ u x + (c : WithBot ℝ≥0∞)) l ≤
            ((a + c + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun x hx ↦ ?_)
          rcases eq_or_ne (u x) ⊥ with hx_bot | hx_ne
          · simp [hx_bot]
          · obtain ⟨rx, hrx_eq⟩ := WithBot.ne_bot_iff_exists.mp hx_ne
            rw [← hrx_eq] at hx ⊢
            rw [withBot_coe_add, WithBot.coe_le_coe]
            have hrx : rx ≤ a + (δ : ℝ≥0∞) := (WithBot.coe_lt_coe.mp hx).le
            calc rx + c ≤ (a + (δ : ℝ≥0∞)) + c := add_le_add hrx le_rfl
              _ = a + c + (δ : ℝ≥0∞) := by ring
        rw [← hr, WithBot.coe_le_coe] at hle
        exact hle

private lemma negLogENN_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < ENNReal.ofReal |Real.log ε| :=
  ENNReal.ofReal_pos.mpr (abs_pos.mpr (Real.log_neg h0 h1).ne)

private lemma negLogENN_ne_zero {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ENNReal.ofReal |Real.log ε| ≠ 0 :=
  (negLogENN_pos h0 h1).ne'

private lemma tendsto_absLog_inv_zero :
    Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal |Real.log ε|)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have henn : Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [Function.comp_apply, abs_of_neg (Real.log_neg hε.1 hε.2),
    ENNReal.ofReal_inv_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))]

private lemma tendsto_absLog_div_mul {k : ℝ} (hk : 0 < k) :
    Tendsto (fun u : ℝ ↦ ENNReal.ofReal |Real.log u| / ENNReal.ofReal |Real.log (k * u)|)
      (𝓝[>] 0) (𝓝 1) := by
  have hmul : Tendsto (fun u : ℝ ↦ k * u) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [mul_zero] using ((continuous_const_mul k).tendsto 0).mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun _ hu ↦ mul_pos hk hu⟩
  have hreal : Tendsto (fun u : ℝ ↦ (-Real.log u) / (-Real.log (k * u))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ (-Real.log k) / (-Real.log u)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h1 : Tendsto (fun u : ℝ ↦ (1 : ℝ) + (-Real.log k) / (-Real.log u)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds (x := (1 : ℝ)).add h0
    have hinv : Tendsto (fun u : ℝ ↦ ((1 : ℝ) + (-Real.log k) / (-Real.log u))⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [inv_one] using h1.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hmul.eventually (Ioo_mem_nhdsGT zero_lt_one)]
      with u hu hku
    have hlu : Real.log u ≠ 0 := (Real.log_neg hu.1 hu.2).ne
    have hlku : Real.log k + Real.log u ≠ 0 := by
      rw [← Real.log_mul hk.ne' hu.1.ne']
      exact (Real.log_neg hku.1 hku.2).ne
    rw [Real.log_mul hk.ne' hu.1.ne']
    field_simp [hlu, hlku]
    rw [add_comm (Real.log u), div_self hlku]
  have henn : Tendsto (ENNReal.ofReal ∘ fun u : ℝ ↦ (-Real.log u) / (-Real.log (k * u)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hmul.eventually (Ioo_mem_nhdsGT zero_lt_one)]
    with u hu hku
  rw [Function.comp_apply, abs_of_neg (Real.log_neg hu.1 hu.2),
    abs_of_neg (Real.log_neg hku.1 hku.2),
    ENNReal.ofReal_div_of_pos (neg_pos.mpr (Real.log_neg hku.1 hku.2))]

private lemma withBot_liminf_div_absLog_le_of_mul_add {f g : ℝ → WithBot ℝ≥0∞}
    {k : ℝ} (hk : 0 < k) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ g (k * ε) + (C : WithBot ℝ≥0∞)) :
    Filter.liminf (fun ε : ℝ ↦ divENNWithBotENN (f ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0) ≤
      Filter.liminf (fun ε : ℝ ↦
        divENNWithBotENN (g ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0) := by
  let L_f := Filter.liminf
    (fun ε : ℝ ↦ divENNWithBotENN (f ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0)
  let L_g := Filter.liminf
    (fun ε : ℝ ↦ divENNWithBotENN (g ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0)
  have hmul_k : Tendsto (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [mul_zero] using ((continuous_const_mul k).tendsto 0).mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos hk hε⟩
  have hmul_kinv : Tendsto (fun u : ℝ ↦ k⁻¹ * u) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [mul_zero] using
          ((continuous_const_mul k⁻¹).tendsto 0).mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun _ hu ↦ mul_pos (inv_pos.mpr hk) hu⟩
  rcases eq_or_ne L_g ⊥ with hLg_eq | hLg_ne
  · have hLg_lt : L_g < ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) := hLg_eq.symm ▸ WithBot.bot_lt_coe 0
    have hfreq_lt0 : ∃ᶠ u in 𝓝[>] (0 : ℝ),
        divENNWithBotENN (g u) (ENNReal.ofReal |Real.log u|) < (0 : WithBot ℝ≥0∞) :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hLg_lt
    have hpull_bound : ∀ᶠ u in 𝓝[>] (0 : ℝ), f (k⁻¹ * u) ≤ g u + (C : WithBot ℝ≥0∞) :=
      (hmul_kinv.eventually hbound).mono fun u hu ↦ by
        rwa [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hu
    have hfreq_u : ∃ᶠ u in 𝓝[>] (0 : ℝ),
        divENNWithBotENN (g u) (ENNReal.ofReal |Real.log u|) < (0 : WithBot ℝ≥0∞) ∧
          f (k⁻¹ * u) ≤ g u + (C : WithBot ℝ≥0∞) :=
      hfreq_lt0.and_eventually hpull_bound
    have hfreq_f_bot : ∃ᶠ ε in 𝓝[>] (0 : ℝ),
        divENNWithBotENN (f ε) (ENNReal.ofReal |Real.log ε|) = ⊥ := by
      refine hmul_kinv.frequently (hfreq_u.mono fun u ⟨hgu, hfu⟩ ↦ ?_)
      have hgu_bot : g u = ⊥ := by
        rcases eq_or_ne (g u) ⊥ with hbot | hne
        · exact hbot
        · obtain ⟨r, hgu_eq⟩ := WithBot.ne_bot_iff_exists.mp hne
          rw [← hgu_eq, divENNWithBotENN_coe] at hgu
          change ((r / ENNReal.ofReal |Real.log u| : ℝ≥0∞) : WithBot ℝ≥0∞) <
            ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) at hgu
          rw [WithBot.coe_lt_coe] at hgu
          exact absurd hgu (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ _))
      rw [hgu_bot] at hfu
      have hfu_bot : f (k⁻¹ * u) = ⊥ := eq_bot_iff.mpr (hfu.trans (by simp))
      rw [hfu_bot, divENNWithBotENN_bot]
    exact (Filter.liminf_le_of_frequently_le (hfreq_f_bot.mono fun _ h ↦ h.le)).trans_eq hLg_eq.symm
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hLg_ne
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · have hLg_top : L_g = ⊤ := ha.symm.trans WithBot.coe_top
      exact (le_top : L_f ≤ ⊤).trans_eq hLg_top.symm
    · rcases eq_or_ne L_f ⊥ with hLf_bot | hLf_ne
      · exact hLf_bot.le.trans bot_le
      · obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hLf_ne
        change L_f ≤ L_g
        rw [← hb, ← ha, WithBot.coe_le_coe]
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        let δ₁ : ℝ≥0 := δ / 4
        have hδ₁ : 0 < δ₁ := div_pos hδ (by norm_num)
        have ha_lt : L_g < ((a + (δ₁ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          rw [← ha, WithBot.coe_lt_coe]
          exact ENNReal.lt_add_right ha_top (ENNReal.coe_ne_zero.mpr hδ₁.ne')
        have hfreq_g : ∃ᶠ u in 𝓝[>] (0 : ℝ),
            divENNWithBotENN (g u) (ENNReal.ofReal |Real.log u|) <
              ((a + (δ₁ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) ha_lt
        have hev_kbound : ∀ᶠ u in 𝓝[>] (0 : ℝ), f (k⁻¹ * u) ≤ g u + (C : WithBot ℝ≥0∞) :=
          (hmul_kinv.eventually hbound).mono fun u hu ↦ by
            rwa [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hu
        have hev_C : ∀ᶠ u in 𝓝[>] (0 : ℝ),
            C / ENNReal.ofReal |Real.log (k⁻¹ * u)| < (δ₁ : ℝ≥0∞) := by
          have hlim : Tendsto (fun u : ℝ ↦ C * (ENNReal.ofReal |Real.log (k⁻¹ * u)|)⁻¹)
              (𝓝[>] 0) (𝓝 0) := by
            simpa only [mul_zero, Function.comp_def] using
              ENNReal.Tendsto.const_mul (tendsto_absLog_inv_zero.comp hmul_kinv) (Or.inr hC)
          exact (hlim.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hδ₁))).mono fun u hu ↦ by
            simpa only [div_eq_mul_inv] using hu
        have hev_ratio : ∀ᶠ u in 𝓝[>] (0 : ℝ),
            (a + (δ₁ : ℝ≥0∞)) *
              (ENNReal.ofReal |Real.log u| / ENNReal.ofReal |Real.log (k⁻¹ * u)|) <
              a + 2 * (δ₁ : ℝ≥0∞) := by
          have hlim_ratio := tendsto_absLog_div_mul (inv_pos.mpr hk)
          have hlim_prod : Tendsto (fun u : ℝ ↦ (a + (δ₁ : ℝ≥0∞)) *
              (ENNReal.ofReal |Real.log u| / ENNReal.ofReal |Real.log (k⁻¹ * u)|))
              (𝓝[>] 0) (𝓝 (a + (δ₁ : ℝ≥0∞))) := by
            simpa only [mul_one] using ENNReal.Tendsto.const_mul hlim_ratio
              (Or.inr (ENNReal.add_ne_top.mpr ⟨ha_top, ENNReal.coe_ne_top⟩))
          have hlt_add : a + (δ₁ : ℝ≥0∞) < a + 2 * (δ₁ : ℝ≥0∞) := by
            rw [two_mul, ← add_assoc]
            exact ENNReal.lt_add_right
              (ENNReal.add_ne_top.mpr ⟨ha_top, ENNReal.coe_ne_top⟩)
              (ENNReal.coe_ne_zero.mpr hδ₁.ne')
          exact hlim_prod.eventually (gt_mem_nhds hlt_add)
        have hev_Ioo : ∀ᶠ u in 𝓝[>] (0 : ℝ),
            u ∈ Set.Ioo (0 : ℝ) 1 ∧ k⁻¹ * u ∈ Set.Ioo (0 : ℝ) 1 :=
          Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
            (hmul_kinv.eventually (Ioo_mem_nhdsGT zero_lt_one))
        have hfreq_all : ∃ᶠ u in 𝓝[>] (0 : ℝ),
            divENNWithBotENN (g u) (ENNReal.ofReal |Real.log u|) <
              ((a + (δ₁ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
            f (k⁻¹ * u) ≤ g u + (C : WithBot ℝ≥0∞) ∧
            C / ENNReal.ofReal |Real.log (k⁻¹ * u)| < (δ₁ : ℝ≥0∞) ∧
            (a + (δ₁ : ℝ≥0∞)) *
              (ENNReal.ofReal |Real.log u| / ENNReal.ofReal |Real.log (k⁻¹ * u)|) <
              a + 2 * (δ₁ : ℝ≥0∞) ∧
            (u ∈ Set.Ioo (0 : ℝ) 1 ∧ k⁻¹ * u ∈ Set.Ioo (0 : ℝ) 1) :=
          hfreq_g.and_eventually
            (hev_kbound.and (hev_C.and (hev_ratio.and hev_Ioo)))
        have hfreq_eps : ∃ᶠ ε in 𝓝[>] (0 : ℝ),
            divENNWithBotENN (f ε) (ENNReal.ofReal |Real.log ε|) ≤
              ((a + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          refine hmul_kinv.frequently (hfreq_all.mono fun u ⟨hgu, hfu, hCu, hrat, hu, hku⟩ ↦ ?_)
          rcases eq_or_ne (g u) ⊥ with hgu_bot | hgu_ne
          · rw [hgu_bot] at hfu
            have hfu_bot : f (k⁻¹ * u) = ⊥ := eq_bot_iff.mpr (hfu.trans (by simp))
            rw [hfu_bot, divENNWithBotENN_bot]
            exact bot_le
          · obtain ⟨rg, hgu_eq⟩ := WithBot.ne_bot_iff_exists.mp hgu_ne
            have hfu_le : f (k⁻¹ * u) ≤ ((rg + C : ℝ≥0∞) : WithBot ℝ≥0∞) := by
              rw [← hgu_eq] at hfu
              exact hfu
            have hdiv_le : divENNWithBotENN (f (k⁻¹ * u)) (ENNReal.ofReal |Real.log (k⁻¹ * u)|) ≤
                (((rg + C) / ENNReal.ofReal |Real.log (k⁻¹ * u)| : ℝ≥0∞) : WithBot ℝ≥0∞) :=
              (divENNWithBotENN_mono_left hfu_le _).trans_eq rfl
            refine hdiv_le.trans (WithBot.coe_le_coe.mpr ?_)
            rw [← hgu_eq, divENNWithBotENN_coe, WithBot.coe_lt_coe] at hgu
            have hlog_u0 := negLogENN_ne_zero hu.1 hu.2
            have hlog_utop : ENNReal.ofReal |Real.log u| ≠ ⊤ := ENNReal.ofReal_ne_top
            have hrg_le : rg ≤ (a + (δ₁ : ℝ≥0∞)) * ENNReal.ofReal |Real.log u| :=
              (ENNReal.div_lt_iff (Or.inl hlog_u0) (Or.inl hlog_utop)).mp hgu |>.le
            have h3 : 2 * δ₁ + δ₁ ≤ δ := by
              dsimp [δ₁]
              rw [← NNReal.coe_le_coe]
              push_cast
              linarith [δ.coe_nonneg]
            calc (rg + C) / ENNReal.ofReal |Real.log (k⁻¹ * u)|
                = rg / ENNReal.ofReal |Real.log (k⁻¹ * u)| +
                    C / ENNReal.ofReal |Real.log (k⁻¹ * u)| := ENNReal.add_div
              _ ≤ ((a + (δ₁ : ℝ≥0∞)) * ENNReal.ofReal |Real.log u|) /
                    ENNReal.ofReal |Real.log (k⁻¹ * u)| + (δ₁ : ℝ≥0∞) :=
                  add_le_add (ENNReal.div_le_div_right hrg_le _) hCu.le
              _ = (a + (δ₁ : ℝ≥0∞)) *
                    (ENNReal.ofReal |Real.log u| / ENNReal.ofReal |Real.log (k⁻¹ * u)|) +
                    (δ₁ : ℝ≥0∞) := by rw [mul_div_assoc]
              _ ≤ (a + 2 * (δ₁ : ℝ≥0∞)) + (δ₁ : ℝ≥0∞) := add_le_add hrat.le le_rfl
              _ ≤ a + (δ : ℝ≥0∞) := by
                  rw [add_assoc]
                  refine add_le_add le_rfl ?_
                  norm_cast
        have hLf_le : L_f ≤ ((a + (δ : ℝ≥0∞) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
          Filter.liminf_le_of_frequently_le hfreq_eps
        rw [← hb, WithBot.coe_le_coe] at hLf_le
        exact hLf_le

end ExtendedLogAndQuotients

/-! ### 3. Sofic scale entropy and metric mean dimensions -/

section SoficMetricMeanDimDefs

/-- Sofic scale entropy at finite `(F, δ)` and scale `ε`:
$h^\varepsilon_{\Sigma,\infty}(\rho, F, \delta) = \limsup_{i \to \infty}
d_i^{-1} \log N_\varepsilon(\mathrm{Map}(\rho, F, \delta, \sigma_i), \rho_\infty)$
in `WithBot ℝ≥0∞`. -/
noncomputable def soficScaleEntropyWith (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ)
    (F : Finset G) (δ ε : ℝ) : WithBot ℝ≥0∞ :=
  Filter.limsup (fun i ↦ divENNWithBot
    (ennLogNat (sepCardWith (prodDistInfty ρ) ε (soficMapSet G ρ F δ (σ i))))
    (d i)) atTop

theorem soficScaleEntropyWith_def (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ)
    (F : Finset G) (δ ε : ℝ) :
    soficScaleEntropyWith G d σ ρ F δ ε =
      Filter.limsup (fun i ↦ divENNWithBot
        (ennLogNat (sepCardWith (prodDistInfty ρ) ε (soficMapSet G ρ F δ (σ i))))
        (d i)) atTop := by rfl

/-- Sofic scale entropy $h^\varepsilon_{\Sigma,\infty}(\rho) =
\inf_{F, \delta > 0} h^\varepsilon_{\Sigma,\infty}(\rho, F, \delta)$ in `WithBot ℝ≥0∞`. -/
noncomputable def soficScaleEntropy (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) (ε : ℝ) :
    WithBot ℝ≥0∞ :=
  ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}), soficScaleEntropyWith G d σ ρ F δ.val ε

theorem soficScaleEntropy_def (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) (ε : ℝ) :
    soficScaleEntropy G d σ ρ ε =
      ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}), soficScaleEntropyWith G d σ ρ F δ.val ε := by rfl

/-- Lower sofic metric mean dimension $\underline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho) =
\liminf_{\varepsilon \to 0^+} h^\varepsilon_{\Sigma,\infty}(\rho) / \lvert \log \varepsilon \rvert$
in `WithBot ℝ≥0∞`. -/
noncomputable def soficLowerMetricMeanDimWith (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) : WithBot ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ ↦
    divENNWithBotENN (soficScaleEntropy G d σ ρ ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0)

theorem soficLowerMetricMeanDimWith_def (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) :
    soficLowerMetricMeanDimWith G d σ ρ =
      Filter.liminf (fun ε : ℝ ↦
        divENNWithBotENN (soficScaleEntropy G d σ ρ ε) (ENNReal.ofReal |Real.log ε|))
        (𝓝[>] 0) := by rfl

/-- Upper sofic metric mean dimension $\overline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho) =
\limsup_{\varepsilon \to 0^+} h^\varepsilon_{\Sigma,\infty}(\rho) / \lvert \log \varepsilon \rvert$
in `WithBot ℝ≥0∞`. -/
noncomputable def soficUpperMetricMeanDimWith (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) : WithBot ℝ≥0∞ :=
  Filter.limsup (fun ε : ℝ ↦
    divENNWithBotENN (soficScaleEntropy G d σ ρ ε) (ENNReal.ofReal |Real.log ε|)) (𝓝[>] 0)

theorem soficUpperMetricMeanDimWith_def (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) :
    soficUpperMetricMeanDimWith G d σ ρ =
      Filter.limsup (fun ε : ℝ ↦
        divENNWithBotENN (soficScaleEntropy G d σ ρ ε) (ENNReal.ofReal |Real.log ε|))
        (𝓝[>] 0) := by rfl

theorem soficLowerMetricMeanDimWith_le_upper (G : Type*) {X : Type*} [SMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) :
    soficLowerMetricMeanDimWith G d σ ρ ≤ soficUpperMetricMeanDimWith G d σ ρ :=
  Filter.liminf_le_limsup

/-- Intrinsic sofic metric mean dimension $\mathrm{mdim}_{\Sigma,\mathrm{M}}(X) =
\inf_{\rho\text{ compatible}} \underline{\mathrm{mdim}}_{\Sigma,\mathrm{M}}(X, \rho)$ in
`WithBot ℝ≥0∞`. -/
noncomputable def soficMetricMeanDim (G X : Type*) [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) : WithBot ℝ≥0∞ :=
  ⨅ (ρ : {ρ : X → X → ℝ // TopologicalSpace.IsCompatibleMetric ρ}),
    soficLowerMetricMeanDimWith G d σ ρ.val

theorem soficMetricMeanDim_def (G X : Type*) [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficMetricMeanDim G X d σ =
      ⨅ (ρ : {ρ : X → X → ℝ // TopologicalSpace.IsCompatibleMetric ρ}),
        soficLowerMetricMeanDimWith G d σ ρ.val := by rfl

end SoficMetricMeanDimDefs

/-! ### 4. Dynamically generating continuous pseudometrics realize the infimum -/

section DynGenOptimization

private lemma soficLowerMetricMeanDimWith_of_isEmpty (G : Type*) {X : Type*} [SMul G X]
    [IsEmpty X] {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (σ : ∀ i, G → Equiv.Perm (Fin (d i)))
    (ρ : X → X → ℝ) :
    soficLowerMetricMeanDimWith G d σ ρ = ⊥ := by
  have hmap : ∀ F δ i, soficMapSet G ρ F δ (σ i) = ∅ := fun F δ i ↦ by
    ext φ; exact isEmptyElim (φ ⟨0, hd i⟩)
  have hsc : ∀ ε, soficScaleEntropy G d σ ρ ε = ⊥ := fun ε ↦ by
    rw [soficScaleEntropy_def]
    refine eq_bot_iff.mpr (iInf₂_le ∅ ⟨1, zero_lt_one⟩ |>.trans ?_)
    rw [soficScaleEntropyWith_def]
    have hconst : (fun i ↦ divENNWithBot
        (ennLogNat (sepCardWith (prodDistInfty ρ) ε (soficMapSet G ρ ∅ 1 (σ i)))) (d i)) =
        fun _ ↦ ⊥ := by
      ext i
      rw [hmap ∅ 1 i, sepCardWith_empty, ennLogNat_zero, divENNWithBot_bot]
    rw [hconst, Filter.limsup_const]
  rw [soficLowerMetricMeanDimWith_def]
  have hconst : (fun ε : ℝ ↦
      divENNWithBotENN (soficScaleEntropy G d σ ρ ε) (ENNReal.ofReal |Real.log ε|)) =
      fun _ ↦ ⊥ := by
    ext ε
    rw [hsc ε, divENNWithBotENN_bot]
  rw [hconst, Filter.liminf_const]

private lemma card_filter_badCoords_le {G X : Type*} [SMul G X]
    {ρ : X → X → ℝ} (_hρ_nn : ∀ a b, 0 ≤ ρ a b) {d : ℕ} (hd : 0 < d)
    (σ : G → Equiv.Perm (Fin d)) {F : Finset G} {δ : ℝ} (_hδ : 0 < δ)
    {φ : Fin d → X} (hφ : φ ∈ soficMapSet G ρ F δ σ)
    {g : G} (hg : g ∈ F) {η : ℝ} (hη : 0 < η) :
    ((Finset.univ.filter fun v : Fin d ↦ η ≤ ρ (φ (σ g v)) (g • φ v)).card : ℝ) ≤
      (δ / η) ^ 2 * (d : ℝ) := by
  let B := Finset.univ.filter fun v : Fin d ↦ η ≤ ρ (φ (σ g v)) (g • φ v)
  have hB : (B.card : ℝ) * η ^ 2 ≤ ∑ v ∈ B, (ρ (φ (σ g v)) (g • φ v)) ^ 2 := by
    calc (B.card : ℝ) * η ^ 2 = ∑ _v ∈ B, η ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B, (ρ (φ (σ g v)) (g • φ v)) ^ 2 := Finset.sum_le_sum fun v hv ↦
          pow_le_pow_left₀ hη.le (Finset.mem_filter.mp hv).2 2
  have hsum_le : ∑ v ∈ B, (ρ (φ (σ g v)) (g • φ v)) ^ 2 ≤
      ∑ v : Fin d, (ρ (φ (σ g v)) (g • φ v)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hmap := (mem_soficMapSet_iff.mp hφ) g hg
  have hsq : (prodDistL2 ρ (φ ∘ σ g) (fun k ↦ g • φ k)) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (prodDistL2_nonneg _ _ _) hmap 2
  rw [sq_prodDistL2] at hsq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul_d : ∑ v : Fin d, (ρ (φ (σ g v)) (g • φ v)) ^ 2 ≤ δ ^ 2 * (d : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsq hd_pos.le
    rw [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hd_pos.ne'] at this
    exact this
  have hB_le : (B.card : ℝ) * η ^ 2 ≤ δ ^ 2 * (d : ℝ) := hB.trans (hsum_le.trans hmul_d)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hη)]
  exact hB_le

private lemma exists_finset_open_ball_cover_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset X, C.Nonempty ∧ ∀ x : X, ∃ c ∈ C, ρ x c < r := by
  classical
  let B : X → Set X := fun c ↦ {x : X | ρ x c < r}
  have hBo : ∀ c : X, IsOpen (B c) := fun c ↦
    isOpen_lt (hρ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hBc : Set.univ ⊆ ⋃ c : X, B c := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by change ρ x x < r; rw [hρ.dist_self]; exact hr⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover B hBo hBc
  have hC_ne : C.Nonempty := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have := hC (Set.mem_univ (Classical.arbitrary X))
      simp at this
    · exact hne
  refine ⟨C, hC_ne, fun x ↦ ?_⟩
  obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_univ x))
  exact ⟨c, hcC, hxc⟩

private lemma card_supported_finset_fun_le {d M m : ℕ} (hM : 1 ≤ M) :
    ((Finset.univ.filter fun p : Finset (Fin d) × (Fin d → Fin M) ↦
        p.1.card ≤ m ∧ ∀ v ∉ p.1, p.2 v = ⟨0, hM⟩).card : ℕ) ≤ 2 ^ d * M ^ m := by
  classical
  let T := Finset.univ.filter fun p : Finset (Fin d) × (Fin d → Fin M) ↦
    p.1.card ≤ m ∧ ∀ v ∉ p.1, p.2 v = ⟨0, hM⟩
  let Bs := (Finset.univ : Finset (Fin d)).powerset.filter fun B : Finset (Fin d) ↦ B.card ≤ m
  let fibres (B : Finset (Fin d)) :=
    (Finset.univ : Finset (Fin d → Fin M)).filter fun f ↦ ∀ v ∉ B, f v = ⟨0, hM⟩
  have hT_sub : T ⊆ Bs.biUnion fun B ↦ (fibres B).image fun f ↦ (B, f) := fun p hp ↦ by
    obtain ⟨hcard, hzero⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
      Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩, rfl⟩⟩
  have hfib_card : ∀ B ∈ Bs, (fibres B).card ≤ M ^ m := fun B hB ↦ by
    have hBm : B.card ≤ m := (Finset.mem_filter.mp hB).2
    let restrict : (Fin d → Fin M) → (B → Fin M) := fun f v ↦ f v.val
    have hinj : ∀ f₁ ∈ fibres B, ∀ f₂ ∈ fibres B, restrict f₁ = restrict f₂ → f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ heq
      ext v
      by_cases hv : v ∈ B
      · exact congrArg Fin.val (congrFun heq ⟨v, hv⟩)
      · exact congrArg Fin.val
          (((Finset.mem_filter.mp hf₁).2 v hv).trans ((Finset.mem_filter.mp hf₂).2 v hv).symm)
    have h1 : (fibres B).card ≤ Fintype.card (B → Fin M) :=
      Finset.card_le_card_of_injOn restrict (fun _ _ ↦ Finset.mem_univ _) hinj
    have h2 : Fintype.card (B → Fin M) = M ^ B.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (h1.trans_eq h2).trans (Nat.pow_le_pow_right hM hBm)
  have hT_card : T.card ≤ ∑ B ∈ Bs, (fibres B).card :=
    (Finset.card_le_card hT_sub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun B _ ↦ Finset.card_image_le))
  have hBs_card : Bs.card ≤ 2 ^ d := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  calc T.card ≤ ∑ B ∈ Bs, (fibres B).card := hT_card
    _ ≤ ∑ _B ∈ Bs, M ^ m := Finset.sum_le_sum hfib_card
    _ = Bs.card * M ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ d * M ^ m := Nat.mul_le_mul_right _ hBs_card

private lemma le_withBot_iInf₂_add {ι₁ : Type*} {ι₂ : ι₁ → Type*}
    {f : ∀ i, ι₂ i → WithBot ℝ≥0∞} {x : WithBot ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ i j, x ≤ f i j + (c : WithBot ℝ≥0∞)) :
    x ≤ (⨅ i, ⨅ j, f i j) + (c : WithBot ℝ≥0∞) := by
  rcases eq_or_ne x ⊥ with rfl | hx_ne
  · exact bot_le
  · obtain ⟨rx, hrx⟩ := WithBot.ne_bot_iff_exists.mp hx_ne
    rw [← hrx] at h ⊢
    by_cases hbot : ∃ i j, f i j = ⊥
    · obtain ⟨i, j, hij⟩ := hbot
      have hbad := h i j
      rw [hij] at hbad
      change ((rx : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ ⊥ at hbad
      exact absurd hbad (not_le_of_gt (WithBot.bot_lt_coe rx))
    · push Not at hbot
      choose g hg using fun i j ↦ WithBot.ne_bot_iff_exists.mp (hbot i j)
      have hsub : ∀ i j, ((rx - c : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ f i j := fun i j ↦ by
        have hij := h i j
        rw [← hg i j, withBot_coe_add, WithBot.coe_le_coe] at hij
        rw [← hg i j, WithBot.coe_le_coe]
        exact tsub_le_iff_right.mpr hij
      have hinf : ((rx - c : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ ⨅ i, ⨅ j, f i j := le_iInf₂ hsub
      rcases eq_or_ne (⨅ i, ⨅ j, f i j) ⊥ with hinf_bot | hinf_ne
      · rw [hinf_bot] at hinf
        exact absurd hinf (not_le_of_gt (WithBot.bot_lt_coe (rx - c)))
      · obtain ⟨ra, hra⟩ := WithBot.ne_bot_iff_exists.mp hinf_ne
        rw [← hra, withBot_coe_add, WithBot.coe_le_coe]
        rw [← hra, WithBot.coe_le_coe] at hinf
        exact tsub_le_iff_right.mp hinf

private lemma soficLowerMetricMeanDimWith_le_of_dynGen (G : Type*) {X : Type*} [Group G]
    [Countable G] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X]
    {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (hσ : Group.IsSoficApproxSeq d σ)
    {ρ' : X → X → ℝ} (hρ' : TopologicalSpace.IsContinuousPseudometricFn ρ')
    (hdyn : IsDynamicallyGenerating G ρ') :
    ∃ (ρ : X → X → ℝ), TopologicalSpace.IsCompatibleMetric ρ ∧
      soficLowerMetricMeanDimWith G d σ ρ ≤ soficLowerMetricMeanDimWith G d σ ρ' := by
  classical
  obtain ⟨s, hs⟩ := exists_surjective_nat G
  let g : ℕ → G := Nat.rec 1 (fun k _ ↦ s k)
  have hg0 : g 0 = 1 := rfl
  have hgsurj : Function.Surjective g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hs x
    exact ⟨k + 1, rfl⟩
  obtain ⟨B_bound, hB_le⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (X × X))).bddAbove_image hρ'.continuous.continuousOn
  let M : ℝ := max 1 B_bound
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_le : ∀ x y : X, ρ' x y ≤ M := fun x y ↦
    (hB_le ⟨(x, y), Set.mem_univ _, rfl⟩).trans (le_max_right _ _)
  let fTerm : ℕ → X × X → ℝ := fun k p ↦ (1 / 2 : ℝ) ^ k * ρ' (g k • p.1) (g k • p.2)
  have hfTerm_cont : ∀ k, Continuous (fTerm k) := fun k ↦
    continuous_const.mul (hρ'.continuous.comp
      (((continuous_const_smul (g k)).comp continuous_fst).prodMk
        ((continuous_const_smul (g k)).comp continuous_snd)))
  have hfTerm_bound : ∀ k p, ‖fTerm k p‖ ≤ M * (1 / 2 : ℝ) ^ k := fun k p ↦ by
    have hnn : 0 ≤ fTerm k p := mul_nonneg (by positivity) (hρ'.nonneg _ _)
    rw [Real.norm_of_nonneg hnn, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_le _ _) (by positivity)
  have hsumm_bound : Summable fun k : ℕ ↦ M * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left M
  let ρ : X → X → ℝ := fun x y ↦ ∑' k : ℕ, fTerm k (x, y)
  have hsumm : ∀ x y : X, Summable fun k : ℕ ↦ fTerm k (x, y) := fun x y ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hρ'.nonneg _ _))
      (fun k ↦ by
        have := hfTerm_bound k (x, y)
        rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (hρ'.nonneg _ _))] at this)
      hsumm_bound
  have hρ_cont_fn : TopologicalSpace.IsContinuousPseudometricFn ρ :=
    { nonneg := fun x y ↦ tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hρ'.nonneg _ _)
      dist_self := fun x ↦ by simp [ρ, fTerm, hρ'.dist_self]
      dist_comm := fun x y ↦ by
        refine tsum_congr fun k ↦ ?_
        dsimp [fTerm]
        rw [hρ'.dist_comm]
      dist_triangle := fun x y z ↦ by
        refine (Summable.tsum_le_tsum (fun k ↦ ?_) (hsumm x z)
          ((hsumm x y).add (hsumm y z))).trans_eq ((hsumm x y).tsum_add (hsumm y z))
        dsimp [fTerm]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hρ'.dist_triangle _ _ _) (by positivity)
      continuous := continuous_tsum hfTerm_cont hsumm_bound hfTerm_bound }
  have hρ_compat : TopologicalSpace.IsCompatibleMetric ρ := by
    refine TopologicalSpace.IsCompatibleMetric.of_isContinuousPseudometricFn_eq_zero hρ_cont_fn
      fun {x y} h0 ↦ ?_
    by_contra hne
    obtain ⟨h, hh⟩ := hdyn hne
    obtain ⟨k, rfl⟩ := hgsurj h
    have hterm_pos : 0 < fTerm k (x, y) := mul_pos (by positivity) hh
    have hle : fTerm k (x, y) ≤ ρ x y :=
      (hsumm x y).le_tsum k fun j _ ↦ mul_nonneg (by positivity) (hρ'.nonneg _ _)
    linarith
  have hρ'_le_ρ : ∀ x y : X, ρ' x y ≤ ρ x y := fun x y ↦ by
    have hle := (hsumm x y).le_tsum 0 fun j _ ↦ mul_nonneg (by positivity) (hρ'.nonneg _ _)
    have h0 : fTerm 0 (x, y) = ρ' x y := by simp [fTerm, hg0]
    exact h0 ▸ hle
  refine ⟨ρ, hρ_compat, ?_⟩
  have hscale : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      soficScaleEntropy G d σ ρ ε ≤
        soficScaleEntropy G d σ ρ' (ε / 8) +
          ((ENNReal.ofReal (Real.log 2 + 1) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε_pos : 0 < ε := hε.1
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (8 * M))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hK_tail : (∑' m : ℕ, (1 / 2 : ℝ) ^ (K + m) * M) < ε / 4 := by
      have heq_t : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (K + m) * M) =
          fun m ↦ ((1 / 2 : ℝ) ^ K * M) * (1 / 2 : ℝ) ^ m := funext fun m ↦ by
        rw [pow_add]; ring
      rw [heq_t, tsum_mul_left, tsum_geometric_two]
      have h1 : (1 / 2 : ℝ) ^ K < ε / (8 * M) := hK
      have hM_pos : 0 < M := zero_lt_one.trans_le hM1
      calc ((1 / 2 : ℝ) ^ K * M) * 2
          < (ε / (8 * M) * M) * 2 := by nlinarith
        _ = ε / 4 := by field_simp [hM_pos.ne']; ring
    obtain ⟨C, hC_ne, hC_cov⟩ :=
      exists_finset_open_ball_cover_of_compact hρ_compat (by positivity : 0 < ε / 4)
    let NC : ℕ := max 2 C.card
    have hNC2 : 2 ≤ NC := le_max_left _ _
    have hNC1 : 1 ≤ NC := by omega
    have hlogNC : 0 < Real.log (NC : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < NC))
    rw [soficScaleEntropy_def G (ρ := ρ')]
    refine le_withBot_iInf₂_add fun F' δ' ↦ ?_
    let F : Finset G := F' ∪ (Finset.range K).image g
    let δ_cand : ℝ := (ε / 16) * √(1 / ((K + 1 : ℝ) * Real.log (NC : ℝ)))
    let δ : ℝ := min δ'.val δ_cand
    have hδ_pos : 0 < δ := lt_min δ'.property (by positivity)
    have hδ_le' : δ ≤ δ'.val := min_le_left _ _
    have hδ_cand : δ ≤ δ_cand := min_le_right _ _
    have hα_bound : (K : ℝ) * (16 * δ / ε) ^ 2 * Real.log (NC : ℝ) ≤ 1 := by
      have h1 : 16 * δ / ε ≤ √(1 / ((K + 1 : ℝ) * Real.log (NC : ℝ))) := by
        rw [div_le_iff₀ hε_pos]
        calc 16 * δ ≤ 16 * δ_cand := by linarith
          _ = ε * √(1 / ((K + 1 : ℝ) * Real.log (NC : ℝ))) := by dsimp [δ_cand]; ring
          _ = √(1 / ((K + 1 : ℝ) * Real.log (NC : ℝ))) * ε := mul_comm _ _
      have h2 : (16 * δ / ε) ^ 2 ≤ 1 / ((K + 1 : ℝ) * Real.log (NC : ℝ)) := by
        calc (16 * δ / ε) ^ 2 ≤ (√(1 / ((K + 1 : ℝ) * Real.log (NC : ℝ)))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = 1 / ((K + 1 : ℝ) * Real.log (NC : ℝ)) := Real.sq_sqrt (by positivity)
      calc (K : ℝ) * (16 * δ / ε) ^ 2 * Real.log (NC : ℝ)
          ≤ (K : ℝ) * (1 / ((K + 1 : ℝ) * Real.log (NC : ℝ))) * Real.log (NC : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K)) hlogNC.le
        _ = (K : ℝ) / ((K : ℝ) + 1) := by field_simp [hlogNC.ne']
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [soficScaleEntropy_def G (ρ := ρ)]
    refine (iInf₂_le F ⟨δ, hδ_pos⟩).trans ?_
    rw [soficScaleEntropyWith_def G (ρ := ρ), soficScaleEntropyWith_def G (ρ := ρ')]
    refine le_trans ?_ (withBot_limsup_add_const_le
      (fun i ↦ divENNWithBot (ennLogNat (sepCardWith (prodDistInfty ρ') (ε / 8)
        (soficMapSet G ρ' F' δ'.val (σ i)))) (d i)) ENNReal.ofReal_ne_top)
    refine Filter.limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)
    let Y := soficMapSet G ρ F δ (σ i)
    let Y' := soficMapSet G ρ' F' δ'.val (σ i)
    have hY_sub : Y ⊆ Y' := fun φ hφ s hs' ↦ by
      have hL2 : prodDistL2 ρ' (φ ∘ σ i s) (fun k ↦ s • φ k) ≤
          prodDistL2 ρ (φ ∘ σ i s) (fun k ↦ s • φ k) := by
        rw [prodDistL2_def, prodDistL2_def]
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
          pow_le_pow_left₀ (hρ'.nonneg _ _) (hρ'_le_ρ _ _) 2) (by positivity))
      exact hL2.trans ((hφ s (Finset.mem_union_left _ hs')).trans hδ_le')
    rcases Y.eq_empty_or_nonempty with hY_emp | hY_ne
    · rw [show soficMapSet G ρ F δ (σ i) = ∅ from hY_emp, sepCardWith_empty, ennLogNat_zero,
        divENNWithBot_bot]
      exact bot_le
    · have hY'_ne : Y'.Nonempty := hY_ne.mono hY_sub
      have hdi_pos : 0 < d i := hσ.pos i
      have hdi_r : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr hdi_pos
      have hρ'inf_cont : TopologicalSpace.IsContinuousPseudometricFn
          (fun a b : Fin (d i) → X ↦ prodDistInfty ρ' a b) :=
        { nonneg := prodDistInfty_nonneg hρ'.nonneg
          dist_self := prodDistInfty_self hρ'.dist_self
          dist_comm := prodDistInfty_comm hρ'.dist_comm
          dist_triangle := prodDistInfty_triangle hρ'.dist_triangle
          continuous := by
            rw [show (fun p : (Fin (d i) → X) × (Fin (d i) → X) ↦ prodDistInfty ρ' p.1 p.2) =
                fun p ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hdi_pos⟩⟩)
                  fun v ↦ ρ' (p.1 v) (p.2 v) from
              funext fun p ↦ prodDistInfty_eq_sup' ρ' hdi_pos p.1 p.2]
            exact Continuous.finset_sup'_apply
              (f := fun v (p : (Fin (d i) → X) × (Fin (d i) → X)) ↦ ρ' (p.1 v) (p.2 v))
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hdi_pos⟩⟩) fun v _ ↦ by
                have h1 : Continuous fun p : (Fin (d i) → X) × (Fin (d i) → X) ↦ (p.1 v, p.2 v) :=
                  ((continuous_apply v).comp continuous_fst).prodMk
                    ((continuous_apply v).comp continuous_snd)
                exact hρ'.continuous.comp h1 }
      have hY'_comp : IsCompact Y' := by
        refine (IsClosed.isCompact ?_)
        rw [show Y' = ⋂ s ∈ F', {φ : Fin (d i) → X |
            prodDistL2 ρ' (φ ∘ σ i s) (fun k ↦ s • φ k) ≤ δ'.val} by ext φ; simp [Y']]
        refine isClosed_biInter fun s _ ↦ isClosed_le ?_ continuous_const
        refine Real.continuous_sqrt.comp
          (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_))
        have hk : Continuous fun φ : Fin (d i) → X ↦ (φ (σ i s k), s • φ k) :=
          (continuous_apply (σ i s k)).prodMk ((continuous_const_smul s).comp (continuous_apply k))
        exact (hρ'.continuous.comp hk).pow 2
      obtain ⟨S, hSY', _, hS_card, hS_cov⟩ :=
        exists_maximal_isSeparatedWith_of_compact hρ'inf_cont hY'_comp (by positivity : 0 < ε / 8)
      have hS_ne : S.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hY'_ne
        obtain ⟨s₀, hs₀, _⟩ := hS_cov y₀ hy₀
        exact ⟨s₀, hs₀⟩
      have hS_pos : 0 < S.card := hS_ne.card_pos
      have hsep_S : ennLogNat (sepCardWith (prodDistInfty ρ') (ε / 8) Y') =
          ((ENNReal.ofReal (Real.log (S.card : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
        rw [← hS_card, ennLogNat_natCast hS_pos]
      have hY_comp : IsCompact Y := isCompact_soficMapSet G hρ_compat F δ (σ i)
      have hρinf_cont : TopologicalSpace.IsContinuousPseudometricFn
          (fun a b : Fin (d i) → X ↦ prodDistInfty ρ a b) :=
        TopologicalSpace.IsContinuousPseudometricFn.of_isCompatibleMetric
          (hρ_compat.prodDistInfty hdi_pos)
      obtain ⟨E, hEY, hE_sep, hE_card, _⟩ :=
        exists_maximal_isSeparatedWith_of_compact hρinf_cont hY_comp hε_pos
      have hE_ne : E.Nonempty := by
        by_contra hE_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hE_emp
        have h0 := hE_card
        rw [hE_emp, Finset.card_empty, Nat.cast_zero] at h0
        have h1 := one_le_sepCardWith_of_nonempty (prodDistInfty ρ) ε hY_ne
        rw [← h0] at h1
        exact absurd h1 (by decide)
      have hE_pos : 0 < E.card := hE_ne.card_pos
      let m : ℕ := Nat.floor ((K : ℝ) * (16 * δ / ε) ^ 2 * (d i : ℝ))
      let badB (φ : Fin (d i) → X) : Finset (Fin (d i)) :=
        Finset.univ.filter fun v ↦
          ∃ k ∈ Finset.range K, ε / 16 ≤ ρ (φ (σ i (g k) v)) (g k • φ v)
      have hbadB_le : ∀ φ ∈ E, (badB φ).card ≤ m := fun φ hφE ↦ by
        refine Nat.le_floor ?_
        have hsub : badB φ ⊆ (Finset.range K).biUnion fun k ↦
            Finset.univ.filter fun v : Fin (d i) ↦ ε / 16 ≤ ρ (φ (σ i (g k) v)) (g k • φ v) :=
          fun v hv ↦ by
            obtain ⟨k, hk, hge⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge⟩⟩
        have hcard_r : ((badB φ).card : ℝ) ≤ ∑ k ∈ Finset.range K,
            ((Finset.univ.filter fun v : Fin (d i) ↦
              ε / 16 ≤ ρ (φ (σ i (g k) v)) (g k • φ v)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        refine hcard_r.trans ?_
        have hterm : ∀ k ∈ Finset.range K,
            ((Finset.univ.filter fun v : Fin (d i) ↦
              ε / 16 ≤ ρ (φ (σ i (g k) v)) (g k • φ v)).card : ℝ) ≤
              (16 * δ / ε) ^ 2 * (d i : ℝ) := fun k hk ↦ by
          have hgF : g k ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem g hk)
          have hb := card_filter_badCoords_le hρ_compat.nonneg hdi_pos (σ i) hδ_pos
            (hEY hφE) hgF (by positivity : 0 < ε / 16)
          rwa [show δ / (ε / 16) = 16 * δ / ε by ring] at hb
        calc ∑ k ∈ Finset.range K, ((Finset.univ.filter fun v : Fin (d i) ↦
                ε / 16 ≤ ρ (φ (σ i (g k) v)) (g k • φ v)).card : ℝ)
            ≤ ∑ _k ∈ Finset.range K, (16 * δ / ε) ^ 2 * (d i : ℝ) := Finset.sum_le_sum hterm
          _ = (K : ℝ) * (16 * δ / ε) ^ 2 * (d i : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      let c_list := C.equivFin
      have hNC_pos : 0 < NC := by omega
      let T : Finset (Finset (Fin (d i)) × (Fin (d i) → Fin NC)) :=
        Finset.univ.filter fun p ↦ p.1.card ≤ m ∧ ∀ v ∉ p.1, p.2 v = ⟨0, hNC_pos⟩
      let enc (φ : Fin (d i) → X) :
          (Fin (d i) → X) × (Finset (Fin (d i)) × (Fin (d i) → Fin NC)) :=
        if hφ : φ ∈ E then
          let sφ := (hS_cov φ (hY_sub (hEY hφ))).choose
          (sφ, (badB φ, fun v ↦
            if hv : v ∈ badB φ then
              let c := (hC_cov (φ v)).choose
              ⟨(c_list ⟨c, (hC_cov (φ v)).choose_spec.1⟩).val,
                lt_of_lt_of_le (c_list ⟨c, _⟩).isLt (le_max_right _ _)⟩
            else ⟨0, hNC_pos⟩))
        else (φ, (∅, fun _ ↦ ⟨0, hNC_pos⟩))
      have henc_mem : ∀ φ ∈ E, enc φ ∈ S ×ˢ T := fun φ hφ ↦ by
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · dsimp [enc]
          rw [dite_eq_left hφ]
          exact (hS_cov φ (hY_sub (hEY hφ))).choose_spec.1
        · dsimp [enc]
          rw [dite_eq_left hφ]
          exact hbadB_le φ hφ
        · intro v hv
          dsimp [enc] at hv ⊢
          rw [dite_eq_left hφ] at hv ⊢
          dsimp only at hv ⊢
          exact dite_eq_right hv
      have henc_inj : ∀ φ₁ ∈ E, ∀ φ₂ ∈ E, enc φ₁ = enc φ₂ → φ₁ = φ₂ := by
        intro φ₁ hφ₁ φ₂ hφ₂ heq
        by_contra hne
        have hsep_lt : ε < prodDistInfty ρ φ₁ φ₂ := hE_sep hφ₁ hφ₂ hne
        rw [prodDistInfty_def, dite_eq_left hdi_pos, Finset.lt_sup'_iff] at hsep_lt
        obtain ⟨v, _, hv_gt⟩ := hsep_lt
        have heq1 := heq
        dsimp [enc] at heq1
        rw [dite_eq_left hφ₁, dite_eq_left hφ₂] at heq1
        have hs_eq : (hS_cov φ₁ (hY_sub (hEY hφ₁))).choose =
            (hS_cov φ₂ (hY_sub (hEY hφ₂))).choose := congrArg Prod.fst heq1
        have hB_eq : badB φ₁ = badB φ₂ := congrArg (Prod.fst ∘ Prod.snd) heq1
        have hc_eq : ((fun v : Fin (d i) ↦
            if hv : v ∈ badB φ₁ then
              let c := (hC_cov (φ₁ v)).choose
              ⟨(c_list ⟨c, (hC_cov (φ₁ v)).choose_spec.1⟩).val,
                lt_of_lt_of_le (c_list ⟨c, _⟩).isLt (le_max_right _ _)⟩
            else ⟨0, hNC_pos⟩) : Fin (d i) → Fin NC) =
            (fun v : Fin (d i) ↦
              if hv : v ∈ badB φ₂ then
                let c := (hC_cov (φ₂ v)).choose
                ⟨(c_list ⟨c, (hC_cov (φ₂ v)).choose_spec.1⟩).val,
                  lt_of_lt_of_le (c_list ⟨c, _⟩).isLt (le_max_right _ _)⟩
              else ⟨0, hNC_pos⟩) := congrArg (Prod.snd ∘ Prod.snd) heq1
        by_cases hvB : v ∈ badB φ₁
        · have hvB2 : v ∈ badB φ₂ := hB_eq ▸ hvB
          have hcv := congrFun hc_eq v
          rw [dite_eq_left hvB, dite_eq_left hvB2] at hcv
          have hval : (c_list ⟨(hC_cov (φ₁ v)).choose, (hC_cov (φ₁ v)).choose_spec.1⟩).val =
              (c_list ⟨(hC_cov (φ₂ v)).choose, (hC_cov (φ₂ v)).choose_spec.1⟩).val :=
            congrArg (Fin.val (n := NC)) hcv
          have hfin_eq : c_list ⟨(hC_cov (φ₁ v)).choose, (hC_cov (φ₁ v)).choose_spec.1⟩ =
              c_list ⟨(hC_cov (φ₂ v)).choose, (hC_cov (φ₂ v)).choose_spec.1⟩ := Fin.ext hval
          have hc_sub := c_list.injective hfin_eq
          have hc_same : (hC_cov (φ₁ v)).choose = (hC_cov (φ₂ v)).choose :=
            congrArg Subtype.val hc_sub
          have hd1 : ρ (φ₁ v) (hC_cov (φ₁ v)).choose < ε / 4 := (hC_cov (φ₁ v)).choose_spec.2
          have hd2 : ρ (φ₂ v) (hC_cov (φ₁ v)).choose < ε / 4 :=
            hc_same ▸ (hC_cov (φ₂ v)).choose_spec.2
          have hd2' : ρ (hC_cov (φ₁ v)).choose (φ₂ v) < ε / 4 := by
            rw [hρ_compat.dist_comm]; exact hd2
          linarith [hρ_compat.dist_triangle (φ₁ v) (hC_cov (φ₁ v)).choose (φ₂ v)]
        · have hvB2 : v ∉ badB φ₂ := hB_eq ▸ hvB
          have hs1 : prodDistInfty ρ' φ₁ (hS_cov φ₁ (hY_sub (hEY hφ₁))).choose ≤ ε / 8 :=
            (hS_cov φ₁ (hY_sub (hEY hφ₁))).choose_spec.2
          have hs2 : prodDistInfty ρ' φ₂ (hS_cov φ₁ (hY_sub (hEY hφ₁))).choose ≤ ε / 8 :=
            hs_eq ▸ (hS_cov φ₂ (hY_sub (hEY hφ₂))).choose_spec.2
          have hterm_lt : ∀ k ∈ Finset.range K, ρ' (g k • φ₁ v) (g k • φ₂ v) < 3 * ε / 8 := by
            intro k hk
            have hk1 : ρ (φ₁ (σ i (g k) v)) (g k • φ₁ v) < ε / 16 := by
              by_contra hge
              push Not at hge
              exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hge⟩)
            have hk2 : ρ (φ₂ (σ i (g k) v)) (g k • φ₂ v) < ε / 16 := by
              by_contra hge
              push Not at hge
              exact hvB2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hge⟩)
            have hk1' : ρ' (g k • φ₁ v) (φ₁ (σ i (g k) v)) < ε / 16 := by
              rw [hρ'.dist_comm]; exact (hρ'_le_ρ _ _).trans_lt hk1
            have hk2' : ρ' (φ₂ (σ i (g k) v)) (g k • φ₂ v) < ε / 16 :=
              (hρ'_le_ρ _ _).trans_lt hk2
            have hu1 : ρ' (φ₁ (σ i (g k) v))
                ((hS_cov φ₁ (hY_sub (hEY hφ₁))).choose (σ i (g k) v)) ≤ ε / 8 :=
              (le_prodDistInfty ρ' _ _ _).trans hs1
            have hu2 : ρ' ((hS_cov φ₁ (hY_sub (hEY hφ₁))).choose (σ i (g k) v))
                (φ₂ (σ i (g k) v)) ≤ ε / 8 := by
              rw [hρ'.dist_comm]; exact (le_prodDistInfty ρ' _ _ _).trans hs2
            have t1 := hρ'.dist_triangle (g k • φ₁ v) (φ₁ (σ i (g k) v))
              ((hS_cov φ₁ (hY_sub (hEY hφ₁))).choose (σ i (g k) v))
            have t2 := hρ'.dist_triangle (g k • φ₁ v)
              ((hS_cov φ₁ (hY_sub (hEY hφ₁))).choose (σ i (g k) v)) (φ₂ (σ i (g k) v))
            have t3 := hρ'.dist_triangle (g k • φ₁ v) (φ₂ (σ i (g k) v)) (g k • φ₂ v)
            linarith
          have hsplit := (hsumm (φ₁ v) (φ₂ v)).sum_add_tsum_nat_add K
          have hhead : ∑ k ∈ Finset.range K, fTerm k (φ₁ v, φ₂ v) < 3 * ε / 4 := by
            have hle_sum : ∑ k ∈ Finset.range K, fTerm k (φ₁ v, φ₂ v) ≤
                ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * (3 * ε / 8) :=
              Finset.sum_le_sum fun k hk ↦
                mul_le_mul_of_nonneg_left (hterm_lt k hk).le (by positivity)
            have hgeom_sum : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k < 2 := by
              have hpart : ∀ n : ℕ,
                  ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
                intro n
                induction n with
                | zero => norm_num
                | succ n ih => rw [Finset.sum_range_succ, ih]; ring
              have hpartK := hpart K
              have hp : 0 < 2 * (1 / 2 : ℝ) ^ K := by positivity
              linarith
            rw [← Finset.sum_mul] at hle_sum
            nlinarith
          have htail : ∑' m : ℕ, fTerm (m + K) (φ₁ v, φ₂ v) ≤
              ∑' m : ℕ, (1 / 2 : ℝ) ^ (K + m) * M := by
            have hsumm1 : Summable fun m : ℕ ↦ fTerm (m + K) (φ₁ v, φ₂ v) :=
              (hsumm (φ₁ v) (φ₂ v)).comp_injective (add_left_injective K)
            have hsumm2 : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (K + m) * M := by
              rw [show (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (K + m) * M) =
                  fun m ↦ ((1 / 2 : ℝ) ^ K * M) * (1 / 2 : ℝ) ^ m from
                funext fun m ↦ by rw [pow_add]; ring]
              exact summable_geometric_two.mul_left _
            refine hsumm1.tsum_le_tsum (fun m ↦ ?_) hsumm2
            rw [add_comm m K]
            exact mul_le_mul_of_nonneg_left (hM_le _ _) (by positivity)
          have htot : ρ (φ₁ v) (φ₂ v) < ε := by
            change ∑' k : ℕ, fTerm k (φ₁ v, φ₂ v) < ε
            rw [← hsplit]
            linarith
          linarith
      have hcard_E : E.card ≤ S.card * (2 ^ (d i) * NC ^ m) := by
        have h1 : E.card ≤ (S ×ˢ T).card :=
          Finset.card_le_card_of_injOn enc henc_mem henc_inj
        have h2 : T.card ≤ 2 ^ (d i) * NC ^ m := card_supported_finset_fun_le hNC1
        rw [Finset.card_product] at h1
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      have hlog_E : Real.log (E.card : ℝ) / (d i : ℝ) ≤
          Real.log (S.card : ℝ) / (d i : ℝ) + (Real.log 2 + 1) := by
        have hE_r : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE_pos
        have hS_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_pos
        have hcard_r : (E.card : ℝ) ≤ (S.card : ℝ) * ((2 : ℝ) ^ (d i) * (NC : ℝ) ^ m) := by
          exact_mod_cast hcard_E
        have hprod_pos : 0 < (S.card : ℝ) * ((2 : ℝ) ^ (d i) * (NC : ℝ) ^ m) := by positivity
        have hlog1 : Real.log (E.card : ℝ) ≤
            Real.log ((S.card : ℝ) * ((2 : ℝ) ^ (d i) * (NC : ℝ) ^ m)) :=
          Real.log_le_log (by positivity) hcard_r
        have hlog2 : Real.log ((S.card : ℝ) * ((2 : ℝ) ^ (d i) * (NC : ℝ) ^ m)) =
            Real.log (S.card : ℝ) + ((d i : ℝ) * Real.log 2 + (m : ℝ) * Real.log (NC : ℝ)) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow]
        have hm_le : (m : ℝ) * Real.log (NC : ℝ) ≤ (d i : ℝ) := by
          have hm_r : (m : ℝ) ≤ (K : ℝ) * (16 * δ / ε) ^ 2 * (d i : ℝ) :=
            Nat.floor_le (by positivity)
          calc (m : ℝ) * Real.log (NC : ℝ)
              ≤ ((K : ℝ) * (16 * δ / ε) ^ 2 * (d i : ℝ)) * Real.log (NC : ℝ) :=
                mul_le_mul_of_nonneg_right hm_r hlogNC.le
            _ = ((K : ℝ) * (16 * δ / ε) ^ 2 * Real.log (NC : ℝ)) * (d i : ℝ) := by ring
            _ ≤ 1 * (d i : ℝ) := mul_le_mul_of_nonneg_right hα_bound hdi_r.le
            _ = (d i : ℝ) := one_mul _
        have hdiv : (Real.log (S.card : ℝ) +
            ((d i : ℝ) * Real.log 2 + (m : ℝ) * Real.log (NC : ℝ))) / (d i : ℝ) ≤
            Real.log (S.card : ℝ) / (d i : ℝ) + (Real.log 2 + 1) := by
          rw [add_div, add_div, mul_div_cancel_left₀ _ hdi_r.ne']
          have h3 : (m : ℝ) * Real.log (NC : ℝ) / (d i : ℝ) ≤ 1 :=
            (div_le_one hdi_r).mpr hm_le
          linarith
        exact (div_le_div_of_nonneg_right (hlog1.trans_eq hlog2) hdi_r.le).trans hdiv
      have hE_eq : ennLogNat (sepCardWith (prodDistInfty ρ) ε Y) =
          ((ENNReal.ofReal (Real.log (E.card : ℝ)) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
        rw [← hE_card, ennLogNat_natCast hE_pos]
      rw [hE_eq, hsep_S, divENNWithBot_coe, divENNWithBot_coe, withBot_coe_add,
        WithBot.coe_le_coe]
      rw [← ENNReal.ofReal_natCast (d i),
        ← ENNReal.ofReal_div_of_pos hdi_r,
        ← ENNReal.ofReal_div_of_pos hdi_r,
        ← ENNReal.ofReal_add (div_nonneg (Real.log_nonneg (by exact_mod_cast hS_pos)) hdi_r.le)
          (by positivity)]
      exact ENNReal.ofReal_le_ofReal hlog_E
  exact withBot_liminf_div_absLog_le_of_mul_add (by norm_num : (0 : ℝ) < 1 / 8)
    ENNReal.ofReal_ne_top (hscale.mono fun ε hε ↦ by simpa [div_eq_mul_inv, mul_comm] using hε)

/-- **Dynamical-generation optimization theorem** (`[Li13, Lem 4.4 / Prop 4.5]`):
for any continuous action of a countable group `G` on a compact topological space `X` and any
sequential sofic approximation `(d, σ)`, minimizing `Dynamics.soficLowerMetricMeanDimWith` over
compatible metrics gives the same value as minimizing over all dynamically generating continuous
pseudometrics on `X`. -/
theorem soficMetricMeanDim_eq_iInf_isDynamicallyGenerating
    (G X : Type*) [Group G] [Countable G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (hσ : Group.IsSoficApproxSeq d σ) :
    soficMetricMeanDim G X d σ =
      ⨅ (ρ' : {ρ' : X → X → ℝ //
        TopologicalSpace.IsContinuousPseudometricFn ρ' ∧ IsDynamicallyGenerating G ρ'}),
        soficLowerMetricMeanDimWith G d σ ρ'.val := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ρ' ↦ ?_
    rcases isEmpty_or_nonempty X with hempty | hne
    · have hρ0 : TopologicalSpace.IsCompatibleMetric (fun _ _ : X ↦ (0 : ℝ)) :=
        { nonneg := fun _ _ ↦ le_rfl
          dist_self := fun _ ↦ rfl
          dist_comm := fun _ _ ↦ rfl
          dist_triangle := fun _ _ _ ↦ by simp
          eq_of_dist_eq_zero := fun {x} _ ↦ isEmptyElim x
          isOpen_iff := fun s ↦
            ⟨fun _ x ↦ isEmptyElim x, fun _ ↦ by
              rw [Set.eq_empty_of_isEmpty s]; exact isOpen_empty⟩ }
      have h1 : soficMetricMeanDim G X d σ ≤
          soficLowerMetricMeanDimWith G d σ (fun _ _ : X ↦ (0 : ℝ)) := by
        rw [soficMetricMeanDim_def]
        exact iInf_le (fun ρ : {ρ : X → X → ℝ // TopologicalSpace.IsCompatibleMetric ρ} ↦
          soficLowerMetricMeanDimWith G d σ ρ.val) ⟨fun _ _ ↦ 0, hρ0⟩
      rw [soficLowerMetricMeanDimWith_of_isEmpty G hσ.pos σ ρ'.val]
      rw [soficLowerMetricMeanDimWith_of_isEmpty G hσ.pos σ (fun _ _ : X ↦ (0 : ℝ))] at h1
      exact h1
    · obtain ⟨ρ, hρ_compat, hle⟩ :=
        soficLowerMetricMeanDimWith_le_of_dynGen G hσ ρ'.property.1 ρ'.property.2
      have h1 : soficMetricMeanDim G X d σ ≤ soficLowerMetricMeanDimWith G d σ ρ := by
        rw [soficMetricMeanDim_def]
        exact iInf_le (fun ρ₀ : {ρ₀ : X → X → ℝ // TopologicalSpace.IsCompatibleMetric ρ₀} ↦
          soficLowerMetricMeanDimWith G d σ ρ₀.val) ⟨ρ, hρ_compat⟩
      exact h1.trans hle
  · refine le_iInf fun ρ ↦ ?_
    exact iInf_le (fun ρ' : {ρ' : X → X → ℝ //
        TopologicalSpace.IsContinuousPseudometricFn ρ' ∧ IsDynamicallyGenerating G ρ'} ↦
      soficLowerMetricMeanDimWith G d σ ρ'.val)
      ⟨ρ.val, TopologicalSpace.IsContinuousPseudometricFn.of_isCompatibleMetric ρ.property,
        IsDynamicallyGenerating.of_isCompatibleMetric G ρ.property⟩

end DynGenOptimization

end Dynamics

