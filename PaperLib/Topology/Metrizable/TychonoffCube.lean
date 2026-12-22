module

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Topology.Separation.CompletelyRegular

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Separation.Semiregular

/-!
# Cardinal Logarithms, Tychonoff Cubes, and the Hewitt--Marczewski--Pondiczery Theorem

This module develops the cardinal logarithm $\log \kappa = \inf\{\mu \mid \kappa \le 2^\mu\}$
(`Cardinal.log`), the fundamental cardinal bounds relating cardinality, topological weight
(`TopologicalSpace.topologicalWeight`), and topological density
(`TopologicalSpace.topologicalDensity`) across $T_0$, $T_2$, and regular spaces, topological weight
bounds for subspaces, Tychonoff cubes $I \to [0, 1]$, and Cantor cubes $I \to \mathrm{Bool}$,
Tychonoff's universal embedding theorem for $T_{3\frac{1}{2}}$ spaces into $I \to [0, 1]$, the
Hewitt--Marczewski--Pondiczery theorem characterizing separability of arbitrary products up to
$|I| \le \mathfrak{c}$, and domain-authentic positive and sharpness counterexamples.

## Main declarations

- `Cardinal.log`, `Cardinal.log_def`, `Cardinal.bddBelow_log_set`, `Cardinal.nonempty_log_set`,
  `Cardinal.le_two_power_log`, `Cardinal.log_le_iff`, `Cardinal.lt_log_iff`,
  `Cardinal.gc_log_two_power`, `Cardinal.log_mono`, `Cardinal.log_zero`, `Cardinal.log_one`,
  `Cardinal.log_aleph0`, `Cardinal.aleph0_le_log_iff`, `Cardinal.log_two_power_le`,
  `Cardinal.log_le_continuum_of_le_two_power_continuum`: cardinal logarithm and its Galois
  connection with $2^\mu$.
- `TopologicalSpace.cardinalMk_le_two_power_topologicalWeight`,
  `TopologicalSpace.cardinalMk_le_two_power_two_power_topologicalDensity`,
  `TopologicalSpace.cardinalMk_le_two_power_continuum_of_separableSpace`,
  `TopologicalSpace.topologicalWeight_le_two_power_topologicalDensity`,
  `TopologicalSpace.topologicalWeight_le_continuum_of_separableSpace`: fundamental cardinal
  inequalities $\#X \le 2^{w(X)}$ ($T_0$), $\#X \le 2^{2^{d(X)}}$ ($T_2$), and $w(X) \le 2^{d(X)}$
  (regular), together with separable corollaries and `Cardinal.log` forms.
- `TopologicalSpace.topologicalWeight_subtype_le`,
  `TopologicalSpace.topologicalWeight_pi_unitInterval_le`,
  `TopologicalSpace.topologicalWeight_pi_unitInterval_le_of_infinite`,
  `TopologicalSpace.topologicalWeight_pi_bool_le`,
  `TopologicalSpace.topologicalWeight_pi_bool_le_of_infinite`: subspace monotonicity and weight
  bounds for Tychonoff cubes $I \to [0, 1]$ and Cantor cubes $I \to \mathrm{Bool}$.
- `TopologicalSpace.exists_isEmbedding_pi_unitInterval`,
  `TopologicalSpace.exists_isEmbedding_pi_unitInterval_of_le`,
  `TopologicalSpace.exists_isClosedEmbedding_pi_unitInterval`,
  `TopologicalSpace.exists_isClosedEmbedding_pi_unitInterval_of_le`: Tychonoff's embedding theorem
  for $T_{3\frac{1}{2}}$ spaces (and closed embeddings for compact $T_{3\frac{1}{2}}$ spaces) into
  $I \to [0, 1]$.
- `TopologicalSpace.separableSpace_pi_of_cardinalMk_le_continuum`,
  `TopologicalSpace.separableSpace_pi_unitInterval_of_le_continuum`,
  `TopologicalSpace.separableSpace_pi_bool_of_le_continuum`,
  `TopologicalSpace.cardinalMk_le_continuum_of_separableSpace_pi`,
  `TopologicalSpace.cardinalMk_le_continuum_of_separableSpace_pi_unitInterval`,
  `TopologicalSpace.cardinalMk_le_continuum_of_separableSpace_pi_bool`: the
  Hewitt--Marczewski--Pondiczery product separability theorem and its converse for nontrivial
  Hausdorff factors.
- `TopologicalSpace.separableSpace_fun_nat_bool_unitInterval`,
  `TopologicalSpace.not_separableSpace_set_fun_nat_bool_bool`,
  `TopologicalSpace.exists_isEmbedding_real_fun_nat_unitInterval`,
  `TopologicalSpace.not_exists_isEmbedding_cocountableSetNat_pi_unitInterval`,
  `TopologicalSpace.not_cardinalMk_le_two_power_topologicalWeight_indiscrete_fin_three`,
  `TopologicalSpace.not_cardinalMk_le_two_power_two_power_topologicalDensity_cofinite`,
  `TopologicalSpace.not_topologicalWeight_le_continuum_cofinite_set_fun_nat_bool`: positive and
  sharpness counterexamples.

## References

* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Cardinal

section CardinalLog

universe u v

/-- The cardinal logarithm $\log \kappa = \inf\{\mu \mid \kappa \le 2^\mu\}$. -/
noncomputable def log (κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | κ ≤ (2 : Cardinal.{u}) ^ μ}

/-- Definitional unfolding of `Cardinal.log`. -/
lemma log_def (κ : Cardinal.{u}) :
    log κ = sInf {μ : Cardinal.{u} | κ ≤ (2 : Cardinal.{u}) ^ μ} :=
  rfl

/-- For every cardinal $\kappa$, the defining set $\{\mu \mid \kappa \le 2^\mu\}$ of
`Cardinal.log` is bounded below. -/
theorem bddBelow_log_set (κ : Cardinal.{u}) :
    BddBelow {μ : Cardinal.{u} | κ ≤ (2 : Cardinal.{u}) ^ μ} :=
  OrderBot.bddBelow _

/-- For every cardinal $\kappa$, the defining set $\{\mu \mid \kappa \le 2^\mu\}$ of
`Cardinal.log` is nonempty, witnessed by $\kappa$ via Cantor's theorem. -/
theorem nonempty_log_set (κ : Cardinal.{u}) :
    {μ : Cardinal.{u} | κ ≤ (2 : Cardinal.{u}) ^ μ}.Nonempty :=
  ⟨κ, (Cardinal.cantor κ).le⟩

/-- For every cardinal $\kappa$, $\kappa \le 2^{\log \kappa}$. -/
theorem le_two_power_log (κ : Cardinal.{u}) : κ ≤ (2 : Cardinal.{u}) ^ log κ :=
  csInf_mem (nonempty_log_set κ)

/-- Galois characterization of `Cardinal.log`: $\log \kappa \le \mu$ if and only if
$\kappa \le 2^\mu$. -/
@[simp, grind =]
theorem log_le_iff {κ μ : Cardinal.{u}} : log κ ≤ μ ↔ κ ≤ (2 : Cardinal.{u}) ^ μ :=
  ⟨fun h ↦ (le_two_power_log κ).trans
    (Cardinal.power_le_power_left (by norm_num) h),
    fun h ↦ csInf_le (bddBelow_log_set κ) h⟩

/-- Strict inequality characterization of `Cardinal.log`: $\mu < \log \kappa$ if and only if
$2^\mu < \kappa$. -/
theorem lt_log_iff {κ μ : Cardinal.{u}} : μ < log κ ↔ (2 : Cardinal.{u}) ^ μ < κ := by
  rw [← not_le, log_le_iff, not_le]

/-- `Cardinal.log` and $μ \mapsto 2^\mu$ form a Galois connection on `Cardinal.{u}`. -/
theorem gc_log_two_power :
    GaloisConnection (log : Cardinal.{u} → Cardinal.{u})
      (fun μ : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ μ) :=
  fun _ _ ↦ log_le_iff

/-- Monotonicity of `Cardinal.log`. -/
theorem log_mono : Monotone (log : Cardinal.{u} → Cardinal.{u}) :=
  gc_log_two_power.monotone_l

/-- For every cardinal $\kappa$, $\log \kappa \le \kappa$. -/
theorem log_le_self (κ : Cardinal.{u}) : log κ ≤ κ :=
  log_le_iff.mpr (Cardinal.cantor κ).le

/-- The cardinal logarithm of $0$ is $0$. -/
@[simp]
theorem log_zero : log (0 : Cardinal.{u}) = 0 :=
  le_antisymm (log_le_iff.mpr zero_le) zero_le

/-- The cardinal logarithm of $1$ is $0$. -/
@[simp]
theorem log_one : log (1 : Cardinal.{u}) = 0 :=
  le_antisymm (log_le_iff.mpr (by simp)) zero_le

/-- The cardinal logarithm of $\aleph_0$ is $\aleph_0$. -/
@[simp]
theorem log_aleph0 : log (ℵ₀ : Cardinal.{u}) = ℵ₀ := by
  refine le_antisymm (log_le_iff.mpr (Cardinal.cantor ℵ₀).le) ?_
  by_contra! hlt
  have hpow : (2 : Cardinal.{u}) ^ log (ℵ₀ : Cardinal.{u}) < ℵ₀ :=
    Cardinal.power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) hlt
  exact not_lt_of_ge (le_two_power_log (ℵ₀ : Cardinal.{u})) hpow

/-- A cardinal $\kappa$ satisfies $\aleph_0 \le \log \kappa$ if and only if
$\aleph_0 \le \kappa$. -/
theorem aleph0_le_log_iff {κ : Cardinal.{u}} : ℵ₀ ≤ log κ ↔ ℵ₀ ≤ κ :=
  ⟨fun h ↦ h.trans (log_le_self κ), fun h ↦ log_aleph0.symm.trans_le (log_mono h)⟩

/-- A cardinal $\kappa$ satisfies $\log \kappa \le \aleph_0$ if and only if
$\kappa \le \mathfrak{c}$. -/
theorem log_le_aleph0_iff {κ : Cardinal.{u}} : log κ ≤ ℵ₀ ↔ κ ≤ (𝔠 : Cardinal.{u}) := by
  rw [log_le_iff, two_power_aleph0]

/-- For every cardinal $\mu$, $\log (2^\mu) \le \mu$. -/
theorem log_two_power_le (μ : Cardinal.{u}) : log ((2 : Cardinal.{u}) ^ μ) ≤ μ :=
  log_le_iff.mpr le_rfl

/-- If $\kappa \le 2^{\mathfrak{c}}$, then $\log \kappa \le \mathfrak{c}$. -/
theorem log_le_continuum_of_le_two_power_continuum {κ : Cardinal.{u}}
    (h : κ ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u})) : log κ ≤ (𝔠 : Cardinal.{u}) :=
  log_le_iff.mpr h

/-- Universe lifting commutes with `Cardinal.log`. -/
theorem lift_log (κ : Cardinal.{u}) : lift.{v} (log κ) = log (lift.{v} κ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨μ, hμ⟩ := mem_range_lift_of_le (log_le_self (lift.{v} κ))
    rw [← hμ, lift_le, log_le_iff]
    rw [← lift_le.{v}, lift_two_power, hμ]
    exact le_two_power_log (lift.{v} κ)
  · rw [log_le_iff, ← lift_two_power, lift_le]
    exact le_two_power_log κ

end CardinalLog

end Cardinal


namespace TopologicalSpace

section DensityAndWeightBounds

open Cardinal Set Topology

universe u

private lemma topologicalDensity_le_aleph0_of_separable (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] : topologicalDensity X ≤ Cardinal.aleph0 := by
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense X
  exact (topologicalDensity_le_card_of_dense hDdense).trans
    (Cardinal.le_aleph0_iff_set_countable.mpr hDcnt)

/-- For any $T_0$ topological space $X$, $\#X \le 2^{w(X)}$. -/
theorem cardinalMk_le_two_power_topologicalWeight (X : Type u) [TopologicalSpace X] [T0Space X] :
    #X ≤ (2 : Cardinal.{u}) ^ topologicalWeight X := by
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let φ : X → Set ↥ℬ := fun x ↦ {B : ↥ℬ | x ∈ B.val}
  have hφinj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    have hnot : ¬ Inseparable x y := fun h ↦ hne (T0Space.t0 h)
    rw [inseparable_iff_forall_isOpen] at hnot
    push Not at hnot
    rcases hnot with ⟨U, hUopen, hxyU⟩
    rcases hxyU with ⟨hxU, hyU⟩ | ⟨hxU, hyU⟩
    · obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬbasis.exists_subset_of_mem_open hxU hUopen
      have hmem : (⟨B, hBℬ⟩ : ↥ℬ) ∈ φ y := hxy ▸ hxB
      exact hyU (hBU hmem)
    · obtain ⟨B, hBℬ, hyB, hBU⟩ := hℬbasis.exists_subset_of_mem_open hyU hUopen
      have hmem : (⟨B, hBℬ⟩ : ↥ℬ) ∈ φ x := hxy.symm ▸ hyB
      exact hxU (hBU hmem)
  calc
    #X ≤ #(Set ↥ℬ) := Cardinal.mk_le_of_injective hφinj
    _ = (2 : Cardinal.{u}) ^ #↥ℬ := Cardinal.mk_set
    _ = (2 : Cardinal.{u}) ^ topologicalWeight X := by rw [hℬcard]

/-- For any $T_0$ topological space $X$, $\log(\#X) \le w(X)$. -/
theorem log_cardinalMk_le_topologicalWeight (X : Type u) [TopologicalSpace X] [T0Space X] :
    Cardinal.log #X ≤ topologicalWeight X :=
  Cardinal.log_le_iff.mpr (cardinalMk_le_two_power_topologicalWeight X)

/-- For any Hausdorff ($T_2$) topological space $X$, $\#X \le 2^{2^{d(X)}}$. -/
theorem cardinalMk_le_two_power_two_power_topologicalDensity (X : Type u) [TopologicalSpace X]
    [T2Space X] :
    #X ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ topologicalDensity X) := by
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  let φ : X → Set (Set ↥D) := fun x ↦ {A : Set ↥D | x ∈ closure ((Subtype.val : ↥D → X) '' A)}
  have hφinj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hUopen, hVopen, hxU, hyV, hdisj⟩ := t2_separation hne
    let A : Set ↥D := (Subtype.val : ↥D → X) ⁻¹' U
    have hAx : A ∈ φ x := by
      change x ∈ closure ((Subtype.val : ↥D → X) '' A)
      rw [mem_closure_iff]
      intro W hWopen hxW
      obtain ⟨z, ⟨hzU, hzW⟩, hzD⟩ :=
        hDdense.inter_open_nonempty (U ∩ W) (hUopen.inter hWopen) ⟨x, hxU, hxW⟩
      exact ⟨z, hzW, ⟨z, hzD⟩, hzU, rfl⟩
    have hAy : A ∈ φ y := hxy ▸ hAx
    obtain ⟨z, hzV, ⟨d, hdD⟩, hdU, rfl⟩ := mem_closure_iff.mp hAy V hVopen hyV
    exact Set.disjoint_left.mp hdisj hdU hzV
  calc
    #X ≤ #(Set (Set ↥D)) := Cardinal.mk_le_of_injective hφinj
    _ = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #↥D) := by simp [Cardinal.mk_set]
    _ = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ topologicalDensity X) := by rw [hDcard]

/-- For any Hausdorff ($T_2$) topological space $X$, $\log(\log(\#X)) \le d(X)$. -/
theorem log_log_cardinalMk_le_topologicalDensity (X : Type u) [TopologicalSpace X] [T2Space X] :
    Cardinal.log (Cardinal.log #X) ≤ topologicalDensity X :=
  Cardinal.log_le_iff.mpr <| Cardinal.log_le_iff.mpr <|
    cardinalMk_le_two_power_two_power_topologicalDensity X

/-- Every separable Hausdorff ($T_2$) topological space $X$ satisfies $\#X \le 2^{\mathfrak{c}}$. -/
theorem cardinalMk_le_two_power_continuum_of_separableSpace (X : Type u) [TopologicalSpace X]
    [T2Space X] [SeparableSpace X] :
    #X ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by
  have hd : topologicalDensity X ≤ Cardinal.aleph0 := topologicalDensity_le_aleph0_of_separable X
  calc
    #X ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ topologicalDensity X) :=
      cardinalMk_le_two_power_two_power_topologicalDensity X
    _ ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ Cardinal.aleph0.{u}) :=
      Cardinal.power_le_power_left (by norm_num) (Cardinal.power_le_power_left (by norm_num) hd)
    _ = (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}) := by rw [Cardinal.two_power_aleph0]

/-- Every separable Hausdorff ($T_2$) topological space $X$ satisfies
$\log(\#X) \le \mathfrak{c}$. -/
theorem log_cardinalMk_le_continuum_of_separableSpace (X : Type u) [TopologicalSpace X]
    [T2Space X] [SeparableSpace X] :
    Cardinal.log #X ≤ (𝔠 : Cardinal.{u}) :=
  Cardinal.log_le_continuum_of_le_two_power_continuum
    (cardinalMk_le_two_power_continuum_of_separableSpace X)

private lemma closure_inter_eq_closure_of_isOpen_of_dense {X : Type*} [TopologicalSpace X]
    {V D : Set X} (hV : IsOpen V) (hD : Dense D) :
    closure (V ∩ D) = closure V := by
  refine Set.Subset.antisymm (closure_mono Set.inter_subset_left) ?_
  refine closure_minimal (fun x hxV ↦ mem_closure_iff.mpr fun W hWopen hxW ↦ ?_) isClosed_closure
  obtain ⟨z, ⟨hzV, hzW⟩, hzD⟩ := hD.inter_open_nonempty (V ∩ W) (hV.inter hWopen) ⟨x, hxV, hxW⟩
  exact ⟨z, hzW, hzV, hzD⟩

/-- For any regular topological space $X$, $w(X) \le 2^{d(X)}$. -/
theorem topologicalWeight_le_two_power_topologicalDensity (X : Type u) [TopologicalSpace X]
    [RegularSpace X] :
    topologicalWeight X ≤ (2 : Cardinal.{u}) ^ topologicalDensity X := by
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  let ℬ : Set (Set X) := {V : Set X | IsRegularOpen V}
  have hsemi : IsSemiregularSpace X := isSemiregularSpace_of_regularSpace X
  have hℬbasis : IsTopologicalBasis ℬ :=
    isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen.mp hsemi
  let φ : ↥ℬ → Set ↥D := fun V ↦ (Subtype.val : ↥D → X) ⁻¹' V.val
  have hφinj : Function.Injective φ := by
    intro V₁ V₂ hVeq
    have himg : V₁.val ∩ D = V₂.val ∩ D := by
      have h1 : (Subtype.val : ↥D → X) '' φ V₁ = D ∩ V₁.val := Subtype.image_preimage_coe D V₁.val
      have h2 : (Subtype.val : ↥D → X) '' φ V₂ = D ∩ V₂.val := Subtype.image_preimage_coe D V₂.val
      have h12 : D ∩ V₁.val = D ∩ V₂.val :=
        h1.symm.trans ((congrArg (Set.image Subtype.val) hVeq).trans h2)
      rw [Set.inter_comm V₁.val D, Set.inter_comm V₂.val D, h12]
    have hreg₁ : IsRegularOpen V₁.val := V₁.property
    have hreg₂ : IsRegularOpen V₂.val := V₂.property
    apply Subtype.ext
    calc
      V₁.val = interior (closure V₁.val) := hreg₁.interior_closure.symm
      _ = interior (closure (V₁.val ∩ D)) := by
        rw [closure_inter_eq_closure_of_isOpen_of_dense hreg₁.isOpen hDdense]
      _ = interior (closure (V₂.val ∩ D)) := by rw [himg]
      _ = interior (closure V₂.val) := by
        rw [closure_inter_eq_closure_of_isOpen_of_dense hreg₂.isOpen hDdense]
      _ = V₂.val := hreg₂.interior_closure
  calc
    topologicalWeight X ≤ #↥ℬ := topologicalWeight_le_card_of_isTopologicalBasis hℬbasis
    _ ≤ #(Set ↥D) := Cardinal.mk_le_of_injective hφinj
    _ = (2 : Cardinal.{u}) ^ #↥D := Cardinal.mk_set
    _ = (2 : Cardinal.{u}) ^ topologicalDensity X := by rw [hDcard]

/-- For any regular topological space $X$, $\log(w(X)) \le d(X)$. -/
theorem log_topologicalWeight_le_topologicalDensity (X : Type u) [TopologicalSpace X]
    [RegularSpace X] :
    Cardinal.log (topologicalWeight X) ≤ topologicalDensity X :=
  Cardinal.log_le_iff.mpr (topologicalWeight_le_two_power_topologicalDensity X)

/-- Every regular separable topological space $X$ satisfies $w(X) \le \mathfrak{c}$. -/
theorem topologicalWeight_le_continuum_of_separableSpace (X : Type u) [TopologicalSpace X]
    [RegularSpace X] [SeparableSpace X] :
    topologicalWeight X ≤ (𝔠 : Cardinal.{u}) := by
  have hd : topologicalDensity X ≤ Cardinal.aleph0 := topologicalDensity_le_aleph0_of_separable X
  calc
    topologicalWeight X ≤ (2 : Cardinal.{u}) ^ topologicalDensity X :=
      topologicalWeight_le_two_power_topologicalDensity X
    _ ≤ (2 : Cardinal.{u}) ^ Cardinal.aleph0.{u} :=
      Cardinal.power_le_power_left (by norm_num) hd
    _ = (𝔠 : Cardinal.{u}) := Cardinal.two_power_aleph0

end DensityAndWeightBounds


section TychonoffCubesAndEmbedding

open Cardinal Set Topology

universe u v

/-- Subspace monotonicity of `TopologicalSpace.topologicalWeight`: for any subset $S \subseteq X$,
$w(S) \le w(X)$. -/
theorem topologicalWeight_subtype_le {X : Type u} [TopologicalSpace X] (S : Set X) :
    topologicalWeight S ≤ topologicalWeight X :=
  topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal

/-- The topological weight of the Tychonoff cube $I \to [0, 1]$ is at most $\max(\aleph_0, \#I)$. -/
theorem topologicalWeight_pi_unitInterval_le (I : Type u) :
    topologicalWeight (I → unitInterval) ≤ max Cardinal.aleph0 #I := by
  have hemb : IsEmbedding (fun (f : I → unitInterval) (i : I) ↦ (f i : ℝ)) :=
    IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal
  exact (topologicalWeight_le_of_isEmbedding hemb).trans (topologicalWeight_pi_real_le_max_aleph0 I)

/-- For any infinite index type $I$, the topological weight of the Tychonoff cube $I \to [0, 1]$ is
at most $\#I$. -/
theorem topologicalWeight_pi_unitInterval_le_of_infinite (I : Type u) [Infinite I] :
    topologicalWeight (I → unitInterval) ≤ #I :=
  (topologicalWeight_pi_unitInterval_le I).trans_eq (max_eq_right (Cardinal.aleph0_le_mk I))

private def boolToUnitInterval (b : Bool) : unitInterval :=
  if b then ⟨1, unitInterval.one_mem⟩ else ⟨0, unitInterval.zero_mem⟩

private lemma isEmbedding_boolToUnitInterval : IsEmbedding boolToUnitInterval := by
  have hinj : Function.Injective boolToUnitInterval := by
    intro b₁ b₂ h
    have hval := congrArg Subtype.val h
    cases b₁ <;> cases b₂ <;> simp [boolToUnitInterval] at hval ⊢
  exact (continuous_of_discreteTopology.isClosedEmbedding hinj).isEmbedding

/-- The topological weight of the Cantor cube $I \to \mathrm{Bool}$ is at most
$\max(\aleph_0, \#I)$. -/
theorem topologicalWeight_pi_bool_le (I : Type u) :
    topologicalWeight (I → Bool) ≤ max Cardinal.aleph0 #I := by
  have hemb : IsEmbedding (fun (f : I → Bool) (i : I) ↦ boolToUnitInterval (f i)) :=
    IsEmbedding.piMap fun _ ↦ isEmbedding_boolToUnitInterval
  exact (topologicalWeight_le_of_isEmbedding hemb).trans (topologicalWeight_pi_unitInterval_le I)

/-- For any infinite index type $I$, the topological weight of the Cantor cube $I \to \mathrm{Bool}$
is at most $\#I$. -/
theorem topologicalWeight_pi_bool_le_of_infinite (I : Type u) [Infinite I] :
    topologicalWeight (I → Bool) ≤ #I :=
  (topologicalWeight_pi_bool_le I).trans_eq (max_eq_right (Cardinal.aleph0_le_mk I))

/-- **Tychonoff's Embedding Theorem** (universe-polymorphic): every Tychonoff ($T_{3\frac{1}{2}}$)
space $X : \mathrm{Type}\ u$ embeds topologically into the Tychonoff cube $I \to [0, 1]$ whenever
$I : \mathrm{Type}\ v$ is infinite and $\max(\aleph_0, w(X)) \le \#I$. -/
theorem exists_isEmbedding_pi_unitInterval (X : Type u) [TopologicalSpace X] [T35Space X]
    (I : Type v) (hI_inf : Cardinal.aleph0 ≤ Cardinal.lift.{u, v} #I)
    (hI_wt : Cardinal.lift.{v, u} (topologicalWeight X) ≤ Cardinal.lift.{u, v} #I) :
    ∃ f : X → (I → unitInterval), Topology.IsEmbedding f := by
  classical
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let P : Set (↥ℬ × ↥ℬ) :=
    {p | ∃ f : X → unitInterval, Continuous f ∧ (∀ y ∈ p.1.val, f y ≠ 1) ∧ EqOn f 1 p.2.valᶜ}
  choose F hF_cont hF_ne hF_one using fun p : ↥P ↦ p.property
  let Φ : X → (↥P → unitInterval) := fun x p ↦ F p x
  have hΦ_cont : Continuous Φ := continuous_pi fun p ↦ hF_cont p
  have hΦ_ind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm (hΦ_cont.tendsto x).le_comap ?_
    rw [(nhds_basis_opens x).ge_iff]
    rintro W ⟨hxW, hWopen⟩
    obtain ⟨V, hVℬ, hxV, hVW⟩ := hℬbasis.exists_subset_of_mem_open hxW hWopen
    obtain ⟨g, hg_cont, hgx, hg_one⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x V (hℬbasis.isOpen hVℬ) hxV
    have hne1 : g x ≠ (1 : unitInterval) := by
      rw [hgx]
      exact zero_ne_one
    have hpre_open : IsOpen (g ⁻¹' ({(1 : unitInterval)}ᶜ)) :=
      isOpen_compl_singleton.preimage hg_cont
    obtain ⟨U, hUℬ, hxU, hUsub⟩ := hℬbasis.exists_subset_of_mem_open hne1 hpre_open
    have hp_mem : (⟨U, hUℬ⟩, ⟨V, hVℬ⟩) ∈ P :=
      ⟨g, hg_cont, fun y hy ↦ hUsub hy, hg_one⟩
    let p : ↥P := ⟨(⟨U, hUℬ⟩, ⟨V, hVℬ⟩), hp_mem⟩
    let O : Set (↥P → unitInterval) := (fun h : ↥P → unitInterval ↦ h p) ⁻¹' ({(1 : unitInterval)}ᶜ)
    have hO_nhds : O ∈ 𝓝 (Φ x) :=
      (isOpen_compl_singleton.preimage (continuous_apply p)).mem_nhds (hF_ne p x hxU)
    refine ⟨O, hO_nhds, fun z hz ↦ hVW ?_⟩
    by_contra hzV
    exact hz (hF_one p hzV)
  have hΦ_emb : IsEmbedding Φ :=
    ⟨hΦ_ind, fun x y hxy ↦ T0Space.t0 <| by
      rw [inseparable_iff_forall_isOpen]
      intro U hUopen
      obtain ⟨O, -, rfl⟩ := hΦ_ind.isOpen_iff.mp hUopen
      simp [hxy]⟩
  have hP_le : #↥P ≤ topologicalWeight X * topologicalWeight X := by
    calc
      #↥P ≤ #(↥ℬ × ↥ℬ) := Cardinal.mk_set_le P
      _ = #↥ℬ * #↥ℬ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = topologicalWeight X * topologicalWeight X := by rw [hℬcard]
  have hP_lift : Cardinal.lift.{v, u} #↥P ≤ Cardinal.lift.{u, v} #I := by
    calc
      Cardinal.lift.{v, u} #↥P ≤
          Cardinal.lift.{v, u} (topologicalWeight X * topologicalWeight X) :=
        Cardinal.lift_le.mpr hP_le
      _ = Cardinal.lift.{v, u} (topologicalWeight X) *
          Cardinal.lift.{v, u} (topologicalWeight X) := Cardinal.lift_mul _ _
      _ ≤ Cardinal.lift.{u, v} #I * Cardinal.lift.{u, v} #I := mul_le_mul' hI_wt hI_wt
      _ = Cardinal.lift.{u, v} #I := Cardinal.mul_eq_self hI_inf
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hP_lift
  let Ψ : X → (I → unitInterval) := fun x i ↦
    if h : ∃ p : ↥P, ι p = i then F h.choose x else ⟨0, unitInterval.zero_mem⟩
  have hΨ_cont : Continuous Ψ := continuous_pi fun i ↦ by
    by_cases h : ∃ p : ↥P, ι p = i
    · simpa only [Ψ, h, ↓reduceDIte] using hF_cont h.choose
    · simpa only [Ψ, h, ↓reduceDIte] using continuous_const
  let proj : (I → unitInterval) → (↥P → unitInterval) := fun f p ↦ f (ι p)
  have hproj_cont : Continuous proj := continuous_pi fun p ↦ continuous_apply (ι p)
  have hcomp : proj ∘ Ψ = Φ := by
    ext x p
    have hex : ∃ q : ↥P, ι q = ι p := ⟨p, rfl⟩
    simp only [Function.comp_apply, proj, Ψ, hex, ↓reduceDIte]
    rw [ι.injective hex.choose_spec]
  exact ⟨Ψ, IsEmbedding.of_comp hΨ_cont hproj_cont (by rwa [hcomp])⟩

/-- **Tychonoff's Embedding Theorem** (same-universe specialization): every Tychonoff
($T_{3\frac{1}{2}}$) space $X : \mathrm{Type}\ u$ embeds topologically into the Tychonoff cube
$I \to [0, 1]$ for any infinite index type $I : \mathrm{Type}\ u$ with $w(X) \le \#I$. -/
theorem exists_isEmbedding_pi_unitInterval_of_le (X I : Type u) [TopologicalSpace X] [T35Space X]
    (hI_inf : Cardinal.aleph0 ≤ #I) (hI_wt : topologicalWeight X ≤ #I) :
    ∃ f : X → (I → unitInterval), Topology.IsEmbedding f :=
  exists_isEmbedding_pi_unitInterval X I (by simpa using hI_inf) (by simpa using hI_wt)

/-- **Tychonoff's Closed Embedding Theorem** (universe-polymorphic): every compact Tychonoff
($T_{3\frac{1}{2}}$) space $X : \mathrm{Type}\ u$ embeds as a closed subspace into the Tychonoff
cube $I \to [0, 1]$ whenever $I : \mathrm{Type}\ v$ is infinite and $\max(\aleph_0, w(X)) \le \#I$.
-/
theorem exists_isClosedEmbedding_pi_unitInterval (X : Type u) [TopologicalSpace X] [T35Space X]
    [CompactSpace X] (I : Type v) (hI_inf : Cardinal.aleph0 ≤ Cardinal.lift.{u, v} #I)
    (hI_wt : Cardinal.lift.{v, u} (topologicalWeight X) ≤ Cardinal.lift.{u, v} #I) :
    ∃ f : X → (I → unitInterval), Topology.IsClosedEmbedding f := by
  obtain ⟨f, hf⟩ := exists_isEmbedding_pi_unitInterval X I hI_inf hI_wt
  exact ⟨f, hf.continuous.isClosedEmbedding hf.injective⟩

/-- **Tychonoff's Closed Embedding Theorem** (same-universe specialization): every compact
Tychonoff ($T_{3\frac{1}{2}}$) space $X : \mathrm{Type}\ u$ embeds as a closed subspace into the
Tychonoff cube $I \to [0, 1]$ for any infinite index type $I : \mathrm{Type}\ u$ with
$w(X) \le \#I$. -/
theorem exists_isClosedEmbedding_pi_unitInterval_of_le (X I : Type u) [TopologicalSpace X]
    [T35Space X] [CompactSpace X] (hI_inf : Cardinal.aleph0 ≤ #I)
    (hI_wt : topologicalWeight X ≤ #I) :
    ∃ f : X → (I → unitInterval), Topology.IsClosedEmbedding f :=
  exists_isClosedEmbedding_pi_unitInterval X I (by simpa using hI_inf) (by simpa using hI_wt)

end TychonoffCubesAndEmbedding


section HewittMarczewskiPondiczery

open Cardinal Set Topology

universe u v

private lemma exists_fin_prefix_injOn {I : Type u} (ι : I ↪ (ℕ → Bool)) (F : Finset I) :
    ∃ m : ℕ, Set.InjOn (fun (i : I) (k : Fin m) ↦ ι i k.val) (F : Set I) := by
  classical
  let sep : I → I → ℕ := fun i j ↦
    if h : i ≠ j then Nat.find (Function.ne_iff.mp (ι.injective.ne h)) else 0
  let m : ℕ := (F ×ˢ F).sup (fun p ↦ sep p.1 p.2) + 1
  refine ⟨m, fun i hi j hj heq ↦ ?_⟩
  by_contra hne
  have hmem : (i, j) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hi, hj⟩
  have hlt : sep i j < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun p : I × I ↦ sep p.1 p.2) hmem)
  have hspec : ι i (sep i j) ≠ ι j (sep i j) := by
    simpa [sep, hne] using Nat.find_spec (Function.ne_iff.mp (ι.injective.ne hne))
  exact hspec (congrFun heq ⟨sep i j, hlt⟩)

/-- **Hewitt–Marczewski–Pondiczery Theorem**: any product $\prod_{i : I} Y_i$ of separable
topological spaces indexed by a set $I$ of cardinality $\#I \le \mathfrak{c}$ is separable. -/
theorem separableSpace_pi_of_cardinalMk_le_continuum {I : Type u} {Y : I → Type v}
    [∀ i, TopologicalSpace (Y i)] [∀ i, SeparableSpace (Y i)] (hI : #I ≤ (𝔠 : Cardinal.{u})) :
    SeparableSpace (∀ i : I, Y i) := by
  classical
  by_cases hne : ∀ i : I, Nonempty (Y i)
  · have hd_ex : ∀ i : I, ∃ d : ℕ → Y i, DenseRange d := fun i ↦
      @exists_dense_seq (Y i) _ _ (hne i)
    choose d hd using hd_ex
    have hcard_cantor : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
    have hI_lift : Cardinal.lift.{0, u} #I ≤ Cardinal.lift.{u, 0} #(ℕ → Bool) := by
      rw [Cardinal.lift_id', hcard_cantor, Cardinal.lift_continuum]
      exact hI
    obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hI_lift
    let Code := Σ m : ℕ, ((Fin m → Bool) → ℕ)
    let Φ : Code → ∀ i : I, Y i := fun ⟨m, g⟩ i ↦ d i (g (fun k : Fin m ↦ ι i k.val))
    have hΦ_dense : DenseRange Φ := by
      rw [DenseRange, dense_iff_inter_open]
      intro W hWopen ⟨f₀, hf₀W⟩
      obtain ⟨F, U, hU, hsub⟩ := isOpen_pi_iff.mp hWopen f₀ hf₀W
      obtain ⟨m, hm_inj⟩ := exists_fin_prefix_injOn ι F
      have hn_ex : ∀ i : I, ∃ n : ℕ, i ∈ F → d i n ∈ U i := fun i ↦ by
        by_cases hi : i ∈ F
        · obtain ⟨n, hn⟩ := (hd i).exists_mem_open (hU i hi).1 ⟨f₀ i, (hU i hi).2⟩
          exact ⟨n, fun _ ↦ hn⟩
        · exact ⟨0, fun h ↦ absurd h hi⟩
      choose n hn using hn_ex
      let π : I → (Fin m → Bool) := fun i k ↦ ι i k.val
      let g : (Fin m → Bool) → ℕ := fun v ↦
        if h : ∃ i ∈ F, π i = v then n h.choose else 0
      refine ⟨Φ ⟨m, g⟩, hsub fun i hiF ↦ ?_, mem_range_self (⟨m, g⟩ : Code)⟩
      have hiF' : i ∈ F := Finset.mem_coe.mp hiF
      have hex : ∃ j ∈ F, π j = π i := ⟨i, hiF', rfl⟩
      have hjeq : hex.choose = i := hm_inj hex.choose_spec.1 hiF' hex.choose_spec.2
      change d i (g (π i)) ∈ U i
      simp only [g, hex, ↓reduceDIte, hjeq]
      exact hn i hiF'
    exact SeparableSpace.of_denseRange Φ hΦ_dense
  · push Not at hne
    rcases hne with ⟨i₀, hi₀⟩
    have h_empty : IsEmpty (∀ i : I, Y i) := ⟨fun f ↦ hi₀.false (f i₀)⟩
    exact ⟨⟨∅, countable_empty, fun f ↦ h_empty.elim f⟩⟩

/-- Any Tychonoff cube $I \to [0, 1]$ with $\#I \le \mathfrak{c}$ is separable. -/
theorem separableSpace_pi_unitInterval_of_le_continuum {I : Type u}
    (hI : #I ≤ (𝔠 : Cardinal.{u})) : SeparableSpace (I → unitInterval) :=
  separableSpace_pi_of_cardinalMk_le_continuum hI

/-- Any Cantor cube $I \to \mathrm{Bool}$ with $\#I \le \mathfrak{c}$ is separable. -/
theorem separableSpace_pi_bool_of_le_continuum {I : Type u}
    (hI : #I ≤ (𝔠 : Cardinal.{u})) : SeparableSpace (I → Bool) :=
  separableSpace_pi_of_cardinalMk_le_continuum hI

/-- Converse of the Hewitt–Marczewski–Pondiczery theorem: if $Y$ is a nontrivial Hausdorff
($T_2$) space and the product $I \to Y$ is separable, then $\#I \le \mathfrak{c}$. -/
theorem cardinalMk_le_continuum_of_separableSpace_pi {I : Type u} {Y : Type v}
    [TopologicalSpace Y] [T2Space Y] [Nontrivial Y] (hsep : SeparableSpace (I → Y)) :
    #I ≤ (𝔠 : Cardinal.{u}) := by
  classical
  have : SeparableSpace (I → Y) := hsep
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense (I → Y)
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  obtain ⟨U, V, hUopen, hVopen, hy₀U, hy₁V, hdisj⟩ := t2_separation hyne
  let φ : I → Set ↥D := fun i ↦ {d : ↥D | d.val i ∈ U}
  have hφinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    let f₀ : I → Y := fun k ↦ if k = i then y₀ else y₁
    let W : Set (I → Y) :=
      (fun f : I → Y ↦ f i) ⁻¹' U ∩ (fun f : I → Y ↦ f j) ⁻¹' V
    have hWopen : IsOpen W :=
      (hUopen.preimage (continuous_apply i)).inter (hVopen.preimage (continuous_apply j))
    have hf₀W : f₀ ∈ W := ⟨by simp [f₀, hy₀U], by simp [f₀, Ne.symm hne, hy₁V]⟩
    obtain ⟨d, ⟨hdU, hdV⟩, hdD⟩ := hDdense.inter_open_nonempty W hWopen ⟨f₀, hf₀W⟩
    have hmem_i : (⟨d, hdD⟩ : ↥D) ∈ φ i := hdU
    have hmem_j : (⟨d, hdD⟩ : ↥D) ∈ φ j := hij ▸ hmem_i
    exact Set.disjoint_left.mp hdisj hmem_j hdV
  have hD_le : #↥D ≤ (Cardinal.aleph0 : Cardinal.{max u v}) :=
    Cardinal.le_aleph0_iff_set_countable.mpr hDcnt
  have hlift : Cardinal.lift.{max u v, u} #I ≤ Cardinal.lift.{u, max u v} #(Set ↥D) :=
    Cardinal.lift_mk_le'.mpr ⟨⟨φ, hφinj⟩⟩
  rw [Cardinal.mk_set, Cardinal.lift_two_power] at hlift
  have hle : Cardinal.lift.{max u v, u} #I ≤ Cardinal.lift.{max u v, u} (𝔠 : Cardinal.{u}) := by
    calc
      Cardinal.lift.{max u v, u} #I ≤ (2 : Cardinal.{max u v}) ^ Cardinal.lift.{u, max u v} #↥D :=
        hlift
      _ ≤ (2 : Cardinal.{max u v}) ^ Cardinal.aleph0.{max u v} :=
        Cardinal.power_le_power_left (by norm_num) (Cardinal.lift_le_aleph0.mpr hD_le)
      _ = (𝔠 : Cardinal.{max u v}) := Cardinal.two_power_aleph0
      _ = Cardinal.lift.{max u v, u} (𝔠 : Cardinal.{u}) := Cardinal.lift_continuum.symm
  exact Cardinal.lift_le.mp hle

/-- Converse of Pondiczery for Tychonoff cubes: if $I \to [0, 1]$ is separable, then
$\#I \le \mathfrak{c}$. -/
theorem cardinalMk_le_continuum_of_separableSpace_pi_unitInterval {I : Type u}
    (hsep : SeparableSpace (I → unitInterval)) : #I ≤ (𝔠 : Cardinal.{u}) :=
  cardinalMk_le_continuum_of_separableSpace_pi hsep

/-- Converse of Pondiczery for Cantor cubes: if $I \to \mathrm{Bool}$ is separable, then
$\#I \le \mathfrak{c}$. -/
theorem cardinalMk_le_continuum_of_separableSpace_pi_bool {I : Type u}
    (hsep : SeparableSpace (I → Bool)) : #I ≤ (𝔠 : Cardinal.{u}) :=
  cardinalMk_le_continuum_of_separableSpace_pi hsep

/-- A Tychonoff cube $I \to [0, 1]$ is separable if and only if $\#I \le \mathfrak{c}$. -/
theorem separableSpace_pi_unitInterval_iff {I : Type u} :
    SeparableSpace (I → unitInterval) ↔ #I ≤ (𝔠 : Cardinal.{u}) :=
  ⟨cardinalMk_le_continuum_of_separableSpace_pi_unitInterval,
    separableSpace_pi_unitInterval_of_le_continuum⟩

/-- A Cantor cube $I \to \mathrm{Bool}$ is separable if and only if $\#I \le \mathfrak{c}$. -/
theorem separableSpace_pi_bool_iff {I : Type u} :
    SeparableSpace (I → Bool) ↔ #I ≤ (𝔠 : Cardinal.{u}) :=
  ⟨cardinalMk_le_continuum_of_separableSpace_pi_bool,
    separableSpace_pi_bool_of_le_continuum⟩

end HewittMarczewskiPondiczery


section Witnesses

open Cardinal Set Topology

private lemma mk_nat_bool : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
  rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]

/-- Positive witness for the Hewitt–Marczewski–Pondiczery theorem: the uncountable Tychonoff cube
$(\mathbb{N} \to \mathrm{Bool}) \to [0, 1]$ is separable. -/
theorem separableSpace_fun_nat_bool_unitInterval :
    SeparableSpace ((ℕ → Bool) → unitInterval) :=
  separableSpace_pi_unitInterval_of_le_continuum mk_nat_bool.le

/-- Positive witness for the Hewitt–Marczewski–Pondiczery theorem: the uncountable Cantor cube
$(\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$ is separable. -/
theorem separableSpace_fun_nat_bool_bool : SeparableSpace ((ℕ → Bool) → Bool) :=
  separableSpace_pi_bool_of_le_continuum mk_nat_bool.le

/-- Sharpness witness for `#I ≤ 𝔠` in the Hewitt–Marczewski–Pondiczery theorem: the Cantor cube
$\mathcal{P}(\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$ is not separable. -/
theorem not_separableSpace_set_fun_nat_bool_bool :
    ¬ SeparableSpace (Set (ℕ → Bool) → Bool) := by
  intro hsep
  have hle : #(Set (ℕ → Bool)) ≤ (𝔠 : Cardinal.{0}) :=
    cardinalMk_le_continuum_of_separableSpace_pi_bool hsep
  rw [Cardinal.mk_set, mk_nat_bool] at hle
  exact not_le_of_gt (Cardinal.cantor (𝔠 : Cardinal.{0})) hle

/-- Sharpness witness for `#I ≤ 𝔠` in the Hewitt–Marczewski–Pondiczery theorem: the Tychonoff
cube $\mathcal{P}(\mathbb{N} \to \mathrm{Bool}) \to [0, 1]$ is not separable. -/
theorem not_separableSpace_set_fun_nat_bool_unitInterval :
    ¬ SeparableSpace (Set (ℕ → Bool) → unitInterval) := by
  intro hsep
  have hle : #(Set (ℕ → Bool)) ≤ (𝔠 : Cardinal.{0}) :=
    cardinalMk_le_continuum_of_separableSpace_pi_unitInterval hsep
  rw [Cardinal.mk_set, mk_nat_bool] at hle
  exact not_le_of_gt (Cardinal.cantor (𝔠 : Cardinal.{0})) hle

/-- Positive witness for Tychonoff's embedding theorem: $\mathbb{R}$ embeds topologically into the
countable-index Tychonoff cube $\mathbb{N} \to [0, 1]$. -/
theorem exists_isEmbedding_real_fun_nat_unitInterval :
    ∃ f : ℝ → (ℕ → unitInterval), Topology.IsEmbedding f := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis ℝ
  have hw : topologicalWeight ℝ ≤ #ℕ :=
    (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      ((Cardinal.le_aleph0_iff_set_countable.mpr hBcnt).trans (by simp))
  exact exists_isEmbedding_pi_unitInterval_of_le ℝ ℕ (by simp) hw

/-- Positive witness for Tychonoff's closed embedding theorem: the compact space $[0, 1]$ embeds
as a closed subspace into $\mathbb{N} \to [0, 1]$. -/
theorem exists_isClosedEmbedding_unitInterval_fun_nat_unitInterval :
    ∃ f : unitInterval → (ℕ → unitInterval), Topology.IsClosedEmbedding f := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis unitInterval
  have hw : topologicalWeight unitInterval ≤ #ℕ :=
    (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      ((Cardinal.le_aleph0_iff_set_countable.mpr hBcnt).trans (by simp))
  exact exists_isClosedEmbedding_pi_unitInterval_of_le unitInterval ℕ (by simp) hw

/-- Sharpness witness for `[T35Space X]` in Tychonoff's embedding theorem: the nontrivial $T_1$
cocountable space `TopologicalSpace.CocountableSetNat` admits no topological embedding into any
Tychonoff cube $I \to [0, 1]$. -/
theorem not_exists_isEmbedding_cocountableSetNat_pi_unitInterval (I : Type*) :
    ¬ ∃ f : CocountableSetNat → (I → unitInterval), Topology.IsEmbedding f := by
  rintro ⟨f, hf⟩
  have hT2 : T2Space CocountableSetNat := hf.t2Space
  let x₀ : CocountableSetNat := ⟨∅⟩
  let x₁ : CocountableSetNat := ⟨Set.univ⟩
  have hne : x₀ ≠ x₁ := fun h ↦ Set.empty_ne_univ (congrArg CocountableSetNat.val h)
  obtain ⟨U, V, hUo, hVo, hx₀U, hx₁V, hdisj⟩ := @t2_separation _ _ hT2 x₀ x₁ hne
  exact not_disjoint_of_isOpen_nonempty_cocountableSetNat hUo ⟨x₀, hx₀U⟩ hVo ⟨x₁, hx₁V⟩ hdisj

/-- Sharpness witness for `[T0Space X]` in `#X ≤ 2 ^ w(X)`: on `Fin 3` with the indiscrete
topology `⊤`, $2^{w(X)} < \#X$. -/
theorem not_cardinalMk_le_two_power_topologicalWeight_indiscrete_fin_three :
    (2 : Cardinal.{0}) ^ topologicalWeight (WithTopology (Fin 3) ⊤) <
      #(WithTopology (Fin 3) ⊤) := by
  let X := WithTopology (Fin 3) ⊤
  have hbasis : IsTopologicalBasis ({(Set.univ : Set X)} : Set (Set X)) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (by simp) fun x U hxU hUo ↦ ?_
    rw [WithTopology.isOpen_iff, isOpen_top_iff] at hUo
    rcases hUo with hemp | huniv
    · have hx_emp : WithTopology.ofTopology x ∈ (∅ : Set (Fin 3)) := by
        rw [← hemp]
        exact hxU
      exact False.elim hx_emp
    · refine ⟨Set.univ, Set.mem_singleton _, Set.mem_univ x, fun y _ ↦ ?_⟩
      have hy' : WithTopology.ofTopology y ∈ Set.univ := Set.mem_univ _
      rw [← huniv] at hy'
      exact hy'
  have hw : topologicalWeight X ≤ 1 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans (by simp)
  have hpow : (2 : Cardinal.{0}) ^ topologicalWeight X ≤ 2 := by
    calc
      (2 : Cardinal.{0}) ^ topologicalWeight X ≤ (2 : Cardinal.{0}) ^ (1 : Cardinal.{0}) :=
        Cardinal.power_le_power_left (by norm_num) hw
      _ = 2 := by simp
  have hcard : #(WithTopology (Fin 3) ⊤) = 3 := by
    rw [Cardinal.mk_congr (WithTopology.equiv (Fin 3) ⊤)]
    simp
  exact hpow.trans_lt (hcard ▸ by norm_num)

private lemma separableSpace_cofiniteTopology_of_infinite (α : Type*) [Infinite α] :
    SeparableSpace (CofiniteTopology α) := by
  let e : ℕ → CofiniteTopology α := fun n ↦ CofiniteTopology.of (Infinite.natEmbedding α n)
  have hinj : Function.Injective e :=
    CofiniteTopology.of.injective.comp (Infinite.natEmbedding α).injective
  refine ⟨⟨Set.range e, Set.countable_range e, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hUc : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hUo hUne
  have hinf : (Set.range e).Infinite := Set.infinite_range_of_injective hinj
  by_contra! hdisj
  have hsub : Set.range e ⊆ Uᶜ := Set.subset_compl_iff_disjoint_left.mpr
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm (Set.range e) U ▸ hdisj))
  exact hinf (hUc.subset hsub)

/-- Sharpness witness for `[T2Space X]` in `#X ≤ 2 ^ (2 ^ d(X))`: the separable $T_1$ space
`CofiniteTopology (Set (Set (ℕ → Bool)))` satisfies $2^{2^{d(X)}} < \#X$. -/
theorem not_cardinalMk_le_two_power_two_power_topologicalDensity_cofinite :
    (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^
      topologicalDensity (CofiniteTopology (Set (Set (ℕ → Bool))))) <
        #(CofiniteTopology (Set (Set (ℕ → Bool)))) := by
  let α := Set (Set (ℕ → Bool))
  have : SeparableSpace (CofiniteTopology α) := separableSpace_cofiniteTopology_of_infinite α
  have hd : topologicalDensity (CofiniteTopology α) ≤ Cardinal.aleph0 :=
    topologicalDensity_le_aleph0_of_separable (CofiniteTopology α)
  have hpow :
      (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ topologicalDensity (CofiniteTopology α)) ≤
        (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) := by
    rw [← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left (by norm_num)
      (Cardinal.power_le_power_left (by norm_num) hd)
  have hcard : #(CofiniteTopology α) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ 𝔠) := by
    rw [Cardinal.mk_congr CofiniteTopology.of.symm]
    simp [α, Cardinal.mk_set]
  exact hpow.trans_lt (hcard ▸ Cardinal.cantor ((2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0})))

/-- Sharpness witness for `[RegularSpace X]` in `w(X) ≤ 𝔠` for separable spaces:
`CofiniteTopology (Set (ℕ → Bool))` is $T_1$ and separable, yet has topological weight strictly
larger than $\mathfrak{c}$. -/
theorem not_topologicalWeight_le_continuum_cofinite_set_fun_nat_bool :
    SeparableSpace (CofiniteTopology (Set (ℕ → Bool))) ∧
      (𝔠 : Cardinal.{0}) < topologicalWeight (CofiniteTopology (Set (ℕ → Bool))) := by
  classical
  let α := Set (ℕ → Bool)
  let X := CofiniteTopology α
  have hsep : SeparableSpace X := separableSpace_cofiniteTopology_of_infinite α
  have hT1 : T1Space X :=
    ⟨fun x ↦ CofiniteTopology.isClosed_iff.mpr (Or.inr (Set.finite_singleton x))⟩
  have hcardX : #X = (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_congr CofiniteTopology.of.symm]
    simp [α, Cardinal.mk_set]
  refine ⟨hsep, ?_⟩
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  have hex : ∀ x : X, ∃ B : ↥ℬ, B.val.Nonempty ∧ x ∉ B.val := fun x ↦ by
    obtain ⟨y, hy⟩ := exists_ne x
    have hopen : IsOpen ({x}ᶜ : Set X) := (@isClosed_singleton _ _ hT1 x).isOpen_compl
    obtain ⟨B, hBℬ, hyB, hBsub⟩ := hℬbasis.exists_subset_of_mem_open hy hopen
    exact ⟨⟨B, hBℬ⟩, ⟨y, hyB⟩, fun hxB ↦ hBsub hxB rfl⟩
  choose f hfne hfnot using hex
  have hpre_le : ∀ B : ↥ℬ, #(f ⁻¹' {B}) ≤ Cardinal.aleph0 := fun B ↦ by
    by_cases he : ∃ x : X, f x = B
    · rcases he with ⟨x₀, rfl⟩
      have hsub : f ⁻¹' {f x₀} ⊆ ((f x₀).val)ᶜ := fun x hx ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        exact hx ▸ hfnot x
      have hfin : (((f x₀).val)ᶜ).Finite :=
        CofiniteTopology.isOpen_iff.mp (hℬbasis.isOpen (f x₀).property) (hfne x₀)
      exact Cardinal.le_aleph0_iff_set_countable.mpr (hfin.subset hsub).countable
    · have hemp : f ⁻¹' {B} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ he ⟨x, hx⟩
      simp [hemp]
  have hX_le : #X ≤ #↥ℬ * Cardinal.aleph0 := Cardinal.mk_le_mk_mul_of_mk_preimage_le f hpre_le
  have h_le_max : (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) ≤ max #↥ℬ Cardinal.aleph0 := by
    calc
      (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) = #X := hcardX.symm
      _ ≤ #↥ℬ * Cardinal.aleph0 := hX_le
      _ ≤ max (max #↥ℬ Cardinal.aleph0) Cardinal.aleph0 := Cardinal.mul_le_max _ _
      _ = max #↥ℬ Cardinal.aleph0 := max_eq_left (le_max_right _ _)
  have hlt : Cardinal.aleph0 < (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) :=
    Cardinal.aleph0_lt_continuum.trans (Cardinal.cantor (𝔠 : Cardinal.{0}))
  have h_le_B : (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) ≤ #↥ℬ := by
    rcases le_max_iff.mp h_le_max with h | h
    · exact h
    · exact absurd h (not_le_of_gt hlt)
  rw [hℬcard] at h_le_B
  exact (Cardinal.cantor (𝔠 : Cardinal.{0})).trans_le h_le_B

end Witnesses

end TopologicalSpace
