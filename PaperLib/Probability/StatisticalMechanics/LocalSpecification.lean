module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# General-Spin DLR Local Specifications, Quasilocality, and Dobrushin Matrices

Single-site modifications, finite-subset splicing, uniform locality, single-site oscillations,
Dobrushin–Lanford–Ruelle (DLR) Gibbs compatibility for single-site and finite-volume Markov kernel
families, normalized total-variation distance, and Dobrushin interdependence matrices and
quasilocality over arbitrary product spaces $\Omega = \prod_{i \in I} \Xi_i$.

## Main declarations (`ProbabilityTheory.*`)

- `updateCoord`, `spliceConfig`, `IsUniformlyLocalOn`, `IsUniformlyLocal`, `siteOscOn`, `siteOsc`:
  configuration updates, splicing, uniform locality, and single-site oscillation $\delta_j(g; A)$.
- `abs_spliceConfig_sub_le_sum_siteOsc`, `abs_sub_le_tsum_of_isUniformlyLocal`: telescoping splice
  and global oscillation bounds.
- `IsBoundaryOnlySiteKernel`, `siteCondExp`, `IsBoundaryOnlyVolKernel`, `inducedSiteKernel`,
  `IsSiteDLRCompatible`, `IsVolDLRCompatible`, `isSiteDLRCompatible_iff_forall_measurableSet`,
  `isSiteDLRCompatible_iff_forall_measurableSet_real`: boundary-only kernels and DLR compatibility.
- `probTvDist`, `probTvDist_eq_iSup_abs_measureReal_sub`, `dobrushinEntryOn`, `dobrushinEntry`,
  `abs_integral_sub_integral_le_two_mul_probTvDist`, `SatisfiesDobrushinOn`, `SatisfiesDobrushin`,
  `IsTVQuasilocalOn`, `IsTVQuasilocal`: normalized TV distance, Dobrushin matrix, and quasilocality.

## References

* Manuel M. Müller, Henry W. J. Reeve, Timothy I. Cannings, Richard J. Samworth, *Isotonic
  subgroup selection*, arXiv:2305.04852 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Configuration updates, splicing, uniform locality, and single-site oscillation -/

section ConfigOps
variable {I : Type*} {Ξ : I → Type*}

/-- Single-site modification $\xi^{i \leftarrow x}$ setting coordinate $i$ of $\xi$ to $x$. -/
noncomputable def updateCoord (ξ : ∀ k, Ξ k) (i : I) (x : Ξ i) : ∀ k, Ξ k := by
  classical exact Function.update ξ i x

/-- Definitional unfolding of `updateCoord` via `Function.update`. -/
theorem updateCoord_def (ξ : ∀ k, Ξ k) (i : I) (x : Ξ i) :
    updateCoord ξ i x = @Function.update I Ξ (Classical.decEq I) ξ i x := rfl

/-- Evaluating `updateCoord ξ i x` at the updated coordinate $i$ returns $x$. -/
@[simp, grind =] theorem updateCoord_same (ξ : ∀ k, Ξ k) (i : I) (x : Ξ i) :
    updateCoord ξ i x i = x := by classical simp [updateCoord_def]

/-- Updating coordinate $i$ of $\xi$ leaves every coordinate $j \neq i$ unchanged. -/
@[grind =] theorem updateCoord_of_ne {ξ : ∀ k, Ξ k} {i j : I} {x : Ξ i} (h : j ≠ i) :
    updateCoord ξ i x j = ξ j := by classical exact Function.update_of_ne h x ξ

/-- Updating the same coordinate $i$ twice overwrites the first update. -/
@[simp, grind =] theorem updateCoord_idem (ξ : ∀ k, Ξ k) (i : I) (x y : Ξ i) :
    updateCoord (updateCoord ξ i x) i y = updateCoord ξ i y := by classical simp [updateCoord_def]

/-- Updating coordinate $i$ of $\xi$ to its existing value $\xi_i$ leaves $\xi$ unchanged. -/
@[simp, grind =] theorem updateCoord_self (ξ : ∀ k, Ξ k) (i : I) :
    updateCoord ξ i (ξ i) = ξ := by classical simp [updateCoord_def]

/-- Updates at distinct coordinates $i \neq j$ commute. -/
theorem updateCoord_comm {ξ : ∀ k, Ξ k} {i j : I} (h : i ≠ j) (x : Ξ i) (y : Ξ j) :
    updateCoord (updateCoord ξ i x) j y = updateCoord (updateCoord ξ j y) i x := by
  classical exact Function.update_comm h x y ξ

/-- If $\eta$ and $\zeta$ agree outside $\{j\}$, then $\eta = \zeta^{j \leftarrow \eta_j}$. -/
theorem eq_updateCoord_of_eq_outside {η ζ : ∀ k, Ξ k} {j : I} (h : ∀ k, k ≠ j → η k = ζ k) :
    η = updateCoord ζ j (η j) := by
  ext k; rcases eq_or_ne k j with rfl | hk <;> [simp; rw [updateCoord_of_ne hk, h k hk]]

/-- Finite-subset splicing $\mathrm{sp}_\Gamma(\xi', \xi)$, equal to $\xi'$ on $\Gamma$ and $\xi$
outside $\Gamma$. -/
noncomputable def spliceConfig (Γ : Finset I) (ξ' ξ : ∀ k, Ξ k) : ∀ k, Ξ k :=
  fun k ↦ @ite _ (k ∈ Γ) (Classical.propDecidable (k ∈ Γ)) (ξ' k) (ξ k)

/-- Definitional unfolding of `spliceConfig`. -/
theorem spliceConfig_def (Γ : Finset I) (ξ' ξ : ∀ k, Ξ k) :
    spliceConfig Γ ξ' ξ =
      fun k ↦ @ite _ (k ∈ Γ) (Classical.propDecidable (k ∈ Γ)) (ξ' k) (ξ k) := rfl

/-- Evaluating `spliceConfig Γ ξ' ξ` at a coordinate $i \in \Gamma$ returns $\xi'_i$. -/
@[simp, grind =] theorem spliceConfig_of_mem {Γ : Finset I} {ξ' ξ : ∀ k, Ξ k} {i : I}
    (hi : i ∈ Γ) : spliceConfig Γ ξ' ξ i = ξ' i := by simp [spliceConfig_def, hi]

/-- Evaluating `spliceConfig Γ ξ' ξ` at a coordinate $i \notin \Gamma$ returns $\xi_i$. -/
@[simp, grind =] theorem spliceConfig_of_notMem {Γ : Finset I} {ξ' ξ : ∀ k, Ξ k} {i : I}
    (hi : i ∉ Γ) : spliceConfig Γ ξ' ξ i = ξ i := by simp [spliceConfig_def, hi]

/-- Splicing over the empty finset returns the background configuration $\xi$. -/
@[simp, grind =] theorem spliceConfig_empty (ξ' ξ : ∀ k, Ξ k) : spliceConfig ∅ ξ' ξ = ξ := by
  ext k; simp

/-- Splicing a configuration $\xi$ with itself over any finset $\Gamma$ returns $\xi$. -/
@[simp, grind =] theorem spliceConfig_self (Γ : Finset I) (ξ : ∀ k, Ξ k) :
    spliceConfig Γ ξ ξ = ξ := by ext k; by_cases hk : k ∈ Γ <;> simp [hk]

/-- Splicing on $\{i\}$ coincides with the single-site update $\xi^{i \leftarrow \xi'_i}$. -/
theorem spliceConfig_singleton (i : I) (ξ' ξ : ∀ k, Ξ k) :
    spliceConfig {i} ξ' ξ = updateCoord ξ i (ξ' i) := by
  ext k; rcases eq_or_ne k i with rfl | hk <;> simp [*, updateCoord_of_ne]

/-- Splicing over `Γ.cons i hi` updates coordinate $i$ of `spliceConfig Γ ξ' ξ` to $\xi'_i$. -/
theorem spliceConfig_cons {Γ : Finset I} {i : I} (hi : i ∉ Γ) (ξ' ξ : ∀ k, Ξ k) :
    spliceConfig (Γ.cons i hi) ξ' ξ = updateCoord (spliceConfig Γ ξ' ξ) i (ξ' i) := by
  ext k; rcases eq_or_ne k i with rfl | hk; · simp
  rw [updateCoord_of_ne hk]; by_cases hkΓ : k ∈ Γ
  · rw [spliceConfig_of_mem (Finset.mem_cons_of_mem hkΓ), spliceConfig_of_mem hkΓ]
  · rw [spliceConfig_of_notMem (by simp [Finset.mem_cons, hk, hkΓ]), spliceConfig_of_notMem hkΓ]

/-- Splicing over `insert i Γ` ($i \notin \Gamma$) updates coordinate $i$ to $\xi'_i$. -/
theorem spliceConfig_insert [DecidableEq I] {Γ : Finset I} {i : I} (hi : i ∉ Γ)
    (ξ' ξ : ∀ k, Ξ k) :
    spliceConfig (insert i Γ) ξ' ξ = updateCoord (spliceConfig Γ ξ' ξ) i (ξ' i) := by
  rw [← Finset.cons_eq_insert i Γ hi, spliceConfig_cons hi]

/-- If $\xi'$ and $\xi$ agree outside $\Gamma$, then $\mathrm{sp}_\Gamma(\xi', \xi) = \xi'$. -/
theorem spliceConfig_eq_left_of_eq_outside {Γ : Finset I} {ξ' ξ : ∀ k, Ξ k}
    (h : ∀ k, k ∉ Γ → ξ' k = ξ k) : spliceConfig Γ ξ' ξ = ξ' := by
  ext k; by_cases hk : k ∈ Γ <;> [simp [hk]; rw [spliceConfig_of_notMem hk, h k hk]]

/-- Uniform locality of $g : (\forall k, \Xi_k) \to \mathbb{R}$ on a subset $A$. -/
def IsUniformlyLocalOn (A : Set (∀ k, Ξ k)) (g : (∀ k, Ξ k) → ℝ) : Prop :=
  ∀ ε > 0, ∃ W : Finset I, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k ∈ W, η k = ζ k) → |g η - g ζ| ≤ ε

/-- Characterization of uniform locality on $A$ by finite coordinate-agreement windows. -/
@[simp, grind =] theorem isUniformlyLocalOn_iff {A : Set (∀ k, Ξ k)} {g : (∀ k, Ξ k) → ℝ} :
    IsUniformlyLocalOn A g ↔
      ∀ ε > 0, ∃ W : Finset I, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k ∈ W, η k = ζ k) → |g η - g ζ| ≤ ε := Iff.rfl

/-- Global uniform locality of $g : (\forall k, \Xi_k) \to \mathbb{R}$ on the full space. -/
def IsUniformlyLocal (g : (∀ k, Ξ k) → ℝ) : Prop := IsUniformlyLocalOn Set.univ g

/-- Definitional unfolding of global uniform locality `IsUniformlyLocal`. -/
theorem isUniformlyLocal_def (g : (∀ k, Ξ k) → ℝ) :
    IsUniformlyLocal g = IsUniformlyLocalOn Set.univ g := rfl

/-- Characterization of global uniform locality by finite coordinate-agreement windows. -/
@[simp, grind =] theorem isUniformlyLocal_iff {g : (∀ k, Ξ k) → ℝ} :
    IsUniformlyLocal g ↔
      ∀ ε > 0, ∃ W : Finset I, ∀ η ζ, (∀ k ∈ W, η k = ζ k) → |g η - g ζ| ≤ ε := by
  simp [isUniformlyLocal_def]

/-- Uniform locality on $B$ restricts to any subset $A \subseteq B$. -/
theorem IsUniformlyLocalOn.mono {A B : Set (∀ k, Ξ k)} {g : (∀ k, Ξ k) → ℝ}
    (hAB : A ⊆ B) (hg : IsUniformlyLocalOn B g) : IsUniformlyLocalOn A g := fun ε hε ↦
  let ⟨W, hW⟩ := hg ε hε; ⟨W, fun η hη ζ hζ heq ↦ hW η (hAB hη) ζ (hAB hζ) heq⟩

/-- Every globally uniformly local observable is uniformly local on any subset $A$. -/
theorem IsUniformlyLocal.isUniformlyLocalOn {g : (∀ k, Ξ k) → ℝ} (hg : IsUniformlyLocal g)
    (A : Set (∀ k, Ξ k)) : IsUniformlyLocalOn A g := IsUniformlyLocalOn.mono (subset_univ A) hg

/-- Single-site oscillation $\delta_j(g; A)$ of $g$ at site $j$ on $A$. -/
noncomputable def siteOscOn (g : (∀ k, Ξ k) → ℝ) (A : Set (∀ k, Ξ k)) (j : I) : ℝ :=
  sSup {r : ℝ | ∃ η ∈ A, ∃ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) ∧ r = |g η - g ζ|}

/-- Definitional unfolding of the restricted single-site oscillation `siteOscOn`. -/
theorem siteOscOn_def (g : (∀ k, Ξ k) → ℝ) (A : Set (∀ k, Ξ k)) (j : I) :
    siteOscOn g A j =
      sSup {r : ℝ | ∃ η ∈ A, ∃ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) ∧ r = |g η - g ζ|} := rfl

/-- Global single-site oscillation $\delta_j(g) = \delta_j(g; \Omega)$ at site $j \in I$. -/
noncomputable def siteOsc (g : (∀ k, Ξ k) → ℝ) (j : I) : ℝ := siteOscOn g Set.univ j

/-- Definitional unfolding of the global single-site oscillation `siteOsc`. -/
theorem siteOsc_def (g : (∀ k, Ξ k) → ℝ) (j : I) : siteOsc g j = siteOscOn g Set.univ j := rfl

/-- The single-site oscillation of any observable on the empty subset is zero. -/
@[simp, grind =] theorem siteOscOn_empty (g : (∀ k, Ξ k) → ℝ) (j : I) :
    siteOscOn g ∅ j = 0 := by simp [siteOscOn_def]

/-- Single-site oscillation on any subset $A$ is nonnegative. -/
theorem siteOscOn_nonneg (g : (∀ k, Ξ k) → ℝ) (A : Set (∀ k, Ξ k)) (j : I) :
    0 ≤ siteOscOn g A j := Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Global single-site oscillation is nonnegative. -/
theorem siteOsc_nonneg (g : (∀ k, Ξ k) → ℝ) (j : I) : 0 ≤ siteOsc g j :=
  siteOscOn_nonneg g Set.univ j

/-- For $g$ bounded on $A$, pairs in $A$ agreeing outside $\{j\}$ satisfy
$|g(\eta) - g(\zeta)| \le \delta_j(g; A)$. -/
theorem abs_sub_le_siteOscOn {g : (∀ k, Ξ k) → ℝ} {A : Set (∀ k, Ξ k)} {j : I}
    (hM : ∃ M, ∀ ξ ∈ A, |g ξ| ≤ M) {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A)
    (heq : ∀ k, k ≠ j → η k = ζ k) : |g η - g ζ| ≤ siteOscOn g A j := by
  obtain ⟨M, hM⟩ := hM; refine le_csSup ⟨M + M, ?_⟩ ⟨η, hη, ζ, hζ, heq, rfl⟩
  rintro _ ⟨η', hη', ζ', hζ', _, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hM η' hη') (hM ζ' hζ'))

/-- For bounded $g$, pairs agreeing outside $\{j\}$ have $|g(\eta) - g(\zeta)| \le \delta_j(g)$. -/
theorem abs_sub_le_siteOsc {g : (∀ k, Ξ k) → ℝ} {j : I} (hM : ∃ M, ∀ ξ, |g ξ| ≤ M)
    {η ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → η k = ζ k) : |g η - g ζ| ≤ siteOsc g j :=
  let ⟨M, hM⟩ := hM; abs_sub_le_siteOscOn ⟨M, fun ξ _ ↦ hM ξ⟩ (mem_univ η) (mem_univ ζ) heq

/-- Pointwise upper bounds $b \ge 0$ on single-site differences over $A$ bound $\delta_j(g; A)$. -/
theorem siteOscOn_le_of_forall {g : (∀ k, Ξ k) → ℝ} {A : Set (∀ k, Ξ k)} {j : I} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b) :
    siteOscOn g A j ≤ b :=
  Real.sSup_le (fun _ ⟨η, hη, ζ, hζ, heq, hr⟩ ↦ hr ▸ h η hη ζ hζ heq) hb

/-- Pointwise upper bounds $b \ge 0$ on single-site differences bound $\delta_j(g)$. -/
theorem siteOsc_le_of_forall {g : (∀ k, Ξ k) → ℝ} {j : I} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ η ζ, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b) : siteOsc g j ≤ b :=
  siteOscOn_le_of_forall hb fun η _ ζ _ heq ↦ h η ζ heq

/-- Monotonicity $\delta_j(g; A) \le \delta_j(g; B)$ for $A \subseteq B$ and bounded $g$ on $B$. -/
theorem siteOscOn_mono_set {g : (∀ k, Ξ k) → ℝ} {A B : Set (∀ k, Ξ k)} {j : I}
    (hAB : A ⊆ B) (hM : ∃ M, ∀ ξ ∈ B, |g ξ| ≤ M) : siteOscOn g A j ≤ siteOscOn g B j :=
  siteOscOn_le_of_forall (siteOscOn_nonneg g B j) fun _ hη _ hζ heq ↦
    abs_sub_le_siteOscOn hM (hAB hη) (hAB hζ) heq

/-- Oscillation-free telescoping splice inequality from single-site bounds $b_j$. -/
theorem abs_spliceConfig_sub_le_sum_of_single_site {g : (∀ k, Ξ k) → ℝ} {b : I → ℝ}
    (hb : ∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b j)
    (Γ : Finset I) (ξ η : ∀ k, Ξ k) : |g (spliceConfig Γ ξ η) - g η| ≤ ∑ j ∈ Γ, b j := by
  induction Γ using Finset.cons_induction with
  | empty => simp
  | cons i Γ hi ih =>
    rw [spliceConfig_cons hi, Finset.sum_cons]
    exact (abs_sub_le _ (g (spliceConfig Γ ξ η)) _).trans
      (add_le_add (hb i _ _ fun _ hk ↦ updateCoord_of_ne hk) ih)

/-- Telescoping splice inequality $|g(\mathrm{sp}_\Gamma(\xi, \eta)) - g(\eta)| \le
\sum_{j \in \Gamma} \delta_j(g)$ for bounded $g$. -/
theorem abs_spliceConfig_sub_le_sum_siteOsc {g : (∀ k, Ξ k) → ℝ} (hM : ∃ M, ∀ ξ, |g ξ| ≤ M)
    (Γ : Finset I) (ξ η : ∀ k, Ξ k) : |g (spliceConfig Γ ξ η) - g η| ≤ ∑ j ∈ Γ, siteOsc g j :=
  abs_spliceConfig_sub_le_sum_of_single_site (fun _ _ _ heq ↦ abs_sub_le_siteOsc hM heq) Γ ξ η

/-- For bounded $g$ and $\xi, \eta$ agreeing outside $\Gamma$,
$|g(\xi) - g(\eta)| \le \sum_{j \in \Gamma} \delta_j(g)$. -/
theorem abs_sub_le_sum_siteOsc_of_eq_outside {g : (∀ k, Ξ k) → ℝ} (hM : ∃ M, ∀ ξ, |g ξ| ≤ M)
    {Γ : Finset I} {ξ η : ∀ k, Ξ k} (heq : ∀ k, k ∉ Γ → ξ k = η k) :
    |g ξ - g η| ≤ ∑ j ∈ Γ, siteOsc g j := by
  rw [← spliceConfig_eq_left_of_eq_outside heq]; exact abs_spliceConfig_sub_le_sum_siteOsc hM Γ ξ η

/-- Global oscillation bound $|g(\xi) - g(\eta)| \le \sum_{j \in I} b_j$ for uniformly local $g$. -/
theorem abs_sub_le_tsum_of_isUniformlyLocal {g : (∀ k, Ξ k) → ℝ} (hloc : IsUniformlyLocal g)
    {b : I → ℝ} (hsumm : Summable b) (hb_nonneg : ∀ j, 0 ≤ b j)
    (hb : ∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b j)
    (ξ η : ∀ k, Ξ k) : |g ξ - g η| ≤ ∑' j, b j := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨W, hW⟩ := isUniformlyLocal_iff.mp hloc ε hε
  have h1 : |g ξ - g (spliceConfig W ξ η)| ≤ ε :=
    hW ξ (spliceConfig W ξ η) fun k hk ↦ (spliceConfig_of_mem hk).symm
  have h2 : |g (spliceConfig W ξ η) - g η| ≤ ∑' j, b j :=
    (abs_spliceConfig_sub_le_sum_of_single_site hb W ξ η).trans
      (hsumm.sum_le_tsum W fun j _ ↦ hb_nonneg j)
  linarith [abs_sub_le (g ξ) (g (spliceConfig W ξ η)) (g η)]
end ConfigOps

section MeasurableConfigOps
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Product measurability of the joint update $(\xi, x) \mapsto \xi^{i \leftarrow x}$. -/
theorem measurable_uncurry_updateCoord (i : I) :
    Measurable fun p : (∀ k, Ξ k) × Ξ i ↦ updateCoord p.1 i p.2 := by
  rw [measurable_pi_iff]; intro k; rcases eq_or_ne k i with rfl | hk
  · simp only [updateCoord_same]; exact measurable_snd
  · simp only [updateCoord_of_ne hk]; exact (measurable_pi_apply k).comp measurable_fst

/-- Updating coordinate $i$ to a fixed state $x \in \Xi_i$ is measurable on configurations. -/
theorem measurable_updateCoord (i : I) (x : Ξ i) :
    Measurable fun ξ : ∀ k, Ξ k ↦ updateCoord ξ i x :=
  (measurable_uncurry_updateCoord i).comp (measurable_id.prodMk measurable_const)

/-- Updating coordinate $i$ of a fixed configuration $\xi$ is measurable in $x \in \Xi_i$. -/
theorem measurable_updateCoord_right (ξ : ∀ k, Ξ k) (i : I) : Measurable (updateCoord ξ i) :=
  (measurable_uncurry_updateCoord i).comp (measurable_const.prodMk measurable_id)

/-- Product measurability of $(\xi', \xi) \mapsto \mathrm{sp}_\Gamma(\xi', \xi)$. -/
theorem measurable_uncurry_spliceConfig (Γ : Finset I) :
    Measurable fun p : (∀ k, Ξ k) × (∀ k, Ξ k) ↦ spliceConfig Γ p.1 p.2 := by
  rw [measurable_pi_iff]; intro k; by_cases hk : k ∈ Γ
  · simp only [spliceConfig_of_mem hk]; exact (measurable_pi_apply k).comp measurable_fst
  · simp only [spliceConfig_of_notMem hk]; exact (measurable_pi_apply k).comp measurable_snd
end MeasurableConfigOps

/-! ### Boundary-only kernel families and DLR Gibbs compatibility -/

section DLRCompatibility
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Boundary-only invariance of a single-site kernel family $\pi$. -/
def IsBoundaryOnlySiteKernel (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) : Prop :=
  ∀ i (η ζ : ∀ k, Ξ k), (∀ k, k ≠ i → η k = ζ k) → π i η = π i ζ

/-- Characterization of `IsBoundaryOnlySiteKernel π` by invariance under changing coordinate $i$. -/
@[simp, grind =] theorem isBoundaryOnlySiteKernel_iff {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} :
    IsBoundaryOnlySiteKernel π ↔
      ∀ i (η ζ : ∀ k, Ξ k), (∀ k, k ≠ i → η k = ζ k) → π i η = π i ζ := Iff.rfl

/-- A boundary-only single-site kernel at $i$ is invariant under modifying coordinate $i$. -/
theorem IsBoundaryOnlySiteKernel.apply_updateCoord {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (i : I) (ξ : ∀ k, Ξ k) (x : Ξ i) :
    π i (updateCoord ξ i x) = π i ξ := hπ i _ _ fun _ hk ↦ updateCoord_of_ne hk

/-- Single-site conditional expectation $(\Pi_i g)(\xi) = \int g(\xi^{i \leftarrow x})\,
\pi_i(\xi, dx)$. -/
noncomputable def siteCondExp (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    (g : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) : ℝ := ∫ x, g (updateCoord ξ i x) ∂(π i ξ)

/-- Definitional unfolding of `siteCondExp` as a function on configurations. -/
theorem siteCondExp_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I) (g : (∀ k, Ξ k) → ℝ) :
    siteCondExp π i g = fun ξ ↦ ∫ x, g (updateCoord ξ i x) ∂(π i ξ) := rfl

/-- Pointwise evaluation of the single-site conditional expectation `siteCondExp π i g ξ`. -/
@[simp, grind =] theorem siteCondExp_apply (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    (g : (∀ k, Ξ k) → ℝ) (ξ : ∀ k, Ξ k) :
    siteCondExp π i g ξ = ∫ x, g (updateCoord ξ i x) ∂(π i ξ) := rfl

/-- Boundary-only invariance of a finite-volume kernel family $\gamma$. -/
def IsBoundaryOnlyVolKernel (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)) : Prop :=
  ∀ (Γ : Finset I) (η ζ : ∀ k, Ξ k), (∀ k, k ∉ Γ → η k = ζ k) → γ Γ η = γ Γ ζ

/-- Characterization of `IsBoundaryOnlyVolKernel γ` by invariance under changing coordinates in
$\Gamma$. -/
@[simp, grind =] theorem isBoundaryOnlyVolKernel_iff
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} :
    IsBoundaryOnlyVolKernel γ ↔
      ∀ (Γ : Finset I) (η ζ : ∀ k, Ξ k), (∀ k, k ∉ Γ → η k = ζ k) → γ Γ η = γ Γ ζ := Iff.rfl

/-- Single-site marginal family $\pi_i^\gamma = (\sigma_i)_* \gamma_{\{i\}}$ induced by $\gamma$. -/
noncomputable def inducedSiteKernel (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)) (i : I) :
    Kernel (∀ k, Ξ k) (Ξ i) := (γ {i}).map (Function.eval i)

/-- Definitional unfolding of `inducedSiteKernel` as the $i$-th coordinate pushforward of
$\gamma_{\{i\}}$. -/
theorem inducedSiteKernel_def (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)) (i : I) :
    inducedSiteKernel γ i = (γ {i}).map (Function.eval i) := rfl

/-- Pointwise evaluation of `inducedSiteKernel γ i ξ` as the coordinate-$i$ marginal of
$\gamma_{\{i\}}(\xi)$. -/
@[simp, grind =] theorem inducedSiteKernel_apply (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k))
    (i : I) (ξ : ∀ k, Ξ k) : inducedSiteKernel γ i ξ = (γ {i} ξ).map (Function.eval i) :=
  Kernel.map_apply (γ {i}) (measurable_pi_apply i) ξ

/-- If $\gamma_{\{i\}}$ is a Markov kernel, `inducedSiteKernel γ i` is a Markov kernel. -/
instance instIsMarkovKernelInducedSiteKernel
    (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)) (i : I) [IsMarkovKernel (γ {i})] :
    IsMarkovKernel (inducedSiteKernel γ i) :=
  Kernel.IsMarkovKernel.map (γ {i}) (measurable_pi_apply i)

/-- Single-site DLR Gibbs compatibility of $Q$ with $\pi$. -/
def IsSiteDLRCompatible (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (Q : Measure (∀ k, Ξ k)) : Prop :=
  ∀ (i : I) (g : (∀ k, Ξ k) → ℝ),
    Measurable g → (∃ M, ∀ ξ, |g ξ| ≤ M) → ∫ ξ, g ξ ∂Q = ∫ ξ, siteCondExp π i g ξ ∂Q

/-- Characterization of single-site DLR Gibbs compatibility via bounded measurable functions. -/
@[simp, grind =] theorem isSiteDLRCompatible_iff {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    {Q : Measure (∀ k, Ξ k)} :
    IsSiteDLRCompatible π Q ↔
      ∀ (i : I) (g : (∀ k, Ξ k) → ℝ),
        Measurable g → (∃ M, ∀ ξ, |g ξ| ≤ M) → ∫ ξ, g ξ ∂Q = ∫ ξ, siteCondExp π i g ξ ∂Q := Iff.rfl

/-- Finite-volume DLR Gibbs compatibility of $Q$ with $\gamma$. -/
def IsVolDLRCompatible (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k))
    (Q : Measure (∀ k, Ξ k)) : Prop :=
  ∀ (Γ : Finset I) (g : (∀ k, Ξ k) → ℝ),
    Measurable g → (∃ M, ∀ ξ, |g ξ| ≤ M) →
      ∫ ξ, g ξ ∂Q = ∫ ξ, (∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂Q

/-- Characterization of finite-volume DLR Gibbs compatibility via bounded measurable functions. -/
@[simp, grind =] theorem isVolDLRCompatible_iff {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)}
    {Q : Measure (∀ k, Ξ k)} :
    IsVolDLRCompatible γ Q ↔
      ∀ (Γ : Finset I) (g : (∀ k, Ξ k) → ℝ),
        Measurable g → (∃ M, ∀ ξ, |g ξ| ≤ M) →
          ∫ ξ, g ξ ∂Q = ∫ ξ, (∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ)) ∂Q := Iff.rfl

/-- For a Markov kernel $\pi_i$ and measurable $g$, $\Pi_i g$ is measurable. -/
theorem measurable_siteCondExp (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    [IsMarkovKernel (π i)] {g : (∀ k, Ξ k) → ℝ} (hg : Measurable g) :
    Measurable (siteCondExp π i g) := by
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ξ : ∀ k, Ξ k) (x : Ξ i) ↦ g (updateCoord ξ i x)) :=
    (hg.comp (measurable_uncurry_updateCoord i)).stronglyMeasurable
  exact hsm.integral_kernel_prod_right.measurable

/-- For a Markov kernel $\pi_i$, any uniform bound $|g(\xi)| \le M$ is preserved by $\Pi_i g$. -/
theorem abs_siteCondExp_le (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I)
    [IsMarkovKernel (π i)] {g : (∀ k, Ξ k) → ℝ} {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M) (ξ : ∀ k, Ξ k) :
    |siteCondExp π i g ξ| ≤ M := by
  have hb : ∀ᵐ x ∂(π i ξ), ‖g (updateCoord ξ i x)‖ ≤ M :=
    Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM (updateCoord ξ i x)
  simpa [siteCondExp_apply, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

private lemma measure_eq_lintegral_iff_real_eq_integral
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i : I) [IsMarkovKernel (π i)]
    (Q : Measure (∀ k, Ξ k)) [IsProbabilityMeasure Q] {E : Set (∀ k, Ξ k)} (hE : MeasurableSet E) :
    Q E = ∫⁻ ξ, π i ξ {x | updateCoord ξ i x ∈ E} ∂Q ↔
      Q.real E = ∫ ξ, (π i ξ).real {x | updateCoord ξ i x ∈ E} ∂Q := by
  have hmeas : Measurable fun ξ ↦ π i ξ {x | updateCoord ξ i x ∈ E} :=
    Kernel.measurable_kernel_prodMk_left (hE.preimage (measurable_uncurry_updateCoord i))
  have hlt : (∫⁻ ξ, π i ξ {x | updateCoord ξ i x ∈ E} ∂Q) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ prob_le_one) (by simp))
  simp_rw [measureReal_def]
  rw [integral_toReal hmeas.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q E) hlt]

/-- Measurable-event characterization of single-site DLR Gibbs compatibility in `ℝ≥0∞`. -/
theorem isSiteDLRCompatible_iff_forall_measurableSet
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    {Q : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q] :
    IsSiteDLRCompatible π Q ↔
      ∀ (i : I) (E : Set (∀ k, Ξ k)), MeasurableSet E →
        Q E = ∫⁻ ξ, π i ξ {x | updateCoord ξ i x ∈ E} ∂Q := by
  refine ⟨fun h i E hE ↦ ?_, fun h i g hg ⟨M, hM⟩ ↦ ?_⟩
  · rw [measure_eq_lintegral_iff_real_eq_integral π i Q hE]
    have hg : Measurable (E.indicator (1 : (∀ k, Ξ k) → ℝ)) := measurable_const.indicator hE
    have hb : ∃ M, ∀ ξ, |E.indicator (1 : (∀ k, Ξ k) → ℝ) ξ| ≤ M :=
      ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ E <;> simp [hξ]⟩
    have hid := h i (E.indicator 1) hg hb; rw [integral_indicator_one hE] at hid
    refine hid.trans (congrArg (fun f ↦ ∫ ξ, f ξ ∂Q) (funext fun ξ ↦ ?_))
    have hEx : MeasurableSet {x | updateCoord ξ i x ∈ E} :=
      hE.preimage (measurable_updateCoord_right ξ i)
    have hind : (fun x ↦ E.indicator (1 : (∀ k, Ξ k) → ℝ) (updateCoord ξ i x)) =
        {x | updateCoord ξ i x ∈ E}.indicator 1 := by
      ext x; by_cases hx : updateCoord ξ i x ∈ E <;> simp [hx]
    rw [siteCondExp_apply, hind, integral_indicator_one hEx]
  · let Φ : (∀ k, Ξ k) × Ξ i → ∀ k, Ξ k := fun p ↦ updateCoord p.1 i p.2
    have hΦ : Measurable Φ := measurable_uncurry_updateCoord i
    have hmap : (Q ⊗ₘ π i).map Φ = Q := by
      ext E hE; rw [Measure.map_apply hΦ hE, Measure.compProd_apply (hE.preimage hΦ), h i E hE]; rfl
    have hint : Integrable (fun p ↦ g (Φ p)) (Q ⊗ₘ π i) :=
      Integrable.of_bound (hg.comp hΦ).aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM (Φ p))
    calc ∫ ξ, g ξ ∂Q
      _ = ∫ ξ, g ξ ∂((Q ⊗ₘ π i).map Φ) := by rw [hmap]
      _ = ∫ p, g (Φ p) ∂(Q ⊗ₘ π i) := integral_map hΦ.aemeasurable hg.aestronglyMeasurable
      _ = ∫ ξ, ∫ x, g (updateCoord ξ i x) ∂(π i ξ) ∂Q := Measure.integral_compProd hint
      _ = ∫ ξ, siteCondExp π i g ξ ∂Q := rfl

/-- Real-valued measurable-event characterization of single-site DLR Gibbs compatibility. -/
theorem isSiteDLRCompatible_iff_forall_measurableSet_real
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    {Q : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q] :
    IsSiteDLRCompatible π Q ↔
      ∀ (i : I) (E : Set (∀ k, Ξ k)), MeasurableSet E →
        Q.real E = ∫ ξ, (π i ξ).real {x | updateCoord ξ i x ∈ E} ∂Q := by
  rw [isSiteDLRCompatible_iff_forall_measurableSet]
  exact forall₃_congr fun i _ hE ↦ measure_eq_lintegral_iff_real_eq_integral π i Q hE

/-- If $\gamma$ is boundary-only, its induced single-site marginal family is boundary-only. -/
theorem IsBoundaryOnlyVolKernel.inducedSiteKernel
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} (hγ : IsBoundaryOnlyVolKernel γ) :
    IsBoundaryOnlySiteKernel (ProbabilityTheory.inducedSiteKernel γ) := fun i η ζ heq ↦ by
  rw [ProbabilityTheory.inducedSiteKernel_apply, ProbabilityTheory.inducedSiteKernel_apply,
    hγ {i} η ζ fun k hk ↦ heq k (by simpa using hk)]

/-- Finite-volume DLR Gibbs compatibility with $\gamma$ implies single-site compatibility with
`inducedSiteKernel γ`. -/
theorem IsVolDLRCompatible.isSiteDLRCompatible_inducedSiteKernel
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} {Q : Measure (∀ k, Ξ k)}
    (hγ : IsVolDLRCompatible γ Q) : IsSiteDLRCompatible (inducedSiteKernel γ) Q := by
  intro i g hg hM; rw [hγ {i} g hg hM]; congr with ξ
  have hmap := integral_map (μ := γ {i} ξ) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable (f := fun x ↦ g (updateCoord ξ i x))
    (hg.comp (measurable_updateCoord_right ξ i)).aestronglyMeasurable
  rw [siteCondExp_apply, inducedSiteKernel_apply, hmap]; simp_rw [spliceConfig_singleton]
end DLRCompatibility

/-! ### Normalized total-variation distance, Dobrushin matrices, and quasilocality -/

section ProbTvDist
variable {E : Type*} [MeasurableSpace E]

/-- Normalized total-variation distance `(1 / 2) * MeasureTheory.tvDist μ ν`. -/
noncomputable def probTvDist (μ ν : Measure E) : ℝ := (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

/-- Definitional unfolding of normalized total-variation distance `probTvDist`. -/
theorem probTvDist_def (μ ν : Measure E) :
    probTvDist μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := rfl

/-- The normalized total-variation distance from any measure to itself is zero. -/
@[simp, grind =] theorem probTvDist_self (μ : Measure E) : probTvDist μ μ = 0 := by
  simp [probTvDist_def]

/-- Symmetry of normalized total-variation distance. -/
theorem probTvDist_comm (μ ν : Measure E) : probTvDist μ ν = probTvDist ν μ := by
  rw [probTvDist_def, probTvDist_def, tvDist_comm]

/-- Nonnegativity of normalized total-variation distance. -/
theorem probTvDist_nonneg (μ ν : Measure E) : 0 ≤ probTvDist μ ν :=
  mul_nonneg (by norm_num) tvDist_nonneg

/-- For probability measures $\mu, \nu$, $d_{\mathrm{TV}}(\mu, \nu) \le 1$. -/
theorem probTvDist_le_one (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ 1 := by
  have h : tvDist μ ν ≤ 2 := tvDist_le_add.trans_eq (by simp; norm_num)
  rw [probTvDist_def]; linarith

/-- Triangle inequality for normalized total-variation distance through a finite measure $\nu$. -/
theorem probTvDist_triangle (μ ν ρ : Measure E) [IsFiniteMeasure ν] :
    probTvDist μ ρ ≤ probTvDist μ ν + probTvDist ν ρ := by
  have h := tvDist_triangle μ ν ρ; simp only [probTvDist_def]; linarith

/-- The normalized total-variation distance between $\delta_x$ and a probability measure $\nu$
equals $1 - \nu(\{x\})$. -/
@[simp, grind =] theorem probTvDist_dirac_left (x : E) (ν : Measure E) [IsProbabilityMeasure ν] :
    probTvDist (Measure.dirac x) ν = 1 - ν.real {x} := by
  rw [probTvDist_def, tvDist_dirac_left]; ring

private lemma measureReal_sub_le_probTvDist {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set E} (hB : MeasurableSet B) :
    μ.real B - ν.real B ≤ probTvDist μ ν := by
  have hc : etvDist μ ν ≤ 2 * ENNReal.ofReal (probTvDist μ ν) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), probTvDist_def, ← mul_assoc]
    norm_num; rw [ofReal_tvDist]
  have hle := (etvDist_le_two_mul_iff (by simp)).mp hc B hB
  have htop : ν B + ENNReal.ofReal (probTvDist μ ν) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top ν B, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_add (measure_ne_top ν B) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (probTvDist_nonneg μ ν)] at hreal
  simpa [measureReal_def] using sub_le_iff_le_add'.mpr hreal

/-- Eventwise bound $|\mu(B) - \nu(B)| \le d_{\mathrm{TV}}(\mu, \nu)$ for probability measures. -/
theorem abs_measureReal_sub_le_probTvDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set E} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ probTvDist μ ν := by
  refine abs_le.mpr ⟨?_, measureReal_sub_le_probTvDist hB⟩
  rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add']
  exact (measureReal_sub_le_probTvDist hB).trans_eq (probTvDist_comm ν μ)

/-- Event-supremum characterization $d_{\mathrm{TV}}(\mu, \nu) = \sup_{B \in \mathcal{E}}
|\mu(B) - \nu(B)|$ for probability measures. -/
theorem probTvDist_eq_iSup_abs_measureReal_sub (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = ⨆ (B : Set E) (_ : MeasurableSet B), |μ.real B - ν.real B| := by
  have hbdd : BddAbove (range fun B : Set E ↦ ⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) := by
    refine ⟨probTvDist μ ν, ?_⟩; rintro _ ⟨B, rfl⟩
    by_cases hB : MeasurableSet B <;>
      [simpa [ciSup_pos hB] using abs_measureReal_sub_le_probTvDist μ ν hB;
       simp [hB, probTvDist_nonneg]]
  apply le_antisymm
  · set j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition with hj
    obtain ⟨S, hS, hpos, hneg⟩ := j.mutuallySingular
    have hpeq : j.posPart univ = j.negPart univ :=
      Measure.toJordanDecomposition_toSignedMeasure_sub_posPart_univ_eq_negPart_univ_iff.2 (by simp)
    have htv : tvDist μ ν = 2 * j.posPart.real univ := by
      rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ, ← hj, ← hpeq,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def, two_mul]
    have hSc : j.posPart.real univ = μ.real Sᶜ - ν.real Sᶜ := by
      have h1 :=
        (μ.toSignedMeasure - ν.toSignedMeasure).apply_eq_posPart_real_sub_negPart_real hS.compl
      rw [Measure.toSignedMeasure_sub_apply hS.compl, ← hj, measureReal_def j.negPart, hneg,
        ENNReal.toReal_zero, sub_zero] at h1
      have h2 : j.posPart univ = j.posPart Sᶜ := by
        rw [← measure_add_measure_compl hS, hpos, zero_add]
      rw [measureReal_def, h2, ← measureReal_def, ← h1]
    have hp_le : probTvDist μ ν ≤ |μ.real Sᶜ - ν.real Sᶜ| := by
      rw [probTvDist_def, htv, ← mul_assoc]; norm_num; rw [hSc]; exact le_abs_self _
    exact hp_le.trans ((ciSup_pos hS.compl).symm.le.trans (le_ciSup hbdd Sᶜ))
  · refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B <;>
      [simpa [ciSup_pos hB] using abs_measureReal_sub_le_probTvDist μ ν hB;
       simp [hB, probTvDist_nonneg]]

/-- Hahn–Jordan integral difference bound $|\int h\,\mathrm{d}\mu - \int h\,\mathrm{d}\nu| \le
2 B\, d_{\mathrm{TV}}(\mu, \nu)$ for probability measures. -/
theorem abs_integral_sub_integral_le_two_mul_probTvDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : E → ℝ} (hh : Measurable h)
    {B : ℝ} (hB : 0 ≤ B) (hμ : ∀ᵐ x ∂μ, |h x| ≤ B) (hν : ∀ᵐ x ∂ν, |h x| ≤ B) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ 2 * B * probTvDist μ ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure with hs
  set j := s.toJordanDecomposition with hj
  have hpos_eq : (μ ⊓ ν) + j.posPart = μ := inf_add_toJordanDecomposition_posPart (μ := μ) (ν := ν)
  have hneg_eq : (μ ⊓ ν) + j.negPart = ν := inf_add_toJordanDecomposition_negPart (μ := μ) (ν := ν)
  have hpos_le : j.posPart ≤ μ := (Measure.le_add_left le_rfl).trans_eq hpos_eq
  have hneg_le : j.negPart ≤ ν := (Measure.le_add_left le_rfl).trans_eq hneg_eq
  have hmeas_eq : μ + j.negPart = ν + j.posPart :=
    add_toJordanDecomposition_negPart_eq (μ := μ) (ν := ν)
  have hpos_ae : ∀ᵐ x ∂j.posPart, ‖h x‖ ≤ B :=
    (hμ.filter_mono (Measure.absolutelyContinuous_of_le hpos_le).ae_le).mono fun _ hx ↦ by
      rwa [Real.norm_eq_abs]
  have hneg_ae : ∀ᵐ x ∂j.negPart, ‖h x‖ ≤ B :=
    (hν.filter_mono (Measure.absolutelyContinuous_of_le hneg_le).ae_le).mono fun _ hx ↦ by
      rwa [Real.norm_eq_abs]
  have hint_μ : Integrable h μ :=
    Integrable.of_bound hh.aestronglyMeasurable B (hμ.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hint_ν : Integrable h ν :=
    Integrable.of_bound hh.aestronglyMeasurable B (hν.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have heq : ∫ x, h x ∂μ + ∫ x, h x ∂j.negPart = ∫ x, h x ∂ν + ∫ x, h x ∂j.posPart := by
    rw [← integral_add_measure hint_μ (hint_ν.mono_measure hneg_le), hmeas_eq,
      integral_add_measure hint_ν (hint_μ.mono_measure hpos_le)]
  have hb_pos : |∫ x, h x ∂j.posPart| ≤ B * j.posPart.real univ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hpos_ae
  have hb_neg : |∫ x, h x ∂j.negPart| ≤ B * j.negPart.real univ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hneg_ae
  have htv : j.posPart.real univ + j.negPart.real univ = tvDist μ ν := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ, ← hs, ← hj,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_def, measureReal_def]
  calc |∫ x, h x ∂μ - ∫ x, h x ∂ν|
    _ = |∫ x, h x ∂j.posPart - ∫ x, h x ∂j.negPart| := by congr 1; linarith
    _ ≤ |∫ x, h x ∂j.posPart| + |∫ x, h x ∂j.negPart| := abs_sub _ _
    _ ≤ B * j.posPart.real univ + B * j.negPart.real univ := add_le_add hb_pos hb_neg
    _ = B * (j.posPart.real univ + j.negPart.real univ) := (mul_add B _ _).symm
    _ ≤ B * tvDist μ ν := mul_le_mul_of_nonneg_left htv.le hB
    _ = 2 * B * probTvDist μ ν := by rw [probTvDist_def]; ring
end ProbTvDist

section DobrushinMatrix
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Entry $C_{i, j}^A(\pi)$ of the Dobrushin interdependence matrix on $A$. -/
noncomputable def dobrushinEntryOn (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) : ℝ :=
  sSup {r : ℝ | ∃ η ∈ A, ∃ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) ∧ r = probTvDist (π i η) (π i ζ)}

/-- Definitional unfolding of the restricted Dobrushin matrix entry `dobrushinEntryOn`. -/
theorem dobrushinEntryOn_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) : dobrushinEntryOn π A i j =
      sSup {r : ℝ | ∃ η ∈ A, ∃ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) ∧ r = probTvDist (π i η) (π i ζ)} :=
  rfl

/-- Global Dobrushin interdependence matrix entry $C_{i, j}(\pi) = C_{i, j}^\Omega(\pi)$. -/
noncomputable def dobrushinEntry (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) : ℝ :=
  dobrushinEntryOn π Set.univ i j

/-- Definitional unfolding of the global Dobrushin matrix entry `dobrushinEntry`. -/
theorem dobrushinEntry_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    dobrushinEntry π i j = dobrushinEntryOn π Set.univ i j := rfl

/-- Every Dobrushin matrix entry on the empty configuration set is zero. -/
@[simp, grind =] theorem dobrushinEntryOn_empty (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    dobrushinEntryOn π ∅ i j = 0 := by simp [dobrushinEntryOn_def]

/-- Dobrushin's uniqueness condition on $A$: summable rows with uniform row-sum bound $c < 1$. -/
def SatisfiesDobrushinOn (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (A : Set (∀ k, Ξ k)) : Prop :=
  (∀ i, Summable (dobrushinEntryOn π A i)) ∧ ∃ c < 1, ∀ i, ∑' j, dobrushinEntryOn π A i j ≤ c

/-- Characterization of `SatisfiesDobrushinOn π A` by row summability and uniform row-sum bound
strictly below $1$. -/
@[simp, grind =] theorem satisfiesDobrushinOn_iff {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    {A : Set (∀ k, Ξ k)} : SatisfiesDobrushinOn π A ↔
      (∀ i, Summable (dobrushinEntryOn π A i)) ∧
        ∃ c < 1, ∀ i, ∑' j, dobrushinEntryOn π A i j ≤ c := Iff.rfl

/-- Global Dobrushin uniqueness condition (`SatisfiesDobrushinOn π Set.univ`). -/
def SatisfiesDobrushin (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) : Prop :=
  SatisfiesDobrushinOn π Set.univ

/-- Definitional unfolding of the global Dobrushin condition `SatisfiesDobrushin`. -/
theorem satisfiesDobrushin_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    SatisfiesDobrushin π = SatisfiesDobrushinOn π Set.univ := rfl

/-- Characterization of `SatisfiesDobrushin π` by row summability and uniform row-sum bound
strictly below $1$. -/
@[simp, grind =] theorem satisfiesDobrushin_iff {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} :
    SatisfiesDobrushin π ↔
      (∀ i, Summable (dobrushinEntry π i)) ∧ ∃ c < 1, ∀ i, ∑' j, dobrushinEntry π i j ≤ c := by
  have hfun : ∀ i, dobrushinEntryOn π Set.univ i = dobrushinEntry π i := fun _ ↦ rfl
  simp_rw [satisfiesDobrushin_def, satisfiesDobrushinOn_iff, hfun]

/-- Total-variation quasilocality of $\pi$ on $A$. -/
def IsTVQuasilocalOn (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (A : Set (∀ k, Ξ k)) : Prop :=
  ∀ i, ∀ ε > 0, ∃ W : Finset I, ∀ η ∈ A, ∀ ζ ∈ A,
    (∀ k ∈ W, η k = ζ k) → probTvDist (π i η) (π i ζ) ≤ ε

/-- Characterization of `IsTVQuasilocalOn π A` by finite coordinate-agreement windows. -/
@[simp, grind =] theorem isTVQuasilocalOn_iff {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    {A : Set (∀ k, Ξ k)} : IsTVQuasilocalOn π A ↔
      ∀ i, ∀ ε > 0, ∃ W : Finset I, ∀ η ∈ A, ∀ ζ ∈ A,
        (∀ k ∈ W, η k = ζ k) → probTvDist (π i η) (π i ζ) ≤ ε := Iff.rfl

/-- Global total-variation quasilocality (`IsTVQuasilocalOn π Set.univ`). -/
def IsTVQuasilocal (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) : Prop := IsTVQuasilocalOn π Set.univ

/-- Definitional unfolding of global total-variation quasilocality `IsTVQuasilocal`. -/
theorem isTVQuasilocal_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    IsTVQuasilocal π = IsTVQuasilocalOn π Set.univ := rfl

/-- Characterization of `IsTVQuasilocal π` by finite coordinate-agreement windows. -/
@[simp, grind =] theorem isTVQuasilocal_iff {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} :
    IsTVQuasilocal π ↔
      ∀ i, ∀ ε > 0, ∃ W : Finset I, ∀ η ζ,
        (∀ k ∈ W, η k = ζ k) → probTvDist (π i η) (π i ζ) ≤ ε := by simp [isTVQuasilocal_def]

/-- Nonnegativity $0 \le C_{i, j}^A(\pi)$. -/
theorem dobrushinEntryOn_nonneg (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) : 0 ≤ dobrushinEntryOn π A i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ probTvDist_nonneg _ _

/-- Nonnegativity $0 \le C_{i, j}(\pi)$. -/
theorem dobrushinEntry_nonneg (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    0 ≤ dobrushinEntry π i j := dobrushinEntryOn_nonneg π Set.univ i j

/-- Pointwise upper bounds $b \ge 0$ on single-site kernel sensitivities bound $C_{i, j}^A(\pi)$. -/
theorem dobrushinEntryOn_le_of_forall {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    {A : Set (∀ k, Ξ k)} {i j : I} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → probTvDist (π i η) (π i ζ) ≤ b) :
    dobrushinEntryOn π A i j ≤ b :=
  Real.sSup_le (fun _ ⟨η, hη, ζ, hζ, heq, hr⟩ ↦ hr ▸ h η hη ζ hζ heq) hb

/-- For Markov $\pi_i$, pairs in $A$ agreeing outside $\{j\}$ have
$d_{\mathrm{TV}}(\pi_i(\eta), \pi_i(\zeta)) \le C_{i, j}^A(\pi)$. -/
theorem probTvDist_le_dobrushinEntryOn (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) [IsMarkovKernel (π i)]
    {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A) (heq : ∀ k, k ≠ j → η k = ζ k) :
    probTvDist (π i η) (π i ζ) ≤ dobrushinEntryOn π A i j := by
  refine le_csSup ⟨1, ?_⟩ ⟨η, hη, ζ, hζ, heq, rfl⟩
  rintro _ ⟨η', _, ζ', _, _, rfl⟩; exact probTvDist_le_one (π i η') (π i ζ')

/-- For Markov $\pi_i$, pairs agreeing outside $\{j\}$ have
$d_{\mathrm{TV}}(\pi_i(\eta), \pi_i(\zeta)) \le C_{i, j}(\pi)$. -/
theorem probTvDist_le_dobrushinEntry (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (i j : I) [IsMarkovKernel (π i)] {η ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → η k = ζ k) :
    probTvDist (π i η) (π i ζ) ≤ dobrushinEntry π i j :=
  probTvDist_le_dobrushinEntryOn π Set.univ i j (mem_univ η) (mem_univ ζ) heq

/-- Monotonicity $C_{i, j}^A(\pi) \le C_{i, j}^B(\pi)$ for $A \subseteq B$ and Markov $\pi_i$. -/
theorem dobrushinEntryOn_mono_set (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    {A B : Set (∀ k, Ξ k)} (hAB : A ⊆ B) (i j : I) [IsMarkovKernel (π i)] :
    dobrushinEntryOn π A i j ≤ dobrushinEntryOn π B i j :=
  dobrushinEntryOn_le_of_forall (dobrushinEntryOn_nonneg π B i j) fun _ hη _ hζ heq ↦
    probTvDist_le_dobrushinEntryOn π B i j (hAB hη) (hAB hζ) heq

/-- Bound $C_{i, j}^A(\pi) \le C_{i, j}(\pi)$ when $\pi_i$ is a Markov kernel. -/
theorem dobrushinEntryOn_le_dobrushinEntry (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) [IsMarkovKernel (π i)] :
    dobrushinEntryOn π A i j ≤ dobrushinEntry π i j :=
  dobrushinEntryOn_mono_set π (subset_univ A) i j

/-- For a Markov kernel $\pi_i$, $C_{i, j}^A(\pi) \le 1$. -/
theorem dobrushinEntryOn_le_one (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) [IsMarkovKernel (π i)] : dobrushinEntryOn π A i j ≤ 1 :=
  dobrushinEntryOn_le_of_forall zero_le_one fun η _ ζ _ _ ↦ probTvDist_le_one (π i η) (π i ζ)

/-- For a Markov kernel $\pi_i$, $C_{i, j}(\pi) \le 1$. -/
theorem dobrushinEntry_le_one (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (i j : I) [IsMarkovKernel (π i)] : dobrushinEntry π i j ≤ 1 :=
  dobrushinEntryOn_le_one π Set.univ i j

/-- Diagonal vanishing: if $\pi$ is boundary-only, $C_{i, i}^A(\pi) = 0$ for every $i \in I$. -/
theorem dobrushinEntryOn_self_eq_zero {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (A : Set (∀ k, Ξ k)) (i : I) :
    dobrushinEntryOn π A i i = 0 := by
  refine le_antisymm (dobrushinEntryOn_le_of_forall le_rfl fun η _ ζ _ heq ↦ ?_)
    (dobrushinEntryOn_nonneg π A i i)
  rw [hπ i η ζ heq, probTvDist_self]

/-- Global diagonal vanishing: if $\pi$ is boundary-only, $C_{i, i}(\pi) = 0$ for all $i \in I$. -/
theorem dobrushinEntry_self_eq_zero {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (i : I) : dobrushinEntry π i i = 0 :=
  dobrushinEntryOn_self_eq_zero hπ Set.univ i

private lemma exists_finset_tsum_compl_le {f : I → ℝ} (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Finset I, ∑' j : ↥(W : Set I)ᶜ, f j ≤ ε := by
  classical
  have htend : Tendsto (fun W : Finset I ↦ ∑ j ∈ W, f j) atTop (𝓝 (∑' j, f j)) := hf.hasSum
  obtain ⟨W, hW⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hdist : |∑ j ∈ W, f j - ∑' j, f j| ≤ ε :=
    Real.dist_eq (∑ j ∈ W, f j) (∑' j, f j) ▸ (hW W le_rfl).le
  exact ⟨W, by linarith [hf.sum_add_tsum_compl (s := W), (abs_le.mp hdist).1]⟩

/-- Tail-summability criterion for total-variation quasilocality on $A$. -/
theorem isTVQuasilocalOn_of_tail_tsum {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    {A : Set (∀ k, Ξ k)} (hsumm : ∀ i, Summable (dobrushinEntryOn π A i))
    (htail : ∀ i (W : Finset I), ∀ η ∈ A, ∀ ζ ∈ A,
      (∀ k ∈ W, η k = ζ k) →
        probTvDist (π i η) (π i ζ) ≤ ∑' j : ↥(W : Set I)ᶜ, dobrushinEntryOn π A i j) :
    IsTVQuasilocalOn π A := fun i _ hε ↦
  let ⟨W, hW⟩ := exists_finset_tsum_compl_le (hsumm i) hε
  ⟨W, fun η hη ζ hζ heq ↦ (htail i W η hη ζ hζ heq).trans hW⟩

/-- On a finite index set $I$, every single-site kernel family is total-variation quasilocal. -/
theorem isTVQuasilocalOn_of_finite (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) [Finite I] : IsTVQuasilocalOn π A := by
  cases nonempty_fintype I; intro _ _ hε; refine ⟨Finset.univ, fun η _ ζ _ heq ↦ ?_⟩
  rw [show η = ζ from funext fun k ↦ heq k (Finset.mem_univ k), probTvDist_self]; exact hε.le
end DobrushinMatrix

/-! ### Non-vacuity and separating witnesses on nontrivial product spaces -/

section Witnesses

private noncomputable def detBoolKernel (f : ℕ → (ℕ → Bool) → Bool) (i : ℕ) :
    Kernel (ℕ → Bool) Bool := (Kernel.id : Kernel (ℕ → Bool) (ℕ → Bool)).map (f i)

private lemma detBoolKernel_apply {f : ℕ → (ℕ → Bool) → Bool} {i : ℕ} (hf : Measurable (f i))
    (ξ : ℕ → Bool) : detBoolKernel f i ξ = Measure.dirac (f i ξ) := by
  rw [detBoolKernel, Kernel.map_apply _ hf ξ, Kernel.id_apply, Measure.map_dirac' hf]

private lemma isMarkov_detBoolKernel {f : ℕ → (ℕ → Bool) → Bool} {i : ℕ} (hf : Measurable (f i)) :
    IsMarkovKernel (detBoolKernel f i) := Kernel.IsMarkovKernel.map _ hf

/-- Nontrivial positive witness for `IsUniformlyLocal` on `ℕ → Bool`. -/
theorem exists_nontrivial_isUniformlyLocal_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ g : (ℕ → Bool) → ℝ, (∃ η ζ, g η ≠ g ζ) ∧ IsUniformlyLocal g := by
  refine ⟨inferInstance, fun ξ ↦ if ξ 0 then 1 else 0, ⟨fun _ ↦ true, fun _ ↦ false, by norm_num⟩,
    isUniformlyLocal_iff.mpr fun _ hε ↦ ⟨{0}, fun η ζ heq ↦ ?_⟩⟩
  rw [heq 0 (Finset.mem_singleton_self 0), sub_self, abs_zero]; exact hε.le

/-- Nontrivial negative witness for `IsUniformlyLocal` on `ℕ → Bool`. -/
theorem exists_nontrivial_not_isUniformlyLocal_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ g : (ℕ → Bool) → ℝ, (∃ M, ∀ ξ, |g ξ| ≤ M) ∧ ¬ IsUniformlyLocal g := by
  classical
  let g : (ℕ → Bool) → ℝ := fun ξ ↦ if ξ = fun _ ↦ true then 1 else 0
  refine ⟨inferInstance, g, ⟨1, fun ξ ↦ by by_cases h : ξ = fun _ ↦ true <;> simp [g, h]⟩,
    fun hloc ↦ ?_⟩
  obtain ⟨W, hW⟩ := isUniformlyLocal_iff.mp hloc (1 / 2) (by norm_num)
  let m := W.sup (fun n ↦ n) + 1
  have hm : m ∉ W := fun hmem ↦ (Nat.lt_succ_self _).not_ge (Finset.le_sup (f := fun n ↦ n) hmem)
  let ζ : ℕ → Bool := updateCoord (fun _ ↦ true) m false
  have heq : ∀ k ∈ W, (fun _ ↦ true) k = ζ k := fun k hk ↦
    (updateCoord_of_ne (ξ := fun _ ↦ true) (x := false) fun (hkm : k = m) ↦ hm (hkm ▸ hk)).symm
  have hζ : ζ ≠ fun _ ↦ true := fun h ↦
    Bool.false_ne_true ((updateCoord_same (fun _ ↦ true) m false).symm.trans (congrFun h m))
  have hbound := hW (fun _ ↦ true) ζ heq
  simp only [g, ↓reduceIte, hζ, sub_zero, abs_one] at hbound; linarith

/-- Simultaneous nontrivial positive witness on `ℕ → Bool` for `IsBoundaryOnlySiteKernel`,
`IsSiteDLRCompatible`, `SatisfiesDobrushin`, and `IsTVQuasilocal`. -/
theorem exists_nontrivial_dlr_dobrushin_quasilocal_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ (π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool) (Q : Measure (ℕ → Bool)),
      (∀ i, IsMarkovKernel (π i)) ∧ IsProbabilityMeasure Q ∧ IsBoundaryOnlySiteKernel π ∧
        IsSiteDLRCompatible π Q ∧ SatisfiesDobrushin π ∧ IsTVQuasilocal π := by
  let π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool := fun _ ↦ Kernel.const (ℕ → Bool) (Measure.dirac true)
  let ξ₀ : ℕ → Bool := fun _ ↦ true
  refine ⟨inferInstance, π, Measure.dirac ξ₀, fun _ ↦ inferInstance, inferInstance,
    fun _ _ _ _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [isSiteDLRCompatible_iff_forall_measurableSet]; intro i E hE
    have hmeas : Measurable fun ξ ↦ π i ξ {x | updateCoord ξ i x ∈ E} :=
      Kernel.measurable_kernel_prodMk_left (hE.preimage (measurable_uncurry_updateCoord i))
    rw [Measure.dirac_apply' _ hE, lintegral_dirac' _ hmeas]
    have hEx : MeasurableSet {x | updateCoord ξ₀ i x ∈ E} :=
      hE.preimage (measurable_updateCoord_right ξ₀ i)
    simp only [π, Kernel.const_apply, Measure.dirac_apply' _ hEx]
    have hmem : true ∈ {x | updateCoord ξ₀ i x ∈ E} ↔ ξ₀ ∈ E := by
      simp [show updateCoord ξ₀ i true = ξ₀ from updateCoord_self ξ₀ i]
    classical rw [Set.indicator_apply, Set.indicator_apply]; simp [hmem]
  · rw [satisfiesDobrushin_iff]
    have hzero : ∀ i j, dobrushinEntry π i j = 0 := fun i j ↦
      le_antisymm (dobrushinEntryOn_le_of_forall le_rfl fun η _ ζ _ _ ↦ by
        rw [show π i η = π i ζ from rfl, probTvDist_self]) (dobrushinEntry_nonneg π i j)
    have hfun : ∀ i, dobrushinEntry π i = 0 := fun i ↦ funext (hzero i)
    simp_rw [hfun]; exact ⟨fun _ ↦ summable_zero, 0, zero_lt_one, fun _ ↦ by simp⟩
  · rw [isTVQuasilocal_iff]; intro i _ hε; refine ⟨∅, fun η ζ _ ↦ ?_⟩
    rw [show π i η = π i ζ from rfl, probTvDist_self]; exact hε.le

/-- Nontrivial negative witness on `ℕ → Bool` for `IsBoundaryOnlySiteKernel`. -/
theorem exists_nontrivial_not_isBoundaryOnlySiteKernel_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool,
      (∀ i, IsMarkovKernel (π i)) ∧ ¬ IsBoundaryOnlySiteKernel π := by
  have hf : ∀ i : ℕ, Measurable fun ξ : ℕ → Bool ↦ ξ i := measurable_pi_apply
  refine ⟨inferInstance, detBoolKernel (fun i ξ ↦ ξ i), fun i ↦ isMarkov_detBoolKernel (hf i),
    fun hπ ↦ ?_⟩
  let ζ : ℕ → Bool := fun _ ↦ false
  let η : ℕ → Bool := updateCoord ζ 0 true
  have heq := hπ 0 η ζ fun _ hk ↦ updateCoord_of_ne hk
  rw [detBoolKernel_apply (hf 0) η, detBoolKernel_apply (hf 0) ζ,
    show η 0 = true from updateCoord_same ζ 0 true] at heq
  have happ := Measure.ext_iff.mp heq {true} (MeasurableSet.singleton true); simp [ζ] at happ

/-- Nontrivial negative witness on `ℕ → Bool` for `IsSiteDLRCompatible`. -/
theorem exists_nontrivial_not_isSiteDLRCompatible_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ (π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool) (Q : Measure (ℕ → Bool)),
      (∀ i, IsMarkovKernel (π i)) ∧ IsProbabilityMeasure Q ∧
        IsBoundaryOnlySiteKernel π ∧ ¬ IsSiteDLRCompatible π Q := by
  let π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool := fun _ ↦ Kernel.const (ℕ → Bool) (Measure.dirac true)
  refine ⟨inferInstance, π, Measure.dirac (fun _ ↦ false), fun _ ↦ inferInstance, inferInstance,
    fun _ _ _ _ ↦ rfl, fun hdlr ↦ ?_⟩
  have hE : MeasurableSet {ξ : ℕ → Bool | ξ 0 = true} :=
    (MeasurableSet.singleton true).preimage
      (measurable_pi_apply 0 : Measurable fun ξ : ℕ → Bool ↦ ξ 0)
  have hev := (isSiteDLRCompatible_iff_forall_measurableSet.mp hdlr) 0 _ hE
  have hmeas : Measurable fun ξ ↦ π 0 ξ {x | updateCoord ξ 0 x ∈ {ξ : ℕ → Bool | ξ 0 = true}} :=
    Kernel.measurable_kernel_prodMk_left (hE.preimage (measurable_uncurry_updateCoord 0))
  rw [Measure.dirac_apply' _ hE, lintegral_dirac' _ hmeas] at hev; simp [π] at hev

/-- Nontrivial negative witness on `ℕ → Bool` for `SatisfiesDobrushin`. -/
theorem exists_nontrivial_not_satisfiesDobrushin_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool,
      (∀ i, IsMarkovKernel (π i)) ∧ IsBoundaryOnlySiteKernel π ∧ ¬ SatisfiesDobrushin π := by
  have hf : ∀ i : ℕ, Measurable fun ξ : ℕ → Bool ↦ ξ (i + 1) := fun i ↦ measurable_pi_apply (i + 1)
  let π := detBoolKernel fun i ξ ↦ ξ (i + 1)
  have hM : ∀ i, IsMarkovKernel (π i) := fun i ↦ isMarkov_detBoolKernel (hf i)
  refine ⟨inferInstance, π, hM, fun i η ζ heq ↦ ?_, fun hdob ↦ ?_⟩
  · rw [detBoolKernel_apply (hf i) η, detBoolKernel_apply (hf i) ζ,
      heq (i + 1) (Nat.succ_ne_self i)]
  · rw [satisfiesDobrushin_iff] at hdob; rcases hdob with ⟨hsumm, c, hc1, hrow⟩
    have : IsMarkovKernel (π 0) := hM 0
    let ζ : ℕ → Bool := fun _ ↦ false
    let η : ℕ → Bool := updateCoord ζ 1 true
    have htv1 : probTvDist (π 0 η) (π 0 ζ) = 1 := by
      rw [detBoolKernel_apply (hf 0) η, detBoolKernel_apply (hf 0) ζ,
        show η 1 = true from updateCoord_same ζ 1 true, probTvDist_dirac_left]; simp [ζ]
    have hle1 : 1 ≤ dobrushinEntry π 0 1 :=
      htv1 ▸ probTvDist_le_dobrushinEntry π 0 1 fun _ hk ↦ updateCoord_of_ne hk
    have hle_sum : dobrushinEntry π 0 1 ≤ ∑' j, dobrushinEntry π 0 j :=
      (hsumm 0).le_tsum 1 fun j _ ↦ dobrushinEntry_nonneg π 0 j
    exact (hle1.trans (hle_sum.trans (hrow 0))).not_gt hc1

/-- Nontrivial negative witness on `ℕ → Bool` for `IsTVQuasilocal`. -/
theorem exists_nontrivial_not_isTVQuasilocal_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ π : ∀ _ : ℕ, Kernel (ℕ → Bool) Bool,
      (∀ i, IsMarkovKernel (π i)) ∧ IsBoundaryOnlySiteKernel π ∧ ¬ IsTVQuasilocal π := by
  let S : ℕ → Set (ℕ → Bool) := fun i ↦ ⋂ k : {k : ℕ // k ≠ i}, {ξ : ℕ → Bool | ξ k.val = true}
  have hS : ∀ i, MeasurableSet (S i) := fun i ↦ MeasurableSet.iInter fun k ↦
    (MeasurableSet.singleton true).preimage
      (measurable_pi_apply k.val : Measurable fun ξ : ℕ → Bool ↦ ξ k.val)
  let f : ℕ → (ℕ → Bool) → Bool := fun i ↦ (fun n : ℕ ↦ n == 1) ∘ (S i).indicator fun _ ↦ 1
  have hf : ∀ i, Measurable (f i) := fun i ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ n == 1)).comp (measurable_const.indicator (hS i))
  let π := detBoolKernel f
  refine ⟨inferInstance, π, fun i ↦ isMarkov_detBoolKernel (hf i), ?_, fun hql ↦ ?_⟩
  · intro i η ζ heq
    have hmem : η ∈ S i ↔ ζ ∈ S i := by
      simp only [S, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h k ↦ heq k.val k.property ▸ h k, fun h k ↦ (heq k.val k.property).symm ▸ h k⟩
    have hfeq : f i η = f i ζ := by by_cases h : η ∈ S i <;> simp [f, h, hmem.mp, mt hmem.mpr]
    rw [detBoolKernel_apply (hf i) η, detBoolKernel_apply (hf i) ζ, hfeq]
  · obtain ⟨W, hW⟩ := isTVQuasilocal_iff.mp hql 0 (1 / 2) (by norm_num)
    let m := W.sup (fun n ↦ n) + 1
    have hmW : m ∉ W := fun hmem ↦ (Nat.lt_succ_self _).not_ge (Finset.le_sup (f := fun n ↦ n) hmem)
    let ζ : ℕ → Bool := updateCoord (fun _ ↦ true) m false
    have heq : ∀ k ∈ W, (fun _ ↦ true) k = ζ k := fun k hk ↦
      (updateCoord_of_ne (ξ := fun _ ↦ true) (x := false) fun (hkm : k = m) ↦ hmW (hkm ▸ hk)).symm
    have hζS : ζ ∉ S 0 := fun h ↦ by
      have hm_true := mem_iInter.mp h ⟨m, Nat.succ_ne_zero _⟩; simp [ζ] at hm_true
    have htv1 : probTvDist (π 0 fun _ ↦ true) (π 0 ζ) = 1 := by
      rw [detBoolKernel_apply (hf 0), detBoolKernel_apply (hf 0)]
      simp [f, show (fun _ : ℕ ↦ true) ∈ S 0 by simp [S], hζS]
    linarith [hW (fun _ ↦ true) ζ heq]

/-- Simultaneous nontrivial positive witness on `ℕ → Bool` for `IsBoundaryOnlyVolKernel` and
`IsVolDLRCompatible`. -/
theorem exists_nontrivial_vol_dlr_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool)) (Q : Measure (ℕ → Bool)),
        (∀ Γ, IsMarkovKernel (γ Γ)) ∧ IsProbabilityMeasure Q ∧
          IsBoundaryOnlyVolKernel γ ∧ IsVolDLRCompatible γ Q := by
  let ξ₀ : ℕ → Bool := fun _ ↦ true
  let γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool) :=
    fun _ ↦ Kernel.const (ℕ → Bool) (Measure.dirac ξ₀)
  refine ⟨inferInstance, γ, Measure.dirac ξ₀, fun _ ↦ inferInstance, inferInstance,
    fun _ _ _ _ ↦ rfl, fun Γ g hg _ ↦ ?_⟩
  have h1 : ∀ ξ, ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(γ Γ ξ) = g (spliceConfig Γ ξ₀ ξ) := fun ξ ↦ by
    simp only [γ, Kernel.const_apply]
    exact integral_dirac' _ ξ₀
      (hg.comp ((measurable_uncurry_spliceConfig Γ).comp
        (measurable_id.prodMk measurable_const))).stronglyMeasurable
  simp_rw [h1]
  rw [integral_dirac' g ξ₀ hg.stronglyMeasurable,
    integral_dirac' (fun ξ ↦ g (spliceConfig Γ ξ₀ ξ)) ξ₀
      (hg.comp ((measurable_uncurry_spliceConfig Γ).comp
        (measurable_const.prodMk measurable_id))).stronglyMeasurable,
    spliceConfig_self]

/-- Nontrivial negative witness on `ℕ → Bool` for `IsBoundaryOnlyVolKernel`. -/
theorem exists_nontrivial_not_isBoundaryOnlyVolKernel_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool),
      (∀ Γ, IsMarkovKernel (γ Γ)) ∧ ¬ IsBoundaryOnlyVolKernel γ := by
  let γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool) := fun _ ↦ Kernel.id
  refine ⟨inferInstance, γ, fun _ ↦ inferInstance, fun hγ ↦ ?_⟩
  let ζ : ℕ → Bool := fun _ ↦ false
  let η : ℕ → Bool := updateCoord ζ 0 true
  have heq := hγ {0} η ζ fun k hk ↦ updateCoord_of_ne (by simpa using hk)
  simp only [γ, Kernel.id_apply] at heq
  have hE : MeasurableSet {ξ : ℕ → Bool | ξ 0 = true} :=
    (MeasurableSet.singleton true).preimage (measurable_pi_apply 0)
  have happ := Measure.ext_iff.mp heq _ hE
  rw [Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE] at happ
  simp [η, ζ] at happ

/-- Nontrivial negative witness on `ℕ → Bool` for `IsVolDLRCompatible`. -/
theorem exists_nontrivial_not_isVolDLRCompatible_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool)) (Q : Measure (ℕ → Bool)),
        (∀ Γ, IsMarkovKernel (γ Γ)) ∧ IsProbabilityMeasure Q ∧
          IsBoundaryOnlyVolKernel γ ∧ ¬ IsVolDLRCompatible γ Q := by
  let ξ₀ : ℕ → Bool := fun _ ↦ true
  let γ : Finset ℕ → Kernel (ℕ → Bool) (ℕ → Bool) :=
    fun _ ↦ Kernel.const (ℕ → Bool) (Measure.dirac ξ₀)
  refine ⟨inferInstance, γ, Measure.dirac (fun _ ↦ false), fun _ ↦ inferInstance, inferInstance,
    fun _ _ _ _ ↦ rfl, fun hvol ↦ ?_⟩
  let g : (ℕ → Bool) → ℝ := fun ξ ↦ if ξ 0 then 1 else 0
  have hg : Measurable g :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply 0)
  have hb : ∃ M, ∀ ξ, |g ξ| ≤ M := ⟨1, fun ξ ↦ by by_cases h : ξ 0 <;> simp [g, h]⟩
  have hid := hvol {0} g hg hb
  have h1 : ∀ ξ, ∫ ξ', g (spliceConfig {0} ξ' ξ) ∂(γ {0} ξ) = g (spliceConfig {0} ξ₀ ξ) :=
    fun ξ ↦ by
      simp only [γ, Kernel.const_apply]
      exact integral_dirac' _ ξ₀
        (hg.comp ((measurable_uncurry_spliceConfig {0}).comp
          (measurable_id.prodMk measurable_const))).stronglyMeasurable
  simp_rw [h1] at hid
  rw [integral_dirac' g (fun _ ↦ false) hg.stronglyMeasurable,
    integral_dirac' (fun ξ ↦ g (spliceConfig {0} ξ₀ ξ)) (fun _ ↦ false)
      (hg.comp ((measurable_uncurry_spliceConfig {0}).comp
        ((measurable_const (a := ξ₀)).prodMk measurable_id))).stronglyMeasurable] at hid
  simp [g, ξ₀] at hid

end Witnesses

end ProbabilityTheory
