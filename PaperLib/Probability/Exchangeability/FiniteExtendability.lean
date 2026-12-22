module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic

import TauCeti.Probability.Exchangeability.ExchangeableAtMonotone
import TauCeti.Probability.Exchangeability.L2.Covariance
import TauCeti.Probability.Moments.Mixture

/-!
# Finite Exchangeable Correlation Bounds, Extendability, and Urn Laws

This module develops finite permutation symmetry and finite-horizon $N$-extendability for tuple
laws, establishes the sharp negative-correlation inequality and zero-variance sum rigidity for
finite $n$-exchangeable real-valued processes, derives the correlation obstruction to
$N$-extendability together with covariance nonnegativity for infinitely extendable and contractable
processes and the conditional-mean variance formula for conditionally independent and identically
distributed processes, and proves strict separation of the finite extendability and exchangeability
hierarchies at every horizon $N \ge 2$ via single-ball urn laws:

1. **Symmetric tuple laws, $N$-extendability, and single-ball urn models**:
   `PaperLib.ProbabilityTheory.IsSymmetricTupleLaw`,
   `PaperLib.ProbabilityTheory.IsExtendableTupleLaw`,
   `PaperLib.ProbabilityTheory.singleBallUrnVec`, `PaperLib.ProbabilityTheory.singleBallUrnLaw`,
   `PaperLib.ProbabilityTheory.singleBallUrnMarginal`,
   `PaperLib.ProbabilityTheory.singleBallUrnProcess`, with closure properties, injective coordinate
   restriction, downward monotonicity, and prefix-law bridges to
   `TauCeti.Probability.ExchangeableAt` and `TauCeti.Probability.Exchangeable`.
2. **Finite exchangeable covariance identity, sharp bounds, and zero-sum rigidity**:
   finite-horizon moment uniformity, exact prefix-sum variance
   `n * Var[X 0; μ] + n * (n - 1) * cov[X 0, X 1; μ]`, sharp two-sided correlation bounds
   `-(Var[X 0; μ] / (n - 1)) ≤ cov[X 0, X 1; μ] ≤ Var[X 0; μ]`, and the three-way `List.TFAE`
   characterizing saturation of the lower bound by zero sum variance and almost-sure constancy.
3. **Extendability correlation obstruction, infinite covariance positivity, and total covariance**:
   the $N$-extendability lower bound `-(Var[X 0; μ] / (N - 1)) ≤ cov[X 0, X 1; μ]`, asymptotic and
   contractable/exchangeable covariance nonnegativity, and the conditional-mean identity
   `cov[X i, X j; μ] = Var[condDirectingMean ν; μ]` for conditionally i.i.d. sequences.
4. **Strict separation of the finite extendability and exchangeability hierarchies**:
   exact moments of `PaperLib.ProbabilityTheory.singleBallUrnLaw`, non-$(N + 1)$-extendability of
   every $m$-marginal ($2 \le m \le N$), and process-level separation of $N$-exchangeability from
   $(N + 1)$-exchangeability, contractability, and infinite exchangeability.

## Main declarations

* `PaperLib.ProbabilityTheory.IsSymmetricTupleLaw`,
  `PaperLib.ProbabilityTheory.IsExtendableTupleLaw`
* `PaperLib.ProbabilityTheory.singleBallUrnVec`, `PaperLib.ProbabilityTheory.singleBallUrnLaw`,
  `PaperLib.ProbabilityTheory.singleBallUrnMarginal`,
  `PaperLib.ProbabilityTheory.singleBallUrnProcess`
* `PaperLib.ProbabilityTheory.ExchangeableAt.variance_sum_range`,
  `PaperLib.ProbabilityTheory.ExchangeableAt.neg_variance_div_sub_one_le_covariance`,
  `PaperLib.ProbabilityTheory.ExchangeableAt.covariance_le_variance`,
  `PaperLib.ProbabilityTheory.ExchangeableAt.zero_variance_sum_tfae`
* `PaperLib.ProbabilityTheory.neg_variance_div_sub_one_le_covariance_of_isExtendableTupleLaw`,
  `PaperLib.ProbabilityTheory.covariance_nonneg_of_frequently_isExtendableTupleLaw`
* `PaperLib.ProbabilityTheory.Contractable.covariance_nonneg_of_ne`,
  `PaperLib.ProbabilityTheory.Exchangeable.covariance_nonneg_of_ne`
* `PaperLib.ProbabilityTheory.condDirectingMean`,
  `PaperLib.ProbabilityTheory.ConditionallyIIDWith.memLp_condDirectingMean`,
  `PaperLib.ProbabilityTheory.ConditionallyIIDWith.integral_condDirectingMean`,
  `PaperLib.ProbabilityTheory.ConditionallyIIDWith.covariance_eq_variance_condDirectingMean`
* `PaperLib.ProbabilityTheory.variance_coord_singleBallUrnLaw`,
  `PaperLib.ProbabilityTheory.covariance_coord_singleBallUrnLaw_of_ne`,
  `PaperLib.ProbabilityTheory.not_isExtendableTupleLaw_singleBallUrnMarginal_succ`,
  `PaperLib.ProbabilityTheory.not_exchangeableAt_singleBallUrnProcess_succ`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal Topology

/-! ### Permutation-symmetric tuple laws, finite $N$-extendability, and single-ball urns -/

namespace PaperLib.ProbabilityTheory

section SymmetricAndExtendable

variable {α : Type*} [MeasurableSpace α]

/-- A measure `ρ` on `Fin n → α` is a permutation-symmetric tuple law if pushing `ρ` forward along
every coordinate permutation `x ↦ (i ↦ x (σ i))` leaves `ρ` unchanged. -/
@[expose] def IsSymmetricTupleLaw {n : ℕ} (ρ : Measure (Fin n → α)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ρ.map (fun x i ↦ x (σ i)) = ρ

/-- Definitional unfolding of `IsSymmetricTupleLaw ρ` into invariance under all permutations
`σ : Equiv.Perm (Fin n)`. -/
@[grind =]
theorem isSymmetricTupleLaw_iff {n : ℕ} {ρ : Measure (Fin n → α)} :
    IsSymmetricTupleLaw ρ ↔
      ∀ σ : Equiv.Perm (Fin n), ρ.map (fun (x : Fin n → α) i ↦ x (σ i)) = ρ :=
  Iff.rfl

/-- The zero measure on `Fin n → α` is permutation-symmetric. -/
@[simp]
theorem isSymmetricTupleLaw_zero (n : ℕ) : IsSymmetricTupleLaw (0 : Measure (Fin n → α)) :=
  fun _ ↦ by simp

/-- Permutation symmetry of tuple laws is preserved under scalar multiplication. -/
theorem IsSymmetricTupleLaw.smul {n : ℕ} {ρ : Measure (Fin n → α)}
    (hρ : IsSymmetricTupleLaw ρ) (c : ℝ≥0∞) : IsSymmetricTupleLaw (c • ρ) := fun σ ↦ by
  rw [Measure.map_smul c (Measurable.of_eval fun i ↦ measurable_pi_apply (a := σ i)).aemeasurable,
    hρ σ]

/-- Permutation symmetry of tuple laws is preserved under measure addition. -/
theorem IsSymmetricTupleLaw.add {n : ℕ} {ρ₁ ρ₂ : Measure (Fin n → α)}
    (h₁ : IsSymmetricTupleLaw ρ₁) (h₂ : IsSymmetricTupleLaw ρ₂) :
    IsSymmetricTupleLaw (ρ₁ + ρ₂) := fun σ ↦ by
  rw [Measure.map_add _ _ (Measurable.of_eval fun i ↦ measurable_pi_apply (a := σ i)), h₁ σ, h₂ σ]

/-- A Dirac point mass concentrated at a constant tuple `fun _ ↦ a` is permutation-symmetric. -/
theorem isSymmetricTupleLaw_dirac_const {n : ℕ} (a : α) :
    IsSymmetricTupleLaw (Measure.dirac (fun _ : Fin n ↦ a)) := fun σ ↦
  Measure.map_dirac' (f := fun (x : Fin n → α) i ↦ x (σ i))
    (Measurable.of_eval fun i ↦ measurable_pi_apply (a := σ i)) (fun _ ↦ a)

/-- Any homogeneous finite product of a $\sigma$-finite measure is permutation-symmetric. -/
theorem isSymmetricTupleLaw_pi {n : ℕ} (ν : Measure α) [SigmaFinite ν] :
    IsSymmetricTupleLaw (Measure.pi fun _ : Fin n ↦ ν) := by
  intro σ
  have hfun : (fun x : Fin n → α ↦ fun i : Fin n ↦ x (σ i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) σ.symm) := by
    funext x i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [hfun]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) σ.symm).map_eq

/-- Selecting coordinates along an injection `k : Fin m → Fin n` preserves permutation symmetry of
tuple laws. -/
theorem IsSymmetricTupleLaw.map_comp_injective {m n : ℕ} {ρ : Measure (Fin n → α)}
    (hρ : IsSymmetricTupleLaw ρ) {k : Fin m → Fin n} (hk : Function.Injective k) :
    IsSymmetricTupleLaw (ρ.map (fun x (i : Fin m) ↦ x (k i))) := by
  intro τ
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair k (k ∘ τ) hk (hk.comp τ.injective)
  have hm1 : Measurable (fun x : Fin m → α ↦ fun i : Fin m ↦ x (τ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (a := τ i)
  have hm2 : Measurable (fun x : Fin n → α ↦ fun i : Fin m ↦ x (k i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (a := k i)
  have hm3 : Measurable (fun x : Fin n → α ↦ fun i : Fin n ↦ x (σ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (a := σ i)
  have hcomp : ((fun x : Fin m → α ↦ fun i : Fin m ↦ x (τ i)) ∘
      (fun x : Fin n → α ↦ fun i : Fin m ↦ x (k i))) =
      ((fun x : Fin n → α ↦ fun i : Fin m ↦ x (k i)) ∘
      (fun x : Fin n → α ↦ fun i : Fin n ↦ x (σ i))) := by
    funext x i; simp [Function.comp_apply, hσ i]
  rw [Measure.map_map hm1 hm2, hcomp, ← Measure.map_map hm2 hm3, hρ σ]

/-- Restricting a permutation-symmetric tuple law on `Fin n → α` to its initial `m ≤ n` coordinates
yields a permutation-symmetric tuple law on `Fin m → α`. -/
theorem IsSymmetricTupleLaw.map_castLE {m n : ℕ} {ρ : Measure (Fin n → α)}
    (hρ : IsSymmetricTupleLaw ρ) (hmn : m ≤ n) :
    IsSymmetricTupleLaw (ρ.map (fun x (i : Fin m) ↦ x (i.castLE hmn))) :=
  hρ.map_comp_injective (Fin.castLE_injective hmn)

/-- A process `X` with almost-everywhere measurable coordinates up to `n` is $n$-exchangeable
under `μ` if and only if its `n`-prefix law `prefixLaw μ X n` is permutation-symmetric. -/
theorem exchangeableAt_iff_isSymmetricTupleLaw_prefixLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    ExchangeableAt μ X n ↔ IsSymmetricTupleLaw (prefixLaw μ X n) := by
  rw [isSymmetricTupleLaw_iff]
  refine forall_congr' fun σ ↦ ?_
  rw [prefixLaw_def, map_blockLaw_reindex μ (fun i : Fin n ↦ i.val) σ hX]
  rfl

/-- A measure `ν` on `Fin m → α` is $N$-extendable if `m ≤ N` and `ν` is the initial $m$-coordinate
marginal of a permutation-symmetric tuple law `ρ` on `Fin N → α`. -/
@[expose] def IsExtendableTupleLaw {m : ℕ} (ν : Measure (Fin m → α)) (N : ℕ) : Prop :=
  ∃ (hmN : m ≤ N) (ρ : Measure (Fin N → α)),
    IsSymmetricTupleLaw ρ ∧ ρ.map (fun (x : Fin N → α) (i : Fin m) ↦ x (i.castLE hmN)) = ν

/-- Definitional unfolding of `IsExtendableTupleLaw ν N`. -/
@[grind =]
theorem isExtendableTupleLaw_iff {m : ℕ} {ν : Measure (Fin m → α)} {N : ℕ} :
    IsExtendableTupleLaw ν N ↔
      ∃ (hmN : m ≤ N) (ρ : Measure (Fin N → α)),
        IsSymmetricTupleLaw ρ ∧
          ρ.map (fun (x : Fin N → α) (i : Fin m) ↦ x (i.castLE hmN)) = ν :=
  Iff.rfl

/-- Every $N$-extendable tuple law on `Fin m → α` satisfies `m ≤ N`. -/
theorem IsExtendableTupleLaw.le {m N : ℕ} {ν : Measure (Fin m → α)}
    (h : IsExtendableTupleLaw ν N) : m ≤ N :=
  h.choose

/-- Downward monotonicity of finite extendability: if `m ≤ N₁ ≤ N₂` and `ν` is $N₂$-extendable,
then `ν` is $N₁$-extendable. -/
theorem IsExtendableTupleLaw.mono {m N₁ N₂ : ℕ} {ν : Measure (Fin m → α)}
    (h : IsExtendableTupleLaw ν N₂) (hmN₁ : m ≤ N₁) (hN₁₂ : N₁ ≤ N₂) :
    IsExtendableTupleLaw ν N₁ := by
  rcases h with ⟨_, ρ, hρ, rfl⟩
  refine ⟨hmN₁, ρ.map (fun (x : Fin N₂ → α) (i : Fin N₁) ↦ x (i.castLE hN₁₂)),
    hρ.map_castLE hN₁₂, ?_⟩
  rw [Measure.map_map
    (Measurable.of_eval fun i ↦ measurable_pi_apply (a := i.castLE hmN₁))
    (Measurable.of_eval fun i ↦ measurable_pi_apply (a := i.castLE hN₁₂))]
  rfl

/-- A measure `ν` on `Fin m → α` is $m$-extendable if and only if it is permutation-symmetric. -/
@[simp]
theorem isExtendableTupleLaw_self_iff {m : ℕ} {ν : Measure (Fin m → α)} :
    IsExtendableTupleLaw ν m ↔ IsSymmetricTupleLaw ν := by
  constructor
  · rintro ⟨hm, ρ, hρ, rfl⟩
    have hid : (fun (x : Fin m → α) (i : Fin m) ↦ x (i.castLE hm)) = id := by funext x i; simp
    rwa [hid, Measure.map_id]
  · intro hν
    refine ⟨le_rfl, ν, hν, ?_⟩
    have hid : (fun (x : Fin m → α) (i : Fin m) ↦ x (i.castLE le_rfl)) = id := by funext x i; simp
    rw [hid, Measure.map_id]

/-- Every $N$-extendable tuple law on `Fin m → α` is permutation-symmetric. -/
theorem IsExtendableTupleLaw.isSymmetricTupleLaw {m N : ℕ} {ν : Measure (Fin m → α)}
    (h : IsExtendableTupleLaw ν N) : IsSymmetricTupleLaw ν :=
  isExtendableTupleLaw_self_iff.mp (h.mono le_rfl h.le)

/-- For an $N$-exchangeable process with almost-everywhere measurable coordinates up to `N`, every
shorter prefix law of length `m ≤ N` is $N$-extendable. -/
theorem ExchangeableAt.isExtendableTupleLaw_prefixLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α} {m N : ℕ}
    (h : ExchangeableAt μ X N) (hmN : m ≤ N)
    (hX : ∀ i : Fin N, AEMeasurable (X i.val) μ) :
    IsExtendableTupleLaw (prefixLaw μ X m) N :=
  ⟨hmN, prefixLaw μ X N, (exchangeableAt_iff_isSymmetricTupleLaw_prefixLaw hX).mp h,
    map_prefixLaw_castLE μ hmN hX⟩

/-- Every infinitely exchangeable process with almost-everywhere measurable coordinates has
$N$-extendable $m$-prefix laws for all `N ≥ m`. -/
theorem Exchangeable.isExtendableTupleLaw_prefixLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α} {m N : ℕ}
    (h : Exchangeable μ X) (hmN : m ≤ N)
    (hX : ∀ i : ℕ, AEMeasurable (X i) μ) :
    IsExtendableTupleLaw (prefixLaw μ X m) N :=
  ExchangeableAt.isExtendableTupleLaw_prefixLaw (h N) hmN (fun i ↦ hX i.val)

end SymmetricAndExtendable

section SingleBallUrnDefs

/-- The indicator vector `e^{(N, u)} : Fin N → ℝ` placing `1` in slot `u` and `0` elsewhere. -/
@[expose] def singleBallUrnVec (N : ℕ) (u i : Fin N) : ℝ :=
  if i = u then 1 else 0

/-- Coordinatewise evaluation of `singleBallUrnVec N u` at slot `i`. -/
@[simp, grind =]
theorem singleBallUrnVec_apply (N : ℕ) (u i : Fin N) :
    singleBallUrnVec N u i = if i = u then 1 else 0 :=
  rfl

/-- The single-ball urn tuple law `ϒ_N` on `Fin N → ℝ`, defined as the pushforward of the discrete
uniform law on `Fin N` along `singleBallUrnVec N`. -/
@[expose] def singleBallUrnLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  (uniformOn (Set.univ : Set (Fin N))).map (singleBallUrnVec N)

/-- Definitional expansion of `singleBallUrnLaw N`. -/
theorem singleBallUrnLaw_def (N : ℕ) :
    singleBallUrnLaw N = (uniformOn (Set.univ : Set (Fin N))).map (singleBallUrnVec N) :=
  rfl

/-- For `N ≠ 0`, `singleBallUrnLaw N` is a probability measure on `Fin N → ℝ`. -/
scoped instance isProbabilityMeasure_singleBallUrnLaw (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (singleBallUrnLaw N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [singleBallUrnLaw_def]; infer_instance

/-- The single-ball urn law `singleBallUrnLaw N` is permutation-symmetric on `Fin N → ℝ`. -/
theorem isSymmetricTupleLaw_singleBallUrnLaw (N : ℕ) :
    IsSymmetricTupleLaw (singleBallUrnLaw N) := by
  intro σ
  rw [singleBallUrnLaw_def, Measure.map_map
    (Measurable.of_eval fun i ↦ measurable_pi_apply (a := σ i)) (measurable_of_countable _)]
  have hcomp : ((fun x : Fin N → ℝ ↦ fun i : Fin N ↦ x (σ i)) ∘ singleBallUrnVec N) =
      (singleBallUrnVec N ∘ ⇑σ.symm) := by
    funext u i; simp [Function.comp_apply, singleBallUrnVec, σ.eq_symm_apply]
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hunif : (uniformOn (Set.univ : Set (Fin N))).map ⇑σ.symm =
      uniformOn (Set.univ : Set (Fin N)) := by
    apply Measure.ext_iff_singleton.mpr fun u ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u)]
    have hpre : (⇑σ.symm ⁻¹' {u}) = {σ u} := by ext v; simp [σ.symm_apply_eq]
    simp [hpre, uniformOn, cond_apply]
  rw [hunif]

/-- The $m$-coordinate marginal `ϒ_{m, N}` of `singleBallUrnLaw N` on `Fin m → ℝ` for `m ≤ N`. -/
@[expose] def singleBallUrnMarginal (m N : ℕ) (hmN : m ≤ N) : Measure (Fin m → ℝ) :=
  (singleBallUrnLaw N).map (fun x (i : Fin m) ↦ x (i.castLE hmN))

/-- Definitional expansion of `singleBallUrnMarginal m N hmN`. -/
theorem singleBallUrnMarginal_def (m N : ℕ) (hmN : m ≤ N) :
    singleBallUrnMarginal m N hmN =
      (singleBallUrnLaw N).map (fun x (i : Fin m) ↦ x (i.castLE hmN)) :=
  rfl

/-- For `N ≠ 0` and `m ≤ N`, `singleBallUrnMarginal m N hmN` is a probability measure. -/
scoped instance isProbabilityMeasure_singleBallUrnMarginal (m N : ℕ) [NeZero N] (hmN : m ≤ N) :
    IsProbabilityMeasure (singleBallUrnMarginal m N hmN) := by
  rw [singleBallUrnMarginal_def]; infer_instance

/-- The $m$-coordinate marginal `singleBallUrnMarginal m N hmN` is $N$-extendable. -/
theorem isExtendableTupleLaw_singleBallUrnMarginal (m N : ℕ) (hmN : m ≤ N) :
    IsExtendableTupleLaw (singleBallUrnMarginal m N hmN) N :=
  ⟨hmN, singleBallUrnLaw N, isSymmetricTupleLaw_singleBallUrnLaw N, rfl⟩

/-- The $m$-coordinate marginal `singleBallUrnMarginal m N hmN` is permutation-symmetric. -/
theorem isSymmetricTupleLaw_singleBallUrnMarginal (m N : ℕ) (hmN : m ≤ N) :
    IsSymmetricTupleLaw (singleBallUrnMarginal m N hmN) :=
  (isExtendableTupleLaw_singleBallUrnMarginal m N hmN).isSymmetricTupleLaw

/-- The zero-padded single-ball urn process `Z^{(N)} : ℕ → (Fin N → ℝ) → ℝ` reading coordinate `k`
for `k < N` and returning `0` for `k ≥ N`. -/
@[expose] def singleBallUrnProcess (N : ℕ) (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  if hk : k < N then x ⟨k, hk⟩ else 0

/-- Evaluation of `singleBallUrnProcess N` at time `k` and state `x`. -/
@[simp 900, grind =]
theorem singleBallUrnProcess_apply (N : ℕ) (k : ℕ) (x : Fin N → ℝ) :
    singleBallUrnProcess N k x = if hk : k < N then x ⟨k, hk⟩ else 0 :=
  rfl

/-- For `k < N`, `singleBallUrnProcess N k x` reads coordinate `⟨k, hk⟩` of `x`. -/
theorem singleBallUrnProcess_of_lt {N k : ℕ} (hk : k < N) (x : Fin N → ℝ) :
    singleBallUrnProcess N k x = x ⟨k, hk⟩ :=
  dite_eq_left hk

/-- For `N ≤ k`, `singleBallUrnProcess N k x` vanishes identically. -/
theorem singleBallUrnProcess_of_ge {N k : ℕ} (hk : N ≤ k) (x : Fin N → ℝ) :
    singleBallUrnProcess N k x = 0 :=
  dite_eq_right (Nat.not_lt.mpr hk)

/-- Every coordinate of `singleBallUrnProcess N` is measurable on `Fin N → ℝ`. -/
@[fun_prop]
theorem measurable_singleBallUrnProcess (N k : ℕ) :
    Measurable (singleBallUrnProcess N k) := by
  by_cases hk : k < N
  · have h : singleBallUrnProcess N k = fun x : Fin N → ℝ ↦ x ⟨k, hk⟩ :=
      funext fun x ↦ singleBallUrnProcess_of_lt hk x
    rw [h]
    exact measurable_pi_apply (a := (⟨k, hk⟩ : Fin N))
  · have h : singleBallUrnProcess N k = fun _ : Fin N → ℝ ↦ (0 : ℝ) :=
      funext fun x ↦ singleBallUrnProcess_of_ge (Nat.le_of_not_lt hk) x
    rw [h]
    exact measurable_const

end SingleBallUrnDefs

/-! ### Finite exchangeable covariance identity, sharp bounds, and zero-sum rigidity -/

section FiniteExchangeableMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coordinates within the horizon of an `n`-exchangeable process are identically distributed. -/
theorem ExchangeableAt.identDistrib_coord {α : Type*} [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : ExchangeableAt μ X n) (hmeas : ∀ k : Fin n, AEMeasurable (X k.val) μ)
    {i j : Fin n} :
    IdentDistrib (X i.val) (X j.val) μ μ where
  aemeasurable_fst := hmeas i
  aemeasurable_snd := hmeas j
  map_eq := by
    have hi := hX.blockLaw_eq_prefixLaw_of_injective (fun _ : Fin 1 ↦ i)
      (fun a b _ ↦ Subsingleton.elim a b) hmeas
    have hj := hX.blockLaw_eq_prefixLaw_of_injective (fun _ : Fin 1 ↦ j)
      (fun a b _ ↦ Subsingleton.elim a b) hmeas
    have hbij := congrArg (Measure.map (fun x : Fin 1 → α ↦ x 0)) (hi.trans hj.symm)
    rwa [blockLaw_def, blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply (a := (0 : Fin 1))).aemeasurable
        (AEMeasurable.of_eval fun _ ↦ hmeas i),
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply (a := (0 : Fin 1))).aemeasurable
        (AEMeasurable.of_eval fun _ ↦ hmeas j)] at hbij

/-- Ordered pairs of distinct coordinates within the horizon of an `n`-exchangeable process are
identically distributed. -/
theorem ExchangeableAt.identDistrib_pair_of_ne {α : Type*} [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : ExchangeableAt μ X n) (hmeas : ∀ k : Fin n, AEMeasurable (X k.val) μ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    IdentDistrib (fun ω ↦ (X i.val ω, X j.val ω)) (fun ω ↦ (X k.val ω, X l.val ω)) μ μ where
  aemeasurable_fst := (hmeas i).prodMk (hmeas j)
  aemeasurable_snd := (hmeas k).prodMk (hmeas l)
  map_eq := by
    have hinj1 : Function.Injective ![i, j] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hinj2 : Function.Injective ![k, l] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have h1 := hX.blockLaw_eq_prefixLaw_of_injective ![i, j] hinj1 hmeas
    have h2 := hX.blockLaw_eq_prefixLaw_of_injective ![k, l] hinj2 hmeas
    let F : (Fin 2 → α) → α × α := fun x ↦ (x 0, x 1)
    have hF : Measurable F :=
      (measurable_pi_apply (a := (0 : Fin 2))).prodMk (measurable_pi_apply (a := (1 : Fin 2)))
    have hbij := congrArg (Measure.map F) (h1.trans h2.symm)
    rwa [blockLaw_def, blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
        (AEMeasurable.of_eval fun r ↦ hmeas (![i, j] r)),
      AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
        (AEMeasurable.of_eval fun r ↦ hmeas (![k, l] r))] at hbij

/-- Coordinates within the horizon of an `n`-exchangeable Banach-valued process share a common
Bochner expectation. -/
theorem ExchangeableAt.integral_coord_eq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    {μ : Measure Ω} {Z : ℕ → Ω → E} {n : ℕ}
    (hZ : ExchangeableAt μ Z n) (hmeas : ∀ k : Fin n, AEMeasurable (Z k.val) μ)
    (i j : Fin n) : μ[Z i.val] = μ[Z j.val] :=
  (ExchangeableAt.identDistrib_coord hZ hmeas).integral_eq

/-- Coordinates within the horizon of an `n`-exchangeable real-valued process share a common
variance. -/
theorem ExchangeableAt.variance_coord_eq {μ : Measure Ω} {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ExchangeableAt μ X n) (hmeas : ∀ k : Fin n, AEMeasurable (X k.val) μ)
    (i j : Fin n) : Var[X i.val; μ] = Var[X j.val; μ] :=
  (ExchangeableAt.identDistrib_coord hX hmeas).variance_eq

/-- Distinct coordinate pairs within the horizon of an `n`-exchangeable real-valued process share a
common covariance. -/
theorem ExchangeableAt.covariance_eq_of_ne {μ : Measure Ω} {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ExchangeableAt μ X n) (hmeas : ∀ k : Fin n, AEMeasurable (X k.val) μ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    cov[X i.val, X j.val; μ] = cov[X k.val, X l.val; μ] := by
  let F : Ω → ℝ × ℝ := fun ω ↦ (X i.val ω, X j.val ω)
  let G : Ω → ℝ × ℝ := fun ω ↦ (X k.val ω, X l.val ω)
  have hpair : IdentDistrib F G μ μ := ExchangeableAt.identDistrib_pair_of_ne hX hmeas hij hkl
  have hF : HasLaw F (μ.map F) μ := ⟨hpair.aemeasurable_fst, rfl⟩
  have hG : HasLaw G (μ.map F) μ := hpair.hasLaw hF
  calc
    cov[X i.val, X j.val; μ] = cov[Prod.fst, Prod.snd; μ.map F] := by
      simpa [F] using
        hF.covariance_fun_comp measurable_fst.aemeasurable measurable_snd.aemeasurable
    _ = cov[X k.val, X l.val; μ] := by
      symm
      simpa [G] using
        hG.covariance_fun_comp measurable_fst.aemeasurable measurable_snd.aemeasurable

/-- **Prefix-sum variance identity for finite exchangeable processes.** For `n ≥ 2` and an
`n`-exchangeable real process `X` with `X_i ∈ L^2(μ)` for `0 ≤ i < n`, the variance of the
`n`-prefix sum equals `n * Var[X 0; μ] + n * (n - 1) * cov[X 0, X 1; μ]`. -/
theorem ExchangeableAt.variance_sum_range {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    Var[∑ i ∈ Finset.range n, X i; μ] =
      (n : ℝ) * Var[X 0; μ] + (n : ℝ) * ((n : ℝ) - 1) * cov[X 0, X 1; μ] := by
  have hmeas : ∀ i : Fin n, AEMeasurable (X i.val) μ := fun i ↦ (hL2 i).aemeasurable
  rw [(Fin.sum_univ_eq_sum_range (fun k ↦ X k) n).symm, variance_sum hL2]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have hterm : ∀ i j : Fin n, cov[X i.val, X j.val; μ] =
      cov[X 0, X 1; μ] + (if i = j then Var[X 0; μ] - cov[X 0, X 1; μ] else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, covariance_self (hmeas i),
        ExchangeableAt.variance_coord_eq hX hmeas i i0]
      simp [i0]
    · rw [ite_eq_right hij, ExchangeableAt.covariance_eq_of_ne hX hmeas hij h01]
      simp [i0, i1]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Additive form of the finite exchangeable correlation inequality:
`0 ≤ (n - 1) * cov[X 0, X 1; μ] + Var[X 0; μ]` for `n ≥ 2`. -/
theorem ExchangeableAt.mul_covariance_add_variance_nonneg {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    0 ≤ ((n : ℝ) - 1) * cov[X 0, X 1; μ] + Var[X 0; μ] := by
  have hvar := variance_nonneg (∑ i ∈ Finset.range n, X i) μ
  rw [ExchangeableAt.variance_sum_range hn hX hL2] at hvar
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith

/-- **Sharp lower correlation bound for finite exchangeable processes.** For `n ≥ 2` and an
`n`-exchangeable real process `X` with `L^2(μ)` prefix coordinates,
`-(Var[X 0; μ] / (n - 1)) ≤ cov[X 0, X 1; μ]`. -/
theorem ExchangeableAt.neg_variance_div_sub_one_le_covariance {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    -(Var[X 0; μ] / ((n : ℝ) - 1)) ≤ cov[X 0, X 1; μ] := by
  have h := ExchangeableAt.mul_covariance_add_variance_nonneg hn hX hL2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [neg_div', div_le_iff₀ hn1]
  linarith

/-- **Upper correlation bound for finite exchangeable processes.** For `n ≥ 2` and an
`n`-exchangeable real process `X` with `L^2(μ)` prefix coordinates,
`cov[X 0, X 1; μ] ≤ Var[X 0; μ]`. -/
theorem ExchangeableAt.covariance_le_variance {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    cov[X 0, X 1; μ] ≤ Var[X 0; μ] := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hmeas : ∀ i : Fin n, AEMeasurable (X i.val) μ := fun i ↦ (hL2 i).aemeasurable
  have hsub := variance_nonneg (X 0 - X 1) μ
  rw [variance_sub (hL2 i0) (hL2 i1), ExchangeableAt.variance_coord_eq hX hmeas i1 i0] at hsub
  simp only [i0, i1] at hsub
  linarith

/-- **Extremal zero-variance rigidity for finite exchangeable processes (`List.TFAE`).** On a
probability space `(Ω, μ)` for `n ≥ 2` and an `n`-exchangeable `L^2(μ)` process `X`, the following
are equivalent:
1. `((n : ℝ) - 1) * cov[X 0, X 1; μ] + Var[X 0; μ] = 0`;
2. `Var[∑ i ∈ Finset.range n, X i; μ] = 0`;
3. `∀ᵐ ω ∂μ, ∑ i ∈ Finset.range n, X i ω = (n : ℝ) * μ[X 0]`. -/
theorem ExchangeableAt.zero_variance_sum_tfae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    List.TFAE
      [ ((n : ℝ) - 1) * cov[X 0, X 1; μ] + Var[X 0; μ] = 0,
        Var[∑ i ∈ Finset.range n, X i; μ] = 0,
        ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range n, X i ω = (n : ℝ) * μ[X 0] ] := by
  have hmeas : ∀ i : Fin n, AEMeasurable (X i.val) μ := fun i ↦ (hL2 i).aemeasurable
  have hsumL2 : MemLp (∑ i ∈ Finset.range n, X i) 2 μ :=
    memLp_finsetSum' (Finset.range n) fun i hi ↦ hL2 ⟨i, Finset.mem_range.mp hi⟩
  have hsum_mean : μ[∑ i ∈ Finset.range n, X i] = (n : ℝ) * μ[X 0] := by
    have hfun : (∑ i ∈ Finset.range n, X i) = fun ω ↦ ∑ i ∈ Finset.range n, X i ω := by
      funext ω; simp [Finset.sum_apply]
    rw [hfun, integral_finsetSum _ fun i hi ↦
      (hL2 ⟨i, Finset.mem_range.mp hi⟩).integrable one_le_two]
    have heq : ∀ i ∈ Finset.range n, μ[X i] = μ[X 0] := fun i hi ↦
      ExchangeableAt.integral_coord_eq hX hmeas ⟨i, Finset.mem_range.mp hi⟩ ⟨0, by omega⟩
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  tfae_have 1 → 2 := fun h1 ↦ by rw [ExchangeableAt.variance_sum_range hn hX hL2]; nlinarith
  tfae_have 2 → 3 := fun h2 ↦ by
    have hae := ae_eq_integral_of_variance_eq_zero hsumL2 h2
    rw [hsum_mean] at hae
    filter_upwards [hae] with ω hω using by simpa [Finset.sum_apply] using hω
  tfae_have 3 → 1 := fun h3 ↦ by
    have hae : (∑ i ∈ Finset.range n, X i) =ᵐ[μ] fun _ ↦ (n : ℝ) * μ[X 0] := by
      filter_upwards [h3] with ω hω using by simpa [Finset.sum_apply] using hω
    have hvar0 : Var[∑ i ∈ Finset.range n, X i; μ] = 0 := by
      rw [variance_congr hae, ← zero_add ((n : ℝ) * μ[X 0])]
      simpa using variance_add_const (X := 0) aestronglyMeasurable_zero ((n : ℝ) * μ[X 0])
    rw [ExchangeableAt.variance_sum_range hn hX hL2] at hvar0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  tfae_finish

/-- Saturation of the lower correlation bound `cov[X 0, X 1; μ] = -(Var[X 0; μ] / (n - 1))` is
equivalent to vanishing variance of the `n`-prefix sum. -/
theorem ExchangeableAt.covariance_eq_neg_div_iff_variance_sum_eq_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    cov[X 0, X 1; μ] = -(Var[X 0; μ] / ((n : ℝ) - 1)) ↔
      Var[∑ i ∈ Finset.range n, X i; μ] = 0 := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have heq : (cov[X 0, X 1; μ] = -(Var[X 0; μ] / ((n : ℝ) - 1))) ↔
      (((n : ℝ) - 1) * cov[X 0, X 1; μ] + Var[X 0; μ] = 0) := by
    rw [neg_div', eq_div_iff hn1]; constructor <;> intro h <;> linarith
  exact heq.trans ((ExchangeableAt.zero_variance_sum_tfae hn hX hL2).out 1 2 rfl rfl)

/-- On a probability space, vanishing variance of the `n`-prefix sum of an `n`-exchangeable
`L^2(μ)` process is equivalent to `∑_{i=0}^{n-1} X_i = n * μ[X 0]` almost everywhere. -/
theorem ExchangeableAt.variance_sum_eq_zero_iff_ae_sum_eq
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hX : ExchangeableAt μ X n) (hL2 : ∀ i : Fin n, MemLp (X i.val) 2 μ) :
    Var[∑ i ∈ Finset.range n, X i; μ] = 0 ↔
      ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range n, X i ω = (n : ℝ) * μ[X 0] :=
  (ExchangeableAt.zero_variance_sum_tfae hn hX hL2).out 2 3 rfl rfl

end FiniteExchangeableMoments

/-! ### Extendability correlation obstruction and conditional-mean variance -/

/-- The `N`-prefix law of `singleBallUrnProcess N` under `ρ` on `Fin N → ℝ` equals `ρ`. -/
theorem prefixLaw_singleBallUrnProcess {N : ℕ} (ρ : Measure (Fin N → ℝ)) :
    prefixLaw ρ (singleBallUrnProcess N) N = ρ := by
  rw [prefixLaw_def, blockLaw_def]
  have hid : (fun (x : Fin N → ℝ) (i : Fin N) ↦ singleBallUrnProcess N i.val x) = id :=
    funext fun x ↦ funext fun i ↦ singleBallUrnProcess_of_lt i.isLt x
  rw [hid, Measure.map_id]

/-- **Finite-$N$ extendability correlation obstruction.** On a probability space `(Ω, μ)`, if
`m ≥ 2`, `X_i ∈ L^2(μ)` for `0 ≤ i < m`, and `prefixLaw μ X m` is $N$-extendable, then
`-(Var[X 0; μ] / (N - 1)) ≤ cov[X 0, X 1; μ]`. -/
theorem neg_variance_div_sub_one_le_covariance_of_isExtendableTupleLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {m N : ℕ} (hm : 2 ≤ m)
    (hL2 : ∀ i : Fin m, MemLp (X i.val) 2 μ)
    (hext : IsExtendableTupleLaw (prefixLaw μ X m) N) :
    -(Var[X 0; μ] / ((N : ℝ) - 1)) ≤ cov[X 0, X 1; μ] := by
  rcases hext with ⟨hmN, ρ, hρ_symm, hρ_proj⟩
  have hN : 2 ≤ N := hm.trans hmN
  have hmeas_m : ∀ i : Fin m, AEMeasurable (X i.val) μ := fun i ↦ (hL2 i).aemeasurable
  have hprob_pm : IsProbabilityMeasure (prefixLaw μ X m) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  have hproj_meas : Measurable (fun (x : Fin N → ℝ) (i : Fin m) ↦ x (i.castLE hmN)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (a := i.castLE hmN)
  have hprob_ρ : IsProbabilityMeasure ρ := by
    rw [← hρ_proj] at hprob_pm
    exact (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp hprob_pm
  let Y := singleBallUrnProcess N
  have hexch_Y : ExchangeableAt ρ Y N :=
    (exchangeableAt_iff_isSymmetricTupleLaw_prefixLaw
      fun i ↦ (measurable_singleBallUrnProcess N i.val).aemeasurable).mpr
      ((prefixLaw_singleBallUrnProcess ρ).symm ▸ hρ_symm)
  let i0m : Fin m := ⟨0, by omega⟩
  let i1m : Fin m := ⟨1, by omega⟩
  let F2 : (Fin m → ℝ) → ℝ × ℝ := fun z ↦ (z i0m, z i1m)
  have hF2_meas : Measurable F2 :=
    (measurable_pi_apply (a := i0m)).prodMk (measurable_pi_apply (a := i1m))
  have hpair_eq : ρ.map (fun x ↦ (Y 0 x, Y 1 x)) = μ.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
    have hlhs : ρ.map (fun x ↦ (Y 0 x, Y 1 x)) = (prefixLaw μ X m).map F2 := by
      rw [← hρ_proj, Measure.map_map hF2_meas hproj_meas]
      congr 1; funext x; simp [F2, Y, i0m, i1m, show 0 < N by omega, show 1 < N by omega]
    have hrhs : (prefixLaw μ X m).map F2 = μ.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
      rw [prefixLaw_def, blockLaw_def,
        AEMeasurable.map_map_of_aemeasurable hF2_meas.aemeasurable (AEMeasurable.of_eval hmeas_m)]
      rfl
    exact hlhs.trans hrhs
  have hY0_map : ρ.map (Y 0) = μ.map (X 0) := by
    have h1 := congrArg (Measure.map Prod.fst) hpair_eq
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((measurable_singleBallUrnProcess N 0).aemeasurable.prodMk
          (measurable_singleBallUrnProcess N 1).aemeasurable),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hmeas_m i0m).prodMk (hmeas_m i1m))] at h1
  have hY0_L2 : MemLp (Y 0) 2 ρ := by
    have hid : MemLp (id : ℝ → ℝ) 2 (ρ.map (Y 0)) := by
      rw [hY0_map]
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas_m i0m)).mpr (hL2 i0m)
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_singleBallUrnProcess N 0).aemeasurable).mp hid
  have hY_L2 : ∀ i : Fin N, MemLp (Y i.val) 2 ρ := fun i ↦
    (ExchangeableAt.identDistrib_coord hexch_Y
      (fun k ↦ (measurable_singleBallUrnProcess N k.val).aemeasurable)
      (i := ⟨0, by omega⟩) (j := i)).memLp_snd hY0_L2
  have hvar_eq : Var[Y 0; ρ] = Var[X 0; μ] :=
    (IdentDistrib.mk (measurable_singleBallUrnProcess N 0).aemeasurable
      (hmeas_m i0m) hY0_map).variance_eq
  have hcov_eq : cov[Y 0, Y 1; ρ] = cov[X 0, X 1; μ] := by
    have hPY : AEMeasurable (fun x ↦ (Y 0 x, Y 1 x)) ρ :=
      (measurable_singleBallUrnProcess N 0).aemeasurable.prodMk
        (measurable_singleBallUrnProcess N 1).aemeasurable
    have hPX : AEMeasurable (fun ω ↦ (X 0 ω, X 1 ω)) μ := (hmeas_m i0m).prodMk (hmeas_m i1m)
    have c1 := covariance_map (X := Prod.fst) (Y := Prod.snd)
      (hpair_eq ▸ measurable_fst.aestronglyMeasurable)
      (hpair_eq ▸ measurable_snd.aestronglyMeasurable) hPY
    have c2 := covariance_map (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable hPX
    rw [hpair_eq] at c1
    exact c1.symm.trans c2
  rw [← hvar_eq, ← hcov_eq]
  exact ExchangeableAt.neg_variance_div_sub_one_le_covariance hN hexch_Y hY_L2

/-- **Asymptotic extendability implies nonnegative pair covariance.** If `X 0, X 1 ∈ L^2(μ)` on a
probability space and `prefixLaw μ X 2` is $N$-extendable for arbitrarily large horizons `N`, then
`0 ≤ cov[X 0, X 1; μ]`. -/
theorem covariance_nonneg_of_frequently_isExtendableTupleLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h0 : MemLp (X 0) 2 μ) (h1 : MemLp (X 1) 2 μ)
    (hext : ∃ᶠ N in atTop, IsExtendableTupleLaw (prefixLaw μ X 2) N) :
    0 ≤ cov[X 0, X 1; μ] := by
  have hL2 : ∀ i : Fin 2, MemLp (X i.val) 2 μ := fun i ↦ by fin_cases i; exacts [h0, h1]
  have htend : Tendsto (fun N : ℕ ↦ -(Var[X 0; μ] / ((N : ℝ) - 1))) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)).neg
  exact le_of_tendsto_of_frequently htend (hext.mono fun N hN ↦
    neg_variance_div_sub_one_le_covariance_of_isExtendableTupleLaw le_rfl hL2 hN)

/-- The conditional mean random variable `M_ν(ω) := ∫ x, x ∂(ν ω)` associated with a random
probability measure `ν : Ω → ProbabilityMeasure ℝ`. -/
@[expose] def condDirectingMean {Ω : Type*} (ν : Ω → ProbabilityMeasure ℝ) (ω : Ω) : ℝ :=
  ∫ x, x ∂(ν ω : Measure ℝ)

/-- Pointwise evaluation of `condDirectingMean ν` at `ω` as `∫ x, x ∂(ν ω)`. -/
@[simp, grind =]
theorem condDirectingMean_apply {Ω : Type*} (ν : Ω → ProbabilityMeasure ℝ) (ω : Ω) :
    condDirectingMean ν ω = ∫ x, x ∂(ν ω : Measure ℝ) :=
  rfl

section InfiniteAndConditionalCovariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Nonnegative off-diagonal covariance for contractable $L^2$ sequences.** If `X` is
contractable on a finite measure space `(Ω, μ)` with `X k ∈ L^2(μ)` for every `k ∈ ℕ`, then
`0 ≤ cov[X i, X j; μ]` for all `i ≠ j`. -/
theorem Contractable.covariance_nonneg_of_ne {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Contractable μ X) (hL2 : ∀ k, MemLp (X k) 2 μ)
    {i j : ℕ} (hij : i ≠ j) :
    0 ≤ cov[X i, X j; μ] := by
  have hmeas : ∀ k, AEMeasurable (X k) μ := fun k ↦ (hL2 k).aemeasurable
  rw [hX.covariance_eq_of_ne (hmeas i) (hmeas j) (hmeas 0) (hmeas 1) hij (by norm_num)]
  have hbound : ∀ᶠ n : ℕ in atTop, -(Var[X 0; μ] / ((n : ℝ) - 1)) ≤ cov[X 0, X 1; μ] := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hvar := variance_nonneg (∑ k : Fin n, X k.val) μ
    rw [variance_sum fun k : Fin n ↦ hL2 k.val] at hvar
    have hterm : ∀ a b : Fin n, cov[X a.val, X b.val; μ] =
        cov[X 0, X 1; μ] + (if a = b then Var[X 0; μ] - cov[X 0, X 1; μ] else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, covariance_self (hmeas a.val),
          hX.variance_coord_eq (hmeas a.val) (hmeas 0)]
        ring
      · rw [ite_eq_right hab,
          hX.covariance_eq_of_ne (hmeas a.val) (hmeas b.val) (hmeas 0) (hmeas 1)
            (fun h ↦ hab (Fin.ext h)) (by norm_num)]
        ring
    simp_rw [hterm] at hvar
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvar
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [neg_div', div_le_iff₀ hn1]
    nlinarith
  have htend : Tendsto (fun n : ℕ ↦ -(Var[X 0; μ] / ((n : ℝ) - 1))) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)).neg
  exact le_of_tendsto htend hbound

/-- **Nonnegative off-diagonal covariance for infinitely exchangeable $L^2$ sequences.** -/
theorem Exchangeable.covariance_nonneg_of_ne {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Exchangeable μ X) (hL2 : ∀ k, MemLp (X k) 2 μ)
    {i j : ℕ} (hij : i ≠ j) :
    0 ≤ cov[X i, X j; μ] :=
  Contractable.covariance_nonneg_of_ne (hX.contractable fun k ↦ (hL2 k).aemeasurable) hL2 hij

private theorem MixedIIDWith.map_coord_eq_bind {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {ν : Ω → ProbabilityMeasure ℝ} (h : MixedIIDWith μ X ν) (i : ℕ) :
    μ.map (X i) = μ.bind fun ω ↦ (ν ω : Measure ℝ) := by
  have hinj : Function.Injective (fun _ : Fin 1 ↦ i) := fun a b _ ↦ Subsingleton.elim a b
  have h2 := congrArg (Measure.map (fun x : Fin 1 → ℝ ↦ x 0))
    (h.blockLaw_eq_mixture (fun _ : Fin 1 ↦ i) hinj)
  rw [blockLaw_def, AEMeasurable.map_map_of_aemeasurable
    (measurable_pi_apply (a := (0 : Fin 1))).aemeasurable
    (AEMeasurable.of_eval fun _ ↦ h.aemeasurable i)] at h2
  have hK : AEMeasurable (fun ω ↦ (ProbabilityMeasure.pi fun _ : Fin 1 ↦ ν ω).toMeasure) μ :=
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure ν
      h.measurable_mixingRepresentative).aemeasurable
  rw [Measure.map_bind hK (measurable_pi_apply (a := (0 : Fin 1))).aemeasurable] at h2
  have hstep : ∀ ω, ((ProbabilityMeasure.pi fun _ : Fin 1 ↦ ν ω).toMeasure).map
      (fun x : Fin 1 → ℝ ↦ x 0) = (ν ω : Measure ℝ) := fun ω ↦ by
    rw [ProbabilityMeasure.toMeasure_pi]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ (ν ω : Measure ℝ)) 0).map_eq
  simp_rw [hstep] at h2
  exact h2

/-- If `X` is conditionally i.i.d. with directing measure `ν` and `X 0 ∈ L^2(μ)`, then the
conditional mean `condDirectingMean ν` belongs to `L^2(μ)`. -/
theorem ConditionallyIIDWith.memLp_condDirectingMean {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {ν : Ω → ProbabilityMeasure ℝ} (h : ConditionallyIIDWith μ X ν)
    (hX : MemLp (X 0) 2 μ) :
    MemLp (condDirectingMean ν) 2 μ := by
  have hm := mixedIIDWith_of_conditionallyIIDWith h
  have hid : MemLp (id : ℝ → ℝ) 2 (μ.bind fun ω ↦ (ν ω : Measure ℝ)) := by
    rw [← MixedIIDWith.map_coord_eq_bind hm 0]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hm.aemeasurable 0)).mpr hX
  exact Measure.memLp_integral_bind (by norm_num) (c := 1)
    (measurable_subtypeVal.comp hm.measurable_mixingRepresentative).aemeasurable
    (.of_forall fun _ ↦ by simp) hid

/-- If `X` is conditionally i.i.d. with directing measure `ν` and `X 0` is integrable under `μ`,
then `∫ ω, condDirectingMean ν ω ∂μ = μ[X 0]`. -/
theorem ConditionallyIIDWith.integral_condDirectingMean {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {ν : Ω → ProbabilityMeasure ℝ} (h : ConditionallyIIDWith μ X ν)
    (hX : Integrable (X 0) μ) :
    ∫ ω, condDirectingMean ν ω ∂μ = μ[X 0] := by
  have hm := mixedIIDWith_of_conditionallyIIDWith h
  have hmap := MixedIIDWith.map_coord_eq_bind hm 0
  have hid : Integrable (id : ℝ → ℝ) (μ.bind fun ω ↦ (ν ω : Measure ℝ)) := by
    rw [← hmap]
    exact (integrable_map_measure aestronglyMeasurable_id (hm.aemeasurable 0)).mpr hX
  have hK : AEMeasurable (fun ω ↦ (ν ω : Measure ℝ)) μ :=
    (measurable_subtypeVal.comp hm.measurable_mixingRepresentative).aemeasurable
  have hint := (Measure.integral_bind hK hid).symm
  rwa [← hmap, integral_map (hm.aemeasurable 0) aestronglyMeasurable_id] at hint

/-- **Conditional-mean variance identity.** For a conditionally i.i.d. real sequence `X` on a
probability space `(Ω, μ)` with directing measure `ν` and `X 0 ∈ L^2(μ)`, every off-diagonal pair
`i ≠ j` satisfies `cov[X i, X j; μ] = Var[condDirectingMean ν; μ]`. -/
theorem ConditionallyIIDWith.covariance_eq_variance_condDirectingMean
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {ν : Ω → ProbabilityMeasure ℝ} (h : ConditionallyIIDWith μ X ν)
    (hX : MemLp (X 0) 2 μ) {i j : ℕ} (hij : i ≠ j) :
    cov[X i, X j; μ] = Var[condDirectingMean ν; μ] := by
  have hm := mixedIIDWith_of_conditionallyIIDWith h
  let K : Ω → Measure (Fin 2 → ℝ) := fun ω ↦ (ProbabilityMeasure.pi fun _ : Fin 2 ↦ ν ω).toMeasure
  have hK : Measurable K :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure ν
      hm.measurable_mixingRepresentative
  have hinj : Function.Injective ![i, j] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hblock : μ.map (fun ω (r : Fin 2) ↦ X (![i, j] r) ω) = μ.bind K := by
    rw [← blockLaw_def]; exact hm.blockLaw_eq_mixture ![i, j] hinj
  have hXk : ∀ k, MemLp (X k) 2 μ := fun k ↦ by
    have hid : MemLp (id : ℝ → ℝ) 2 (μ.map (X k)) := by
      rw [MixedIIDWith.map_coord_eq_bind hm k, ← MixedIIDWith.map_coord_eq_bind hm 0]
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hm.aemeasurable 0)).mpr hX
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hm.aemeasurable k)).mp hid
  have hΦ : AEMeasurable (fun ω (r : Fin 2) ↦ X (![i, j] r) ω) μ :=
    AEMeasurable.of_eval fun r ↦ hm.aemeasurable (![i, j] r)
  let e0 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  let e1 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 1
  have he0 : MemLp e0 2 (μ.bind K) := by
    rw [← hblock]
    exact (memLp_map_measure_iff
      (measurable_pi_apply (a := (0 : Fin 2))).aestronglyMeasurable hΦ).mpr (hXk i)
  have he1 : MemLp e1 2 (μ.bind K) := by
    rw [← hblock]
    exact (memLp_map_measure_iff
      (measurable_pi_apply (a := (1 : Fin 2))).aestronglyMeasurable hΦ).mpr (hXk j)
  have hcov_bind := TauCeti.Probability.covariance_bind hK.aemeasurable
    (.of_forall fun _ ↦ inferInstance) he0 he1
  have hcov_map : cov[e0, e1; μ.bind K] = cov[X i, X j; μ] := by
    rw [← hblock]
    exact covariance_map (X := e0) (Y := e1)
      (measurable_pi_apply (a := (0 : Fin 2))).aestronglyMeasurable
      (measurable_pi_apply (a := (1 : Fin 2))).aestronglyMeasurable hΦ
  have h01 : (0 : Fin 2) ≠ 1 := fun h01 ↦ absurd (congrArg Fin.val h01) (by norm_num)
  have h0 : ∫ ω, cov[e0, e1; K ω] ∂μ = 0 := by
    obtain ⟨he0_ae, _⟩ :=
      (Measure.memLp_two_bind_iff hK.aemeasurable he0.aestronglyMeasurable).mp he0
    obtain ⟨he1_ae, _⟩ :=
      (Measure.memLp_two_bind_iff hK.aemeasurable he1.aestronglyMeasurable).mp he1
    refine integral_eq_zero_of_ae ((he0_ae.and he1_ae).mono fun ω ⟨h0ω, h1ω⟩ ↦ ?_)
    have hindep : e0 ⟂ᵢ[K ω] e1 := by
      have hpi : K ω = Measure.pi fun _ : Fin 2 ↦ (ν ω : Measure ℝ) :=
        ProbabilityMeasure.toMeasure_pi _
      rw [hpi]
      exact (iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : ℝ → ℝ))
        fun _ ↦ aemeasurable_id).indepFun h01
    exact hindep.covariance_eq_zero h0ω h1ω
  have hmean_eq : ∀ r : Fin 2, (fun ω ↦ ∫ x, x r ∂K ω) = condDirectingMean ν := fun r ↦ by
    funext ω
    have hpi : K ω = Measure.pi fun _ : Fin 2 ↦ (ν ω : Measure ℝ) :=
      ProbabilityMeasure.toMeasure_pi _
    rw [hpi, condDirectingMean_apply]
    have hm_eval := (measurePreserving_eval (fun _ : Fin 2 ↦ (ν ω : Measure ℝ)) r).map_eq
    have hi := integral_map (μ := Measure.pi fun _ : Fin 2 ↦ (ν ω : Measure ℝ))
      (measurable_pi_apply (a := r)).aemeasurable
      (hm_eval ▸ aestronglyMeasurable_id (μ := (ν ω : Measure ℝ)))
    rwa [hm_eval, eq_comm] at hi
  have h1 := hcov_map.symm.trans hcov_bind
  rwa [h0, zero_add, hmean_eq 0, hmean_eq 1,
    covariance_self (ConditionallyIIDWith.memLp_condDirectingMean h hX).aemeasurable] at h1

end InfiniteAndConditionalCovariance

/-! ### Strict separation of the finite extendability and exchangeability hierarchies -/

section SingleBallUrnHierarchy

/-- Under `singleBallUrnLaw N` (vacuously at `N = 0` where the law is zero, and as a probability
statement for `N ≥ 1`), the coordinates sum to `1` almost everywhere. -/
theorem ae_sum_singleBallUrnLaw (N : ℕ) :
    ∀ᵐ x ∂singleBallUrnLaw N, ∑ i : Fin N, x i = 1 := by
  rw [singleBallUrnLaw_def]
  have hm : MeasurableSet {x : Fin N → ℝ | ∑ i : Fin N, x i = 1} :=
    measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply (a := i)) measurable_const
  rw [ae_map_iff (measurable_of_countable _).aemeasurable hm]
  exact Filter.Eventually.of_forall fun u ↦ by simp [singleBallUrnVec]

/-- Every coordinate projection `x ↦ x i` belongs to `L^p(singleBallUrnLaw N)` for all `p`. -/
theorem memLp_coord_singleBallUrnLaw (N : ℕ) (i : Fin N) (p : ℝ≥0∞) :
    MemLp (fun x : Fin N → ℝ ↦ x i) p (singleBallUrnLaw N) := by
  have : IsFiniteMeasure (singleBallUrnLaw N) := by
    by_cases hN : N = 0
    · subst hN
      have hz : uniformOn (Set.univ : Set (Fin 0)) = 0 := by simp
      rw [singleBallUrnLaw_def, hz, Measure.map_zero]; infer_instance
    · have : NeZero N := ⟨hN⟩; infer_instance
  refine memLp_of_bounded (a := 0) (b := 1) ?_
    (measurable_pi_apply (a := i)).aestronglyMeasurable p
  rw [singleBallUrnLaw_def]
  have hm : MeasurableSet {x : Fin N → ℝ | x i ∈ Set.Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (measurable_pi_apply (a := i))
  rw [ae_map_iff (measurable_of_countable _).aemeasurable hm]
  exact Filter.Eventually.of_forall fun u ↦ by by_cases hiu : i = u <;> simp [singleBallUrnVec, hiu]

/-- For `N ≠ 0`, each coordinate under `singleBallUrnLaw N` has expectation `1 / N`. -/
theorem integral_coord_singleBallUrnLaw (N : ℕ) [NeZero N] (i : Fin N) :
    ∫ x, x i ∂singleBallUrnLaw N = (N : ℝ)⁻¹ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hf : AEStronglyMeasurable (fun x : Fin N → ℝ ↦ x i) (singleBallUrnLaw N) :=
    (measurable_pi_apply (a := i)).aestronglyMeasurable
  rw [singleBallUrnLaw_def, integral_map (measurable_of_countable _).aemeasurable hf,
    integral_fintype Integrable.of_finite]
  have hunif : ∀ u : Fin N, (uniformOn (Set.univ : Set (Fin N))).real {u} = (N : ℝ)⁻¹ := fun u ↦ by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hunif, singleBallUrnVec]
  simp

/-- For `N ≥ 2`, each coordinate under `singleBallUrnLaw N` has variance `(N - 1) / N^2`. -/
theorem variance_coord_singleBallUrnLaw {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    Var[fun x ↦ x i; singleBallUrnLaw N] = ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  rw [variance_eq_sub (memLp_coord_singleBallUrnLaw N i 2), integral_coord_singleBallUrnLaw N i]
  have hsq_eq :
      (fun x : Fin N → ℝ ↦ x i) ^ 2 =ᵐ[singleBallUrnLaw N] (fun x : Fin N → ℝ ↦ x i) := by
    rw [singleBallUrnLaw_def]
    have hm : MeasurableSet {x : Fin N → ℝ | x i ^ 2 = x i} :=
      measurableSet_eq_fun ((measurable_pi_apply (a := i)).pow_const 2)
        (measurable_pi_apply (a := i))
    exact (ae_map_iff (measurable_of_countable _).aemeasurable hm).mpr
      (Filter.Eventually.of_forall fun u ↦ by by_cases hiu : i = u <;> simp [singleBallUrnVec, hiu])
  rw [integral_congr_ae hsq_eq, integral_coord_singleBallUrnLaw N i]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

/-- For `N ≥ 2` and distinct slots `i ≠ j`, the covariance under `singleBallUrnLaw N` equals
`-1 / N^2`. -/
theorem covariance_coord_singleBallUrnLaw_of_ne {N : ℕ} (hN : 2 ≤ N) {i j : Fin N}
    (hij : i ≠ j) :
    cov[fun x ↦ x i, fun x ↦ x j; singleBallUrnLaw N] = -((N : ℝ) ^ 2)⁻¹ := by
  have : NeZero N := ⟨by omega⟩
  rw [covariance_eq_sub (memLp_coord_singleBallUrnLaw N i 2) (memLp_coord_singleBallUrnLaw N j 2),
    integral_coord_singleBallUrnLaw N i, integral_coord_singleBallUrnLaw N j]
  have hprod_eq :
      ((fun x : Fin N → ℝ ↦ x i) * (fun x : Fin N → ℝ ↦ x j)) =ᵐ[singleBallUrnLaw N]
        fun _ ↦ (0 : ℝ) := by
    rw [singleBallUrnLaw_def]
    have hm : MeasurableSet {x : Fin N → ℝ | x i * x j = 0} :=
      measurableSet_eq_fun ((measurable_pi_apply (a := i)).mul (measurable_pi_apply (a := j)))
        measurable_const
    refine (ae_map_iff (measurable_of_countable _).aemeasurable hm).mpr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hiu : i = u
    · subst hiu; simp [singleBallUrnVec, hij.symm]
    · simp [singleBallUrnVec, hiu]
  rw [integral_congr_ae hprod_eq, integral_const, smul_zero, zero_sub]
  ring

/-- The off-diagonal covariance of `singleBallUrnLaw N` (`N ≥ 2`) achieves the extremal finite
exchangeable lower bound `-Var(e_0) / (N - 1)`. -/
theorem covariance_coord_singleBallUrnLaw_eq_neg_variance_div_sub_one
    {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    cov[fun x ↦ x i, fun x ↦ x j; singleBallUrnLaw N] =
      -(Var[fun x ↦ x ⟨0, by omega⟩; singleBallUrnLaw N] / ((N : ℝ) - 1)) := by
  rw [covariance_coord_singleBallUrnLaw_of_ne hN hij,
    variance_coord_singleBallUrnLaw hN ⟨0, by omega⟩]
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp

/-- For `N ≥ 2` and `i ≠ j`, the off-diagonal covariance under `singleBallUrnLaw N` is strictly
negative. -/
theorem covariance_coord_singleBallUrnLaw_neg {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    cov[fun x ↦ x i, fun x ↦ x j; singleBallUrnLaw N] < 0 := by
  rw [covariance_coord_singleBallUrnLaw_of_ne hN hij, neg_lt_zero]
  positivity

/-- **Sharp horizon cutoff for marginal extendability.** For `2 ≤ m ≤ N`, the $m$-coordinate
marginal `singleBallUrnMarginal m N hmN` is *not* $(N + 1)$-extendable. -/
theorem not_isExtendableTupleLaw_singleBallUrnMarginal_succ
    {m N : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) :
    ¬ IsExtendableTupleLaw (singleBallUrnMarginal m N hmN) (N + 1) := by
  have hN : 2 ≤ N := hm.trans hmN
  have : NeZero N := ⟨by omega⟩
  intro hext
  let Y := singleBallUrnProcess m
  have hproj_meas : Measurable (fun (x : Fin N → ℝ) (i : Fin m) ↦ x (i.castLE hmN)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (a := i.castLE hmN)
  have hY_L2 : ∀ i : Fin m, MemLp (Y i.val) 2 (singleBallUrnMarginal m N hmN) := fun i ↦ by
    rw [singleBallUrnMarginal_def]
    refine (memLp_map_measure_iff
      (measurable_singleBallUrnProcess m i.val).aestronglyMeasurable hproj_meas.aemeasurable).mpr ?_
    have hcomp : Y i.val ∘ (fun (x : Fin N → ℝ) (j : Fin m) ↦ x (j.castLE hmN)) =
        fun x : Fin N → ℝ ↦ x (i.castLE hmN) := by funext x; simp [Y, i.isLt]
    rw [hcomp]
    exact memLp_coord_singleBallUrnLaw N (i.castLE hmN) 2
  have hobs := neg_variance_div_sub_one_le_covariance_of_isExtendableTupleLaw hm hY_L2
    ((prefixLaw_singleBallUrnProcess (singleBallUrnMarginal m N hmN)).symm ▸ hext)
  have hcomp0 : Y 0 ∘ (fun (x : Fin N → ℝ) (j : Fin m) ↦ x (j.castLE hmN)) =
      fun x : Fin N → ℝ ↦ x ⟨0, by omega⟩ := by funext x; simp [Y, show 0 < m by omega]
  have hcomp1 : Y 1 ∘ (fun (x : Fin N → ℝ) (j : Fin m) ↦ x (j.castLE hmN)) =
      fun x : Fin N → ℝ ↦ x ⟨1, by omega⟩ := by funext x; simp [Y, show 1 < m by omega]
  have hvar0 : Var[Y 0; singleBallUrnMarginal m N hmN] = ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
    rw [singleBallUrnMarginal_def,
      variance_map (measurable_singleBallUrnProcess m 0).aemeasurable hproj_meas.aemeasurable,
      hcomp0, variance_coord_singleBallUrnLaw hN ⟨0, by omega⟩]
  have hcov01 : cov[Y 0, Y 1; singleBallUrnMarginal m N hmN] = -((N : ℝ) ^ 2)⁻¹ := by
    rw [singleBallUrnMarginal_def,
      covariance_map (measurable_singleBallUrnProcess m 0).aestronglyMeasurable
        (measurable_singleBallUrnProcess m 1).aestronglyMeasurable hproj_meas.aemeasurable,
      hcomp0, hcomp1]
    exact covariance_coord_singleBallUrnLaw_of_ne hN
      (fun h01 ↦ absurd (congrArg Fin.val h01) (by norm_num))
  rw [hvar0, hcov01] at hobs
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsimp1 : -((((N : ℝ) - 1) / (N : ℝ) ^ 2) / (((N + 1 : ℕ) : ℝ) - 1)) =
      -(((N : ℝ) - 1) / (N : ℝ) ^ 3) := by
    push_cast; rw [add_sub_cancel_right]; field_simp
  rw [hsimp1] at hobs
  have hmul := mul_le_mul_of_nonneg_right hobs hN_pos.le
  have hleft : -(((N : ℝ) - 1) / (N : ℝ) ^ 3) * (N : ℝ) ^ 3 = -((N : ℝ) - 1) := by field_simp
  have hright : -((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 3 = -(N : ℝ) := by field_simp
  linarith

/-- The single-ball urn process `singleBallUrnProcess N` is `N`-exchangeable under
`singleBallUrnLaw N`. -/
theorem exchangeableAt_singleBallUrnProcess (N : ℕ) :
    ExchangeableAt (singleBallUrnLaw N) (singleBallUrnProcess N) N := by
  rw [exchangeableAt_iff_isSymmetricTupleLaw_prefixLaw
    fun i ↦ (measurable_singleBallUrnProcess N i.val).aemeasurable,
    prefixLaw_singleBallUrnProcess]
  exact isSymmetricTupleLaw_singleBallUrnLaw N

/-- For `N ≥ 2`, `singleBallUrnProcess N` is *not* `(N + 1)`-exchangeable under
`singleBallUrnLaw N`. -/
theorem not_exchangeableAt_singleBallUrnProcess_succ {N : ℕ} (hN : 2 ≤ N) :
    ¬ ExchangeableAt (singleBallUrnLaw N) (singleBallUrnProcess N) (N + 1) := by
  intro hexch
  have hext := ExchangeableAt.isExtendableTupleLaw_prefixLaw hexch (Nat.le_succ N)
    fun i ↦ (measurable_singleBallUrnProcess N i.val).aemeasurable
  rw [prefixLaw_singleBallUrnProcess] at hext
  have hmarg : singleBallUrnMarginal N N le_rfl = singleBallUrnLaw N := by
    rw [singleBallUrnMarginal_def]
    have hid : (fun (x : Fin N → ℝ) (i : Fin N) ↦ x (i.castLE le_rfl)) = id := by funext x i; simp
    rw [hid, Measure.map_id]
  rw [← hmarg] at hext
  exact not_isExtendableTupleLaw_singleBallUrnMarginal_succ hN le_rfl hext

/-- For `N ≥ 1`, `singleBallUrnProcess N` is *not* contractable under `singleBallUrnLaw N`. -/
theorem not_contractable_singleBallUrnProcess {N : ℕ} [NeZero N] :
    ¬ Contractable (singleBallUrnLaw N) (singleBallUrnProcess N) := by
  intro hcont
  have hmean := hcont.integral_coord_eq
    (measurable_singleBallUrnProcess N 0).aemeasurable
    (measurable_singleBallUrnProcess N N).aemeasurable
  have h0 : ∫ x, singleBallUrnProcess N 0 x ∂singleBallUrnLaw N = (N : ℝ)⁻¹ := by
    have hfun : singleBallUrnProcess N 0 = fun x : Fin N → ℝ ↦ x ⟨0, NeZero.pos N⟩ :=
      funext fun x ↦ singleBallUrnProcess_of_lt (NeZero.pos N) x
    rw [hfun]
    exact integral_coord_singleBallUrnLaw N ⟨0, NeZero.pos N⟩
  have hN : ∫ x, singleBallUrnProcess N N x ∂singleBallUrnLaw N = 0 := by
    have hfun : singleBallUrnProcess N N = fun _ : Fin N → ℝ ↦ (0 : ℝ) :=
      funext fun x ↦ singleBallUrnProcess_of_ge le_rfl x
    rw [hfun, integral_const, smul_zero]
  rw [h0, hN] at hmean
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) hmean

/-- For `N ≥ 1`, `singleBallUrnProcess N` is *not* infinitely exchangeable under
`singleBallUrnLaw N`. -/
theorem not_exchangeable_singleBallUrnProcess {N : ℕ} [NeZero N] :
    ¬ Exchangeable (singleBallUrnLaw N) (singleBallUrnProcess N) := fun hexch ↦
  not_contractable_singleBallUrnProcess
    (hexch.contractable fun k ↦ (measurable_singleBallUrnProcess N k).aemeasurable)

/-- The deterministic point mass `Measure.dirac ![1, 0]` on `Fin 2 → ℝ` is a probability measure
that fails permutation symmetry. -/
theorem not_isSymmetricTupleLaw_dirac_pair :
    ¬ IsSymmetricTupleLaw (Measure.dirac (![1, 0] : Fin 2 → ℝ)) := by
  intro hsymm
  have hswap := hsymm (Equiv.swap 0 1)
  rw [Measure.map_dirac'
    (Measurable.of_eval fun i ↦ measurable_pi_apply (a := Equiv.swap (0 : Fin 2) 1 i))] at hswap
  have hval := congrArg (fun μ : Measure (Fin 2 → ℝ) ↦ μ {![1, 0]}) hswap
  have hne : (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) (Equiv.swap 0 1 i)) ≠ ![1, 0] := fun heq ↦ by
    have h0 := congrFun heq 0; norm_num at h0
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at hval

end SingleBallUrnHierarchy

end PaperLib.ProbabilityTheory
