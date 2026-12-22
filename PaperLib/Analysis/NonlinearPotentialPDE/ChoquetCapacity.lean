module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Slab

/-!
# Choquet Capacities, Strong Subadditivity, and Variational `Lᵖ` Capacities

Choquet's axiomatic capacity theory together with Meyer's variational `Lᵖ` kernel capacities and
relative Sobolev `p`-capacities on open domains: Choquet and subadditivity axioms, inner compact
and outer open envelopes, countable subadditivity, `OuterMeasure` bundling, quasi-everywhere
closure, outer open regularization, capacitability of exhausted open sets and compact sets,
variational `(k, p)`-capacities (`mul_kernelCapacity_superlevel_le`, `kernelCapacity_eq_zero_iff`),
relative Sobolev `p`-capacities and their Choquet outer extensions (`TestFunction.extendDomain`,
`relSobolevCapacity_anti_domain`, `relSobolevOuterCapacity`,
`relSobolevOuterCapacity_iUnion_eq_zero`, `volume_le_mul_relSobolevCapacity_of_subset_ball`,
`volume_le_mul_relSobolevOuterCapacity_of_subset_ball`), and concrete witnesses on `ℝ`.

## Main declarations

* `IsChoquetCapacity`, `IsStronglySubadditiveCapacity`, `IsSubadditiveCapacity`,
  `innerCompactCapacity`, `outerOpenCapacity`, `IsCapacitable`, `QuasiEverywhereOn`,
  `QuasiEverywhere`, `IsChoquetCapacity.iUnion_le_tsum`, `IsChoquetCapacity.toOuterMeasure`,
  `IsChoquetCapacity.quasiEverywhereOn_forall_nat`, `outerOpenCapacity_outerOpenCapacity`,
  `outerOpenCapacity_iUnion_le`, `IsChoquetCapacity.isCapacitable_isOpen_of_properSpace`,
  `IsChoquetCapacity.isCapacitable_isCompact_of_properSpace`.
* `kernelPotential`, `IsKernelCapAdmissible`, `kernelCapacity`, `kernelCapacityOuterMeasure`,
  `mul_kernelCapacity_superlevel_le`, `kernelCapacity_eq_zero_iff`, `TestFunction.extendDomain`,
  `relSobolevCapacity`, `relSobolevCapacity_anti_domain`, `relSobolevOuterCapacity`,
  `relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact`,
  `relSobolevOuterCapacity_iUnion_eq_zero`, `volume_le_mul_relSobolevCapacity_of_subset_ball`,
  `volume_le_mul_relSobolevOuterCapacity_of_subset_ball`,
  `relSobolevCapacity_pos_of_isOpen_nonempty`, `isChoquetCapacity_measure`,
  `nonemptyIndicatorCapacity`, `infiniteIndicatorSetFun`.

## References

* Andrea Colesanti, Elisa Francini, Galyna Livshyts, Paolo Salani, *The Brunn-Minkowski
  inequality for the first eigenvalue of the Ornstein-Uhlenbeck operator and log-concavity of
  the relevant eigenfunction*, arXiv:2407.21354 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {Ω₁ Ω₂ : Opens E}
/-- Zero extension of `φ : 𝓓^{n}(Ω₁, F)` along `Ω₁ ≤ Ω₂` to `𝓓^{n}(Ω₂, F)`. -/
@[expose] def extendDomain (hΩ : Ω₁ ≤ Ω₂) (φ : 𝓓^{n}(Ω₁, F)) : 𝓓^{n}(Ω₂, F) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩
/-- Definitional equation for `TestFunction.extendDomain`. -/
theorem extendDomain_def (hΩ : Ω₁ ≤ Ω₂) (φ : 𝓓^{n}(Ω₁, F)) :
    extendDomain hΩ φ = ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩ := rfl
/-- Coercing `extendDomain hΩ φ` to a function `E → F` agrees with `φ`. -/
@[simp, grind =] theorem coe_extendDomain (hΩ : Ω₁ ≤ Ω₂) (φ : 𝓓^{n}(Ω₁, F)) :
    ((extendDomain hΩ φ : 𝓓^{n}(Ω₂, F)) : E → F) = (φ : E → F) := rfl
/-- Pointwise evaluation of `extendDomain hΩ φ` agrees with `φ`. -/
@[simp, grind =] theorem extendDomain_apply (hΩ : Ω₁ ≤ Ω₂) (φ : 𝓓^{n}(Ω₁, F)) (x : E) :
    extendDomain hΩ φ x = φ x := rfl

end TestFunction

namespace MeasureTheory

section Preliminaries

private lemma measurable_tsum_ennreal {Y : Type*} [MeasurableSpace Y] {f : ℕ → Y → ℝ≥0∞}
    (hf : ∀ m, Measurable (f m)) : Measurable (fun y ↦ ∑' m : ℕ, f m y) :=
  (funext fun _ ↦ ENNReal.tsum_eq_iSup_nat) ▸
    Measurable.iSup fun _ ↦ Finset.measurable_sum _ fun m _ ↦ hf m
private lemma sum_lintegral_le_lintegral_sum {Y ι : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (s : Finset ι) (f : ι → Y → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ y, f i y ∂ν ≤ ∫⁻ y, ∑ i ∈ s, f i y ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact (add_le_add le_rfl ih).trans ((le_lintegral_add _ _).trans_eq
      (by simp_rw [Finset.sum_insert hjt]))
private lemma lintegral_tsum_Lp_le {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {p : ℝ} (hp : 1 ≤ p) {h : ℕ → Y → ℝ≥0∞} (hm : ∀ m, Measurable (h m)) :
    (∫⁻ y, (∑' m : ℕ, h m y) ^ p ∂ν) ^ (1 / p) ≤
      ∑' m : ℕ, (∫⁻ y, h m y ^ p ∂ν) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin (N : ℕ) : (∫⁻ y, (∑ m ∈ Finset.range N, h m y) ^ p ∂ν) ^ (1 / p) ≤
      ∑ m ∈ Finset.range N, (∫⁻ y, h m y ^ p ∂ν) ^ (1 / p) := by
    induction N with
    | zero => simp [hp0]
    | succ n ih =>
      have hsum_m : Measurable (fun y ↦ ∑ m ∈ Finset.range n, h m y) :=
        Finset.measurable_sum _ fun m _ ↦ hm m
      rw [Finset.sum_range_succ]
      have hrewrite : (fun y ↦ (∑ m ∈ Finset.range (n + 1), h m y) ^ p) =
          fun y ↦ ((fun y ↦ ∑ m ∈ Finset.range n, h m y) + h n) y ^ p := by
        ext y; simp [Finset.sum_range_succ]
      rw [hrewrite]
      exact (ENNReal.lintegral_Lp_add_le hsum_m.aemeasurable (hm n).aemeasurable hp).trans
        (by gcongr)
  have hsup_fun : (fun y ↦ (∑' m : ℕ, h m y) ^ p) =
      fun y ↦ ⨆ N : ℕ, (∑ m ∈ Finset.range N, h m y) ^ p :=
    funext fun _ ↦ by rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp0]
  rw [hsup_fun, lintegral_iSup (fun N ↦ (Finset.measurable_sum _ fun m _ ↦ hm m).pow_const p)
    (fun _ _ hmn _ ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le),
    ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp0), ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono hfin

end Preliminaries

section SetFunctionProps
variable {X : Type*}

/-- Strong subadditivity (two-alternating): `C (A ∪ B) + C (A ∩ B) ≤ C A + C B` for all `A, B`. -/
@[expose] def IsStronglySubadditiveCapacity (C : Set X → ℝ≥0∞) : Prop :=
  ∀ A B : Set X, C (A ∪ B) + C (A ∩ B) ≤ C A + C B
/-- Definitional equation for `IsStronglySubadditiveCapacity`. -/
theorem isStronglySubadditiveCapacity_def (C : Set X → ℝ≥0∞) :
    IsStronglySubadditiveCapacity C = (∀ A B : Set X, C (A ∪ B) + C (A ∩ B) ≤ C A + C B) := rfl
/-- Equivalence unfolding `IsStronglySubadditiveCapacity C` to the two-alternating inequality. -/
@[grind =] theorem isStronglySubadditiveCapacity_iff {C : Set X → ℝ≥0∞} :
    IsStronglySubadditiveCapacity C ↔ ∀ A B : Set X, C (A ∪ B) + C (A ∩ B) ≤ C A + C B := Iff.rfl
/-- Strong subadditivity inequality `C (A ∪ B) + C (A ∩ B) ≤ C A + C B`. -/
theorem IsStronglySubadditiveCapacity.union_add_inter_le {C : Set X → ℝ≥0∞}
    (hC : IsStronglySubadditiveCapacity C) (A B : Set X) :
    C (A ∪ B) + C (A ∩ B) ≤ C A + C B := hC A B
/-- Binary subadditivity: `C (A ∪ B) ≤ C A + C B` for all `A, B ⊆ X`. -/
@[expose] def IsSubadditiveCapacity (C : Set X → ℝ≥0∞) : Prop :=
  ∀ A B : Set X, C (A ∪ B) ≤ C A + C B
/-- Definitional equation for `IsSubadditiveCapacity`. -/
theorem isSubadditiveCapacity_def (C : Set X → ℝ≥0∞) :
    IsSubadditiveCapacity C = (∀ A B : Set X, C (A ∪ B) ≤ C A + C B) := rfl
/-- Equivalence unfolding `IsSubadditiveCapacity C` to binary subadditivity. -/
@[grind =] theorem isSubadditiveCapacity_iff {C : Set X → ℝ≥0∞} :
    IsSubadditiveCapacity C ↔ ∀ A B : Set X, C (A ∪ B) ≤ C A + C B := Iff.rfl
/-- Binary subadditivity inequality `C (A ∪ B) ≤ C A + C B`. -/
theorem IsSubadditiveCapacity.union_le {C : Set X → ℝ≥0∞}
    (hC : IsSubadditiveCapacity C) (A B : Set X) : C (A ∪ B) ≤ C A + C B := hC A B
/-- Every strongly subadditive set function valued in `ℝ≥0∞` is binary subadditive. -/
theorem IsStronglySubadditiveCapacity.isSubadditiveCapacity {C : Set X → ℝ≥0∞}
    (hC : IsStronglySubadditiveCapacity C) : IsSubadditiveCapacity C :=
  fun A B ↦ le_self_add.trans (hC A B)
/-- Finite-union subadditivity of a binary subadditive set function with `C ∅ = 0`. -/
theorem IsSubadditiveCapacity.biUnion_finset_le {ι : Type*} {C : Set X → ℝ≥0∞}
    (h0 : C ∅ = 0) (hsub : IsSubadditiveCapacity C) (s : Finset ι) (E : ι → Set X) :
    C (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, C (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert j t hjt ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hjt]
    exact (hsub (E j) _).trans (add_le_add le_rfl ih)
/-- `P` holds `C`-quasi-everywhere on `S` if `C {x ∈ S | ¬ P x} = 0`. -/
@[expose] def QuasiEverywhereOn (C : Set X → ℝ≥0∞) (P : X → Prop) (S : Set X) : Prop :=
  C {x ∈ S | ¬ P x} = 0
/-- Definitional equation for `QuasiEverywhereOn`. -/
theorem quasiEverywhereOn_def (C : Set X → ℝ≥0∞) (P : X → Prop) (S : Set X) :
    QuasiEverywhereOn C P S = (C {x ∈ S | ¬ P x} = 0) := rfl
/-- `P` holds `C`-quasi-everywhere on `S` iff `{x ∈ S | ¬ P x}` has `C`-capacity zero. -/
@[simp, grind =] theorem quasiEverywhereOn_iff {C : Set X → ℝ≥0∞} {P : X → Prop} {S : Set X} :
    QuasiEverywhereOn C P S ↔ C {x ∈ S | ¬ P x} = 0 := Iff.rfl
/-- `P` holds `C`-quasi-everywhere on `X` if `C {x | ¬ P x} = 0`. -/
@[expose] def QuasiEverywhere (C : Set X → ℝ≥0∞) (P : X → Prop) : Prop := C {x : X | ¬ P x} = 0
/-- Definitional equation for `QuasiEverywhere`. -/
theorem quasiEverywhere_def (C : Set X → ℝ≥0∞) (P : X → Prop) :
    QuasiEverywhere C P = (C {x : X | ¬ P x} = 0) := rfl
/-- `P` holds `C`-quasi-everywhere on `X` iff `{x | ¬ P x}` has `C`-capacity zero. -/
@[simp, grind =] theorem quasiEverywhere_iff {C : Set X → ℝ≥0∞} {P : X → Prop} :
    QuasiEverywhere C P ↔ C {x : X | ¬ P x} = 0 := Iff.rfl
/-- Holding `C`-quasi-everywhere on `Set.univ` is equivalent to `QuasiEverywhere C P`. -/
theorem quasiEverywhereOn_univ_iff {C : Set X → ℝ≥0∞} {P : X → Prop} :
    QuasiEverywhereOn C P univ ↔ QuasiEverywhere C P := by simp [QuasiEverywhereOn, QuasiEverywhere]
/-- Monotonicity of `QuasiEverywhereOn` in `P` and anti-monotonicity in `S`. -/
theorem QuasiEverywhereOn.mono {C : Set X → ℝ≥0∞} (hmono : Monotone C)
    {P Q : X → Prop} {S T : Set X} (hTS : T ⊆ S) (hPQ : ∀ x ∈ T, P x → Q x)
    (hP : QuasiEverywhereOn C P S) : QuasiEverywhereOn C Q T :=
  quasiEverywhereOn_iff.2 <| nonpos_iff_eq_zero.1 <|
    (hmono (show {x ∈ T | ¬ Q x} ⊆ {x ∈ S | ¬ P x} from fun x hx ↦
      ⟨hTS hx.1, fun hp ↦ hx.2 (hPQ x hx.1 hp)⟩)).trans_eq hP
/-- Binary conjunction closure for `C`-quasi-everywhere properties. -/
theorem QuasiEverywhereOn.and {C : Set X → ℝ≥0∞} (hmono : Monotone C)
    (hsub : IsSubadditiveCapacity C) {P Q : X → Prop} {S : Set X}
    (hP : QuasiEverywhereOn C P S) (hQ : QuasiEverywhereOn C Q S) :
    QuasiEverywhereOn C (fun x ↦ P x ∧ Q x) S :=
  quasiEverywhereOn_iff.2 <| nonpos_iff_eq_zero.1 <|
    (hmono (show {x ∈ S | ¬ (P x ∧ Q x)} ⊆ {x ∈ S | ¬ P x} ∪ {x ∈ S | ¬ Q x} from fun _ hx ↦
      (not_and_or.1 hx.2).elim (fun hp ↦ Or.inl ⟨hx.1, hp⟩) (fun hq ↦ Or.inr ⟨hx.1, hq⟩))).trans
      ((hsub _ _).trans_eq (by simp [quasiEverywhereOn_iff.1 hP, quasiEverywhereOn_iff.1 hQ]))

end SetFunctionProps

section ChoquetProperties
variable {X : Type*} [TopologicalSpace X]

/-- A set function `C : Set X → ℝ≥0∞` is a *Choquet capacity* if `C ∅ = 0`, `C` is monotone,
upward sequentially continuous on subsets, and downward sequentially continuous on compact sets. -/
@[expose] def IsChoquetCapacity (C : Set X → ℝ≥0∞) : Prop :=
  C ∅ = 0 ∧ Monotone C ∧
    (∀ A : ℕ → Set X, Monotone A → C (⋃ k, A k) = ⨆ k, C (A k)) ∧
    (∀ K : ℕ → Set X, Antitone K → (∀ k, IsCompact (K k)) → C (⋂ k, K k) = ⨅ k, C (K k))
/-- Definitional equation for `IsChoquetCapacity`. -/
theorem isChoquetCapacity_def (C : Set X → ℝ≥0∞) :
    IsChoquetCapacity C = (C ∅ = 0 ∧ Monotone C ∧
      (∀ A : ℕ → Set X, Monotone A → C (⋃ k, A k) = ⨆ k, C (A k)) ∧
      (∀ K : ℕ → Set X, Antitone K → (∀ k, IsCompact (K k)) → C (⋂ k, K k) = ⨅ k, C (K k))) := rfl
/-- Characterization of `IsChoquetCapacity C` by empty-set vanishing, monotonicity, and
upward and downward sequential continuity. -/
@[grind =] theorem isChoquetCapacity_iff {C : Set X → ℝ≥0∞} :
    IsChoquetCapacity C ↔ C ∅ = 0 ∧ Monotone C ∧
      (∀ A : ℕ → Set X, Monotone A → C (⋃ k, A k) = ⨆ k, C (A k)) ∧
      (∀ K : ℕ → Set X, Antitone K → (∀ k, IsCompact (K k)) →
        C (⋂ k, K k) = ⨅ k, C (K k)) := Iff.rfl
/-- A Choquet capacity assigns `0` to the empty set. -/
theorem IsChoquetCapacity.apply_empty {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C) : C ∅ = 0 :=
  hC.1
/-- A Choquet capacity is monotone under set inclusion. -/
theorem IsChoquetCapacity.mono {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C) : Monotone C := hC.2.1
/-- Upward sequential continuity of a Choquet capacity along monotone sequences of sets. -/
theorem IsChoquetCapacity.iUnion_of_monotone {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C)
    {A : ℕ → Set X} (hA : Monotone A) : C (⋃ k, A k) = ⨆ k, C (A k) := hC.2.2.1 A hA
/-- Downward sequential continuity of a Choquet capacity along antitone sequences of compact
sets. -/
theorem IsChoquetCapacity.iInter_of_antitone_isCompact {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) {K : ℕ → Set X} (hK : Antitone K)
    (hK_comp : ∀ k, IsCompact (K k)) : C (⋂ k, K k) = ⨅ k, C (K k) := hC.2.2.2 K hK hK_comp
/-- Inner compact capacity `C_*(E) = sup {C(K) : K ⊆ E, K compact}`. -/
@[expose] def innerCompactCapacity (C : Set X → ℝ≥0∞) (E : Set X) : ℝ≥0∞ :=
  sSup (C '' {K : Set X | K ⊆ E ∧ IsCompact K})
/-- Definitional equation for `innerCompactCapacity`. -/
theorem innerCompactCapacity_def (C : Set X → ℝ≥0∞) (E : Set X) :
    innerCompactCapacity C E = sSup (C '' {K : Set X | K ⊆ E ∧ IsCompact K}) := rfl
/-- For compact `K ⊆ E`, `C K ≤ innerCompactCapacity C E`. -/
theorem le_innerCompactCapacity {C : Set X → ℝ≥0∞} {K E : Set X}
    (hKE : K ⊆ E) (hK : IsCompact K) : C K ≤ innerCompactCapacity C E :=
  le_sSup ⟨K, ⟨hKE, hK⟩, rfl⟩
/-- Upper-bound characterization of `innerCompactCapacity C E` over compact subsets `K ⊆ E`. -/
theorem innerCompactCapacity_le_iff {C : Set X → ℝ≥0∞} {E : Set X} {a : ℝ≥0∞} :
    innerCompactCapacity C E ≤ a ↔ ∀ K : Set X, K ⊆ E → IsCompact K → C K ≤ a := by
  rw [innerCompactCapacity_def, sSup_image, iSup_le_iff]; simp
/-- Outer open capacity `C^*(E) = inf {C(U) : E ⊆ U, U open}`. -/
@[expose] def outerOpenCapacity (C : Set X → ℝ≥0∞) (E : Set X) : ℝ≥0∞ :=
  sInf (C '' {U : Set X | E ⊆ U ∧ IsOpen U})
/-- Definitional equation for `outerOpenCapacity`. -/
theorem outerOpenCapacity_def (C : Set X → ℝ≥0∞) (E : Set X) :
    outerOpenCapacity C E = sInf (C '' {U : Set X | E ⊆ U ∧ IsOpen U}) := rfl
/-- For open `U` containing `E`, `outerOpenCapacity C E ≤ C U`. -/
theorem outerOpenCapacity_le {C : Set X → ℝ≥0∞} {E U : Set X}
    (hEU : E ⊆ U) (hU : IsOpen U) : outerOpenCapacity C E ≤ C U := sInf_le ⟨U, ⟨hEU, hU⟩, rfl⟩
/-- Lower-bound characterization of `outerOpenCapacity C E` over open supersets `U ⊇ E`. -/
theorem le_outerOpenCapacity_iff {C : Set X → ℝ≥0∞} {E : Set X} {a : ℝ≥0∞} :
    a ≤ outerOpenCapacity C E ↔ ∀ U : Set X, E ⊆ U → IsOpen U → a ≤ C U := by
  rw [outerOpenCapacity_def, sInf_image, le_iInf_iff]; simp
/-- Choquet capacitability `C_*(E) = C(E) = C^*(E)`. -/
@[expose] def IsCapacitable (C : Set X → ℝ≥0∞) (E : Set X) : Prop :=
  innerCompactCapacity C E = C E ∧ C E = outerOpenCapacity C E
/-- Definitional equation for `IsCapacitable`. -/
theorem isCapacitable_def (C : Set X → ℝ≥0∞) (E : Set X) :
    IsCapacitable C E = (innerCompactCapacity C E = C E ∧ C E = outerOpenCapacity C E) := rfl
/-- `E` is `C`-capacitable iff `innerCompactCapacity C E = C E` and
`C E = outerOpenCapacity C E`. -/
@[simp, grind =] theorem isCapacitable_iff {C : Set X → ℝ≥0∞} {E : Set X} :
    IsCapacitable C E ↔ innerCompactCapacity C E = C E ∧ C E = outerOpenCapacity C E := Iff.rfl
/-- On a `C`-capacitable set `E`, `innerCompactCapacity C E = C E`. -/
theorem IsCapacitable.innerCompactCapacity_eq {C : Set X → ℝ≥0∞} {E : Set X}
    (hE : IsCapacitable C E) : innerCompactCapacity C E = C E := hE.1
/-- On a `C`-capacitable set `E`, `outerOpenCapacity C E = C E`. -/
theorem IsCapacitable.outerOpenCapacity_eq {C : Set X → ℝ≥0∞} {E : Set X}
    (hE : IsCapacitable C E) : outerOpenCapacity C E = C E := hE.2.symm
/-- On a `C`-capacitable set `E`, the inner compact and outer open capacities coincide. -/
theorem IsCapacitable.innerCompactCapacity_eq_outerOpenCapacity {C : Set X → ℝ≥0∞} {E : Set X}
    (hE : IsCapacitable C E) : innerCompactCapacity C E = outerOpenCapacity C E := hE.1.trans hE.2
/-- Upward order-topology limit `C (A k) → C (⋃ k, A k)` along monotone `(A k)`. -/
theorem IsChoquetCapacity.tendsto_atTop_of_monotone {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) {A : ℕ → Set X} (hA : Monotone A) :
    Tendsto (fun k ↦ C (A k)) atTop (𝓝 (C (⋃ k, A k))) :=
  hC.iUnion_of_monotone hA ▸ tendsto_atTop_iSup (hC.mono.comp hA)
/-- For monotone `C`, `innerCompactCapacity C E ≤ C E`. -/
theorem innerCompactCapacity_le {C : Set X → ℝ≥0∞} (hmono : Monotone C) (E : Set X) :
    innerCompactCapacity C E ≤ C E := innerCompactCapacity_le_iff.2 fun _ hKE _ ↦ hmono hKE
/-- Monotonicity of `innerCompactCapacity` under set inclusion. -/
@[gcongr] theorem innerCompactCapacity_mono {C : Set X → ℝ≥0∞} {A B : Set X} (hAB : A ⊆ B) :
    innerCompactCapacity C A ≤ innerCompactCapacity C B :=
  innerCompactCapacity_le_iff.2 fun _ hKA hK ↦ le_innerCompactCapacity (hKA.trans hAB) hK
/-- For monotone `C`, `innerCompactCapacity C K = C K` on compact sets. -/
theorem innerCompactCapacity_of_isCompact {C : Set X → ℝ≥0∞} (hmono : Monotone C)
    {K : Set X} (hK : IsCompact K) : innerCompactCapacity C K = C K :=
  le_antisymm (innerCompactCapacity_le hmono K) (le_innerCompactCapacity Subset.rfl hK)
/-- If `C ∅ = 0`, then `innerCompactCapacity C ∅ = 0`. -/
@[simp] theorem innerCompactCapacity_empty {C : Set X → ℝ≥0∞} (h0 : C ∅ = 0) :
    innerCompactCapacity C (∅ : Set X) = 0 :=
  nonpos_iff_eq_zero.1 (innerCompactCapacity_le_iff.2 fun _ hK _ ↦ (subset_empty_iff.1 hK ▸ h0).le)
/-- For monotone `c₀`, `c₀ E ≤ outerOpenCapacity c₀ E`. -/
theorem le_outerOpenCapacity {c₀ : Set X → ℝ≥0∞} (hmono : Monotone c₀) (E : Set X) :
    c₀ E ≤ outerOpenCapacity c₀ E := le_outerOpenCapacity_iff.2 fun _ hEU _ ↦ hmono hEU
/-- If `c₀ ∅ = 0`, `outerOpenCapacity c₀ ∅ = 0`. -/
@[simp] theorem outerOpenCapacity_empty {c₀ : Set X → ℝ≥0∞} (h0 : c₀ ∅ = 0) :
    outerOpenCapacity c₀ (∅ : Set X) = 0 :=
  le_antisymm ((outerOpenCapacity_le Subset.rfl isOpen_empty).trans_eq h0) zero_le
/-- For monotone `c₀`, `outerOpenCapacity c₀ U = c₀ U` on open sets. -/
theorem outerOpenCapacity_of_isOpen {c₀ : Set X → ℝ≥0∞} (hmono : Monotone c₀)
    {U : Set X} (hU : IsOpen U) : outerOpenCapacity c₀ U = c₀ U :=
  le_antisymm (outerOpenCapacity_le Subset.rfl hU) (le_outerOpenCapacity hmono U)
/-- Monotonicity of `outerOpenCapacity` under set inclusion. -/
@[gcongr] theorem outerOpenCapacity_mono (c₀ : Set X → ℝ≥0∞) {A B : Set X} (hAB : A ⊆ B) :
    outerOpenCapacity c₀ A ≤ outerOpenCapacity c₀ B :=
  le_outerOpenCapacity_iff.2 fun _ hBU hU ↦ outerOpenCapacity_le (hAB.trans hBU) hU
/-- Idempotence `(c₀^*)^* = c₀^*` of outer open regularization for monotone `c₀`. -/
@[simp] theorem outerOpenCapacity_outerOpenCapacity {c₀ : Set X → ℝ≥0∞} (hmono : Monotone c₀) :
    outerOpenCapacity (outerOpenCapacity c₀) = outerOpenCapacity c₀ :=
  funext fun E ↦ le_antisymm (le_outerOpenCapacity_iff.2 fun _ hEU hU ↦
    (outerOpenCapacity_le hEU hU).trans_eq (outerOpenCapacity_of_isOpen hmono hU))
    (le_outerOpenCapacity (fun _ _ h ↦ outerOpenCapacity_mono c₀ h) E)
/-- Countable subadditivity of `outerOpenCapacity c₀` from countable subadditivity on open sets. -/
theorem outerOpenCapacity_iUnion_le {c₀ : Set X → ℝ≥0∞}
    (hsub_open : ∀ U : ℕ → Set X, (∀ k, IsOpen (U k)) → c₀ (⋃ k, U k) ≤ ∑' k, c₀ (U k))
    (E : ℕ → Set X) : outerOpenCapacity c₀ (⋃ k, E k) ≤ ∑' k, outerOpenCapacity c₀ (E k) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.2 hε).ne' ℕ
  have hex (k : ℕ) : ∃ U : Set X, E k ⊆ U ∧ IsOpen U ∧ c₀ U < outerOpenCapacity c₀ (E k) + δ k := by
    have hlt := ENNReal.lt_add_right ((le_tsum (fun m ↦ outerOpenCapacity c₀ (E m)) k).trans_lt
      hsum).ne (ENNReal.coe_ne_zero.2 (hδ_pos k).ne')
    obtain ⟨_, ⟨U, ⟨hEU, hUo⟩, rfl⟩, hlt'⟩ := sInf_lt_iff.1 (outerOpenCapacity_def c₀ (E k) ▸ hlt)
    exact ⟨U, hEU, hUo, hlt'⟩
  choose U hEU hUo hU_lt using hex
  calc outerOpenCapacity c₀ (⋃ k, E k)
      ≤ c₀ (⋃ k, U k) := outerOpenCapacity_le (iUnion_mono hEU) (isOpen_iUnion hUo)
    _ ≤ ∑' k, (outerOpenCapacity c₀ (E k) + δ k) :=
        (hsub_open U hUo).trans (tsum_le_tsum fun k ↦ (hU_lt k).le)
    _ ≤ (∑' k, outerOpenCapacity c₀ (E k)) + ε := tsum_add.trans_le (by gcongr)
/-- Bundled `OuterMeasure X` induced by `outerOpenCapacity c₀`. -/
@[expose] def outerOpenCapacityOuterMeasure (c₀ : Set X → ℝ≥0∞) (h0 : c₀ ∅ = 0)
    (hsub_open : ∀ U : ℕ → Set X, (∀ k, IsOpen (U k)) → c₀ (⋃ k, U k) ≤ ∑' k, c₀ (U k)) :
    OuterMeasure X :=
  { measureOf := outerOpenCapacity c₀, empty := outerOpenCapacity_empty h0
    mono := fun h ↦ outerOpenCapacity_mono c₀ h
    iUnion_nat := fun E _ ↦ outerOpenCapacity_iUnion_le hsub_open E }
/-- Evaluation of `outerOpenCapacityOuterMeasure` agrees with `outerOpenCapacity`. -/
@[simp, grind =] theorem outerOpenCapacityOuterMeasure_apply (c₀ : Set X → ℝ≥0∞) (h0 : c₀ ∅ = 0)
    (hsub_open : ∀ U : ℕ → Set X, (∀ k, IsOpen (U k)) → c₀ (⋃ k, U k) ≤ ∑' k, c₀ (U k))
    (E : Set X) : outerOpenCapacityOuterMeasure c₀ h0 hsub_open E = outerOpenCapacity c₀ E := rfl
/-- Finite-union subadditivity of a binary subadditive Choquet capacity. -/
theorem IsChoquetCapacity.biUnion_finset_le {ι : Type*} {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C) (s : Finset ι) (E : ι → Set X) :
    C (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, C (E i) := hsub.biUnion_finset_le hC.apply_empty s E
/-- **Countable subadditivity of a binary subadditive Choquet capacity.** -/
theorem IsChoquetCapacity.iUnion_le_tsum {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C) (E : ℕ → Set X) :
    C (⋃ k, E k) ≤ ∑' k, C (E k) := by
  let S : ℕ → Set X := fun N ↦ ⋃ k ∈ Finset.range N, E k
  have hS_union : (⋃ N, S N) = ⋃ k, E k := by
    ext x; simp only [S, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, k, _, hxk⟩ ↦ ⟨k, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hxk⟩⟩
  rw [← hS_union, hC.iUnion_of_monotone fun _ _ hmn ↦
    biUnion_subset_biUnion_left (Finset.range_mono hmn)]
  exact iSup_le fun N ↦
    (hC.biUnion_finset_le hsub (Finset.range N) E).trans (sum_le_tsum (Finset.range N))
/-- Bundled `OuterMeasure X` induced by a binary subadditive Choquet capacity. -/
@[expose] def IsChoquetCapacity.toOuterMeasure {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C) : OuterMeasure X :=
  { measureOf := C, empty := hC.apply_empty, mono := fun h ↦ hC.mono h
    iUnion_nat := fun E _ ↦ hC.iUnion_le_tsum hsub E }
/-- Evaluation of `IsChoquetCapacity.toOuterMeasure` agrees with the underlying capacity `C`. -/
@[simp, grind =] theorem IsChoquetCapacity.toOuterMeasure_apply {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C) (E : Set X) :
    hC.toOuterMeasure hsub E = C E := rfl
/-- Countable unions of `C`-null sets have capacity zero. -/
theorem IsChoquetCapacity.iUnion_eq_zero {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C) {E : ℕ → Set X}
    (hE : ∀ k, C (E k) = 0) : C (⋃ k, E k) = 0 :=
  nonpos_iff_eq_zero.1 ((hC.iUnion_le_tsum hsub E).trans_eq (by simp [hE]))
/-- **Countable conjunction closure of `C`-quasi-everywhere properties.** -/
theorem IsChoquetCapacity.quasiEverywhereOn_forall_nat {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C)
    {P : ℕ → X → Prop} {S : Set X} (hP : ∀ k, QuasiEverywhereOn C (P k) S) :
    QuasiEverywhereOn C (fun x ↦ ∀ k, P k x) S :=
  quasiEverywhereOn_iff.2 <| nonpos_iff_eq_zero.1 <|
    (hC.mono (show {x ∈ S | ¬ ∀ k, P k x} ⊆ ⋃ k, {x ∈ S | ¬ P k x} from fun _ hx ↦
      let ⟨k, hk⟩ := not_forall.1 hx.2; mem_iUnion.2 ⟨k, hx.1, hk⟩)).trans_eq
      (hC.iUnion_eq_zero hsub hP)
/-- Global countable conjunction closure for `QuasiEverywhere`. -/
theorem IsChoquetCapacity.quasiEverywhere_forall_nat {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) (hsub : IsSubadditiveCapacity C)
    {P : ℕ → X → Prop} (hP : ∀ k, QuasiEverywhere C (P k)) :
    QuasiEverywhere C (fun x ↦ ∀ k, P k x) :=
  quasiEverywhereOn_univ_iff.1
    (hC.quasiEverywhereOn_forall_nat hsub fun k ↦ quasiEverywhereOn_univ_iff.2 (hP k))
/-- **Capacitability of compactly exhausted open sets.** -/
theorem IsChoquetCapacity.isCapacitable_of_isOpen_eq_iUnion_isCompact {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) {U : Set X} (hU : IsOpen U) {K : ℕ → Set X}
    (hK_mono : Monotone K) (hK_comp : ∀ k, IsCompact (K k)) (hU_eq : U = ⋃ k, K k) :
    IsCapacitable C U :=
  ⟨le_antisymm (innerCompactCapacity_le hC.mono U)
    ((congrArg C hU_eq).trans (hC.iUnion_of_monotone hK_mono) |>.trans_le <|
      iSup_le fun k ↦ le_innerCompactCapacity (hU_eq ▸ subset_iUnion K k) (hK_comp k)),
    (outerOpenCapacity_of_isOpen hC.mono hU).symm⟩
/-- Capacitability of `Set.univ` on a weakly locally compact `σ`-compact space. -/
theorem IsChoquetCapacity.isCapacitable_univ_of_sigmaCompact [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C) :
    IsCapacitable C (univ : Set X) :=
  let E := CompactExhaustion.choice X
  hC.isCapacitable_of_isOpen_eq_iUnion_isCompact isOpen_univ E.subset E.isCompact E.iUnion_eq.symm
/-- **Capacitability of neighborhood-intersected compact sets.** -/
theorem IsChoquetCapacity.isCapacitable_of_isCompact_eq_iInter_isCompact {C : Set X → ℝ≥0∞}
    (hC : IsChoquetCapacity C) {K : Set X} (hK : IsCompact K) {L : ℕ → Set X}
    (hL_anti : Antitone L) (hL_comp : ∀ k, IsCompact (L k))
    (hK_int : ∀ k, K ⊆ interior (L k)) (hK_eq : K = ⋂ k, L k) : IsCapacitable C K :=
  ⟨innerCompactCapacity_of_isCompact hC.mono hK,
    le_antisymm (le_outerOpenCapacity hC.mono K) <|
      (le_iInf fun k ↦ outerOpenCapacity_le (hK_int k) isOpen_interior).trans <|
        (iInf_mono fun _ ↦ hC.mono interior_subset).trans_eq <|
          (hC.iInter_of_antitone_isCompact hL_anti hL_comp).symm.trans (congrArg C hK_eq.symm)⟩

end ChoquetProperties

section ChoquetProperMetric

/-- Every open subset of a proper pseudometric space is `C`-capacitable. -/
theorem IsChoquetCapacity.isCapacitable_isOpen_of_properSpace {Y : Type*} [PseudoMetricSpace Y]
    [ProperSpace Y] {C : Set Y → ℝ≥0∞} (hC : IsChoquetCapacity C) {U : Set Y} (hU : IsOpen U) :
    IsCapacitable C U := by
  let E := CompactExhaustion.choice Y
  let K : ℕ → Set Y := fun k ↦
    E k ∩ {x : Y | ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ Metric.infEDist x Uᶜ}
  have hsub (k : ℕ) : K k ⊆ U := fun x hx ↦ by
    have hne : x ∉ closure Uᶜ := Metric.mem_closure_iff_infEDist_zero.not.2
      ((ENNReal.ofReal_pos.2 (by positivity)).trans_le hx.2).ne'
    rw [hU.isClosed_compl.closure_eq] at hne; exact not_not.1 hne
  have hunion : U = ⋃ k, K k := Subset.antisymm (fun x hx ↦ by
    obtain ⟨n₁, hn₁⟩ := E.exists_mem x
    obtain ⟨ε, hε_pos, hε_lt⟩ := Metric.exists_real_pos_lt_infEDist_of_notMem_closure
      (by rw [hU.isClosed_compl.closure_eq]; exact not_not.2 hx)
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hε_pos
    exact mem_iUnion.2 ⟨max n₁ n₂, E.subset (le_max_left _ _) hn₁,
      (ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1)).trans hn₂.le)).trans
        hε_lt.le⟩) (iUnion_subset hsub)
  exact hC.isCapacitable_of_isOpen_eq_iUnion_isCompact (K := K) hU
    (fun i j hij x hx ↦ ⟨E.subset hij hx.1, (ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1))).trans hx.2⟩)
    (fun k ↦ (E.isCompact k).inter_right (isClosed_le continuous_const Metric.continuous_infEDist))
    hunion
/-- Every compact subset of a proper metric space is `C`-capacitable via closed thickenings. -/
theorem IsChoquetCapacity.isCapacitable_isCompact_of_properSpace {Y : Type*} [MetricSpace Y]
    [ProperSpace Y] {C : Set Y → ℝ≥0∞} (hC : IsChoquetCapacity C) {K : Set Y} (hK : IsCompact K) :
    IsCapacitable C K := by
  let L : ℕ → Set Y := fun k ↦ Metric.cthickening (1 / ((k : ℝ) + 1)) K
  have hanti : Antitone L := fun i j hij ↦
    Metric.cthickening_mono (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)) K
  have hint : ∀ k, K ⊆ interior (L k) := fun k ↦
    (Metric.self_subset_thickening (by positivity) K).trans
      (Metric.thickening_subset_interior_cthickening _ K)
  have hcl : closure K = ⋂ δ ∈ range (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)), Metric.cthickening δ K :=
    Metric.closure_eq_iInter_cthickening' K _ fun ε hε ↦
      let ⟨k, hk⟩ := exists_nat_one_div_lt hε; ⟨_, ⟨k, rfl⟩, by positivity, hk.le⟩
  rw [hK.isClosed.closure_eq, biInter_range] at hcl
  exact hC.isCapacitable_of_isCompact_eq_iInter_isCompact hK hanti (fun _ ↦ hK.cthickening)
    hint hcl
/-- Every opens-measurable measure finite on compact sets on a Hausdorff space is a Choquet
capacity. -/
theorem isChoquetCapacity_measure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    IsChoquetCapacity μ :=
  ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun _ hA ↦ hA.measure_iUnion, fun _ hK hK_comp ↦
    hK.measure_iInter (fun k ↦ (hK_comp k).isClosed.nullMeasurableSet)
      ⟨0, (hK_comp 0).measure_lt_top.ne⟩⟩

end ChoquetProperMetric

section KernelCapacity
variable {X Y : Type*} [MeasurableSpace Y]

/-- Kernel potential `𝓚_k^ν f(x) = ∫⁻ y, k x y * f y ∂ν` of `f : Y → ℝ≥0∞`. -/
@[expose] def kernelPotential (ν : Measure Y) (k : X → Y → ℝ≥0∞) (f : Y → ℝ≥0∞) (x : X) :
    ℝ≥0∞ := ∫⁻ y, k x y * f y ∂ν
/-- Definitional equation for `kernelPotential`. -/
theorem kernelPotential_def (ν : Measure Y) (k : X → Y → ℝ≥0∞) (f : Y → ℝ≥0∞) :
    kernelPotential ν k f = fun x ↦ ∫⁻ y, k x y * f y ∂ν := rfl
/-- Pointwise evaluation `kernelPotential ν k f x = ∫⁻ y, k x y * f y ∂ν`. -/
@[grind =] theorem kernelPotential_apply (ν : Measure Y) (k : X → Y → ℝ≥0∞) (f : Y → ℝ≥0∞)
    (x : X) : kernelPotential ν k f x = ∫⁻ y, k x y * f y ∂ν := rfl
/-- The kernel potential of the zero function vanishes identically. -/
@[simp] theorem kernelPotential_zero (ν : Measure Y) (k : X → Y → ℝ≥0∞) (x : X) :
    kernelPotential ν k 0 x = 0 := by simp [kernelPotential]
/-- Monotonicity of `kernelPotential ν k` in the density `f`. -/
@[gcongr] theorem kernelPotential_mono {ν : Measure Y} {k : X → Y → ℝ≥0∞} {f g : Y → ℝ≥0∞}
    (hfg : f ≤ g) (x : X) : kernelPotential ν k f x ≤ kernelPotential ν k g x :=
  lintegral_mono fun y ↦ mul_le_mul_right (hfg y) (k x y)
/-- Positive homogeneity `𝓚_k^ν (c • f) x = c * 𝓚_k^ν f x` for `c ≠ ⊤`. -/
theorem kernelPotential_const_mul {ν : Measure Y} {k : X → Y → ℝ≥0∞} (f : Y → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (x : X) :
    kernelPotential ν k (fun y ↦ c * f y) x = c * kernelPotential ν k f x := by
  simp only [kernelPotential_apply]
  rw [show (fun y ↦ k x y * (c * f y)) = fun y ↦ c * (k x y * f y) from
    funext fun y ↦ mul_left_comm (k x y) c (f y), lintegral_const_mul' c _ hc]
/-- Admissibility `Measurable f ∧ ∀ x ∈ E, 1 ≤ kernelPotential ν k f x` for `(k, p)`-capacity. -/
@[expose] def IsKernelCapAdmissible (ν : Measure Y) (k : X → Y → ℝ≥0∞) (E : Set X)
    (f : Y → ℝ≥0∞) : Prop := Measurable f ∧ ∀ x ∈ E, 1 ≤ kernelPotential ν k f x
/-- Definitional equation for `IsKernelCapAdmissible`. -/
theorem isKernelCapAdmissible_def (ν : Measure Y) (k : X → Y → ℝ≥0∞) (E : Set X) (f : Y → ℝ≥0∞) :
    IsKernelCapAdmissible ν k E f = (Measurable f ∧ ∀ x ∈ E, 1 ≤ kernelPotential ν k f x) := rfl
/-- Equivalence unfolding `IsKernelCapAdmissible ν k E f` to measurability of `f` and
`1 ≤ kernelPotential ν k f x` on `E`. -/
@[grind =] theorem isKernelCapAdmissible_iff {ν : Measure Y} {k : X → Y → ℝ≥0∞} {E : Set X}
    {f : Y → ℝ≥0∞} :
    IsKernelCapAdmissible ν k E f ↔ Measurable f ∧ ∀ x ∈ E, 1 ≤ kernelPotential ν k f x := Iff.rfl
/-- Every `(k, p)`-capacity admissible density is measurable. -/
theorem IsKernelCapAdmissible.measurable {ν : Measure Y} {k : X → Y → ℝ≥0∞} {E : Set X}
    {f : Y → ℝ≥0∞} (hf : IsKernelCapAdmissible ν k E f) : Measurable f := hf.1
/-- An admissible density for `E` satisfies `1 ≤ kernelPotential ν k f x` for all `x ∈ E`. -/
theorem IsKernelCapAdmissible.one_le_kernelPotential {ν : Measure Y} {k : X → Y → ℝ≥0∞}
    {E : Set X} {f : Y → ℝ≥0∞} (hf : IsKernelCapAdmissible ν k E f) {x : X} (hx : x ∈ E) :
    1 ≤ kernelPotential ν k f x := hf.2 x hx
/-- Increasing a measurable density preserves `IsKernelCapAdmissible`. -/
theorem IsKernelCapAdmissible.mono {ν : Measure Y} {k : X → Y → ℝ≥0∞} {E : Set X}
    {f g : Y → ℝ≥0∞} (hf : IsKernelCapAdmissible ν k E f) (hg : Measurable g) (hfg : f ≤ g) :
    IsKernelCapAdmissible ν k E g :=
  ⟨hg, fun x hx ↦ (hf.2 x hx).trans (kernelPotential_mono hfg x)⟩
/-- `IsKernelCapAdmissible` is antitone in the target set `E`. -/
theorem IsKernelCapAdmissible.anti {ν : Measure Y} {k : X → Y → ℝ≥0∞} {E₁ E₂ : Set X}
    {f : Y → ℝ≥0∞} (hE : E₁ ⊆ E₂) (hf : IsKernelCapAdmissible ν k E₂ f) :
    IsKernelCapAdmissible ν k E₁ f := ⟨hf.1, fun x hx ↦ hf.2 x (hE hx)⟩
/-- Every measurable density is `IsKernelCapAdmissible` for `∅`. -/
theorem isKernelCapAdmissible_empty (ν : Measure Y) (k : X → Y → ℝ≥0∞) {f : Y → ℝ≥0∞}
    (hf : Measurable f) : IsKernelCapAdmissible ν k ∅ f := ⟨hf, by simp⟩
/-- Meyer's variational `(k, p)`-capacity `Cap_{k, p}^ν(E) = inf {∫⁻ y, f y ^ p ∂ν}`. -/
@[expose] def kernelCapacity (ν : Measure Y) (k : X → Y → ℝ≥0∞) (p : ℝ) (E : Set X) : ℝ≥0∞ :=
  sInf ((fun f : Y → ℝ≥0∞ ↦ ∫⁻ y, f y ^ p ∂ν) '' {f | IsKernelCapAdmissible ν k E f})
/-- Definitional equation for `kernelCapacity`. -/
theorem kernelCapacity_def (ν : Measure Y) (k : X → Y → ℝ≥0∞) (p : ℝ) (E : Set X) :
    kernelCapacity ν k p E =
      sInf ((fun f : Y → ℝ≥0∞ ↦ ∫⁻ y, f y ^ p ∂ν) '' {f | IsKernelCapAdmissible ν k E f}) := rfl
/-- Any admissible density `f` for `E` gives `kernelCapacity ν k p E ≤ ∫⁻ y, f y ^ p ∂ν`. -/
theorem kernelCapacity_le_lintegral {ν : Measure Y} {k : X → Y → ℝ≥0∞} {p : ℝ} {E : Set X}
    {f : Y → ℝ≥0∞} (hf : IsKernelCapAdmissible ν k E f) :
    kernelCapacity ν k p E ≤ ∫⁻ y, f y ^ p ∂ν := sInf_le ⟨f, hf, rfl⟩
/-- Lower-bound characterization of `kernelCapacity ν k p E` over admissible densities `f`. -/
theorem le_kernelCapacity_iff {ν : Measure Y} {k : X → Y → ℝ≥0∞} {p : ℝ} {E : Set X} {c : ℝ≥0∞} :
    c ≤ kernelCapacity ν k p E ↔
      ∀ f : Y → ℝ≥0∞, IsKernelCapAdmissible ν k E f → c ≤ ∫⁻ y, f y ^ p ∂ν := by
  rw [kernelCapacity_def, sInf_image, le_iInf_iff]; simp
/-- For `0 < p`, `kernelCapacity ν k p ∅ = 0`. -/
@[simp] theorem kernelCapacity_empty (ν : Measure Y) (k : X → Y → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    kernelCapacity ν k p ∅ = 0 :=
  nonpos_iff_eq_zero.1 ((kernelCapacity_le_lintegral
    (isKernelCapAdmissible_empty ν k (f := 0) measurable_const)).trans
    (by simp [ENNReal.zero_rpow_of_pos hp]))
/-- Monotonicity of `kernelCapacity` under set inclusion. -/
@[gcongr] theorem kernelCapacity_mono (ν : Measure Y) (k : X → Y → ℝ≥0∞) (p : ℝ) {E₁ E₂ : Set X}
    (hE : E₁ ⊆ E₂) : kernelCapacity ν k p E₁ ≤ kernelCapacity ν k p E₂ :=
  le_kernelCapacity_iff.2 fun _ hf ↦ kernelCapacity_le_lintegral (hf.anti hE)
/-- **Countable subadditivity of variational `(k, p)`-capacity** (`0 < p`). -/
theorem kernelCapacity_iUnion_le (ν : Measure Y) (k : X → Y → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (E : ℕ → Set X) :
    kernelCapacity ν k p (⋃ m : ℕ, E m) ≤ ∑' m : ℕ, kernelCapacity ν k p (E m) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.2 hε).ne' ℕ
  have hex (m : ℕ) : ∃ f : Y → ℝ≥0∞, IsKernelCapAdmissible ν k (E m) f ∧
      ∫⁻ y, f y ^ p ∂ν < kernelCapacity ν k p (E m) + δ m := by
    have hlt := ENNReal.lt_add_right ((le_tsum (fun j ↦ kernelCapacity ν k p (E j)) m).trans_lt
      hsum).ne (ENNReal.coe_ne_zero.2 (hδ_pos m).ne')
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt'⟩ := sInf_lt_iff.1 (kernelCapacity_def ν k p (E m) ▸ hlt)
    exact ⟨f, hf, hlt'⟩
  choose f hf_adm hf_int using hex
  let f_tot : Y → ℝ≥0∞ := fun y ↦ (∑' m : ℕ, f m y ^ p) ^ (1 / p)
  have hmeas_tot : Measurable f_tot :=
    (measurable_tsum_ennreal fun m ↦ (hf_adm m).1.pow_const p).pow_const (1 / p)
  have hle_tot (m : ℕ) : f m ≤ f_tot := fun y ↦ by
    calc f m y = (f m y ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ f_tot y := ENNReal.rpow_le_rpow (le_tsum (fun j ↦ f j y ^ p) m) (one_div_nonneg.2 hp.le)
  have hadm_tot : IsKernelCapAdmissible ν k (⋃ m : ℕ, E m) f_tot :=
    ⟨hmeas_tot, fun x hx ↦ let ⟨m, hm⟩ := mem_iUnion.1 hx
      ((hf_adm m).mono hmeas_tot (hle_tot m)).2 x hm⟩
  calc kernelCapacity ν k p (⋃ m : ℕ, E m)
      ≤ ∫⁻ y, (∑' m : ℕ, f m y ^ p) ∂ν := (kernelCapacity_le_lintegral hadm_tot).trans_eq <|
        lintegral_congr fun y ↦ by
          dsimp only [f_tot]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ = ∑' m : ℕ, ∫⁻ y, f m y ^ p ∂ν :=
        lintegral_tsum fun m ↦ ((hf_adm m).1.pow_const p).aemeasurable
    _ ≤ (∑' m : ℕ, kernelCapacity ν k p (E m)) + ε :=
        (tsum_le_tsum fun m ↦ (hf_int m).le).trans (tsum_add.trans_le (by gcongr))
/-- Bundled `OuterMeasure X` induced by `kernelCapacity ν k p` for `0 < p`. -/
@[expose] def kernelCapacityOuterMeasure (ν : Measure Y) (k : X → Y → ℝ≥0∞) (p : ℝ)
    (hp : 0 < p) : OuterMeasure X :=
  { measureOf := kernelCapacity ν k p, empty := kernelCapacity_empty ν k hp
    mono := fun h ↦ kernelCapacity_mono ν k p h
    iUnion_nat := fun E _ ↦ kernelCapacity_iUnion_le ν k hp E }
/-- Evaluation of `kernelCapacityOuterMeasure` agrees with `kernelCapacity`. -/
@[simp, grind =] theorem kernelCapacityOuterMeasure_apply (ν : Measure Y) (k : X → Y → ℝ≥0∞)
    (p : ℝ) (hp : 0 < p) (E : Set X) :
    kernelCapacityOuterMeasure ν k p hp E = kernelCapacity ν k p E := rfl
/-- Binary subadditivity of `kernelCapacity` for `0 < p`. -/
theorem kernelCapacity_union_le (ν : Measure Y) (k : X → Y → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (E₁ E₂ : Set X) :
    kernelCapacity ν k p (E₁ ∪ E₂) ≤ kernelCapacity ν k p E₁ + kernelCapacity ν k p E₂ :=
  measure_union_le (μ := kernelCapacityOuterMeasure ν k p hp) E₁ E₂
/-- **Capacitary weak-type `(p, p)` superlevel inequality.** -/
theorem mul_kernelCapacity_superlevel_le (ν : Measure Y) (k : X → Y → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    {f : Y → ℝ≥0∞} (hf : Measurable f) {t : ℝ≥0} (ht : 0 < t) :
    (t : ℝ≥0∞) ^ p * kernelCapacity ν k p {x : X | (t : ℝ≥0∞) ≤ kernelPotential ν k f x} ≤
      ∫⁻ y, f y ^ p ∂ν := by
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht.ne'
  have ht_top : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hinv_ne_top : (t : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 ht0
  have hadm : IsKernelCapAdmissible ν k {x : X | (t : ℝ≥0∞) ≤ kernelPotential ν k f x}
      (fun y ↦ (t : ℝ≥0∞)⁻¹ * f y) := ⟨hf.const_mul _, fun x hx ↦ by
    rw [kernelPotential_const_mul f hinv_ne_top]
    have hx' : (t : ℝ≥0∞) ≤ kernelPotential ν k f x := hx
    exact (ENNReal.inv_mul_cancel ht0 ht_top).symm.trans_le (by gcongr)⟩
  calc (t : ℝ≥0∞) ^ p * kernelCapacity ν k p {x : X | (t : ℝ≥0∞) ≤ kernelPotential ν k f x}
      ≤ (t : ℝ≥0∞) ^ p * (((t : ℝ≥0∞)⁻¹) ^ p * ∫⁻ y, f y ^ p ∂ν) :=
        (mul_le_mul_right (kernelCapacity_le_lintegral hadm) _).trans_eq <| by
          congr 1; simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hinv_ne_top)
    _ = ∫⁻ y, f y ^ p ∂ν := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.mul_inv_cancel ht0 ht_top, ENNReal.one_rpow, one_mul]
/-- Sufficient `Lᵖ` infinite-potential condition for `kernelCapacity ν k p E = 0` (`0 < p`). -/
theorem kernelCapacity_eq_zero_of_exists_kernelPotential_eq_top {ν : Measure Y}
    {k : X → Y → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {E : Set X} {g : Y → ℝ≥0∞}
    (hg_meas : Measurable g) (hg_int : ∫⁻ y, g y ^ p ∂ν < ⊤)
    (hg_top : ∀ x ∈ E, kernelPotential ν k g x = ⊤) : kernelCapacity ν k p E = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  set I := ∫⁻ y, g y ^ p ∂ν
  have hI1 : I + 1 ≠ 0 ∧ I + 1 ≠ ⊤ :=
    ⟨by simp, ENNReal.add_ne_top.2 ⟨hg_int.ne, ENNReal.one_ne_top⟩⟩
  have hq : 0 < (ε : ℝ≥0∞) / (I + 1) ∧ (ε : ℝ≥0∞) / (I + 1) < ⊤ :=
    ⟨ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' hI1.2, ENNReal.div_lt_top ENNReal.coe_ne_top hI1.1⟩
  let c : ℝ≥0∞ := ((ε : ℝ≥0∞) / (I + 1)) ^ (1 / p)
  have hc_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le) hq.2.ne
  have hadm : IsKernelCapAdmissible ν k E (fun y ↦ c * g y) := ⟨hg_meas.const_mul c, fun x hx ↦ by
    rw [kernelPotential_const_mul g hc_top, hg_top x hx,
      ENNReal.mul_top (ENNReal.rpow_pos hq.1 hq.2.ne).ne']; exact le_top⟩
  calc kernelCapacity ν k p E
      ≤ c ^ p * I := (kernelCapacity_le_lintegral hadm).trans_eq <| by
          simp_rw [ENNReal.mul_rpow_of_nonneg c _ hp.le]
          exact lintegral_const_mul' (c ^ p) _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc_top)
    _ ≤ ((ε : ℝ≥0∞) / (I + 1)) * (I + 1) := by
          dsimp only [c]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
          gcongr; exact le_self_add
    _ = ε := ENNReal.div_mul_cancel hI1.1 hI1.2
/-- **`Lᵖ` characterization of `Cap_{k, p}^ν`-polar sets** (`1 ≤ p`). -/
theorem kernelCapacity_eq_zero_iff {ν : Measure Y} {k : X → Y → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    {E : Set X} :
    kernelCapacity ν k p E = 0 ↔
      ∃ g : Y → ℝ≥0∞, Measurable g ∧ ∫⁻ y, g y ^ p ∂ν < ⊤ ∧
        ∀ x ∈ E, kernelPotential ν k g x = ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun hcap ↦ ?_, fun ⟨g, hgm, hgi, hgt⟩ ↦
    kernelCapacity_eq_zero_of_exists_kernelPotential_eq_top hp0 hgm hgi hgt⟩
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero' ℝ≥0∞) ℕ
  have hex (m : ℕ) : ∃ f : Y → ℝ≥0∞, IsKernelCapAdmissible ν k E f ∧
      ∫⁻ y, f y ^ p ∂ν < (δ m : ℝ≥0∞) ^ p := by
    have hlt : kernelCapacity ν k p E < (δ m : ℝ≥0∞) ^ p :=
      hcap ▸ ENNReal.rpow_pos (ENNReal.coe_pos.2 (hδ_pos m)) ENNReal.coe_ne_top
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt'⟩ := sInf_lt_iff.1 (kernelCapacity_def ν k p E ▸ hlt)
    exact ⟨f, hf, hlt'⟩
  choose f hf_adm hf_int using hex
  let g : Y → ℝ≥0∞ := fun y ↦ ∑' m : ℕ, f m y
  have hg_meas : Measurable g := measurable_tsum_ennreal fun m ↦ (hf_adm m).1
  have hg_norm : (∫⁻ y, g y ^ p ∂ν) ^ (1 / p) ≤ 1 :=
    (lintegral_tsum_Lp_le ν hp fun m ↦ (hf_adm m).1).trans <|
      (tsum_le_tsum fun m ↦ ((ENNReal.rpow_le_rpow (hf_int m).le (one_div_nonneg.2 hp0.le)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]))).trans hδ_sum.le
  have hg_int : ∫⁻ y, g y ^ p ∂ν < ⊤ := by
    have hle1 : ∫⁻ y, g y ^ p ∂ν ≤ 1 := by
      calc ∫⁻ y, g y ^ p ∂ν = ((∫⁻ y, g y ^ p ∂ν) ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ 1 := (ENNReal.rpow_le_rpow hg_norm hp0.le).trans_eq (ENNReal.one_rpow p)
    exact hle1.trans_lt ENNReal.one_lt_top
  refine ⟨g, hg_meas, hg_int, fun x hx ↦ eq_top_iff.2 <|
    ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
  refine (by exact_mod_cast hN.le : (r : ℝ≥0∞) ≤ N).trans ?_
  calc (N : ℝ≥0∞) = ∑ _m ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ y, ∑ m ∈ Finset.range N, k x y * f m y ∂ν :=
        (Finset.sum_le_sum fun m _ ↦ (hf_adm m).2 x hx).trans (sum_lintegral_le_lintegral_sum _ _ _)
    _ ≤ ∫⁻ y, k x y * g y ∂ν := lintegral_mono fun y ↦ by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (sum_le_tsum (f := fun m ↦ f m y) (Finset.range N)) (k x y)

end KernelCapacity

section RelativeSobolevCapacity

private lemma lintegral_enorm_rpow_eq_eLpNorm_rpow {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {p : ℝ} (hp : 0 < p) {g : α → G}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = eLpNorm g (ENNReal.ofReal p) μ ^ p := by
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hpE_top : pE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto : pE.toReal = p := ENNReal.toReal_ofReal hp.le
  calc ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ∫⁻ x, ‖g x‖ₑ ^ pE.toReal ∂μ := by rw [hto]
    _ = eLpNorm' g pE.toReal μ ^ pE.toReal :=
        lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hpE0 hpE_top)
    _ = eLpNorm g pE μ ^ p := by rw [← eLpNorm_eq_eLpNorm' hpE0 hpE_top hg, hto]

private lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcd.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 0 + 1, by positivity, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
  · have hzero : deriv Real.smoothTransition t = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
          (Iio_mem_nhds hlt) fun _ hs ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt hs))).deriv
      · exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
          (Ioi_mem_nhds hgt) fun _ hs ↦ Real.smoothTransition.one_of_one_le (le_of_lt hs))).deriv
    rw [hzero, norm_zero]; positivity

private lemma exists_smoothTransition_testFunction {E_sp : Type*} [NormedAddCommGroup E_sp]
    [InnerProductSpace ℝ E_sp] [FiniteDimensional ℝ E_sp] {Ω : Opens E_sp} {M : ℝ}
    (hM : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M) (φ : 𝓓(Ω, ℝ)) :
    ∃ ψ : 𝓓(Ω, ℝ), (∀ x, ψ x = Real.smoothTransition (φ x)) ∧
      ∀ x, ‖gradient (ψ : E_sp → ℝ) x‖ ≤ M * ‖gradient (φ : E_sp → ℝ) x‖ := by
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hsupp : Function.support (fun x ↦ Real.smoothTransition (φ x)) ⊆
      Function.support (φ : E_sp → ℝ) := fun x hx ↦ by
    simp only [Function.mem_support, ne_eq] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl])
  refine ⟨⟨_, hcd_st.comp φ.contDiff, φ.hasCompactSupport.mono' (hsupp.trans subset_closure),
    (closure_mono hsupp).trans φ.tsupport_subset⟩, fun _ ↦ rfl, fun x ↦ ?_⟩
  have hfg : fderiv ℝ (fun y ↦ Real.smoothTransition (φ y)) x =
      (deriv Real.smoothTransition (φ x)) • fderiv ℝ (φ : E_sp → ℝ) x :=
    ((hcd_st.differentiable (by simp) (φ x)).hasDerivAt.comp_hasFDerivAt
      x (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
  change ‖fderiv ℝ (fun y ↦ Real.smoothTransition (φ y)) x‖ ≤ _
  rw [hfg, norm_smul]; exact mul_le_mul_of_nonneg_right (hM (φ x)) (norm_nonneg _)

private lemma finset_sum_testFunction_apply {E_sp : Type*} [NormedAddCommGroup E_sp]
    [NormedSpace ℝ E_sp] {Ω : Opens E_sp} {ι : Type*}
    (S : Finset ι) (ψ : ι → 𝓓(Ω, ℝ)) (x : E_sp) :
    (∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) x = ∑ k ∈ S, ψ k x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    exact congrArg (ψ j x + ·) ih

private lemma gradient_finset_sum_testFunction {E_sp : Type*} [NormedAddCommGroup E_sp]
    [InnerProductSpace ℝ E_sp] [FiniteDimensional ℝ E_sp] {Ω : Opens E_sp} {ι : Type*}
    (S : Finset ι) (ψ : ι → 𝓓(Ω, ℝ)) (x : E_sp) :
    gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x =
      ∑ k ∈ S, gradient (ψ k : E_sp → ℝ) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gradient]
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    have h1 : DifferentiableAt ℝ (ψ j : E_sp → ℝ) x := (ψ j).contDiff.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ ((∑ k ∈ t, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x :=
      (∑ k ∈ t, ψ k : 𝓓(Ω, ℝ)).contDiff.differentiable (by simp) x
    simp only [gradient, FunLike.coe_add, fderiv_add h1 h2, map_add]
    exact congrArg (_ + ·) ih

private lemma sum_half_pow_succ_le_one (S : Finset ℕ) :
    ∑ k ∈ S, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hrange (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsub : S ⊆ Finset.range (S.sup id + 1) := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S.sup id + 1) := by positivity
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((hrange _).trans_le (by linarith))

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (S : Finset ι) {a : ι → ℝ} (ha : ∀ k ∈ S, 0 ≤ a k) :
    (∑ k ∈ S, a k) ^ p ≤ ∑ k ∈ S, a k ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    exact (Real.rpow_add_le_add_rpow (ha j (Finset.mem_insert_self j t))
      (Finset.sum_nonneg fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)) hp0.le hp1).trans
      (add_le_add le_rfl (ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)))

section GeneralInnerProduct
variable {E_sp : Type*} [NormedAddCommGroup E_sp] [InnerProductSpace ℝ E_sp]
  [FiniteDimensional ℝ E_sp] [MeasurableSpace E_sp]
/-- Variational relative Sobolev `p`-capacity `cap_p^m(K, Ω)` of `K ⊆ E_sp` in `Ω : Opens E_sp`. -/
@[expose] def relSobolevCapacity (m : Measure E_sp) (p : ℝ) (K : Set E_sp)
    (Ω : Opens E_sp) : ℝ≥0∞ :=
  sInf ((fun φ : 𝓓(Ω, ℝ) ↦ ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m) ''
    {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x})
/-- Definitional equation for `relSobolevCapacity`. -/
theorem relSobolevCapacity_def (m : Measure E_sp) (p : ℝ) (K : Set E_sp)
    (Ω : Opens E_sp) :
    relSobolevCapacity m p K Ω =
      sInf ((fun φ : 𝓓(Ω, ℝ) ↦ ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m) ''
        {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x}) := rfl
/-- Any test function `φ : 𝓓(Ω, ℝ)` with `1 ≤ φ` on `K` upper-bounds `relSobolevCapacity`. -/
theorem relSobolevCapacity_le_lintegral (m : Measure E_sp) (p : ℝ)
    {K : Set E_sp} {Ω : Opens E_sp} {φ : 𝓓(Ω, ℝ)} (hφ : ∀ x ∈ K, 1 ≤ φ x) :
    relSobolevCapacity m p K Ω ≤ ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m :=
  sInf_le ⟨φ, hφ, rfl⟩
/-- Lower-bound characterization of `relSobolevCapacity m p K Ω` over test functions in
`𝓓(Ω, ℝ)` satisfying `1 ≤ φ` on `K`. -/
theorem le_relSobolevCapacity_iff {m : Measure E_sp} {p : ℝ}
    {K : Set E_sp} {Ω : Opens E_sp} {c : ℝ≥0∞} :
    c ≤ relSobolevCapacity m p K Ω ↔
      ∀ φ : 𝓓(Ω, ℝ), (∀ x ∈ K, 1 ≤ φ x) →
        c ≤ ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m := by
  rw [relSobolevCapacity_def, sInf_image, le_iInf_iff]; simp
private lemma setLIntegral_enorm_gradient_rpow_eq_lintegral (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) {Ω : Opens E_sp} (φ : 𝓓(Ω, ℝ)) :
    ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m =
      ∫⁻ x, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m :=
  setLIntegral_eq_of_support_subset fun _ hx ↦ by
    rw [Function.mem_support] at hx
    exact by_contra fun hxΩ ↦ hx (by
      simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h),
        ENNReal.zero_rpow_of_pos hp])
/-- For `0 < p`, `relSobolevCapacity m p ∅ Ω = 0`. -/
@[simp] theorem relSobolevCapacity_empty (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) (Ω : Opens E_sp) : relSobolevCapacity m p ∅ Ω = 0 :=
  nonpos_iff_eq_zero.1 ((relSobolevCapacity_le_lintegral m p (φ := (0 : 𝓓(Ω, ℝ)))
    (by simp)).trans (by simp [ENNReal.zero_rpow_of_pos hp]))
/-- Monotonicity of `relSobolevCapacity` in `K₁ ⊆ K₂`. -/
@[gcongr] theorem relSobolevCapacity_mono_set (m : Measure E_sp) (p : ℝ)
    {K₁ K₂ : Set E_sp} (hK : K₁ ⊆ K₂) (Ω : Opens E_sp) :
    relSobolevCapacity m p K₁ Ω ≤ relSobolevCapacity m p K₂ Ω :=
  le_relSobolevCapacity_iff.2 fun _ hφ ↦
    relSobolevCapacity_le_lintegral m p fun x hx ↦ hφ x (hK hx)
/-- **Domain antitonicity of relative Sobolev `p`-capacity** via zero extension of `𝓓(Ω₁, ℝ)`. -/
theorem relSobolevCapacity_anti_domain (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) (K : Set E_sp) {Ω₁ Ω₂ : Opens E_sp} (hΩ : Ω₁ ≤ Ω₂) :
    relSobolevCapacity m p K Ω₂ ≤ relSobolevCapacity m p K Ω₁ :=
  le_relSobolevCapacity_iff.2 fun φ hφ ↦
    (relSobolevCapacity_le_lintegral m p (φ := φ.extendDomain hΩ)
      fun x hx ↦ by simpa using hφ x hx).trans_eq <| by
      rw [setLIntegral_enorm_gradient_rpow_eq_lintegral m hp (φ.extendDomain hΩ),
        setLIntegral_enorm_gradient_rpow_eq_lintegral m hp φ, TestFunction.coe_extendDomain]
/-- If `¬ K ⊆ Ω`, no test function in `𝓓(Ω, ℝ)` satisfies `1 ≤ φ` on `K`, so the capacity is `⊤`. -/
theorem relSobolevCapacity_eq_top_of_not_subset (m : Measure E_sp) (p : ℝ)
    {K : Set E_sp} {Ω : Opens E_sp} (hnot : ¬ K ⊆ Ω) : relSobolevCapacity m p K Ω = ⊤ :=
  let ⟨x₀, hx₀K, hx₀Ω⟩ := not_subset.1 hnot
  eq_top_iff.2 <| le_relSobolevCapacity_iff.2 fun φ hφ ↦
    False.elim (by linarith [hφ x₀ hx₀K, show φ x₀ = 0 from φ.zero_on_compl hx₀Ω])
/-- Smooth-bump finiteness of `relSobolevCapacity` on `closedBall c r` when `closedBall c R ⊆ Ω`
(`0 < r < R`, `0 < p`). -/
theorem relSobolevCapacity_closedBall_lt_top [OpensMeasurableSpace E_sp] (m : Measure E_sp)
    [m.IsAddHaarMeasure] {p : ℝ} (hp : 0 < p) {Ω : Opens E_sp} {c : E_sp} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hball : Metric.closedBall c R ⊆ Ω) :
    relSobolevCapacity m p (Metric.closedBall c r) Ω < ⊤ := by
  let χ : ContDiffBump c := ⟨r, R, hr, hrR⟩
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq ▸ hball⟩
  have hmem := φ.hasCompactSupport.memLp_gradient (μ := m.restrict Ω) (p := ENNReal.ofReal p)
    (φ.contDiff.of_le (by simp))
  exact (relSobolevCapacity_le_lintegral m p (φ := φ)
    fun _ hx ↦ (χ.one_of_mem_closedBall hx).ge).trans_lt <|
    (lintegral_enorm_rpow_eq_eLpNorm_rpow hp hmem.aestronglyMeasurable).trans_lt <|
      ENNReal.rpow_lt_top_of_nonneg hp.le hmem.eLpNorm_lt_top.ne

/-- Choquet outer relative Sobolev `p`-capacity `cap_p^{m,*}(E, Ω)`, extending
`relSobolevCapacity` from compact subsets to open subsets via `innerCompactCapacity` and to
arbitrary subsets via `outerOpenCapacity`. -/
@[expose] def relSobolevOuterCapacity (m : Measure E_sp) (p : ℝ) (E : Set E_sp)
    (Ω : Opens E_sp) : ℝ≥0∞ :=
  outerOpenCapacity (innerCompactCapacity (fun K ↦ relSobolevCapacity m p K Ω)) E
/-- Unfolding equation for `relSobolevOuterCapacity`. -/
theorem relSobolevOuterCapacity_def (m : Measure E_sp) (p : ℝ) (E : Set E_sp) (Ω : Opens E_sp) :
    relSobolevOuterCapacity m p E Ω =
      outerOpenCapacity (innerCompactCapacity (fun K ↦ relSobolevCapacity m p K Ω)) E := rfl
/-- For `0 < p`, `relSobolevOuterCapacity m p ∅ Ω = 0`. -/
@[simp] theorem relSobolevOuterCapacity_empty (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) (Ω : Opens E_sp) : relSobolevOuterCapacity m p ∅ Ω = 0 :=
  outerOpenCapacity_empty (innerCompactCapacity_empty (relSobolevCapacity_empty m hp Ω))
/-- Monotonicity of `relSobolevOuterCapacity` in `E₁ ⊆ E₂`. -/
@[gcongr] theorem relSobolevOuterCapacity_mono_set (m : Measure E_sp) (p : ℝ)
    {E₁ E₂ : Set E_sp} (hE : E₁ ⊆ E₂) (Ω : Opens E_sp) :
    relSobolevOuterCapacity m p E₁ Ω ≤ relSobolevOuterCapacity m p E₂ Ω :=
  outerOpenCapacity_mono _ hE
/-- On open sets `U`, `relSobolevOuterCapacity` equals the inner compact supremum. -/
theorem relSobolevOuterCapacity_eq_innerCompactCapacity_of_isOpen (m : Measure E_sp) (p : ℝ)
    {U : Set E_sp} (hU : IsOpen U) (Ω : Opens E_sp) :
    relSobolevOuterCapacity m p U Ω =
      innerCompactCapacity (fun K ↦ relSobolevCapacity m p K Ω) U :=
  outerOpenCapacity_of_isOpen (fun _ _ h ↦ innerCompactCapacity_mono h) hU
/-- Domain antitonicity of `relSobolevOuterCapacity` along `Ω₁ ≤ Ω₂` (`0 < p`). -/
theorem relSobolevOuterCapacity_anti_domain (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) (E : Set E_sp) {Ω₁ Ω₂ : Opens E_sp} (hΩ : Ω₁ ≤ Ω₂) :
    relSobolevOuterCapacity m p E Ω₂ ≤ relSobolevOuterCapacity m p E Ω₁ :=
  le_outerOpenCapacity_iff.2 fun _ hEU hU ↦
    (outerOpenCapacity_le hEU hU).trans <| innerCompactCapacity_le_iff.2 fun K hKU hK ↦
      (relSobolevCapacity_anti_domain m hp K hΩ).trans
        (le_innerCompactCapacity (C := fun L ↦ relSobolevCapacity m p L Ω₁) hKU hK)
/-- If `¬ E ⊆ Ω`, then `relSobolevOuterCapacity m p E Ω = ⊤`. -/
theorem relSobolevOuterCapacity_eq_top_of_not_subset (m : Measure E_sp) (p : ℝ)
    {E : Set E_sp} {Ω : Opens E_sp} (hnot : ¬ E ⊆ Ω) :
    relSobolevOuterCapacity m p E Ω = ⊤ :=
  let ⟨x₀, hx₀E, hx₀Ω⟩ := not_subset.1 hnot
  eq_top_iff.2 <| le_outerOpenCapacity_iff.2 fun _ hEU _ ↦
    (relSobolevCapacity_eq_top_of_not_subset m p (K := {x₀})
      (fun h ↦ hx₀Ω (h rfl))).symm.trans_le
      (le_innerCompactCapacity (C := fun L ↦ relSobolevCapacity m p L Ω)
        (singleton_subset_iff.2 (hEU hx₀E)) isCompact_singleton)
/-- Upper comparison `relSobolevOuterCapacity ≤ relSobolevCapacity` on every set. -/
theorem relSobolevOuterCapacity_le_relSobolevCapacity (m : Measure E_sp) (p : ℝ)
    (E : Set E_sp) (Ω : Opens E_sp) :
    relSobolevOuterCapacity m p E Ω ≤ relSobolevCapacity m p E Ω := by
  rw [le_relSobolevCapacity_iff]
  intro φ hφ
  set I : ℝ≥0∞ := ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m
  have hbound : ∀ c : ℝ, 1 < c →
      relSobolevOuterCapacity m p E Ω ≤ ENNReal.ofReal (c ^ p) * I := fun c hc ↦ by
    have hc0 : 0 < c := zero_lt_one.trans hc
    let U : Set E_sp := {x : E_sp | 1 < c * φ x}
    have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.mul φ.contDiff.continuous)
    have hEU : E ⊆ U := fun x hx ↦ by
      have h1 := hφ x hx
      change 1 < c * φ x
      nlinarith
    refine (outerOpenCapacity_le hEU hUo).trans (innerCompactCapacity_le_iff.2 fun K hKU _ ↦ ?_)
    let ψ : 𝓓(Ω, ℝ) := c • φ
    have hψ_adm : ∀ x ∈ K, 1 ≤ ψ x := fun x hx ↦ (hKU hx).le
    have hψ_grad : ∀ x, ‖gradient (ψ : E_sp → ℝ) x‖ₑ ^ p =
        ENNReal.ofReal (c ^ p) * ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p := fun x ↦ by
      have hfg : fderiv ℝ (ψ : E_sp → ℝ) x = c • fderiv ℝ (φ : E_sp → ℝ) x := by
        change fderiv ℝ (fun y ↦ c * φ y) x = _
        exact fderiv_const_mul (φ.contDiff.differentiable (by simp) x) c
      rw [← ofReal_norm, ← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv,
        TauCeti.norm_gradient_eq_norm_fderiv, hfg, norm_smul, Real.norm_of_nonneg hc0.le,
        ENNReal.ofReal_mul hc0.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.ofReal_rpow_of_pos hc0]
    calc relSobolevCapacity m p K Ω
        ≤ ∫⁻ x in Ω, ‖gradient (ψ : E_sp → ℝ) x‖ₑ ^ p ∂m :=
            relSobolevCapacity_le_lintegral m p hψ_adm
      _ = ENNReal.ofReal (c ^ p) * I := by
            simp_rw [hψ_grad]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ p) * I)
      atTop (𝓝 (1 * I)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ p) atTop (𝓝 1) := by
      simpa using h1.rpow_const (Or.inl one_ne_zero)
    have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ p))
        atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal h2
    exact ENNReal.Tendsto.mul_const h3 (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    hbound (1 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
/-- On compact sets `K`, `relSobolevOuterCapacity` agrees with `relSobolevCapacity`. -/
theorem relSobolevOuterCapacity_eq_relSobolevCapacity_of_isCompact (m : Measure E_sp) (p : ℝ)
    {K : Set E_sp} (hK : IsCompact K) (Ω : Opens E_sp) :
    relSobolevOuterCapacity m p K Ω = relSobolevCapacity m p K Ω :=
  le_antisymm (relSobolevOuterCapacity_le_relSobolevCapacity m p K Ω)
    (le_outerOpenCapacity_iff.2 fun _ hKU _ ↦
      le_innerCompactCapacity (C := fun L ↦ relSobolevCapacity m p L Ω) hKU hK)

private lemma exists_finset_testFunctions_of_outerCap_zero (m : Measure E_sp) {p : ℝ}
    {Ω : Opens E_sp} {E : ℕ → Set E_sp}
    (hE : ∀ n, relSobolevOuterCapacity m p (E n) Ω = 0)
    {δ : ℕ → ℝ≥0∞} (hδ : ∀ n, 0 < δ n) {M : ℝ}
    (hM : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M) :
    ∃ U : Set E_sp, (⋃ n, E n) ⊆ U ∧ IsOpen U ∧
      ∀ K : Set E_sp, K ⊆ U → IsCompact K →
        ∃ (S : Finset ℕ) (φ ψ : ℕ → 𝓓(Ω, ℝ)),
          (∀ x ∈ K, 1 ≤ (∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) x) ∧
          (∀ k ∈ S, ∫⁻ x in Ω, ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p ∂m < δ k) ∧
          (∀ k x, ‖gradient (ψ k : E_sp → ℝ) x‖ ≤ M * ‖gradient (φ k : E_sp → ℝ) x‖) := by
  classical
  have hopen (n : ℕ) : ∃ V : Set E_sp, E n ⊆ V ∧ IsOpen V ∧
      innerCompactCapacity (fun K ↦ relSobolevCapacity m p K Ω) V < δ n := by
    have hlt : relSobolevOuterCapacity m p (E n) Ω < δ n := (hE n).trans_lt (hδ n)
    rw [relSobolevOuterCapacity_def, outerOpenCapacity_def] at hlt
    obtain ⟨_, ⟨V, ⟨hEV, hVo⟩, rfl⟩, hVlt⟩ := sInf_lt_iff.1 hlt
    exact ⟨V, hEV, hVo, hVlt⟩
  choose V hEV hVo hVlt using hopen
  refine ⟨⋃ n, V n, iUnion_mono hEV, isOpen_iUnion hVo, fun K hKU hK ↦ ?_⟩
  have hpt (x : K) : ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : E_sp) r ⊆ V n := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hKU x.property)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hVo n) x.val hn
    exact ⟨n, r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  choose nf rf hrf hcb using hpt
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : E_sp) (rf x))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hrf ⟨x, hx⟩)⟩
  let S : Finset ℕ := t.image nf
  let Ks : ℕ → Set E_sp := fun k ↦
    K ∩ ⋃ x ∈ t.filter (fun y ↦ nf y = k), Metric.closedBall (x : E_sp) (rf x)
  have hKs_comp (k : ℕ) : IsCompact (Ks k) :=
    hK.inter_right (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  have hKs_sub (k : ℕ) : Ks k ⊆ V k := fun y hy ↦ by
    obtain ⟨x, hx, hyb⟩ := mem_iUnion₂.1 hy.2
    exact (Finset.mem_filter.1 hx).2 ▸ hcb x hyb
  have hget (k : ℕ) : ∃ φ : 𝓓(Ω, ℝ), (∀ x ∈ Ks k, 1 ≤ φ x) ∧
      ∫⁻ x in Ω, ‖gradient (φ : E_sp → ℝ) x‖ₑ ^ p ∂m < δ k := by
    have hlt : relSobolevCapacity m p (Ks k) Ω < δ k :=
      (le_innerCompactCapacity (C := fun L ↦ relSobolevCapacity m p L Ω)
        (hKs_sub k) (hKs_comp k)).trans_lt (hVlt k)
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hφlt⟩ := sInf_lt_iff.1 (relSobolevCapacity_def m p (Ks k) Ω ▸ hlt)
    exact ⟨φ, hφ, hφlt⟩
  choose φ hφK hφlt using hget
  choose ψ hψeq hψg using fun k ↦ exists_smoothTransition_testFunction hM (φ k)
  refine ⟨S, φ, ψ, fun x hxK ↦ ?_, fun k _ ↦ hφlt k, hψg⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hxK)
  have hkS : nf y ∈ S := Finset.mem_image_of_mem nf hy
  have hxKs : x ∈ Ks (nf y) := ⟨hxK, mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hy, rfl⟩,
    Metric.ball_subset_closedBall hxy⟩⟩
  rw [finset_sum_testFunction_apply]
  calc (1 : ℝ) = ψ (nf y) x := by
        rw [hψeq, Real.smoothTransition.one_of_one_le (hφK (nf y) x hxKs)]
    _ ≤ ∑ k ∈ S, ψ k x := Finset.single_le_sum (f := fun k ↦ ψ k x)
        (fun k _ ↦ by rw [hψeq]; exact Real.smoothTransition.nonneg _) hkS

/-- **Countable null-union closure of `relSobolevOuterCapacity`** (`0 < p`): if each `E n` has
zero outer relative Sobolev `p`-capacity in `Ω`, then so does `⋃ n, E n`. -/
theorem relSobolevOuterCapacity_iUnion_eq_zero [BorelSpace E_sp] (m : Measure E_sp)
    {p : ℝ} (hp : 0 < p) {Ω : Opens E_sp} {E : ℕ → Set E_sp}
    (hE : ∀ n, relSobolevOuterCapacity m p (E n) Ω = 0) :
    relSobolevOuterCapacity m p (⋃ n, E n) Ω = 0 := by
  obtain ⟨M, hM_pos, hM⟩ := exists_deriv_smoothTransition_bound
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  by_cases hp1 : 1 ≤ p
  · let η : ℕ → ℝ := fun n ↦ ((ε : ℝ) ^ (1 / p) / M) * (1 / 2 : ℝ) ^ (n + 1)
    have hη_pos (n : ℕ) : 0 < η n := by positivity
    let δ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (η n ^ p)
    obtain ⟨U, hEU, hUo, hcov⟩ := exists_finset_testFunctions_of_outerCap_zero m hE (δ := δ)
      (fun n ↦ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hη_pos n) p)) hM
    refine (outerOpenCapacity_le hEU hUo).trans (innerCompactCapacity_le_iff.2 fun K hKU hK ↦ ?_)
    obtain ⟨S, φ, ψ, hadm, hφlt, hψg⟩ := hcov K hKU hK
    let f : ℕ → E_sp → E_sp := fun k x ↦ gradient (ψ k : E_sp → ℝ) x
    have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) (m.restrict Ω) :=
      ((ψ k).contDiff.continuous_gradient (by simp)).aestronglyMeasurable
    have hsum_eq (x : E_sp) :
        gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x = (∑ k ∈ S, f k) x := by
      rw [gradient_finset_sum_testFunction, Finset.sum_apply]
    have hterm (k : ℕ) (hk : k ∈ S) :
        eLpNorm (f k) (ENNReal.ofReal p) (m.restrict Ω) ≤ ENNReal.ofReal (M * η k) := by
      have hint : eLpNorm (f k) (ENNReal.ofReal p) (m.restrict Ω) ^ p ≤
          ENNReal.ofReal (M * η k) ^ p := by
        rw [← lintegral_enorm_rpow_eq_eLpNorm_rpow hp (hf_meas k)]
        calc ∫⁻ x in Ω, ‖f k x‖ₑ ^ p ∂m
            ≤ ∫⁻ x in Ω, ENNReal.ofReal (M ^ p) * ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p ∂m :=
              lintegral_mono fun x ↦ by
                rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
                  hp.le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le p),
                  ← Real.mul_rpow hM_pos.le (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hψg k x) hp.le)
          _ = ENNReal.ofReal (M ^ p) * ∫⁻ x in Ω, ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p ∂m :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (M ^ p) * δ k :=
              mul_le_mul_of_nonneg_left (hφlt k hk).le zero_le
          _ = ENNReal.ofReal (M * η k) ^ p := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le p),
                ← Real.mul_rpow hM_pos.le (hη_pos k).le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
      calc eLpNorm (f k) (ENNReal.ofReal p) (m.restrict Ω)
          = (eLpNorm (f k) (ENNReal.ofReal p) (m.restrict Ω) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal (M * η k) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hp.le)
        _ = ENNReal.ofReal (M * η k) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have hnorm : eLpNorm (∑ k ∈ S, f k) (ENNReal.ofReal p) (m.restrict Ω) ≤
        ENNReal.ofReal ((ε : ℝ) ^ (1 / p)) := by
      calc eLpNorm (∑ k ∈ S, f k) (ENNReal.ofReal p) (m.restrict Ω)
          ≤ ∑ k ∈ S, eLpNorm (f k) (ENNReal.ofReal p) (m.restrict Ω) :=
            eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hp1)
        _ ≤ ∑ k ∈ S, ENNReal.ofReal (M * η k) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ k ∈ S, M * η k) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (1 / p)) := ENNReal.ofReal_le_ofReal <| by
            have hmul : ∑ k ∈ S, M * η k = (ε : ℝ) ^ (1 / p) * ∑ k ∈ S, (1 / 2 : ℝ) ^ (k + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [η]; field_simp [hM_pos.ne']
            rw [hmul]; exact mul_le_of_le_one_right (by positivity) (sum_half_pow_succ_le_one S)
    calc relSobolevCapacity m p K Ω
        ≤ ∫⁻ x in Ω, ‖gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x‖ₑ ^ p ∂m :=
          relSobolevCapacity_le_lintegral m p hadm
      _ = eLpNorm (∑ k ∈ S, f k) (ENNReal.ofReal p) (m.restrict Ω) ^ p := by
          simp_rw [hsum_eq]
          exact lintegral_enorm_rpow_eq_eLpNorm_rpow hp
            (Finset.aestronglyMeasurable_sum S fun k _ ↦ hf_meas k)
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hnorm hp.le
      _ = (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul hε_pos.le,
            one_div_mul_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_coe_nnreal]
  · have hp_le1 : p ≤ 1 := le_of_not_ge hp1
    let δ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((ε : ℝ) / M ^ p) * (1 / 2 : ℝ) ^ (n + 1))
    obtain ⟨U, hEU, hUo, hcov⟩ := exists_finset_testFunctions_of_outerCap_zero m hE (δ := δ)
      (fun n ↦ ENNReal.ofReal_pos.2 (by positivity)) hM
    refine (outerOpenCapacity_le hEU hUo).trans (innerCompactCapacity_le_iff.2 fun K hKU hK ↦ ?_)
    obtain ⟨S, φ, ψ, hadm, hφlt, hψg⟩ := hcov K hKU hK
    have hpt (x : E_sp) : ‖gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x‖ₑ ^ p ≤
        ∑ k ∈ S, ENNReal.ofReal (M ^ p) * ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p := by
      have hnl : ‖gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x‖ ≤
          ∑ k ∈ S, M * ‖gradient (φ k : E_sp → ℝ) x‖ := by
        rw [gradient_finset_sum_testFunction]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hψg k x)
      have hr : ‖gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x‖ ^ p ≤
          ∑ k ∈ S, M ^ p * ‖gradient (φ k : E_sp → ℝ) x‖ ^ p := by
        calc _ ≤ (∑ k ∈ S, M * ‖gradient (φ k : E_sp → ℝ) x‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hnl hp.le
          _ ≤ ∑ k ∈ S, (M * ‖gradient (φ k : E_sp → ℝ) x‖) ^ p :=
              rpow_finset_sum_le_sum_rpow hp hp_le1 S fun _ _ ↦ by positivity
          _ = ∑ k ∈ S, M ^ p * ‖gradient (φ k : E_sp → ℝ) x‖ ^ p :=
              Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow hM_pos.le (norm_nonneg _)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le p), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    calc relSobolevCapacity m p K Ω
        ≤ ∫⁻ x in Ω, ‖gradient ((∑ k ∈ S, ψ k : 𝓓(Ω, ℝ)) : E_sp → ℝ) x‖ₑ ^ p ∂m :=
          relSobolevCapacity_le_lintegral m p hadm
      _ ≤ ∫⁻ x in Ω, ∑ k ∈ S, ENNReal.ofReal (M ^ p) * ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p ∂m :=
          lintegral_mono hpt
      _ = ∑ k ∈ S, ∫⁻ x in Ω, ENNReal.ofReal (M ^ p) * ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p ∂m :=
          lintegral_finsetSum S fun k _ ↦
            ((((φ k).contDiff.continuous_gradient (by simp)).measurable.eNorm).pow_const
              p).const_mul _
      _ = ∑ k ∈ S, ENNReal.ofReal (M ^ p) * ∫⁻ x in Ω, ‖gradient (φ k : E_sp → ℝ) x‖ₑ ^ p ∂m :=
          Finset.sum_congr rfl fun _ _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ k ∈ S, ENNReal.ofReal (M ^ p) * δ k :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hφlt k hk).le zero_le
      _ = ENNReal.ofReal ((ε : ℝ) * ∑ k ∈ S, (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [δ]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le p)]
          congr 1; field_simp [(Real.rpow_pos_of_pos hM_pos p).ne']
      _ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hε_pos.le
            (sum_half_pow_succ_le_one S))

/-- Binary null-union closure of `relSobolevOuterCapacity` (`0 < p`). -/
theorem relSobolevOuterCapacity_union_eq_zero [BorelSpace E_sp] (m : Measure E_sp)
    {p : ℝ} (hp : 0 < p) {Ω : Opens E_sp} {E₁ E₂ : Set E_sp}
    (h₁ : relSobolevOuterCapacity m p E₁ Ω = 0) (h₂ : relSobolevOuterCapacity m p E₂ Ω = 0) :
    relSobolevOuterCapacity m p (E₁ ∪ E₂) Ω = 0 := by
  let F : ℕ → Set E_sp := fun n ↦ match n with | 0 => E₁ | _ => E₂
  have hsub : E₁ ∪ E₂ ⊆ ⋃ n, F n := union_subset (subset_iUnion F 0) (subset_iUnion F 1)
  have hF : ∀ n, relSobolevOuterCapacity m p (F n) Ω = 0 := fun n ↦ by cases n <;> assumption
  exact nonpos_iff_eq_zero.1 ((relSobolevOuterCapacity_mono_set m p hsub Ω).trans_eq
    (relSobolevOuterCapacity_iUnion_eq_zero m hp hF))

end GeneralInnerProduct

/-- **Euclidean ball `p`-Poincaré volume bound for relative Sobolev `p`-capacity.** -/
theorem volume_le_mul_relSobolevCapacity_of_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hR : 0 < R) (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {p : ℝ} (hp : 1 ≤ p) {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : MeasurableSet K) :
    volume K ≤ ENNReal.ofReal ((2 * R) ^ p) * relSobolevCapacity volume p K Ω := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hC_pos : 0 < ENNReal.ofReal ((2 * R) ^ p) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) p)
  rw [relSobolevCapacity_def, sInf_image, ENNReal.mul_iInf_of_ne hC_pos.ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun φ ↦ ?_
  by_cases hφK : ∀ x ∈ K, 1 ≤ φ x
  · rw [iInf_pos (show φ ∈ {ψ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ ψ x} from hφK)]
    let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := φ
    have hpoinc := TauCeti.eLpNorm_le_eLpNorm_fderiv_of_support_subset_ball
      (φ.contDiff.of_le (by simp)) ((subset_tsupport f).trans (φ.tsupport_subset.trans hΩ))
      (p := ENNReal.ofReal p) (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp)
    have hfa := ((φ.contDiff.continuous_fderiv (by simp)).stronglyMeasurable_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).aestronglyMeasurable (μ := volume)
    have hgrad_eq : ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p ∂volume = ∫⁻ x in Ω, ‖gradient f x‖ₑ ^ p ∂volume :=
      (lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv]).trans
        (setLIntegral_enorm_gradient_rpow_eq_lintegral volume hp0 φ).symm
    calc volume K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ x in K, ‖f x‖ₑ ^ p ∂volume := setLIntegral_mono' hK fun x hx ↦ by
          have h1 : (1 : ℝ≥0∞) ≤ ‖f x‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal ((hφK x hx).trans (le_abs_self (f x)))
          simpa using ENNReal.rpow_le_rpow h1 hp0.le
      _ ≤ eLpNorm f (ENNReal.ofReal p) volume ^ p := (setLIntegral_le_lintegral _ _).trans_eq
          (lintegral_enorm_rpow_eq_eLpNorm_rpow hp0 φ.aestronglyMeasurable)
      _ ≤ ENNReal.ofReal ((2 * R) ^ p) * ∫⁻ x in Ω, ‖gradient f x‖ₑ ^ p ∂volume := by
          refine (ENNReal.rpow_le_rpow hpoinc hp0.le).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_rpow_of_pos (by positivity),
            ← lintegral_enorm_rpow_eq_eLpNorm_rpow hp0 hfa, hgrad_eq]
  · rw [iInf_neg (show φ ∉ {ψ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ ψ x} from hφK), ENNReal.mul_top hC_pos.ne']
    exact le_top
/-- **Euclidean ball `p`-Poincaré volume bound for Choquet outer relative Sobolev `p`-capacity.** -/
theorem volume_le_mul_relSobolevOuterCapacity_of_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hR : 0 < R) (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {p : ℝ} (hp : 1 ≤ p) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    volume E ≤ ENNReal.ofReal ((2 * R) ^ p) * relSobolevOuterCapacity volume p E Ω := by
  have hC_pos : 0 < ENNReal.ofReal ((2 * R) ^ p) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) p)
  rw [relSobolevOuterCapacity_def, outerOpenCapacity_def, sInf_image,
    ENNReal.mul_iInf_of_ne hC_pos.ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun U ↦ ?_
  by_cases hU : E ⊆ U ∧ IsOpen U
  · rw [iInf_pos (show U ∈ {V | E ⊆ V ∧ IsOpen V} from hU)]
    have hch : IsChoquetCapacity (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
      isChoquetCapacity_measure volume
    have hcap := (hch.isCapacitable_isOpen_of_properSpace hU.2).innerCompactCapacity_eq
    calc volume E ≤ volume U := measure_mono hU.1
      _ = innerCompactCapacity (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U := hcap.symm
      _ ≤ ENNReal.ofReal ((2 * R) ^ p) *
            innerCompactCapacity (fun K ↦ relSobolevCapacity volume p K Ω) U :=
          innerCompactCapacity_le_iff.2 fun K hKU hK ↦
            (volume_le_mul_relSobolevCapacity_of_subset_ball hR hΩ hp
              hK.isClosed.measurableSet).trans
              (mul_le_mul_of_nonneg_left
                (le_innerCompactCapacity (C := fun L ↦ relSobolevCapacity volume p L Ω) hKU hK)
                zero_le)
  · rw [iInf_neg (show U ∉ {V | E ⊆ V ∧ IsOpen V} from hU), ENNReal.mul_top hC_pos.ne']
    exact le_top
/-- Strict positivity of `relSobolevCapacity` on any nonempty open `U` inside bounded `Ω`. -/
theorem relSobolevCapacity_pos_of_isOpen_nonempty {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {p : ℝ} (hp : 1 ≤ p) {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUo : IsOpen U) (hUne : U.Nonempty) : 0 < relSobolevCapacity volume p U Ω := by
  have hle := volume_le_mul_relSobolevCapacity_of_subset_ball hR hΩ hp hUo.measurableSet
  by_contra hnot
  rw [nonpos_iff_eq_zero.1 (not_lt.1 hnot), mul_zero] at hle
  exact (hUo.measure_pos volume hUne).not_ge hle

end RelativeSobolevCapacity

section Witnesses

/-- Every measure `μ : Measure X` is strongly subadditive on all subsets of `X`. -/
theorem isStronglySubadditiveCapacity_measure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsStronglySubadditiveCapacity μ := fun A B ↦
  (add_le_add
    (measure_mono (union_subset_union (subset_toMeasurable μ A) (subset_toMeasurable μ B)))
    (measure_mono (inter_subset_inter (subset_toMeasurable μ A)
      (subset_toMeasurable μ B)))).trans_eq
    ((measure_union_add_inter (toMeasurable μ A) (measurableSet_toMeasurable μ B)).trans
      (by rw [measure_toMeasurable, measure_toMeasurable]))
/-- Lebesgue `volume` on `ℝ` is a Choquet capacity. -/
theorem isChoquetCapacity_volume_real : IsChoquetCapacity (volume : Measure ℝ) :=
  isChoquetCapacity_measure volume
/-- Set function assigning `1` to every nonempty subset of `X` and `0` to `∅`. -/
@[expose] def nonemptyIndicatorCapacity {X : Type*} (E : Set X) : ℝ≥0∞ :=
  have := Classical.propDecidable E.Nonempty; if E.Nonempty then 1 else 0
/-- Definitional equation for `nonemptyIndicatorCapacity`. -/
theorem nonemptyIndicatorCapacity_def {X : Type*} (E : Set X) :
    nonemptyIndicatorCapacity E =
      (let _ := Classical.propDecidable E.Nonempty; if E.Nonempty then 1 else 0) := rfl
/-- `nonemptyIndicatorCapacity` evaluates to `0` on `∅`. -/
@[simp, grind =] theorem nonemptyIndicatorCapacity_empty {X : Type*} :
    nonemptyIndicatorCapacity (∅ : Set X) = 0 := by simp [nonemptyIndicatorCapacity]
/-- `nonemptyIndicatorCapacity` evaluates to `1` on any nonempty set. -/
theorem nonemptyIndicatorCapacity_of_nonempty {X : Type*} {E : Set X} (hE : E.Nonempty) :
    nonemptyIndicatorCapacity E = 1 := by simp [nonemptyIndicatorCapacity, hE]
/-- `nonemptyIndicatorCapacity` evaluates to `1` on any singleton `{x}`. -/
@[simp, grind =] theorem nonemptyIndicatorCapacity_singleton {X : Type*} (x : X) :
    nonemptyIndicatorCapacity ({x} : Set X) = 1 :=
  nonemptyIndicatorCapacity_of_nonempty (singleton_nonempty x)
/-- `nonemptyIndicatorCapacity E = 0` iff `E = ∅`. -/
@[simp, grind =] theorem nonemptyIndicatorCapacity_eq_zero_iff {X : Type*} {E : Set X} :
    nonemptyIndicatorCapacity E = 0 ↔ E = ∅ := by
  by_cases hE : E.Nonempty
  · simp [nonemptyIndicatorCapacity_of_nonempty hE, hE.ne_empty]
  · simp [not_nonempty_iff_eq_empty.1 hE]
/-- `nonemptyIndicatorCapacity` is strongly subadditive on every type `X`. -/
theorem isStronglySubadditiveCapacity_nonemptyIndicatorCapacity {X : Type*} :
    IsStronglySubadditiveCapacity (nonemptyIndicatorCapacity (X := X)) := fun A B ↦ by
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · rw [nonemptyIndicatorCapacity_of_nonempty hA, nonemptyIndicatorCapacity_of_nonempty hB,
      nonemptyIndicatorCapacity_of_nonempty (hA.mono subset_union_left)]
    by_cases hAB : (A ∩ B).Nonempty
    · rw [nonemptyIndicatorCapacity_of_nonempty hAB]
    · simp [not_nonempty_iff_eq_empty.1 hAB]
  · simp [not_nonempty_iff_eq_empty.1 hB]
  · simp [not_nonempty_iff_eq_empty.1 hA]
  · simp [not_nonempty_iff_eq_empty.1 hA]
/-- On any Hausdorff space `X`, `nonemptyIndicatorCapacity` is a Choquet capacity (via Cantor's
intersection theorem on decreasing sequences of nonempty compact sets). -/
theorem isChoquetCapacity_nonemptyIndicatorCapacity {X : Type*} [TopologicalSpace X] [T2Space X] :
    IsChoquetCapacity (nonemptyIndicatorCapacity (X := X)) := by
  refine ⟨nonemptyIndicatorCapacity_empty, fun A B hAB ↦ ?_, fun A _ ↦ ?_, fun K hK hK_comp ↦ ?_⟩
  · by_cases hA : A.Nonempty
    · rw [nonemptyIndicatorCapacity_of_nonempty hA,
        nonemptyIndicatorCapacity_of_nonempty (hA.mono hAB)]
    · simp [not_nonempty_iff_eq_empty.1 hA]
  · by_cases hex : ∃ k, (A k).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [nonemptyIndicatorCapacity_of_nonempty (nonempty_iUnion.2 ⟨k₀, hk₀⟩)]
      refine (le_antisymm (iSup_le fun k ↦ ?_)
        (le_iSup_of_le k₀ (by rw [nonemptyIndicatorCapacity_of_nonempty hk₀]))).symm
      by_cases hk : (A k).Nonempty
      · rw [nonemptyIndicatorCapacity_of_nonempty hk]
      · simp [not_nonempty_iff_eq_empty.1 hk]
    · push Not at hex; simp [hex]
  · by_cases hall : ∀ k, (K k).Nonempty
    · rw [nonemptyIndicatorCapacity_of_nonempty
        (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
          (fun i ↦ hK (Nat.le_succ i)) hall (hK_comp 0) fun i ↦ (hK_comp i).isClosed)]
      exact (iInf_eq_of_forall_ge_of_forall_gt_exists_lt
        (fun k ↦ by rw [nonemptyIndicatorCapacity_of_nonempty (hall k)])
        fun r hr ↦ ⟨0, by rwa [nonemptyIndicatorCapacity_of_nonempty (hall 0)]⟩).symm
    · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
      rw [subset_empty_iff.1 ((iInter_subset K k₀).trans hk₀.subset),
        nonemptyIndicatorCapacity_empty]
      exact (nonpos_iff_eq_zero.1 (iInf_le_of_le k₀ (by simp [hk₀]))).symm
/-- Strict non-additivity of `nonemptyIndicatorCapacity` on `{0}` and `{1}` in `ℝ`. -/
theorem nonemptyIndicatorCapacity_strict_subadditive_real :
    nonemptyIndicatorCapacity (({(0 : ℝ)} : Set ℝ) ∪ {(1 : ℝ)}) = 1 ∧
      nonemptyIndicatorCapacity (({(0 : ℝ)} : Set ℝ) ∪ {(1 : ℝ)}) <
        nonemptyIndicatorCapacity ({(0 : ℝ)} : Set ℝ) +
          nonemptyIndicatorCapacity ({(1 : ℝ)} : Set ℝ) := by
  rw [nonemptyIndicatorCapacity_of_nonempty ⟨0, Or.inl rfl⟩, nonemptyIndicatorCapacity_singleton,
    nonemptyIndicatorCapacity_singleton]
  exact ⟨rfl, by norm_num⟩
/-- Monotone set function assigning `0` to finite subsets of `X` and `1` to infinite subsets. -/
@[expose] def infiniteIndicatorSetFun {X : Type*} (E : Set X) : ℝ≥0∞ :=
  have := Classical.propDecidable E.Finite; if E.Finite then 0 else 1
/-- Definitional equation for `infiniteIndicatorSetFun`. -/
theorem infiniteIndicatorSetFun_def {X : Type*} (E : Set X) :
    infiniteIndicatorSetFun E =
      (let _ := Classical.propDecidable E.Finite; if E.Finite then 0 else 1) := rfl
/-- `infiniteIndicatorSetFun` evaluates to `0` on any finite set. -/
@[simp, grind =] theorem infiniteIndicatorSetFun_of_finite {X : Type*} {E : Set X}
    (hE : E.Finite) : infiniteIndicatorSetFun E = 0 := by simp [infiniteIndicatorSetFun, hE]
/-- `infiniteIndicatorSetFun` evaluates to `1` on any infinite set. -/
theorem infiniteIndicatorSetFun_of_infinite {X : Type*} {E : Set X} (hE : E.Infinite) :
    infiniteIndicatorSetFun E = 1 := by
  have hnf : ¬ E.Finite := hE; simp [infiniteIndicatorSetFun, hnf]
/-- On `ℝ`, `infiniteIndicatorSetFun` fails upward continuity along `Finset.range k`. -/
theorem not_isChoquetCapacity_infiniteIndicatorSetFun_real :
    ¬ IsChoquetCapacity (infiniteIndicatorSetFun (X := ℝ)) := by
  intro hC
  let A : ℕ → Set ℝ := fun k ↦ (Finset.range k : Set ℕ).image (Nat.cast : ℕ → ℝ)
  have hA_fin (k : ℕ) : (A k).Finite := (Finset.finite_toSet (Finset.range k)).image _
  have hunion : (⋃ k, A k) = range (Nat.cast : ℕ → ℝ) := by
    ext x; simp only [A, mem_iUnion, mem_image, Finset.mem_coe, Finset.mem_range, mem_range]
    exact ⟨fun ⟨_, n, _, hnx⟩ ↦ ⟨n, hnx⟩, fun ⟨n, hnx⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hnx⟩⟩
  have heq := hC.iUnion_of_monotone (A := A) fun _ _ hij ↦ image_mono (Finset.range_mono hij)
  rw [hunion, infiniteIndicatorSetFun_of_infinite
    (infinite_range_of_injective Nat.cast_injective)] at heq
  simp [infiniteIndicatorSetFun_of_finite (hA_fin _)] at heq
/-- Squared Lebesgue volume `E ↦ volume E ^ 2` on `ℝ` fails binary subadditivity. -/
theorem not_isSubadditiveCapacity_sq_volume_real :
    ¬ IsSubadditiveCapacity (fun E : Set ℝ ↦ volume E ^ (2 : ℕ)) := by
  intro hsub
  have hle : volume (Ioc (0 : ℝ) 1 ∪ Ioc (1 : ℝ) 2) ^ (2 : ℕ) ≤
      volume (Ioc (0 : ℝ) 1) ^ (2 : ℕ) + volume (Ioc (1 : ℝ) 2) ^ (2 : ℕ) :=
    hsub (Ioc (0 : ℝ) 1) (Ioc (1 : ℝ) 2)
  rw [Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two, Real.volume_Ioc, Real.volume_Ioc,
    Real.volume_Ioc] at hle
  norm_num at hle
/-- Squared Lebesgue volume `E ↦ volume E ^ 2` on `ℝ` fails strong subadditivity. -/
theorem not_isStronglySubadditiveCapacity_sq_volume_real :
    ¬ IsStronglySubadditiveCapacity (fun E : Set ℝ ↦ volume E ^ (2 : ℕ)) :=
  fun h ↦ not_isSubadditiveCapacity_sq_volume_real h.isSubadditiveCapacity
/-- Negative witness for `IsCapacitable` on `ℝ` (`range Nat.cast` under
`infiniteIndicatorSetFun`). -/
theorem not_isCapacitable_range_natCast_infiniteIndicator_real :
    ¬ IsCapacitable (infiniteIndicatorSetFun (X := ℝ)) (range (Nat.cast : ℕ → ℝ)) := by
  intro hcap
  have hval : infiniteIndicatorSetFun (range (Nat.cast : ℕ → ℝ)) = 1 :=
    infiniteIndicatorSetFun_of_infinite (infinite_range_of_injective Nat.cast_injective)
  have hinner : innerCompactCapacity (infiniteIndicatorSetFun (X := ℝ))
      (range (Nat.cast : ℕ → ℝ)) = 0 := nonpos_iff_eq_zero.1 <|
    innerCompactCapacity_le_iff.2 fun K hK_sub hK_comp ↦ by
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
      obtain ⟨N, hN⟩ := exists_nat_gt R
      exact (infiniteIndicatorSetFun_of_finite (((Finset.finite_toSet (Finset.range N)).image
        (Nat.cast : ℕ → ℝ)).subset fun x hx ↦ let ⟨n, hn⟩ := hK_sub hx
          ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.cast_lt.1
            ((by simpa [← hn, Real.norm_natCast] using mem_closedBall_zero_iff.1 (hR hx) :
              (n : ℝ) ≤ R).trans_lt hN))), hn⟩)).le
  exact zero_ne_one (hinner ▸ hval ▸ hcap.innerCompactCapacity_eq)
/-- Positive witness for `IsCapacitable` on `ℝ`: `Icc a b` under Lebesgue `volume`. -/
theorem isCapacitable_volume_Icc_real (a b : ℝ) :
    IsCapacitable (volume : Measure ℝ) (Icc a b) :=
  isChoquetCapacity_volume_real.isCapacitable_isCompact_of_properSpace isCompact_Icc
/-- Positive and negative witnesses on `ℝ` for `QuasiEverywhereOn` on `Icc 0 1`. -/
theorem quasiEverywhereOn_and_not_quasiEverywhereOn_volume_real :
    QuasiEverywhereOn (volume : Measure ℝ) (fun x : ℝ ↦ x ≠ 0) (Icc 0 1) ∧
      ¬ QuasiEverywhereOn (volume : Measure ℝ) (fun x : ℝ ↦ x ≤ 0) (Icc 0 1) := by
  refine ⟨quasiEverywhereOn_iff.2 (measure_mono_null
    (show {x ∈ Icc (0 : ℝ) 1 | ¬ x ≠ 0} ⊆ ({(0 : ℝ)} : Set ℝ) from fun x hx ↦
      mem_singleton_iff.2 (not_not.1 hx.2)) Real.volume_singleton), ?_⟩
  rw [quasiEverywhereOn_iff, show {x ∈ Icc (0 : ℝ) 1 | ¬ x ≤ 0} = Ioc 0 1 from by
    ext x; simp only [Set.mem_ofPred_eq, mem_Icc, not_le, mem_Ioc]
    exact ⟨fun ⟨⟨_, h1⟩, h0⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1⟩, h0⟩⟩, Real.volume_Ioc]
  norm_num
/-- Exact evaluation `kernelCapacity (Measure.dirac 0) 1 p E = 1` for nonempty `E ⊆ ℝ` (`0 < p`). -/
theorem kernelCapacity_dirac_unit_nonempty_real {p : ℝ} (hp : 0 < p) {E : Set ℝ}
    (hE : E.Nonempty) :
    kernelCapacity (Measure.dirac (0 : ℝ)) (fun _ _ : ℝ ↦ (1 : ℝ≥0∞)) p E = 1 := by
  obtain ⟨x₀, hx₀⟩ := hE
  refine le_antisymm ?_ (le_kernelCapacity_iff.2 fun f hf ↦ ?_)
  · exact (kernelCapacity_le_lintegral (f := fun _ ↦ 1)
      ⟨measurable_const, fun _ _ ↦ by simp [kernelPotential]⟩).trans_eq (by simp)
  · have h1 : 1 ≤ f 0 := by simpa [kernelPotential] using hf.2 x₀ hx₀
    exact (ENNReal.one_rpow p).symm.trans_le ((ENNReal.rpow_le_rpow h1 hp.le).trans_eq (by simp))
/-- Combined `[Nontrivial]` separation bundle on `ℝ` across all capacity predicates and
constructions in this module. -/
theorem exists_nontrivial_choquet_and_sobolev_capacity_witnesses :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    (IsChoquetCapacity (volume : Measure ℝ) ∧
      IsChoquetCapacity (nonemptyIndicatorCapacity (X := ℝ)) ∧
      ¬ IsChoquetCapacity (infiniteIndicatorSetFun (X := ℝ))) ∧
    (IsStronglySubadditiveCapacity (nonemptyIndicatorCapacity (X := ℝ)) ∧
      ¬ IsStronglySubadditiveCapacity (fun E : Set ℝ ↦ volume E ^ (2 : ℕ)) ∧
      ¬ IsSubadditiveCapacity (fun E : Set ℝ ↦ volume E ^ (2 : ℕ))) ∧
    (0 < relSobolevCapacity volume (2 : ℝ) K Ω ∧ relSobolevCapacity volume (2 : ℝ) K Ω < ⊤) := by
  refine ⟨⟨isChoquetCapacity_volume_real, isChoquetCapacity_nonemptyIndicatorCapacity,
      not_isChoquetCapacity_infiniteIndicatorSetFun_real⟩,
    ⟨isStronglySubadditiveCapacity_nonemptyIndicatorCapacity,
      not_isStronglySubadditiveCapacity_sq_volume_real,
      not_isSubadditiveCapacity_sq_volume_real⟩,
    (relSobolevCapacity_pos_of_isOpen_nonempty (by norm_num : (0 : ℝ) < 2) Subset.rfl
      (by norm_num : (1 : ℝ) ≤ 2) Metric.isOpen_ball
      (Metric.nonempty_ball.2 (by norm_num))).trans_le
      (relSobolevCapacity_mono_set volume 2 Metric.ball_subset_closedBall _),
    relSobolevCapacity_closedBall_lt_top volume (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))⟩

end Witnesses

end MeasureTheory
