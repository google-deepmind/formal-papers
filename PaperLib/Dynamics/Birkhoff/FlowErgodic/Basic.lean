module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Time Birkhoff Orbital Integrals, Semiflow Invariants, and Fubini Bounds

This module develops the foundational layer of continuous-time Birkhoff ergodic theory: orbital
integrals, continuous-time Birkhoff time averages, semiflow-invariant $\sigma$-algebras, semiflow
ergodicity, deterministic cocycle additivity and unit-block discretization formulas, Fubini
integrability and $L^1$ contractions, and almost-everywhere sublinear decay of the fractional
unit-block remainder (`MeasureTheory.flowOrbitalIntegral`, `MeasureTheory.flowBirkhoffAverage`,
`MeasureTheory.semiflowInvariants`, `MeasureTheory.IsErgodicSemiflow`,
`MeasureTheory.flowOrbitalIntegral_add_horizon`,
`MeasureTheory.flowOrbitalIntegral_eq_birkhoffSum_add_rem`,
`MeasureTheory.integrable_flowOrbitalIntegral_one`,
`MeasureTheory.setIntegral_flowOrbitalIntegral_one_eq`, and
`MeasureTheory.ae_tendsto_inv_mul_norm_rem_semiflow`).

## Main declarations

- `MeasureTheory.flowOrbitalIntegral`, `MeasureTheory.flowBirkhoffAverage`: continuous-time
  Birkhoff orbital integral $\int_0^T f(\phi_t(x))\,\mathrm{d}t$ and average $T^{-1} I_T^\phi f(x)$.
- `MeasureTheory.semiflowInvariants`, `MeasureTheory.IsErgodicSemiflow`: semiflow-invariant
  $\sigma$-algebra $\bigcap_{t \ge 0} \mathcal{I}_{\phi_t}$ and semiflow ergodicity.
- `MeasureTheory.flowOrbitalIntegral_add_horizon`, `MeasureTheory.flowOrbitalIntegral_comm_sub`,
  `MeasureTheory.flowOrbitalIntegral_eq_birkhoffSum_add_rem`: deterministic cocycle additivity,
  commutator identity, and unit-block discretization.
- `MeasureTheory.ae_locallyIntegrableOn_semiflow`,
  `MeasureTheory.integrable_flowOrbitalIntegral_of_nonneg`,
  `MeasureTheory.integrable_flowOrbitalIntegral_one`,
  `MeasureTheory.integral_norm_flowOrbitalIntegral_le_of_nonneg`,
  `MeasureTheory.setIntegral_flowOrbitalIntegral_one_eq`,
  `MeasureTheory.norm_rem_le_flowNormIntegral_one_iterate`,
  `MeasureTheory.ae_tendsto_inv_mul_norm_rem_semiflow`: Fubini integrability, $L^1$ contraction,
  invariant-set integral preservation, and remainder decay.

## References

* Ian Melbourne, Nicolò Paviato, Dalia Terhesiu, *Nonexistence of spectral gaps in Hölder spaces
  for continuous time dynamical systems*, arXiv:2104.04608 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section OrbitalIntegral

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **continuous-time Birkhoff orbital integral**
$I_T^\phi f(x) = \int_0^T f(\phi_t(x))\,\mathrm{d}t$ of $f : \Omega \to E$ along
$\phi : \mathbb{R} \to \Omega \to \Omega$ over $[0, T]$. -/
noncomputable def flowOrbitalIntegral (φ : ℝ → Ω → Ω) (f : Ω → E) (T : ℝ) (x : Ω) : E :=
  ∫ t in (0 : ℝ)..T, f (φ t x)

/-- Definitional expansion of `MeasureTheory.flowOrbitalIntegral`. -/
lemma flowOrbitalIntegral_def (φ : ℝ → Ω → Ω) (f : Ω → E) (T : ℝ) (x : Ω) :
    flowOrbitalIntegral φ f T x = ∫ t in (0 : ℝ)..T, f (φ t x) := rfl

/-- At horizon $T = 0$, the continuous-time Birkhoff orbital integral vanishes. -/
@[simp, grind =]
lemma flowOrbitalIntegral_zero (φ : ℝ → Ω → Ω) (f : Ω → E) (x : Ω) :
    flowOrbitalIntegral φ f 0 x = 0 := intervalIntegral.integral_same

/-- The continuous-time Birkhoff orbital integral of the zero observable vanishes. -/
@[simp, grind =]
lemma flowOrbitalIntegral_zero_func (φ : ℝ → Ω → Ω) (T : ℝ) (x : Ω) :
    flowOrbitalIntegral φ (0 : Ω → E) T x = 0 := intervalIntegral.integral_zero

/-- Additivity of `MeasureTheory.flowOrbitalIntegral` in the observable. -/
lemma flowOrbitalIntegral_add (φ : ℝ → Ω → Ω) {f g : Ω → E} {T : ℝ} {x : Ω}
    (hf : IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 T)
    (hg : IntervalIntegrable (fun t ↦ g (φ t x)) volume 0 T) :
    flowOrbitalIntegral φ (f + g) T x =
      flowOrbitalIntegral φ f T x + flowOrbitalIntegral φ g T x :=
  intervalIntegral.integral_add hf hg

/-- Subtraction linearity of `MeasureTheory.flowOrbitalIntegral` in the observable. -/
lemma flowOrbitalIntegral_sub (φ : ℝ → Ω → Ω) {f g : Ω → E} {T : ℝ} {x : Ω}
    (hf : IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 T)
    (hg : IntervalIntegrable (fun t ↦ g (φ t x)) volume 0 T) :
    flowOrbitalIntegral φ (f - g) T x =
      flowOrbitalIntegral φ f T x - flowOrbitalIntegral φ g T x :=
  intervalIntegral.integral_sub hf hg

/-- Scalar homogeneity of `MeasureTheory.flowOrbitalIntegral` in the observable. -/
@[simp, grind =]
lemma flowOrbitalIntegral_smul (φ : ℝ → Ω → Ω) (c : ℝ) (f : Ω → E) (T : ℝ) (x : Ω) :
    flowOrbitalIntegral φ (c • f) T x = c • flowOrbitalIntegral φ f T x :=
  intervalIntegral.integral_smul c (fun t ↦ f (φ t x))

/-- The **continuous-time Birkhoff time average** $A_T^\phi f(x) = T^{-1} \cdot I_T^\phi f(x)$ of
$f : \Omega \to E$ along $\phi : \mathbb{R} \to \Omega \to \Omega$ ($0$ at $T = 0$). -/
noncomputable def flowBirkhoffAverage (φ : ℝ → Ω → Ω) (f : Ω → E) (T : ℝ) (x : Ω) : E :=
  T⁻¹ • flowOrbitalIntegral φ f T x

/-- Definitional expansion of `MeasureTheory.flowBirkhoffAverage`. -/
lemma flowBirkhoffAverage_def (φ : ℝ → Ω → Ω) (f : Ω → E) (T : ℝ) (x : Ω) :
    flowBirkhoffAverage φ f T x = T⁻¹ • flowOrbitalIntegral φ f T x := rfl

/-- At horizon $T = 0$, the continuous-time Birkhoff time average vanishes. -/
@[simp, grind =]
lemma flowBirkhoffAverage_zero (φ : ℝ → Ω → Ω) (f : Ω → E) (x : Ω) :
    flowBirkhoffAverage φ f 0 x = 0 := by simp [flowBirkhoffAverage]

/-- The continuous-time Birkhoff time average of the zero observable vanishes. -/
@[simp, grind =]
lemma flowBirkhoffAverage_zero_func (φ : ℝ → Ω → Ω) (T : ℝ) (x : Ω) :
    flowBirkhoffAverage φ (0 : Ω → E) T x = 0 := by simp [flowBirkhoffAverage]

/-- Scalar homogeneity of `MeasureTheory.flowBirkhoffAverage` in the observable. -/
@[simp, grind =]
lemma flowBirkhoffAverage_smul (φ : ℝ → Ω → Ω) (c : ℝ) (f : Ω → E) (T : ℝ) (x : Ω) :
    flowBirkhoffAverage φ (c • f) T x = c • flowBirkhoffAverage φ f T x := by
  rw [flowBirkhoffAverage, flowOrbitalIntegral_smul, flowBirkhoffAverage, smul_comm]

end OrbitalIntegral

section SemiflowInvariants

variable {Ω : Type*}

/-- The **semiflow-invariant $\sigma$-algebra**
$\mathcal{I}_\phi = \bigcap_{t \ge 0} \mathcal{I}_{\phi_t}$ of measurable sets $A \subseteq \Omega$
satisfying $\phi_t^{-1}(A) = A$ for all $t \ge 0$. -/
@[instance_reducible]
def semiflowInvariants [MeasurableSpace Ω] (φ : ℝ → Ω → Ω) : MeasurableSpace Ω :=
  ⨅ t : {t : ℝ // 0 ≤ t}, MeasurableSpace.invariants (φ t.val)

/-- Definitional expansion of `MeasureTheory.semiflowInvariants`. -/
lemma semiflowInvariants_def [MeasurableSpace Ω] (φ : ℝ → Ω → Ω) :
    semiflowInvariants φ = ⨅ t : {t : ℝ // 0 ≤ t}, MeasurableSpace.invariants (φ t.val) := rfl

/-- `semiflowInvariants φ` is a sub-$\sigma$-algebra of the ambient measurable space on $\Omega$. -/
lemma semiflowInvariants_le [m₀ : MeasurableSpace Ω] (φ : ℝ → Ω → Ω) :
    semiflowInvariants φ ≤ m₀ :=
  iInf_le_of_le ⟨0, le_rfl⟩ (MeasurableSpace.invariants_le _)

/-- For $t \ge 0$, `semiflowInvariants φ` is contained in `MeasurableSpace.invariants (φ t)`. -/
lemma semiflowInvariants_le_invariants [MeasurableSpace Ω] {φ : ℝ → Ω → Ω} {t : ℝ} (ht : 0 ≤ t) :
    semiflowInvariants φ ≤ MeasurableSpace.invariants (φ t) :=
  iInf_le (fun s : {s : ℝ // 0 ≤ s} ↦ MeasurableSpace.invariants (φ s.val)) ⟨t, ht⟩

/-- A set $A \subseteq \Omega$ is measurable for `MeasureTheory.semiflowInvariants φ` if and only
if $A$ is ambient-measurable and satisfies $\phi_t^{-1}(A) = A$ for all $t \ge 0$. -/
@[simp]
lemma measurableSet_semiflowInvariants_iff [MeasurableSpace Ω] {φ : ℝ → Ω → Ω} {A : Set Ω} :
    MeasurableSet[semiflowInvariants φ] A ↔
      MeasurableSet A ∧ ∀ t : ℝ, 0 ≤ t → φ t ⁻¹' A = A := by
  rw [semiflowInvariants_def, MeasurableSpace.measurableSet_iInf]
  exact ⟨fun h ↦ ⟨(h ⟨0, le_rfl⟩).1, fun t ht ↦ (h ⟨t, ht⟩).2⟩,
    fun ⟨hA, hinv⟩ ⟨t, ht⟩ ↦ ⟨hA, hinv t ht⟩⟩

/-- **Semiflow ergodicity**: every $A \in \mathcal{I}_\phi$ has $\mu(A) = 0$ or $\mu(A^c) = 0$. -/
def IsErgodicSemiflow [MeasurableSpace Ω] (φ : ℝ → Ω → Ω) (μ : Measure Ω) : Prop :=
  ∀ ⦃A : Set Ω⦄, MeasurableSet[semiflowInvariants φ] A → μ A = 0 ∨ μ Aᶜ = 0

/-- Definitional expansion of `MeasureTheory.IsErgodicSemiflow`. -/
lemma isErgodicSemiflow_def [MeasurableSpace Ω] (φ : ℝ → Ω → Ω) (μ : Measure Ω) :
    IsErgodicSemiflow φ μ =
      ∀ ⦃A : Set Ω⦄, MeasurableSet[semiflowInvariants φ] A → μ A = 0 ∨ μ Aᶜ = 0 := rfl

/-- Characterization of `MeasureTheory.IsErgodicSemiflow` in terms of ambient-measurable sets
invariant under $\phi_t$ for every $t \ge 0$. -/
@[simp, grind =]
lemma isErgodicSemiflow_iff [MeasurableSpace Ω] {φ : ℝ → Ω → Ω} {μ : Measure Ω} :
    IsErgodicSemiflow φ μ ↔
      ∀ ⦃A : Set Ω⦄, MeasurableSet A → (∀ t : ℝ, 0 ≤ t → φ t ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0 := by
  simp only [IsErgodicSemiflow, measurableSet_semiflowInvariants_iff, and_imp]

end SemiflowInvariants

section DeterministicSemiflow

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma semiflow_nat_eq_iterate {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x)) :
    ∀ (k : ℕ) (x : Ω), φ k x = (φ 1)^[k] x
  | 0, x => by simpa only [Nat.cast_zero, Function.iterate_zero_apply] using h0 x
  | k + 1, x => by
      rw [Nat.cast_add, Nat.cast_one, hadd (Nat.cast_nonneg k) zero_le_one x,
        semiflow_nat_eq_iterate h0 hadd k x, Function.iterate_succ_apply']

/-- **Semiflow cocycle additivity**: if $\phi_{s + t}(x) = \phi_t(\phi_s(x))$ for $s, t \ge 0$ and
$t \mapsto f(\phi_t(x))$ is interval-integrable on $[0, S + T]$ ($S, T \ge 0$), then
$I_{S + T}^\phi f(x) = I_S^\phi f(x) + I_T^\phi f(\phi_S(x))$. -/
theorem flowOrbitalIntegral_add_horizon {φ : ℝ → Ω → Ω}
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (f : Ω → E) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (x : Ω)
    (hint : IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 (S + T)) :
    flowOrbitalIntegral φ f (S + T) x =
      flowOrbitalIntegral φ f S x + flowOrbitalIntegral φ f T (φ S x) := by
  have hS_mem : S ∈ uIcc 0 (S + T) := by
    rw [uIcc_of_le (add_nonneg hS hT)]; exact ⟨hS, le_add_of_nonneg_right hT⟩
  obtain ⟨hint1, hint2⟩ := (IntervalIntegrable.trans_iff hS_mem).mp hint
  rw [flowOrbitalIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    flowOrbitalIntegral_def, flowOrbitalIntegral_def]
  congr 1
  have hshift : ∫ u in (0 : ℝ)..T, f (φ (S + u) x) = ∫ t in S..(S + T), f (φ t x) := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (fun t ↦ f (φ t x)) S (a := 0) (b := T)
  rw [← hshift, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ congrArg f (hadd hS hu.1.le x)

/-- **Semiflow orbital-integral commutator**: if $\phi_{s + t}(x) = \phi_t(\phi_s(x))$ for
$s, t \ge 0$ and $t \mapsto f(\phi_t(x))$ is interval-integrable on $[0, S + T]$ ($S, T \ge 0$),
then $I_T^\phi f(\phi_S(x)) - I_T^\phi f(x) = I_S^\phi f(\phi_T(x)) - I_S^\phi f(x)$. -/
theorem flowOrbitalIntegral_comm_sub {φ : ℝ → Ω → Ω}
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (f : Ω → E) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (x : Ω)
    (hint : IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 (S + T)) :
    flowOrbitalIntegral φ f T (φ S x) - flowOrbitalIntegral φ f T x =
      flowOrbitalIntegral φ f S (φ T x) - flowOrbitalIntegral φ f S x := by
  have h_eq := ((add_comm S T ▸ flowOrbitalIntegral_add_horizon hadd f hS hT x hint).symm).trans
    (flowOrbitalIntegral_add_horizon hadd f hT hS x (by rwa [add_comm T S]))
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm]; exact h_eq.trans (add_comm _ _))

/-- **Stationary-point orbital integral**: if $\phi_t(x) = x$ for all $t \ge 0$, then
$I_T^\phi f(x) = T \cdot f(x)$ for $T \ge 0$. -/
theorem flowOrbitalIntegral_of_stationary [CompleteSpace E] {φ : ℝ → Ω → Ω} {x : Ω}
    (hstat : ∀ t : ℝ, 0 ≤ t → φ t x = x) (f : Ω → E) {T : ℝ} (hT : 0 ≤ T) :
    flowOrbitalIntegral φ f T x = T • f x := by
  rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hT,
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ congrArg f (hstat t ht.1.le),
    setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero]

/-- **Stationary-point Birkhoff average**: if $\phi_t(x) = x$ for all $t \ge 0$, then
$A_T^\phi f(x) = f(x)$ for $T > 0$. -/
theorem flowBirkhoffAverage_of_stationary [CompleteSpace E] {φ : ℝ → Ω → Ω} {x : Ω}
    (hstat : ∀ t : ℝ, 0 ≤ t → φ t x = x) (f : Ω → E) {T : ℝ} (hT : 0 < T) :
    flowBirkhoffAverage φ f T x = f x := by
  rw [flowBirkhoffAverage_def, flowOrbitalIntegral_of_stationary hstat f hT.le, smul_smul,
    inv_mul_cancel₀ hT.ne', one_smul]

/-- **Integer-horizon orbital integral**: for a semiflow $\phi$ with $\phi_0(x) = x$ and
$\phi_{s + t}(x) = \phi_t(\phi_s(x))$ ($s, t \ge 0$), if $t \mapsto f(\phi_t(x))$ is
interval-integrable on $[0, N]$ for all $N \ge 0$, then
$I_n^\phi f(x) = S_n^{\phi_1} (I_1^\phi f)(x)$ for every $n \in \mathbb{N}$. -/
theorem flowOrbitalIntegral_nat_eq_birkhoffSum {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x)) (f : Ω → E) (x : Ω)
    (hint : ∀ N : ℝ, 0 ≤ N → IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 N) :
    ∀ n : ℕ, flowOrbitalIntegral φ f n x =
      birkhoffSum (φ 1) (fun y ↦ flowOrbitalIntegral φ f 1 y) n x
  | 0 => by simp
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one,
        flowOrbitalIntegral_add_horizon hadd f (Nat.cast_nonneg n) zero_le_one x
          (hint (n + 1) (by positivity)),
        flowOrbitalIntegral_nat_eq_birkhoffSum h0 hadd f x hint n,
        semiflow_nat_eq_iterate h0 hadd n x, birkhoffSum_succ_apply]

/-- **Unit-block discretization under interval integrability**: for a semiflow $\phi$, $T \ge 0$,
and $n = \lfloor T \rfloor$, if $t \mapsto f(\phi_t(x))$ is interval-integrable on $[0, N]$ for all
$N \ge 0$, $I_T^\phi f(x) = S_n^{\phi_1} (I_1^\phi f)(x) + \int_n^T f(\phi_t(x))\,\mathrm{d}t$. -/
theorem flowOrbitalIntegral_eq_birkhoffSum_add_rem_of_intervalIntegrable {φ : ℝ → Ω → Ω}
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (f : Ω → E) {T : ℝ} (hT : 0 ≤ T) (x : Ω)
    (hint : ∀ N : ℝ, 0 ≤ N → IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 N) :
    flowOrbitalIntegral φ f T x =
      birkhoffSum (φ 1) (fun y ↦ flowOrbitalIntegral φ f 1 y) ⌊T⌋₊ x +
        ∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x) := by
  have hn_mem : (⌊T⌋₊ : ℝ) ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]; exact ⟨Nat.cast_nonneg _, Nat.floor_le hT⟩
  obtain ⟨hint1, hint2⟩ := (IntervalIntegrable.trans_iff hn_mem).mp (hint T hT)
  rw [flowOrbitalIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    ← flowOrbitalIntegral_def, flowOrbitalIntegral_nat_eq_birkhoffSum h0 hadd f x hint ⌊T⌋₊]

/-- **Unit-block discretization under local integrability**: for a semiflow $\phi$, $T \ge 0$, and
$n = \lfloor T \rfloor$, whenever $t \mapsto f(\phi_t(x))$ is locally integrable on $[0, \infty)$,
$I_T^\phi f(x) = S_n^{\phi_1} (I_1^\phi f)(x) + \int_n^T f(\phi_t(x))\,\mathrm{d}t$. -/
theorem flowOrbitalIntegral_eq_birkhoffSum_add_rem {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (f : Ω → E) {T : ℝ} (hT : 0 ≤ T) (x : Ω)
    (hloc : LocallyIntegrableOn (fun t ↦ f (φ t x)) (Ici 0) volume) :
    flowOrbitalIntegral φ f T x =
      birkhoffSum (φ 1) (fun y ↦ flowOrbitalIntegral φ f 1 y) ⌊T⌋₊ x +
        ∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x) :=
  flowOrbitalIntegral_eq_birkhoffSum_add_rem_of_intervalIntegrable h0 hadd f hT x fun _ hN ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hN).mpr
      (hloc.integrableOn_compact_subset (fun _ ht ↦ ht.1) isCompact_Icc)

end DeterministicSemiflow

section FubiniAndRemainder

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

section WithoutNormedSpace

variable [NormedAddCommGroup E]

private lemma aestronglyMeasurable_prod_semiflow {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : AEStronglyMeasurable f μ) {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_nonneg : ∀ t ∈ s, 0 ≤ t) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ f (φ p.1 p.2)) ((volume.restrict s).prod μ) := by
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk.symm)
  refine (hf.stronglyMeasurable_mk.comp_measurable hφ_meas).aestronglyMeasurable.congr ?_
  have hnull : ((volume.restrict s).prod μ) ((Function.uncurry φ) ⁻¹' Z) = 0 := by
    rw [Measure.prod_apply (hφ_meas hZ_meas)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hφ_meas hZ_meas))).mpr ?_
    refine (ae_restrict_iff' hs_meas).mpr (Eventually.of_forall fun t ht ↦ ?_)
    change μ (φ t ⁻¹' Z) = 0
    rw [(hφ_mp (hs_nonneg t ht)).measure_preimage hZ_meas.nullMeasurableSet, hZ_zero]
  exact ae_iff.mpr (measure_mono_null (fun _ hp ↦ hZ_sub hp) hnull)

omit [IsFiniteMeasure μ] in
private lemma integral_comp_measurePreserving_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → F}
    (hg : AEStronglyMeasurable g μ) : ∫ x, g (T x) ∂μ = ∫ y, g y ∂μ := by
  have hmap : Measure.map T μ = μ := hT.map_eq
  rw [← integral_map hT.measurable.aemeasurable (by rwa [hmap]), hmap]

private lemma integrable_prod_semiflow {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : Integrable f μ) {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_fin : volume s < ∞) (hs_nonneg : ∀ t ∈ s, 0 ≤ t) :
    Integrable (fun p : ℝ × Ω ↦ f (φ p.1 p.2)) ((volume.restrict s).prod μ) := by
  let _ : Fact (volume s < ∞) := ⟨hs_fin⟩
  refine (integrable_prod_iff (aestronglyMeasurable_prod_semiflow hφ_meas hφ_mp
    hf.aestronglyMeasurable hs_meas hs_nonneg)).mpr ⟨?_, ?_⟩
  · exact (ae_restrict_iff' hs_meas).mpr (Eventually.of_forall fun t ht ↦
      (hφ_mp (hs_nonneg t ht)).integrable_comp_of_integrable hf)
  · refine Integrable.congr (integrable_const (∫ y, ‖f y‖ ∂μ)) ?_
    refine (ae_restrict_iff' hs_meas).mpr (Eventually.of_forall fun t ht ↦ ?_)
    dsimp only
    exact (integral_comp_measurePreserving_eq (hφ_mp (hs_nonneg t ht))
      hf.norm.aestronglyMeasurable).symm

/-- **Almost-everywhere local Bochner integrability**: for a jointly measurable $\mu$-preserving
family $\phi$ on a finite measure space and $f \in L^1(\mu; E)$, $t \mapsto f(\phi_t(x))$ is
locally integrable on $[0, \infty)$ for $\mu$-a.e. $x \in \Omega$. -/
theorem ae_locallyIntegrableOn_semiflow {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, LocallyIntegrableOn (fun t : ℝ ↦ f (φ t x)) (Ici 0) volume := by
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ f (φ t x)) (Icc 0 n) volume :=
    ae_all_iff.mpr fun n ↦ (integrable_prod_semiflow hφ_meas hφ_mp hf measurableSet_Icc
      measure_Icc_lt_top (fun _ ht ↦ ht.1)).prod_left_ae
  filter_upwards [hall] with x hx
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact integrableOn_empty
  · obtain ⟨N, hN⟩ := exists_nat_ge (sSup K)
    exact (hx N).mono_set fun t ht ↦ ⟨hK ht, (le_csSup hKc.bddAbove ht).trans hN⟩

/-- **Almost-everywhere interval integrability**: for a jointly measurable $\mu$-preserving family
$\phi$ on a finite measure space and $f \in L^1(\mu; E)$, $t \mapsto f(\phi_t(x))$ is
interval-integrable on $[0, b]$ for every $b \ge 0$ at $\mu$-a.e. $x \in \Omega$. -/
theorem ae_intervalIntegrable_semiflow {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, 0 ≤ b → IntervalIntegrable (fun t ↦ f (φ t x)) volume 0 b := by
  filter_upwards [ae_locallyIntegrableOn_semiflow hφ_meas hφ_mp hf] with x hx b hb
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    (hx.integrableOn_compact_subset (fun _ ht ↦ ht.1) isCompact_Icc)

/-- **Integrability of the unit-block norm integral**: for a jointly measurable $\mu$-preserving
family $\phi$ on a finite measure space and $f \in L^1(\mu; E)$,
$G_1(x) = \int_0^1 \|f(\phi_t(x))\|\,\mathrm{d}t$ belongs to $L^1(\mu; \mathbb{R})$. -/
theorem integrable_flowNormIntegral_one {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun x : Ω ↦ ∫ t in (0 : ℝ)..1, ‖f (φ t x)‖) μ :=
  (integrable_prod_semiflow hφ_meas hφ_mp hf.norm (s := Ioc 0 1) measurableSet_Ioc
    measure_Ioc_lt_top (fun _ ht ↦ ht.1.le)).integral_prod_right.congr
    (Eventually.of_forall fun _ ↦ (intervalIntegral.integral_of_le zero_le_one).symm)

/-- **Almost-everywhere sublinear decay of unit-block norm iterates**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space and $f \in L^1(\mu; E)$,
$\lim_{n \to \infty} n^{-1} \int_0^1 \|f(\phi_t(\phi_1^n(x)))\|\,\mathrm{d}t = 0$ $\mu$-a.e. -/
theorem ae_tendsto_inv_mul_flowNormIntegral_one_iterate {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1, ‖f (φ t ((φ 1)^[n] x))‖) atTop (𝓝 0) := by
  set G₁ : Ω → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, ‖f (φ t y)‖
  have hG₁ : Integrable G₁ μ := integrable_flowNormIntegral_one hφ_meas hφ_mp hf
  have hG₁_nonneg : ∀ y : Ω, 0 ≤ G₁ y := fun y ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  let G₀ : Ω → ℝ := hG₁.aestronglyMeasurable.mk G₁
  have hG₀_meas : Measurable G₀ := hG₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG₀_eq : G₁ =ᵐ[μ] G₀ := hG₁.aestronglyMeasurable.ae_eq_mk
  have hT : MeasurePreserving (φ 1) μ μ := hφ_mp zero_le_one
  have hiter_eq : ∀ᵐ x ∂μ, ∀ n : ℕ, G₁ ((φ 1)^[n] x) = G₀ ((φ 1)^[n] x) :=
    ae_all_iff.mpr fun n ↦ (hT.iterate n).quasiMeasurePreserving.ae_eq_comp hG₀_eq
  have hbc : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      ((k : ℝ) + 1) * G₀ ((φ 1)^[n] x) < (n : ℝ) := fun k ↦ by
    set c : ℝ := (k : ℝ) + 1
    have hmeas_set : ∀ n : ℕ, MeasurableSet {y : Ω | (n : ℝ) ≤ c * G₀ y} := fun n ↦
      measurableSet_le measurable_const (measurable_const.mul hG₀_meas)
    have hsum_ne_top : (∑' n : ℕ, μ {x : Ω | (n : ℝ) ≤ c * G₀ ((φ 1)^[n] x)}) ≠ ∞ := by
      have hpre : ∀ n : ℕ,
          μ {x : Ω | (n : ℝ) ≤ c * G₀ ((φ 1)^[n] x)} = μ {y : Ω | (n : ℝ) ≤ c * G₀ y} := fun n ↦
        (hT.iterate n).measure_preimage (hmeas_set n).nullMeasurableSet
      simp_rw [hpre, ← lintegral_indicator_one (hmeas_set _)]
      rw [← lintegral_tsum
        (f := fun n : ℕ ↦ ({y : Ω | (n : ℝ) ≤ c * G₀ y}).indicator (1 : Ω → ℝ≥0∞))
        fun n ↦ (measurable_const.indicator (hmeas_set n)).aemeasurable]
      have hpt_le : ∀ y : Ω,
          (∑' n : ℕ, ({z : Ω | (n : ℝ) ≤ c * G₀ z}).indicator (1 : Ω → ℝ≥0∞) y) ≤
            ENNReal.ofReal (c * G₀ y) + 1 := fun y ↦ by
        have hsupp : ∀ n : ℕ, n ∉ Finset.range (⌊c * G₀ y⌋₊ + 1) →
            ({z : Ω | (n : ℝ) ≤ c * G₀ z}).indicator (1 : Ω → ℝ≥0∞) y = 0 := fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          refine indicator_of_notMem (fun hle : (n : ℝ) ≤ c * G₀ y ↦ ?_) _
          have hlt : c * G₀ y < (⌊c * G₀ y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (c * G₀ y)
          have hge : (⌊c * G₀ y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [tsum_eq_sum hsupp]
        calc ∑ n ∈ Finset.range (⌊c * G₀ y⌋₊ + 1),
                ({z : Ω | (n : ℝ) ≤ c * G₀ z}).indicator (1 : Ω → ℝ≥0∞) y
            ≤ ∑ _n ∈ Finset.range (⌊c * G₀ y⌋₊ + 1), (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun n _ ↦ by
                by_cases hmem : y ∈ {z : Ω | (n : ℝ) ≤ c * G₀ z}
                · rw [indicator_of_mem hmem]; rfl
                · rw [indicator_of_notMem hmem]; exact zero_le
          _ = (⌊c * G₀ y⌋₊ : ℝ≥0∞) + 1 := by simp
          _ ≤ ENNReal.ofReal (c * G₀ y) + 1 := by
              gcongr
              rcases le_total 0 (c * G₀ y) with hnn | hnp
              · rw [← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal (Nat.floor_le hnn)
              · rw [Nat.floor_eq_zero.mpr (hnp.trans_lt zero_lt_one), Nat.cast_zero]
                exact zero_le
      have hfin_G₀ : ∫⁻ y, ENNReal.ofReal (G₀ y) ∂μ < ∞ := by
        calc ∫⁻ y, ENNReal.ofReal (G₀ y) ∂μ
            ≤ ∫⁻ y, ‖G₀ y‖ₑ ∂μ := lintegral_mono fun y ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ = ∫⁻ y, ‖G₁ y‖ₑ ∂μ := lintegral_congr_ae (hG₀_eq.symm.mono fun _ hx ↦ congrArg _ hx)
          _ < ∞ := hG₁.2
      refine ne_of_lt ((lintegral_mono hpt_le).trans_lt ?_)
      rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      have hmul : ∫⁻ y, ENNReal.ofReal (c * G₀ y) ∂μ =
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (G₀ y) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (show 0 ≤ c by positivity)]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hG₀_meas)
      rw [hmul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_G₀,
        measure_lt_top μ univ⟩
    filter_upwards [ae_eventually_notMem hsum_ne_top] with x hx
    exact hx.mono fun n hn ↦ lt_of_not_ge hn
  filter_upwards [hiter_eq, ae_all_iff.mpr hbc] with x hx_eq hx_bc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_bc k)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (hG₁_nonneg ((φ 1)^[n] x))), hx_eq n]
  have hlt : ((k : ℝ) + 1) * G₀ ((φ 1)^[n] x) < (n : ℝ) := hN n ((le_max_left N 1).trans hn)
  have hdiv : (n : ℝ)⁻¹ * G₀ ((φ 1)^[n] x) < 1 / ((k : ℝ) + 1) := by
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn_pos, inv_mul_eq_div, lt_div_iff₀' hc_pos]
    exact hlt
  exact hdiv.trans hk

end WithoutNormedSpace

section WithNormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability of the finite-horizon orbital integral**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space, $f \in L^1(\mu; E)$, and $T \ge 0$,
$x \mapsto I_T^\phi f(x)$ belongs to $L^1(\mu; E)$. -/
theorem integrable_flowOrbitalIntegral_of_nonneg {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : Integrable f μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun x : Ω ↦ flowOrbitalIntegral φ f T x) μ :=
  (integrable_prod_semiflow hφ_meas hφ_mp hf (s := Ioc 0 T) measurableSet_Ioc
    measure_Ioc_lt_top (fun _ ht ↦ ht.1.le)).integral_prod_right.congr
    (Eventually.of_forall fun _ ↦ (intervalIntegral.integral_of_le hT).symm)

/-- **$L^1$ norm bound for finite-horizon orbital integrals**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space, $f \in L^1(\mu; E)$, and $s \ge 0$,
$\int_\Omega \|I_s^\phi f(x)\|\,\mathrm{d}\mu(x) \le s \int_\Omega \|f(x)\|\,\mathrm{d}\mu(x)$. -/
theorem integral_norm_flowOrbitalIntegral_le_of_nonneg {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : Integrable f μ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, ‖flowOrbitalIntegral φ f s x‖ ∂μ ≤ s * ∫ x, ‖f x‖ ∂μ := by
  have hFs := integrable_flowOrbitalIntegral_of_nonneg hφ_meas hφ_mp hf hs
  have hprod := integrable_prod_semiflow hφ_meas hφ_mp hf.norm (s := Ioc 0 s) measurableSet_Ioc
    measure_Ioc_lt_top (fun _ ht ↦ ht.1.le)
  have hGs := hprod.integral_prod_right.congr (Eventually.of_forall fun _ ↦
    (intervalIntegral.integral_of_le hs).symm)
  calc ∫ x, ‖flowOrbitalIntegral φ f s x‖ ∂μ
      ≤ ∫ x, (∫ t in (0 : ℝ)..s, ‖f (φ t x)‖) ∂μ := integral_mono hFs.norm hGs fun x ↦ by
          rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hs,
            intervalIntegral.integral_of_le hs]
          exact norm_integral_le_integral_norm _
    _ = ∫ x, (∫ t in Ioc (0 : ℝ) s, ‖f (φ t x)‖) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ intervalIntegral.integral_of_le hs)
    _ = ∫ t in Ioc (0 : ℝ) s, (∫ x, ‖f (φ t x)‖ ∂μ) := by
        rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
    _ = ∫ _t in Ioc (0 : ℝ) s, (∫ x, ‖f x‖ ∂μ) := setIntegral_congr_fun measurableSet_Ioc
          fun _ ht ↦ integral_comp_measurePreserving_eq (hφ_mp ht.1.le) hf.norm.aestronglyMeasurable
    _ = s * ∫ x, ‖f x‖ ∂μ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hs, sub_zero, smul_eq_mul]

/-- **Integrability of the unit-block orbital observable**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space and $f \in L^1(\mu; E)$,
$F_1(x) = I_1^\phi f(x)$ belongs to $L^1(\mu; E)$. -/
theorem integrable_flowOrbitalIntegral_one {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun x : Ω ↦ flowOrbitalIntegral φ f 1 x) μ :=
  integrable_flowOrbitalIntegral_of_nonneg hφ_meas hφ_mp hf zero_le_one

/-- **$L^1$ norm contraction of the unit-block orbital observable**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space and $f \in L^1(\mu; E)$,
$\int_\Omega \|I_1^\phi f(x)\|\,\mathrm{d}\mu(x) \le \int_\Omega \|f(x)\|\,\mathrm{d}\mu(x)$. -/
theorem integral_norm_flowOrbitalIntegral_one_le {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∫ x, ‖flowOrbitalIntegral φ f 1 x‖ ∂μ ≤ ∫ x, ‖f x‖ ∂μ := by
  simpa only [one_mul] using
    integral_norm_flowOrbitalIntegral_le_of_nonneg hφ_meas hφ_mp hf zero_le_one

/-- **`eLpNorm` $L^1$ contraction of the unit-block orbital observable**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space and $f \in L^1(\mu; E)$,
$\|I_1^\phi f\|_{L^1(\mu; E)} \le \|f\|_{L^1(\mu; E)}$. -/
theorem eLpNorm_one_flowOrbitalIntegral_one_le {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    eLpNorm (fun x ↦ flowOrbitalIntegral φ f 1 x) 1 μ ≤ eLpNorm f 1 μ := by
  have hF₁ := integrable_flowOrbitalIntegral_one hφ_meas hφ_mp hf
  rw [eLpNorm_one_eq_lintegral_eNorm hF₁.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hF₁, ← ofReal_integral_norm_eq_lintegral_eNorm hf]
  exact ENNReal.ofReal_le_ofReal (integral_norm_flowOrbitalIntegral_one_le hφ_meas hφ_mp hf)

/-- **Set-integral preservation on semiflow-invariant sets**: for a jointly measurable
$\mu$-preserving family $\phi$ on a finite measure space, $f \in L^1(\mu; E)$, and
$A \in \mathcal{I}_\phi$, $\int_A I_1^\phi f\,\mathrm{d}\mu = \int_A f\,\mathrm{d}\mu$. -/
theorem setIntegral_flowOrbitalIntegral_one_eq [CompleteSpace E] {φ : ℝ → Ω → Ω}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ)
    {f : Ω → E} (hf : Integrable f μ) {A : Set Ω} (hA : MeasurableSet[semiflowInvariants φ] A) :
    ∫ x in A, flowOrbitalIntegral φ f 1 x ∂μ = ∫ x in A, f x ∂μ := by
  obtain ⟨hA_meas, hA_inv⟩ := measurableSet_semiflowInvariants_iff.mp hA
  have hprod : Integrable (fun p : ℝ × Ω ↦ f (φ p.1 p.2))
      ((volume.restrict (Ioc 0 1)).prod (μ.restrict A)) :=
    (integrable_prod_semiflow hφ_meas hφ_mp hf measurableSet_Ioc measure_Ioc_lt_top
      (fun _ ht ↦ ht.1.le)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc ∫ x in A, flowOrbitalIntegral φ f 1 x ∂μ
      = ∫ x in A, (∫ t in Ioc (0 : ℝ) 1, f (φ t x)) ∂μ :=
        setIntegral_congr_fun hA_meas fun _ _ ↦ intervalIntegral.integral_of_le zero_le_one
    _ = ∫ t in Ioc (0 : ℝ) 1, (∫ x in A, f (φ t x) ∂μ) := by
        rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
    _ = ∫ _t in Ioc (0 : ℝ) 1, (∫ x in A, f x ∂μ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [← integral_indicator hA_meas, ← integral_indicator hA_meas]
        have heq_ind : A.indicator (fun x ↦ f (φ t x)) = fun x ↦ A.indicator f (φ t x) := by
          ext x
          have hx_iff : φ t x ∈ A ↔ x ∈ A := by
            change x ∈ φ t ⁻¹' A ↔ x ∈ A; rw [hA_inv t ht.1.le]
          by_cases hx : x ∈ A
          · rw [indicator_of_mem hx, indicator_of_mem (hx_iff.mpr hx)]
          · rw [indicator_of_notMem hx, indicator_of_notMem (mt hx_iff.mp hx)]
        rw [heq_ind]
        exact integral_comp_measurePreserving_eq (hφ_mp ht.1.le)
          (hf.aestronglyMeasurable.indicator hA_meas)
    _ = ∫ x in A, f x ∂μ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

omit [MeasurableSpace Ω] in
/-- **Unit-block norm bound on the fractional remainder**: for a semiflow $\phi$ with
$\phi_0(x) = x$ and $\phi_{s + t}(x) = \phi_t(\phi_s(x))$ ($s, t \ge 0$), whenever
$t \mapsto f(\phi_t(x))$ is locally integrable on $[0, \infty)$ and $T \ge 0$,
$\|\int_{\lfloor T \rfloor}^T f(\phi_t(x))\,\mathrm{d}t\| \le
\int_0^1 \|f(\phi_u(\phi_1^{\lfloor T \rfloor}(x)))\|\,\mathrm{d}u$. -/
theorem norm_rem_le_flowNormIntegral_one_iterate {φ : ℝ → Ω → Ω}
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    {f : Ω → E} {x : Ω} (hloc : LocallyIntegrableOn (fun t ↦ f (φ t x)) (Ici 0) volume)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x)‖ ≤ ∫ u in (0 : ℝ)..1, ‖f (φ u ((φ 1)^[⌊T⌋₊] x))‖ := by
  set n : ℕ := ⌊T⌋₊
  have hint_norm : IntegrableOn (fun t ↦ ‖f (φ t x)‖) (Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
    (hloc.norm.integrableOn_compact_subset (t := Icc (n : ℝ) ((n : ℝ) + 1))
      (fun _ ht ↦ (Nat.cast_nonneg n).trans ht.1) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hshift : ∫ u in (0 : ℝ)..1, ‖f (φ ((n : ℝ) + u) x)‖ =
      ∫ t in (n : ℝ)..((n : ℝ) + 1), ‖f (φ t x)‖ := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (fun t ↦ ‖f (φ t x)‖) (n : ℝ) (a := 0) (b := 1)
  calc ‖∫ t in (n : ℝ)..T, f (φ t x)‖
      = ‖∫ t in Ioc (n : ℝ) T, f (φ t x)‖ := by
        rw [intervalIntegral.integral_of_le (Nat.floor_le hT)]
    _ ≤ ∫ t in Ioc (n : ℝ) T, ‖f (φ t x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f (φ t x)‖ :=
        setIntegral_mono_set hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ ht ↦ ⟨ht.1, ht.2.trans (Nat.lt_floor_add_one T).le⟩)
    _ = ∫ u in (0 : ℝ)..1, ‖f (φ ((n : ℝ) + u) x)‖ :=
        (intervalIntegral.integral_of_le (by linarith)).symm.trans hshift.symm
    _ = ∫ u in (0 : ℝ)..1, ‖f (φ u ((φ 1)^[n] x))‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [hadd (Nat.cast_nonneg n) hu.1.le x, semiflow_nat_eq_iterate h0 hadd n x]

/-- **Almost-everywhere vanishing of the normalized fractional remainder**: for a jointly
measurable $\mu$-preserving semiflow $\phi$ on a finite measure space and $f \in L^1(\mu; E)$,
$\lim_{T \to +\infty} T^{-1} \|\int_{\lfloor T \rfloor}^T f(\phi_t(x))\,\mathrm{d}t\| = 0$
$\mu$-a.e. -/
theorem ae_tendsto_inv_mul_norm_rem_semiflow {φ : ℝ → Ω → Ω} (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φ (s + t) x = φ t (φ s x))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ T⁻¹ * ‖∫ t in (⌊T⌋₊ : ℝ)..T, f (φ t x)‖) atTop (𝓝 0) := by
  filter_upwards [ae_locallyIntegrableOn_semiflow hφ_meas hφ_mp hf,
    ae_tendsto_inv_mul_flowNormIntegral_one_iterate hφ_meas hφ_mp hf] with x hloc hlim
  refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun _ _ ↦ by positivity)
    ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ ?_) (hlim.comp tendsto_nat_floor_atTop)
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hn_pos : (0 : ℝ) < ⌊T⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT1)
  exact mul_le_mul (inv_anti₀ hn_pos (Nat.floor_le hT0))
    (norm_rem_le_flowNormIntegral_one_iterate h0 hadd hloc hT0)
    (norm_nonneg _) (inv_nonneg.mpr hn_pos.le)

end WithNormedSpace

end FubiniAndRemainder

end MeasureTheory
