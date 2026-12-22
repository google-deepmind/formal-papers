module

public import PaperLib.Dynamics.OrbitEquivalence.FlowEquivalence
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.MappingTorus.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Mapping-Torus Suspension Flows and Positive-Roof Special Semiflows

This module develops continuous-time unit-speed suspension flows on `TauCeti.MappingTorus`,
topological flow conjugacy with `Homeomorph.SuspensionSpace`, positive-roof special semiflows,
lap counters, Birkhoff-sum bracket characterizations, additive semiflow cocycle identities, and
joint Borel measurability:

1. **Mapping-torus unit suspension flow and topological flow conjugacy**:
   - `TauCeti.MappingTorus.suspensionFlow`: the continuous unit-speed $\mathbb{R}$-flow on
     `TauCeti.MappingTorus φ` induced by $(t, [x, s]_\varphi) \mapsto [x, s + t]_\varphi$, with
     monodromy return formulas, circle-projection equivariance, and functoriality along
     `TauCeti.MappingTorus.map`.
   - `TauCeti.MappingTorus.homeomorphSuspensionSpace`: explicit homeomorphism from
     `TauCeti.MappingTorus φ⁻¹` onto `Homeomorph.SuspensionSpace φ` intertwining
     `TauCeti.MappingTorus.suspensionFlow φ⁻¹` with `Homeomorph.suspensionFlow φ`.

2. **Positive-roof special semiflows, lap counters, cocycles, and joint measurability**:
   - `Dynamics.specialPhaseSpace`, `Dynamics.SpecialPhaseSubtype`, `Dynamics.lapCount`,
     `Dynamics.specialSemiflow`, and `Dynamics.specialSemiflowRestrict`: phase space
     $\Lambda_f = \{(x, s) \mid 0 \le s < f(x)\}$, lap counter via `birkhoffSum`, and
     continuous-time special semiflow $\Phi_f^t(x, s) = (T^m x, s + t - S_m f(x))$.
   - Two-sided Birkhoff-sum bracket characterizations of `Dynamics.lapCount`, identity at $t = 0$,
     forward invariance of $\Lambda_f$, exact additive cocycle $\Phi_f^{t_1 + t_2} = \Phi_f^{t_2}
     \circ \Phi_f^{t_1}$ on $\Lambda_f$, base return at $S_n f(x)$, and joint Borel measurability.

## Main declarations

- `TauCeti.MappingTorus.suspensionFlow`, `TauCeti.MappingTorus.homeomorphSuspensionSpace`,
  `TauCeti.MappingTorus.homeomorphSuspensionSpace_suspensionFlow`,
  `TauCeti.MappingTorus.isSemiconjugacy_homeomorphSuspensionSpace`
- `Dynamics.specialPhaseSpace`, `Dynamics.SpecialPhaseSubtype`, `Dynamics.lapCount`,
  `Dynamics.specialSemiflow`, `Dynamics.specialSemiflowRestrict`
- `Dynamics.nsmul_le_birkhoffSum_of_pos`, `Dynamics.lapCount_le_iff_of_pos`,
  `Dynamics.lapCount_eq_iff_birkhoffSum_bounds`
- `Dynamics.specialSemiflow_zero_of_mem`, `Dynamics.specialSemiflow_mem_specialPhaseSpace`,
  `Dynamics.specialSemiflow_add_of_mem`, `Dynamics.specialSemiflow_birkhoffSum`,
  `Dynamics.specialSemiflow_iterate_mul`
- `Dynamics.measurable_lapCount`, `Dynamics.measurable_specialSemiflow_uncurry`,
  `Dynamics.measurable_specialSemiflow`, `Dynamics.measurable_specialSemiflowRestrict`

## References

* I. V. Podvigin, V. V. Ryzhikov, *The full diapason of convergence rates of Birkhoff averages
  for ergodic flows*, arXiv:2601.21404 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Mapping-Torus Unit Suspension Flow and Topological Flow Conjugacy -/

namespace TauCeti.MappingTorus

open Topology

section SuspensionFlow

variable {F : Type*} [TopologicalSpace F]

/-- Coherence of `TauCeti.MappingTorus.mk` under time-`t` translation along `ℤ`-orbits. -/
theorem mk_shift_invariant (φ : F ≃ₜ F) (t : ℝ) (n : ℤ) (x : F) (s : ℝ) :
    mk φ ((φ ^ n) x) (s + n + t) = mk φ x (s + t) := by
  have hadd : s + (n : ℝ) + t = s + t + (n : ℝ) := by ring
  rw [hadd, mk_vadd]

/-- The continuous unit-speed mapping-torus suspension flow on `TauCeti.MappingTorus φ`, acting on
cylinder equivalence classes via `(t, mk φ x s) ↦ mk φ x (s + t)`. -/
def suspensionFlow (φ : F ≃ₜ F) : _root_.Flow ℝ (MappingTorus φ) where
  toFun t := lift φ (fun p ↦ mk φ p.1 (p.2 + t)) (mk_shift_invariant φ t)
  cont' := by
    let q : F × ℝ → MappingTorus φ := fun p ↦ mk φ p.1 p.2
    have hq : IsOpenQuotientMap q := ⟨mk_surjective φ, continuous_mk φ, isOpenMap_mk φ⟩
    rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
    have hcomp :
        ((Function.uncurry fun t ↦ lift φ (fun p ↦ mk φ p.1 (p.2 + t))
          (mk_shift_invariant φ t)) ∘ Prod.map id q) =
          fun w : ℝ × F × ℝ ↦ mk φ w.2.1 (w.2.2 + w.1) := by
      ext ⟨t, x, s⟩
      exact lift_mk φ _ _ x s
    rw [hcomp]
    exact (continuous_mk φ).comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_fst))
  map_add' t₁ t₂ z := by
    obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective φ z
    dsimp only
    rw [lift_mk, lift_mk, lift_mk]
    congr 1
    ring
  map_zero' z := by
    obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective φ z
    dsimp only
    rw [lift_mk, add_zero]

/-- Definitional characterization of `TauCeti.MappingTorus.suspensionFlow` via
`TauCeti.MappingTorus.lift`. -/
theorem suspensionFlow_def (φ : F ≃ₜ F) (t : ℝ) :
    suspensionFlow φ t =
      lift φ (fun p ↦ mk φ p.1 (p.2 + t)) (fun n x s ↦ by
        have hadd : s + (n : ℝ) + t = s + t + (n : ℝ) := by ring
        rw [hadd, mk_vadd]) :=
  rfl

/-- Evaluation of `TauCeti.MappingTorus.suspensionFlow` on a quotient class `mk φ x s`. -/
@[simp, grind =]
theorem suspensionFlow_mk (φ : F ≃ₜ F) (t : ℝ) (x : F) (s : ℝ) :
    suspensionFlow φ t (mk φ x s) = mk φ x (s + t) := by
  rw [suspensionFlow_def, lift_mk]

/-- Flowing for time `-1` from the zero-height fiber inclusion `incl φ x` lands at
`incl φ (φ x)` because `mk φ (φ x) 0 = mk φ x (-1)`. -/
@[grind =]
theorem suspensionFlow_neg_one_incl (φ : F ≃ₜ F) (x : F) :
    suspensionFlow φ (-1) (incl φ x) = incl φ (φ x) := by
  rw [incl_apply, incl_apply, suspensionFlow_mk, zero_add, ← mk_apply_add_one φ x (-1),
    neg_add_cancel]

/-- Flowing for time `1` from `incl φ (φ x)` returns to `incl φ x` because
`mk φ (φ x) 1 = mk φ x 0`. -/
@[grind =]
theorem suspensionFlow_one_incl_apply (φ : F ≃ₜ F) (x : F) :
    suspensionFlow φ 1 (incl φ (φ x)) = incl φ x := by
  rw [incl_apply, incl_apply, suspensionFlow_mk, zero_add, ← zero_add (1 : ℝ),
    mk_apply_add_one]

/-- Circle-projection equivariance of `TauCeti.MappingTorus.suspensionFlow` over `UnitAddCircle`. -/
@[simp, grind =]
theorem proj_suspensionFlow (φ : F ≃ₜ F) (t : ℝ) (z : MappingTorus φ) :
    proj φ (suspensionFlow φ t z) = (t : UnitAddCircle) + proj φ z := by
  obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective φ z
  rw [suspensionFlow_mk, proj_mk, proj_mk, ← AddCircle.coe_add, add_comm]

/-- Any continuous map `g : C(F, G)` semiconjugating `φ` to `ψ` induces an `ℝ`-flow-equivariant
map `TauCeti.MappingTorus.map φ ψ g h` between their mapping tori. -/
theorem map_suspensionFlow {G : Type*} [TopologicalSpace G] (φ : F ≃ₜ F) (ψ : G ≃ₜ G)
    (g : C(F, G)) (h : Function.Semiconj g φ ψ) (t : ℝ) (z : MappingTorus φ) :
    map φ ψ g h (suspensionFlow φ t z) = suspensionFlow ψ t (map φ ψ g h z) := by
  obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective φ z
  rw [suspensionFlow_mk, map_mk, map_mk, suspensionFlow_mk]

/-- Coherence of `Homeomorph.suspensionMk φ` along `ℤ`-orbits of `φ⁻¹`. -/
theorem suspensionMk_orbit_inv (φ : F ≃ₜ F) (n : ℤ) (x : F) (s : ℝ) :
    φ.suspensionMk ((φ⁻¹ ^ n) x) (s + n) = φ.suspensionMk x s := by
  rw [Homeomorph.suspensionMk_eq_iff]
  refine ⟨-n, ?_, by push_cast; ring⟩
  rw [neg_neg, inv_zpow, ← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply]

/-- Coherence of `TauCeti.MappingTorus.mk φ⁻¹` across `Homeomorph.suspensionSetoid φ`. -/
theorem mk_inv_of_suspensionSetoid (φ : F ≃ₜ F) {p q : F × ℝ}
    (hpq : φ.suspensionSetoid p q) :
    mk φ⁻¹ p.1 p.2 = mk φ⁻¹ q.1 q.2 := by
  obtain ⟨k, hk1, hk2⟩ := Homeomorph.suspensionSetoid_rel_iff.mp hpq
  rw [mk_eq_iff]
  refine ⟨-k, ?_, by push_cast; linarith⟩
  rw [hk1, inv_zpow, zpow_neg, inv_inv, ← Homeomorph.mul_apply, mul_inv_cancel,
    Homeomorph.one_apply]

/-- Canonical homeomorphism identifying `TauCeti.MappingTorus φ⁻¹` with the dynamical unit
suspension space `Homeomorph.SuspensionSpace φ` via `mk φ⁻¹ x s ↦ φ.suspensionMk x s`. -/
def homeomorphSuspensionSpace (φ : F ≃ₜ F) :
    MappingTorus φ⁻¹ ≃ₜ φ.SuspensionSpace where
  toFun := lift φ⁻¹ (fun p ↦ φ.suspensionMk p.1 p.2) (suspensionMk_orbit_inv φ)
  invFun := Quotient.lift (fun p ↦ mk φ⁻¹ p.1 p.2) fun _ _ hpq ↦
    mk_inv_of_suspensionSetoid φ hpq
  left_inv z := by
    obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective φ⁻¹ z
    dsimp only
    rw [lift_mk, Homeomorph.suspensionMk_def, Quotient.lift_mk]
  right_inv w := by
    obtain ⟨⟨x, s⟩, ⟨_, rfl⟩, _⟩ := φ.existsUnique_rep_Ico w
    dsimp only
    rw [Homeomorph.suspensionMk_def, Quotient.lift_mk, lift_mk, ← Homeomorph.suspensionMk_def]
  continuous_toFun := by
    refine continuous_lift φ⁻¹ _ ?_
    have hfun : (fun p : F × ℝ ↦ φ.suspensionMk p.1 p.2) = Quotient.mk φ.suspensionSetoid := by
      ext ⟨x, s⟩
      exact Homeomorph.suspensionMk_def φ x s
    rw [hfun]
    exact continuous_quotient_mk'
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_mk φ⁻¹)

/-- Definitional characterization of the forward map of
`TauCeti.MappingTorus.homeomorphSuspensionSpace` via `TauCeti.MappingTorus.lift`. -/
theorem homeomorphSuspensionSpace_def (φ : F ≃ₜ F) :
    ⇑(homeomorphSuspensionSpace φ) =
      lift φ⁻¹ (fun p ↦ φ.suspensionMk p.1 p.2) (fun n x s ↦ by
        rw [Homeomorph.suspensionMk_eq_iff]
        exact ⟨-n, by rw [neg_neg, inv_zpow, ← Homeomorph.mul_apply, mul_inv_cancel,
          Homeomorph.one_apply], by push_cast; ring⟩) :=
  rfl

/-- Forward evaluation of `TauCeti.MappingTorus.homeomorphSuspensionSpace` on `mk φ⁻¹ x s`. -/
@[simp, grind =]
theorem homeomorphSuspensionSpace_mk (φ : F ≃ₜ F) (x : F) (s : ℝ) :
    homeomorphSuspensionSpace φ (mk φ⁻¹ x s) = φ.suspensionMk x s := by
  rw [homeomorphSuspensionSpace_def, lift_mk]

/-- Inverse evaluation of `TauCeti.MappingTorus.homeomorphSuspensionSpace` on
`φ.suspensionMk x s`. -/
@[simp, grind =]
theorem homeomorphSuspensionSpace_symm_suspensionMk (φ : F ≃ₜ F) (x : F) (s : ℝ) :
    (homeomorphSuspensionSpace φ).symm (φ.suspensionMk x s) = mk φ⁻¹ x s :=
  (homeomorphSuspensionSpace φ).symm_apply_eq.mpr (homeomorphSuspensionSpace_mk φ x s).symm

/-- `TauCeti.MappingTorus.homeomorphSuspensionSpace` intertwines `suspensionFlow φ⁻¹` on
`MappingTorus φ⁻¹` with `Homeomorph.suspensionFlow φ` on `φ.SuspensionSpace`. -/
@[simp, grind =]
theorem homeomorphSuspensionSpace_suspensionFlow (φ : F ≃ₜ F) (t : ℝ) (z : MappingTorus φ⁻¹) :
    homeomorphSuspensionSpace φ (suspensionFlow φ⁻¹ t z) =
      φ.suspensionFlow t (homeomorphSuspensionSpace φ z) := by
  obtain ⟨⟨x, s⟩, rfl⟩ := mk_surjective φ⁻¹ z
  rw [suspensionFlow_mk, homeomorphSuspensionSpace_mk, homeomorphSuspensionSpace_mk,
    Homeomorph.suspensionFlow_suspensionMk]

/-- `TauCeti.MappingTorus.homeomorphSuspensionSpace` is a topological flow semiconjugacy (hence a
homeomorphic flow conjugacy) from `suspensionFlow φ⁻¹` to `φ.suspensionFlow`. -/
theorem isSemiconjugacy_homeomorphSuspensionSpace (φ : F ≃ₜ F) :
    _root_.Flow.IsSemiconjugacy (homeomorphSuspensionSpace φ) (suspensionFlow φ⁻¹)
      φ.suspensionFlow :=
  ⟨(homeomorphSuspensionSpace φ).continuous, (homeomorphSuspensionSpace φ).surjective,
    homeomorphSuspensionSpace_suspensionFlow φ⟩

end SuspensionFlow

end TauCeti.MappingTorus

/-! ### Positive-Roof Special Semiflow, Lap Counter, Cocycle, and Joint Measurability -/

namespace Dynamics

open MeasureTheory Set

section SpecialSemiflow

variable {X : Type*}

/-- Monotonicity of `m ↦ birkhoffSum T f m x` when `0 ≤ f y` for all `y : X`. -/
theorem monotone_birkhoffSum_of_nonneg (T : X → X) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : X) : Monotone (fun m ↦ birkhoffSum T f m x) :=
  monotone_nat_of_le_succ fun m ↦ by
    rw [birkhoffSum_succ_apply]
    linarith [hf (T^[m] x)]

/-- Linear growth lower bound `n * ε ≤ birkhoffSum T f n x` when `f y ≥ ε` for all `y : X`. -/
theorem nsmul_le_birkhoffSum_of_pos (T : X → X) {f : X → ℝ} {ε : ℝ} (hf : ∀ y, ε ≤ f y)
    (n : ℕ) (x : X) : (n : ℝ) * ε ≤ birkhoffSum T f n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih (hf (T^[n] x))

private lemma exists_lt_birkhoffSum_succ (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (x : X) (u : ℝ) :
    ∃ m : ℕ, u < birkhoffSum T f (m + 1) x := by
  obtain ⟨m, hm⟩ := exists_nat_gt (u / ε)
  refine ⟨m, ?_⟩
  have h1 : u < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have h2 : (m : ℝ) * ε < ((m + 1 : ℕ) : ℝ) * ε := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  exact (h1.trans h2).trans_le (nsmul_le_birkhoffSum_of_pos T hf (m + 1) x)

/-- The special semiflow phase space `Λ_f = {p : X × ℝ | 0 ≤ p.2 ∧ p.2 < f p.1}` under a roof
function `f : X → ℝ`. -/
def specialPhaseSpace (f : X → ℝ) : Set (X × ℝ) :=
  {p : X × ℝ | 0 ≤ p.2 ∧ p.2 < f p.1}

/-- Definitional unfolding of `Dynamics.specialPhaseSpace`. -/
theorem specialPhaseSpace_def (f : X → ℝ) :
    specialPhaseSpace f = {p : X × ℝ | 0 ≤ p.2 ∧ p.2 < f p.1} :=
  rfl

/-- Membership characterization for `Dynamics.specialPhaseSpace`. -/
@[simp, grind =]
theorem mem_specialPhaseSpace_iff (f : X → ℝ) (p : X × ℝ) :
    p ∈ specialPhaseSpace f ↔ 0 ≤ p.2 ∧ p.2 < f p.1 :=
  Iff.rfl

/-- Vertical fiber of `Dynamics.specialPhaseSpace f` over `x : X`. -/
@[simp, grind =]
theorem preimage_mk_specialPhaseSpace (f : X → ℝ) (x : X) :
    Prod.mk x ⁻¹' specialPhaseSpace f = Ico 0 (f x) :=
  rfl

/-- The subtype `↥(specialPhaseSpace f)` representing the phase space `Λ_f` under roof `f`. -/
abbrev SpecialPhaseSubtype (f : X → ℝ) :=
  ↥(specialPhaseSpace f)

/-- The lap counter `N_lap(T, f, x, u) ∈ ℕ` for a transformation `T : X → X` and roof function
`f : X → ℝ`, defined as the least `m : ℕ` with `u < birkhoffSum T f (m + 1) x` when such `m`
exists, and `0` otherwise. -/
noncomputable def lapCount (T : X → X) (f : X → ℝ) (x : X) (u : ℝ) : ℕ :=
  @dite _ (∃ m : ℕ, u < birkhoffSum T f (m + 1) x) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 0)

/-- Definitional characterization of `Dynamics.lapCount` via `Nat.find` when an exceeding Birkhoff
sum exists, and `0` otherwise. -/
theorem lapCount_def (T : X → X) (f : X → ℝ) (x : X) (u : ℝ) :
    lapCount T f x u =
      @dite _ (∃ m : ℕ, u < birkhoffSum T f (m + 1) x) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 0) :=
  rfl

private lemma lapCount_eq_find_of_exists {T : X → X} {f : X → ℝ} {x : X} {u : ℝ}
    (h : ∃ m : ℕ, u < birkhoffSum T f (m + 1) x) :
    lapCount T f x u = @Nat.find _ (fun _ ↦ Classical.propDecidable _) h := by
  classical
  change (if hex : ∃ m : ℕ, u < birkhoffSum T f (m + 1) x then Nat.find hex else 0) = Nat.find h
  exact dite_eq_left h

/-- Whenever `u < f x`, the lap counter `Dynamics.lapCount` vanishes. -/
@[simp, grind =]
theorem lapCount_eq_zero_of_lt (T : X → X) {f : X → ℝ} {x : X} {u : ℝ} (h : u < f x) :
    lapCount T f x u = 0 := by
  classical
  have hex : ∃ m : ℕ, u < birkhoffSum T f (m + 1) x :=
    ⟨0, by rwa [zero_add, birkhoffSum_one_apply]⟩
  rw [lapCount_eq_find_of_exists hex, Nat.find_eq_zero]
  rwa [zero_add, birkhoffSum_one_apply]

private lemma lt_birkhoffSum_lapCount_succ_of_exists {T : X → X} {f : X → ℝ} {x : X} {u : ℝ}
    (h : ∃ m : ℕ, u < birkhoffSum T f (m + 1) x) :
    u < birkhoffSum T f (lapCount T f x u + 1) x := by
  classical
  rw [lapCount_eq_find_of_exists h]
  exact Nat.find_spec h

private lemma birkhoffSum_lapCount_le_of_exists {T : X → X} {f : X → ℝ} {x : X} {u : ℝ}
    (hu : 0 ≤ u) (h : ∃ m : ℕ, u < birkhoffSum T f (m + 1) x) :
    birkhoffSum T f (lapCount T f x u) x ≤ u := by
  classical
  rw [lapCount_eq_find_of_exists h]
  rcases Nat.eq_zero_or_pos (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) with h0 | hpos
  · rw [h0, birkhoffSum_zero_apply]
    exact hu
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hk_lt : k < @Nat.find _ (fun _ ↦ Classical.propDecidable _) h := by omega
    have h_min := Nat.find_min h hk_lt
    rw [hk]
    exact not_lt.mp h_min

/-- Upper-bound characterization of `Dynamics.lapCount`: if `f y ≥ ε > 0` for all `y : X`, then
`lapCount T f x u ≤ m ↔ u < birkhoffSum T f (m + 1) x`. -/
theorem lapCount_le_iff_of_pos (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (x : X) (u : ℝ) (m : ℕ) :
    lapCount T f x u ≤ m ↔ u < birkhoffSum T f (m + 1) x := by
  have hex := exists_lt_birkhoffSum_succ T hε hf x u
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf y)
  constructor
  · intro hle
    exact (lt_birkhoffSum_lapCount_succ_of_exists hex).trans_le
      (monotone_birkhoffSum_of_nonneg T hf₀ x (Nat.add_le_add_right hle 1))
  · intro hlt
    by_cases hu : 0 ≤ u
    · exact le_of_not_gt fun hgt ↦ not_le.mpr hlt <|
        (monotone_birkhoffSum_of_nonneg T hf₀ x (Nat.succ_le_of_lt hgt)).trans
          (birkhoffSum_lapCount_le_of_exists hu hex)
    · rw [lapCount_eq_zero_of_lt T ((lt_of_not_ge hu).trans_le (hf₀ x))]
      exact Nat.zero_le m

private lemma lapCount_eq_of_birkhoffSum_bounds (T : X → X) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y)
    {x : X} {u : ℝ} {m : ℕ}
    (h_le : birkhoffSum T f m x ≤ u) (h_lt : u < birkhoffSum T f (m + 1) x) :
    lapCount T f x u = m := by
  have hex : ∃ k : ℕ, u < birkhoffSum T f (k + 1) x := ⟨m, h_lt⟩
  have hu : 0 ≤ u := (Finset.sum_nonneg fun k _ ↦ hf (T^[k] x)).trans h_le
  have h₁ := birkhoffSum_lapCount_le_of_exists hu hex
  have h₂ := lt_birkhoffSum_lapCount_succ_of_exists hex
  rcases lt_trichotomy (lapCount T f x u) m with hlt | rfl | hgt
  · linarith [monotone_birkhoffSum_of_nonneg T hf x (Nat.succ_le_of_lt hlt)]
  · rfl
  · linarith [monotone_birkhoffSum_of_nonneg T hf x (Nat.succ_le_of_lt hgt)]

/-- Two-sided Birkhoff-sum bracket characterization of `Dynamics.lapCount`: when `f y ≥ ε > 0` for
all `y : X` and `0 ≤ u`,
`lapCount T f x u = m ↔ birkhoffSum T f m x ≤ u ∧ u < birkhoffSum T f (m + 1) x`. -/
theorem lapCount_eq_iff_birkhoffSum_bounds (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (x : X) {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    lapCount T f x u = m ↔ birkhoffSum T f m x ≤ u ∧ u < birkhoffSum T f (m + 1) x := by
  have hex := exists_lt_birkhoffSum_succ T hε hf x u
  refine ⟨?_, fun ⟨h1, h2⟩ ↦
    lapCount_eq_of_birkhoffSum_bounds T (fun y ↦ hε.le.trans (hf y)) h1 h2⟩
  rintro rfl
  exact ⟨birkhoffSum_lapCount_le_of_exists hu hex, lt_birkhoffSum_lapCount_succ_of_exists hex⟩

/-- When `f y ≥ ε > 0` for all `y : X` and `0 ≤ u`, `lapCount T f x u = 0 ↔ u < f x`. -/
theorem lapCount_eq_zero_iff_of_nonneg (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (x : X) {u : ℝ} (hu : 0 ≤ u) :
    lapCount T f x u = 0 ↔ u < f x := by
  rw [lapCount_eq_iff_birkhoffSum_bounds T hε hf x hu 0, birkhoffSum_zero_apply,
    birkhoffSum_one_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩

/-- When `f y ≥ ε > 0` for all `y : X` and `0 ≤ u`,
`lapCount T f x u = 1 ↔ f x ≤ u ∧ u < f x + f (T x)`. -/
theorem lapCount_eq_one_iff_of_nonneg (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (x : X) {u : ℝ} (hu : 0 ≤ u) :
    lapCount T f x u = 1 ↔ f x ≤ u ∧ u < f x + f (T x) := by
  rw [lapCount_eq_iff_birkhoffSum_bounds T hε hf x hu 1, birkhoffSum_one_apply,
    birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one]

/-- The special semiflow `Φ_f^t : X × ℝ → X × ℝ` under roof `f : X → ℝ` and base map `T : X → X`,
sending `p = (x, s)` to `(T^[m] x, s + t - birkhoffSum T f m x)` where
`m = lapCount T f x (s + t)`. -/
noncomputable def specialSemiflow (T : X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) : X × ℝ :=
  let m := lapCount T f p.1 (p.2 + t)
  (T^[m] p.1, p.2 + t - birkhoffSum T f m p.1)

/-- Definitional characterization of `Dynamics.specialSemiflow`. -/
theorem specialSemiflow_def (T : X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) :
    specialSemiflow T f t p =
      (T^[lapCount T f p.1 (p.2 + t)] p.1,
        p.2 + t - birkhoffSum T f (lapCount T f p.1 (p.2 + t)) p.1) :=
  rfl

/-- First coordinate of `Dynamics.specialSemiflow`. -/
@[simp, grind =]
theorem specialSemiflow_fst (T : X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) :
    (specialSemiflow T f t p).1 = T^[lapCount T f p.1 (p.2 + t)] p.1 :=
  rfl

/-- Second coordinate of `Dynamics.specialSemiflow`. -/
@[simp, grind =]
theorem specialSemiflow_snd (T : X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) :
    (specialSemiflow T f t p).2 =
      p.2 + t - birkhoffSum T f (lapCount T f p.1 (p.2 + t)) p.1 :=
  rfl

/-- Explicit evaluation of `Dynamics.specialSemiflow` when `f ≥ 0` and `s + t` lies in the `m`-th
Birkhoff-sum bracket `[S_m f(x), S_{m+1} f(x))`. -/
theorem specialSemiflow_eq_of_birkhoffSum_bounds (T : X → X) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y)
    {x : X} {s t : ℝ} {m : ℕ}
    (h_le : birkhoffSum T f m x ≤ s + t) (h_lt : s + t < birkhoffSum T f (m + 1) x) :
    specialSemiflow T f t (x, s) = (T^[m] x, s + t - birkhoffSum T f m x) := by
  have hm : lapCount T f x (s + t) = m := lapCount_eq_of_birkhoffSum_bounds T hf h_le h_lt
  ext <;> simp [hm]

/-- At `t = 0`, `specialSemiflow T f 0 p = p` for every `p ∈ specialPhaseSpace f`. -/
theorem specialSemiflow_zero_of_mem (T : X → X) {f : X → ℝ} {p : X × ℝ}
    (hp : p ∈ specialPhaseSpace f) :
    specialSemiflow T f 0 p = p := by
  have hm : lapCount T f p.1 p.2 = 0 := lapCount_eq_zero_of_lt T hp.2
  ext <;> simp [hm]

/-- Forward invariance of `Dynamics.specialPhaseSpace` under `Dynamics.specialSemiflow` for
`0 ≤ t` when `f y ≥ ε > 0` for all `y : X`. -/
theorem specialSemiflow_mem_specialPhaseSpace (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) {p : X × ℝ} (hp : p ∈ specialPhaseSpace f) :
    specialSemiflow T f t p ∈ specialPhaseSpace f := by
  have hex := exists_lt_birkhoffSum_succ T hε hf p.1 (p.2 + t)
  have hu : 0 ≤ p.2 + t := add_nonneg hp.1 ht
  have h_le := birkhoffSum_lapCount_le_of_exists hu hex
  have h_lt := lt_birkhoffSum_lapCount_succ_of_exists hex
  rw [birkhoffSum_succ_apply] at h_lt
  exact ⟨by simp only [specialSemiflow_snd]; linarith,
    by simp only [specialSemiflow_fst, specialSemiflow_snd]; linarith⟩

/-- The subtype restriction `Φ_{f, Λ}^t : SpecialPhaseSubtype f → SpecialPhaseSubtype f` of
`Dynamics.specialSemiflow` for `0 ≤ t` when `f y ≥ ε > 0` for all `y : X`. -/
noncomputable def specialSemiflowRestrict (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) (p : SpecialPhaseSubtype f) :
    SpecialPhaseSubtype f :=
  ⟨specialSemiflow T f t p.val, specialSemiflow_mem_specialPhaseSpace T hε hf ht p.property⟩

/-- Definitional unfolding of `Dynamics.specialSemiflowRestrict`. -/
theorem specialSemiflowRestrict_def (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) (p : SpecialPhaseSubtype f) :
    specialSemiflowRestrict T hε hf ht p =
      ⟨specialSemiflow T f t p.val, specialSemiflow_mem_specialPhaseSpace T hε hf ht p.property⟩ :=
  rfl

/-- Coercion to `X × ℝ` of `Dynamics.specialSemiflowRestrict`. -/
@[simp, grind =]
theorem coe_specialSemiflowRestrict (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) (p : SpecialPhaseSubtype f) :
    (specialSemiflowRestrict T hε hf ht p : X × ℝ) = specialSemiflow T f t p.val :=
  rfl

/-- At `t = 0`, `Dynamics.specialSemiflowRestrict` acts as the identity on
`SpecialPhaseSubtype f`. -/
@[simp, grind =]
theorem specialSemiflowRestrict_zero (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (p : SpecialPhaseSubtype f) :
    specialSemiflowRestrict T hε hf le_rfl p = p :=
  Subtype.ext (specialSemiflow_zero_of_mem T p.property)

private lemma lapCount_add_of_mem (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {p : X × ℝ}
    (hp : p ∈ specialPhaseSpace f) :
    lapCount T f p.1 (p.2 + (t₁ + t₂)) = lapCount T f p.1 (p.2 + t₁) +
      lapCount T f (specialSemiflow T f t₁ p).1 ((specialSemiflow T f t₁ p).2 + t₂) := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf y)
  set m₁ := lapCount T f p.1 (p.2 + t₁)
  set q := specialSemiflow T f t₁ p
  set m₂ := lapCount T f q.1 (q.2 + t₂)
  have hq : q ∈ specialPhaseSpace f := specialSemiflow_mem_specialPhaseSpace T hε hf ht₁ hp
  have hex₂ := exists_lt_birkhoffSum_succ T hε hf q.1 (q.2 + t₂)
  have h_le₂ : birkhoffSum T f m₂ q.1 ≤ q.2 + t₂ :=
    birkhoffSum_lapCount_le_of_exists (add_nonneg hq.1 ht₂) hex₂
  have h_lt₂ : q.2 + t₂ < birkhoffSum T f (m₂ + 1) q.1 :=
    lt_birkhoffSum_lapCount_succ_of_exists hex₂
  have hq_fst : q.1 = T^[m₁] p.1 := rfl
  have hq_snd : q.2 = p.2 + t₁ - birkhoffSum T f m₁ p.1 := rfl
  refine lapCount_eq_of_birkhoffSum_bounds T hf₀ ?_ ?_
  · rw [birkhoffSum_add_right_apply, ← hq_fst]
    linarith [h_le₂, hq_snd]
  · rw [Nat.add_assoc, birkhoffSum_add_right_apply, ← hq_fst]
    linarith [h_lt₂, hq_snd]

/-- Exact additive semiflow cocycle identity on `Dynamics.specialPhaseSpace`: when `f y ≥ ε > 0`
for all `y : X`, `0 ≤ t₁`, `0 ≤ t₂`, and `p ∈ specialPhaseSpace f`,
`specialSemiflow T f (t₁ + t₂) p = specialSemiflow T f t₂ (specialSemiflow T f t₁ p)`. -/
theorem specialSemiflow_add_of_mem (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {p : X × ℝ}
    (hp : p ∈ specialPhaseSpace f) :
    specialSemiflow T f (t₁ + t₂) p = specialSemiflow T f t₂ (specialSemiflow T f t₁ p) := by
  have hm := lapCount_add_of_mem T hε hf ht₁ ht₂ hp
  set m₁ := lapCount T f p.1 (p.2 + t₁)
  set m₂ := lapCount T f (specialSemiflow T f t₁ p).1 ((specialSemiflow T f t₁ p).2 + t₂)
  have h_snd : (specialSemiflow T f t₁ p).2 = p.2 + t₁ - birkhoffSum T f m₁ p.1 := rfl
  refine Prod.ext ?_ ?_
  · rw [specialSemiflow_fst, specialSemiflow_fst, hm, add_comm m₁ m₂,
      Function.iterate_add_apply, ← specialSemiflow_fst]
  · rw [specialSemiflow_snd, specialSemiflow_snd T f t₂, hm, birkhoffSum_add_right_apply,
      ← specialSemiflow_fst]
    linarith [h_snd]

/-- Semigroup cocycle identity for `Dynamics.specialSemiflowRestrict` on
`Dynamics.SpecialPhaseSubtype`. -/
theorem specialSemiflowRestrict_add (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (p : SpecialPhaseSubtype f) :
    specialSemiflowRestrict T hε hf (add_nonneg ht₁ ht₂) p =
      specialSemiflowRestrict T hε hf ht₂ (specialSemiflowRestrict T hε hf ht₁ p) :=
  Subtype.ext (specialSemiflow_add_of_mem T hε hf ht₁ ht₂ p.property)

/-- Base return identity at Birkhoff-sum times: when `0 < f y` for all `y : X`, flowing from
`(x, 0)` for time `birkhoffSum T f n x` lands at `(T^[n] x, 0)`. -/
@[simp, grind =]
theorem specialSemiflow_birkhoffSum (T : X → X) {f : X → ℝ} (hf : ∀ y, 0 < f y) (n : ℕ)
    (x : X) :
    specialSemiflow T f (birkhoffSum T f n x) (x, 0) = (T^[n] x, 0) := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ (hf y).le
  have h_le : birkhoffSum T f n x ≤ 0 + birkhoffSum T f n x := by rw [zero_add]
  have h_lt : 0 + birkhoffSum T f n x < birkhoffSum T f (n + 1) x := by
    rw [zero_add, birkhoffSum_succ_apply]
    linarith [hf (T^[n] x)]
  rw [specialSemiflow_eq_of_birkhoffSum_bounds T hf₀ h_le h_lt, zero_add, sub_self]

/-- Iterating `specialSemiflow T f δ` `k` times from `p ∈ specialPhaseSpace f` equals
`specialSemiflow T f (k * δ) p` for `0 ≤ δ`. -/
theorem specialSemiflow_iterate_mul (T : X → X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) {p : X × ℝ} (hp : p ∈ specialPhaseSpace f) {δ : ℝ} (hδ : 0 ≤ δ)
    (k : ℕ) :
    (specialSemiflow T f δ)^[k] p = specialSemiflow T f ((k : ℝ) * δ) p := by
  induction k with
  | zero => simp [specialSemiflow_zero_of_mem T hp]
  | succ k ih =>
    have h_nonneg : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ
    rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one, right_distrib, one_mul,
      specialSemiflow_add_of_mem T hε hf h_nonneg hδ hp]

end SpecialSemiflow

section SpecialSemiflowMeasurable

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_birkhoffSum {T : X → X} (hT : Measurable T) {f : X → ℝ}
    (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum T f n) := by
  induction n with
  | zero =>
    rw [birkhoffSum_zero]
    exact measurable_const
  | succ n ih =>
    rw [birkhoffSum_succ]
    exact ih.add (hf.comp (hT.iterate n))

/-- Joint Borel measurability of `(x, u) ↦ lapCount T f x u` on `X × ℝ` when `T` and `f` are
measurable and `f y ≥ ε > 0` for all `y : X`. -/
theorem measurable_lapCount {T : X → X} (hT : Measurable T) {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) :
    Measurable (fun p : X × ℝ ↦ lapCount T f p.1 p.2) := by
  refine measurable_to_countable' fun m ↦ ?_
  rcases m.eq_zero_or_pos with rfl | hm
  · have h_eq : (fun p : X × ℝ ↦ lapCount T f p.1 p.2) ⁻¹' {0} =
        {p : X × ℝ | p.2 < birkhoffSum T f 1 p.1} := by
      ext p
      simp [← Nat.le_zero, lapCount_le_iff_of_pos T hε hf_lo]
    rw [h_eq]
    exact measurableSet_lt measurable_snd ((measurable_birkhoffSum hT hf 1).comp measurable_fst)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h_eq : (fun p : X × ℝ ↦ lapCount T f p.1 p.2) ⁻¹' {k + 1} =
        {p : X × ℝ | p.2 < birkhoffSum T f (k + 2) p.1} \
          {p : X × ℝ | p.2 < birkhoffSum T f (k + 1) p.1} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq,
        ← lapCount_le_iff_of_pos T hε hf_lo]
      omega
    rw [h_eq]
    exact (measurableSet_lt measurable_snd
        ((measurable_birkhoffSum hT hf (k + 2)).comp measurable_fst)).diff
      (measurableSet_lt measurable_snd
        ((measurable_birkhoffSum hT hf (k + 1)).comp measurable_fst))

/-- Joint measurability of `(t, p) ↦ specialSemiflow T f t p` on `ℝ × (X × ℝ)` when `T` and `f`
are measurable and `f y ≥ ε > 0` for all `y : X`. -/
theorem measurable_specialSemiflow_uncurry {T : X → X} (hT : Measurable T) {f : X → ℝ}
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) :
    Measurable (fun q : ℝ × (X × ℝ) ↦ specialSemiflow T f q.1 q.2) := by
  let L : ℝ × (X × ℝ) → ℕ := fun q ↦ lapCount T f q.2.1 (q.2.2 + q.1)
  have hL : Measurable L :=
    (measurable_lapCount hT hf hε hf_lo).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).add measurable_fst))
  have h_fst : Measurable (fun q : ℝ × (X × ℝ) ↦ (specialSemiflow T f q.1 q.2).1) :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × (ℝ × (X × ℝ)) ↦ T^[p.1] p.2.2.1)
      fun m ↦ (hT.iterate m).comp (measurable_fst.comp measurable_snd)).comp
      (hL.prodMk measurable_id)
  have h_snd : Measurable (fun q : ℝ × (X × ℝ) ↦ (specialSemiflow T f q.1 q.2).2) := by
    have h_birk : Measurable (fun q : ℝ × (X × ℝ) ↦ birkhoffSum T f (L q) q.2.1) :=
      (measurable_from_prod_countable_right
        (f := fun p : ℕ × (ℝ × (X × ℝ)) ↦ birkhoffSum T f p.1 p.2.2.1)
        fun m ↦ (measurable_birkhoffSum hT hf m).comp (measurable_fst.comp measurable_snd)).comp
        (hL.prodMk measurable_id)
    exact ((measurable_snd.comp measurable_snd).add measurable_fst).sub h_birk
  exact h_fst.prodMk h_snd

/-- Measurability of the time-`t` map `specialSemiflow T f t : X × ℝ → X × ℝ` when `T` and `f` are
measurable and `f y ≥ ε > 0` for all `y : X`. -/
theorem measurable_specialSemiflow {T : X → X} (hT : Measurable T) {f : X → ℝ}
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) (t : ℝ) :
    Measurable (specialSemiflow T f t) :=
  (measurable_specialSemiflow_uncurry hT hf hε hf_lo).comp (measurable_const.prodMk measurable_id)

/-- Measurability of the subtype restriction `Dynamics.specialSemiflowRestrict` on
`Dynamics.SpecialPhaseSubtype` for `0 ≤ t`. -/
theorem measurable_specialSemiflowRestrict {T : X → X} (hT : Measurable T) {f : X → ℝ}
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (specialSemiflowRestrict T hε hf_lo ht) :=
  ((measurable_specialSemiflow hT hf hε hf_lo t).comp measurable_subtypeVal).subtype_mk

end SpecialSemiflowMeasurable

end Dynamics
