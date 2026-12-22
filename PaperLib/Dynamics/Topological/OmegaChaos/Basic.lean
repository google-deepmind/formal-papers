module

public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.Bases

/-!
# Discrete Omega-Limit Characterizations and Omega-Chaos

This module develops sequential and topological characterizations of discrete $\omega$-limit sets
(`Dynamics.discreteOmegaLimit`) together with the foundational theory of $\omega$-scrambled sets,
$\omega$-chaos, and dense $\omega$-chaos in the sense of S.-H. Li:

1. **Discrete $\omega$-limit set API**: cofinal neighborhood characterization
   (`PaperLib.Dynamics.mem_discreteOmegaLimit_iff_frequently`), extraction and sufficiency of
   divergent-index convergent subsequences (`PaperLib.Dynamics.mem_discreteOmegaLimit_of_tendsto`,
   `PaperLib.Dynamics.mem_discreteOmegaLimit_iff_exists_strictMono` on first-countable spaces),
   forward invariance under continuous maps (`PaperLib.Dynamics.mapsTo_discreteOmegaLimit`,
   `PaperLib.Dynamics.iterate_mem_discreteOmegaLimit`), shift invariance
   (`PaperLib.Dynamics.discreteOmegaLimit_iterate`), explicit formulas for the identity and
   constant maps (`PaperLib.Dynamics.discreteOmegaLimit_id`,
   `PaperLib.Dynamics.discreteOmegaLimit_const`), containment in the forward orbit closure
   (`PaperLib.Dynamics.discreteOmegaLimit_subset_forwardOrbitClosure`), nonemptiness on compact
   spaces (`PaperLib.Dynamics.nonempty_discreteOmegaLimit_of_compact`), and equivalence with
   pointwise recurrence (`PaperLib.Dynamics.isRecurrentPt_iff_mem_discreteOmegaLimit`).
2. **$\omega$-scrambled sets and $\omega$-chaos**: `PaperLib.Dynamics.IsOmegaScrambled`,
   `PaperLib.Dynamics.ExhibitsOmegaChaos`, and `PaperLib.Dynamics.ExhibitsDenseOmegaChaos`, with
   `_def`/`_iff` characterizations, subset monotonicity (`PaperLib.Dynamics.IsOmegaScrambled.mono`),
   and the deduction of $\omega$-chaos from dense $\omega$-chaos on nonempty spaces
   (`PaperLib.Dynamics.ExhibitsDenseOmegaChaos.exhibitsOmegaChaos`).
3. **Topological conjugacy invariance**: full equivalence transfer across
   `Homeomorph.IsTopologicalConjugacy` and `Dynamics.IsTopologicallyConjugate`.
4. **Negative witnesses**: non-chaos of the identity map
   (`PaperLib.Dynamics.not_isOmegaScrambled_id`, `PaperLib.Dynamics.not_exhibitsOmegaChaos_id`,
   `PaperLib.Dynamics.not_exhibitsDenseOmegaChaos_id`) and constant maps
   (`PaperLib.Dynamics.not_isOmegaScrambled_const`,
   `PaperLib.Dynamics.not_exhibitsOmegaChaos_const`,
   `PaperLib.Dynamics.not_exhibitsDenseOmegaChaos_const`).

## Main definitions

- `PaperLib.Dynamics.IsOmegaScrambled`, `PaperLib.Dynamics.ExhibitsOmegaChaos`,
  `PaperLib.Dynamics.ExhibitsDenseOmegaChaos`: $\omega$-scrambled subsets, $\omega$-chaos, and
  dense $\omega$-chaos on general topological spaces.

## Main results

- `PaperLib.Dynamics.mem_discreteOmegaLimit_iff_frequently`,
  `PaperLib.Dynamics.mem_discreteOmegaLimit_of_tendsto`,
  `PaperLib.Dynamics.mem_discreteOmegaLimit_iff_exists_strictMono`,
  `PaperLib.Dynamics.mapsTo_discreteOmegaLimit`,
  `PaperLib.Dynamics.iterate_mem_discreteOmegaLimit`,
  `PaperLib.Dynamics.discreteOmegaLimit_iterate`,
  `PaperLib.Dynamics.discreteOmegaLimit_id`,
  `PaperLib.Dynamics.discreteOmegaLimit_const`,
  `PaperLib.Dynamics.discreteOmegaLimit_subset_forwardOrbitClosure`,
  `PaperLib.Dynamics.nonempty_discreteOmegaLimit_of_compact`,
  `PaperLib.Dynamics.isRecurrentPt_iff_mem_discreteOmegaLimit`: discrete $\omega$-limit
  characterizations, forward invariance, orbit-closure bound, and compactness nonemptiness.
- `PaperLib.Dynamics.IsOmegaScrambled.mono`,
  `PaperLib.Dynamics.ExhibitsDenseOmegaChaos.exhibitsOmegaChaos`: subset monotonicity and global
  $\omega$-chaos from dense $\omega$-chaos.
- `PaperLib.Homeomorph.IsTopologicalConjugacy.isOmegaScrambled_iff`,
  `PaperLib.Homeomorph.IsTopologicalConjugacy.exhibitsOmegaChaos_iff`,
  `PaperLib.Homeomorph.IsTopologicalConjugacy.exhibitsDenseOmegaChaos_iff`,
  `PaperLib.Dynamics.IsTopologicallyConjugate.exhibitsOmegaChaos_iff`,
  `PaperLib.Dynamics.IsTopologicallyConjugate.exhibitsDenseOmegaChaos_iff`: invariance under
  topological conjugacy.
- `PaperLib.Dynamics.not_isOmegaScrambled_id`,
  `PaperLib.Dynamics.not_exhibitsOmegaChaos_id`,
  `PaperLib.Dynamics.not_exhibitsDenseOmegaChaos_id`,
  `PaperLib.Dynamics.not_isOmegaScrambled_const`,
  `PaperLib.Dynamics.not_exhibitsOmegaChaos_const`,
  `PaperLib.Dynamics.not_exhibitsDenseOmegaChaos_const`: negative witnesses for the identity map
  and constant maps.

## References

* S.-H. Li, *$\omega$-chaos and topological entropy*, Trans. Amer. Math. Soc. **339** (1993),
  243–249, DOI: `10.1090/S0002-9947-1993-1108612-8`.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics, Springer, 1982,
  ISBN `978-0-387-95152-2`, DOI: `10.1007/978-1-4612-5775-2`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, ISBN `978-1-108-89972-7`, DOI: `10.1017/9781108899727`.
* Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, Brian Raines, *Specification and
  $\omega$-chaos in non-compact systems*, arXiv:2305.16168 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function Set
open scoped Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Discrete ω-limit set characterizations and invariance -/

section DiscreteOmegaLimit

variable {X : Type*} [TopologicalSpace X]

/-- A point `y` belongs to the discrete `ω`-limit set `discreteOmegaLimit f x` if and only if
every neighborhood `U ∈ 𝓝 y` is visited by `f^[n] x` for arbitrarily large `n ≥ N`. -/
theorem mem_discreteOmegaLimit_iff_frequently {f : X → X} {x y : X} :
    y ∈ discreteOmegaLimit f x ↔ ∀ U ∈ 𝓝 y, ∀ N : ℕ, ∃ n ≥ N, f^[n] x ∈ U := by
  simp_rw [mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop]

/-- If `k : ℕ → ℕ` diverges to `Filter.atTop` and `f^[k n] x` converges to `y`, then `y` belongs
to `discreteOmegaLimit f x`. -/
theorem mem_discreteOmegaLimit_of_tendsto {f : X → X} {x y : X} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hlim : Tendsto (fun n ↦ f^[k n] x) atTop (𝓝 y)) :
    y ∈ discreteOmegaLimit f x :=
  mem_discreteOmegaLimit_iff_mapClusterPt.mpr (hlim.mapClusterPt.of_comp hk)

/-- In a first-countable topological space, `y ∈ discreteOmegaLimit f x` if and only if there
exists a strictly increasing sequence `φ : ℕ → ℕ` such that `f^[φ n] x` converges to `y`. -/
theorem mem_discreteOmegaLimit_iff_exists_strictMono [FirstCountableTopology X]
    {f : X → X} {x y : X} :
    y ∈ discreteOmegaLimit f x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ f^[φ n] x) atTop (𝓝 y) := by
  refine ⟨fun hy ↦ (mem_discreteOmegaLimit_iff_mapClusterPt.mp hy).tendsto_subseq, ?_⟩
  rintro ⟨φ, hφ, hlim⟩
  exact mem_discreteOmegaLimit_of_tendsto hφ.tendsto_atTop hlim

/-- Under a continuous self-map `f : X → X`, `discreteOmegaLimit f x` is forward invariant under
`f`. -/
theorem mapsTo_discreteOmegaLimit {f : X → X} (hf : Continuous f) (x : X) :
    Set.MapsTo f (discreteOmegaLimit f x) (discreteOmegaLimit f x) := by
  intro y hy
  rw [mem_discreteOmegaLimit_iff_frequently] at hy ⊢
  intro U hU N
  rcases hy (f ⁻¹' U) (hf.continuousAt hU) N with ⟨n, hnN, hfn⟩
  exact ⟨n + 1, Nat.le_succ_of_le hnN, by rw [Function.iterate_succ_apply']; exact hfn⟩

/-- Under a continuous self-map `f : X → X`, every forward iterate `f^[k] y` of a point
`y ∈ discreteOmegaLimit f x` remains in `discreteOmegaLimit f x`. -/
theorem iterate_mem_discreteOmegaLimit {f : X → X} (hf : Continuous f) {x y : X}
    (hy : y ∈ discreteOmegaLimit f x) (k : ℕ) :
    f^[k] y ∈ discreteOmegaLimit f x :=
  (mapsTo_discreteOmegaLimit hf x).iterate k hy

/-- Advancing the seed along its own orbit does not change the discrete `ω`-limit set:
`discreteOmegaLimit f (f^[k] x) = discreteOmegaLimit f x`. -/
@[simp]
theorem discreteOmegaLimit_iterate (f : X → X) (x : X) (k : ℕ) :
    discreteOmegaLimit f (f^[k] x) = discreteOmegaLimit f x := by
  ext y
  rw [mem_discreteOmegaLimit_iff_frequently, mem_discreteOmegaLimit_iff_frequently]
  refine ⟨fun h U hU N ↦ ?_, fun h U hU N ↦ ?_⟩
  · rcases h U hU N with ⟨n, hnN, hfn⟩
    exact ⟨n + k, le_trans hnN (Nat.le_add_right n k),
      by simpa only [← Function.iterate_add_apply] using hfn⟩
  · rcases h U hU (N + k) with ⟨m, hm, hfm⟩
    refine ⟨m - k, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_trans (Nat.le_add_left k N) hm)]
    exact hfm

/-- The discrete `ω`-limit set of any point `x` under the identity map is `closure {x}`. -/
theorem discreteOmegaLimit_id (x : X) :
    discreteOmegaLimit (id : X → X) x = closure {x} := by
  ext y
  rw [mem_discreteOmegaLimit_iff_frequently, mem_closure_iff_nhds]
  refine ⟨fun h U hU ↦ ?_, fun h U hU N ↦ ?_⟩
  · rcases h U hU 0 with ⟨n, _, hn⟩
    rw [Function.iterate_id, id_eq] at hn
    exact ⟨x, hn, Set.mem_singleton x⟩
  · rcases h U hU with ⟨z, hzU, rfl⟩
    exact ⟨N, le_rfl, by rw [Function.iterate_id, id_eq]; exact hzU⟩

/-- The discrete `ω`-limit set of any point `x` under a constant map `fun _ ↦ c` is
`closure {c}`. -/
theorem discreteOmegaLimit_const (c x : X) :
    discreteOmegaLimit (fun _ : X ↦ c) x = closure {c} := by
  ext y
  rw [mem_discreteOmegaLimit_iff_frequently, mem_closure_iff_nhds]
  refine ⟨fun h U hU ↦ ?_, fun h U hU N ↦ ?_⟩
  · rcases h U hU 1 with ⟨n, hn, hmem⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨c, ?_, Set.mem_singleton c⟩
    simpa only [Function.iterate_succ_apply'] using hmem
  · rcases h U hU with ⟨z, hzU, rfl⟩
    exact ⟨N + 1, Nat.le_succ N, by simpa only [Function.iterate_succ_apply'] using hzU⟩

/-- The discrete `ω`-limit set of `x` under `f` is contained in the forward orbit closure
`Dynamics.forwardOrbitClosure f x`. -/
theorem discreteOmegaLimit_subset_forwardOrbitClosure (f : X → X) (x : X) :
    discreteOmegaLimit f x ⊆ forwardOrbitClosure f x := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  refine (Set.iInter_subset _ 0).trans (closure_minimal ?_ (isClosed_forwardOrbitClosure f x))
  rintro _ ⟨i, -, rfl⟩
  exact iterate_mem_forwardOrbitClosure f x i

/-- On any compact topological space, the discrete `ω`-limit set `discreteOmegaLimit f x` is
nonempty for every `f : X → X` and `x : X`. -/
theorem nonempty_discreteOmegaLimit_of_compact [CompactSpace X] (f : X → X) (x : X) :
    (discreteOmegaLimit f x).Nonempty := by
  rw [discreteOmegaLimit_def]
  exact nonempty_omegaLimit atTop (fun n z ↦ f^[n] z) {x} (Set.singleton_nonempty x)

/-- Pointwise recurrence `Dynamics.IsRecurrentPt f x` is equivalent to
`x ∈ discreteOmegaLimit f x`. -/
theorem isRecurrentPt_iff_mem_discreteOmegaLimit {f : X → X} {x : X} :
    IsRecurrentPt f x ↔ x ∈ discreteOmegaLimit f x := by
  rw [isRecurrentPt_iff, discreteOmegaLimit_def]

end DiscreteOmegaLimit

/-! ### Omega-scrambled sets, omega-chaos, and dense omega-chaos -/

section OmegaChaosDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A ⊆ X` is `ω`-scrambled for `f : X → X` if for all distinct `x, y ∈ A`,
`discreteOmegaLimit f x ∩ discreteOmegaLimit f y` is nonempty,
`discreteOmegaLimit f x \ discreteOmegaLimit f y` is uncountable, and `discreteOmegaLimit f x`
contains at least one non-periodic point of `f`. -/
def IsOmegaScrambled (f : X → X) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    (discreteOmegaLimit f x ∩ discreteOmegaLimit f y).Nonempty ∧
      ¬ (discreteOmegaLimit f x \ discreteOmegaLimit f y).Countable ∧
      ∃ z ∈ discreteOmegaLimit f x, z ∉ Function.periodicPts f

/-- Definitional unfolding of `PaperLib.Dynamics.IsOmegaScrambled`. -/
lemma isOmegaScrambled_def (f : X → X) (A : Set X) :
    IsOmegaScrambled f A =
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (discreteOmegaLimit f x ∩ discreteOmegaLimit f y).Nonempty ∧
          ¬ (discreteOmegaLimit f x \ discreteOmegaLimit f y).Countable ∧
          ∃ z ∈ discreteOmegaLimit f x, z ∉ Function.periodicPts f) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsOmegaScrambled`. -/
@[grind =]
lemma isOmegaScrambled_iff {f : X → X} {A : Set X} :
    IsOmegaScrambled f A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (discreteOmegaLimit f x ∩ discreteOmegaLimit f y).Nonempty ∧
          ¬ (discreteOmegaLimit f x \ discreteOmegaLimit f y).Countable ∧
          ∃ z ∈ discreteOmegaLimit f x, z ∉ Function.periodicPts f := by
  rfl

/-- Distinct elements of an `ω`-scrambled set have intersecting `ω`-limit sets. -/
theorem IsOmegaScrambled.inter_nonempty {f : X → X} {A : Set X} (hA : IsOmegaScrambled f A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    (discreteOmegaLimit f x ∩ discreteOmegaLimit f y).Nonempty :=
  (hA x hx y hy hxy).1

/-- For distinct elements `x, y` of an `ω`-scrambled set, the relative complement
`discreteOmegaLimit f x \ discreteOmegaLimit f y` is uncountable. -/
theorem IsOmegaScrambled.not_countable_sdiff {f : X → X} {A : Set X} (hA : IsOmegaScrambled f A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ¬ (discreteOmegaLimit f x \ discreteOmegaLimit f y).Countable :=
  (hA x hx y hy hxy).2.1

/-- If `x` and `y` are distinct points of an `ω`-scrambled set, then `discreteOmegaLimit f x`
contains a non-periodic point of `f`. -/
theorem IsOmegaScrambled.exists_notMem_periodicPts {f : X → X} {A : Set X}
    (hA : IsOmegaScrambled f A) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ∃ z ∈ discreteOmegaLimit f x, z ∉ Function.periodicPts f :=
  (hA x hx y hy hxy).2.2

/-- Every subset of an `ω`-scrambled set is `ω`-scrambled. -/
theorem IsOmegaScrambled.mono {f : X → X} {A B : Set X}
    (hA : IsOmegaScrambled f A) (hBA : B ⊆ A) : IsOmegaScrambled f B :=
  fun x hx y hy hxy ↦ hA x (hBA hx) y (hBA hy) hxy

/-- Every subsingleton subset of `X` is vacuously `ω`-scrambled for `f : X → X`. -/
theorem IsOmegaScrambled.of_subsingleton (f : X → X) {A : Set X} (hA : A.Subsingleton) :
    IsOmegaScrambled f A :=
  fun _ hx _ hy hxy ↦ absurd (hA hx hy) hxy

/-- A self-map `f : X → X` exhibits `ω`-chaos if there exists an uncountable `ω`-scrambled subset
`A ⊆ X` for `f`. -/
def ExhibitsOmegaChaos (f : X → X) : Prop :=
  ∃ A : Set X, ¬ A.Countable ∧ IsOmegaScrambled f A

/-- Definitional unfolding of `PaperLib.Dynamics.ExhibitsOmegaChaos`. -/
lemma exhibitsOmegaChaos_def (f : X → X) :
    ExhibitsOmegaChaos f = (∃ A : Set X, ¬ A.Countable ∧ IsOmegaScrambled f A) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.ExhibitsOmegaChaos`. -/
@[grind =]
lemma exhibitsOmegaChaos_iff {f : X → X} :
    ExhibitsOmegaChaos f ↔ ∃ A : Set X, ¬ A.Countable ∧ IsOmegaScrambled f A := by
  rfl

/-- A self-map `f : X → X` exhibits dense `ω`-chaos if every nonempty open subset `U ⊆ X`
contains an uncountable `ω`-scrambled subset `A ⊆ U` for `f`. -/
def ExhibitsDenseOmegaChaos (f : X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ A ⊆ U, ¬ A.Countable ∧ IsOmegaScrambled f A

/-- Definitional unfolding of `PaperLib.Dynamics.ExhibitsDenseOmegaChaos`. -/
lemma exhibitsDenseOmegaChaos_def (f : X → X) :
    ExhibitsDenseOmegaChaos f =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ A ⊆ U, ¬ A.Countable ∧ IsOmegaScrambled f A) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.ExhibitsDenseOmegaChaos`. -/
@[grind =]
lemma exhibitsDenseOmegaChaos_iff {f : X → X} :
    ExhibitsDenseOmegaChaos f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ A ⊆ U, ¬ A.Countable ∧ IsOmegaScrambled f A := by
  rfl

/-- On a nonempty topological space, dense `ω`-chaos implies `ω`-chaos. -/
theorem ExhibitsDenseOmegaChaos.exhibitsOmegaChaos [Nonempty X] {f : X → X}
    (hf : ExhibitsDenseOmegaChaos f) : ExhibitsOmegaChaos f := by
  rcases hf Set.univ isOpen_univ Set.univ_nonempty with ⟨A, _, hA_uncount, hA_scram⟩
  exact ⟨A, hA_uncount, hA_scram⟩

end OmegaChaosDefs

end PaperLib.Dynamics

/-! ### Topological conjugacy invariance -/

section ConjugacyInvariance

namespace PaperLib.Homeomorph

open _root_.Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Topological conjugacies send `ω`-scrambled sets to `ω`-scrambled sets. -/
theorem IsTopologicalConjugacy.isOmegaScrambled {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) {A : Set X}
    (hA : PaperLib.Dynamics.IsOmegaScrambled f A) :
    PaperLib.Dynamics.IsOmegaScrambled g (h '' A) := by
  rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩ hxy
  have hxne : x ≠ y := fun heq ↦ hxy (congrArg h heq)
  rcases hA x hxA y hyA hxne with ⟨⟨w, hwx, hwy⟩, hdiff, z, hz_mem, hz_nper⟩
  refine ⟨⟨h w, ?_, ?_⟩, ?_, ⟨h z, ?_, ?_⟩⟩
  · rw [← hh.image_discreteOmegaLimit x]
    exact Set.mem_image_of_mem h hwx
  · rw [← hh.image_discreteOmegaLimit y]
    exact Set.mem_image_of_mem h hwy
  · rw [← hh.image_discreteOmegaLimit x, ← hh.image_discreteOmegaLimit y,
      ← Set.image_sdiff h.injective]
    exact fun hc ↦ hdiff (Set.countable_of_injective_of_countable_image h.injective.injOn hc)
  · rw [← hh.image_discreteOmegaLimit x]
    exact Set.mem_image_of_mem h hz_mem
  · exact fun hz_per ↦ hz_nper (hh.mem_periodicPts_iff.mpr hz_per)

/-- Characterization of `ω`-scrambled images under a topological conjugacy. -/
theorem IsTopologicalConjugacy.isOmegaScrambled_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) (A : Set X) :
    PaperLib.Dynamics.IsOmegaScrambled f A ↔
      PaperLib.Dynamics.IsOmegaScrambled g (h '' A) := by
  refine ⟨IsTopologicalConjugacy.isOmegaScrambled hh, fun himg ↦ ?_⟩
  simpa only [Set.image_image, _root_.Homeomorph.symm_apply_apply, Set.image_id'] using
    IsTopologicalConjugacy.isOmegaScrambled hh.symm himg

/-- Forward transfer of `PaperLib.Dynamics.ExhibitsOmegaChaos` along a topological conjugacy. -/
theorem IsTopologicalConjugacy.exhibitsOmegaChaos {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) (hf : PaperLib.Dynamics.ExhibitsOmegaChaos f) :
    PaperLib.Dynamics.ExhibitsOmegaChaos g := by
  rcases hf with ⟨A, hA_uncount, hA_scram⟩
  refine ⟨h '' A, fun hc ↦ hA_uncount ?_,
    IsTopologicalConjugacy.isOmegaScrambled hh hA_scram⟩
  exact Set.countable_of_injective_of_countable_image h.injective.injOn hc

/-- Two-way invariance of `PaperLib.Dynamics.ExhibitsOmegaChaos` under a topological conjugacy. -/
theorem IsTopologicalConjugacy.exhibitsOmegaChaos_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    PaperLib.Dynamics.ExhibitsOmegaChaos f ↔ PaperLib.Dynamics.ExhibitsOmegaChaos g :=
  ⟨IsTopologicalConjugacy.exhibitsOmegaChaos hh,
    IsTopologicalConjugacy.exhibitsOmegaChaos hh.symm⟩

/-- Forward transfer of `PaperLib.Dynamics.ExhibitsDenseOmegaChaos` along a topological
conjugacy. -/
theorem IsTopologicalConjugacy.exhibitsDenseOmegaChaos {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g)
    (hf : PaperLib.Dynamics.ExhibitsDenseOmegaChaos f) :
    PaperLib.Dynamics.ExhibitsDenseOmegaChaos g := by
  intro V hV_open hV_ne
  rcases hf (h ⁻¹' V) (hV_open.preimage h.continuous) (hV_ne.preimage h.surjective) with
    ⟨A, hA_sub, hA_uncount, hA_scram⟩
  refine ⟨h '' A, Set.image_subset_iff.mpr hA_sub, fun hc ↦ hA_uncount ?_,
    IsTopologicalConjugacy.isOmegaScrambled hh hA_scram⟩
  exact Set.countable_of_injective_of_countable_image h.injective.injOn hc

/-- Two-way invariance of `PaperLib.Dynamics.ExhibitsDenseOmegaChaos` under a topological
conjugacy. -/
theorem IsTopologicalConjugacy.exhibitsDenseOmegaChaos_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    PaperLib.Dynamics.ExhibitsDenseOmegaChaos f ↔
      PaperLib.Dynamics.ExhibitsDenseOmegaChaos g :=
  ⟨IsTopologicalConjugacy.exhibitsDenseOmegaChaos hh,
    IsTopologicalConjugacy.exhibitsDenseOmegaChaos hh.symm⟩

end PaperLib.Homeomorph

namespace PaperLib.Dynamics

open _root_.Dynamics

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two-way invariance of `PaperLib.Dynamics.ExhibitsOmegaChaos` across
`Dynamics.IsTopologicallyConjugate`. -/
theorem IsTopologicallyConjugate.exhibitsOmegaChaos_iff {f : X → X} {g : Y → Y}
    (hfg : IsTopologicallyConjugate f g) :
    ExhibitsOmegaChaos f ↔ ExhibitsOmegaChaos g := by
  rcases hfg with ⟨h, hh⟩
  exact PaperLib.Homeomorph.IsTopologicalConjugacy.exhibitsOmegaChaos_iff hh

/-- Two-way invariance of `PaperLib.Dynamics.ExhibitsDenseOmegaChaos` across
`Dynamics.IsTopologicallyConjugate`. -/
theorem IsTopologicallyConjugate.exhibitsDenseOmegaChaos_iff {f : X → X} {g : Y → Y}
    (hfg : IsTopologicallyConjugate f g) :
    ExhibitsDenseOmegaChaos f ↔ ExhibitsDenseOmegaChaos g := by
  rcases hfg with ⟨h, hh⟩
  exact PaperLib.Homeomorph.IsTopologicalConjugacy.exhibitsDenseOmegaChaos_iff hh

end PaperLib.Dynamics

end ConjugacyInvariance

/-! ### Negative witnesses -/

namespace PaperLib.Dynamics

open _root_.Dynamics

section Witnesses

/-- No nontrivial subset `A ⊆ X` is `ω`-scrambled for the identity map `id : X → X`. -/
theorem not_isOmegaScrambled_id {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : A.Nontrivial) : ¬ IsOmegaScrambled (id : X → X) A := by
  intro hscram
  rcases hA with ⟨x, hxA, y, hyA, hxy⟩
  rcases hscram.exists_notMem_periodicPts hxA hyA hxy with ⟨z, _, hz_nper⟩
  exact hz_nper ⟨1, Nat.zero_lt_one, Function.isFixedPt_id z⟩

/-- The identity map on any topological space does not exhibit `ω`-chaos, because every point is
periodic. -/
theorem not_exhibitsOmegaChaos_id {X : Type*} [TopologicalSpace X] :
    ¬ ExhibitsOmegaChaos (id : X → X) := by
  rintro ⟨A, hA_uncount, hA_scram⟩
  have hA_nontriv : A.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    exact hA_uncount hsub.countable
  exact not_isOmegaScrambled_id hA_nontriv hA_scram

/-- The identity map on any nonempty topological space does not exhibit dense `ω`-chaos. -/
theorem not_exhibitsDenseOmegaChaos_id {X : Type*} [TopologicalSpace X] [Nonempty X] :
    ¬ ExhibitsDenseOmegaChaos (id : X → X) :=
  fun h ↦ not_exhibitsOmegaChaos_id h.exhibitsOmegaChaos

/-- No nontrivial subset `A ⊆ X` is `ω`-scrambled for a constant self-map `fun _ ↦ c`. -/
theorem not_isOmegaScrambled_const {X : Type*} [TopologicalSpace X] (c : X) {A : Set X}
    (hA : A.Nontrivial) : ¬ IsOmegaScrambled (fun _ : X ↦ c) A := by
  intro hscram
  rcases hA with ⟨x, hxA, y, hyA, hxy⟩
  have hdiff := hscram.not_countable_sdiff hxA hyA hxy
  rw [discreteOmegaLimit_const, discreteOmegaLimit_const, sdiff_self] at hdiff
  exact hdiff Set.countable_empty

/-- Any constant self-map `fun _ : X ↦ c` does not exhibit `ω`-chaos. -/
theorem not_exhibitsOmegaChaos_const {X : Type*} [TopologicalSpace X] (c : X) :
    ¬ ExhibitsOmegaChaos (fun _ : X ↦ c) := by
  rintro ⟨A, hA_uncount, hA_scram⟩
  have hA_nontriv : A.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    exact hA_uncount hsub.countable
  exact not_isOmegaScrambled_const c hA_nontriv hA_scram

/-- Any constant self-map `fun _ : X ↦ c` on a nonempty topological space does not exhibit dense
`ω`-chaos. -/
theorem not_exhibitsDenseOmegaChaos_const {X : Type*} [TopologicalSpace X] [Nonempty X] (c : X) :
    ¬ ExhibitsDenseOmegaChaos (fun _ : X ↦ c) :=
  fun h ↦ not_exhibitsOmegaChaos_const c h.exhibitsOmegaChaos

end Witnesses

end PaperLib.Dynamics
