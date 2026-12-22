module

public import PaperLib.LinearAlgebra.QuantumInformation.LocalSubmodule

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Commutator-Bounded Local Submodules and Boundary Commutator Equations

This module introduces the commutator-bounded strictly `k`-local submodule
`commutatorBoundedSubmodule b H k` and proves the nearest-neighbor commutator growth bound, the
length-`(l + 1)` projection identity, the sitewise boundary cancellation characterization of
`opLen b ⁅X, H⁆ ≤ l`, and right/left endpoint truncation bounds on periodic `N`-site quantum spin
chains `ZMod N` under standard Lean axioms.

## Main declarations

- `QuantumInformation.commutatorBoundedSubmodule`,
  `QuantumInformation.mem_commutatorBoundedSubmodule_iff`: submodule of strictly `k`-local
  operators whose commutator with `H` has support length at most `k`.
- `QuantumInformation.commutator_mem_strictlyLocalAt_of_right_overlap`,
  `QuantumInformation.commutator_mem_strictlyLocalAt_of_left_overlap`: anchored strict-locality
  preservation under right and left single-site overlaps with nearest-neighbor terms.
- `QuantumInformation.opLen_commutator_le_succ`,
  `QuantumInformation.strictlyLocalProj_commutator_eq`,
  `QuantumInformation.opLen_commutator_le_iff_boundary`: nearest-neighbor commutator growth control
  and the sitewise boundary cancellation characterization of `opLen b ⁅X, H⁆ ≤ l`.
- `QuantumInformation.opLen_commutator_sub_localPartAt_right_le`,
  `QuantumInformation.opLen_commutator_sub_localPartAt_left_le`: endpoint truncation bounds for
  commutators of arc-supported operators with nearest-neighbor bond terms.

## References

* Shunsuke Sengoku, Haruki Watanabe, *Absence of nontrivial local conserved quantities in a
  class of $U(1)$-symmetric spin-1 chains*, arXiv:2608.17548 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace QuantumInformation

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma repr_sum_apply {ι σ τ R β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset β)
    (f : β → Matrix (ι → σ) (ι → σ) R) (α : ι → Option τ) :
    (piKroneckerBasis b).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis b).repr (f x) α := by
  rw [map_sum]
  exact map_sum (FunLike.evalLinearMap R ((ι → Option τ) →₀ R) α) _ _

private lemma sum_lie {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum {ι A : Type*} [Ring A] (x : A) (s : Finset ι) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

section BoundaryEquation

/-- Submodule of strictly `k`-local operators `X` whose commutator `⁅X, H⁆` has support length
at most `k` (no length-`k + 1` spreading). -/
noncomputable def commutatorBoundedSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R))
    (H : Matrix (ZMod N → σ) (ZMod N → σ) R) (k : ℕ) :
    Submodule R (Matrix (ZMod N → σ) (ZMod N → σ) R) where
  carrier := {X | X ∈ strictlyLocalSubmodule b k ∧ opLen b ⁅X, H⁆ ≤ k}
  zero_mem' := ⟨Submodule.zero_mem _, by rw [zero_lie, opLen_zero]; exact Nat.zero_le k⟩
  add_mem' {X Y} hX hY :=
    ⟨Submodule.add_mem _ hX.1 hY.1, by
      rw [add_lie]; exact (opLen_add_le b _ _).trans (max_le hX.2 hY.2)⟩
  smul_mem' c {X} hX :=
    ⟨Submodule.smul_mem _ c hX.1, by
      rw [smul_lie]; exact (opLen_smul_le b c _).trans hX.2⟩

@[simp]
theorem mem_commutatorBoundedSubmodule_iff {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R))
    (H : Matrix (ZMod N → σ) (ZMod N → σ) R) (k : ℕ)
    (X : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    X ∈ commutatorBoundedSubmodule b H k ↔
      X ∈ strictlyLocalSubmodule b k ∧ opLen b ⁅X, H⁆ ≤ k := Iff.rfl

private lemma commutator_basis_single_overlap {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {α β γ : ZMod N → Option τ} {j : ZMod N}
    (hdisj_off : ∀ z : ZMod N, z ≠ j → α z = none ∨ β z = none)
    (hnz : (piKroneckerBasis b).repr ⁅piKroneckerBasis b α, piKroneckerBasis b β⁆ γ ≠ 0) :
    γ j ≠ none ∧ ∀ z : ZMod N, z ≠ j →
      (α z = none → β z = none → γ z = none) ∧
      (β z = none → γ z = α z) ∧
      (α z = none → γ z = β z) := by
  classical
  let f : ZMod N → Matrix σ σ 𝕜 := fun z ↦ b (α z) * b (β z)
  have hcomm : ⁅piKroneckerBasis b α, piKroneckerBasis b β⁆ =
      Matrix.piKronecker (Function.update f j ⁅b (α j), b (β j)⁆) := by
    have hmul1 : piKroneckerBasis b α * piKroneckerBasis b β =
        Matrix.piKronecker (Function.update f j (b (α j) * b (β j))) := by
      rw [piKroneckerBasis_apply, piKroneckerBasis_apply, Matrix.piKronecker_mul]
      congr 1; funext z
      by_cases hzj : z = j
      · subst hzj; simp [f]
      · simp [f, hzj]
    have hmul2 : piKroneckerBasis b β * piKroneckerBasis b α =
        Matrix.piKronecker (Function.update f j (b (β j) * b (α j))) := by
      rw [piKroneckerBasis_apply, piKroneckerBasis_apply, Matrix.piKronecker_mul]
      congr 1; funext z
      by_cases hzj : z = j
      · subst hzj; simp
      · rcases hdisj_off z hzj with hαz | hβz
        · simp [f, hzj, hαz, hb_one]
        · simp [f, hzj, hβz, hb_one]
    have hneg : -Matrix.piKronecker (Function.update f j (b (β j) * b (α j))) =
        Matrix.piKronecker (Function.update f j (-(b (β j) * b (α j)))) := by
      simpa using (piKronecker_update_smul f j (-1 : 𝕜) (b (β j) * b (α j))).symm
    rw [Ring.lie_def, hmul1, hmul2, sub_eq_add_neg, hneg, ← piKronecker_update_add,
      ← sub_eq_add_neg, ← Ring.lie_def]
  rw [hcomm, piKroneckerBasis_repr_piKronecker] at hnz
  have hfac : ∀ z : ZMod N, b.repr (Function.update f j ⁅b (α j), b (β j)⁆ z) (γ z) ≠ 0 :=
    fun z hz0 ↦ hnz (Finset.prod_eq_zero (Finset.mem_univ z) hz0)
  refine ⟨?_, fun z hzj ↦ ?_⟩
  · intro hγj
    have hfj := hfac j
    simp only [Function.update_self, hγj, repr_commutator_none_eq_zero b hb_one hb_tr] at hfj
    exact hfj rfl
  · have hfz := hfac z
    rw [Function.update_of_ne hzj] at hfz
    refine ⟨fun hαz hβz ↦ ?_, fun hβz ↦ ?_, fun hαz ↦ ?_⟩
    · simp only [f, hαz, hβz, hb_one, mul_one] at hfz
      rw [← hb_one, Module.Basis.repr_self] at hfz
      by_contra hne; exact hfz (Finsupp.single_eq_of_ne hne)
    · simp only [f, hβz, hb_one, mul_one, Module.Basis.repr_self] at hfz
      by_contra hne; exact hfz (Finsupp.single_eq_of_ne hne)
    · simp only [f, hαz, hb_one, one_mul, Module.Basis.repr_self] at hfz
      by_contra hne; exact hfz (Finsupp.single_eq_of_ne hne)

private lemma commutator_right_overlap_card_three {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {l : ℕ} (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N) {i : ZMod N}
    {X Y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ strictlyLocalAtSubmodule b l i)
    (hY : Y ∈ strictlyLocalAtSubmodule b 2 (i + ((l - 1 : ℕ) : ZMod N)))
    {γ : ZMod N → Option τ} (hnz : (piKroneckerBasis b).repr ⁅X, Y⁆ γ ≠ 0) :
    IsStringAt N (l + 1) i γ ∧ 3 ≤ (stringSupport γ).card := by
  classical
  have hl1N : l + 1 ≤ N := by omega
  let j : ZMod N := i + ((l - 1 : ℕ) : ZMod N)
  let k : ZMod N := i + (l : ZMod N)
  have hXsum := sum_support_repr b (strictlyLocalAtSubmodule_le_supportSubmodule b l i hX)
  have hYsum := sum_support_repr b (strictlyLocalAtSubmodule_le_supportSubmodule b 2 j hY)
  rw [← hXsum, ← hYsum] at hnz
  have hex : ∃ α β : ZMod N → Option τ,
      (piKroneckerBasis b).repr X α ≠ 0 ∧ (piKroneckerBasis b).repr Y β ≠ 0 ∧
        (piKroneckerBasis b).repr ⁅piKroneckerBasis b α, piKroneckerBasis b β⁆ γ ≠ 0 := by
    by_contra hall; push Not at hall; apply hnz
    rw [sum_lie, repr_sum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [lie_sum, repr_sum_apply]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hXα : (piKroneckerBasis b).repr X α = 0
    · simp [hXα]
    · by_cases hYβ : (piKroneckerBasis b).repr Y β = 0
      · simp [hYβ]
      · rw [hall α β hXα hYβ, mul_zero, mul_zero]
  obtain ⟨α, β, hXα, hYβ, hγ⟩ := hex
  have hα := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hX α hXα)
  have hβ := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hY β hYβ)
  have hk_eq : j + ((2 - 1 : ℕ) : ZMod N) = k := by
    dsimp [j, k]
    have h1 : ((l - 1 : ℕ) : ZMod N) + ((2 - 1 : ℕ) : ZMod N) = (l : ZMod N) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [add_assoc, h1]
  have hdisj_off : ∀ z : ZMod N, z ≠ j → α z = none ∨ β z = none := by
    intro z hzj; by_contra hboth; rw [not_or] at hboth
    obtain ⟨r₁, hr₁, hr₁z⟩ := mem_periodicArc_iff.mp
      (hα.2.1 ((mem_stringSupport_iff α z).mpr hboth.1))
    obtain ⟨r₂, hr₂, hr₂z⟩ := mem_periodicArc_iff.mp
      (hβ.2.1 ((mem_stringSupport_iff β z).mpr hboth.2))
    have heq : i + (r₁ : ZMod N) = i + ((l - 1 + r₂ : ℕ) : ZMod N) := by
      rw [hr₁z, Nat.cast_add, ← add_assoc]; exact hr₂z.symm
    have hrr := periodicArc_injOn hl1N i (by omega : r₁ < l + 1)
      (by omega : l - 1 + r₂ < l + 1) heq
    have hr₂0 : r₂ = 0 := by omega
    apply hzj; rw [← hr₂z, hr₂0, Nat.cast_zero, add_zero]
  obtain ⟨hγj, hoff⟩ := commutator_basis_single_overlap b hb_one hb_tr hdisj_off hγ
  have hij : i ≠ j := fun h ↦ by
    have := periodicArc_injOn hl1N i (r₁ := 0) (r₂ := l - 1) (by omega) (by omega)
      (by simpa [j] using h); omega
  have hkj : k ≠ j := fun h ↦ by
    have := periodicArc_injOn hl1N i (r₁ := l) (r₂ := l - 1) (by omega) (by omega) h; omega
  have hik : i ≠ k := fun h ↦ by
    have := periodicArc_injOn hl1N i (r₁ := 0) (r₂ := l) (by omega) (by omega)
      (by simpa [k] using h); omega
  have hβi : β i = none := by
    by_contra hne
    obtain ⟨r, hr, hri⟩ := mem_periodicArc_iff.mp (hβ.2.1 ((mem_stringSupport_iff β i).mpr hne))
    have heq : i + ((l - 1 + r : ℕ) : ZMod N) = i + (0 : ℕ) := by
      rw [Nat.cast_add, ← add_assoc, Nat.cast_zero, add_zero]; exact hri
    have := periodicArc_injOn hl1N i (by omega : l - 1 + r < l + 1) (by omega) heq; omega
  have hαk : α k = none := by
    by_contra hne
    obtain ⟨r, hr, hrk⟩ := mem_periodicArc_iff.mp (hα.2.1 ((mem_stringSupport_iff α k).mpr hne))
    have := periodicArc_injOn hl1N i (by omega : r < l + 1) (by omega : l < l + 1) hrk; omega
  have hγi : γ i ≠ none := by rw [(hoff i hij).2.1 hβi]; exact hα.2.2.1
  have hγk : γ k ≠ none := by
    rw [(hoff k hkj).2.2 hαk, ← hk_eq]
    exact hβ.2.2.2
  have hsub : stringSupport γ ⊆ periodicArc N i (l + 1) := by
    intro z hz
    by_cases hzj : z = j
    · subst hzj; exact mem_periodicArc_iff.mpr ⟨l - 1, by omega, rfl⟩
    · by_contra hz_not
      have hαz : α z = none := by
        by_contra hne
        exact hz_not (periodicArc_mono i (by omega : l ≤ l + 1)
          (hα.2.1 ((mem_stringSupport_iff α z).mpr hne)))
      have hβz : β z = none := by
        by_contra hne
        obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp
          (hβ.2.1 ((mem_stringSupport_iff β z).mpr hne))
        refine hz_not (mem_periodicArc_iff.mpr ⟨l - 1 + r, by omega, ?_⟩)
        rw [Nat.cast_add, ← add_assoc]; exact hrz
      exact (mem_stringSupport_iff γ z).mp hz ((hoff z hzj).1 hαz hβz)
  have hcard : 3 ≤ (stringSupport γ).card := by
    have h3 : ({i, j, k} : Finset (ZMod N)) ⊆ stringSupport γ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzi | hzj | hzk
      · rw [hzi]; exact (mem_stringSupport_iff γ i).mpr hγi
      · rw [hzj]; exact (mem_stringSupport_iff γ j).mpr hγj
      · rw [hzk]; exact (mem_stringSupport_iff γ k).mpr hγk
    have hc3 : ({i, j, k} : Finset (ZMod N)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
        Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
    exact hc3 ▸ Finset.card_le_card h3
  exact ⟨(isStringAt_def ..).mpr ⟨by omega, hsub, hγi, by simpa [k] using hγk⟩, hcard⟩

private lemma commutator_left_overlap_card_three {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {l : ℕ} (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N) {i : ZMod N}
    {X Y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ strictlyLocalAtSubmodule b l (i + 1))
    (hY : Y ∈ strictlyLocalAtSubmodule b 2 i)
    {γ : ZMod N → Option τ} (hnz : (piKroneckerBasis b).repr ⁅X, Y⁆ γ ≠ 0) :
    IsStringAt N (l + 1) i γ ∧ 3 ≤ (stringSupport γ).card := by
  classical
  have hl1N : l + 1 ≤ N := by omega
  let j : ZMod N := i + 1
  let k : ZMod N := i + (l : ZMod N)
  have hXsum := sum_support_repr b (strictlyLocalAtSubmodule_le_supportSubmodule b l j hX)
  have hYsum := sum_support_repr b (strictlyLocalAtSubmodule_le_supportSubmodule b 2 i hY)
  rw [← hXsum, ← hYsum] at hnz
  have hex : ∃ α β : ZMod N → Option τ,
      (piKroneckerBasis b).repr X α ≠ 0 ∧ (piKroneckerBasis b).repr Y β ≠ 0 ∧
        (piKroneckerBasis b).repr ⁅piKroneckerBasis b α, piKroneckerBasis b β⁆ γ ≠ 0 := by
    by_contra hall; push Not at hall; apply hnz
    rw [sum_lie, repr_sum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [lie_sum, repr_sum_apply]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hXα : (piKroneckerBasis b).repr X α = 0
    · simp [hXα]
    · by_cases hYβ : (piKroneckerBasis b).repr Y β = 0
      · simp [hYβ]
      · rw [hall α β hXα hYβ, mul_zero, mul_zero]
  obtain ⟨α, β, hXα, hYβ, hγ⟩ := hex
  have hα := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hX α hXα)
  have hβ := (isStringAt_def ..).mp ((mem_strictlyLocalAtSubmodule_iff ..).mp hY β hYβ)
  have hk_eq : j + ((l - 1 : ℕ) : ZMod N) = k := by
    dsimp [j, k]
    have h1 : (1 : ZMod N) + ((l - 1 : ℕ) : ZMod N) = (l : ZMod N) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
    rw [add_assoc, h1]
  have hdisj_off : ∀ z : ZMod N, z ≠ j → α z = none ∨ β z = none := by
    intro z hzj; by_contra hboth; rw [not_or] at hboth
    obtain ⟨r₁, hr₁, hr₁z⟩ := mem_periodicArc_iff.mp
      (hα.2.1 ((mem_stringSupport_iff α z).mpr hboth.1))
    obtain ⟨r₂, hr₂, hr₂z⟩ := mem_periodicArc_iff.mp
      (hβ.2.1 ((mem_stringSupport_iff β z).mpr hboth.2))
    have heq : i + ((1 + r₁ : ℕ) : ZMod N) = i + (r₂ : ZMod N) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hr₁z, hr₂z]
    have hrr := periodicArc_injOn hl1N i (by omega : 1 + r₁ < l + 1)
      (by omega : r₂ < l + 1) heq
    have hr₁0 : r₁ = 0 := by omega
    apply hzj; rw [← hr₁z, hr₁0, Nat.cast_zero, add_zero]
  obtain ⟨hγj, hoff⟩ := commutator_basis_single_overlap b hb_one hb_tr hdisj_off hγ
  have hij : i ≠ j := fun h ↦ by
    have := periodicArc_injOn hl1N i (r₁ := 0) (r₂ := 1) (by omega) (by omega)
      (by simpa [j] using h); omega
  have hkj : k ≠ j := fun h ↦ by
    have := periodicArc_injOn hl1N i (r₁ := l) (r₂ := 1) (by omega) (by omega)
      (by simpa [k, j] using h); omega
  have hik : i ≠ k := fun h ↦ by
    have := periodicArc_injOn hl1N i (r₁ := 0) (r₂ := l) (by omega) (by omega)
      (by simpa [k] using h); omega
  have hαi : α i = none := by
    by_contra hne
    obtain ⟨r, hr, hri⟩ := mem_periodicArc_iff.mp (hα.2.1 ((mem_stringSupport_iff α i).mpr hne))
    have heq : i + ((1 + r : ℕ) : ZMod N) = i + (0 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero]; exact hri
    have := periodicArc_injOn hl1N i (by omega : 1 + r < l + 1) (by omega) heq; omega
  have hβk : β k = none := by
    by_contra hne
    obtain ⟨r, hr, hrk⟩ := mem_periodicArc_iff.mp (hβ.2.1 ((mem_stringSupport_iff β k).mpr hne))
    have := periodicArc_injOn hl1N i (by omega : r < l + 1) (by omega : l < l + 1) hrk; omega
  have hγi : γ i ≠ none := by rw [(hoff i hij).2.2 hαi]; exact hβ.2.2.1
  have hγk : γ k ≠ none := by
    rw [(hoff k hkj).2.1 hβk, ← hk_eq]
    exact hα.2.2.2
  have hsub : stringSupport γ ⊆ periodicArc N i (l + 1) := by
    intro z hz
    by_cases hzj : z = j
    · subst hzj; exact mem_periodicArc_iff.mpr ⟨1, by omega, by simp [j]⟩
    · by_contra hz_not
      have hαz : α z = none := by
        by_contra hne
        obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp
          (hα.2.1 ((mem_stringSupport_iff α z).mpr hne))
        refine hz_not (mem_periodicArc_iff.mpr ⟨1 + r, by omega, ?_⟩)
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact hrz
      have hβz : β z = none := by
        by_contra hne
        exact hz_not (periodicArc_mono i (by omega : 2 ≤ l + 1)
          (hβ.2.1 ((mem_stringSupport_iff β z).mpr hne)))
      exact (mem_stringSupport_iff γ z).mp hz ((hoff z hzj).1 hαz hβz)
  have hcard : 3 ≤ (stringSupport γ).card := by
    have h3 : ({i, j, k} : Finset (ZMod N)) ⊆ stringSupport γ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzi | hzj | hzk
      · rw [hzi]; exact (mem_stringSupport_iff γ i).mpr hγi
      · rw [hzj]; exact (mem_stringSupport_iff γ j).mpr hγj
      · rw [hzk]; exact (mem_stringSupport_iff γ k).mpr hγk
    have hc3 : ({i, j, k} : Finset (ZMod N)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
        Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
    exact hc3 ▸ Finset.card_le_card h3
  exact ⟨(isStringAt_def ..).mpr ⟨by omega, hsub, hγi, by simpa [k] using hγk⟩, hcard⟩

/-- Right single-site overlap preserves anchored strict locality (`l` with `2` at `i + (l - 1)`
produces `l + 1` at `i`). -/
theorem commutator_mem_strictlyLocalAt_of_right_overlap {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {l : ℕ} (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N) {i : ZMod N}
    {X Y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ strictlyLocalAtSubmodule b l i)
    (hY : Y ∈ strictlyLocalAtSubmodule b 2 (i + ((l - 1 : ℕ) : ZMod N))) :
    ⁅X, Y⁆ ∈ strictlyLocalAtSubmodule b (l + 1) i :=
  (mem_strictlyLocalAtSubmodule_iff ..).mpr fun _ hnz ↦
    (commutator_right_overlap_card_three b hb_one hb_tr hl2 hlN hX hY hnz).1

/-- Left single-site overlap preserves anchored strict locality (`l` at `i + 1` with `2` at `i`
produces `l + 1` at `i`). -/
theorem commutator_mem_strictlyLocalAt_of_left_overlap {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {l : ℕ} (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N) {i : ZMod N}
    {X Y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ strictlyLocalAtSubmodule b l (i + 1))
    (hY : Y ∈ strictlyLocalAtSubmodule b 2 i) :
    ⁅X, Y⁆ ∈ strictlyLocalAtSubmodule b (l + 1) i :=
  (mem_strictlyLocalAtSubmodule_iff ..).mpr fun _ hnz ↦
    (commutator_left_overlap_card_three b hb_one hb_tr hl2 hlN hX hY hnz).1

/-- Commuting any operator of support length at most `m` with a nearest-neighbor Hamiltonian
`∑ j, (H2 j + H1 j)` produces an operator of support length at most `m + 1`. -/
theorem opLen_commutator_le_succ {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {m : ℕ} {Y : Matrix (ZMod N → σ) (ZMod N → σ) R} (hY : opLen b Y ≤ m) :
    opLen b ⁅Y, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ m + 1 := by
  classical
  have hsumY : Y = ∑ α ∈ Finset.univ.filter (fun α ↦ stringLen α ≤ m),
      (piKroneckerBasis b).repr Y α • piKroneckerBasis b α := by
    conv_lhs => rw [← (piKroneckerBasis b).sum_repr Y]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot
    have h0 : (piKroneckerBasis b).repr Y α = 0 := by
      by_contra hnz; exact hnot ⟨Finset.mem_univ α, (opLen_le_iff b Y m).mp hY α hnz⟩
    rw [h0, zero_smul]
  have hterm : ∀ α : ZMod N → Option τ, stringLen α ≤ m →
      opLen b ⁅piKroneckerBasis b α, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ m + 1 := by
    intro α hαm
    obtain ⟨i, hi⟩ := (stringLen_le_iff α m).mp hαm
    have hα_mem : piKroneckerBasis b α ∈ supportSubmodule b (periodicArc N i m) := by
      rw [mem_supportSubmodule_iff]
      intro β hnz
      rw [Module.Basis.repr_self, Finsupp.single_apply] at hnz
      by_cases hβα : β = α
      · subst hβα; exact hi
      · simp [hβα] at hnz
    rw [lie_sum, opLen_le_iff]
    intro γ hnz
    rw [repr_sum_apply] at hnz
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [lie_add, map_add, add_apply] at hj
    by_cases hj2 : (piKroneckerBasis b).repr ⁅piKroneckerBasis b α, H2 j⁆ γ = 0
    · rw [hj2, zero_add] at hj
      by_cases hjm : j ∈ periodicArc N i m
      · have hunion : periodicArc N i m ∪ {j} ⊆ periodicArc N i (m + 1) :=
          Finset.union_subset (periodicArc_mono i (Nat.le_succ m))
            (Finset.singleton_subset_iff.mpr (periodicArc_mono i (Nat.le_succ m) hjm))
        have hmem := supportSubmodule_mono b hunion
          (commutator_mem_supportSubmodule_union b hb_one hα_mem (hH1 j))
        exact (opLen_le_iff b _ (m + 1)).mp
          (opLen_le_of_mem_supportSubmodule_periodicArc b hmem) γ hj
      · have hdisj : Disjoint (periodicArc N i m) {j} := Finset.disjoint_singleton_right.mpr hjm
        rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj hα_mem (hH1 j)]
          at hj
        simp at hj
    · have hH2j := strictlyLocalAtSubmodule_le_supportSubmodule b 2 j (hH2 j)
      by_cases hdisj : Disjoint (periodicArc N i m) (periodicArc N j 2)
      · rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj hα_mem hH2j]
          at hj2
        simp at hj2
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨x, hxi, hxj⟩ := hdisj
        obtain ⟨r, hr, hrx⟩ := mem_periodicArc_iff.mp hxj
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · simp only [Nat.cast_zero, add_zero] at hrx; subst hrx
          obtain ⟨q, hq, hqj⟩ := mem_periodicArc_iff.mp hxi
          have hunion : periodicArc N i m ∪ periodicArc N j 2 ⊆ periodicArc N i (m + 1) := by
            refine Finset.union_subset (periodicArc_mono i (Nat.le_succ m)) fun z hz ↦ ?_
            obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
            refine mem_periodicArc_iff.mpr ⟨q + s, by omega, ?_⟩
            rw [Nat.cast_add, ← add_assoc, hqj, hsz]
          have hmem := supportSubmodule_mono b hunion
            (commutator_mem_supportSubmodule_union b hb_one hα_mem hH2j)
          exact (opLen_le_iff b _ (m + 1)).mp
            (opLen_le_of_mem_supportSubmodule_periodicArc b hmem) γ hj2
        · simp only [Nat.cast_one] at hrx
          obtain ⟨q, hq, hqx⟩ := mem_periodicArc_iff.mp hxi
          have hunion : periodicArc N i m ∪ periodicArc N j 2 ⊆
              periodicArc N (i - 1) (m + 1) := by
            refine Finset.union_subset (fun z hz ↦ ?_) (fun z hz ↦ ?_)
            · obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
              refine mem_periodicArc_iff.mpr ⟨s + 1, by omega, ?_⟩
              rw [Nat.cast_add, Nat.cast_one]; linear_combination hsz
            · obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
              refine mem_periodicArc_iff.mpr ⟨q + s, by omega, ?_⟩
              rw [Nat.cast_add]; linear_combination hqx - hrx + hsz
          have hmem := supportSubmodule_mono b hunion
            (commutator_mem_supportSubmodule_union b hb_one hα_mem hH2j)
          exact (opLen_le_iff b _ (m + 1)).mp
            (opLen_le_of_mem_supportSubmodule_periodicArc b hmem) γ hj2
  rw [hsumY, sum_lie, opLen_le_iff]
  intro γ hnz
  rw [repr_sum_apply] at hnz
  obtain ⟨α, hα_mem, hαγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [smul_lie, map_smul, smul_apply, smul_eq_mul] at hαγ
  exact (opLen_le_iff b _ (m + 1)).mp
    (hterm α (Finset.mem_filter.mp hα_mem).2) γ (right_ne_zero_of_mul hαγ)

/-- Explicit formula for the length-`(l + 1)` projection of `⁅X, H⁆` when `X` is strictly
`l`-local (`2 ≤ l`, `2 * l ≤ N`) and `H = ∑ j, (H2 j + H1 j)`. -/
theorem strictlyLocalProj_commutator_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {l : ℕ} (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N)
    {X : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜} (hX : X ∈ strictlyLocalSubmodule b l) :
    strictlyLocalProj b (l + 1) ⁅X, ∑ j : ZMod N, (H2 j + H1 j)⁆ =
      ∑ i : ZMod N, (⁅localPartAt b l i X, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ +
        ⁅localPartAt b l (i + 1) X, H2 i⁆) := by
  classical
  have hl1 : 1 ≤ l := by omega
  let Xi : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦ localPartAt b l i X
  have hXsum : X = ∑ i : ZMod N, Xi i := (sum_localPartAt_eq_self b hl1 hlN hX).symm
  have hproj_right : ∀ i : ZMod N,
      strictlyLocalProj b (l + 1) ⁅Xi i, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ =
        ⁅Xi i, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ := by
    intro i
    refine strictlyLocalProj_eq_self_of_mem b
      ((mem_strictlyLocalSubmodule_iff ..).mpr fun γ hnz ↦ ?_)
    obtain ⟨hγ, hc3⟩ := commutator_right_overlap_card_three b hb_one hb_tr hl2 hlN
      (localPartAt_mem b l i X) (hH2 _) hnz
    rw [isStringAt_def] at hγ
    exact (stringLen_succ_eq_and_start_unique_of_card_three hl2 hlN
      hγ.2.1 hγ.2.2.1 (by simpa using hγ.2.2.2) hc3).1
  have hproj_left : ∀ i : ZMod N,
      strictlyLocalProj b (l + 1) ⁅Xi (i + 1), H2 i⁆ = ⁅Xi (i + 1), H2 i⁆ := by
    intro i
    refine strictlyLocalProj_eq_self_of_mem b
      ((mem_strictlyLocalSubmodule_iff ..).mpr fun γ hnz ↦ ?_)
    obtain ⟨hγ, hc3⟩ := commutator_left_overlap_card_three b hb_one hb_tr hl2 hlN
      (localPartAt_mem b l (i + 1) X) (hH2 i) hnz
    rw [isStringAt_def] at hγ
    exact (stringLen_succ_eq_and_start_unique_of_card_three hl2 hlN
      hγ.2.1 hγ.2.2.1 (by simpa using hγ.2.2.2) hc3).1
  have hproj_H1 : ∀ i j : ZMod N, strictlyLocalProj b (l + 1) ⁅Xi i, H1 j⁆ = 0 := by
    intro i j
    apply strictlyLocalProj_eq_zero_of_opLen_lt b
    have hXi_supp := localPartAt_mem_supportSubmodule b l i X
    by_cases hj : j ∈ periodicArc N i l
    · have hunion : periodicArc N i l ∪ {j} ⊆ periodicArc N i l :=
        Finset.union_subset (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hj)
      have hmem := supportSubmodule_mono b hunion
        (commutator_mem_supportSubmodule_union b hb_one hXi_supp (hH1 j))
      exact Nat.lt_succ_of_le (opLen_le_of_mem_supportSubmodule_periodicArc b hmem)
    · rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one
        (Finset.disjoint_singleton_right.mpr hj) hXi_supp (hH1 j), opLen_zero]
      omega
  have hproj_other : ∀ i j : ZMod N,
      j ≠ i + ((l - 1 : ℕ) : ZMod N) → j ≠ i - 1 →
      strictlyLocalProj b (l + 1) ⁅Xi i, H2 j⁆ = 0 := by
    intro i j hj_right hj_left
    apply strictlyLocalProj_eq_zero_of_opLen_lt b
    have hXi_supp := localPartAt_mem_supportSubmodule b l i X
    have hH2j := strictlyLocalAtSubmodule_le_supportSubmodule b 2 j (hH2 j)
    by_cases hdisj : Disjoint (periodicArc N i l) (periodicArc N j 2)
    · rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj hXi_supp hH2j,
        opLen_zero]
      omega
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨x, hxi, hxj⟩ := hdisj
      obtain ⟨r, hr, hrx⟩ := mem_periodicArc_iff.mp hxj
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simp only [Nat.cast_zero, add_zero] at hrx; subst hrx
        obtain ⟨q, hq, hqx⟩ := mem_periodicArc_iff.mp hxi
        have hql : q < l - 1 := by
          by_contra hge
          have hqe : q = l - 1 := by omega
          subst hqe
          exact hj_right hqx.symm
        have hunion : periodicArc N i l ∪ periodicArc N j 2 ⊆ periodicArc N i l := by
          refine Finset.union_subset (Finset.Subset.refl _) fun z hz ↦ ?_
          obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
          refine mem_periodicArc_iff.mpr ⟨q + s, by omega, ?_⟩
          rw [Nat.cast_add, ← add_assoc, hqx, hsz]
        have hmem := supportSubmodule_mono b hunion
          (commutator_mem_supportSubmodule_union b hb_one hXi_supp hH2j)
        exact Nat.lt_succ_of_le (opLen_le_of_mem_supportSubmodule_periodicArc b hmem)
      · simp only [Nat.cast_one] at hrx
        obtain ⟨q, hq, hqx⟩ := mem_periodicArc_iff.mp hxi
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp only [Nat.cast_zero, add_zero] at hqx
          exact absurd (by linear_combination hrx - hqx : j = i - 1) hj_left
        · have hunion : periodicArc N i l ∪ periodicArc N j 2 ⊆ periodicArc N i l := by
            refine Finset.union_subset (Finset.Subset.refl _) fun z hz ↦ ?_
            obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
            refine mem_periodicArc_iff.mpr ⟨q - 1 + s, by omega, ?_⟩
            rw [Nat.cast_add, Nat.cast_sub hqpos]; linear_combination hqx - hrx + hsz
          have hmem := supportSubmodule_mono b hunion
            (commutator_mem_supportSubmodule_union b hb_one hXi_supp hH2j)
          exact Nat.lt_succ_of_le (opLen_le_of_mem_supportSubmodule_periodicArc b hmem)
  conv_lhs => rw [hXsum]
  rw [sum_lie, map_sum]
  have hinner : ∀ i : ZMod N,
      strictlyLocalProj b (l + 1) ⁅Xi i, ∑ j : ZMod N, (H2 j + H1 j)⁆ =
        ⁅Xi i, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ + ⁅Xi i, H2 (i - 1)⁆ := by
    intro i
    rw [lie_sum, map_sum]
    have hsplit : ∀ j : ZMod N,
        strictlyLocalProj b (l + 1) ⁅Xi i, H2 j + H1 j⁆ =
          strictlyLocalProj b (l + 1) ⁅Xi i, H2 j⁆ := by
      intro j; rw [lie_add, map_add, hproj_H1 i j, add_zero]
    simp_rw [hsplit]
    have hne_pair : i + ((l - 1 : ℕ) : ZMod N) ≠ i - 1 := by
      intro heq
      have h0 : ((l : ℕ) : ZMod N) = 0 := by
        have h1 : ((l - 1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = (l : ZMod N) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [Nat.cast_one] at h1
        rw [← h1]; linear_combination heq
      have hdvd := (ZMod.natCast_eq_zero_iff l N).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i + ((l - 1 : ℕ) : ZMod N))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ (i - 1)⟩)]
    have hrest : (∑ j ∈ (Finset.univ.erase (i + ((l - 1 : ℕ) : ZMod N))).erase (i - 1),
        strictlyLocalProj b (l + 1) ⁅Xi i, H2 j⁆) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      exact hproj_other i j hj.2.1 hj.1
    rw [hrest, add_zero, hproj_right i]
    have hleft_i := hproj_left (i - 1)
    rw [sub_add_cancel] at hleft_i
    rw [hleft_i]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod N))
    (fun i ↦ ⁅Xi i, H2 (i - 1)⁆) (fun j ↦ ⁅Xi (j + 1), H2 j⁆) (fun i ↦ by simp)

/-- Sitewise boundary cancellation characterization of `opLen b ⁅X, H⁆ ≤ l` for strictly
`l`-local `X` (`2 ≤ l`, `2 * l ≤ N`). -/
theorem opLen_commutator_le_iff_boundary {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {l : ℕ} (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N)
    {X : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜} (hX : X ∈ strictlyLocalSubmodule b l) :
    opLen b ⁅X, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ l ↔
      ∀ i : ZMod N,
        ⁅localPartAt b l i X, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ +
          ⁅localPartAt b l (i + 1) X, H2 i⁆ = 0 := by
  let H := ∑ j : ZMod N, (H2 j + H1 j)
  let B : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦
    ⁅localPartAt b l i X, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ +
      ⁅localPartAt b l (i + 1) X, H2 i⁆
  have hlen_succ : opLen b ⁅X, H⁆ ≤ l + 1 :=
    opLen_commutator_le_succ b hb_one hH2 hH1
      ((opLen_le_iff b X l).mpr fun α hnz ↦ ((mem_strictlyLocalSubmodule_iff ..).mp hX α hnz).le)
  have hle_iff : opLen b ⁅X, H⁆ ≤ l ↔ strictlyLocalProj b (l + 1) ⁅X, H⁆ = 0 := by
    constructor
    · intro hle; exact strictlyLocalProj_eq_zero_of_opLen_lt b (Nat.lt_succ_of_le hle)
    · intro h0; simpa [h0] using opLen_sub_strictlyLocalProj_le b hlen_succ
  rw [hle_iff, strictlyLocalProj_commutator_eq b hb_one hb_tr hH2 hH1 hl2 hlN hX]
  constructor
  · intro hsum i
    have hdisj : ∀ j : ZMod N, j ≠ i → ∀ γ,
        (piKroneckerBasis b).repr (B i) γ ≠ 0 → (piKroneckerBasis b).repr (B j) γ = 0 := by
      intro j hji γ hγi; by_contra hγj
      have hcard_i : IsStringAt N (l + 1) i γ ∧ 3 ≤ (stringSupport γ).card := by
        rw [map_add, add_apply] at hγi
        by_cases h1 : (piKroneckerBasis b).repr
            ⁅localPartAt b l i X, H2 (i + ((l - 1 : ℕ) : ZMod N))⁆ γ = 0
        · rw [h1, zero_add] at hγi
          exact commutator_left_overlap_card_three b hb_one hb_tr hl2 hlN
            (localPartAt_mem b l (i + 1) X) (hH2 i) hγi
        · exact commutator_right_overlap_card_three b hb_one hb_tr hl2 hlN
            (localPartAt_mem b l i X) (hH2 _) h1
      have hsub_j : stringSupport γ ⊆ periodicArc N j (l + 1) := by
        rw [map_add, add_apply] at hγj
        by_cases h1 : (piKroneckerBasis b).repr
            ⁅localPartAt b l j X, H2 (j + ((l - 1 : ℕ) : ZMod N))⁆ γ = 0
        · rw [h1, zero_add] at hγj
          exact ((isStringAt_def ..).mp (commutator_left_overlap_card_three b hb_one hb_tr hl2 hlN
            (localPartAt_mem b l (j + 1) X) (hH2 j) hγj).1).2.1
        · exact ((isStringAt_def ..).mp (commutator_right_overlap_card_three b hb_one hb_tr hl2 hlN
            (localPartAt_mem b l j X) (hH2 _) h1).1).2.1
      have hstr_i := (isStringAt_def ..).mp hcard_i.1
      have heq := (stringLen_succ_eq_and_start_unique_of_card_three hl2 hlN
        hstr_i.2.1 hstr_i.2.2.1 (by simpa using hstr_i.2.2.2) hcard_i.2).2
        j (l + 1) le_rfl hsub_j
      exact hji heq.2
    apply (piKroneckerBasis b).repr.injective
    ext γ
    simp only [map_zero, zero_apply]
    by_contra hγi
    have hsum_γ : (piKroneckerBasis b).repr (∑ j : ZMod N, B j) γ = 0 := by
      dsimp only [B]; rw [hsum, map_zero, zero_apply]
    rw [repr_sum_apply, Finset.sum_eq_single i] at hsum_γ
    · exact hγi hsum_γ
    · intro j _ hji; exact hdisj j hji γ hγi
    · simp
  · intro hall
    exact Finset.sum_eq_zero fun i _ ↦ hall i

/-- Right-endpoint truncation bound: replacing `S ∈ supportSubmodule b (periodicArc N i (l - 1))`
by `localPartAt b (l - 1) i S` in its commutator with `H2 (i + (l - 2))` alters the commutator
only by operators of support length at most `l - 1`. -/
theorem opLen_commutator_sub_localPartAt_right_le {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {l : ℕ} (hl3 : 3 ≤ l) (hlN : 2 * l ≤ N) (i : ZMod N)
    {S : Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hS : S ∈ supportSubmodule b (periodicArc N i (l - 1))) :
    opLen b (⁅S, H2 (i + ((l - 2 : ℕ) : ZMod N))⁆ -
      ⁅localPartAt b (l - 1) i S, H2 (i + ((l - 2 : ℕ) : ZMod N))⁆) ≤ l - 1 := by
  classical
  let D := S - localPartAt b (l - 1) i S
  have hD_supp : D ∈ supportSubmodule b (periodicArc N i (l - 1)) :=
    Submodule.sub_mem _ hS (localPartAt_mem_supportSubmodule b (l - 1) i S)
  change opLen b (⁅S, H2 (i + ((l - 2 : ℕ) : ZMod N))⁆ -
    ⁅localPartAt b (l - 1) i S, H2 (i + ((l - 2 : ℕ) : ZMod N))⁆) ≤ l - 1
  rw [← sub_lie]
  change opLen b ⁅D, H2 (i + ((l - 2 : ℕ) : ZMod N))⁆ ≤ l - 1
  rw [← sum_support_repr b hD_supp, sum_lie, opLen_le_iff]
  intro γ hnz
  rw [repr_sum_apply] at hnz
  obtain ⟨α, hα_mem, hαγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [smul_lie, map_smul, smul_apply, smul_eq_mul] at hαγ
  have hDα : (piKroneckerBasis b).repr D α ≠ 0 := left_ne_zero_of_mul hαγ
  have hnot_str : ¬ IsStringAt N (l - 1) i α := by
    intro hstr; apply hDα
    simp [D, repr_localPartAt_of_isStringAt b (l - 1) i S hstr]
  have hα_sub : stringSupport α ⊆ periodicArc N i (l - 1) := (Finset.mem_filter.mp hα_mem).2
  have hα_mem_sub : piKroneckerBasis b α ∈ supportSubmodule b (stringSupport α) := by
    rw [mem_supportSubmodule_iff]
    intro β hβ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hβ
    by_cases h : β = α
    · subst h; exact Finset.Subset.refl _
    · simp [h] at hβ
  have hH2_sub := strictlyLocalAtSubmodule_le_supportSubmodule b 2
    (i + ((l - 2 : ℕ) : ZMod N)) (hH2 _)
  by_cases hαi : α i = none
  · have hsub1 : stringSupport α ⊆ periodicArc N (i + 1) (l - 2) := by
      intro z hz
      obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hα_sub hz)
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp only [Nat.cast_zero, add_zero] at hrz
        exact absurd (hrz ▸ hαi) ((mem_stringSupport_iff α z).mp hz)
      · refine mem_periodicArc_iff.mpr ⟨r - 1, by omega, ?_⟩
        rw [Nat.cast_sub hrpos]; linear_combination hrz
    have hunion : stringSupport α ∪ periodicArc N (i + ((l - 2 : ℕ) : ZMod N)) 2 ⊆
        periodicArc N (i + 1) (l - 1) := by
      refine Finset.union_subset (hsub1.trans (periodicArc_mono (i + 1) (by omega))) fun z hz ↦ ?_
      obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
      refine mem_periodicArc_iff.mpr ⟨l - 3 + s, by omega, ?_⟩
      have hcast : (1 : ZMod N) + ((l - 3 + s : ℕ) : ZMod N) =
          ((l - 2 : ℕ) : ZMod N) + (s : ZMod N) := by
        rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
      rw [add_assoc, hcast, ← add_assoc, hsz]
    have hmem := supportSubmodule_mono b hunion
      (commutator_mem_supportSubmodule_union b hb_one hα_mem_sub hH2_sub)
    exact (opLen_le_iff b _ (l - 1)).mp
      (opLen_le_of_mem_supportSubmodule_periodicArc b hmem) γ (right_ne_zero_of_mul hαγ)
  · have hα_end : α (i + ((l - 2 : ℕ) : ZMod N)) = none := by
      by_contra hne
      exact hnot_str ((isStringAt_def ..).mpr
        ⟨by omega, hα_sub, hαi, by simpa [Nat.sub_sub] using hne⟩)
    have hdisj : Disjoint (stringSupport α) (periodicArc N (i + ((l - 2 : ℕ) : ZMod N)) 2) := by
      rw [Finset.disjoint_left]; intro z hz hz2
      obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz2
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · simp only [Nat.cast_zero, add_zero] at hsz
        exact (mem_stringSupport_iff α z).mp hz (hsz ▸ hα_end)
      · obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hα_sub hz)
        have heq : i + (r : ZMod N) = i + ((l - 1 : ℕ) : ZMod N) := by
          have h1 : ((l - 2 : ℕ) : ZMod N) + (1 : ℕ) = ((l - 1 : ℕ) : ZMod N) := by
            rw [← Nat.cast_add]; congr 1; omega
          rw [hrz, ← hsz, add_assoc, h1]
        have := periodicArc_injOn (by omega : l ≤ N) i (by omega : r < l)
          (by omega : l - 1 < l) heq
        omega
    rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj hα_mem_sub hH2_sub]
      at hαγ
    simp at hαγ

/-- Left-endpoint truncation bound: replacing
`T ∈ supportSubmodule b (periodicArc N (i + 1) (l - 1))` by `localPartAt b (l - 1) (i + 1) T`
in its commutator with `H2 i` alters the commutator only by operators of support length at most
`l - 1`. -/
theorem opLen_commutator_sub_localPartAt_left_le {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {l : ℕ} (hl3 : 3 ≤ l) (hlN : 2 * l ≤ N) (i : ZMod N)
    {T : Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hT : T ∈ supportSubmodule b (periodicArc N (i + 1) (l - 1))) :
    opLen b (⁅T, H2 i⁆ - ⁅localPartAt b (l - 1) (i + 1) T, H2 i⁆) ≤ l - 1 := by
  classical
  let D := T - localPartAt b (l - 1) (i + 1) T
  have hD_supp : D ∈ supportSubmodule b (periodicArc N (i + 1) (l - 1)) :=
    Submodule.sub_mem _ hT (localPartAt_mem_supportSubmodule b (l - 1) (i + 1) T)
  rw [← sub_lie]
  change opLen b ⁅D, H2 i⁆ ≤ l - 1
  rw [← sum_support_repr b hD_supp, sum_lie, opLen_le_iff]
  intro γ hnz
  rw [repr_sum_apply] at hnz
  obtain ⟨α, hα_mem, hαγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [smul_lie, map_smul, smul_apply, smul_eq_mul] at hαγ
  have hDα : (piKroneckerBasis b).repr D α ≠ 0 := left_ne_zero_of_mul hαγ
  have hnot_str : ¬ IsStringAt N (l - 1) (i + 1) α := by
    intro hstr; apply hDα
    simp [D, repr_localPartAt_of_isStringAt b (l - 1) (i + 1) T hstr]
  have hα_sub : stringSupport α ⊆ periodicArc N (i + 1) (l - 1) := (Finset.mem_filter.mp hα_mem).2
  have hα_mem_sub : piKroneckerBasis b α ∈ supportSubmodule b (stringSupport α) := by
    rw [mem_supportSubmodule_iff]
    intro β hβ; rw [Module.Basis.repr_self, Finsupp.single_apply] at hβ
    by_cases h : β = α
    · subst h; exact Finset.Subset.refl _
    · simp [h] at hβ
  have hH2_sub := strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i)
  by_cases hα1 : α (i + 1) = none
  · have hdisj : Disjoint (stringSupport α) (periodicArc N i 2) := by
      rw [Finset.disjoint_left]; intro z hz hz2
      obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz2
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · simp only [Nat.cast_zero, add_zero] at hsz
        obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hα_sub hz)
        have heq : i + ((1 + r : ℕ) : ZMod N) = i + (0 : ℕ) := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero, hrz, hsz]
        have := periodicArc_injOn (by omega : l ≤ N) i (by omega : 1 + r < l) (by omega) heq
        omega
      · simp only [Nat.cast_one] at hsz
        exact (mem_stringSupport_iff α z).mp hz (hsz ▸ hα1)
    rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj hα_mem_sub hH2_sub]
      at hαγ
    simp at hαγ
  · have hα_end : α ((i + 1) + ((l - 2 : ℕ) : ZMod N)) = none := by
      by_contra hne
      exact hnot_str ((isStringAt_def ..).mpr
        ⟨by omega, hα_sub, hα1, by simpa [Nat.sub_sub] using hne⟩)
    have hsub1 : stringSupport α ⊆ periodicArc N (i + 1) (l - 2) := by
      intro z hz
      obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hα_sub hz)
      refine mem_periodicArc_iff.mpr ⟨r, ?_, hrz⟩
      by_contra hge
      have hre : r = l - 2 := by omega
      subst hre
      exact (mem_stringSupport_iff α z).mp hz (hrz ▸ hα_end)
    have hunion : stringSupport α ∪ periodicArc N i 2 ⊆ periodicArc N i (l - 1) := by
      refine Finset.union_subset (fun z hz ↦ ?_) (periodicArc_mono i (by omega))
      obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hsub1 hz)
      refine mem_periodicArc_iff.mpr ⟨1 + r, by omega, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hrz]
    have hmem := supportSubmodule_mono b hunion
      (commutator_mem_supportSubmodule_union b hb_one hα_mem_sub hH2_sub)
    exact (opLen_le_iff b _ (l - 1)).mp
      (opLen_le_of_mem_supportSubmodule_periodicArc b hmem) γ (right_ne_zero_of_mul hαγ)

end BoundaryEquation

end QuantumInformation

end
