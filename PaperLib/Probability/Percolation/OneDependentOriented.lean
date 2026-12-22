module

public import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour
public import PaperLib.Probability.Coupling.OneDependentDomination
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Oriented Site Percolation for Row-Wise One-Dependent Fields on the Parity Lattice

This module develops oriented site percolation on the two-dimensional parity lattice
$\mathscr{L} = \{(m, k) \in \mathbb{Z}^2 : \mathrm{Even}(m + k)\}$ for row-wise $1$-dependent
Boolean fields, building on `PaperLib.Probability.Coupling.OneDependentDomination`:

1. **Parity lattice geometry and intermediate-value crossing**:
   We define `ProbabilityTheory.ParityLattice`, `ProbabilityTheory.ParityStep`, and
   `ProbabilityTheory.HasParityOpenPath` on $\mathbb{Z} \times \mathbb{N}$, construct the
   isomorphism `ProbabilityTheory.quadToParity` from $\mathbb{N}^2$ onto the forward cone, and
   prove the discrete intermediate-value crossing lemma for forward and backward open paths on
   $\mathscr{L}$.
2. **Row-wise $1$-dependent supercritical survival and infinite return to $m = 0$**:
   Combining row-wise $1$-dependent coupling on finite parity diamonds and cones with
   `ProbabilityTheory.orientedTheta_ge_of_le`, reflection symmetry, Harris–FKG correlation, and
   continuity from above, we prove uniform positive return probabilities
   $\mu\{ (0, 0) \to (0, 2n) \} \ge (895 / 2048)^2$ and strictly positive infinite-return
   probability $\mu\{\forall N,\, \exists n \ge N,\, (0, 0) \to (0, 2n)\} > 0$ whenever failure
   probabilities are at most $(1 - 1023 / 1024)^2$.
3. **Non-vacuity and sharpness witnesses**:
   We construct an explicit non-independent paired-OR row-wise $1$-dependent witness on
   $(\mathbb{N} \times \mathbb{Z}) \to \mathrm{Bool}$, together with an extinction sharpness
   witness via `ProbabilityTheory.orientedTheta_eq_zero_of_lt_half` for $p < 1 / 2$.

## Main declarations

- `ProbabilityTheory.ParityLattice`, `ProbabilityTheory.ParityStep`,
  `ProbabilityTheory.HasParityOpenPath`, `ProbabilityTheory.quadToParity`,
  `ProbabilityTheory.hasParityOpenPath_crossing`,
  `ProbabilityTheory.hasParityOpenPath_crossing_of_nonneg`: parity lattice paths, quadrant
  embedding, and discrete intermediate-value crossing.
- `ProbabilityTheory.IsRowwiseOneDependentParity`,
  `ProbabilityTheory.exists_parityCone_bernoulliHomMeasure_coupling`,
  `ProbabilityTheory.parityReturnProb_ge`, `ProbabilityTheory.parityInfiniteReturn_pos`:
  row-wise $1$-dependent cone coupling, uniform return lower bound, and positive infinite-return
  probability.
- `ProbabilityTheory.exists_nontrivial_rowwiseOneDependent_witness`,
  `ProbabilityTheory.parityInfiniteReturn_eq_zero_of_lt_half`: non-vacuity and subcritical
  sharpness witnesses.

## Formalization notes

None.

## References

* A. M. B. Nascimento, *Multiple Phase Transitions for an Infinite System of Spiking Neurons*,
  arXiv:2102.03416 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal

private lemma isProbabilityMeasure_unitUniform :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

/-! ### Parity lattice geometry, quadrant embedding, and crossing lemma -/

section ParityLatticeGeometry

/-- Parity lattice predicate $\mathrm{Even}(m + k)$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def ParityLattice (m k : ℤ) : Prop := Even (m + k)

/-- Definitional expansion of `ParityLattice`. -/
theorem parityLattice_def (m k : ℤ) : ParityLattice m k ↔ Even (m + k) := Iff.rfl

/-- Membership characterization of `ParityLattice`. -/
@[simp, grind =]
theorem parityLattice_iff (m k : ℤ) : ParityLattice m k ↔ Even (m + k) := Iff.rfl

/-- Decidability of `ParityLattice`. -/
instance instDecidableRelParityLattice : DecidableRel ParityLattice :=
  fun m k ↦ inferInstanceAs (Decidable (Even (m + k)))

/-- Single oriented step $(m, k) \to (m \pm 1, k + 1)$ on $\mathbb{Z} \times \mathbb{N}$. -/
def ParityStep (u v : ℤ × ℕ) : Prop :=
  v = (u.1 + 1, u.2 + 1) ∨ v = (u.1 - 1, u.2 + 1)

/-- Definitional expansion of `ParityStep`. -/
theorem parityStep_def (u v : ℤ × ℕ) :
    ParityStep u v ↔ v = (u.1 + 1, u.2 + 1) ∨ v = (u.1 - 1, u.2 + 1) := Iff.rfl

/-- Characterization of `ParityStep`. -/
@[simp, grind =]
theorem parityStep_iff {u v : ℤ × ℕ} :
    ParityStep u v ↔ v = (u.1 + 1, u.2 + 1) ∨ v = (u.1 - 1, u.2 + 1) := Iff.rfl

/-- Decidability of `ParityStep`. -/
instance instDecidableRelParityStep : DecidableRel ParityStep :=
  fun u v ↦ inferInstanceAs (Decidable (v = (u.1 + 1, u.2 + 1) ∨ v = (u.1 - 1, u.2 + 1)))

/-- Every parity step increases the vertical coordinate by $1$. -/
theorem ParityStep.snd_eq {u v : ℤ × ℕ} (h : ParityStep u v) : v.2 = u.2 + 1 := by
  rcases h with rfl | rfl <;> rfl

/-- Every parity step changes the horizontal coordinate by $\pm 1$. -/
theorem ParityStep.abs_fst_sub {u v : ℤ × ℕ} (h : ParityStep u v) : |v.1 - u.1| = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- Every parity step preserves `ParityLattice`. -/
theorem ParityStep.parityLattice_iff {u v : ℤ × ℕ} (h : ParityStep u v) :
    ParityLattice u.1 (u.2 : ℤ) ↔ ParityLattice v.1 (v.2 : ℤ) := by
  rcases h with rfl | rfl
  · simp only [ParityLattice, Nat.cast_add, Nat.cast_one]
    have heq : (u.1 + 1) + ((u.2 : ℤ) + 1) = (u.1 + (u.2 : ℤ)) + 2 := by ring
    rw [heq]
    exact ⟨fun h ↦ h.add even_two, fun ⟨t, ht⟩ ↦ ⟨t - 1, by omega⟩⟩
  · simp only [ParityLattice, Nat.cast_add, Nat.cast_one]
    have heq : (u.1 - 1) + ((u.2 : ℤ) + 1) = u.1 + (u.2 : ℤ) := by ring
    rw [heq]

/-- Inductive open oriented site-percolation path relation on $\mathbb{Z} \times \mathbb{N}$
using diagonal parity steps $(m, k) \to (m \pm 1, k + 1)$ through open sites
($U = \mathrm{true}$). -/
inductive HasParityOpenPath (U : ℤ × ℕ → Bool) : (ℤ × ℕ) → (ℤ × ℕ) → Prop
  /-- Zero-step open path at an open site `u`. -/
  | refl {u : ℤ × ℕ} (hu : U u = true) : HasParityOpenPath U u u
  /-- Single parity step from an open site `u` to `w` followed by an open path from `w` to `v`. -/
  | step {u w v : ℤ × ℕ} (hu : U u = true) (hstep : ParityStep u w)
      (hrest : HasParityOpenPath U w v) : HasParityOpenPath U u v

/-- The starting site of an open parity path is open. -/
theorem HasParityOpenPath.start_true {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ}
    (h : HasParityOpenPath U u v) : U u = true := by
  cases h <;> assumption

/-- The terminal site of an open parity path is open. -/
theorem HasParityOpenPath.end_true {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ}
    (h : HasParityOpenPath U u v) : U v = true := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

/-- Open parity paths compose transitively. -/
theorem HasParityOpenPath.trans {U : ℤ × ℕ → Bool} {u w v : ℤ × ℕ} :
    HasParityOpenPath U u w → HasParityOpenPath U w v → HasParityOpenPath U u v
  | .refl _, h₂ => h₂
  | .step hu hs hr, h₂ => .step hu hs (hr.trans h₂)

/-- Appending a single open parity step at the terminal site preserves `HasParityOpenPath`. -/
theorem HasParityOpenPath.snoc {U : ℤ × ℕ → Bool} {u w v : ℤ × ℕ} :
    HasParityOpenPath U u w → ParityStep w v → U v = true → HasParityOpenPath U u v
  | .refl hu, hs, hv => .step hu hs (.refl hv)
  | .step hu hstep hr, hs, hv => .step hu hstep (hr.snoc hs hv)

/-- Open parity paths are monotone in the site configuration $U$. -/
theorem HasParityOpenPath.mono {U U' : ℤ × ℕ → Bool} (hle : U ≤ U') {u v : ℤ × ℕ} :
    HasParityOpenPath U u v → HasParityOpenPath U' u v
  | .refl hu => .refl (Bool.le_iff_imp.mp (hle _) hu)
  | .step hu hs hr => .step (Bool.le_iff_imp.mp (hle _) hu) hs (hr.mono hle)

/-- Every open parity path is nondecreasing in the vertical coordinate. -/
theorem HasParityOpenPath.le_snd {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ}
    (h : HasParityOpenPath U u v) : u.2 ≤ v.2 := by
  induction h with
  | refl _ => exact le_rfl
  | step _ hs _ ih => rw [hs.snd_eq] at ih; omega

/-- Horizontal displacement along an open parity path is bounded by the vertical height
difference. -/
theorem HasParityOpenPath.abs_fst_sub_le {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ}
    (h : HasParityOpenPath U u v) : |v.1 - u.1| ≤ (v.2 : ℤ) - (u.2 : ℤ) := by
  induction h with
  | refl _ => simp
  | @step a w b _ hs hr ih =>
    have hstep : |w.1 - a.1| = 1 := hs.abs_fst_sub
    have hsnd : w.2 = a.2 + 1 := hs.snd_eq
    have htri : |b.1 - a.1| ≤ |b.1 - w.1| + |w.1 - a.1| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (b.1 - w.1) (w.1 - a.1)
    omega

/-- An open parity path preserves `ParityLattice`. -/
theorem HasParityOpenPath.parityLattice_iff {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ}
    (h : HasParityOpenPath U u v) :
    ParityLattice u.1 (u.2 : ℤ) ↔ ParityLattice v.1 (v.2 : ℤ) := by
  induction h with
  | refl _ => exact Iff.rfl
  | step _ hs _ ih => exact hs.parityLattice_iff.trans ih

/-- Every open parity path visits a site at any intermediate row $k$ between $u.2$ and $v.2$. -/
theorem HasParityOpenPath.exists_at_row {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ} {k : ℕ}
    (h : HasParityOpenPath U u v) (hk₁ : u.2 ≤ k) (hk₂ : k ≤ v.2) :
    ∃ m : ℤ, HasParityOpenPath U u (m, k) ∧ HasParityOpenPath U (m, k) v := by
  induction h with
  | @refl a ha =>
    obtain rfl : k = a.2 := by omega
    exact ⟨a.1, .refl ha, .refl ha⟩
  | @step a w b ha hs hr ih =>
    by_cases hak : a.2 = k
    · subst hak
      exact ⟨a.1, .refl ha, .step ha hs hr⟩
    · have hw_le : w.2 ≤ k := by rw [hs.snd_eq]; omega
      obtain ⟨m, hm₁, hm₂⟩ := ih hw_le hk₂
      exact ⟨m, .step ha hs hm₁, hm₂⟩

private lemma hasParityOpenPath_step_cases {U : ℤ × ℕ → Bool} {u v : ℤ × ℕ} :
    HasParityOpenPath U u v ↔
      (u = v ∧ U u = true) ∨
      (U u = true ∧ (HasParityOpenPath U (u.1 + 1, u.2 + 1) v ∨
        HasParityOpenPath U (u.1 - 1, u.2 + 1) v)) := by
  constructor
  · intro h
    cases h with
    | refl hu => exact .inl ⟨rfl, hu⟩
    | step hu hs hr =>
      rcases hs with rfl | rfl
      · exact .inr ⟨hu, .inl hr⟩
      · exact .inr ⟨hu, .inr hr⟩
  · rintro (⟨rfl, hu⟩ | ⟨hu, h | h⟩)
    · exact .refl hu
    · exact .step hu (.inl rfl) h
    · exact .step hu (.inr rfl) h

/-- Cylinder measurability of the parity-path event
$\{\omega \mid \mathrm{HasParityOpenPath}(U(\cdot, \omega), u, v)\}$ for any measurable site
field $U$. -/
theorem measurableSet_hasParityOpenPath {Ω : Type*} [MeasurableSpace Ω]
    {U : ℤ × ℕ → Ω → Bool} (hU : ∀ z, Measurable (U z)) (u v : ℤ × ℕ) :
    MeasurableSet {ω | HasParityOpenPath (U · ω) u v} := by
  have hgen : ∀ (d : ℕ) (u : ℤ × ℕ), v.2 - u.2 ≤ d →
      MeasurableSet {ω | HasParityOpenPath (U · ω) u v} := by
    intro d
    induction d with
    | zero =>
      intro u hd
      by_cases huv : u = v
      · subst huv
        have heq : {ω | HasParityOpenPath (U · ω) u u} = {ω | U u ω = true} := by
          ext ω; exact ⟨fun h ↦ h.start_true, fun h ↦ .refl h⟩
        rw [heq]
        exact (measurableSet_singleton true).preimage (hU u)
      · have heq : {ω | HasParityOpenPath (U · ω) u v} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          rcases hasParityOpenPath_step_cases.mp h with ⟨rfl, _⟩ | ⟨_, h1 | h2⟩
          · exact huv rfl
          · have := h1.le_snd; dsimp at this; omega
          · have := h2.le_snd; dsimp at this; omega
        rw [heq]; exact MeasurableSet.empty
    | succ d ih =>
      intro u hd
      by_cases huv : u.2 ≤ v.2
      · have heq : {ω | HasParityOpenPath (U · ω) u v} =
            ({ω | u = v} ∩ {ω | U u ω = true}) ∪
            ({ω | U u ω = true} ∩
              ({ω | HasParityOpenPath (U · ω) (u.1 + 1, u.2 + 1) v} ∪
               {ω | HasParityOpenPath (U · ω) (u.1 - 1, u.2 + 1) v})) := by
          ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact hasParityOpenPath_step_cases
        rw [heq]
        have hmU : MeasurableSet {ω | U u ω = true} :=
          (measurableSet_singleton true).preimage (hU u)
        have hm_eq : MeasurableSet {ω : Ω | u = v} := by
          by_cases h : u = v <;> simp [h]
        exact (hm_eq.inter hmU).union (hmU.inter
          ((ih (u.1 + 1, u.2 + 1) (by dsimp; omega)).union
            (ih (u.1 - 1, u.2 + 1) (by dsimp; omega))))
      · have heq : {ω | HasParityOpenPath (U · ω) u v} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact huv h.le_snd
        rw [heq]; exact MeasurableSet.empty
  exact hgen (v.2 - u.2) u le_rfl

/-- Non-vacuity and separation witness for `HasParityOpenPath`: the all-open configuration has an
open parity path from $(0, 0)$ to $(0, 2)$, whereas the all-closed configuration has none. -/
theorem exists_hasParityOpenPath_and_not :
    ∃ (U₁ U₂ : ℤ × ℕ → Bool) (u v : ℤ × ℕ),
      u ≠ v ∧ HasParityOpenPath U₁ u v ∧ ¬HasParityOpenPath U₂ u v :=
  ⟨fun _ ↦ true, fun _ ↦ false, (0, 0), (0, 2), by decide,
    .step rfl (.inl rfl) (.step rfl (.inr rfl) (.refl rfl)),
    fun h ↦ Bool.false_ne_true h.start_true⟩

/-- Canonical embedding of the first quadrant $\mathbb{N}^2$ into the parity half-plane
$\{(m, k) \in \mathbb{Z} \times \mathbb{N} \mid \mathrm{Even}(m + k),\, |m| \le k\}$ given by
$(x, y) \mapsto (x - y, x + y)$. -/
@[expose] def quadToParity (z : ℕ × ℕ) : ℤ × ℕ := ((z.1 : ℤ) - (z.2 : ℤ), z.1 + z.2)

/-- Definitional expansion of `quadToParity`. -/
theorem quadToParity_def (z : ℕ × ℕ) :
    quadToParity z = ((z.1 : ℤ) - (z.2 : ℤ), z.1 + z.2) := rfl

/-- Evaluation of `quadToParity`. -/
@[simp, grind =]
theorem quadToParity_apply (x y : ℕ) :
    quadToParity (x, y) = ((x : ℤ) - (y : ℤ), x + y) := rfl

/-- `quadToParity` is injective on $\mathbb{N} \times \mathbb{N}$. -/
theorem quadToParity_injective : Function.Injective quadToParity := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [quadToParity_def, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- Every image point of `quadToParity` lies on `ParityLattice`. -/
theorem parityLattice_quadToParity (z : ℕ × ℕ) :
    ParityLattice (quadToParity z).1 (quadToParity z).2 := by
  refine ⟨(z.1 : ℤ), ?_⟩
  simp only [quadToParity_def]
  push_cast
  ring

/-- Every image point of `quadToParity` lies inside the cone $|m| \le k$. -/
theorem abs_fst_quadToParity_le (z : ℕ × ℕ) :
    |(quadToParity z).1| ≤ ((quadToParity z).2 : ℤ) := by
  simp only [quadToParity_def, Nat.cast_add]
  rcases le_total z.1 z.2 with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- `quadToParity` intertwines `OrientedQuadStep` on $\mathbb{N}^2$ with `ParityStep` on
$\mathbb{Z} \times \mathbb{N}$. -/
theorem orientedQuadStep_iff_parityStep (u v : ℕ × ℕ) :
    OrientedQuadStep u v ↔ ParityStep (quadToParity u) (quadToParity v) := by
  rcases u with ⟨x, y⟩; rcases v with ⟨x', y'⟩
  simp only [orientedQuadStep_iff, parityStep_iff, quadToParity_apply, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩

private lemma parityStep_quadToParity_exists {u : ℕ × ℕ} {w : ℤ × ℕ}
    (h : ParityStep (quadToParity u) w) :
    ∃ v : ℕ × ℕ, w = quadToParity v ∧ OrientedQuadStep u v := by
  rcases h with rfl | rfl
  · exact ⟨(u.1 + 1, u.2), by simp [quadToParity_def]; omega, .inl rfl⟩
  · exact ⟨(u.1, u.2 + 1), by simp [quadToParity_def]; omega, .inr rfl⟩

/-- `quadToParity` identifies open quadrant paths in $U \circ \mathrm{quadToParity}$ with open
parity paths in $U$. -/
theorem hasOpenOrientedPath_iff_hasParityOpenPath (U : ℤ × ℕ → Bool) (u v : ℕ × ℕ) :
    HasOpenOrientedPath (fun x ↦ U (quadToParity x)) u v ↔
      HasParityOpenPath U (quadToParity u) (quadToParity v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl hu => exact .refl hu
    | step hu hs _ ih => exact .step hu ((orientedQuadStep_iff_parityStep _ _).mp hs) ih
  · suffices ∀ {a b : ℤ × ℕ}, HasParityOpenPath U a b → ∀ u,
        a = quadToParity u → b = quadToParity v →
        HasOpenOrientedPath (fun x ↦ U (quadToParity x)) u v from
      this h u rfl rfl
    intro a b ha
    induction ha with
    | refl hu =>
      intro u hu_eq hv_eq
      obtain rfl := quadToParity_injective (hu_eq.symm.trans hv_eq)
      exact .refl (hu_eq ▸ hu)
    | step hu hs _ ih =>
      intro u hu_eq hv_eq
      subst hu_eq
      obtain ⟨w, rfl, hstep⟩ := parityStep_quadToParity_exists hs
      exact .step hu hstep (ih w rfl hv_eq)

/-- **Discrete parity intermediate-value crossing lemma**: if an open parity path goes from
$(a_0, k_0)$ to $(a_1, k_1)$ and another goes from $(b_0, k_0)$ to $(b_1, k_1)$ with $a_0 \le b_0$,
$b_1 \le a_1$, and $\mathrm{Even}(a_0 - b_0)$, then there is an open parity path from $(a_0, k_0)$
to $(b_1, k_1)$. -/
theorem hasParityOpenPath_crossing {U : ℤ × ℕ → Bool} {k₀ k₁ : ℕ} {a₀ b₀ a₁ b₁ : ℤ}
    (hle₀ : a₀ ≤ b₀) (hle₁ : b₁ ≤ a₁) (heven : Even (a₀ - b₀))
    (h₁ : HasParityOpenPath U (a₀, k₀) (a₁, k₁))
    (h₂ : HasParityOpenPath U (b₀, k₀) (b₁, k₁)) :
    HasParityOpenPath U (a₀, k₀) (b₁, k₁) := by
  have hk_le : k₀ ≤ k₁ := h₁.le_snd
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k₁ = k₀ + d := ⟨k₁ - k₀, by omega⟩
  subst hd
  induction d generalizing k₀ a₀ b₀ with
  | zero =>
    have ha_eq : a₀ = a₁ := by
      have hsub := h₁.abs_fst_sub_le
      simp only [Nat.add_zero, sub_self] at hsub
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp hsub)).symm
    have hb_eq : b₀ = b₁ := by
      have hsub := h₂.abs_fst_sub_le
      simp only [Nat.add_zero, sub_self] at hsub
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp hsub)).symm
    obtain rfl : a₁ = b₁ := by omega
    exact h₁
  | succ d ih =>
    by_cases hab : a₀ = b₀
    · subst hab; exact h₂
    · have ha_lt_b : a₀ < b₀ := lt_of_le_of_ne hle₀ hab
      have hgap : a₀ + 2 ≤ b₀ := by obtain ⟨t, ht⟩ := heven; omega
      cases h₁ with
      | @step _ w₁ _ ha₀ hstep₁ hrest₁ =>
        cases h₂ with
        | @step _ w₂ _ hb₀ hstep₂ hrest₂ =>
          have hw₁_snd : w₁.2 = k₀ + 1 := hstep₁.snd_eq
          have hw₂_snd : w₂.2 = k₀ + 1 := hstep₂.snd_eq
          have hw₁_le : w₁.1 ≤ a₀ + 1 := by rcases hstep₁ with rfl | rfl <;> omega
          have hw₂_ge : b₀ - 1 ≤ w₂.1 := by rcases hstep₂ with rfl | rfl <;> omega
          have heven' : Even (w₁.1 - w₂.1) := by
            rcases hstep₁ with rfl | rfl <;> rcases hstep₂ with rfl | rfl
            · simpa [sub_eq_add_neg, add_assoc] using heven
            · have : (a₀ + 1) - (b₀ - 1) = (a₀ - b₀) + 2 := by ring
              rw [this]; exact heven.add even_two
            · have : (a₀ - 1) - (b₀ + 1) = (a₀ - b₀) - 2 := by ring
              obtain ⟨t, ht⟩ := heven; exact ⟨t - 1, by omega⟩
            · simpa [sub_eq_add_neg, add_assoc] using heven
          have hr₁ : HasParityOpenPath U (w₁.1, k₀ + 1) (a₁, k₀ + 1 + d) := by
            have heq1 : w₁ = (w₁.1, k₀ + 1) := Prod.ext rfl hw₁_snd
            have heq2 : k₀ + (d + 1) = k₀ + 1 + d := by omega
            rwa [← heq1, ← heq2]
          have hr₂ : HasParityOpenPath U (w₂.1, k₀ + 1) (b₁, k₀ + 1 + d) := by
            have heq1 : w₂ = (w₂.1, k₀ + 1) := Prod.ext rfl hw₂_snd
            have heq2 : k₀ + (d + 1) = k₀ + 1 + d := by omega
            rwa [← heq1, ← heq2]
          have hcross := ih (by omega) heven' hr₁ hr₂ (by omega)
          have heq1 : w₁ = (w₁.1, k₀ + 1) := Prod.ext rfl hw₁_snd
          have heq2 : k₀ + (d + 1) = k₀ + 1 + d := by omega
          exact .step ha₀ hstep₁ (by rwa [heq1, heq2])

/-- **Symmetric crossing at $m = 0$**: if an open parity path goes from $(0, 0)$ to $(a, 2n)$ with
$a \ge 0$ and another goes from $(b, 0)$ to $(0, 2n)$ with $b \ge 0$, then they cross, yielding an
open parity path from $(0, 0)$ to $(0, 2n)$. -/
theorem hasParityOpenPath_crossing_of_nonneg {U : ℤ × ℕ → Bool} {n : ℕ} {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : HasParityOpenPath U (0, 0) (a, 2 * n))
    (h₂ : HasParityOpenPath U (b, 0) (0, 2 * n)) :
    HasParityOpenPath U (0, 0) (0, 2 * n) := by
  have heven : Even (0 - b) := by
    have hp := h₂.parityLattice_iff.mpr ⟨(n : ℤ), by simp; ring⟩
    simp only [parityLattice_iff, Nat.cast_zero, add_zero] at hp
    obtain ⟨t, ht⟩ := hp
    exact ⟨-t, by omega⟩
  exact hasParityOpenPath_crossing hb ha heven h₁ h₂

end ParityLatticeGeometry

/-! ### Row-wise 1-dependent oriented percolation on the parity lattice -/

section RowWiseOneDependentPercolation

/-- Row-wise $1$-dependence along parity steps on $\mathbb{Z} \times \mathbb{N}$: rows
$k \in \mathbb{N}$ are mutually independent under $\mu$, and within each row $k$ along any
parity-step arithmetic progression $m_j = m_0 + 2 j$, $U(m_0 + 2 j, k)$ is independent of the
lag-separated prefix $(U(m_0 + 2 i, k))_{i < j - 1}$. -/
def IsRowwiseOneDependentParity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : ℤ × ℕ → Ω → Bool) : Prop :=
  iIndepFun (fun k ω (m : ℤ) ↦ U (m, k) ω) μ ∧
  ∀ (k : ℕ) (m₀ : ℤ) (j : ℕ),
    IndepFun (U (m₀ + 2 * (j : ℤ), k))
      (fun ω (i : Fin (j - 1)) ↦ U (m₀ + 2 * (i.val : ℤ), k) ω) μ

/-- Definitional expansion of `IsRowwiseOneDependentParity`. -/
theorem isRowwiseOneDependentParity_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : ℤ × ℕ → Ω → Bool) :
    IsRowwiseOneDependentParity μ U ↔
      iIndepFun (fun k ω (m : ℤ) ↦ U (m, k) ω) μ ∧
      ∀ (k : ℕ) (m₀ : ℤ) (j : ℕ),
        IndepFun (U (m₀ + 2 * (j : ℤ), k))
          (fun ω (i : Fin (j - 1)) ↦ U (m₀ + 2 * (i.val : ℤ), k) ω) μ :=
  Iff.rfl

/-- Characterization of `IsRowwiseOneDependentParity` matching the finite-prefix subtype condition
$i + 1 < j$ along every arithmetic progression $m_0 + 2 j$. -/
theorem isRowwiseOneDependentParity_iff_subtype {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : ℤ × ℕ → Ω → Bool) :
    IsRowwiseOneDependentParity μ U ↔
      iIndepFun (fun k ω (m : ℤ) ↦ U (m, k) ω) μ ∧
      ∀ (k : ℕ) (m₀ : ℤ) (N : ℕ) (j : Fin (N + 1)),
        IndepFun (U (m₀ + 2 * (j.val : ℤ), k))
          (fun ω (i : {i : Fin (N + 1) // i.val + 1 < j.val}) ↦
            U (m₀ + 2 * (i.val.val : ℤ), k) ω) μ := by
  refine and_congr_right fun _ ↦ ⟨fun h k m₀ N j ↦ ?_, fun h k m₀ j ↦ ?_⟩
  · have hcomp : (fun ω (i : {i : Fin (N + 1) // i.val + 1 < j.val}) ↦
        U (m₀ + 2 * (i.val.val : ℤ), k) ω) =
        (fun (f : Fin (j.val - 1) → Bool) (i : {i : Fin (N + 1) // i.val + 1 < j.val}) ↦
          f ⟨i.val.val, by have := i.property; omega⟩) ∘
          (fun ω (i : Fin (j.val - 1)) ↦ U (m₀ + 2 * (i.val : ℤ), k) ω) := rfl
    rw [hcomp]
    exact (h k m₀ j.val).comp measurable_id (measurable_of_countable _)
  · have hj := h k m₀ j ⟨j, Nat.lt_succ_self j⟩
    have hcomp : (fun ω (i : Fin (j - 1)) ↦ U (m₀ + 2 * (i.val : ℤ), k) ω) =
        (fun (f : {i : Fin (j + 1) // i.val + 1 < j} → Bool) (i : Fin (j - 1)) ↦
          f ⟨⟨i.val, Nat.lt_trans (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le j 1))
            (Nat.lt_succ_self j)⟩, by
              have hi : i.val < j - 1 := i.isLt
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) (by omega)⟩) ∘
          (fun ω (i : {i : Fin (j + 1) // i.val + 1 < j}) ↦
            U (m₀ + 2 * (i.val.val : ℤ), k) ω) := rfl
    rw [hcomp]
    exact hj.comp measurable_id (measurable_of_countable _)

/-- Extracting `IsOneDependentPrefix` on any finite parity arithmetic progression within row `k`. -/
theorem IsRowwiseOneDependentParity.isOneDependentPrefix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℤ × ℕ → Ω → Bool} (hU : IsRowwiseOneDependentParity μ U)
    (k : ℕ) (m₀ : ℤ) (N : ℕ) :
    IsOneDependentPrefix μ (fun (j : Fin (N + 1)) ω ↦ U (m₀ + 2 * (j.val : ℤ), k) ω) :=
  (isOneDependentPrefix_def _ _).mpr fun j ↦ hU.2 k m₀ j.val

/-- Finite parity cone $\{(m, k) \in \mathbb{Z} \times \mathbb{N} \mid \mathrm{Even}(m + k),\,
k \le 2 n,\, |m| \le k\}$. -/
@[expose] def parityCone (n : ℕ) : Set (ℤ × ℕ) :=
  {z | ParityLattice z.1 (z.2 : ℤ) ∧ z.2 ≤ 2 * n ∧ |z.1| ≤ (z.2 : ℤ)}

/-- Definitional expansion of `parityCone`. -/
theorem parityCone_def (n : ℕ) :
    parityCone n = {z | ParityLattice z.1 (z.2 : ℤ) ∧ z.2 ≤ 2 * n ∧ |z.1| ≤ (z.2 : ℤ)} := rfl

/-- Membership characterization for `parityCone n`. -/
@[simp, grind =]
theorem mem_parityCone_iff {n : ℕ} {z : ℤ × ℕ} :
    z ∈ parityCone n ↔ ParityLattice z.1 (z.2 : ℤ) ∧ z.2 ≤ 2 * n ∧ |z.1| ≤ (z.2 : ℤ) :=
  Iff.rfl

private def boxRowStart (n : ℕ) (k : Fin (2 * n + 1)) : ℤ :=
  -(2 * (n : ℤ)) + ((k.val % 2 : ℕ) : ℤ)

private def boxSite (n : ℕ) (k j : Fin (2 * n + 1)) : ℤ × ℕ :=
  (boxRowStart n k + 2 * (j.val : ℤ), k.val)

private lemma boxSite_injective (n : ℕ) :
    Function.Injective (fun p : Fin (2 * n + 1) × Fin (2 * n + 1) ↦ boxSite n p.1 p.2) := by
  intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  simp only [boxSite, Prod.mk.injEq] at h
  obtain rfl : k₁ = k₂ := Fin.ext h.2
  have h1 : (j₁.val : ℤ) = (j₂.val : ℤ) := by linarith [h.1]
  exact Prod.ext rfl (Fin.ext (Int.ofNat.inj h1))

private lemma boxSite_rev_fst (n : ℕ) (k j : Fin (2 * n + 1)) :
    boxSite n (Fin.rev k) j = ((boxSite n k j).1, 2 * n - k.val) := by
  simp only [boxSite, boxRowStart, Fin.val_rev, Prod.mk.injEq]
  have hk_le : k.val ≤ 2 * n := by omega
  have hmod : (2 * n + 1 - (k.val + 1)) % 2 = k.val % 2 := by omega
  exact ⟨by rw [hmod], by omega⟩

private lemma exists_boxSite_of_parity_bound (n : ℕ) {m : ℤ} {k : ℕ}
    (hp : ParityLattice m (k : ℤ)) (hk : k ≤ 2 * n) (hm : |m| ≤ (2 * n : ℤ)) :
    ∃ p : Fin (2 * n + 1) × Fin (2 * n + 1), boxSite n p.1 p.2 = (m, k) := by
  obtain ⟨t, ht⟩ := hp
  have hm_bd : -(2 * (n : ℤ)) ≤ m ∧ m ≤ 2 * (n : ℤ) := abs_le.mp hm
  let d : ℤ := m + 2 * (n : ℤ) - ((k % 2 : ℕ) : ℤ)
  have hd_even : d % 2 = 0 := by dsimp [d]; omega
  have hd_bounds : 0 ≤ d / 2 ∧ d / 2 < (2 * n + 1 : ℤ) := by dsimp [d]; omega
  refine ⟨(⟨k, by omega⟩, ⟨(d / 2).toNat, by omega⟩), ?_⟩
  simp only [boxSite, boxRowStart, Prod.mk.injEq]
  refine ⟨?_, trivial⟩
  have hcoe : (((d / 2).toNat : ℕ) : ℤ) = d / 2 := Int.toNat_of_nonneg hd_bounds.1
  rw [hcoe]
  dsimp [d] at hd_even hd_bounds ⊢
  omega

private noncomputable def extendBox (n : ℕ)
    (ξ : Fin (2 * n + 1) × Fin (2 * n + 1) → Bool) : ℤ × ℕ → Bool := by
  classical
  exact fun z ↦ if h : ∃ p, boxSite n p.1 p.2 = z then ξ (Classical.choose h) else false

private lemma extendBox_mono (n : ℕ) : Monotone (extendBox n) := by
  classical
  intro ξ₁ ξ₂ hle z
  dsimp only [extendBox]
  split_ifs with h
  · exact hle (Classical.choose h)
  · exact le_rfl

private lemma extendBox_boxSite (n : ℕ) (ξ : Fin (2 * n + 1) × Fin (2 * n + 1) → Bool)
    (p : Fin (2 * n + 1) × Fin (2 * n + 1)) :
    extendBox n ξ (boxSite n p.1 p.2) = ξ p := by
  classical
  dsimp only [extendBox]
  have h : ∃ q : Fin (2 * n + 1) × Fin (2 * n + 1), boxSite n q.1 q.2 = boxSite n p.1 p.2 :=
    ⟨p, rfl⟩
  rw [dite_eq_left h]
  congr 1
  exact boxSite_injective n (Classical.choose_spec h)

private lemma extendBox_le_of_eq (n : ℕ) {U : ℤ × ℕ → Bool}
    {ξ : Fin (2 * n + 1) × Fin (2 * n + 1) → Bool}
    (hξ : ∀ p, ξ p ≤ U (boxSite n p.1 p.2)) :
    extendBox n ξ ≤ U := by
  classical
  intro z
  dsimp only [extendBox]
  split_ifs with h
  · have hsp : boxSite n (Classical.choose h).1 (Classical.choose h).2 = z :=
      Classical.choose_spec h
    have hle := hξ (Classical.choose h)
    rwa [hsp] at hle
  · exact Bool.false_le _

private lemma extendBox_rev_apply (n : ℕ) (ξ : Fin (2 * n + 1) × Fin (2 * n + 1) → Bool)
    {m : ℤ} {k : ℕ} (hk : k ≤ 2 * n) :
    extendBox n (fun p ↦ ξ (Fin.rev p.1, p.2)) (m, 2 * n - k) = extendBox n ξ (m, k) := by
  classical
  dsimp only [extendBox]
  have heq : (∃ p : Fin (2 * n + 1) × Fin (2 * n + 1), boxSite n p.1 p.2 = (m, 2 * n - k)) ↔
      (∃ p : Fin (2 * n + 1) × Fin (2 * n + 1), boxSite n p.1 p.2 = (m, k)) := by
    constructor
    · rintro ⟨⟨k', j'⟩, h⟩
      refine ⟨(Fin.rev k', j'), ?_⟩
      rw [boxSite_rev_fst, h]
      have hk'_le : k'.val ≤ 2 * n := by omega
      have hsnd : 2 * n - k = k'.val := (Prod.mk.inj h).2.symm
      exact Prod.ext rfl (by omega)
    · rintro ⟨⟨k', j'⟩, h⟩
      refine ⟨(Fin.rev k', j'), ?_⟩
      rw [boxSite_rev_fst, h]
      have hk'_le : k'.val ≤ 2 * n := by omega
      have hsnd : k = k'.val := (Prod.mk.inj h).2.symm
      exact Prod.ext rfl (by omega)
  by_cases h1 : ∃ p : Fin (2 * n + 1) × Fin (2 * n + 1), boxSite n p.1 p.2 = (m, 2 * n - k)
  · have h2 := heq.mp h1
    rw [dite_eq_left h1, dite_eq_left h2]
    have hch : boxSite n (Fin.rev (Classical.choose h1).1) (Classical.choose h1).2 = (m, k) := by
      rw [boxSite_rev_fst, Classical.choose_spec h1]
      have hk1_le : (Classical.choose h1).1.val ≤ 2 * n := by omega
      have hsnd : 2 * n - k = (Classical.choose h1).1.val :=
        (Prod.mk.inj (Classical.choose_spec h1)).2.symm
      exact Prod.ext rfl (by omega)
    have hinv : (Fin.rev (Classical.choose h1).1, (Classical.choose h1).2) = Classical.choose h2 :=
      boxSite_injective n (hch.trans (Classical.choose_spec h2).symm)
    rw [← hinv]
  · have h2 : ¬∃ p : Fin (2 * n + 1) × Fin (2 * n + 1), boxSite n p.1 p.2 = (m, k) :=
      fun h ↦ h1 (heq.mpr h)
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma hasParityOpenPath_extendBox_rev (n : ℕ)
    (ξ : Fin (2 * n + 1) × Fin (2 * n + 1) → Bool) {a : ℤ} :
    HasParityOpenPath (extendBox n ξ) (0, 0) (a, 2 * n) →
      HasParityOpenPath (extendBox n (fun p ↦ ξ (Fin.rev p.1, p.2))) (a, 0) (0, 2 * n) := by
  intro h
  let ξ' := fun p : Fin (2 * n + 1) × Fin (2 * n + 1) ↦ ξ (Fin.rev p.1, p.2)
  have hrev_gen : ∀ u v : ℤ × ℕ, v.2 ≤ 2 * n →
      HasParityOpenPath (extendBox n ξ) u v →
        HasParityOpenPath (extendBox n ξ') (v.1, 2 * n - v.2) (u.1, 2 * n - u.2) := by
    intro u v hv hpath
    induction hpath with
    | @refl z hz =>
      refine .refl ?_
      rw [show ξ' = fun p ↦ ξ (Fin.rev p.1, p.2) from rfl, extendBox_rev_apply n ξ hv]
      exact hz
    | @step x y z hx hxy hrest ih =>
      have hy_le : y.2 ≤ 2 * n := hrest.le_snd.trans hv
      have hx_le : x.2 ≤ 2 * n := by rw [hxy.snd_eq] at hy_le; omega
      have hstep_rev : ParityStep (y.1, 2 * n - y.2) (x.1, 2 * n - x.2) := by
        rcases hxy with rfl | rfl
        · exact .inr (Prod.ext (by ring) (by omega))
        · exact .inl (Prod.ext (by ring) (by omega))
      have hx_open : extendBox n ξ' (x.1, 2 * n - x.2) = true := by
        rw [show ξ' = fun p ↦ ξ (Fin.rev p.1, p.2) from rfl, extendBox_rev_apply n ξ hx_le]
        exact hx
      exact (ih hv).snoc hstep_rev hx_open
  simpa using hrev_gen (0, 0) (a, 2 * n) le_rfl h

private def embedFwd (n : ℕ) (p : Fin (2 * n + 1) × Fin (2 * n + 1)) : ℕ × ℕ :=
  let z := boxSite n p.1 p.2
  if |z.1| ≤ (z.2 : ℤ) then
    ((((z.2 : ℤ) + z.1) / 2).toNat, (((z.2 : ℤ) - z.1) / 2).toNat)
  else
    (2 * n + 1 + p.1.val, p.2.val)

private lemma boxSite_parity (n : ℕ) (k j : Fin (2 * n + 1)) :
    Even ((boxSite n k j).1 + ((boxSite n k j).2 : ℤ)) := by
  simp only [boxSite, boxRowStart]
  have hmod : ((k.val : ℤ) - ((k.val % 2 : ℕ) : ℤ)) % 2 = 0 := by omega
  refine ⟨(j.val : ℤ) - (n : ℤ) + ((k.val : ℤ) + ((k.val % 2 : ℕ) : ℤ)) / 2, ?_⟩
  omega

private lemma quadToParity_embedFwd_of_le (n : ℕ) (p : Fin (2 * n + 1) × Fin (2 * n + 1))
    (h : |(boxSite n p.1 p.2).1| ≤ ((boxSite n p.1 p.2).2 : ℤ)) :
    quadToParity (embedFwd n p) = boxSite n p.1 p.2 := by
  have hpar := boxSite_parity n p.1 p.2
  obtain ⟨t, ht⟩ := hpar
  have hbd := abs_le.mp h
  dsimp only [embedFwd]
  rw [ite_eq_left h]
  simp only [quadToParity_def]
  have hz1 : ((boxSite n p.1 p.2).2 : ℤ) + (boxSite n p.1 p.2).1 = 2 * t := by omega
  have hz2 : ((boxSite n p.1 p.2).2 : ℤ) - (boxSite n p.1 p.2).1 =
      2 * (((boxSite n p.1 p.2).2 : ℤ) - t) := by omega
  rw [hz1, hz2]
  have ht1 : 0 ≤ t := by omega
  have ht2 : 0 ≤ ((boxSite n p.1 p.2).2 : ℤ) - t := by omega
  have hdiv1 : (2 * t / 2).toNat = t.toNat := by omega
  have hdiv2 : (2 * (((boxSite n p.1 p.2).2 : ℤ) - t) / 2).toNat =
      (((boxSite n p.1 p.2).2 : ℤ) - t).toNat := by omega
  rw [hdiv1, hdiv2]
  have hcoe1 : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht1
  have hcoe2 : ((((boxSite n p.1 p.2).2 : ℤ) - t).toNat : ℤ) =
      ((boxSite n p.1 p.2).2 : ℤ) - t := Int.toNat_of_nonneg ht2
  exact Prod.ext (by omega) (by omega)

private lemma embedFwd_injective (n : ℕ) : Function.Injective (embedFwd n) := by
  intro p₁ p₂ heq
  by_cases h1 : |(boxSite n p₁.1 p₁.2).1| ≤ ((boxSite n p₁.1 p₁.2).2 : ℤ) <;>
    by_cases h2 : |(boxSite n p₂.1 p₂.2).1| ≤ ((boxSite n p₂.1 p₂.2).2 : ℤ)
  · have hq := congrArg quadToParity heq
    rw [quadToParity_embedFwd_of_le n p₁ h1, quadToParity_embedFwd_of_le n p₂ h2] at hq
    exact boxSite_injective n hq
  · have hsum1 : (embedFwd n p₁).1 + (embedFwd n p₁).2 ≤ 2 * n := by
      have hq := congrArg Prod.snd (quadToParity_embedFwd_of_le n p₁ h1)
      have hq_snd : (quadToParity (embedFwd n p₁)).2 =
          (embedFwd n p₁).1 + (embedFwd n p₁).2 := rfl
      have hbox_snd : (boxSite n p₁.1 p₁.2).2 = p₁.1.val := rfl
      have hlt : p₁.1.val ≤ 2 * n := Nat.lt_succ_iff.mp p₁.1.isLt
      omega
    have hsum2 : 2 * n + 1 ≤ (embedFwd n p₂).1 + (embedFwd n p₂).2 := by
      have hdef : embedFwd n p₂ = (2 * n + 1 + p₂.1.val, p₂.2.val) := by
        dsimp only [embedFwd]; rw [ite_eq_right h2]
      rw [hdef]; omega
    have hsum_eq := congrArg (fun z : ℕ × ℕ ↦ z.1 + z.2) heq
    omega
  · have hsum1 : 2 * n + 1 ≤ (embedFwd n p₁).1 + (embedFwd n p₁).2 := by
      have hdef : embedFwd n p₁ = (2 * n + 1 + p₁.1.val, p₁.2.val) := by
        dsimp only [embedFwd]; rw [ite_eq_right h1]
      rw [hdef]; omega
    have hsum2 : (embedFwd n p₂).1 + (embedFwd n p₂).2 ≤ 2 * n := by
      have hq := congrArg Prod.snd (quadToParity_embedFwd_of_le n p₂ h2)
      have hq_snd : (quadToParity (embedFwd n p₂)).2 =
          (embedFwd n p₂).1 + (embedFwd n p₂).2 := rfl
      have hbox_snd : (boxSite n p₂.1 p₂.2).2 = p₂.1.val := rfl
      have hlt : p₂.1.val ≤ 2 * n := Nat.lt_succ_iff.mp p₂.1.isLt
      omega
    have hsum_eq := congrArg (fun z : ℕ × ℕ ↦ z.1 + z.2) heq
    omega
  · dsimp only [embedFwd] at heq
    rw [ite_eq_right h1, ite_eq_right h2, Prod.mk.injEq] at heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq.2)

private lemma extendBox_embedFwd_quadToParity (n : ℕ) (ω : (ℕ × ℕ) → Bool)
    {x : ℕ × ℕ} (hx : x.1 + x.2 ≤ 2 * n) :
    extendBox n (fun p ↦ ω (embedFwd n p)) (quadToParity x) = ω x := by
  have hpar := parityLattice_quadToParity x
  have hbd : |(quadToParity x).1| ≤ (2 * n : ℤ) := by
    have := abs_fst_quadToParity_le x
    simp only [quadToParity_def] at this ⊢
    omega
  obtain ⟨p, hp⟩ := exists_boxSite_of_parity_bound n hpar (by simp [quadToParity_def]; omega) hbd
  change extendBox n (fun p ↦ ω (embedFwd n p)) (quadToParity x) = ω x
  have hbox : extendBox n (fun p ↦ ω (embedFwd n p)) (boxSite n p.1 p.2) =
      ω (embedFwd n p) := extendBox_boxSite n _ p
  rw [hp] at hbox
  rw [hbox]
  congr 1
  have hp_le : |(boxSite n p.1 p.2).1| ≤ ((boxSite n p.1 p.2).2 : ℤ) := by
    rw [hp]
    exact abs_fst_quadToParity_le x
  exact quadToParity_injective ((quadToParity_embedFwd_of_le n p hp_le).trans hp)

/-- **Finite-cone $1$-dependent coupling**: given a row-wise $1$-dependent field
$U : \mathbb{Z} \times \mathbb{N} \to \Omega \to \mathrm{Bool}$ and $q \in [1/2, 1]$ with
$\mu\{U(m, k) = \mathrm{false}\} \le (1 - q)^2$ everywhere, for every $n \in \mathbb{N}$ there
exists a measurable coupling $W$ on the enlarged probability space
$\Omega \times (\mathrm{Fin}\,(2n + 1) \to \mathrm{Fin}\,(2n + 1) \to \mathbb{R})$ satisfying
$W(p)(z) \le U(z)(p.1)$ everywhere and having exact law `bernoulliHomMeasure (parityCone n) q`. -/
theorem exists_parityCone_bernoulliHomMeasure_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℤ × ℕ → Ω → Bool) (hU_meas : ∀ z, Measurable (U z))
    (hU_indep : IsRowwiseOneDependentParity μ U)
    {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ m k, μ.real {ω | U (m, k) ω = false} ≤ (1 - (q : ℝ)) ^ 2)
    (n : ℕ) :
    ∃ W : (Ω × (Fin (2 * n + 1) → Fin (2 * n + 1) → ℝ)) → parityCone n → Bool,
      Measurable W ∧
      (∀ p (z : parityCone n), W p z ≤ U z.val p.1) ∧
      HasLaw W (bernoulliHomMeasure (parityCone n) q)
        (μ.prod (Measure.pi fun _ : Fin (2 * n + 1) ↦
          Measure.pi fun _ : Fin (2 * n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitUniform
  let X : Fin (2 * n + 1) → Fin (2 * n + 1) → Ω → Bool :=
    fun k j ω ↦ U (boxSite n k j) ω
  have hX_meas : ∀ k j, Measurable (X k j) := fun k j ↦ hU_meas (boxSite n k j)
  have hX_rows : iIndepFun (fun k ω j ↦ X k j ω) μ := by
    have hcomp : (fun (k : Fin (2 * n + 1)) ω (j : Fin (2 * n + 1)) ↦ X k j ω) =
        fun k ↦ (fun (f : ℤ → Bool) j ↦ f (boxRowStart n k + 2 * (j.val : ℤ))) ∘
          (fun ω (m : ℤ) ↦ U (m, k.val) ω) := rfl
    rw [hcomp]
    exact (hU_indep.1.precomp Fin.val_injective).comp _ fun k ↦
      Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hX_row_indep : ∀ k, IsOneDependentPrefix μ (X k) := fun k ↦
    hU_indep.isOneDependentPrefix k.val (boxRowStart n k) (2 * n)
  obtain ⟨Y, hY_meas, hY_le, hY_law⟩ := exists_bernoulliHomMeasure_rowwise_coupling μ X hX_meas
    hX_rows hX_row_indep hq (fun _ _ ↦ hle _ _)
  let μ' := μ.prod (Measure.pi fun _ : Fin (2 * n + 1) ↦
    Measure.pi fun _ : Fin (2 * n + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
  let toBox : parityCone n → Fin (2 * n + 1) × Fin (2 * n + 1) := fun z ↦
    Classical.choose (exists_boxSite_of_parity_bound n
      (mem_parityCone_iff.mp z.property).1 (mem_parityCone_iff.mp z.property).2.1
      (by have := (mem_parityCone_iff.mp z.property).2.2; have :=
          (mem_parityCone_iff.mp z.property).2.1; omega))
  have htoBox_spec : ∀ z : parityCone n, boxSite n (toBox z).1 (toBox z).2 = z.val :=
    fun z ↦ Classical.choose_spec (exists_boxSite_of_parity_bound n
      (mem_parityCone_iff.mp z.property).1 (mem_parityCone_iff.mp z.property).2.1
      (by have := (mem_parityCone_iff.mp z.property).2.2; have :=
          (mem_parityCone_iff.mp z.property).2.1; omega))
  have htoBox_inj : Function.Injective toBox := by
    intro z₁ z₂ h
    ext1
    have h1 := htoBox_spec z₁
    have h2 := htoBox_spec z₂
    rw [h] at h1
    exact h1.symm.trans h2
  let W : (Ω × (Fin (2 * n + 1) → Fin (2 * n + 1) → ℝ)) → parityCone n → Bool :=
    fun p z ↦ Y (toBox z).1 (toBox z).2 p
  have hW_meas : Measurable W := Measurable.of_eval fun z ↦ hY_meas (toBox z).1 (toBox z).2
  have hW_le : ∀ p (z : parityCone n), W p z ≤ U z.val p.1 := fun p z ↦ by
    simpa only [X, htoBox_spec z] using hY_le (toBox z).1 (toBox z).2 p
  let restr : (Fin (2 * n + 1) × Fin (2 * n + 1) → Bool) → parityCone n → Bool :=
    fun ξ z ↦ ξ (toBox z)
  have hmap : (bernoulliHomMeasure (Fin (2 * n + 1) × Fin (2 * n + 1)) q).map restr =
      bernoulliHomMeasure (parityCone n) q := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj htoBox_inj
  have hW_law : HasLaw W (bernoulliHomMeasure (parityCone n) q) μ' := by
    rw [show W = restr ∘ (fun p (rj : Fin (2 * n + 1) × Fin (2 * n + 1)) ↦ Y rj.1 rj.2 p) from rfl,
      ← hmap]
    exact (hasLaw_map (measurable_of_countable _).aemeasurable).comp hY_law
  exact ⟨W, hW_meas, hW_le, hW_law⟩

private lemma measurableSet_hasOpenOrientedPath (u v : ℕ × ℕ) :
    MeasurableSet {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω u v} := by
  have hstep : ∀ {ω : (ℕ × ℕ) → Bool} {a b : ℕ × ℕ},
      HasOpenOrientedPath ω a b ↔
        (a = b ∧ ω a = true) ∨
        (ω a = true ∧ (HasOpenOrientedPath ω (a.1 + 1, a.2) b ∨
          HasOpenOrientedPath ω (a.1, a.2 + 1) b)) := by
    intro ω a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | refl ha => exact .inl ⟨rfl, ha⟩
      | step ha hs hr =>
        rcases hs with rfl | rfl <;> [exact .inr ⟨ha, .inl hr⟩; exact .inr ⟨ha, .inr hr⟩]
    · rcases h with ⟨rfl, ha⟩ | ⟨ha, h | h⟩
      · exact .refl ha
      · exact .step ha (.inl rfl) h
      · exact .step ha (.inr rfl) h
  have hgen : ∀ (d : ℕ) (a : ℕ × ℕ), v.1 + v.2 - (a.1 + a.2) ≤ d →
      MeasurableSet {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω a v} := by
    intro d
    induction d with
    | zero =>
      intro a hd
      by_cases hav : a = v
      · subst hav
        have heq : {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω a a} = {ω | ω a = true} := by
          ext ω; exact ⟨fun h ↦ h.start_true, fun h ↦ .refl h⟩
        rw [heq]; exact (measurableSet_singleton true).preimage (measurable_pi_apply a)
      · have heq : {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω a v} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          rcases hstep.mp h with ⟨rfl, _⟩ | ⟨_, h1 | h2⟩
          · exact hav rfl
          · have := h1.le_fst; have := h1.le_snd; dsimp at *; omega
          · have := h2.le_fst; have := h2.le_snd; dsimp at *; omega
        rw [heq]; exact MeasurableSet.empty
    | succ d ih =>
      intro a hd
      by_cases hav : a.1 + a.2 ≤ v.1 + v.2
      · have heq : {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω a v} =
            ({ω | a = v} ∩ {ω | ω a = true}) ∪
            ({ω | ω a = true} ∩
              ({ω | HasOpenOrientedPath ω (a.1 + 1, a.2) v} ∪
               {ω | HasOpenOrientedPath ω (a.1, a.2 + 1) v})) := by
          ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; exact hstep
        rw [heq]
        have hmU : MeasurableSet {ω : (ℕ × ℕ) → Bool | ω a = true} :=
          (measurableSet_singleton true).preimage (measurable_pi_apply a)
        have hm_eq : MeasurableSet {ω : (ℕ × ℕ) → Bool | a = v} := by
          by_cases h : a = v <;> simp [h]
        exact (hm_eq.inter hmU).union (hmU.inter
          ((ih (a.1 + 1, a.2) (by dsimp; omega)).union (ih (a.1, a.2 + 1) (by dsimp; omega))))
      · have heq : {ω : (ℕ × ℕ) → Bool | HasOpenOrientedPath ω a v} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; have := h.le_fst; have := h.le_snd; omega
        rw [heq]; exact MeasurableSet.empty
  exact hgen (v.1 + v.2 - (u.1 + u.2)) u le_rfl

private lemma orientedQuadMeasure_real_rightLevel_ge (q : unitInterval) (n : ℕ) :
    orientedTheta q / 2 ≤
      (orientedQuadMeasure q).real
        {ω : (ℕ × ℕ) → Bool |
          ∃ v : ℕ × ℕ, v.1 + v.2 = 2 * n ∧ v.2 ≤ v.1 ∧ HasOpenOrientedPath ω (0, 0) v} := by
  let E_R : Set ((ℕ × ℕ) → Bool) :=
    {ω | ∃ v : ℕ × ℕ, v.1 + v.2 = 2 * n ∧ v.2 ≤ v.1 ∧ HasOpenOrientedPath ω (0, 0) v}
  let E_L : Set ((ℕ × ℕ) → Bool) :=
    {ω | ∃ v : ℕ × ℕ, v.1 + v.2 = 2 * n ∧ v.1 ≤ v.2 ∧ HasOpenOrientedPath ω (0, 0) v}
  have hE_R_eq : E_R = ⋃ v ∈ (orientedLevelFinset (2 * n)).filter (fun v ↦ v.2 ≤ v.1),
      {ω | HasOpenOrientedPath ω (0, 0) v} := by
    ext ω
    simp only [E_R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      mem_orientedLevelFinset_iff]
    exact ⟨fun ⟨v, hv1, hv2, hp⟩ ↦ ⟨v, ⟨hv1, hv2⟩, hp⟩,
      fun ⟨v, ⟨hv1, hv2⟩, hp⟩ ↦ ⟨v, hv1, hv2, hp⟩⟩
  have hE_L_eq : E_L = ⋃ v ∈ (orientedLevelFinset (2 * n)).filter (fun v ↦ v.1 ≤ v.2),
      {ω | HasOpenOrientedPath ω (0, 0) v} := by
    ext ω
    simp only [E_L, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      mem_orientedLevelFinset_iff]
    exact ⟨fun ⟨v, hv1, hv2, hp⟩ ↦ ⟨v, ⟨hv1, hv2⟩, hp⟩,
      fun ⟨v, ⟨hv1, hv2⟩, hp⟩ ↦ ⟨v, hv1, hv2, hp⟩⟩
  have hmE_R : MeasurableSet E_R := by
    rw [hE_R_eq]
    exact Finset.measurableSet_biUnion _ fun v _ ↦ measurableSet_hasOpenOrientedPath (0, 0) v
  have hmE_L : MeasurableSet E_L := by
    rw [hE_L_eq]
    exact Finset.measurableSet_biUnion _ fun v _ ↦ measurableSet_hasOpenOrientedPath (0, 0) v
  let swapEqv : ((ℕ × ℕ) → Bool) ≃ᵐ ((ℕ × ℕ) → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.prodComm ℕ ℕ)
  have hswap_mp : (orientedQuadMeasure q).map swapEqv = orientedQuadMeasure q := by
    rw [orientedQuadMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ q) (Equiv.prodComm ℕ ℕ)
  have hswap_apply : ∀ ω x, swapEqv ω x = ω (x.2, x.1) := fun _ _ ↦ rfl
  have hswap_path : ∀ ω u v,
      HasOpenOrientedPath (swapEqv ω) u v ↔ HasOpenOrientedPath ω (u.2, u.1) (v.2, v.1) := by
    intro ω u v
    constructor
    · intro h
      induction h with
      | refl hu => exact .refl hu
      | @step a w b ha hs _ ih =>
        refine .step ha ?_ ih
        rcases hs with rfl | rfl
        · exact .inr rfl
        · exact .inl rfl
    · suffices ∀ a b, HasOpenOrientedPath ω a b →
          HasOpenOrientedPath (swapEqv ω) (a.2, a.1) (b.2, b.1) from
        fun h ↦ this (u.2, u.1) (v.2, v.1) h
      intro a b h
      induction h with
      | refl ha => exact .refl (by simp [hswap_apply, ha])
      | @step c w d hc hs _ ih =>
        refine .step (by simp [hswap_apply, hc]) ?_ ih
        rcases hs with rfl | rfl
        · exact .inr rfl
        · exact .inl rfl
  have hpre_swap : swapEqv ⁻¹' E_R = E_L := by
    ext ω
    simp only [Set.mem_preimage, E_R, E_L, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv1, hv2, hp⟩
      exact ⟨(v.2, v.1), by omega, hv2, (hswap_path ω (0, 0) v).mp hp⟩
    · rintro ⟨v, hv1, hv2, hp⟩
      exact ⟨(v.2, v.1), by omega, hv2, (hswap_path ω (0, 0) (v.2, v.1)).mpr (by simpa using hp)⟩
  have hsymm : (orientedQuadMeasure q).real E_L = (orientedQuadMeasure q).real E_R := by
    rw [← hpre_swap, measureReal_def, ← Measure.map_apply swapEqv.measurable hmE_R, hswap_mp,
      ← measureReal_def]
  have hcov : orientedLevelEvent (2 * n) ⊆ E_R ∪ E_L := by
    rintro ω ⟨v, hvW, hvn⟩
    rcases le_total v.2 v.1 with h | h
    · exact .inl ⟨v, hvn, h, hvW⟩
    · exact .inr ⟨v, hvn, h, hvW⟩
  have htheta_le : orientedTheta q ≤ (orientedQuadMeasure q).real (orientedLevelEvent (2 * n)) := by
    rw [orientedTheta_def, orientedInfEvent_eq_iInter]
    exact measureReal_mono (Set.iInter_subset orientedLevelEvent (2 * n)) (measure_ne_top _ _)
  have hunion_le : (orientedQuadMeasure q).real (orientedLevelEvent (2 * n)) ≤
      (orientedQuadMeasure q).real E_R + (orientedQuadMeasure q).real E_L :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le E_R E_L)
  linarith

/-- **Supercritical return probability lower bound on the parity lattice**: for any row-wise
$1$-dependent parity field $U$ and $q \in [1/2, 1]$ satisfying
$\mu\{U(m, k) = \mathrm{false}\} \le (1 - q)^2$ everywhere, every even level $2n$ satisfies
$(\theta_{\mathrm{op}}(q) / 2)^2 \le \mu\{\omega \mid \mathrm{HasParityOpenPath}(U(\cdot,
\omega), (0, 0), (0, 2n))\}$. -/
theorem parityReturnProb_ge_of_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℤ × ℕ → Ω → Bool) (hU_meas : ∀ z, Measurable (U z))
    (hU_indep : IsRowwiseOneDependentParity μ U)
    {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ m k, μ.real {ω | U (m, k) ω = false} ≤ (1 - (q : ℝ)) ^ 2)
    (n : ℕ) :
    (orientedTheta q / 2) ^ 2 ≤ μ.real {ω | HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} := by
  let B := Fin (2 * n + 1) × Fin (2 * n + 1)
  let E_right : Set (B → Bool) :=
    {ξ | ∃ a : ℤ, 0 ≤ a ∧ HasParityOpenPath (extendBox n ξ) (0, 0) (a, 2 * n)}
  let E_rev : Set (B → Bool) :=
    {ξ | ∃ b : ℤ, 0 ≤ b ∧ HasParityOpenPath (extendBox n ξ) (b, 0) (0, 2 * n)}
  have hE_right_up : IsUpperSet E_right := fun _ _ hle' ⟨a, ha, hp⟩ ↦
    ⟨a, ha, hp.mono (extendBox_mono n hle')⟩
  have hE_rev_up : IsUpperSet E_rev := fun _ _ hle' ⟨b, hb, hp⟩ ↦
    ⟨b, hb, hp.mono (extendBox_mono n hle')⟩
  have hmE_right : MeasurableSet E_right := Set.Countable.measurableSet (Set.to_countable _)
  have hmE_rev : MeasurableSet E_rev := Set.Countable.measurableSet (Set.to_countable _)
  let E_R : Set ((ℕ × ℕ) → Bool) :=
    {ω | ∃ v : ℕ × ℕ, v.1 + v.2 = 2 * n ∧ v.2 ≤ v.1 ∧ HasOpenOrientedPath ω (0, 0) v}
  have hE_R_sub : E_R ⊆ (fun ω p ↦ ω (embedFwd n p)) ⁻¹' E_right := by
    rintro ω ⟨v, hv1, hv2, hp⟩
    have hpath_parity : HasParityOpenPath (extendBox n (fun p ↦ ω (embedFwd n p)))
        (quadToParity (0, 0)) (quadToParity v) := by
      have hopen_congr : ∀ {a b : ℕ × ℕ}, b.1 + b.2 ≤ 2 * n → HasOpenOrientedPath ω a b →
          HasOpenOrientedPath (fun x ↦ extendBox n (fun p ↦ ω (embedFwd n p)) (quadToParity x))
            a b := by
        intro a b hb hpath
        induction hpath with
        | refl ha => exact .refl (by rw [extendBox_embedFwd_quadToParity n ω hb]; exact ha)
        | @step c w d hc hs hr ih =>
          have hw_le : w.1 + w.2 ≤ 2 * n :=
            (Nat.add_le_add hr.le_fst hr.le_snd).trans hb
          have hc_le : c.1 + c.2 ≤ 2 * n := by have := hs.add_eq; omega
          exact .step (by rw [extendBox_embedFwd_quadToParity n ω hc_le]; exact hc) hs (ih hb)
      exact (hasOpenOrientedPath_iff_hasParityOpenPath _ (0, 0) v).mp
        (hopen_congr (by omega) hp)
    refine ⟨(v.1 : ℤ) - (v.2 : ℤ), by omega, ?_⟩
    have hq0 : quadToParity (0, 0) = (0, 0) := by simp [quadToParity_apply]
    have hqv : quadToParity v = ((v.1 : ℤ) - (v.2 : ℤ), 2 * n) := by
      simp [quadToParity_def, hv1]
    rwa [hq0, hqv] at hpath_parity
  have hmap_fwd : (orientedQuadMeasure q).map (fun ω p ↦ ω (embedFwd n p)) =
      bernoulliHomMeasure B q := by
    rw [orientedQuadMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (embedFwd_injective n)
  have h_right_ge : orientedTheta q / 2 ≤ (bernoulliHomMeasure B q).real E_right := by
    calc orientedTheta q / 2
      _ ≤ (orientedQuadMeasure q).real E_R := orientedQuadMeasure_real_rightLevel_ge q n
      _ ≤ (orientedQuadMeasure q).real ((fun ω p ↦ ω (embedFwd n p)) ⁻¹' E_right) :=
          measureReal_mono hE_R_sub (measure_ne_top _ _)
      _ = (bernoulliHomMeasure B q).real E_right := by
          rw [measureReal_def, ← Measure.map_apply
            (Measurable.of_eval fun p ↦ measurable_pi_apply (embedFwd n p)) hmE_right, hmap_fwd,
            ← measureReal_def]
  let revPerm : B ≃ B := (Fin.revPerm).prodCongr (Equiv.refl _)
  let revEqv : (B → Bool) ≃ᵐ (B → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) revPerm
  have hrev_mp : (bernoulliHomMeasure B q).map revEqv = bernoulliHomMeasure B q := by
    rw [bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ q) revPerm
  have hrev_apply : ∀ ξ p, revEqv ξ p = ξ (Fin.rev p.1, p.2) := by
    intro ξ p
    change (Equiv.piCongrLeft (fun _ ↦ Bool) revPerm) ξ p = ξ (Fin.rev p.1, p.2)
    rw [Equiv.piCongrLeft_apply]
    simp only [eq_rec_constant]
    congr 1
  have hrev_sub : E_right ⊆ revEqv ⁻¹' E_rev := by
    rintro ξ ⟨a, ha, hp⟩
    refine ⟨a, ha, ?_⟩
    have hcongr : extendBox n (revEqv ξ) = extendBox n (fun p ↦ ξ (Fin.rev p.1, p.2)) := by
      congr 1; ext p; exact hrev_apply ξ p
    rw [hcongr]
    exact hasParityOpenPath_extendBox_rev n ξ hp
  have h_rev_ge : orientedTheta q / 2 ≤ (bernoulliHomMeasure B q).real E_rev := by
    calc orientedTheta q / 2
      _ ≤ (bernoulliHomMeasure B q).real E_right := h_right_ge
      _ ≤ (bernoulliHomMeasure B q).real (revEqv ⁻¹' E_rev) :=
          measureReal_mono hrev_sub (measure_ne_top _ _)
      _ = (bernoulliHomMeasure B q).real E_rev := by
          rw [measureReal_def, ← Measure.map_apply revEqv.measurable hmE_rev, hrev_mp,
            ← measureReal_def]
  have h_fkg : (orientedTheta q / 2) ^ 2 ≤ (bernoulliHomMeasure B q).real (E_right ∩ E_rev) := by
    have hnn : 0 ≤ orientedTheta q / 2 := by
      rw [orientedTheta_def]; exact div_nonneg measureReal_nonneg (by norm_num)
    calc (orientedTheta q / 2) ^ 2
      _ = (orientedTheta q / 2) * (orientedTheta q / 2) := sq _
      _ ≤ (bernoulliHomMeasure B q).real E_right * (bernoulliHomMeasure B q).real E_rev :=
          mul_le_mul h_right_ge h_rev_ge hnn measureReal_nonneg
      _ ≤ (bernoulliHomMeasure B q).real (E_right ∩ E_rev) := by
          rw [bernoulliHomMeasure_def]
          exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
            hE_right_up hE_rev_up hmE_right hmE_rev
  let X : Fin (2 * n + 1) → Fin (2 * n + 1) → Ω → Bool := fun k j ω ↦ U (boxSite n k j) ω
  have hX_meas : ∀ k j, Measurable (X k j) := fun k j ↦ hU_meas (boxSite n k j)
  have hX_rows : iIndepFun (fun k ω j ↦ X k j ω) μ := by
    have hcomp : (fun (k : Fin (2 * n + 1)) ω (j : Fin (2 * n + 1)) ↦ X k j ω) =
        fun k ↦ (fun (f : ℤ → Bool) j ↦ f (boxRowStart n k + 2 * (j.val : ℤ))) ∘
          (fun ω (m : ℤ) ↦ U (m, k.val) ω) := rfl
    rw [hcomp]
    exact (hU_indep.1.precomp Fin.val_injective).comp _ fun k ↦
      Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hdom := bernoulliHomMeasure_real_le_of_rowwise_isOneDependentPrefix μ X hX_meas hX_rows
    (fun k ↦ hU_indep.isOneDependentPrefix k.val (boxRowStart n k) (2 * n))
    hq (fun _ _ ↦ hle _ _) (hE_right_up.inter hE_rev_up) (hmE_right.inter hmE_rev)
  have hsub_ret : {ω | (fun p : B ↦ X p.1 p.2 ω) ∈ E_right ∩ E_rev} ⊆
      {ω | HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} := by
    rintro ω ⟨⟨a, ha, hp₁⟩, ⟨b, hb, hp₂⟩⟩
    exact (hasParityOpenPath_crossing_of_nonneg ha hb hp₁ hp₂).mono
      (extendBox_le_of_eq n fun p ↦ le_rfl)
  exact h_fkg.trans (hdom.trans (measureReal_mono hsub_ret (measure_ne_top _ _)))

/-- **Explicit supercritical return bound** for $q = 1023 / 1024$:
$(895 / 2048)^2 \le \mu\{\omega \mid \mathrm{HasParityOpenPath}(U(\cdot, \omega), (0, 0),
(0, 2n))\}$ for every $n \in \mathbb{N}$. -/
theorem parityReturnProb_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℤ × ℕ → Ω → Bool) (hU_meas : ∀ z, Measurable (U z))
    (hU_indep : IsRowwiseOneDependentParity μ U)
    (hle : ∀ m k, μ.real {ω | U (m, k) ω = false} ≤ (1 - (1023 / 1024 : ℝ)) ^ 2)
    (n : ℕ) :
    (895 / 2048 : ℝ) ^ 2 ≤ μ.real {ω | HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} := by
  let q₀ : unitInterval := ⟨1023 / 1024, by constructor <;> norm_num⟩
  have hθ := orientedTheta_ge_of_le (p := q₀) (by norm_num [q₀])
  have hsq : (895 / 2048 : ℝ) ^ 2 ≤ (orientedTheta q₀ / 2) ^ 2 := by
    have h1 : (895 / 2048 : ℝ) ≤ orientedTheta q₀ / 2 := by linarith
    exact pow_le_pow_left₀ (by norm_num) h1 2
  exact hsq.trans (parityReturnProb_ge_of_le μ U hU_meas hU_indep (by norm_num [q₀]) hle n)

/-- **Infinite-return survival on the parity lattice**: under the hypotheses of
`parityReturnProb_ge`, the origin returns to $m = 0$ at infinitely many even heights $2n$ with
strictly positive probability:
$0 < \mu\{\omega \mid \forall N \in \mathbb{N},\, \exists n \ge N,\,
\mathrm{HasParityOpenPath}(U(\cdot, \omega), (0, 0), (0, 2n))\}$. -/
theorem parityInfiniteReturn_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℤ × ℕ → Ω → Bool) (hU_meas : ∀ z, Measurable (U z))
    (hU_indep : IsRowwiseOneDependentParity μ U)
    (hle : ∀ m k, μ.real {ω | U (m, k) ω = false} ≤ (1 - (1023 / 1024 : ℝ)) ^ 2) :
    0 < μ.real {ω | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} := by
  let A : ℕ → Set Ω := fun n ↦ {ω | HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)}
  let B : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, A n
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_hasParityOpenPath hU_meas (0, 0) (0, 2 * n)
  have hB_meas : ∀ N, MeasurableSet (B N) := fun N ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hA_meas n
  have hB_anti : Antitone B := fun M N hMN ↦
    Set.iUnion₂_mono' fun n hn ↦ ⟨n, hMN.trans hn, Subset.rfl⟩
  have h_inf_eq : {ω | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} =
      ⋂ N : ℕ, B N := by
    ext ω; simp [B, A]
  have htend : Filter.Tendsto (fun N ↦ μ.real (B N)) Filter.atTop
      (nhds (μ.real {ω | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)})) := by
    rw [h_inf_eq]
    simp_rw [measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iInter_atTop (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top _ _⟩)
  have hbound : ∀ N : ℕ, (895 / 2048 : ℝ) ^ 2 ≤ μ.real (B N) := fun N ↦
    (parityReturnProb_ge μ U hU_meas hU_indep hle N).trans
      (measureReal_mono (Set.subset_iUnion₂ (s := fun n (_ : n ≥ N) ↦ A n) N le_rfl)
        (measure_ne_top _ _))
  have hge : (895 / 2048 : ℝ) ^ 2 ≤
      μ.real {ω | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  exact lt_of_lt_of_le (by norm_num) hge

end RowWiseOneDependentPercolation

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuityAndSharpness

private lemma bernoulliHomMeasure_paired_false {ι : Type*} (p₀ : unitInterval) {a b : ι}
    (hab : a ≠ b) :
    (bernoulliHomMeasure ι p₀).real {ω | ω a = false ∧ ω b = false} = (1 - (p₀ : ℝ)) ^ 2 := by
  classical
  let S : Set ι := {a, b}
  let fS : Fintype S := Set.Finite.fintype (Set.toFinite S)
  let c₀ : ↥S → Bool := fun _ ↦ false
  have hpre : {ω : ι → Bool | ω a = false ∧ ω b = false} =
      S.domRestrict ⁻¹' ({c₀} : Set (↥S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Set.mem_singleton_iff]
      ext ⟨m, hm⟩
      rcases hm with rfl | rfl <;> simp [c₀, h1, h2]
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨congrFun h ⟨a, Set.mem_insert a {b}⟩, congrFun h ⟨b, Set.mem_insert_of_mem a rfl⟩⟩
  have hm : Measurable (S.domRestrict (π := fun _ : ι ↦ Bool)) :=
    Measurable.of_eval fun i : ↥S ↦ measurable_pi_apply i.val
  rw [hpre, measureReal_def, ← Measure.map_apply hm (measurableSet_singleton c₀),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_singleton]
  have hcard : Fintype.card S = 2 := by
    rw [← Set.toFinset_card]
    have : S.toFinset = {a, b} := by ext m; simp [S]
    rw [this, Finset.card_pair hab]
  simp [c₀, hcard, sq]

private lemma bernoulliHomMeasure_triple_false {ι : Type*} (p₀ : unitInterval) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (bernoulliHomMeasure ι p₀).real {ω | ω a = false ∧ ω b = false ∧ ω c = false} =
      (1 - (p₀ : ℝ)) ^ 3 := by
  classical
  let S : Set ι := {a, b, c}
  let fS : Fintype S := Set.Finite.fintype (Set.toFinite S)
  let c₀ : ↥S → Bool := fun _ ↦ false
  have hpre : {ω : ι → Bool | ω a = false ∧ ω b = false ∧ ω c = false} =
      S.domRestrict ⁻¹' ({c₀} : Set (↥S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [Set.mem_singleton_iff]
      ext ⟨m, hm⟩
      rcases hm with rfl | rfl | rfl <;> simp [c₀, h1, h2, h3]
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨congrFun h ⟨a, Set.mem_insert a {b, c}⟩,
        congrFun h ⟨b, Set.mem_insert_of_mem a (Set.mem_insert b {c})⟩,
        congrFun h ⟨c, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)⟩⟩
  have hm : Measurable (S.domRestrict (π := fun _ : ι ↦ Bool)) :=
    Measurable.of_eval fun i : ↥S ↦ measurable_pi_apply i.val
  rw [hpre, measureReal_def, ← Measure.map_apply hm (measurableSet_singleton c₀),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_singleton]
  have hcard : Fintype.card S = 3 := by
    rw [← Set.toFinset_card]
    have : S.toFinset = {a, b, c} := by ext m; simp [S]
    rw [this, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  simp [c₀, hcard, pow_succ]


/-- **Non-vacuity witness for row-wise $1$-dependent parity percolation**: the paired-OR field
$U((m, k), \omega) = \omega_{k, m} \lor \omega_{k, m + 1}$ under
`bernoulliHomMeasure (ℕ × ℤ) (1023 / 1024)` satisfies all hypotheses of
`parityInfiniteReturn_pos`, is not site-wise independent, and has strictly positive
infinite-return probability. -/
theorem exists_nontrivial_rowwiseOneDependent_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (U : ℤ × ℕ → Ω → Bool),
      (∀ z, Measurable (U z)) ∧
      IsRowwiseOneDependentParity μ U ∧
      ¬IndepFun (U (0, 0)) (U (1, 0)) μ ∧
      (∀ m k, μ.real {ω | U (m, k) ω = false} = (1 - (1023 / 1024 : ℝ)) ^ 2) ∧
      0 < μ.real {ω | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath (U · ω) (0, 0) (0, 2 * n)} := by
  let p₀ : unitInterval := ⟨1023 / 1024, by constructor <;> norm_num⟩
  let μ : Measure ((ℕ × ℤ) → Bool) := bernoulliHomMeasure (ℕ × ℤ) p₀
  let U : ℤ × ℕ → ((ℕ × ℤ) → Bool) → Bool := fun z ω ↦ ω (z.2, z.1) || ω (z.2, z.1 + 1)
  have hU_meas : ∀ z, Measurable (U z) := fun z ↦
    (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp
      (Measurable.prodMk (measurable_pi_apply (z.2, z.1)) (measurable_pi_apply (z.2, z.1 + 1)))
  have hU_indep : IsRowwiseOneDependentParity μ U := by
    refine ⟨?_, ?_⟩
    · let curry : ((ℕ × ℤ) → Bool) ≃ᵐ (ℕ → (ℤ → Bool)) := MeasurableEquiv.curry ℕ ℤ Bool
      have hmap_curry : μ.map curry =
          Measure.infinitePi (fun _ : ℕ ↦ bernoulliHomMeasure ℤ p₀) := by
        rw [show μ = bernoulliHomMeasure (ℕ × ℤ) p₀ from rfl, bernoulliHomMeasure_def,
          bernoulliProdMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
        exact Measure.infinitePi_map_curry (μ := fun _ _ ↦ bernoulliMeasure true false p₀)
      let comb : (ℤ → Bool) → (ℤ → Bool) := fun row m ↦ row m || row (m + 1)
      have hcomb_meas : Measurable comb := Measurable.of_eval fun m ↦
        (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp
          (Measurable.prodMk (measurable_pi_apply m) (measurable_pi_apply (m + 1)))
      have h_curry_ind : iIndepFun (fun k (ω : (ℕ × ℤ) → Bool) ↦ (curry ω) k) μ := by
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map
          (X := fun k (ω : (ℕ × ℤ) → Bool) ↦ (curry ω) k)
          (fun k ↦ (measurable_pi_apply k).comp curry.measurable)]
        have h1 : (fun (ω : (ℕ × ℤ) → Bool) k ↦ (curry ω) k) = curry := rfl
        rw [h1, hmap_curry]
        have h_row_eq : ∀ k : ℕ, μ.map (fun ω ↦ (curry ω) k) = bernoulliHomMeasure ℤ p₀ := by
          intro k
          rw [show (fun ω : (ℕ × ℤ) → Bool ↦ (curry ω) k) =
              (fun f : ℕ → ℤ → Bool ↦ f k) ∘ curry from rfl,
            ← Measure.map_map (measurable_pi_apply k) curry.measurable, hmap_curry,
            Measure.infinitePi_map_eval]
        simp_rw [h_row_eq]
      exact h_curry_ind.comp (fun _ ↦ comb) (fun _ ↦ hcomb_meas)
    · intro k m₀ j
      have hdisj : Disjoint ({(k, m₀ + 2 * (j : ℤ)), (k, m₀ + 2 * (j : ℤ) + 1)} : Set (ℕ × ℤ))
          {z : ℕ × ℤ | z.1 = k ∧ z.2 < m₀ + 2 * ((j : ℤ) - 1)} := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rcases hz1 with rfl | rfl <;> simp at hz2 <;> omega
      have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℕ × ℤ ↦ p₀) hdisj
      have hc1 : U (m₀ + 2 * (j : ℤ), k) =
          (fun g : ({(k, m₀ + 2 * (j : ℤ)), (k, m₀ + 2 * (j : ℤ) + 1)} : Set (ℕ × ℤ)) → Bool ↦
            g ⟨(k, m₀ + 2 * (j : ℤ)), by simp⟩ || g ⟨(k, m₀ + 2 * (j : ℤ) + 1), by simp⟩) ∘
            ({(k, m₀ + 2 * (j : ℤ)), (k, m₀ + 2 * (j : ℤ) + 1)} : Set (ℕ × ℤ)).domRestrict := rfl
      have hc2 : (fun ω (i : Fin (j - 1)) ↦ U (m₀ + 2 * (i.val : ℤ), k) ω) =
          (fun (g : {z : ℕ × ℤ | z.1 = k ∧ z.2 < m₀ + 2 * ((j : ℤ) - 1)} → Bool)
            (i : Fin (j - 1)) ↦
            g ⟨(k, m₀ + 2 * (i.val : ℤ)), ⟨rfl, by have hi := i.isLt; omega⟩⟩ ||
            g ⟨(k, m₀ + 2 * (i.val : ℤ) + 1), ⟨rfl, by have hi := i.isLt; omega⟩⟩) ∘
            ({z : ℕ × ℤ | z.1 = k ∧ z.2 < m₀ + 2 * ((j : ℤ) - 1)} : Set (ℕ × ℤ)).domRestrict :=
        rfl
      rw [hc1, hc2]
      exact hind.comp (measurable_of_countable _)
        (Measurable.of_eval fun i ↦ (measurable_of_countable
          (fun p : Bool × Bool ↦ p.1 || p.2)).comp
          (Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _)))
  have h_not_ind : ¬IndepFun (U (0, 0)) (U (1, 0)) μ := by
    intro hind
    have hm0 : μ.real {ω | U (0, 0) ω = false} = (1 / 1024 : ℝ) ^ 2 := by
      have heq : {ω : (ℕ × ℤ) → Bool | U (0, 0) ω = false} =
          {ω | ω (0, 0) = false ∧ ω (0, 1) = false} := by
        ext ω; simp [U, Bool.or_eq_false_iff]
      rw [heq, bernoulliHomMeasure_paired_false (ι := ℕ × ℤ) p₀
        (by decide : (0, (0 : ℤ)) ≠ (0, 1))]
      norm_num [p₀]
    have hm1 : μ.real {ω | U (1, 0) ω = false} = (1 / 1024 : ℝ) ^ 2 := by
      have heq : {ω : (ℕ × ℤ) → Bool | U (1, 0) ω = false} =
          {ω | ω (0, 1) = false ∧ ω (0, 2) = false} := by
        ext ω; simp [U, Bool.or_eq_false_iff]
      rw [heq, bernoulliHomMeasure_paired_false (ι := ℕ × ℤ) p₀
        (by decide : (0, (1 : ℤ)) ≠ (0, 2))]
      norm_num [p₀]
    have hm01 : μ.real ({ω | U (0, 0) ω = false} ∩ {ω | U (1, 0) ω = false}) =
        (1 / 1024 : ℝ) ^ 3 := by
      have heq : ({ω : (ℕ × ℤ) → Bool | U (0, 0) ω = false} ∩ {ω | U (1, 0) ω = false}) =
          {ω | ω (0, 0) = false ∧ ω (0, 1) = false ∧ ω (0, 2) = false} := by
        ext ω; simp [U, Bool.or_eq_false_iff]; tauto
      rw [heq, bernoulliHomMeasure_triple_false (ι := ℕ × ℤ) p₀
        (by decide : (0, (0 : ℤ)) ≠ (0, 1)) (by decide : (0, (0 : ℤ)) ≠ (0, 2))
        (by decide : (0, (1 : ℤ)) ≠ (0, 2))]
      norm_num [p₀]
    have hmul := hind.measure_inter_preimage_eq_mul {false} {false}
      (measurableSet_singleton false) (measurableSet_singleton false)
    have hpre0 : U (0, 0) ⁻¹' {false} = {ω | U (0, 0) ω = false} := rfl
    have hpre1 : U (1, 0) ⁻¹' {false} = {ω | U (1, 0) ω = false} := rfl
    rw [hpre0, hpre1] at hmul
    have hmul_real : μ.real ({ω | U (0, 0) ω = false} ∩ {ω | U (1, 0) ω = false}) =
        μ.real {ω | U (0, 0) ω = false} * μ.real {ω | U (1, 0) ω = false} := by
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [hm01, hm0, hm1] at hmul_real
    norm_num at hmul_real
  have h_prob : ∀ m k, μ.real {ω | U (m, k) ω = false} = (1 - (1023 / 1024 : ℝ)) ^ 2 := by
    intro m k
    have heq : {ω : (ℕ × ℤ) → Bool | U (m, k) ω = false} =
        {ω | ω (k, m) = false ∧ ω (k, m + 1) = false} := by
      ext ω; simp [U, Bool.or_eq_false_iff]
    rw [heq]
    exact bernoulliHomMeasure_paired_false (ι := ℕ × ℤ) p₀
      (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
  exact ⟨(ℕ × ℤ) → Bool, inferInstance, μ, inferInstance, U, hU_meas, hU_indep, h_not_ind,
    h_prob, parityInfiniteReturn_pos μ U hU_meas hU_indep fun m k ↦ (h_prob m k).le⟩

/-- **Subcritical sharpness witness**: for i.i.d. Bernoulli($p$) sites on $\mathbb{Z} \times
\mathbb{N}$ with $p < 1 / 2$, the origin returns to $m = 0$ at infinitely many even heights with
probability $0$. -/
theorem parityInfiniteReturn_eq_zero_of_lt_half {p : unitInterval} (hp : (p : ℝ) < 1 / 2) :
    (bernoulliHomMeasure (ℤ × ℕ) p).real
      {U | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath U (0, 0) (0, 2 * n)} = 0 := by
  let μ := bernoulliHomMeasure (ℤ × ℕ) p
  let φ : ((ℤ × ℕ) → Bool) → ((ℕ × ℕ) → Bool) := fun U x ↦ U (quadToParity x)
  have hφ_meas : Measurable φ := Measurable.of_eval fun x ↦ measurable_pi_apply (quadToParity x)
  have hmap : μ.map φ = orientedQuadMeasure p := by
    rw [orientedQuadMeasure_def, show μ = bernoulliHomMeasure (ℤ × ℕ) p from rfl,
      bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj quadToParity_injective
  have hsub : {U : (ℤ × ℕ) → Bool | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath U (0, 0) (0, 2 * n)} ⊆
      φ ⁻¹' orientedInfEvent := by
    intro U hU
    rw [Set.mem_preimage, mem_orientedInfEvent_iff]
    refine Set.infinite_of_forall_exists_gt (α := ℕ × ℕ) fun z₀ ↦ ?_
    obtain ⟨n, hn, hpath⟩ := hU (z₀.1 + z₀.2 + 1)
    have hq_path : HasOpenOrientedPath (φ U) (0, 0) (n, n) :=
      (hasOpenOrientedPath_iff_hasParityOpenPath U (0, 0) (n, n)).mpr
        (by simpa [quadToParity_apply, two_mul] using hpath)
    exact ⟨(n, n), hq_path, by simp [Prod.lt_iff]; omega⟩
  have hle : μ.real {U | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath U (0, 0) (0, 2 * n)} ≤
      orientedTheta p := by
    calc μ.real {U | ∀ N : ℕ, ∃ n ≥ N, HasParityOpenPath U (0, 0) (0, 2 * n)}
      _ ≤ μ.real (φ ⁻¹' orientedInfEvent) := measureReal_mono hsub (measure_ne_top _ _)
      _ = orientedTheta p := by
          rw [orientedTheta_def, measureReal_def, ← Measure.map_apply hφ_meas
            measurableSet_orientedInfEvent, hmap, ← measureReal_def]
  rw [orientedTheta_eq_zero_of_lt_half hp] at hle
  exact le_antisymm hle measureReal_nonneg


end NonVacuityAndSharpness

end ProbabilityTheory
