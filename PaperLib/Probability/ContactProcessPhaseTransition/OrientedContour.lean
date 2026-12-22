module

public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oriented Site Percolation on the First Quadrant and Directed Peierls Contours

Independent oriented site percolation on $\mathbb{N}^2$, finite-level slice conditioning for
brickwork renormalization, Eulerian directed dual boundary balance, fixed-anchor directed cycle
extraction, and the subcritical and Peierls supercritical phase transition on $\mathbb{N}^2$.

## Main declarations
- `ProbabilityTheory.OrientedQuadStep`, `ProbabilityTheory.HasOpenOrientedPath`,
  `ProbabilityTheory.exists_hasOpenOrientedPath_and_not`, `ProbabilityTheory.orientedWetCluster`,
  `ProbabilityTheory.orientedLevelEvent`, `ProbabilityTheory.orientedInfEvent`,
  `ProbabilityTheory.orientedQuadMeasure`, `ProbabilityTheory.orientedTheta`,
  `ProbabilityTheory.orientedCritProb`.
- `ProbabilityTheory.orientedLevelFinset`, `ProbabilityTheory.orientedSliceReachEvent`,
  `ProbabilityTheory.orientedSliceReachProb`, `ProbabilityTheory.orientedSliceReachProb_base`,
  `ProbabilityTheory.orientedSliceReachProb_succ`.
- `ProbabilityTheory.orientedDualBoundary`, `ProbabilityTheory.anchorDualContours`,
  `ProbabilityTheory.contourClosedSites`, `ProbabilityTheory.one_sub_orientedTheta_le_tsum`,
  `ProbabilityTheory.orientedTheta_ge_of_le`, `ProbabilityTheory.orientedCritProb_bounds`.
-/

@[expose] public section

namespace ProbabilityTheory
open MeasureTheory
open scoped ENNReal

section DefinitionsAndSliceAPI
/-- Oriented unit step $(x, y) \to_{\mathrm{op}} (x', y')$ in $\mathbb{N}^2$. -/
def OrientedQuadStep (u v : ℕ × ℕ) : Prop := v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)

/-- Definitional characterization of `OrientedQuadStep`. -/
@[simp, grind =] theorem orientedQuadStep_iff {u v : ℕ × ℕ} :
    OrientedQuadStep u v ↔ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1) := Iff.rfl

/-- Decidability of `OrientedQuadStep`. -/
instance instDecidableRelOrientedQuadStep : DecidableRel OrientedQuadStep :=
  fun u v ↦ inferInstanceAs (Decidable (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)))

/-- Every oriented quadrant step increases $x + y$ by $1$. -/
theorem OrientedQuadStep.add_eq {u v : ℕ × ℕ} (h : OrientedQuadStep u v) :
    v.1 + v.2 = u.1 + u.2 + 1 := by rcases h with rfl | rfl <;> omega

/-- Inductive open oriented path relation on $\mathbb{N}^2$ in configuration $\omega$. -/
inductive HasOpenOrientedPath (ω : ℕ × ℕ → Bool) : ℕ × ℕ → ℕ × ℕ → Prop
  /-- Zero-step open oriented path at an open site `u`. -/
  | refl {u : ℕ × ℕ} (hu : ω u = true) : HasOpenOrientedPath ω u u
  /-- Single oriented quadrant step from an open site `u` to `w` followed by an open oriented path
  from `w` to `v`. -/
  | step {u w v : ℕ × ℕ} (hu : ω u = true) (hstep : OrientedQuadStep u w)
      (hrest : HasOpenOrientedPath ω w v) : HasOpenOrientedPath ω u v

/-- The starting site of an open oriented path is open. -/
theorem HasOpenOrientedPath.start_true {ω : ℕ × ℕ → Bool} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v) : ω u = true := by cases h <;> assumption

/-- Non-vacuity and separation witness for `HasOpenOrientedPath`: the all-open configuration has a
multi-step open path from `(0, 0)` to `(1, 1)`, whereas the all-closed configuration has none. -/
theorem exists_hasOpenOrientedPath_and_not :
    ∃ (ω₁ ω₂ : ℕ × ℕ → Bool) (u v : ℕ × ℕ),
      u ≠ v ∧ HasOpenOrientedPath ω₁ u v ∧ ¬ HasOpenOrientedPath ω₂ u v :=
  ⟨fun _ ↦ true, fun _ ↦ false, (0, 0), (1, 1), by decide,
    .step rfl (.inl rfl) (.step rfl (.inr rfl) (.refl rfl)),
    fun h ↦ Bool.false_ne_true h.start_true⟩

/-- Open oriented paths compose transitively. -/
theorem HasOpenOrientedPath.trans {ω : ℕ × ℕ → Bool} {u w v : ℕ × ℕ} :
    HasOpenOrientedPath ω u w → HasOpenOrientedPath ω w v → HasOpenOrientedPath ω u v
  | .refl _, h₂ => h₂ | .step hu hs hr, h₂ => .step hu hs (hr.trans h₂)

private lemma HasOpenOrientedPath.snoc {ω : ℕ × ℕ → Bool} {u w v : ℕ × ℕ} :
    HasOpenOrientedPath ω u w → OrientedQuadStep w v → ω v = true → HasOpenOrientedPath ω u v
  | .refl hu, hs, hv => .step hu hs (.refl hv)
  | .step hu hstep hr, hs, hv => .step hu hstep (snoc hr hs hv)

/-- Open oriented paths are monotone in $\omega$. -/
theorem HasOpenOrientedPath.mono {ω ω' : ℕ × ℕ → Bool} (hle : ω ≤ ω') {u v : ℕ × ℕ} :
    HasOpenOrientedPath ω u v → HasOpenOrientedPath ω' u v
  | .refl hu => .refl (Bool.le_iff_imp.mp (hle _) hu)
  | .step hu hs hr => .step (Bool.le_iff_imp.mp (hle _) hu) hs (hr.mono hle)

/-- Every open oriented path is monotone in the first coordinate. -/
theorem HasOpenOrientedPath.le_fst {ω : ℕ × ℕ → Bool} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v) : u.1 ≤ v.1 := by
  induction h with | refl _ => exact le_rfl | step _ hs _ ih => rcases hs with rfl | rfl <;> omega

/-- Every open oriented path is monotone in the second coordinate. -/
theorem HasOpenOrientedPath.le_snd {ω : ℕ × ℕ → Bool} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v) : u.2 ≤ v.2 := by
  induction h with | refl _ => exact le_rfl | step _ hs _ ih => rcases hs with rfl | rfl <;> omega

private lemma HasOpenOrientedPath.congr_of_level {ω ω' : ℕ × ℕ → Bool} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath ω u v)
    (heq : ∀ z, u.1 + u.2 ≤ z.1 + z.2 → z.1 + z.2 ≤ v.1 + v.2 → ω z = ω' z) :
    HasOpenOrientedPath ω' u v := by
  induction h with
  | refl hu => exact .refl ((heq _ le_rfl le_rfl) ▸ hu)
  | @step a _ _ ha hs hr ih =>
    have := Nat.add_le_add hr.le_fst hr.le_snd; have := hs.add_eq
    exact .step ((heq a le_rfl (by omega)) ▸ ha) hs (ih fun z _ hz₂ ↦ heq z (by omega) hz₂)

/-- Equivalence of `HasOpenOrientedPath` with an explicit finite chain `List (ℕ × ℕ)`. -/
theorem hasOpenOrientedPath_iff_exists_chain (ω : ℕ × ℕ → Bool) (u v : ℕ × ℕ) :
    HasOpenOrientedPath ω u v ↔ ∃ l : List (ℕ × ℕ), ω u = true ∧ (∀ z ∈ l, ω z = true) ∧
      List.IsChain OrientedQuadStep (u :: l) ∧ (u :: l).getLast (List.cons_ne_nil u l) = v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl hu => exact ⟨[], hu, by simp, List.isChain_singleton _, rfl⟩
    | @step _ w _ ha hs _ ih =>
      obtain ⟨l, hw, hl, hc, hlast⟩ := ih
      exact ⟨w :: l, ha, List.forall_mem_cons.mpr ⟨hw, hl⟩, List.isChain_cons_cons.mpr ⟨hs, hc⟩,
        by simpa using hlast⟩
  · rintro ⟨l, hu, hl, hc, hlast⟩; induction l generalizing u with
    | nil => simp only [List.getLast_singleton] at hlast; exact hlast ▸ .refl hu
    | cons w _ ih =>
      rw [List.isChain_cons_cons] at hc; rw [List.forall_mem_cons] at hl
      exact .step hu hc.1 (ih w hl.1 hl.2 hc.2 (by simpa using hlast))

/-- Every open oriented path from $u$ to $v$ visits a site at any $\ell_1$-level $m$. -/
theorem HasOpenOrientedPath.exists_prefix_of_add_eq {ω : ℕ × ℕ → Bool} {u v : ℕ × ℕ} {m : ℕ}
    (h : HasOpenOrientedPath ω u v) (hm₁ : u.1 + u.2 ≤ m) (hm₂ : m ≤ v.1 + v.2) :
    ∃ w : ℕ × ℕ, w.1 + w.2 = m ∧ HasOpenOrientedPath ω u w ∧ HasOpenOrientedPath ω w v := by
  induction h with
  | @refl a ha => exact ⟨a, by omega, .refl ha, .refl ha⟩
  | @step a _ _ ha hs hr ih =>
    by_cases h_eq : a.1 + a.2 = m; · exact ⟨a, h_eq, .refl ha, .step ha hs hr⟩
    obtain ⟨z, hz, h₁, h₂⟩ := ih (by have := hs.add_eq; omega) hm₂
    exact ⟨z, hz, .step ha hs h₁, h₂⟩

/-- Oriented wet cluster $\mathcal{W}(\omega) \subseteq \mathbb{N}^2$ of $(0, 0)$ in $\omega$. -/
def orientedWetCluster (ω : ℕ × ℕ → Bool) : Set (ℕ × ℕ) := {v | HasOpenOrientedPath ω (0, 0) v}

/-- Definitional expansion of `orientedWetCluster`. -/
theorem orientedWetCluster_def (ω : ℕ × ℕ → Bool) :
    orientedWetCluster ω = {v | HasOpenOrientedPath ω (0, 0) v} := rfl

/-- Membership characterization for `orientedWetCluster ω`. -/
@[simp, grind =] theorem mem_orientedWetCluster_iff {ω : ℕ × ℕ → Bool} {v : ℕ × ℕ} :
    v ∈ orientedWetCluster ω ↔ HasOpenOrientedPath ω (0, 0) v := Iff.rfl

/-- The origin $(0, 0)$ belongs to `orientedWetCluster ω` iff $\omega(0, 0) = \mathrm{true}$. -/
theorem origin_mem_orientedWetCluster_iff {ω : ℕ × ℕ → Bool} :
    (0, 0) ∈ orientedWetCluster ω ↔ ω (0, 0) = true := ⟨fun h ↦ h.start_true, .refl⟩

/-- Level-$n$ oriented survival event $\mathcal{S}_n^{\mathrm{op}}$. -/
def orientedLevelEvent (n : ℕ) : Set ((ℕ × ℕ) → Bool) :=
  {ω | ∃ v ∈ orientedWetCluster ω, v.1 + v.2 = n}

/-- Definitional expansion of `orientedLevelEvent`. -/
theorem orientedLevelEvent_def (n : ℕ) :
    orientedLevelEvent n = {ω | ∃ v ∈ orientedWetCluster ω, v.1 + v.2 = n} := rfl

/-- Membership characterization for `orientedLevelEvent n`. -/
@[simp, grind =] theorem mem_orientedLevelEvent_iff {n : ℕ} {ω : (ℕ × ℕ) → Bool} :
    ω ∈ orientedLevelEvent n ↔ ∃ v ∈ orientedWetCluster ω, v.1 + v.2 = n := Iff.rfl

/-- Infinite oriented wet-cluster survival event $\mathcal{S}_\infty^{\mathrm{op}}$. -/
def orientedInfEvent : Set ((ℕ × ℕ) → Bool) := {ω | (orientedWetCluster ω).Infinite}

/-- Definitional expansion of `orientedInfEvent`. -/
theorem orientedInfEvent_def : orientedInfEvent = {ω | (orientedWetCluster ω).Infinite} := rfl

/-- Membership characterization for `orientedInfEvent`. -/
@[simp, grind =] theorem mem_orientedInfEvent_iff {ω : (ℕ × ℕ) → Bool} :
    ω ∈ orientedInfEvent ↔ (orientedWetCluster ω).Infinite := Iff.rfl

/-- Homogeneous Bernoulli product law on `(ℕ × ℕ) → Bool`. -/
noncomputable def orientedQuadMeasure (p : unitInterval) : Measure ((ℕ × ℕ) → Bool) :=
  bernoulliHomMeasure (ℕ × ℕ) p

/-- Definitional expansion of `orientedQuadMeasure`. -/
theorem orientedQuadMeasure_def (p : unitInterval) :
    orientedQuadMeasure p = bernoulliHomMeasure (ℕ × ℕ) p := rfl

/-- `orientedQuadMeasure p` is a probability measure for every $p \in [0, 1]$. -/
instance instIsProbabilityMeasureOrientedQuadMeasure (p : unitInterval) :
    IsProbabilityMeasure (orientedQuadMeasure p) := by rw [orientedQuadMeasure_def]; infer_instance

/-- Oriented site percolation survival probability $\theta_{\mathrm{op}}(p)$. -/
noncomputable def orientedTheta (p : unitInterval) : ℝ :=
  (orientedQuadMeasure p).real orientedInfEvent

/-- Definitional expansion of `orientedTheta`. -/
theorem orientedTheta_def (p : unitInterval) :
    orientedTheta p = (orientedQuadMeasure p).real orientedInfEvent := rfl

/-- Critical oriented site probability $p_c^{\mathrm{op}}$. -/
noncomputable def orientedCritProb : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | orientedTheta p = 0})

/-- Definitional expansion of `orientedCritProb`. -/
theorem orientedCritProb_def : orientedCritProb =
    sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | orientedTheta p = 0}) := rfl

/-- Finite $\ell_1$-level slice $L_m = \{(x, y) \in \mathbb{N}^2 \mid x + y = m\}$. -/
def orientedLevelFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).map ⟨fun x ↦ (x, m - x), fun _ _ h ↦ by simpa using congrArg Prod.fst h⟩

/-- Definitional expansion of `orientedLevelFinset`. -/
theorem orientedLevelFinset_def (m : ℕ) : orientedLevelFinset m = (Finset.range (m + 1)).map
    ⟨fun x ↦ (x, m - x), fun _ _ h ↦ by simpa using congrArg Prod.fst h⟩ := rfl

/-- Membership characterization for `orientedLevelFinset m`. -/
@[simp, grind =] theorem mem_orientedLevelFinset_iff {m : ℕ} {z : ℕ × ℕ} :
    z ∈ orientedLevelFinset m ↔ z.1 + z.2 = m := by
  simp only [orientedLevelFinset_def, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨x, _, hxz⟩ ↦ ?_, fun hz ↦ ⟨z.1, by omega, ?_⟩⟩
  · change (x, m - x) = z at hxz; subst hxz; omega
  · change (z.1, m - z.1) = z; exact Prod.ext rfl (by omega)

/-- The $\ell_1$-level slice `orientedLevelFinset m` has cardinality $m + 1$. -/
@[simp] theorem card_orientedLevelFinset (m : ℕ) : (orientedLevelFinset m).card = m + 1 := by
  simp [orientedLevelFinset_def]

/-- The level-$0$ slice `orientedLevelFinset 0` is the singleton $\{(0, 0)\}$. -/
@[simp] theorem orientedLevelFinset_zero : orientedLevelFinset 0 = {(0, 0)} := by
  ext ⟨a, b⟩; simp [Prod.ext_iff]

/-- Event that at least one site $u \in U$ reaches $\ell_1$-level $N$ by an open oriented path. -/
def orientedSliceReachEvent (N : ℕ) (U : Finset (ℕ × ℕ)) : Set ((ℕ × ℕ) → Bool) :=
  {ω | ∃ u ∈ U, ∃ v, v.1 + v.2 = N ∧ HasOpenOrientedPath ω u v}

/-- Definitional expansion of `orientedSliceReachEvent`. -/
theorem orientedSliceReachEvent_def (N : ℕ) (U : Finset (ℕ × ℕ)) : orientedSliceReachEvent N U =
    {ω | ∃ u ∈ U, ∃ v, v.1 + v.2 = N ∧ HasOpenOrientedPath ω u v} := rfl

/-- Membership characterization for `orientedSliceReachEvent N U`. -/
@[simp, grind =] theorem mem_orientedSliceReachEvent_iff {N : ℕ} {U : Finset (ℕ × ℕ)}
    {ω : (ℕ × ℕ) → Bool} : ω ∈ orientedSliceReachEvent N U ↔
      ∃ u ∈ U, ∃ v, v.1 + v.2 = N ∧ HasOpenOrientedPath ω u v := Iff.rfl

/-- Probability that some site $u \in U$ reaches level $N$ under `orientedQuadMeasure p`. -/
noncomputable def orientedSliceReachProb (p : unitInterval) (N : ℕ) (U : Finset (ℕ × ℕ)) : ℝ :=
  (orientedQuadMeasure p).real (orientedSliceReachEvent N U)

/-- Definitional expansion of `orientedSliceReachProb`. -/
theorem orientedSliceReachProb_def (p : unitInterval) (N : ℕ) (U : Finset (ℕ × ℕ)) :
    orientedSliceReachProb p N U = (orientedQuadMeasure p).real (orientedSliceReachEvent N U) := rfl

/-- Reaching level $N$ from $\{(0, 0)\}$ coincides with `orientedLevelEvent N`. -/
@[simp] theorem orientedSliceReachEvent_zero_singleton (N : ℕ) :
    orientedSliceReachEvent N {(0, 0)} = orientedLevelEvent N := by ext ω; simp [and_comm]

/-- Reaching level $N$ from $\{(0, 0)\}$ equals the level-$N$ survival probability. -/
theorem orientedSliceReachProb_zero_singleton (p : unitInterval) (N : ℕ) :
    orientedSliceReachProb p N {(0, 0)} = (orientedQuadMeasure p).real (orientedLevelEvent N) := by
  rw [orientedSliceReachProb_def, orientedSliceReachEvent_zero_singleton]

/-- Inclusion monotonicity of `orientedSliceReachProb` in $U$. -/
theorem orientedSliceReachProb_mono (p : unitInterval) (N : ℕ) {U₁ U₂ : Finset (ℕ × ℕ)}
    (hU : U₁ ⊆ U₂) : orientedSliceReachProb p N U₁ ≤ orientedSliceReachProb p N U₂ :=
  measureReal_mono (fun _ ⟨u, hu, v, hv, hp⟩ ↦ ⟨u, hU hu, v, hv, hp⟩) (measure_ne_top _ _)

private def quadStepBool (b : Bool) (u : ℕ × ℕ) : ℕ × ℕ :=
  if b then (u.1 + 1, u.2) else (u.1, u.2 + 1)

private def quadPathFromWord : (ℕ × ℕ) → List Bool → Finset (ℕ × ℕ)
  | u, [] => {u} | u, b :: bs => insert u (quadPathFromWord (quadStepBool b u) bs)

private lemma level_lt_of_mem_quadPathFromWord :
    ∀ (bs : List Bool) (u z : ℕ × ℕ), z ∈ quadPathFromWord u bs → u.1 + u.2 ≤ z.1 + z.2
  | [], _, _, hz => by rw [Finset.mem_singleton.mp hz]
  | b :: bs, _, z, hz => (Finset.mem_insert.mp hz).elim (· ▸ le_rfl) fun hrest ↦ by
      have hrec := level_lt_of_mem_quadPathFromWord bs _ z hrest
      cases b <;> (dsimp [quadStepBool] at hrec; omega)

private lemma card_quadPathFromWord :
    ∀ (bs : List Bool) (u : ℕ × ℕ), (quadPathFromWord u bs).card = bs.length + 1
  | [], _ => by simp [quadPathFromWord]
  | b :: bs, u => by rw [quadPathFromWord, Finset.card_insert_of_notMem fun hmem ↦ by
      have hle := level_lt_of_mem_quadPathFromWord bs _ u hmem
      cases b <;> (dsimp [quadStepBool] at hle; omega), card_quadPathFromWord bs]; simp

private def quadEndFromWord : (ℕ × ℕ) → List Bool → ℕ × ℕ
  | u, [] => u | u, b :: bs => quadEndFromWord (quadStepBool b u) bs

private lemma hasOpenOrientedPath_of_word {ω : (ℕ × ℕ) → Bool} :
    ∀ (bs : List Bool) (a : ℕ × ℕ), (∀ z ∈ quadPathFromWord a bs, ω z = true) →
      HasOpenOrientedPath ω a (quadEndFromWord a bs)
  | [], a, h => .refl (h a (Finset.mem_singleton_self a))
  | b :: bs, a, h => .step (h a (Finset.mem_insert_self _ _)) (by cases b <;> simp [quadStepBool])
      (hasOpenOrientedPath_of_word bs _ fun z hz ↦ h z (Finset.mem_insert_of_mem hz))

private lemma hasOpenOrientedPath_iff_exists_word (ω : (ℕ × ℕ) → Bool) (u v : ℕ × ℕ) :
    HasOpenOrientedPath ω u v ↔ ∃ (m : ℕ) (w : Fin m → Bool), quadEndFromWord u (List.ofFn w) = v ∧
      ∀ z ∈ quadPathFromWord u (List.ofFn w), ω z = true := by
  refine ⟨fun h ↦ ?_, fun ⟨m, w, hv, hopen⟩ ↦ hv ▸ hasOpenOrientedPath_of_word _ u hopen⟩
  induction h with
  | refl hu => exact ⟨0, Fin.elim0, rfl, fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hu⟩
  | @step a _ _ ha hstep _ ih =>
    obtain ⟨m, w, hend, hopen⟩ := ih; obtain ⟨b, rfl⟩ : ∃ b, _ = quadStepBool b a :=
      hstep.elim (⟨true, ·⟩) (⟨false, ·⟩)
    refine ⟨m + 1, Fin.cons b w, by simpa [List.ofFn_succ, quadEndFromWord] using hend, ?_⟩
    intro z hz; simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, quadPathFromWord,
      Finset.mem_insert] at hz; exact hz.elim (· ▸ ha) (hopen z)

private lemma measurableSet_orientedSliceReachEvent (N : ℕ) (U : Finset (ℕ × ℕ)) :
    MeasurableSet (orientedSliceReachEvent N U) := by
  rw [show orientedSliceReachEvent N U = ⋃ u ∈ U, ⋃ v ∈ orientedLevelFinset N,
      ⋃ (m : ℕ) (w : Fin m → Bool) (_ : quadEndFromWord u (List.ofFn w) = v),
        ⋂ z ∈ quadPathFromWord u (List.ofFn w), {ω | ω z = true} by
    ext ω; simp [orientedSliceReachEvent_def, hasOpenOrientedPath_iff_exists_word]]
  exact MeasurableSet.biUnion U.countable_toSet fun _ _ ↦
    MeasurableSet.biUnion (orientedLevelFinset N).countable_toSet fun _ _ ↦
      .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦
        MeasurableSet.biInter (Finset.countable_toSet _) fun z _ ↦
          (measurableSet_singleton true).preimage (measurable_pi_apply z)

private lemma bernoulliHomMeasure_real_disintegrate_set {ι : Type*} (p : unitInterval) (S : Set ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) :
    (bernoulliHomMeasure ι p).real A = ∫ σ, (bernoulliHomMeasure (Sᶜ : Set ι) p).real
      {τ | (splitSetMeasurableEquiv S).symm (σ, τ) ∈ A} ∂bernoulliHomMeasure S p := by
  have hmp := (measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) S).symm
  have hA' := (splitSetMeasurableEquiv S).symm.measurable hA
  let f : (S → Bool) × ((Sᶜ : Set ι) → Bool) → ℝ :=
    ((splitSetMeasurableEquiv S).symm ⁻¹' A).indicator fun _ ↦ (1 : ℝ)
  rw [← integral_indicator_one hA, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    bernoulliHomMeasure_def, ← hmp.integral_comp' (g := A.indicator 1),
    show (fun z ↦ A.indicator (1 : (ι → Bool) → ℝ) ((splitSetMeasurableEquiv S).symm z)) = f by
      ext z; dsimp only [f]; by_cases hz : (splitSetMeasurableEquiv S).symm z ∈ A <;> simp [hz],
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hA')]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  have hsec : MeasurableSet {τ : (Sᶜ : Set ι) → Bool |
      (splitSetMeasurableEquiv S).symm (σ, τ) ∈ A} :=
    hA'.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one hsec]; exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    dsimp only [f]; by_cases h : (splitSetMeasurableEquiv S).symm (σ, τ) ∈ A <;> simp [h])

/-- Base-level conditioning formula ($m = N$) for `orientedSliceReachProb`. -/
theorem orientedSliceReachProb_base (p : unitInterval) (N : ℕ) {U : Finset (ℕ × ℕ)}
    (hU : U ⊆ orientedLevelFinset N) : orientedSliceReachProb p N U =
      ∫ σ, (if ∃ u : orientedLevelFinset N, u.val ∈ U ∧ σ u = true then (1 : ℝ) else 0)
        ∂bernoulliHomMeasure (orientedLevelFinset N) p := by
  let S : Set (ℕ × ℕ) := (orientedLevelFinset N : Set (ℕ × ℕ))
  rw [orientedSliceReachProb_def, orientedQuadMeasure_def,
    bernoulliHomMeasure_real_disintegrate_set p S (measurableSet_orientedSliceReachEvent N U)]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  by_cases hex : ∃ u : orientedLevelFinset N, u.val ∈ U ∧ σ u = true
  · rw [show {τ : (Sᶜ : Set (ℕ × ℕ)) → Bool |
        (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedSliceReachEvent N U} = Set.univ from
      Set.eq_univ_of_forall fun τ ↦ let ⟨u, huU, hσu⟩ := hex
        ⟨u.val, huU, u.val, mem_orientedLevelFinset_iff.mp u.property,
          .refl (by rw [splitSetMeasurableEquiv_symm_apply_of_mem S (σ, τ) u.property]; exact hσu)⟩,
      probReal_univ]; simp [hex]
  · rw [show {τ : (Sᶜ : Set (ℕ × ℕ)) → Bool |
        (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedSliceReachEvent N U} = ∅ from
      Set.eq_empty_of_forall_notMem fun τ ⟨u, huU, _, hvN, hp⟩ ↦ by
        have huS := hU huU; have huN := mem_orientedLevelFinset_iff.mp huS; cases hp with
        | refl htrue =>
          rw [splitSetMeasurableEquiv_symm_apply_of_mem S (σ, τ) huS] at htrue
          exact hex ⟨⟨u, huS⟩, huU, htrue⟩
        | step _ hs hr => have := hs.add_eq; have := Nat.add_le_add hr.le_fst hr.le_snd; omega,
      measureReal_empty]; simp [hex]

/-- One-step slice conditioning recurrence ($m < N$) for `orientedSliceReachProb`. -/
theorem orientedSliceReachProb_succ (p : unitInterval) {m N : ℕ} (hmN : m < N)
    {U : Finset (ℕ × ℕ)} (hU : U ⊆ orientedLevelFinset m) :
    orientedSliceReachProb p N U = ∫ σ, orientedSliceReachProb p N
      ((orientedLevelFinset (m + 1)).filter fun z' ↦
        ∃ u : orientedLevelFinset m, u.val ∈ U ∧ σ u = true ∧ OrientedQuadStep u.val z')
      ∂bernoulliHomMeasure (orientedLevelFinset m) p := by
  let S : Set (ℕ × ℕ) := (orientedLevelFinset m : Set (ℕ × ℕ))
  have hmS := measurableSet_orientedSliceReachEvent N U
  rw [orientedSliceReachProb_def, orientedQuadMeasure_def,
    bernoulliHomMeasure_real_disintegrate_set p S hmS]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_); dsimp only
  let U' : Finset (ℕ × ℕ) := (orientedLevelFinset (m + 1)).filter fun z' ↦
    ∃ u : orientedLevelFinset m, u.val ∈ U ∧ σ u = true ∧ OrientedQuadStep u.val z'
  have hproj : Measurable ((Sᶜ : Set (ℕ × ℕ)).domRestrict : ((ℕ × ℕ) → Bool) → _) :=
    Measurable.of_eval fun i : (Sᶜ : Set (ℕ × ℕ)) ↦ measurable_pi_apply i.val
  let B : Set ((Sᶜ : Set (ℕ × ℕ)) → Bool) :=
    {τ | (splitSetMeasurableEquiv S).symm (σ, τ) ∈ orientedSliceReachEvent N U}
  have hnot_S : ∀ {z : ℕ × ℕ}, m + 1 ≤ z.1 + z.2 → z ∉ S := fun hz hzS ↦ by
    have := mem_orientedLevelFinset_iff.mp hzS; omega
  have hpre : (Sᶜ : Set (ℕ × ℕ)).domRestrict ⁻¹' B = orientedSliceReachEvent N U' := by
    ext ω; simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, orientedSliceReachEvent_def]
    refine ⟨fun ⟨u, huU, v, hvN, hp⟩ ↦ ?_, fun ⟨w, hwU', v, hvN, hrest⟩ ↦ ?_⟩
    · have huS := hU huU; have hum := mem_orientedLevelFinset_iff.mp huS
      cases hp with | refl _ => omega | @step _ w _ hu_open hstep hrest =>
        rw [splitSetMeasurableEquiv_symm_apply_of_mem S _ huS] at hu_open
        have hwm : w.1 + w.2 = m + 1 := by have := hstep.add_eq; omega
        exact ⟨w, Finset.mem_filter.mpr ⟨mem_orientedLevelFinset_iff.mpr hwm, ⟨u, huS⟩, huU,
          hu_open, hstep⟩, v, hvN, hrest.congr_of_level fun z hz₁ _ ↦
            splitSetMeasurableEquiv_symm_apply_of_notMem S
              (σ, (Sᶜ : Set (ℕ × ℕ)).domRestrict ω) (hnot_S (by omega))⟩
    · obtain ⟨hwm, ⟨u, huS⟩, huU, hσu, hstep⟩ := Finset.mem_filter.mp hwU'
      have hwm_eq := mem_orientedLevelFinset_iff.mp hwm
      exact ⟨u, huU, v, hvN, .step (by rwa [splitSetMeasurableEquiv_symm_apply_of_mem S _ huS])
        hstep (hrest.congr_of_level fun z hz₁ _ ↦ (splitSetMeasurableEquiv_symm_apply_of_notMem S
          (σ, (Sᶜ : Set (ℕ × ℕ)).domRestrict ω) (hnot_S (by omega))).symm)⟩
  have hB : MeasurableSet B := ((splitSetMeasurableEquiv S).symm.measurable hmS).preimage
    (measurable_const.prodMk measurable_id)
  rw [orientedSliceReachProb_def, orientedQuadMeasure_def, ← hpre, ← map_measureReal_apply hproj hB,
    bernoulliHomMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure]
end DefinitionsAndSliceAPI

section ContourExtraction
/-- Cylinder measurability of every level-$n$ survival event $\mathcal{S}_n^{\mathrm{op}}$. -/
theorem measurableSet_orientedLevelEvent (n : ℕ) : MeasurableSet (orientedLevelEvent n) :=
  orientedSliceReachEvent_zero_singleton n ▸ measurableSet_orientedSliceReachEvent n _

/-- Every level-$n$ survival event $\mathcal{S}_n^{\mathrm{op}}$ is an upper set. -/
theorem isUpperSet_orientedLevelEvent (n : ℕ) : IsUpperSet (orientedLevelEvent n) :=
  fun _ _ hle ⟨v, hv, hvn⟩ ↦ ⟨v, hv.mono hle, hvn⟩

/-- The infinite survival event $\mathcal{S}_\infty^{\mathrm{op}}$ is an upper set. -/
theorem isUpperSet_orientedInfEvent : IsUpperSet orientedInfEvent :=
  fun _ _ hle hω ↦ hω.mono fun _ hv ↦ HasOpenOrientedPath.mono hle hv

/-- Level survival events decrease: $\mathcal{S}_{n + 1}^{\mathrm{op}} \subseteq
\mathcal{S}_n^{\mathrm{op}}$. -/
theorem orientedLevelEvent_antitone (n : ℕ) : orientedLevelEvent (n + 1) ⊆ orientedLevelEvent n :=
  fun _ ⟨_, hv, _⟩ ↦ let ⟨w, hw, h0, _⟩ := hv.exists_prefix_of_add_eq (Nat.zero_le n) (by omega)
    ⟨w, h0, hw⟩

/-- König exhaustion $\mathcal{S}_\infty^{\mathrm{op}} = \bigcap_n \mathcal{S}_n^{\mathrm{op}}$. -/
theorem orientedInfEvent_eq_iInter : orientedInfEvent = ⋂ n : ℕ, orientedLevelEvent n := by
  ext ω; simp only [mem_orientedInfEvent_iff, Set.mem_iInter, mem_orientedLevelEvent_iff]
  refine ⟨fun hinf n ↦ ?_, fun hall hfin ↦ ?_⟩
  · obtain ⟨v, hvW, hvB⟩ := (hinf.sdiff
      ((Finset.range n).biUnion orientedLevelFinset).finite_toSet).nonempty
    have hvn : n ≤ v.1 + v.2 := by
      by_contra hlt; exact hvB (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨v.1 + v.2, Finset.mem_range.mpr (by omega), mem_orientedLevelFinset_iff.mpr rfl⟩))
    obtain ⟨w, hwn, h0w, _⟩ := hvW.exists_prefix_of_add_eq (Nat.zero_le n) hvn; exact ⟨w, h0w, hwn⟩
  · classical
    obtain ⟨v, hvW, hvN⟩ := hall (hfin.toFinset.sup (fun z : ℕ × ℕ ↦ z.1 + z.2) + 1)
    have := Finset.le_sup (f := fun z : ℕ × ℕ ↦ z.1 + z.2) (hfin.mem_toFinset.mpr hvW); omega

/-- Measurability of $\mathcal{S}_\infty^{\mathrm{op}}$. -/
theorem measurableSet_orientedInfEvent : MeasurableSet orientedInfEvent :=
  orientedInfEvent_eq_iInter ▸ MeasurableSet.iInter measurableSet_orientedLevelEvent

/-- Monotonicity of $\theta_{\mathrm{op}}(p)$ in $p \in [0, 1]$. -/
theorem orientedTheta_mono : Monotone orientedTheta := fun _ _ hpq ↦
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq isUpperSet_orientedInfEvent
    measurableSet_orientedInfEvent

/-- Downward continuity $\lim_{n \to \infty} \mathbb{P}_p^{\mathrm{op}}(\mathcal{S}_n^{\mathrm{op}})
= \theta_{\mathrm{op}}(p)$. -/
theorem tendsto_orientedQuadMeasure_real_orientedLevelEvent (p : unitInterval) :
    Filter.Tendsto (fun n : ℕ ↦ (orientedQuadMeasure p).real (orientedLevelEvent n))
      Filter.atTop (nhds (orientedTheta p)) := by
  rw [orientedTheta_def, orientedInfEvent_eq_iInter, measureReal_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_orientedLevelEvent n).nullMeasurableSet)
      (antitone_nat_of_succ_le orientedLevelEvent_antitone) ⟨0, measure_ne_top _ _⟩)

/-- Infimum characterization $\theta_{\mathrm{op}}(p) = \inf_{n \in \mathbb{N}}
\mathbb{P}_p^{\mathrm{op}}(\mathcal{S}_n^{\mathrm{op}})$. -/
theorem orientedTheta_eq_sInf (p : unitInterval) : orientedTheta p =
    sInf ((fun n : ℕ ↦ (orientedQuadMeasure p).real (orientedLevelEvent n)) '' Set.univ) := by
  rw [Set.image_univ, ← iInf]; exact tendsto_nhds_unique
    (tendsto_orientedQuadMeasure_real_orientedLevelEvent p) (tendsto_atTop_ciInf (fun _ _ hmn ↦
      measureReal_mono (antitone_nat_of_succ_le orientedLevelEvent_antitone hmn)
        (measure_ne_top _ _)) ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩)

/-- Directed dual boundary $\partial_{\vec{E}}^* W \subseteq \mathbb{Z}^2 \times \mathbb{Z}^2$. -/
def orientedDualBoundary (W : Set (ℕ × ℕ)) : Set ((ℤ × ℤ) × (ℤ × ℤ)) := {e | ∃ p ∈ W,
  (e = (((p.1 : ℤ) + 1, (p.2 : ℤ)), ((p.1 : ℤ) + 1, (p.2 : ℤ) + 1)) ∧ (p.1 + 1, p.2) ∉ W) ∨
  (e = (((p.1 : ℤ) + 1, (p.2 : ℤ) + 1), ((p.1 : ℤ), (p.2 : ℤ) + 1)) ∧ (p.1, p.2 + 1) ∉ W) ∨
  (e = (((p.1 : ℤ), (p.2 : ℤ) + 1), ((p.1 : ℤ), (p.2 : ℤ))) ∧ (p.1 = 0 ∨ (p.1 - 1, p.2) ∉ W)) ∨
  (e = (((p.1 : ℤ), (p.2 : ℤ)), ((p.1 : ℤ) + 1, (p.2 : ℤ))) ∧ (p.2 = 0 ∨ (p.1, p.2 - 1) ∉ W))}

/-- Definitional expansion of `orientedDualBoundary`. -/
theorem orientedDualBoundary_def (W : Set (ℕ × ℕ)) : orientedDualBoundary W = {e | ∃ p ∈ W,
    (e = (((p.1 : ℤ) + 1, (p.2 : ℤ)), ((p.1 : ℤ) + 1, (p.2 : ℤ) + 1)) ∧ (p.1 + 1, p.2) ∉ W) ∨
    (e = (((p.1 : ℤ) + 1, (p.2 : ℤ) + 1), ((p.1 : ℤ), (p.2 : ℤ) + 1)) ∧ (p.1, p.2 + 1) ∉ W) ∨
    (e = (((p.1 : ℤ), (p.2 : ℤ) + 1), ((p.1 : ℤ), (p.2 : ℤ))) ∧ (p.1 = 0 ∨ (p.1 - 1, p.2) ∉ W)) ∨
    (e = (((p.1 : ℤ), (p.2 : ℤ)), ((p.1 : ℤ) + 1, (p.2 : ℤ))) ∧ (p.2 = 0 ∨ (p.1, p.2 - 1) ∉ W))} :=
  rfl

/-- Finiteness of `orientedDualBoundary W` when $W \subseteq \mathbb{N}^2$ is finite. -/
theorem finite_orientedDualBoundary {W : Set (ℕ × ℕ)} (hW : W.Finite) :
    (orientedDualBoundary W).Finite := by
  classical
  refine (hW.toFinset.biUnion fun p ↦
    ({(((p.1 : ℤ) + 1, (p.2 : ℤ)), ((p.1 : ℤ) + 1, (p.2 : ℤ) + 1)),
      (((p.1 : ℤ) + 1, (p.2 : ℤ) + 1), ((p.1 : ℤ), (p.2 : ℤ) + 1)),
      (((p.1 : ℤ), (p.2 : ℤ) + 1), ((p.1 : ℤ), (p.2 : ℤ))),
      (((p.1 : ℤ), (p.2 : ℤ)), ((p.1 : ℤ) + 1, (p.2 : ℤ)))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ)))).finite_toSet.subset fun e ⟨p, hpW, hcases⟩ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_biUnion, hW.mem_toFinset, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨p, hpW, by rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩

private def inQuadSet (W : Set (ℕ × ℕ)) (i j : ℤ) : Prop := ∃ p ∈ W, (p.1 : ℤ) = i ∧ (p.2 : ℤ) = j

private def dualStepMemQuad (W : Set (ℕ × ℕ)) (e : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  (e.2 = (e.1.1, e.1.2 + 1) ∧ inQuadSet W (e.1.1 - 1) e.1.2 ∧ ¬inQuadSet W e.1.1 e.1.2) ∨
  (e.2 = (e.1.1 - 1, e.1.2) ∧ inQuadSet W (e.1.1 - 1) (e.1.2 - 1) ∧
    ¬inQuadSet W (e.1.1 - 1) e.1.2) ∨ (e.2 = (e.1.1, e.1.2 - 1) ∧ inQuadSet W e.1.1 (e.1.2 - 1) ∧
    ¬inQuadSet W (e.1.1 - 1) (e.1.2 - 1)) ∨
  (e.2 = (e.1.1 + 1, e.1.2) ∧ inQuadSet W e.1.1 e.1.2 ∧ ¬inQuadSet W e.1.1 (e.1.2 - 1))

private lemma mem_orientedDualBoundary_iff_dualStepMemQuad {W : Set (ℕ × ℕ)}
    {e : (ℤ × ℤ) × (ℤ × ℤ)} : e ∈ orientedDualBoundary W ↔ dualStepMemQuad W e := by
  rcases e with ⟨⟨i, j⟩, ⟨i', j'⟩⟩
  simp only [orientedDualBoundary_def, Set.mem_ofPred_eq, dualStepMemQuad]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hW, ⟨heq, hn⟩ | ⟨heq, hn⟩ | ⟨heq, hl⟩ | ⟨heq, hb⟩⟩ <;>
      simp only [Prod.mk.injEq] at heq <;> obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
    · exact .inl ⟨rfl, ⟨(x, y), hW, by omega, rfl⟩, fun ⟨⟨x', y'⟩, h, _, _⟩ ↦
        hn ((Prod.ext (by omega) (by omega) : (x', y') = (x + 1, y)) ▸ h)⟩
    · exact .inr (.inl ⟨Prod.ext (by omega) rfl, ⟨(x, y), hW, by omega, by omega⟩,
        fun ⟨⟨x', y'⟩, h, _, _⟩ ↦
          hn ((Prod.ext (by omega) (by omega) : (x', y') = (x, y + 1)) ▸ h)⟩)
    · refine .inr (.inr (.inl ⟨Prod.ext rfl (by omega), ⟨(x, y), hW, rfl, by omega⟩,
        fun ⟨⟨x', y'⟩, h, _, _⟩ ↦ ?_⟩)); rcases hl with rfl | hn <;>
        [omega; exact hn ((Prod.ext (by omega) (by omega) : (x', y') = (x - 1, y)) ▸ h)]
    · refine .inr (.inr (.inr ⟨rfl, ⟨(x, y), hW, rfl, rfl⟩, fun ⟨⟨x', y'⟩, h, _, _⟩ ↦ ?_⟩))
      rcases hb with rfl | hn <;>
        [omega; exact hn ((Prod.ext (by omega) (by omega) : (x', y') = (x, y - 1)) ▸ h)]
  · rintro (⟨h2, ⟨⟨x, y⟩, hW, _, _⟩, hn⟩ | ⟨h2, ⟨⟨x, y⟩, hW, _, _⟩, hn⟩ |
        ⟨h2, ⟨⟨x, y⟩, hW, _, _⟩, hn⟩ | ⟨h2, ⟨⟨x, y⟩, hW, _, _⟩, hn⟩) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    · exact ⟨(x, y), hW, .inl ⟨by simp [Prod.ext_iff]; omega,
        fun h ↦ hn ⟨(x + 1, y), h, by omega, by omega⟩⟩⟩
    · exact ⟨(x, y), hW, .inr (.inl ⟨by simp [Prod.ext_iff]; omega,
        fun h ↦ hn ⟨(x, y + 1), h, by omega, by omega⟩⟩)⟩
    · exact ⟨(x, y), hW, .inr (.inr (.inl ⟨by simp [Prod.ext_iff]; omega, if hx : x = 0 then
        .inl hx else .inr fun h ↦ hn ⟨(x - 1, y), h, by omega, by omega⟩⟩))⟩
    · exact ⟨(x, y), hW, .inr (.inr (.inr ⟨by simp [Prod.ext_iff]; omega, if hy : y = 0 then
        .inl hy else .inr fun h ↦ hn ⟨(x, y - 1), h, by omega, by omega⟩⟩))⟩

private lemma unit_step_of_mem_orientedDualBoundary {W : Set (ℕ × ℕ)} {u v : ℤ × ℤ}
    (h : (u, v) ∈ orientedDualBoundary W) : (v.1 - u.1).natAbs + (v.2 - u.2).natAbs = 1 := by
  obtain ⟨⟨_, _⟩, _, ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩⟩ := h <;>
    (simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; omega)

/-- Absence of antiparallel edges in `orientedDualBoundary W`. -/
theorem not_mem_orientedDualBoundary_swap (W : Set (ℕ × ℕ)) {u v : ℤ × ℤ}
    (h : (u, v) ∈ orientedDualBoundary W) : (v, u) ∉ orientedDualBoundary W := by
  rw [mem_orientedDualBoundary_iff_dualStepMemQuad] at h ⊢
  rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩; simp only [dualStepMemQuad, Prod.mk.injEq] at h ⊢
  rcases h with ⟨⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩, h⟩ <;>
    simp only [add_sub_cancel_right, sub_add_cancel] <;>
    rintro (⟨⟨_, _⟩, g⟩ | ⟨⟨_, _⟩, g⟩ | ⟨⟨_, _⟩, g⟩ | ⟨⟨_, _⟩, g⟩) <;> first | omega | tauto

/-- **Eulerian dual boundary balance**: out-degree equals in-degree at $z \in \mathbb{Z}^2$. -/
theorem outDegree_eq_inDegree_orientedDualBoundary (W : Set (ℕ × ℕ)) (z : ℤ × ℤ) :
    {w : ℤ × ℤ | (z, w) ∈ orientedDualBoundary W}.ncard =
      {w : ℤ × ℤ | (w, z) ∈ orientedDualBoundary W}.ncard := by
  classical
  rcases z with ⟨i, j⟩
  let N : Finset (ℤ × ℤ) := {(i, j + 1), (i, j - 1), (i + 1, j), (i - 1, j)}
  have hsub : ∀ {P : (ℤ × ℤ) → Prop}, (∀ w, P w → (w.1 - i).natAbs + (w.2 - j).natAbs = 1) →
      {w : ℤ × ℤ | P w} = ↑(N.filter P) := fun hP ↦ Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, N, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun hw ↦ ⟨by have hs := hP (a, b) hw; dsimp at hs; omega, hw⟩, fun h ↦ h.2⟩
  rw [hsub fun _ hw ↦ unit_step_of_mem_orientedDualBoundary hw,
    hsub fun _ hw ↦ by have hs := unit_step_of_mem_orientedDualBoundary hw; omega,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  have h1 : (i, j + 1) ∉ ({(i, j - 1), (i + 1, j), (i - 1, j)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h2 : (i, j - 1) ∉ ({(i + 1, j), (i - 1, j)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h3 : (i + 1, j) ∉ ({(i - 1, j)} : Finset _) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  dsimp only [N]; rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert h1,
    Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton, Finset.sum_insert h1,
    Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  simp only [mem_orientedDualBoundary_iff_dualStepMemQuad, dualStepMemQuad, Prod.mk.injEq,
    add_sub_cancel_right, sub_add_cancel, show ¬(i + 1 = i) by omega, show ¬(i - 1 = i) by omega,
    show ¬(j + 1 = j) by omega, show ¬(j - 1 = j) by omega, show ¬(i + 1 = i - 1) by omega,
    show ¬(i - 1 = i + 1) by omega, show ¬(j + 1 = j - 1) by omega, show ¬(j - 1 = j + 1) by omega,
    show ¬(i = i - 1) by omega, show ¬(i = i + 1) by omega, show ¬(j = j - 1) by omega,
    show ¬(j = j + 1) by omega, show ¬(j = j + 1 + 1) by omega, show ¬(j = j - 1 - 1) by omega,
    show ¬(i = i + 1 + 1) by omega, show ¬(i = i - 1 - 1) by omega, true_and, false_and, and_false,
    false_or, or_false]
  by_cases q00 : inQuadSet W (i - 1) (j - 1) <;> by_cases q10 : inQuadSet W i (j - 1) <;>
    by_cases q11 : inQuadSet W i j <;> by_cases q01 : inQuadSet W (i - 1) j <;>
    simp [q00, q10, q11, q01]

/-- Whenever $(0, 0) \in W$, the anchor edge $((0, 1), (0, 0))$ lies in `orientedDualBoundary W`. -/
theorem anchor_mem_orientedDualBoundary {W : Set (ℕ × ℕ)} (h0 : (0, 0) ∈ W) :
    ((0, 1), (0, 0)) ∈ orientedDualBoundary W := ⟨(0, 0), h0, .inr (.inr (.inl ⟨rfl, .inl rfl⟩))⟩

private lemma exists_simple_chain_of_relGen {E : Set ((ℤ × ℤ) × (ℤ × ℤ))} {u v : ℤ × ℤ}
    (hr : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) u v) :
    ∃ l : List (ℤ × ℤ), l ≠ [] ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.Nodup ∧
      List.IsChain (fun a b ↦ (a, b) ∈ E) l := by
  classical
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], by simp, rfl, rfl, List.nodup_singleton v, List.isChain_singleton v⟩
  | @head a _ hstep _ ih =>
    obtain ⟨l, _, hhead, hlast, hnodup, hchain⟩ := ih; by_cases ha_mem : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_mem; exact ⟨a :: l₂, List.cons_ne_nil _ _, rfl,
        by rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast,
        (List.nodup_append.mp hnodup).2.1, (List.isChain_append.mp hchain).2.1⟩
    · cases l with | nil => contradiction | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        exact ⟨a :: x :: xs, List.cons_ne_nil _ _, rfl, by simpa using hlast,
          List.nodup_cons.mpr ⟨ha_mem, hnodup⟩, List.isChain_cons_cons.mpr ⟨hstep, hchain⟩⟩

private lemma exists_reachable_of_anchor_balanced {E : Set ((ℤ × ℤ) × (ℤ × ℤ))}
    (hE_fin : E.Finite) (hbal : ∀ z : ℤ × ℤ, {w | (z, w) ∈ E}.ncard = {w | (w, z) ∈ E}.ncard)
    {u₀ v₀ : ℤ × ℤ} (he₀ : (u₀, v₀) ∈ E) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E \ {(u₀, v₀)}) v₀ u₀ := by
  classical
  by_contra hnot; let EF := hE_fin.toFinset
  let R : Set (ℤ × ℤ) := {z | Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E \ {(u₀, v₀)}) v₀ z}
  let RF := (insert v₀ (EF.image Prod.snd)).filter (· ∈ R)
  have hRF : ∀ z, z ∈ RF ↔ z ∈ R := fun z ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun hz ↦
    Finset.mem_filter.mpr ⟨by
      cases hz with
      | refl => exact Finset.mem_insert_self _ _
      | tail _ h =>
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hE_fin.mem_toFinset.mpr h.1)),
      hz⟩⟩
  have hpart : ∀ π : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ × ℤ,
      (EF.filter fun e ↦ π e ∈ RF).card = ∑ z ∈ RF, (EF.filter fun e ↦ π e = z).card := fun π ↦ by
    rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
    congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨π e, h2, h1, rfl⟩, fun ⟨_, hz, h1, hez⟩ ↦ ⟨h1, hez ▸ hz⟩⟩
  have hbal_z : ∀ z, (EF.filter fun e ↦ e.1 = z).card = (EF.filter fun e ↦ e.2 = z).card := by
    intro z; have hz := hbal z
    rw [show {w | (z, w) ∈ E} = ↑((EF.filter fun e ↦ e.1 = z).image Prod.snd) by
        ext w; simp [EF, hE_fin.mem_toFinset],
      show {w | (w, z) ∈ E} = ↑((EF.filter fun e ↦ e.2 = z).image Prod.fst) by
        ext w; simp [EF, hE_fin.mem_toFinset],
      Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injOn,
      Finset.card_image_of_injOn] at hz; · exact hz
    · exact fun _ h1 _ h2 h ↦ Prod.ext h
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    · exact fun _ h1 _ h2 h ↦ Prod.ext
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h
  have heq : (EF.filter fun e ↦ e.1 ∈ RF).card = (EF.filter fun e ↦ e.2 ∈ RF).card := by
    rw [hpart Prod.fst, hpart Prod.snd, Finset.sum_congr rfl fun z _ ↦ hbal_z z]
  have hle := Finset.card_le_card (show EF.filter (fun e ↦ e.1 ∈ RF) ⊆
      (EF.filter fun e ↦ e.2 ∈ RF).erase (u₀, v₀) from fun e he ↦ by
    obtain ⟨heE, h1⟩ := Finset.mem_filter.mp he
    have hne : e ≠ (u₀, v₀) := by rintro rfl; exact hnot ((hRF u₀).mp h1)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨heE, (hRF _).mpr
      (((hRF _).mp h1).tail ⟨hE_fin.mem_toFinset.mp heE, hne⟩)⟩⟩)
  have her := Finset.card_erase_lt_of_mem (s := EF.filter fun e ↦ e.2 ∈ RF) (a := (u₀, v₀))
    (Finset.mem_filter.mpr ⟨hE_fin.mem_toFinset.mpr he₀, (hRF _).mpr .refl⟩); omega

/-- Consecutive directed step pairs $(z_0, z_1), \dots, (z_{m - 1}, z_m)$ along a vertex list. -/
def contourStepPairs : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | a :: b :: rest => (a, b) :: contourStepPairs (b :: rest) | _ => []

/-- Boolean predicate identifying upward $(0, 1)$ and leftward $(-1, 0)$ dual lattice steps. -/
def isUpOrLeftDualStep (e : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  decide (e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 - 1, e.1.2))

/-- Integer coordinates of the right-hand cell adjacent to an upward or leftward dual step. -/
def dualStepRightCell (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  if e.2 = (e.1.1, e.1.2 + 1) then e.1 else (e.1.1 - 1, e.1.2)

private lemma fst_mem_dropLast_of_mem_contourStepPairs :
    ∀ {l : List (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)}, e ∈ contourStepPairs l → e.1 ∈ l.dropLast
  | [], _, h => by simp [contourStepPairs] at h | [_], _, h => by simp [contourStepPairs] at h
  | _ :: b :: rest, _, h => by
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest), List.mem_cons]
    exact (List.mem_cons.mp h).elim (.inl ∘ (· ▸ rfl))
      (.inr ∘ fst_mem_dropLast_of_mem_contourStepPairs)

private lemma nodup_contourStepPairs_of_dropLast_nodup :
    ∀ {l : List (ℤ × ℤ)}, l.dropLast.Nodup → (contourStepPairs l).Nodup
  | [], _ => List.nodup_nil | [_] , _ => List.nodup_nil | _ :: b :: rest, hnd => by
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest), List.nodup_cons] at hnd
    exact List.nodup_cons.mpr ⟨fun h ↦ hnd.1 (fst_mem_dropLast_of_mem_contourStepPairs h),
      nodup_contourStepPairs_of_dropLast_nodup hnd.2⟩

private lemma isChain_iff_forall_contourStepPairs {R : (ℤ × ℤ) → (ℤ × ℤ) → Prop} :
    ∀ l : List (ℤ × ℤ), List.IsChain R l ↔ ∀ e ∈ contourStepPairs l, R e.1 e.2
  | [] => by simp [contourStepPairs] | [_] => by simp [contourStepPairs] | _ :: b :: rest => by
    rw [List.isChain_cons_cons, contourStepPairs, List.forall_mem_cons,
      isChain_iff_forall_contourStepPairs (b :: rest)]

private lemma countP_isUpOrLeftDualStep_contourStepPairs :
    ∀ (l : List (ℤ × ℤ)) {u v : ℤ × ℤ}, l.head? = some u → l.getLast? = some v →
      List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) l →
      2 * ((contourStepPairs l).countP isUpOrLeftDualStep : ℤ) =
        (l.length : ℤ) - 1 + (v.2 - u.2) - (v.1 - u.1)
  | [], _, _, h, _, _ => by simp at h | [_], _, _, h1, h2, _ => by
    simp only [List.head?_singleton, List.getLast?_singleton, Option.some.injEq] at h1 h2
    subst h1; subst h2; simp [contourStepPairs]
  | ⟨x1, y1⟩ :: ⟨x2, y2⟩ :: rest, _, _, h1, h2, hc => by
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    rw [List.isChain_cons_cons] at hc; obtain ⟨hs, hcr⟩ := hc
    have ih := countP_isUpOrLeftDualStep_contourStepPairs ((x2, y2) :: rest) rfl
      (by simpa using h2) hcr; have h4 : (x2 = x1 ∧ y2 = y1 + 1) ∨ (x2 = x1 ∧ y2 = y1 - 1) ∨
        (x2 = x1 + 1 ∧ y2 = y1) ∨ (x2 = x1 - 1 ∧ y2 = y1) := by dsimp at hs; omega
    simp only [contourStepPairs, List.countP_cons, List.length_cons] at ih ⊢
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show isUpOrLeftDualStep ((x2, y1), (x2, y1 + 1)) = true from decide_eq_true (.inl rfl)]
      simp only [↓reduceIte]; push_cast at ih ⊢; linarith
    · rw [show isUpOrLeftDualStep ((x2, y1), (x2, y1 - 1)) = false from
        decide_eq_false (by simp [Prod.ext_iff]; omega)]; simp at ih ⊢; linarith
    · rw [show isUpOrLeftDualStep ((x1, y2), (x1 + 1, y2)) = false from
        decide_eq_false (by simp [Prod.ext_iff]; omega)]; simp at ih ⊢; linarith
    · rw [show isUpOrLeftDualStep ((x1, y2), (x1 - 1, y2)) = true from decide_eq_true (.inr rfl)]
      simp only [↓reduceIte]; push_cast at ih ⊢; linarith

/-- **Anchor contour extraction**: for any finite subset $W \subseteq \mathbb{N}^2$ containing
$(0, 0)$, `orientedDualBoundary W` contains a simple directed cycle of even length $2k$ ($k \ge 2$)
starting with $((0, 1), (0, 0))$ and closing at $(0, 1)$. -/
theorem exists_anchor_cycle_in_orientedDualBoundary {W : Set (ℕ × ℕ)} (hW : W.Finite)
    (h0 : (0, 0) ∈ W) : ∃ (k : ℕ) (c : List (ℤ × ℤ)), 2 ≤ k ∧ c.length = 2 * k + 1 ∧
      c.head? = some (0, 1) ∧ c.tail.head? = some (0, 0) ∧ c.getLast? = some (0, 1) ∧
      c.dropLast.Nodup ∧ List.IsChain (fun a b ↦ (a, b) ∈ orientedDualBoundary W) c := by
  have he₀ := anchor_mem_orientedDualBoundary h0
  obtain ⟨l, hl_ne, hhead, hlast, hnodup, hchain⟩ := exists_simple_chain_of_relGen
    (exists_reachable_of_anchor_balanced (finite_orientedDualBoundary hW)
      (outDegree_eq_inDegree_orientedDualBoundary W) he₀); let c : List (ℤ × ℤ) := (0, 1) :: l
  have hc_chain : List.IsChain (fun a b ↦ (a, b) ∈ orientedDualBoundary W) c := by
    cases l with | nil => contradiction | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      exact List.isChain_cons_cons.mpr ⟨he₀, hchain.imp fun _ _ h ↦ h.1⟩
  have hc_last : c.getLast? = some (0, 1) := by
    cases l with | nil => contradiction | cons _ _ => simpa [c] using hlast
  have hrel := countP_isUpOrLeftDualStep_contourStepPairs c rfl hc_last
    (hc_chain.imp fun _ _ h ↦ unit_step_of_mem_orientedDualBoundary h)
  have hc_ge4 : 4 ≤ c.length := by
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
    · contradiction
    · simp only [List.head?_singleton, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      have : ((0 : ℤ), (0 : ℤ)) = (0, 1) := hhead.symm.trans hlast; simp at this
    · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq] at hhead hlast; subst hhead; subst hlast
      exact False.elim (not_mem_orientedDualBoundary_swap W he₀
        (List.isChain_cons_cons.mp hchain).1.1)
    · simp [c]
  refine ⟨(contourStepPairs c).countP isUpOrLeftDualStep, c, by omega, by omega, rfl,
    by simpa [c] using hhead, hc_last, ?_, hc_chain⟩
  rw [List.dropLast_cons_of_ne_nil hl_ne, List.nodup_cons]
  refine ⟨fun hmem ↦ ?_, hnodup.sublist (List.dropLast_sublist l)⟩
  have hget := Option.some.inj ((List.getLast?_eq_some_getLast hl_ne).symm.trans hlast)
  rw [(List.dropLast_append_getLast hl_ne).symm, hget, List.nodup_append] at hnodup
  exact hnodup.2.2 (0, 1) hmem (0, 1) (List.mem_singleton_self _) rfl

/-- Family $\mathcal{C}_k^{\mathrm{op}}$ of anchor-rooted simple directed contours in $\mathbb{Z}^2$
of length $2k$ starting with $((0, 1), (0, 0))$, closing at $(0, 1)$, and whose upward and leftward
steps have right-hand cells in $\mathbb{N}^2 \setminus \{(0, 0)\}$. -/
def anchorDualContours (k : ℕ) : Set (List (ℤ × ℤ)) :=
  {c | c.length = 2 * k + 1 ∧ c.head? = some (0, 1) ∧ c.tail.head? = some (0, 0) ∧
    c.getLast? = some (0, 1) ∧ c.dropLast.Nodup ∧
    List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) c ∧
    ∀ e ∈ contourStepPairs c, isUpOrLeftDualStep e = true →
      0 ≤ (dualStepRightCell e).1 ∧ 0 ≤ (dualStepRightCell e).2 ∧ dualStepRightCell e ≠ (0, 0)}

/-- Definitional expansion of `anchorDualContours`. -/
theorem anchorDualContours_def (k : ℕ) : anchorDualContours k =
    {c | c.length = 2 * k + 1 ∧ c.head? = some (0, 1) ∧ c.tail.head? = some (0, 0) ∧
      c.getLast? = some (0, 1) ∧ c.dropLast.Nodup ∧
      List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) c ∧
      ∀ e ∈ contourStepPairs c, isUpOrLeftDualStep e = true →
        0 ≤ (dualStepRightCell e).1 ∧ 0 ≤ (dualStepRightCell e).2 ∧
          dualStepRightCell e ≠ (0, 0)} := rfl

/-- Membership characterization for `anchorDualContours k`. -/
@[simp, grind =] theorem mem_anchorDualContours_iff {k : ℕ} {c : List (ℤ × ℤ)} :
    c ∈ anchorDualContours k ↔ c.length = 2 * k + 1 ∧ c.head? = some (0, 1) ∧
      c.tail.head? = some (0, 0) ∧ c.getLast? = some (0, 1) ∧ c.dropLast.Nodup ∧
      List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) c ∧
      ∀ e ∈ contourStepPairs c, isUpOrLeftDualStep e = true →
        0 ≤ (dualStepRightCell e).1 ∧ 0 ≤ (dualStepRightCell e).2 ∧
          dualStepRightCell e ≠ (0, 0) := Iff.rfl

/-- Right-hand quadrant sites $K(C) \subseteq \mathbb{N}^2 \setminus \{(0, 0)\}$ along $C$. -/
def contourClosedSites (c : List (ℤ × ℤ)) : Finset (ℕ × ℕ) :=
  (((contourStepPairs c).filter isUpOrLeftDualStep).filterMap fun e ↦ let q := dualStepRightCell e
    if 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q ≠ (0, 0) then some (q.1.natAbs, q.2.natAbs) else none).toFinset

/-- Definitional expansion of `contourClosedSites`. -/
theorem contourClosedSites_def (c : List (ℤ × ℤ)) :
    contourClosedSites c = (((contourStepPairs c).filter isUpOrLeftDualStep).filterMap fun e ↦
      let q := dualStepRightCell e
      if 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q ≠ (0, 0) then some (q.1.natAbs, q.2.natAbs) else none).toFinset :=
  rfl

/-- The origin $(0, 0)$ never belongs to `contourClosedSites c`. -/
@[simp] theorem origin_notMem_contourClosedSites (c : List (ℤ × ℤ)) :
    (0, 0) ∉ contourClosedSites c := by
  rw [contourClosedSites_def, List.mem_toFinset, List.mem_filterMap]; rintro ⟨e, _, hopt⟩
  dsimp only at hopt; split_ifs at hopt with hq
  simp only [Option.some.injEq, Prod.mk.injEq, Int.natAbs_eq_zero] at hopt
  exact hq.2.2 (Prod.ext hopt.1 hopt.2)

private lemma dualStepRightCell_up (i j : ℤ) :
    dualStepRightCell ((i, j), (i, j + 1)) = (i, j) := by simp [dualStepRightCell]

private lemma dualStepRightCell_left (i j : ℤ) :
    dualStepRightCell ((i, j), (i - 1, j)) = (i - 1, j) := by
  rw [dualStepRightCell]; split_ifs with h <;> [exact False.elim (by simp [Prod.ext_iff] at h); rfl]

/-- Along any anchor contour $C \in \mathcal{C}_k^{\mathrm{op}}$, $2 \lvert K(C) \rvert \ge k$. -/
theorem le_two_mul_card_contourClosedSites {k : ℕ} {c : List (ℤ × ℤ)}
    (hc : c ∈ anchorDualContours k) : k ≤ 2 * (contourClosedSites c).card := by
  classical
  obtain ⟨hlen, hhd, _, hlst, hnd_dl, hchain, hquad⟩ := mem_anchorDualContours_iff.mp hc
  have hcnt : (contourStepPairs c).countP isUpOrLeftDualStep = k := by
    have hmain := countP_isUpOrLeftDualStep_contourStepPairs c hhd hlst hchain
    rw [hlen] at hmain; omega
  let U := ((contourStepPairs c).filter isUpOrLeftDualStep).toFinset
  rw [← hcnt, ← show U.card = (contourStepPairs c).countP isUpOrLeftDualStep by
    rw [List.toFinset_card_of_nodup ((nodup_contourStepPairs_of_dropLast_nodup hnd_dl).filter _),
      List.countP_eq_length_filter]]
  have hcov : U ⊆ (contourClosedSites c).biUnion fun z : ℕ × ℕ ↦
      ({(((z.1 : ℤ), (z.2 : ℤ)), ((z.1 : ℤ), (z.2 : ℤ) + 1)),
        (((z.1 : ℤ) + 1, (z.2 : ℤ)), ((z.1 : ℤ), (z.2 : ℤ)))} : Finset _) := fun e heU ↦ by
    have he : e ∈ contourStepPairs c ∧ isUpOrLeftDualStep e = true := by simpa [U] using heU
    have hq := hquad e he.1 he.2; let q := dualStepRightCell e
    refine Finset.mem_biUnion.mpr ⟨(q.1.natAbs, q.2.natAbs), List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨e, List.mem_filter.mpr he, by simp [q, hq.1, hq.2.1, hq.2.2]⟩), ?_⟩
    have hdir : e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 - 1, e.1.2) := by
      simpa [isUpOrLeftDualStep] using he.2
    rcases e with ⟨⟨i, j⟩, ⟨i', j'⟩⟩; dsimp only at hdir
    obtain ⟨_, _⟩ := Prod.mk.inj (Prod.ext (Int.natAbs_of_nonneg hq.1)
      (Int.natAbs_of_nonneg hq.2.1) : ((q.1.natAbs : ℤ), (q.2.natAbs : ℤ)) = q)
    rcases hdir with hup | hleft <;>
      [obtain ⟨hi', hj'⟩ := Prod.mk.inj hup; obtain ⟨hi', hj'⟩ := Prod.mk.inj hleft]
    · obtain ⟨_, _⟩ := Prod.mk.inj (show q = (i, j) by
        dsimp [q]; rw [hi', hj', dualStepRightCell_up])
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; left; omega
    · obtain ⟨_, _⟩ := Prod.mk.inj (show q = (i - 1, j) by
        dsimp [q]; rw [hi', hj', dualStepRightCell_left])
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; right; omega
  exact (Finset.card_le_card hcov).trans ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)).trans_eq (by simp [mul_comm]))

private lemma upOrLeft_boundary_rightCell_closed {ω : (ℕ × ℕ) → Bool} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ orientedDualBoundary (orientedWetCluster ω)) (hdir : isUpOrLeftDualStep e = true) :
    0 ≤ (dualStepRightCell e).1 ∧ 0 ≤ (dualStepRightCell e).2 ∧ dualStepRightCell e ≠ (0, 0) ∧
      ω ((dualStepRightCell e).1.natAbs, (dualStepRightCell e).2.natAbs) = false := by
  have hd : e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 - 1, e.1.2) := by
    simpa [isUpOrLeftDualStep] using hdir
  let W := orientedWetCluster ω; rw [mem_orientedDualBoundary_iff_dualStepMemQuad] at he
  rcases e with ⟨⟨i, j⟩, ⟨i', j'⟩⟩; dsimp only [dualStepMemQuad] at hd he
  rcases hd with hup | hleft
  · obtain ⟨hi', hj'⟩ := Prod.mk.inj hup; rw [hi', hj'] at he ⊢; rw [dualStepRightCell_up]
    have hq : inQuadSet W (i - 1) j ∧ ¬inQuadSet W i j := by
      rcases he with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; · exact h
      all_goals simp only [Prod.mk.injEq] at h; omega
    obtain ⟨⟨⟨x, y⟩, hxyW, _, _⟩, hnot⟩ := hq
    refine ⟨by omega, by omega, by simp [Prod.ext_iff]; omega, ?_⟩
    rw [show (i.natAbs, j.natAbs) = (x + 1, y) from Prod.ext (by omega) (by omega)]
    cases hω : ω (x + 1, y) <;>
      [rfl; exact False.elim (hnot ⟨(x + 1, y), hxyW.snoc (.inl rfl) hω, by omega, by omega⟩)]
  · obtain ⟨hi', hj'⟩ := Prod.mk.inj hleft; rw [hi', hj'] at he ⊢; rw [dualStepRightCell_left]
    have hq : inQuadSet W (i - 1) (j - 1) ∧ ¬inQuadSet W (i - 1) j := by
      rcases he with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; · simp only [Prod.mk.injEq] at h; omega
      · exact h
      all_goals simp only [Prod.mk.injEq] at h; omega
    obtain ⟨⟨⟨x, y⟩, hxyW, _, _⟩, hnot⟩ := hq
    refine ⟨by omega, by omega, by simp [Prod.ext_iff]; omega, ?_⟩
    rw [show ((i - 1).natAbs, j.natAbs) = (x, y + 1) from Prod.ext (by omega) (by omega)]
    cases hω : ω (x, y + 1) <;>
      [rfl; exact False.elim (hnot ⟨(x, y + 1), hxyW.snoc (.inr rfl) hω, by omega, by omega⟩)]

/-- **Forced closed quadrant sites along an anchor contour**: if $\omega(0, 0) = \mathrm{true}$ and
$\mathcal{W}(\omega)$ is finite, there exist $k \ge 2$ and $C \in \mathcal{C}_k^{\mathrm{op}}$ such
that $\omega(z) = \mathrm{false}$ for every $z \in K(C)$. -/
theorem exists_anchorDualContour_closed_of_finite_orientedWetCluster
    {ω : (ℕ × ℕ) → Bool} (h0 : ω (0, 0) = true) (hfin : (orientedWetCluster ω).Finite) :
    ∃ (k : ℕ) (c : List (ℤ × ℤ)),
      2 ≤ k ∧ c ∈ anchorDualContours k ∧ ∀ z ∈ contourClosedSites c, ω z = false := by
  obtain ⟨k, c, hk2, hlen, hhd, htl, hlst, hnd, hchain⟩ :=
    exists_anchor_cycle_in_orientedDualBoundary hfin (origin_mem_orientedWetCluster_iff.mpr h0)
  have hsp := (isChain_iff_forall_contourStepPairs c).mp hchain
  refine ⟨k, c, hk2, mem_anchorDualContours_iff.mpr ⟨hlen, hhd, htl, hlst, hnd,
    hchain.imp (fun _ _ h ↦ unit_step_of_mem_orientedDualBoundary h), fun e he hd ↦
      let hcl := upOrLeft_boundary_rightCell_closed (hsp e he) hd
      ⟨hcl.1, hcl.2.1, hcl.2.2.1⟩⟩, fun z hz ↦ ?_⟩
  rw [contourClosedSites_def, List.mem_toFinset, List.mem_filterMap] at hz
  obtain ⟨e, he_f, hopt⟩ := hz; obtain ⟨he_sp, he_dir⟩ := List.mem_filter.mp he_f
  have hcl := upOrLeft_boundary_rightCell_closed (hsp e he_sp) he_dir; dsimp only at hopt
  split_ifs at hopt; simp only [Option.some.injEq] at hopt; exact hopt ▸ hcl.2.2.2
end ContourExtraction

section PhaseTransition
private lemma bernoulliHomMeasure_real_finset_eq (p : unitInterval) (S : Finset (ℕ × ℕ))
    (b : Bool) : (bernoulliHomMeasure (ℕ × ℕ) p).real {ω | ∀ z ∈ S, ω z = b} =
      (if b then (p : ℝ) else 1 - (p : ℝ)) ^ S.card := by
  let S_set : Set (ℕ × ℕ) := (S : Set (ℕ × ℕ)); let _ : Fintype S_set := S.fintypeCoeSort
  have hm : Measurable (S_set.domRestrict : ((ℕ × ℕ) → Bool) → S_set → Bool) :=
    Measurable.of_eval fun i : S_set ↦ measurable_pi_apply i.val
  rw [show {ω : (ℕ × ℕ) → Bool | ∀ z ∈ S, ω z = b} =
      S_set.domRestrict ⁻¹' ({fun _ : S_set ↦ b} : Set (S_set → Bool)) by
      ext; simp [S_set, funext_iff],
    ← map_measureReal_apply hm (MeasurableSingletonClass.measurableSet_singleton _),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]; simp [S_set]

private lemma quadEndFromWord_add : ∀ (bs : List Bool) (u : ℕ × ℕ),
    (quadEndFromWord u bs).1 + (quadEndFromWord u bs).2 = u.1 + u.2 + bs.length
  | [], _ => by simp [quadEndFromWord]
  | b :: bs, u => by
    have ih := quadEndFromWord_add bs (quadStepBool b u)
    cases b <;> (simp [quadEndFromWord, quadStepBool] at ih ⊢; omega)

/-- **Binary path-counting bound**:
$\mathbb{P}_p^{\mathrm{op}}(\mathcal{S}_n^{\mathrm{op}}) \le p (2 p)^n$. -/
theorem orientedQuadMeasure_real_orientedLevelEvent_le (p : unitInterval) (n : ℕ) :
    (orientedQuadMeasure p).real (orientedLevelEvent n) ≤ (p : ℝ) * (2 * (p : ℝ)) ^ n := by
  let E : (Fin n → Bool) → Set ((ℕ × ℕ) → Bool) :=
    fun w ↦ {ω | ∀ z ∈ quadPathFromWord (0, 0) (List.ofFn w), ω z = true}
  have hcov : orientedLevelEvent n ⊆ ⋃ w ∈ (Finset.univ : Finset (Fin n → Bool)), E w := by
    rintro ω ⟨v, hvW, hvn⟩
    obtain ⟨m, w, rfl, hopen⟩ := (hasOpenOrientedPath_iff_exists_word ω (0, 0) v).mp hvW
    obtain rfl : m = n := by simpa [quadEndFromWord_add] using hvn
    exact Set.mem_biUnion (Finset.mem_univ w) hopen
  have hprob (w : Fin n → Bool) : (orientedQuadMeasure p).real (E w) = (p : ℝ) ^ (n + 1) := by
    rw [orientedQuadMeasure_def, bernoulliHomMeasure_real_finset_eq]; simp [card_quadPathFromWord]
  calc (orientedQuadMeasure p).real (orientedLevelEvent n)
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin n → Bool)), (orientedQuadMeasure p).real (E w) :=
        (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ = (2 : ℝ) ^ n * (p : ℝ) ^ (n + 1) := by simp [hprob]
    _ = (p : ℝ) * (2 * (p : ℝ)) ^ n := by rw [pow_succ', mul_pow]; ring

/-- **Subcritical extinction**: for every $p \in [0, 1 / 2)$, $\theta_{\mathrm{op}}(p) = 0$. -/
theorem orientedTheta_eq_zero_of_lt_half {p : unitInterval} (hp : (p : ℝ) < 1 / 2) :
    orientedTheta p = 0 := by
  have hle_n : ∀ n : ℕ, orientedTheta p ≤ (p : ℝ) * (2 * (p : ℝ)) ^ n := fun n ↦
    (measureReal_mono (orientedInfEvent_eq_iInter ▸ Set.iInter_subset orientedLevelEvent n)
      (measure_ne_top _ _)).trans (orientedQuadMeasure_real_orientedLevelEvent_le p n)
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [p.property.1])
    (by linarith : 2 * (p : ℝ) < 1)).const_mul (p : ℝ); rw [mul_zero] at htend
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.Eventually.of_forall hle_n)) measureReal_nonneg

/-- At $p = 0$, oriented percolation survival vanishes: $\theta_{\mathrm{op}}(0) = 0$. -/
@[simp] theorem orientedTheta_zero : orientedTheta 0 = 0 :=
  orientedTheta_eq_zero_of_lt_half (by norm_num)

private lemma bddAbove_orientedSubcritSet :
    BddAbove ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | orientedTheta p = 0}) :=
  ⟨1, by rintro _ ⟨q, _, rfl⟩; exact q.property.2⟩

/-- **Subcritical critical lower bound**: $1 / 2 \le p_c^{\mathrm{op}}$. -/
theorem half_le_orientedCritProb : (1 : ℝ) / 2 ≤ orientedCritProb := by
  by_contra hlt; push Not at hlt; let q_val : ℝ := (orientedCritProb + 1 / 2) / 2
  have h0 : 0 ≤ orientedCritProb :=
    orientedCritProb_def ▸ le_csSup bddAbove_orientedSubcritSet ⟨0, orientedTheta_zero, rfl⟩
  let q : unitInterval := ⟨q_val, by dsimp [q_val]; linarith, by dsimp [q_val]; linarith⟩
  have hq : q_val ≤ orientedCritProb := orientedCritProb_def ▸ le_csSup bddAbove_orientedSubcritSet
    ⟨q, orientedTheta_eq_zero_of_lt_half (by dsimp [q, q_val]; linarith), rfl⟩
  dsimp [q_val] at hq; linarith

private def stepDir (d : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ := match d.val with
  | 0 => (u.1 + 1, u.2) | 1 => (u.1 - 1, u.2) | 2 => (u.1, u.2 + 1) | _ => (u.1, u.2 - 1)

private def walkFromSteps : ℤ × ℤ → List (Fin 4) → List (ℤ × ℤ)
  | u, [] => [u] | u, d :: ds => u :: walkFromSteps (stepDir d u) ds

private lemma subset_image_walkFromSteps {k : ℕ} (hk : 1 ≤ k) :
    anchorDualContours k ⊆ ↑((Finset.univ : Finset (Fin (2 * k - 1) → Fin 4)).image
      fun w ↦ (0, 1) :: walkFromSteps (0, 0) (List.ofFn w)) := by
  have hex : ∀ (l : List (ℤ × ℤ)) {u : ℤ × ℤ}, l.head? = some u →
      List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) l →
      ∃ ds : List (Fin 4), ds.length = l.length - 1 ∧ walkFromSteps u ds = l := fun l ↦ by
    induction l with | nil => intro _ h; simp at h | cons a rest ih =>
      intro u h hc; simp only [List.head?_cons, Option.some.injEq] at h; subst h
      cases rest with | nil => exact ⟨[], rfl, rfl⟩ | cons b _ =>
        rw [List.isChain_cons_cons] at hc; obtain ⟨ds, hlen, hw⟩ := ih rfl hc.2; have hs := hc.1
        obtain ⟨d, hb⟩ : ∃ d : Fin 4, b = stepDir d a := by
          rcases a with ⟨x, y⟩; rcases b with ⟨x', y'⟩; dsimp at hs
          have hd : (x' = x + 1 ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨
              (x' = x ∧ y' = y + 1) ∨ (x' = x ∧ y' = y - 1) := by omega
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
        exact ⟨d :: ds, by simp [hlen], by simp [walkFromSteps, ← hb, hw]⟩
  intro c hc; obtain ⟨hlen, hhd, htl, _, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
  rcases c with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> [simp at hlen; simp at htl; skip]
  simp only [List.head?_cons, List.tail_cons, Option.some.injEq] at hhd htl; subst hhd; subst htl
  obtain ⟨ds, hdslen, hw⟩ := hex ((0, 0) :: ys) rfl (List.isChain_cons_cons.mp hchain).2
  have hds_eq : ds.length = 2 * k - 1 := by simp at hlen hdslen; omega
  let w : Fin (2 * k - 1) → Fin 4 := fun i ↦ ds.get (i.cast hds_eq.symm)
  have hofFn : List.ofFn w = ds := List.ext_getElem (by simp [hds_eq]) fun i _ _ ↦ by simp [w]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, by simp [hofFn, hw]⟩)

/-- There are no anchor dual contours of half-length $k = 0$. -/
@[simp] theorem anchorDualContours_zero : anchorDualContours 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun c hc ↦ by
    obtain ⟨hlen, _, htail, _⟩ := mem_anchorDualContours_iff.mp hc
    cases c with | nil => simp at hlen | cons _ xs =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen); simp at htail

private lemma finite_anchorDualContours (k : ℕ) : (anchorDualContours k).Finite := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  exact (Finset.finite_toSet _).subset (subset_image_walkFromSteps (by omega))

/-- **Contour counting bound**: $\lvert \mathcal{C}_k^{\mathrm{op}} \rvert \le 4^{2 k - 1}$. -/
theorem ncard_anchorDualContours_le (k : ℕ) : (anchorDualContours k).ncard ≤ 4 ^ (2 * k - 1) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk; · simp
  exact ((Set.ncard_le_ncard (subset_image_walkFromSteps (by omega)) (Finset.finite_toSet _)
    ).trans_eq (Set.ncard_coe_finset _)).trans (Finset.card_image_le.trans_eq (by simp))

/-- Summability of $\sum_{m = 0}^\infty (16 \sqrt{1 - p})^{m + 2}$ for $p \in (255 / 256, 1]$. -/
theorem summable_orientedPeierlsSeries {p : unitInterval} (hp : (255 : ℝ) / 256 < (p : ℝ)) :
    Summable (fun m : ℕ ↦ (16 * Real.sqrt (1 - (p : ℝ))) ^ (m + 2)) := by
  have hsqrt : Real.sqrt (1 - (p : ℝ)) < 1 / 16 := (Real.sqrt_lt_sqrt (sub_nonneg.mpr p.property.2)
    (show 1 - (p : ℝ) < (1 / 16 : ℝ) ^ 2 by linarith)).trans_eq (Real.sqrt_sq (by norm_num))
  exact (summable_nat_add_iff 2).mpr
    (summable_geometric_of_lt_one (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith))

/-- **Geometric Peierls tail bound**: for $p \in (255 / 256, 1]$, $1 - \theta_{\mathrm{op}}(p) \le
(1 - p) + \frac{1}{4} \sum_{m = 0}^\infty (16 \sqrt{1 - p})^{m + 2}$. -/
theorem one_sub_orientedTheta_le_tsum {p : unitInterval} (hp : (255 : ℝ) / 256 < (p : ℝ)) :
    1 - orientedTheta p ≤
      (1 - (p : ℝ)) + (1 / 4 : ℝ) * ∑' m : ℕ, (16 * Real.sqrt (1 - (p : ℝ))) ^ (m + 2) := by
  classical
  let μ := orientedQuadMeasure p; let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.property.2; have hq1 : q ≤ 1 := by
      dsimp [q]; linarith [p.property.1]
  let closedEv (S : Finset (ℕ × ℕ)) : Set ((ℕ × ℕ) → Bool) := {ω | ∀ z ∈ S, ω z = false}
  let rowEv (m : ℕ) : Set ((ℕ × ℕ) → Bool) :=
    ⋃ c ∈ anchorDualContours (m + 2), closedEv (contourClosedSites c)
  have hcov : orientedInfEventᶜ ⊆ {ω | ω (0, 0) = false} ∪ ⋃ m : ℕ, rowEv m := fun ω hω ↦ by
    cases h0 : ω (0, 0) <;> [exact .inl h0; skip]
    obtain ⟨k, c, hk2, hc, hcl⟩ := exists_anchorDualContour_closed_of_finite_orientedWetCluster h0
      (Set.not_infinite.mp (by simpa [mem_orientedInfEvent_iff] using hω))
    exact .inr (Set.mem_iUnion.mpr ⟨k - 2, Set.mem_iUnion₂.mpr
      ⟨c, by rwa [show k - 2 + 2 = k by omega], hcl⟩⟩)
  have hm_prob : ∀ m : ℕ,
      μ (rowEv m) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (16 * Real.sqrt q) ^ (m + 2)) := fun m ↦ by
    let F := (finite_anchorDualContours (m + 2)).toFinset
    rw [show rowEv m = ⋃ c ∈ F, closedEv (contourClosedSites c) by simp [rowEv, F]]
    refine (measure_biUnion_finset_le F fun c ↦ closedEv (contourClosedSites c)).trans
      ((Finset.sum_le_sum fun c hcF ↦ (?_ : μ _ ≤ ENNReal.ofReal (Real.sqrt q ^ (m + 2)))).trans ?_)
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        show μ.real (closedEv (contourClosedSites c)) = q ^ (contourClosedSites c).card by
          simpa [μ, orientedQuadMeasure_def, closedEv, q] using
            bernoulliHomMeasure_real_finset_eq p (contourClosedSites c) false]
      refine ENNReal.ofReal_le_ofReal ?_; rw [show q ^ (contourClosedSites c).card =
        Real.sqrt q ^ (2 * (contourClosedSites c).card) by rw [pow_mul, Real.sq_sqrt hq0]]
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg q) (Real.sqrt_le_one.mpr hq1)
        (le_two_mul_card_contourClosedSites ((Set.Finite.mem_toFinset _).mp hcF))
    · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hcard : F.card ≤ 4 ^ (2 * (m + 2) - 1) :=
        Set.ncard_coe_finset F ▸ (Set.Finite.coe_toFinset _).symm ▸ ncard_anchorDualContours_le _
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (pow_nonneg (Real.sqrt_nonneg q) _)).trans_eq ?_)
      push_cast; rw [show (4 : ℝ) ^ (2 * (m + 2) - 1) = (1 / 4 : ℝ) * (16 : ℝ) ^ (m + 2) by
        rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show (16 : ℝ) = 4 ^ 2 by norm_num,
          ← pow_mul, show 2 * (m + 2) = 2 * m + 3 + 1 by omega, pow_succ']; ring, mul_pow]; ring
  have h0_prob : μ {ω | ω (0, 0) = false} = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    simp [μ, orientedQuadMeasure_def, bernoulliHomMeasure_def, q]
  have hnn : ∀ m : ℕ, 0 ≤ (1 / 4 : ℝ) * (16 * Real.sqrt q) ^ (m + 2) := fun _ ↦
    mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) _)
  have htsum_nn : 0 ≤ (1 / 4 : ℝ) * ∑' m : ℕ, (16 * Real.sqrt q) ^ (m + 2) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦
      pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) _)
  have hμ_le : μ orientedInfEventᶜ ≤
      ENNReal.ofReal (q + (1 / 4 : ℝ) * ∑' m : ℕ, (16 * Real.sqrt q) ^ (m + 2)) :=
    ((measure_mono hcov).trans (measure_union_le _ _)).trans <| by
      rw [h0_prob, ENNReal.ofReal_add hq0 htsum_nn, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg hnn ((summable_orientedPeierlsSeries hp).mul_left _)]
      exact add_le_add_right ((measure_iUnion_le rowEv).trans (tsum_le_tsum hm_prob)) _
  rw [orientedTheta_def, ← probReal_compl_eq_one_sub measurableSet_orientedInfEvent,
    measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hq0 htsum_nn))

/-- **Supercritical survival bound**: $\theta_{\mathrm{op}}(p) \ge 895 / 1024$ for
$p \in [1023 / 1024, 1]$. -/
theorem orientedTheta_ge_of_le {p : unitInterval} (hp : (1023 : ℝ) / 1024 ≤ (p : ℝ)) :
    (895 : ℝ) / 1024 ≤ orientedTheta p := by
  let p₀ : unitInterval := ⟨1023 / 1024, by constructor <;> norm_num⟩
  have hbound := one_sub_orientedTheta_le_tsum (p := p₀)
    (by change (255 : ℝ) / 256 < 1023 / 1024; norm_num)
  have hsqrt : 16 * Real.sqrt (1 - (p₀ : ℝ)) = 1 / 2 := by
    change 16 * Real.sqrt (1 - 1023 / 1024) = 1 / 2; rw [show (1 : ℝ) - 1023 / 1024 =
      (1 / 32 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have htsum : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2)) = 1 / 2 := by
    rw [((hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2).mpr
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))).tsum_eq,
      Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [hsqrt, show 1 - (p₀ : ℝ) = 1 / 1024 by change 1 - (1023 : ℝ) / 1024 = 1 / 1024; norm_num,
    htsum] at hbound; linarith [orientedTheta_mono (Subtype.mk_le_mk.mpr hp : p₀ ≤ p)]

/-- Strict positivity $\theta_{\mathrm{op}}(p) > 0$ for every $p \in [1023 / 1024, 1]$. -/
theorem orientedTheta_pos_of_le {p : unitInterval} (hp : (1023 : ℝ) / 1024 ≤ (p : ℝ)) :
    0 < orientedTheta p := lt_of_lt_of_le (by norm_num) (orientedTheta_ge_of_le hp)

/-- **Upper critical bound**: $p_c^{\mathrm{op}} \le 1023 / 1024$. -/
theorem orientedCritProb_le : orientedCritProb ≤ 1023 / 1024 :=
  orientedCritProb_def ▸ csSup_le ⟨0, 0, orientedTheta_zero, rfl⟩ fun _ ⟨_, hq, heq⟩ ↦ by
    subst heq; by_contra hgt; push Not at hgt; exact (orientedTheta_pos_of_le hgt.le).ne' hq

/-- Strict nontriviality of supercritical oriented percolation: $p_c^{\mathrm{op}} < 1$. -/
theorem orientedCritProb_lt_one : orientedCritProb < 1 :=
  orientedCritProb_le.trans_lt (by norm_num)

/-- **Oriented critical bounds**: $1 / 2 \le p_c^{\mathrm{op}} \le 1023 / 1024$. -/
theorem orientedCritProb_bounds : (1 : ℝ) / 2 ≤ orientedCritProb ∧ orientedCritProb ≤ 1023 / 1024 :=
  ⟨half_le_orientedCritProb, orientedCritProb_le⟩

/-- Non-vacuity witness: $p_1 = 1 / 4 \in (0, 1)$ with $\theta_{\mathrm{op}}(p_1) = 0$ and
$p_2 = 1023 / 1024 < 1$ with $\theta_{\mathrm{op}}(p_2) \ge 895 / 1024 > 0$. -/
theorem exists_subcritical_and_supercritical_orientedTheta_witness :
    ∃ p₁ p₂ : unitInterval, 0 < (p₁ : ℝ) ∧ orientedTheta p₁ = 0 ∧
      (p₂ : ℝ) < 1 ∧ (895 : ℝ) / 1024 ≤ orientedTheta p₂ ∧ 0 < orientedTheta p₂ :=
  ⟨⟨1 / 4, by constructor <;> norm_num⟩, ⟨1023 / 1024, by constructor <;> norm_num⟩,
    by norm_num, orientedTheta_eq_zero_of_lt_half (by norm_num),
    by norm_num, orientedTheta_ge_of_le (by norm_num), orientedTheta_pos_of_le (by norm_num)⟩
end PhaseTransition

end ProbabilityTheory
