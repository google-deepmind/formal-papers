module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring
public import PaperLib.Topology.Instances.CantorSpace

import PaperLib.SetTheory.Descriptive.EOne

/-!
# Shift Functional Graph, Tail Equivalence, and Forward-Orbit Markers

This module develops the functional graph $\mathcal{G}_s$ of the left shift `PiNat.shift` on
`ℕ → S`, shift tail equivalence, and the aperiodic forward-orbit marker construction of
Conley–Jackson–Marks–Seward–Tucker-Drob (`[ConJacMarSewTuc20, Lemma 8.3]`):

1. **Shift functional graph and tail equivalence**:
   `PiNat.shiftFunctionalGraph S` ($\mathcal{G}_s$), its path extended metric $\rho_s$
   (`(PiNat.shiftFunctionalGraph S).pathEDist`), shift-iterate distance characterizations
   (`PiNat.edist_shiftFunctionalGraph_le_iff`, `PiNat.pathEDist_shiftFunctionalGraph_le_iff`),
   `PiNat.ShiftTailEquiv` / `PiNat.shiftTailEquivSetoid S` containing `PiNat.tailEquivSetoid S`
   (`PiNat.tailEquiv_le_shiftTailEquiv`), Borelness, bounded degree for finite alphabets, and
   countability of the eventually periodic locus `PiNat.shiftEventuallyPeriodicSet S`.
2. **Forward-hit index and aperiodic forward-orbit markers (`PiNat.exists_shift_forward_marker`)**:
   bounded first-hit index `PiNat.firstHitIn` into a Borel set `M` and, for any finite standard
   Borel alphabet `S` and spacing `L ≥ 1`, extraction of an $L$-forward-spaced,
   $B$-forward-syndetic Borel subset of `(PiNat.shiftEventuallyPeriodicSet S)ᶜ`.

## Main declarations

- `PiNat.shiftFunctionalGraph`, `PiNat.shiftEventuallyPeriodicSet`,
  `PiNat.countable_shiftEventuallyPeriodicSet`, `PiNat.measurableSet_shiftEventuallyPeriodicSet`,
  `PiNat.edist_shiftFunctionalGraph_le_iff`, `PiNat.pathEDist_shiftFunctionalGraph_le_iff`,
  `PiNat.isBorelGraph_shiftFunctionalGraph`, `PiNat.ShiftTailEquiv`,
  `PiNat.shiftTailEquivSetoid`, `PiNat.tailEquiv_le_shiftTailEquiv`,
  `PiNat.reachable_shiftFunctionalGraph_iff`, `PiNat.isBorel_shiftTailEquivSetoid`,
  `PiNat.isCountableBorel_shiftTailEquivSetoid`, `PiNat.hasBoundedDegree_shiftFunctionalGraph`,
  `PiNat.isCountableBorelExtendedMetric_pathEDist_shiftFunctionalGraph`.
- `PiNat.firstHitIn`, `PiNat.exists_forward_marker_of_base`, `PiNat.exists_shift_forward_marker`.

## References

* Petr Naryshkin, Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary
  actions of hyperbolic groups*, arXiv:2306.02056 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Descriptive Function MeasureTheory Set
open scoped ENNReal

namespace PiNat

section ShiftFunctionalGraph

variable (S : Type*)

/-- Symmetrized loop-free functional graph $\mathcal{G}_s$ of the left shift `PiNat.shift` on
`ℕ → S`, where distinct sequences `x ≠ y` are adjacent iff `shift x = y ∨ shift y = x`. -/
def shiftFunctionalGraph : SimpleGraph (ℕ → S) := SimpleGraph.functionalGraph PiNat.shift

lemma shiftFunctionalGraph_def :
    shiftFunctionalGraph S = SimpleGraph.functionalGraph (PiNat.shift : (ℕ → S) → ℕ → S) := rfl

@[simp, grind =]
lemma shiftFunctionalGraph_adj {x y : ℕ → S} :
    (shiftFunctionalGraph S).Adj x y ↔ x ≠ y ∧ (shift x = y ∨ shift y = x) := Iff.rfl

/-- The set of eventually periodic sequences in `ℕ → S`. -/
def shiftEventuallyPeriodicSet : Set (ℕ → S) :=
  {x : ℕ → S | ∃ a b : ℕ, a < b ∧ shift^[a] x = shift^[b] x}

lemma shiftEventuallyPeriodicSet_def :
    shiftEventuallyPeriodicSet S =
      {x : ℕ → S | ∃ a b : ℕ, a < b ∧ shift^[a] x = shift^[b] x} := rfl

@[simp, grind =]
lemma mem_shiftEventuallyPeriodicSet_iff {x : ℕ → S} :
    x ∈ shiftEventuallyPeriodicSet S ↔ ∃ a b : ℕ, a < b ∧ shift^[a] x = shift^[b] x := Iff.rfl

/-- Shift tail equivalence on `ℕ → S`: `∃ a b : ℕ, shift^[a] x = shift^[b] y`. -/
def ShiftTailEquiv {S : Type*} (x y : ℕ → S) : Prop :=
  ∃ a b : ℕ, shift^[a] x = shift^[b] y

lemma shiftTailEquiv_def {S : Type*} (x y : ℕ → S) :
    ShiftTailEquiv x y = ∃ a b : ℕ, shift^[a] x = shift^[b] y := rfl

@[simp, grind =]
lemma shiftTailEquiv_iff {S : Type*} {x y : ℕ → S} :
    ShiftTailEquiv x y ↔ ∃ a b : ℕ, shift^[a] x = shift^[b] y := Iff.rfl

lemma shiftTailEquiv_refl {S : Type*} (x : ℕ → S) : ShiftTailEquiv x x := ⟨0, 0, rfl⟩

lemma ShiftTailEquiv.symm {S : Type*} {x y : ℕ → S} (h : ShiftTailEquiv x y) :
    ShiftTailEquiv y x :=
  let ⟨a, b, hab⟩ := h; ⟨b, a, hab.symm⟩

lemma ShiftTailEquiv.trans {S : Type*} {x y z : ℕ → S}
    (hxy : ShiftTailEquiv x y) (hyz : ShiftTailEquiv y z) : ShiftTailEquiv x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨a + c, d + b, ?_⟩
  calc shift^[a + c] x
      = shift^[c] (shift^[a] x) := by rw [add_comm a c, Function.iterate_add_apply]
    _ = shift^[c] (shift^[b] y) := by rw [hab]
    _ = shift^[b] (shift^[c] y) := by
      rw [← Function.iterate_add_apply, add_comm c b, Function.iterate_add_apply]
    _ = shift^[b] (shift^[d] z) := by rw [hcd]
    _ = shift^[d + b] z := by rw [← Function.iterate_add_apply, add_comm b d]

lemma equivalence_shiftTailEquiv (S : Type*) : Equivalence (@ShiftTailEquiv S) :=
  ⟨shiftTailEquiv_refl, ShiftTailEquiv.symm, ShiftTailEquiv.trans⟩

/-- The `Setoid` on `ℕ → S` induced by shift tail equivalence `PiNat.ShiftTailEquiv`. -/
def shiftTailEquivSetoid : Setoid (ℕ → S) where
  r := ShiftTailEquiv
  iseqv := equivalence_shiftTailEquiv S

@[simp, grind =]
lemma shiftTailEquivSetoid_r {S : Type*} {x y : ℕ → S} :
    (shiftTailEquivSetoid S).r x y ↔ ShiftTailEquiv x y := Iff.rfl

/-- Equal-offset tail equivalence `PiNat.tailEquivSetoid S` is a subrelation of
`PiNat.shiftTailEquivSetoid S`. -/
theorem tailEquiv_le_shiftTailEquiv : tailEquivSetoid S ≤ shiftTailEquivSetoid S := by
  rintro x y ⟨N, hN⟩
  exact ⟨N, N, funext fun n ↦ by simpa [shift_iterate_apply] using hN (n + N) (Nat.le_add_left N n)⟩

variable {S}

lemma mem_shiftEventuallyPeriodicSet_shift_iff {x : ℕ → S} :
    shift x ∈ shiftEventuallyPeriodicSet S ↔ x ∈ shiftEventuallyPeriodicSet S := by
  constructor
  · rintro ⟨a, b, hab, heq⟩
    refine ⟨a + 1, b + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact heq
  · rintro ⟨a, b, hab, heq⟩
    refine ⟨a, b, hab, ?_⟩
    ext k
    have hk := congr_fun heq (k + 1)
    simp only [shift_iterate_apply, shift_apply] at hk ⊢
    rwa [show k + 1 + a = k + a + 1 by omega, show k + 1 + b = k + b + 1 by omega] at hk

lemma mem_shiftEventuallyPeriodicSet_iterate_iff {k : ℕ} {x : ℕ → S} :
    shift^[k] x ∈ shiftEventuallyPeriodicSet S ↔ x ∈ shiftEventuallyPeriodicSet S := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (x := shift x)).trans mem_shiftEventuallyPeriodicSet_shift_iff

lemma mem_shiftEventuallyPeriodicSet_of_shiftTailEquiv {x y : ℕ → S} (hxy : ShiftTailEquiv x y) :
    x ∈ shiftEventuallyPeriodicSet S ↔ y ∈ shiftEventuallyPeriodicSet S := by
  obtain ⟨a, b, hab⟩ := hxy
  rw [← mem_shiftEventuallyPeriodicSet_iterate_iff (k := a), hab,
    mem_shiftEventuallyPeriodicSet_iterate_iff]

lemma eq_of_shift_iterate_eq_of_notMem {x : ℕ → S}
    (hx : x ∉ shiftEventuallyPeriodicSet S) {a b : ℕ}
    (heq : shift^[a] x = shift^[b] x) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (hx ⟨a, b, hab, heq⟩)
  · rfl
  · exact False.elim (hx ⟨b, a, hba, heq.symm⟩)

/-- Countability of the eventually periodic locus `PiNat.shiftEventuallyPeriodicSet S` for any
countable alphabet `S`. -/
lemma countable_shiftEventuallyPeriodicSet [Countable S] :
    (shiftEventuallyPeriodicSet S).Countable := by
  have hsub : shiftEventuallyPeriodicSet S ⊆
      ⋃ (a : ℕ) (b : ℕ) (_ : a < b),
        (fun l : Fin b → S ↦ fun n : ℕ ↦
          if h : n < b then l ⟨n, h⟩ else l ⟨a + (n - a) % (b - a), by
            have := Nat.mod_lt (n - a) (by omega : 0 < b - a); omega⟩) '' Set.univ := by
    rintro x ⟨a, b, hab, heq⟩
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩
    refine ⟨fun i ↦ x i.val, Set.mem_univ _, funext fun n ↦ ?_⟩
    dsimp only
    split_ifs with hn
    · rfl
    · have hper : ∀ q k : ℕ, x (a + q * (b - a) + k) = x (a + k) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          intro k
          have hk := congr_fun heq (q * (b - a) + k)
          simp only [shift_iterate_apply] at hk
          have h1 : a + (q + 1) * (b - a) + k = q * (b - a) + k + b := by
            have hle : a ≤ b := hab.le
            calc a + (q + 1) * (b - a) + k
                = a + (q * (b - a) + (b - a)) + k := by rw [Nat.add_mul, Nat.one_mul]
              _ = q * (b - a) + k + (a + (b - a)) := by omega
              _ = q * (b - a) + k + b := by rw [Nat.add_sub_cancel' hle]
          have h2 : q * (b - a) + k + a = a + q * (b - a) + k := by omega
          rw [h1, ← hk, h2]
          exact ih k
      have hdiv := Nat.div_add_mod (n - a) (b - a)
      have h1 := hper ((n - a) / (b - a)) ((n - a) % (b - a))
      have hna : a ≤ n := by omega
      have hidx : a + (n - a) / (b - a) * (b - a) + (n - a) % (b - a) = n := by
        calc a + (n - a) / (b - a) * (b - a) + (n - a) % (b - a)
            = a + ((b - a) * ((n - a) / (b - a)) + (n - a) % (b - a)) := by ring
          _ = a + (n - a) := by rw [hdiv]
          _ = n := Nat.add_sub_cancel' hna
      rw [hidx] at h1
      exact h1.symm
  exact (Set.countable_iUnion fun a ↦ Set.countable_iUnion fun b ↦
    Set.countable_iUnion fun _ ↦ (Set.countable_univ.image _)).mono hsub

/-- Measurability of `PiNat.shiftEventuallyPeriodicSet S`. -/
lemma measurableSet_shiftEventuallyPeriodicSet [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] :
    MeasurableSet (shiftEventuallyPeriodicSet S) :=
  countable_shiftEventuallyPeriodicSet.measurableSet

lemma shiftFunctionalGraph_adj_self_shift (x : ℕ → S) (hx : shift x ≠ x) :
    (shiftFunctionalGraph S).Adj x (shift x) :=
  ⟨hx.symm, Or.inl rfl⟩

lemma shiftFunctionalGraph_edist_iterate_le (x : ℕ → S) (k : ℕ) :
    (shiftFunctionalGraph S).edist x (shift^[k] x) ≤ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hx : shift x = x
    · rw [hx]; exact (ih x).trans (by exact_mod_cast Nat.le_succ k)
    · have h1 : (shiftFunctionalGraph S).edist x (shift x) = 1 :=
        (shiftFunctionalGraph S).edist_eq_one_iff_adj.mpr (shiftFunctionalGraph_adj_self_shift x hx)
      calc (shiftFunctionalGraph S).edist x (shift^[k] (shift x))
          ≤ (shiftFunctionalGraph S).edist x (shift x) +
              (shiftFunctionalGraph S).edist (shift x) (shift^[k] (shift x)) :=
            (shiftFunctionalGraph S).edist_triangle
        _ ≤ 1 + (k : ℕ∞) := add_le_add (le_of_eq h1) (ih (shift x))
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private lemma walk_length_exists_iterate {x y : ℕ → S} {p : (shiftFunctionalGraph S).Walk x y} :
    ∃ a b : ℕ, a + b ≤ p.length ∧ shift^[a] x = shift^[b] y := by
  induction p with
  | nil => exact ⟨0, 0, le_rfl, rfl⟩
  | @cons u v w hadj q ih =>
    obtain ⟨a, b, hle, heq⟩ := ih
    rcases hadj.2 with huv | hvu
    · subst huv
      rcases a with _ | a
      · refine ⟨1, b, by simp; omega, ?_⟩
        rw [Function.iterate_zero_apply] at heq
        simpa [Function.iterate_one] using heq
      · refine ⟨a + 2, b, by simp; omega, ?_⟩
        rwa [Function.iterate_succ_apply]
    · subst hvu
      rcases a with _ | a
      · refine ⟨0, b + 1, by simp; omega, ?_⟩
        rw [Function.iterate_zero_apply] at heq ⊢
        rw [Function.iterate_succ_apply', ← heq]
      · refine ⟨a, b, by simp; omega, ?_⟩
        rwa [Function.iterate_succ_apply] at heq

/-- Exact characterization of graph distance in `PiNat.shiftFunctionalGraph S`:
`edist x y ≤ r` iff there exist `a, b : ℕ` with `a + b ≤ r` and `shift^[a] x = shift^[b] y`. -/
theorem edist_shiftFunctionalGraph_le_iff {x y : ℕ → S} {r : ℕ} :
    (shiftFunctionalGraph S).edist x y ≤ r ↔
      ∃ a b : ℕ, a + b ≤ r ∧ shift^[a] x = shift^[b] y := by
  constructor
  · intro hle
    have hreach : (shiftFunctionalGraph S).Reachable x y :=
      (shiftFunctionalGraph S).edist_ne_top_iff_reachable.mp
        (lt_of_le_of_lt hle (WithTop.coe_lt_top r)).ne
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    have hdist : p.length ≤ r := by
      have h1 : (p.length : ℕ∞) ≤ r := by rwa [hp]
      exact ENat.natCast_le_natCast.mp h1
    obtain ⟨a, b, hab, heq⟩ := walk_length_exists_iterate (p := p)
    exact ⟨a, b, hab.trans hdist, heq⟩
  · rintro ⟨a, b, hab, heq⟩
    have h1 := shiftFunctionalGraph_edist_iterate_le x a
    have h2 := shiftFunctionalGraph_edist_iterate_le y b
    calc (shiftFunctionalGraph S).edist x y
        ≤ (shiftFunctionalGraph S).edist x (shift^[a] x) +
            (shiftFunctionalGraph S).edist (shift^[a] x) y :=
          (shiftFunctionalGraph S).edist_triangle
      _ = (shiftFunctionalGraph S).edist x (shift^[a] x) +
            (shiftFunctionalGraph S).edist y (shift^[b] y) := by
          congr 1
          rw [heq, SimpleGraph.edist_comm]
      _ ≤ (a : ℕ∞) + (b : ℕ∞) := add_le_add h1 h2
      _ = ((a + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (r : ℕ∞) := ENat.natCast_le_natCast.mpr hab

/-- Extended metric ball characterization for `(PiNat.shiftFunctionalGraph S).pathEDist`. -/
theorem pathEDist_shiftFunctionalGraph_le_iff {x y : ℕ → S} {r : ℕ} :
    (shiftFunctionalGraph S).pathEDist x y ≤ r ↔
      ∃ a b : ℕ, a + b ≤ r ∧ shift^[a] x = shift^[b] y := by
  rw [SimpleGraph.pathEDist_apply, ← ENat.toENNReal_coe r, ENat.toENNReal_le]
  exact edist_shiftFunctionalGraph_le_iff

/-- Connectedness in `PiNat.shiftFunctionalGraph S` coincides with `PiNat.ShiftTailEquiv`. -/
theorem reachable_shiftFunctionalGraph_iff {x y : ℕ → S} :
    (shiftFunctionalGraph S).Reachable x y ↔ ShiftTailEquiv x y := by
  constructor
  · intro ⟨p⟩
    obtain ⟨a, b, _, heq⟩ := walk_length_exists_iterate (p := p)
    exact ⟨a, b, heq⟩
  · rintro ⟨a, b, heq⟩
    exact (shiftFunctionalGraph S).edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt (edist_shiftFunctionalGraph_le_iff.mpr ⟨a, b, le_rfl, heq⟩)
        (WithTop.coe_lt_top (a + b))).ne

/-- `PiNat.shiftFunctionalGraph S` is a Borel graph for any standard Borel alphabet `S`. -/
lemma isBorelGraph_shiftFunctionalGraph [MeasurableSpace S] [StandardBorelSpace S] :
    (shiftFunctionalGraph S).IsBorelGraph :=
  SimpleGraph.isBorelGraph_functionalGraph
    (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1))

/-- `PiNat.shiftTailEquivSetoid S` is a Borel equivalence relation on `ℕ → S` for any standard
Borel alphabet `S`. -/
theorem isBorel_shiftTailEquivSetoid [MeasurableSpace S] [StandardBorelSpace S] :
    (shiftTailEquivSetoid S).IsBorel := by
  rw [Setoid.isBorel_iff]
  have heq : {p : (ℕ → S) × (ℕ → S) | (shiftTailEquivSetoid S) p.1 p.2} =
      ⋃ (a : ℕ) (b : ℕ), {p : (ℕ → S) × (ℕ → S) | shift^[a] p.1 = shift^[b] p.2} := by
    ext ⟨x, y⟩; simp [shiftTailEquivSetoid_r, ShiftTailEquiv]
  rw [heq]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ ?_
  have hs : ∀ k : ℕ, Measurable (shift^[k] : (ℕ → S) → ℕ → S) := fun k ↦
    measurable_pi_iff.mpr fun n ↦ by
      simpa only [shift_iterate_apply] using measurable_pi_apply (n + k)
  exact ((hs a).comp measurable_fst).measurableSet_eq_of_standardBorel ((hs b).comp measurable_snd)

/-- `PiNat.shiftTailEquivSetoid S` is a countable Borel equivalence relation for any countable
standard Borel alphabet `S`. -/
theorem isCountableBorel_shiftTailEquivSetoid [MeasurableSpace S] [StandardBorelSpace S]
    [Countable S] :
    (shiftTailEquivSetoid S).IsCountableBorel := by
  refine ⟨isBorel_shiftTailEquivSetoid, fun x ↦ ?_⟩
  have hsub : {y : ℕ → S | shiftTailEquivSetoid S x y} ⊆
      ⋃ (a : ℕ) (b : ℕ),
        (fun w : Fin b → S ↦ prependWord (List.ofFn w) (shift^[a] x)) '' Set.univ := by
    intro y ⟨a, b, heq⟩
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩
    refine ⟨fun i ↦ y i.val, Set.mem_univ _, funext fun n ↦ ?_⟩
    dsimp only
    by_cases hn : n < b
    · have hlen : n < (List.ofFn fun i : Fin b ↦ y i.val).length := by simpa
      rw [prependWord_apply_of_lt hlen]
      simp
    · have hge : (List.ofFn fun i : Fin b ↦ y i.val).length ≤ n := by
        simpa using Nat.le_of_not_lt hn
      rw [prependWord_apply_of_le hge, List.length_ofFn, shift_iterate_apply]
      have hk := congr_fun heq (n - b)
      simp only [shift_iterate_apply] at hk
      rw [hk, show n - b + b = n by omega]
  exact (Set.countable_iUnion fun a ↦ Set.countable_iUnion fun b ↦
    (Set.countable_univ.image _)).mono hsub

/-- For any finite alphabet `S`, `PiNat.shiftFunctionalGraph S` has bounded degree `Nat.card S + 1`.
-/
theorem hasBoundedDegree_shiftFunctionalGraph [Finite S] :
    (shiftFunctionalGraph S).HasBoundedDegree (Nat.card S + 1) := by
  rw [SimpleGraph.hasBoundedDegree_iff]
  intro x
  have hsub : (shiftFunctionalGraph S).neighborSet x ⊆
      insert (shift x) (Set.range fun s : S ↦ headTail (s, x)) := by
    rintro y ⟨_, rfl | rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨y 0, headTail_zero_shift y⟩
  calc ((shiftFunctionalGraph S).neighborSet x).encard
      ≤ (insert (shift x) (Set.range fun s : S ↦ headTail (s, x))).encard := encard_le_encard hsub
    _ ≤ (Set.range fun s : S ↦ headTail (s, x)).encard + 1 := encard_insert_le _ _
    _ ≤ (Set.univ : Set S).encard + 1 := by
      rw [← Set.image_univ]
      exact add_le_add (Set.encard_image_le _ _) le_rfl
    _ = (Nat.card S + 1 : ℕ∞) := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]

/-- For any finite standard Borel alphabet `S`, `(PiNat.shiftFunctionalGraph S).pathEDist` is a
countable Borel extended metric. -/
theorem isCountableBorelExtendedMetric_pathEDist_shiftFunctionalGraph [MeasurableSpace S]
    [StandardBorelSpace S] [Finite S] :
    IsCountableBorelExtendedMetric (shiftFunctionalGraph S).pathEDist :=
  SimpleGraph.isCountableBorelExtendedMetric_pathEDist_of_hasBoundedDegree
    isBorelGraph_shiftFunctionalGraph hasBoundedDegree_shiftFunctionalGraph

end ShiftFunctionalGraph

section ForwardMarkers

variable {S : Type*}

lemma measurable_shift_iterate [MeasurableSpace S] (k : ℕ) :
    Measurable (shift^[k] : (ℕ → S) → ℕ → S) :=
  measurable_pi_iff.mpr fun n ↦ by
    simpa only [shift_iterate_apply] using measurable_pi_apply (n + k)

/-- Least `k ≤ B` with `shift^[k] x ∈ M`, defaulting to `0` if no such `k` exists. -/
noncomputable def firstHitIn (M : Set (ℕ → S)) (B : ℕ) (x : ℕ → S) : ℕ :=
  @dite _ (∃ k ≤ B, shift^[k] x ∈ M) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

lemma firstHitIn_le {M : Set (ℕ → S)} {B : ℕ} {x : ℕ → S} : firstHitIn M B x ≤ B := by
  classical
  dsimp [firstHitIn]
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).1
  · exact Nat.zero_le B

lemma shift_iterate_firstHitIn_mem {M : Set (ℕ → S)} {B : ℕ} {x : ℕ → S}
    (hx : ∃ k ≤ B, shift^[k] x ∈ M) : shift^[firstHitIn M B x] x ∈ M := by
  classical
  dsimp [firstHitIn]
  rw [dite_eq_left hx]
  exact (@Nat.find_spec _ (Classical.decPred _) hx).2

lemma notMem_of_lt_firstHitIn {M : Set (ℕ → S)} {B : ℕ} {x : ℕ → S} {j : ℕ}
    (hj : j < firstHitIn M B x) : shift^[j] x ∉ M := by
  classical
  dsimp [firstHitIn] at hj
  split_ifs at hj with h
  · intro hmem
    have hle : j ≤ B := le_trans hj.le (@Nat.find_spec _ (Classical.decPred _) h).1
    exact @Nat.find_min _ (Classical.decPred _) h j hj ⟨hle, hmem⟩
  · omega

lemma firstHitIn_eq_of_mem_of_lt_notMem {M : Set (ℕ → S)} {B : ℕ} {x : ℕ → S} {k : ℕ}
    (hkB : k ≤ B) (hk : shift^[k] x ∈ M) (hmin : ∀ j < k, shift^[j] x ∉ M) :
    firstHitIn M B x = k := by
  classical
  have hex : ∃ m ≤ B, shift^[m] x ∈ M := ⟨k, hkB, hk⟩
  dsimp [firstHitIn]
  rw [dite_eq_left hex]
  exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex k ⟨hkB, hk⟩)
    (not_lt.mp fun hlt ↦ hmin _ hlt (@Nat.find_spec _ (Classical.decPred _) hex).2)

lemma measurable_firstHitIn [MeasurableSpace S] {M : Set (ℕ → S)}
    (hM : MeasurableSet M) (B : ℕ) : Measurable (firstHitIn M B) := by
  refine measurable_to_countable' fun m ↦ ?_
  by_cases hm : m ≤ B
  · have hhit : ∀ k : ℕ, MeasurableSet {x : ℕ → S | shift^[k] x ∈ M} :=
      fun k ↦ measurable_shift_iterate k hM
    rcases eq_or_ne m 0 with rfl | hm0
    · have heq : firstHitIn M B ⁻¹' {0} =
          {x : ℕ → S | shift^[0] x ∈ M} ∪
            ⋂ k : Fin (B + 1), {x : ℕ → S | shift^[k.val] x ∈ M}ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_iInter,
          mem_compl_iff, Fin.forall_iff, Nat.lt_succ_iff]
        constructor
        · intro h0
          by_cases hex : ∃ k ≤ B, shift^[k] x ∈ M
          · exact Or.inl (h0 ▸ shift_iterate_firstHitIn_mem hex)
          · push Not at hex; exact Or.inr hex
        · rintro (h0 | hno)
          · exact firstHitIn_eq_of_mem_of_lt_notMem (Nat.zero_le B) h0 (fun _ hj ↦ by omega)
          · classical
            have hnot : ¬ ∃ k ≤ B, shift^[k] x ∈ M := by push Not; exact hno
            simp [firstHitIn, hnot]
      rw [heq]
      exact (hhit 0).union (MeasurableSet.iInter fun k ↦ (hhit k.val).compl)
    · have heq : firstHitIn M B ⁻¹' {m} =
          {x : ℕ → S | shift^[m] x ∈ M} ∩ ⋂ k : Fin m, {x : ℕ → S | shift^[k.val] x ∈ M}ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
          mem_compl_iff, Fin.forall_iff]
        constructor
        · intro hm_eq
          have hex : ∃ k ≤ B, shift^[k] x ∈ M := by
            by_contra hno
            classical
            have h0 : firstHitIn M B x = 0 := by simp [firstHitIn, hno]
            exact hm0 (hm_eq.symm.trans h0)
          exact ⟨hm_eq ▸ shift_iterate_firstHitIn_mem hex,
            fun k hk ↦ notMem_of_lt_firstHitIn (hm_eq.symm ▸ hk)⟩
        · rintro ⟨hmem, hmin⟩
          exact firstHitIn_eq_of_mem_of_lt_notMem hm hmem hmin
      rw [heq]
      exact (hhit m).inter (MeasurableSet.iInter fun k ↦ (hhit k.val).compl)
  · have hemp : firstHitIn M B ⁻¹' {m} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro heq
      exact hm (heq ▸ firstHitIn_le)
    rw [hemp]
    exact MeasurableSet.empty

lemma measurable_shift_iterate_of_le [MeasurableSpace S] {τ : (ℕ → S) → ℕ}
    (hτ_meas : Measurable τ) {K : ℕ} (hτ_le : ∀ x, τ x ≤ K) :
    Measurable (fun x : ℕ → S ↦ shift^[τ x] x) := by
  intro U hU
  have heq : (fun x : ℕ → S ↦ shift^[τ x] x) ⁻¹' U =
      ⋃ k : Fin (K + 1), (τ ⁻¹' {k.val}) ∩ (shift^[k.val] ⁻¹' U) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, Fin.exists_iff]
    refine ⟨fun hx ↦ ⟨τ x, Nat.lt_succ_of_le (hτ_le x), rfl, hx⟩, ?_⟩
    rintro ⟨k, _, hk, hx⟩
    rwa [hk]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hτ_meas (measurableSet_singleton k.val)).inter (measurable_shift_iterate k.val hU)

/-- Given an already `B₀`-forward-syndetic Borel subset `M₀ ⊆ (shiftEventuallyPeriodicSet S)ᶜ`,
extract an `L`-forward-spaced, `B₁`-forward-syndetic Borel subset `M₁ ⊆ M₀`. -/
theorem exists_forward_marker_of_base [MeasurableSpace S] [StandardBorelSpace S] [Finite S]
    {M₀ : Set (ℕ → S)} (hM₀_meas : MeasurableSet M₀)
    (hM₀_ap : M₀ ⊆ (shiftEventuallyPeriodicSet S)ᶜ) {B₀ : ℕ}
    (hM₀_syn : ∀ x ∉ shiftEventuallyPeriodicSet S, ∃ k ≤ B₀, shift^[k] x ∈ M₀)
    (L : ℕ) :
    ∃ (M₁ : Set (ℕ → S)) (B₁ : ℕ),
      MeasurableSet M₁ ∧ M₁ ⊆ M₀ ∧
        (∀ x ∈ M₁, ∀ k ∈ Finset.Icc 1 L, shift^[k] x ∉ M₁) ∧
        (∀ x ∉ shiftEventuallyPeriodicSet S, ∃ k ≤ B₁, shift^[k] x ∈ M₁) := by
  classical
  let τ : (ℕ → S) → ℕ := fun x ↦ 1 + firstHitIn M₀ B₀ (shift x)
  let T : (ℕ → S) → (ℕ → S) := fun x ↦ shift^[τ x] x
  have hτ_meas : Measurable τ :=
    measurable_const.add ((measurable_firstHitIn hM₀_meas B₀).comp (measurable_shift_iterate 1))
  have hτ_ge : ∀ x : ℕ → S, 1 ≤ τ x := fun x ↦ Nat.le_add_right 1 _
  have hτ_le : ∀ x : ℕ → S, τ x ≤ B₀ + 1 := fun x ↦ by
    have := firstHitIn_le (M := M₀) (B := B₀) (x := shift x)
    dsimp [τ]; omega
  have hT_meas : Measurable T := measurable_shift_iterate_of_le hτ_meas hτ_le
  have hT_mem : ∀ x ∉ shiftEventuallyPeriodicSet S, T x ∈ M₀ := fun x hx ↦ by
    have hsx : shift x ∉ shiftEventuallyPeriodicSet S := by
      rwa [mem_shiftEventuallyPeriodicSet_shift_iff]
    have hhit := shift_iterate_firstHitIn_mem (hM₀_syn (shift x) hsx)
    dsimp [T, τ]
    rwa [add_comm 1 _, Function.iterate_add_apply, Function.iterate_one]
  have hT_min : ∀ {x : ℕ → S} {j : ℕ}, 1 ≤ j → j < τ x → shift^[j] x ∉ M₀ := by
    intro x j hj1 hjlt
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' < firstHitIn M₀ B₀ (shift x) := by dsimp [τ] at hjlt; omega
    simpa [Function.iterate_succ_apply] using notMem_of_lt_firstHitIn hj'
  have hT_iter_shift : ∀ (k : ℕ) (x : ℕ → S),
      ∃ m : ℕ, k ≤ m ∧ m ≤ k * (B₀ + 1) ∧ T^[k] x = shift^[m] x := by
    intro k
    induction k with
    | zero => intro x; exact ⟨0, le_rfl, by simp, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨m, hkm, hmle, heq⟩ := ih (T x)
      refine ⟨m + τ x, by have := hτ_ge x; omega, ?_, ?_⟩
      · calc m + τ x ≤ k * (B₀ + 1) + (B₀ + 1) := Nat.add_le_add hmle (hτ_le x)
          _ = (k + 1) * (B₀ + 1) := by ring
      · rw [Function.iterate_succ_apply, heq]
        dsimp [T]
        rw [← Function.iterate_add_apply]
  let G : SimpleGraph (ℕ → S) :=
    { Adj := fun x y ↦ x ≠ y ∧ x ∈ M₀ ∧ y ∈ M₀ ∧
        ∃ k ∈ Finset.Icc 1 L, T^[k] x = y ∨ T^[k] y = x
      symm := ⟨fun _ _ ⟨hne, hx, hy, k, hk, hor⟩ ↦ ⟨hne.symm, hy, hx, k, hk, hor.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG_borel : G.IsBorelGraph := by
    rw [SimpleGraph.isBorelGraph_iff]
    have hne : MeasurableSet {p : (ℕ → S) × (ℕ → S) | p.1 ≠ p.2} :=
      (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl
    have heq : {p : (ℕ → S) × (ℕ → S) | G.Adj p.1 p.2} =
        {p : (ℕ → S) × (ℕ → S) | p.1 ≠ p.2} ∩
          ({p : (ℕ → S) × (ℕ → S) | p.1 ∈ M₀} ∩ {p : (ℕ → S) × (ℕ → S) | p.2 ∈ M₀}) ∩
          ⋃ k : Fin L,
            ({p : (ℕ → S) × (ℕ → S) | T^[k.val + 1] p.1 = p.2} ∪
              {p : (ℕ → S) × (ℕ → S) | T^[k.val + 1] p.2 = p.1}) := by
      ext ⟨x, y⟩
      simp only [G, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_union, Finset.mem_Icc,
        Fin.exists_iff]
      constructor
      · rintro ⟨hne, hx, hy, k, ⟨hk1, hkL⟩, hor⟩
        exact ⟨⟨hne, hx, hy⟩, k - 1, by omega, by simpa [show k - 1 + 1 = k by omega] using hor⟩
      · rintro ⟨⟨hne, hx, hy⟩, k, hkL, hor⟩
        exact ⟨hne, hx, hy, k + 1, ⟨by omega, by omega⟩, hor⟩
    rw [heq]
    refine (hne.inter ((measurable_fst hM₀_meas).inter (measurable_snd hM₀_meas))).inter
      (MeasurableSet.iUnion fun k ↦ ?_)
    have hTk : Measurable (T^[k.val + 1]) := hT_meas.iterate (k.val + 1)
    exact ((hTk.comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd).union
      ((hTk.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst)
  let D : ℕ := L + ∑ m ∈ Finset.Icc 1 (L * (B₀ + 1)), (Nat.card S) ^ m
  have hG_deg : G.HasBoundedDegree D := by
    rw [SimpleGraph.hasBoundedDegree_iff]
    intro x
    let fwd : Set (ℕ → S) := ⋃ k ∈ (Finset.Icc 1 L : Set ℕ), {T^[k] x}
    let bwd : Set (ℕ → S) := ⋃ m ∈ (Finset.Icc 1 (L * (B₀ + 1)) : Set ℕ),
      {y : ℕ → S | shift^[m] y = x}
    have hsub : G.neighborSet x ⊆ fwd ∪ bwd := by
      rintro y ⟨_, _, _, k, hk, rfl | hyx⟩
      · exact Or.inl (Set.mem_biUnion hk rfl)
      · obtain ⟨m, hkm, hmle, heqm⟩ := hT_iter_shift k y
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
        have hm_mem : m ∈ Finset.Icc 1 (L * (B₀ + 1)) :=
          Finset.mem_Icc.mpr ⟨hk1.trans hkm, hmle.trans (Nat.mul_le_mul_right _ hkL)⟩
        exact Or.inr (Set.mem_biUnion hm_mem (heqm.symm.trans hyx))
    have hfwd_card : fwd.encard ≤ L := by
      have hf_eq : fwd = (fun k : Fin L ↦ T^[k.val + 1] x) '' Set.univ := by
        ext y
        simp only [fwd, Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff,
          Set.mem_image, Set.mem_univ, true_and, Fin.exists_iff]
        constructor
        · rintro ⟨k, ⟨hk1, hkL⟩, hy⟩
          exact ⟨k - 1, by omega, by simpa [show k - 1 + 1 = k by omega] using hy.symm⟩
        · rintro ⟨k, hkL, hy⟩
          exact ⟨k + 1, ⟨by omega, by omega⟩, hy.symm⟩
      rw [hf_eq]
      calc ((fun k : Fin L ↦ T^[k.val + 1] x) '' Set.univ).encard
          ≤ (Set.univ : Set (Fin L)).encard := Set.encard_image_le _ _
        _ = L := by simp
    have hbwd_card : bwd.encard ≤ ∑ m ∈ Finset.Icc 1 (L * (B₀ + 1)), (Nat.card S) ^ m := by
      have hb_m : ∀ m : ℕ, {y : ℕ → S | shift^[m] y = x}.encard ≤ (Nat.card S) ^ m := by
        intro m
        have himg : {y : ℕ → S | shift^[m] y = x} ⊆
            (fun w : Fin m → S ↦ prependWord (List.ofFn w) x) '' Set.univ := by
          intro y hy
          refine ⟨fun i ↦ y i.val, Set.mem_univ _, funext fun n ↦ ?_⟩
          dsimp only
          by_cases hn : n < m
          · have hlen : n < (List.ofFn fun i : Fin m ↦ y i.val).length := by simpa
            rw [prependWord_apply_of_lt hlen]
            simp
          · have hge : (List.ofFn fun i : Fin m ↦ y i.val).length ≤ n := by
              simpa using Nat.le_of_not_lt hn
            rw [prependWord_apply_of_le hge, List.length_ofFn]
            have hk := congr_fun hy (n - m)
            simpa [shift_iterate_apply, show n - m + m = n by omega] using hk.symm
        calc ({y : ℕ → S | shift^[m] y = x}).encard
            ≤ ((fun w : Fin m → S ↦ prependWord (List.ofFn w) x) '' Set.univ).encard :=
              encard_le_encard himg
          _ ≤ (Set.univ : Set (Fin m → S)).encard := Set.encard_image_le _ _
          _ = ((Nat.card S) ^ m : ℕ) := by
            rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fun, Nat.card_fin]
      have hfin_bi : ∀ s : Finset ℕ,
          (⋃ m ∈ (s : Set ℕ), {y : ℕ → S | shift^[m] y = x}).encard ≤
            ∑ m ∈ s, ({y : ℕ → S | shift^[m] y = x}).encard := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert m s hms ih =>
          have heq : (⋃ k ∈ (insert m s : Finset ℕ), {y : ℕ → S | shift^[k] y = x}) =
              {y : ℕ → S | shift^[m] y = x} ∪
                ⋃ k ∈ (s : Set ℕ), {y : ℕ → S | shift^[k] y = x} := by
            ext y; simp
          rw [Finset.coe_insert, Finset.sum_insert hms]
          have heq' : (⋃ k ∈ insert m (s : Set ℕ), {y : ℕ → S | shift^[k] y = x}) =
              {y : ℕ → S | shift^[m] y = x} ∪
                ⋃ k ∈ (s : Set ℕ), {y : ℕ → S | shift^[k] y = x} := by
            simp
          rw [heq']
          exact (encard_union_le _ _).trans (add_le_add_right ih _)
      calc bwd.encard
          ≤ ∑ m ∈ Finset.Icc 1 (L * (B₀ + 1)), ({y : ℕ → S | shift^[m] y = x}).encard := hfin_bi _
        _ ≤ ∑ m ∈ Finset.Icc 1 (L * (B₀ + 1)), ((Nat.card S) ^ m : ℕ∞) :=
            Finset.sum_le_sum fun m _ ↦ hb_m m
        _ = ((∑ m ∈ Finset.Icc 1 (L * (B₀ + 1)), (Nat.card S) ^ m : ℕ) : ℕ∞) := by push_cast; rfl
    calc (G.neighborSet x).encard
        ≤ (fwd ∪ bwd).encard := encard_le_encard hsub
      _ ≤ fwd.encard + bwd.encard := encard_union_le _ _
      _ ≤ (L : ℕ∞) + (∑ m ∈ Finset.Icc 1 (L * (B₀ + 1)), (Nat.card S) ^ m : ℕ) :=
          add_le_add hfwd_card hbwd_card
      _ = (D : ℕ∞) := by dsimp [D]; push_cast; rfl
  let c : (ℕ → S) → Fin (D + 1) := G.kstColoring D
  have hc : G.IsBorelProperColoring c := hG_borel.isBorelProperColoring_kstColoring hG_deg
  let stage : ℕ → Set (ℕ → S) := Nat.rec ∅ fun i s ↦
    s ∪ {x ∈ M₀ | (c x).val = i ∧ ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ s}
  have hstage_sub : ∀ i : ℕ, stage i ⊆ M₀ := by
    intro i
    induction i with
    | zero => exact Set.empty_subset _
    | succ i ih =>
      rintro x (hx | ⟨hxM₀, _⟩)
      · exact ih hx
      · exact hxM₀
  have hstage_mono : ∀ {i j : ℕ}, i ≤ j → stage i ⊆ stage j :=
    fun {i j} hij ↦ monotone_nat_of_le_succ (fun n x hx ↦ Or.inl hx) hij
  have hstage_meas : ∀ i : ℕ, MeasurableSet (stage i) := by
    intro i
    induction i with
    | zero => exact MeasurableSet.empty
    | succ i ih =>
      change MeasurableSet
        (stage i ∪ {x ∈ M₀ | (c x).val = i ∧ ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ stage i})
      have hc_eq : {x : ℕ → S | (c x).val = i} = c ⁻¹' {fin : Fin (D + 1) | fin.val = i} := rfl
      have hfin_eq : {x : ℕ → S | ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ stage i} =
          ⋂ k : Fin L, (T^[k.val + 1]) ⁻¹' (stage i)ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, Finset.mem_Icc,
          Fin.forall_iff]
        exact ⟨fun h k hk ↦ h (k + 1) ⟨by omega, by omega⟩,
          fun h k ⟨hk1, hkL⟩ ↦ by simpa [show k - 1 + 1 = k by omega] using h (k - 1) (by omega)⟩
      have hc_meas : MeasurableSet {x : ℕ → S | (c x).val = i} := by
        rw [hc_eq]
        exact hc.measurable MeasurableSet.of_discrete
      have hfor_meas : MeasurableSet {x : ℕ → S | ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ stage i} := by
        rw [hfin_eq]
        exact MeasurableSet.iInter fun k ↦ (hT_meas.iterate (k.val + 1)) ih.compl
      have hinter : {x ∈ M₀ | (c x).val = i ∧ ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ stage i} =
          M₀ ∩ ({x : ℕ → S | (c x).val = i} ∩
            {x : ℕ → S | ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ stage i}) := by
        ext x; simp only [mem_ofPred_eq, mem_inter_iff]
      rw [hinter]
      exact ih.union (hM₀_meas.inter (hc_meas.inter hfor_meas))
  let M : Set (ℕ → S) := stage (D + 1)
  let M₁ : Set (ℕ → S) := {x ∈ M | ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ M}
  have hM_meas : MeasurableSet M := hstage_meas (D + 1)
  have hM₁_meas : MeasurableSet M₁ := by
    have heq : M₁ = M ∩ ⋂ k : Fin L, (T^[k.val + 1]) ⁻¹' Mᶜ := by
      ext x
      simp only [M₁, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff,
        Finset.mem_Icc, Fin.forall_iff]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun k hk ↦ h (k + 1) ⟨by omega, by omega⟩⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, fun k ⟨hk1, hkL⟩ ↦ by
          simpa [show k - 1 + 1 = k by omega] using h (k - 1) (by omega)⟩⟩
    rw [heq]
    exact hM_meas.inter (MeasurableSet.iInter fun k ↦ (hT_meas.iterate (k.val + 1)) hM_meas.compl)
  have hM₁_sub_M : M₁ ⊆ M := fun _ h ↦ h.1
  have hM₁_sub_M₀ : M₁ ⊆ M₀ := hM₁_sub_M.trans (hstage_sub (D + 1))
  have hT_spaced : ∀ x ∈ M₁, ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ M₁ :=
    fun x hx k hk hmem ↦ hx.2 k hk (hM₁_sub_M hmem)
  have hshift_to_T : ∀ {u : ℕ → S} {m : ℕ}, u ∈ M₀ → 1 ≤ m → shift^[m] u ∈ M₀ →
      ∃ k ∈ Finset.Icc 1 m, T^[k] u = shift^[m] u := by
    intro u m
    induction m using Nat.strong_induction_on generalizing u with
    | _ m ih =>
      intro hu hm1 hmu
      have hτ_le_m : τ u ≤ m := by
        by_contra hlt
        exact hT_min hm1 (not_le.mp hlt) hmu
      rcases eq_or_lt_of_le hτ_le_m with hτm | hτm
      · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩, by simp [T, hτm]⟩
      · have hu' : T u ∈ M₀ := by
          have hmem : shift^[m] u ∉ shiftEventuallyPeriodicSet S := hM₀_ap hmu
          have hu_ap : u ∉ shiftEventuallyPeriodicSet S := by
            rwa [← mem_shiftEventuallyPeriodicSet_iterate_iff (k := m)]
          exact hT_mem u hu_ap
        have hm'1 : 1 ≤ m - τ u := by omega
        have hm'lt : m - τ u < m := by have := hτ_ge u; omega
        have hshift' : shift^[m - τ u] (T u) ∈ M₀ := by
          dsimp [T]
          rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hτ_le_m]
        obtain ⟨k', hk', heq'⟩ := ih (m - τ u) hm'lt hu' hm'1 hshift'
        have hk'_mem := Finset.mem_Icc.mp hk'
        refine ⟨k' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Function.iterate_succ_apply, heq']
        dsimp [T]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hτ_le_m]
  have hshift_spaced : ∀ x ∈ M₁, ∀ k ∈ Finset.Icc 1 L, shift^[k] x ∉ M₁ := by
    intro x hx k hk hmem
    have hxM₀ : x ∈ M₀ := hM₁_sub_M₀ hx
    have hmemM₀ : shift^[k] x ∈ M₀ := hM₁_sub_M₀ hmem
    have hk_mem := Finset.mem_Icc.mp hk
    obtain ⟨j, hj, heqj⟩ := hshift_to_T hxM₀ hk_mem.1 hmemM₀
    have hj_mem := Finset.mem_Icc.mp hj
    exact hT_spaced x hx j (Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans hk_mem.2⟩) (heqj ▸ hmem)
  have hM_step : ∀ x ∈ M₀, x ∉ M → ∃ k ∈ Finset.Icc 1 L, T^[k] x ∈ M := by
    intro x hxM₀ hxM
    have hxi : x ∉ stage ((c x).val + 1) :=
      fun h ↦ hxM (hstage_mono (Nat.succ_le_of_lt (c x).isLt) h)
    have hnot : ¬ ∀ k ∈ Finset.Icc 1 L, T^[k] x ∉ stage (c x).val := by
      intro hall
      exact hxi (Or.inr ⟨hxM₀, rfl, hall⟩)
    push Not at hnot
    obtain ⟨k, hk, hmem⟩ := hnot
    exact ⟨k, hk, hstage_mono (c x).isLt.le hmem⟩
  have hM_chain : ∀ {x y : ℕ → S} {k : ℕ}, x ∈ M → y ∈ M →
      k ∈ Finset.Icc 1 L → T^[k] x = y → (c x).val < (c y).val := by
    intro x y k hxM hyM hk heq
    have hxM₀ : x ∈ M₀ := hstage_sub (D + 1) hxM
    have hyM₀ : y ∈ M₀ := hstage_sub (D + 1) hyM
    have hx_ap : x ∉ shiftEventuallyPeriodicSet S := hM₀_ap hxM₀
    have hne : x ≠ y := by
      intro hxy
      obtain ⟨m, hm1, _, heqm⟩ := hT_iter_shift k x
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hm_pos : 0 < m := lt_of_lt_of_le hk1 hm1
      have hper : shift^[0] x = shift^[m] x := by
        simpa using hxy.trans (heq.symm.trans heqm)
      exact hx_ap ⟨0, m, hm_pos, hper⟩
    have hadj : G.Adj x y := ⟨hne, hxM₀, hyM₀, k, hk, Or.inl heq⟩
    have hc_ne : c x ≠ c y := hc.ne_of_adj hadj
    have hnot_in_stage : ∀ z : ℕ → S, ∀ i : ℕ, z ∈ stage (i + 1) → z ∉ stage i → (c z).val = i := by
      intro z i hz1 hz0
      rcases hz1 with h | ⟨_, hci, _⟩
      · exact absurd h hz0
      · exact hci
    have hx_stage : x ∈ stage ((c x).val + 1) := by
      have hex : ∃ n : ℕ, x ∈ stage n := ⟨D + 1, hxM⟩
      let j := @Nat.find _ (Classical.decPred _) hex
      have hj1 : x ∈ stage j := @Nat.find_spec _ (Classical.decPred _) hex
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · simp [stage, hj0] at hj1
      · have hj0 : x ∉ stage (j - 1) := @Nat.find_min _ (Classical.decPred _) hex
          (j - 1) (Nat.sub_lt hjpos Nat.one_pos)
        have hj1' : x ∈ stage (j - 1 + 1) := by rwa [Nat.sub_add_cancel hjpos]
        rw [hnot_in_stage x (j - 1) hj1' hj0]
        exact hj1'
    have hy_not_stage : y ∉ stage (c x).val := by
      intro hy_in
      have hex : ∃ n : ℕ, x ∈ stage n := ⟨(c x).val + 1, hx_stage⟩
      let j := @Nat.find _ (Classical.decPred _) hex
      have hj1 : x ∈ stage j := @Nat.find_spec _ (Classical.decPred _) hex
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · simp [stage, hj0] at hj1
      · have hj0 : x ∉ stage (j - 1) :=
          @Nat.find_min _ (Classical.decPred _) hex (j - 1)
            (Nat.sub_lt hjpos Nat.one_pos)
        have hj1' : x ∈ stage (j - 1 + 1) := by rwa [Nat.sub_add_cancel hjpos]
        have hcj : (c x).val = j - 1 := hnot_in_stage x (j - 1) hj1' hj0
        rcases hj1' with h | ⟨_, _, hall⟩
        · exact absurd h hj0
        · have hy_in' : y ∈ stage (j - 1) := hcj ▸ hy_in
          exact hall k hk (heq ▸ hy_in')
    have hy_ge : (c x).val ≤ (c y).val := by
      by_contra hlt
      have hle : (c y).val + 1 ≤ (c x).val := Nat.lt_iff_add_one_le.mp (not_le.mp hlt)
      have hy_stage : y ∈ stage ((c y).val + 1) := by
        have hex : ∃ n : ℕ, y ∈ stage n := ⟨D + 1, hyM⟩
        let j := @Nat.find _ (Classical.decPred _) hex
        have hj1 : y ∈ stage j := @Nat.find_spec _ (Classical.decPred _) hex
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · simp [stage, hj0] at hj1
        · have hj0 : y ∉ stage (j - 1) := @Nat.find_min _ (Classical.decPred _) hex
            (j - 1) (Nat.sub_lt hjpos Nat.one_pos)
          have hj1' : y ∈ stage (j - 1 + 1) := by rwa [Nat.sub_add_cancel hjpos]
          rw [hnot_in_stage y (j - 1) hj1' hj0]
          exact hj1'
      exact hy_not_stage (hstage_mono hle hy_stage)
    exact lt_of_le_of_ne hy_ge (fun heq_c ↦ hc_ne (Fin.ext heq_c))
  have hM_reach_M₁ : ∀ r : ℕ, ∀ y ∈ M, D + 1 - (c y).val ≤ r →
      ∃ m ≤ (r - 1) * L, T^[m] y ∈ M₁ := by
    intro r
    induction r with
    | zero => intro y _ hy; exact absurd hy (by have := (c y).isLt; omega)
    | succ r ih =>
      intro y hyM hr
      rcases em (y ∈ M₁) with hy₁ | hy₁
      · exact ⟨0, Nat.zero_le _, hy₁⟩
      · have hnot : ¬ ∀ k ∈ Finset.Icc 1 L, T^[k] y ∉ M := fun hall ↦ hy₁ ⟨hyM, hall⟩
        push Not at hnot
        obtain ⟨k, hk, hy'M⟩ := hnot
        have hlt := hM_chain hyM hy'M hk rfl
        have hr' : D + 1 - (c (T^[k] y)).val ≤ r := by omega
        obtain ⟨m', hm', hm'_mem⟩ := ih (T^[k] y) hy'M hr'
        have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
        refine ⟨m' + k, ?_, ?_⟩
        · calc m' + k ≤ (r - 1) * L + L := Nat.add_le_add hm' hkL
            _ ≤ r * L := by
              rcases r with _ | r
              · have := (c (T^[k] y)).isLt; omega
              · simp [Nat.add_mul]
        · rwa [Function.iterate_add_apply]
  have hM₀_synd : ∀ y ∈ M₀, ∃ m ≤ (D + 1) * L, T^[m] y ∈ M₁ := by
    intro y hyM₀
    rcases em (y ∈ M) with hyM | hyM
    · obtain ⟨m, hm, hm_mem⟩ := hM_reach_M₁ (D + 1) y hyM (Nat.sub_le _ _)
      exact ⟨m, hm.trans (Nat.mul_le_mul_right L (Nat.sub_le _ _)), hm_mem⟩
    · obtain ⟨k, hk, hy'M⟩ := hM_step y hyM₀ hyM
      obtain ⟨m, hm, hm_mem⟩ := hM_reach_M₁ (D + 1) (T^[k] y) hy'M (Nat.sub_le _ _)
      have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
      refine ⟨m + k, ?_, ?_⟩
      · calc m + k ≤ D * L + L := Nat.add_le_add hm hkL
          _ = (D + 1) * L := by ring
      · rwa [Function.iterate_add_apply]
  refine ⟨M₁, B₀ + (D + 1) * L * (B₀ + 1), hM₁_meas, hM₁_sub_M₀, hshift_spaced, fun x hx ↦ ?_⟩
  obtain ⟨k₀, hk₀_le, hk₀_mem⟩ := hM₀_syn x hx
  obtain ⟨m, hm_le, hm_mem⟩ := hM₀_synd (shift^[k₀] x) hk₀_mem
  obtain ⟨s, _, hs_le, hs_eq⟩ := hT_iter_shift m (shift^[k₀] x)
  refine ⟨s + k₀, ?_, ?_⟩
  · calc s + k₀ ≤ m * (B₀ + 1) + B₀ := Nat.add_le_add hs_le hk₀_le
      _ ≤ (D + 1) * L * (B₀ + 1) + B₀ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) _
      _ = B₀ + (D + 1) * L * (B₀ + 1) := Nat.add_comm _ _
  · rwa [Function.iterate_add_apply, ← hs_eq]

/-- **Aperiodic forward-orbit marker lemma (`[ConJacMarSewTuc20, Lemma 8.3]`)**: for any finite
standard Borel alphabet `S` and spacing `L : ℕ`, there exist a forward-syndetic bound `B : ℕ` and
a Borel subset `M ⊆ (shiftEventuallyPeriodicSet S)ᶜ` that is `L`-forward-spaced and
`B`-forward-syndetic on `(shiftEventuallyPeriodicSet S)ᶜ`. -/
theorem exists_shift_forward_marker [MeasurableSpace S] [StandardBorelSpace S] [Finite S]
    (L : ℕ) :
    ∃ (M : Set (ℕ → S)) (B : ℕ),
      MeasurableSet M ∧ M ⊆ (shiftEventuallyPeriodicSet S)ᶜ ∧
        (∀ x ∈ M, ∀ k ∈ Finset.Icc 1 L, shift^[k] x ∉ M) ∧
        (∀ x ∉ shiftEventuallyPeriodicSet S, ∃ k ≤ B, shift^[k] x ∈ M) :=
  exists_forward_marker_of_base measurableSet_shiftEventuallyPeriodicSet.compl (Subset.refl _)
    (fun _ hx ↦ ⟨0, le_rfl, hx⟩) L

end ForwardMarkers

end PiNat
