module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Instances.Discrete

/-!
# Two-Dimensional Outer-Totalistic Cellular Automata and Conway's Game of Life

This module develops two-dimensional outer-totalistic cellular automata on `ℤ × ℤ → Bool` (such as
Conway's Game of Life `B3/S23`) as global sliding-block codes on the $3 \times 3$ Moore window,
together with finite-support pattern operations, oscillators, still lifes, spaceships, strict
volatility, omniperiodicity, dihedral $D_4$ symmetries, Chebyshev support separation, disjoint
support decoupling, the least-common-multiple oscillator period theorem, and concrete witnesses.

## Main declarations

* `Dynamics.mooreWindow`, `Dynamics.mooreNeighbors`, `Dynamics.mooreLiveCount`: the $3 \times 3$
  Moore window (`card = 9`), punctured $8$-cell Moore neighborhood, and live neighbor counter.
* `Dynamics.outerTotalisticRule`, `Dynamics.outerTotalisticCA`: local rule and global sliding-block
  automaton for birth/survival sets `B, S : Finset ℕ`, with continuity and shift commutation.
* `Dynamics.configUnion`, `Dynamics.configIUnion`, `Dynamics.patternOfFinset`,
  `Dynamics.stepFinset`, `Dynamics.IsFinitePattern`: configuration unions and finite patterns.
* `Dynamics.IsOscillator`, `Dynamics.IsFiniteOscillator`, `Dynamics.IsStillLife`,
  `Dynamics.IsSpaceship`, `Dynamics.IsStrictlyVolatile`, `Dynamics.IsOmniperiodic`: canonical
  dynamical predicates on `ℤ × ℤ → Bool`, with `isOscillator_of_prime_dvd_ne` and `isStillLife_iff`.
* `Dynamics.rot90Config`, `Dynamics.flipXConfig`: dihedral $D_4$ $90^\circ$-rotation and horizontal
  reflection symmetries commuting with every `outerTotalisticCA B S` and its iterates.
* `Dynamics.IsSeparated`, `Dynamics.outerTotalisticCA_configUnion_of_isSeparated`,
  `Dynamics.outerTotalisticCA_iterate_configIUnion_of_isSeparated`,
  `Dynamics.isFiniteOscillator_configUnion_lcm`: Chebyshev support separation, decoupling at
  separation `3` (`0 ∉ B`), and the disjoint LCM period theorem.
* `Dynamics.conwayLife`, `Dynamics.blockConfig`, `Dynamics.blinkerConfig`, `Dynamics.gliderConfig`,
  `Dynamics.not_isOmniperiodic_outerTotalisticCA_empty`: Conway's Game of Life (`B3/S23`), block,
  blinker, glider, separation-`2` counterexample, and non-omniperiodicity of birthless rules.

## References

* Nico Brown, Carson Cheng, Tanner Jacobi, Maia Karpovich, Matthias Merzenich, et al., *Conway's
  Game of Life is Omniperiodic*, arXiv:2312.02799 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Moore window, Moore neighborhood, and outer-totalistic cellular automata -/

section MooreAndOuterTotalistic

/-- The $3 \times 3$ Moore window `{-1, 0, 1} ×ˢ {-1, 0, 1}` around the origin in `ℤ × ℤ`. -/
def mooreWindow : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)

/-- Definitional expansion of `Dynamics.mooreWindow`. -/
theorem mooreWindow_def : mooreWindow = ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ) := rfl

@[simp, grind =] theorem card_mooreWindow : mooreWindow.card = 9 := by decide

@[simp] theorem zero_mem_mooreWindow : (0 : ℤ × ℤ) ∈ mooreWindow := by decide

/-- Explicit pair form `(0, 0) ∈ mooreWindow`. -/
theorem zero_zero_mem_mooreWindow : (0, 0) ∈ mooreWindow := zero_mem_mooreWindow

/-- Membership in `Dynamics.mooreWindow` is equivalent to both coordinates lying in `[-1, 1]`. -/
theorem mem_mooreWindow_iff {d : ℤ × ℤ} :
    d ∈ mooreWindow ↔ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  simp only [mooreWindow_def, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]; omega

/-- The punctured $8$-cell Moore neighborhood `({-1, 0, 1} ×ˢ {-1, 0, 1}).erase (0, 0)`. -/
def mooreNeighbors : Finset (ℤ × ℤ) :=
  (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).erase (0, 0)

/-- Definitional expansion of `Dynamics.mooreNeighbors`. -/
theorem mooreNeighbors_def :
    mooreNeighbors = (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).erase (0, 0) := rfl

/-- `Dynamics.mooreNeighbors` equals `mooreWindow.erase (0, 0)`. -/
theorem mooreNeighbors_eq_erase_mooreWindow : mooreNeighbors = mooreWindow.erase (0, 0) := rfl

@[simp, grind =] theorem card_mooreNeighbors : mooreNeighbors.card = 8 := by decide

@[simp] theorem zero_notMem_mooreNeighbors : (0 : ℤ × ℤ) ∉ mooreNeighbors := by decide

/-- Explicit pair form `(0, 0) ∉ mooreNeighbors`. -/
theorem zero_zero_notMem_mooreNeighbors : (0, 0) ∉ mooreNeighbors := zero_notMem_mooreNeighbors

/-- Every offset in `Dynamics.mooreNeighbors` belongs to `Dynamics.mooreWindow`. -/
theorem mem_mooreWindow_of_mem_mooreNeighbors {d : ℤ × ℤ} (hd : d ∈ mooreNeighbors) :
    d ∈ mooreWindow := Finset.mem_of_mem_erase hd

/-- Membership characterization for `Dynamics.mooreNeighbors`: nonzero offsets in `[-1, 1]²`. -/
theorem mem_mooreNeighbors_iff {d : ℤ × ℤ} :
    d ∈ mooreNeighbors ↔ d ≠ (0, 0) ∧ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  rw [mooreNeighbors_eq_erase_mooreWindow, Finset.mem_erase, mem_mooreWindow_iff]

/-- Number of live (`true`) Moore neighbors of cell `c : ℤ × ℤ` in configuration `x`. -/
def mooreLiveCount (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) : ℕ :=
  (mooreNeighbors.filter fun d ↦ x (c + d) = true).card

/-- Definitional expansion of `Dynamics.mooreLiveCount`. -/
theorem mooreLiveCount_def (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    mooreLiveCount x c = (mooreNeighbors.filter fun d ↦ x (c + d) = true).card := rfl

/-- Every cell has at most `8` live Moore neighbors. -/
theorem mooreLiveCount_le_eight (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) : mooreLiveCount x c ≤ 8 :=
  (Finset.card_filter_le _ _).trans_eq card_mooreNeighbors

/-- Pointwise locality of `Dynamics.mooreLiveCount` on `c + mooreNeighbors`. -/
theorem mooreLiveCount_congr {x₁ x₂ : ℤ × ℤ → Bool} {c : ℤ × ℤ}
    (h : ∀ d ∈ mooreNeighbors, x₁ (c + d) = x₂ (c + d)) :
    mooreLiveCount x₁ c = mooreLiveCount x₂ c :=
  congrArg Finset.card (Finset.filter_congr fun d hd ↦ by rw [h d hd])

@[simp, grind =] theorem mooreLiveCount_shift (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    mooreLiveCount (SymbolicDynamics.FullShift.shift v x) c = mooreLiveCount x (v + c) := by
  rw [mooreLiveCount_def, mooreLiveCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun d _ ↦ ?_)
  rw [SymbolicDynamics.FullShift.shift_apply, add_assoc]

/-- `mooreLiveCount x c = 0` if and only if all `8` Moore neighbors of `c` are `false`. -/
theorem mooreLiveCount_eq_zero_iff {x : ℤ × ℤ → Bool} {c : ℤ × ℤ} :
    mooreLiveCount x c = 0 ↔ ∀ d ∈ mooreNeighbors, x (c + d) = false := by
  simp only [mooreLiveCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Bool.not_eq_true]

/-- Local rule on `mooreWindow` for the outer-totalistic cellular automaton with birth set `B`
and survival set `S`. -/
def outerTotalisticRule (B S : Finset ℕ) (w : mooreWindow → Bool) : Bool :=
  let liveCount := (mooreNeighbors.attach.filter fun d ↦
    w ⟨d.val, mem_mooreWindow_of_mem_mooreNeighbors d.property⟩ = true).card
  if w ⟨(0, 0), zero_zero_mem_mooreWindow⟩ then decide (liveCount ∈ S) else decide (liveCount ∈ B)

/-- Definitional expansion of `Dynamics.outerTotalisticRule`. -/
theorem outerTotalisticRule_def (B S : Finset ℕ) (w : mooreWindow → Bool) :
    outerTotalisticRule B S w =
      let liveCount := (mooreNeighbors.attach.filter fun d ↦
        w ⟨d.val, mem_mooreWindow_of_mem_mooreNeighbors d.property⟩ = true).card
      if w ⟨(0, 0), zero_zero_mem_mooreWindow⟩ then decide (liveCount ∈ S)
      else decide (liveCount ∈ B) := rfl

/-- Two-dimensional outer-totalistic cellular automaton on `ℤ × ℤ → Bool` with birth set `B` and
survival set `S`, realized as the global sliding-block code on `mooreWindow`. -/
def outerTotalisticCA (B S : Finset ℕ) : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) :=
  SymbolicDynamics.FullShift.slidingBlockCode mooreWindow (outerTotalisticRule B S)

/-- Definitional expansion of `Dynamics.outerTotalisticCA`. -/
theorem outerTotalisticCA_def (B S : Finset ℕ) :
    outerTotalisticCA B S =
      SymbolicDynamics.FullShift.slidingBlockCode mooreWindow (outerTotalisticRule B S) := rfl

@[simp, grind =] theorem outerTotalisticCA_apply (B S : Finset ℕ) (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    outerTotalisticCA B S x c =
      if x c then decide (mooreLiveCount x c ∈ S) else decide (mooreLiveCount x c ∈ B) := by
  rw [outerTotalisticCA_def, SymbolicDynamics.FullShift.slidingBlockCode_apply,
    outerTotalisticRule_def]
  have h0 : c + (0, 0) = c := add_zero c
  have hcard :
      (mooreNeighbors.attach.filter fun d ↦ x (c + d.val) = true).card = mooreLiveCount x c := by
    rw [mooreLiveCount_def]
    refine Finset.card_bij (fun d _ ↦ d.val) (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun d hd ↦ ⟨⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hd).2⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨d.property, (Finset.mem_filter.mp hd).2⟩
  dsimp only; rw [h0, hcard]

/-- Locality of `Dynamics.outerTotalisticCA` on `c + mooreWindow`. -/
theorem outerTotalisticCA_apply_congr (B S : Finset ℕ) {x₁ x₂ : ℤ × ℤ → Bool} {c : ℤ × ℤ}
    (h : ∀ d ∈ mooreWindow, x₁ (c + d) = x₂ (c + d)) :
    outerTotalisticCA B S x₁ c = outerTotalisticCA B S x₂ c :=
  SymbolicDynamics.FullShift.slidingBlockCode_apply_congr (outerTotalisticRule B S) h

/-- Every outer-totalistic cellular automaton is continuous on `ℤ × ℤ → Bool`. -/
@[fun_prop] theorem continuous_outerTotalisticCA (B S : Finset ℕ) :
    Continuous (outerTotalisticCA B S) :=
  SymbolicDynamics.FullShift.continuous_slidingBlockCode_of_discrete mooreWindow
    (outerTotalisticRule B S)

/-- Every outer-totalistic cellular automaton commutes with all lattice shifts on `ℤ × ℤ`. -/
theorem outerTotalisticCA_shift (B S : Finset ℕ) (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    outerTotalisticCA B S (SymbolicDynamics.FullShift.shift v x) =
      SymbolicDynamics.FullShift.shift v (outerTotalisticCA B S x) :=
  SymbolicDynamics.FullShift.slidingBlockCode_shift mooreWindow (outerTotalisticRule B S) v x

/-- Every iterate of an outer-totalistic cellular automaton commutes with all lattice shifts. -/
theorem outerTotalisticCA_iterate_shift (B S : Finset ℕ) (t : ℕ) (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    (outerTotalisticCA B S)^[t] (SymbolicDynamics.FullShift.shift v x) =
      SymbolicDynamics.FullShift.shift v ((outerTotalisticCA B S)^[t] x) :=
  Function.Commute.iterate_left (outerTotalisticCA_shift B S v) t x

/-- When `0 ∉ B`, the empty configuration `fun _ ↦ false` is fixed by `outerTotalisticCA B S`. -/
theorem outerTotalisticCA_false_of_zero_notMem {B S : Finset ℕ} (hB : 0 ∉ B) :
    outerTotalisticCA B S (fun _ ↦ false) = fun _ ↦ false := by
  funext c
  have hcnt : mooreLiveCount (fun _ ↦ false) c = 0 := mooreLiveCount_eq_zero_iff.mpr fun _ _ ↦ rfl
  simp [outerTotalisticCA_apply, hcnt, hB]

end MooreAndOuterTotalistic

/-! ### Dihedral $D_4$ symmetries and outer-totalistic equivariance -/

section DihedralSymmetries

/-- $90^\circ$ rotation `rot90Config x p = x (-p.2, p.1)` moving a live cell `(a, b)` to `(b, -a)`.
-/
def rot90Config (x : ℤ × ℤ → Bool) : ℤ × ℤ → Bool := fun p ↦ x (-p.2, p.1)

/-- Definitional expansion of `Dynamics.rot90Config`. -/
theorem rot90Config_def (x : ℤ × ℤ → Bool) : rot90Config x = fun p ↦ x (-p.2, p.1) := rfl

@[simp, grind =]
theorem rot90Config_apply (x : ℤ × ℤ → Bool) (p : ℤ × ℤ) : rot90Config x p = x (-p.2, p.1) := rfl

/-- Fourfold $90^\circ$ rotation equals the identity on `ℤ × ℤ → Bool`. -/
@[simp] theorem rot90Config_iterate_four (x : ℤ × ℤ → Bool) : rot90Config^[4] x = x := by
  funext ⟨a, b⟩; simp [Function.iterate_succ_apply']

/-- Intertwining identity between `rot90Config` and `SymbolicDynamics.FullShift.shift`. -/
theorem rot90Config_shift (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    rot90Config (SymbolicDynamics.FullShift.shift v x) =
      SymbolicDynamics.FullShift.shift (v.2, -v.1) (rot90Config x) := by
  funext ⟨a, b⟩; simp only [rot90Config_apply, SymbolicDynamics.FullShift.shift_apply]
  exact congrArg x (Prod.ext (by simp; omega) (by simp))

/-- Horizontal reflection `flipXConfig x p = x (-p.1, p.2)` on `ℤ × ℤ → Bool`. -/
def flipXConfig (x : ℤ × ℤ → Bool) : ℤ × ℤ → Bool := fun p ↦ x (-p.1, p.2)

/-- Definitional expansion of `Dynamics.flipXConfig`. -/
theorem flipXConfig_def (x : ℤ × ℤ → Bool) : flipXConfig x = fun p ↦ x (-p.1, p.2) := rfl

@[simp, grind =]
theorem flipXConfig_apply (x : ℤ × ℤ → Bool) (p : ℤ × ℤ) : flipXConfig x p = x (-p.1, p.2) := rfl

/-- `flipXConfig` is an involution on `ℤ × ℤ → Bool`. -/
theorem flipXConfig_involutive : Function.Involutive flipXConfig := fun x ↦ by
  funext ⟨a, b⟩; simp

@[simp, grind =] theorem flipXConfig_flipXConfig (x : ℤ × ℤ → Bool) :
    flipXConfig (flipXConfig x) = x := flipXConfig_involutive x

/-- Intertwining identity between `flipXConfig` and `SymbolicDynamics.FullShift.shift`. -/
theorem flipXConfig_shift (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    flipXConfig (SymbolicDynamics.FullShift.shift v x) =
      SymbolicDynamics.FullShift.shift (-v.1, v.2) (flipXConfig x) := by
  funext ⟨a, b⟩; simp only [flipXConfig_apply, SymbolicDynamics.FullShift.shift_apply]
  exact congrArg x (Prod.ext (by simp; omega) rfl)

@[simp, grind =] theorem mooreLiveCount_rot90Config (x : ℤ × ℤ → Bool) (p : ℤ × ℤ) :
    mooreLiveCount (rot90Config x) p = mooreLiveCount x (-p.2, p.1) := by
  have hmem : ∀ d ∈ mooreNeighbors, (-d.2, d.1) ∈ mooreNeighbors := by decide
  have hmem' : ∀ q ∈ mooreNeighbors, (q.2, -q.1) ∈ mooreNeighbors := by decide
  rw [mooreLiveCount_def, mooreLiveCount_def]
  refine Finset.card_bij (fun d _ ↦ (-d.2, d.1)) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_)
    fun q hq ↦ ⟨(q.2, -q.1), ?_, Prod.ext (by simp) (by simp)⟩
  · rcases Finset.mem_filter.mp hd with ⟨hd₁, hd₂⟩
    rw [rot90Config_apply] at hd₂
    exact Finset.mem_filter.mpr ⟨hmem d hd₁,
      (congrArg (fun q ↦ x q = true) (Prod.ext (by simp; omega) (by simp))).mp hd₂⟩
  · exact Prod.ext (by simpa using congrArg Prod.snd h)
      (by have h1 : -d₁.2 = -d₂.2 := congrArg Prod.fst h; omega)
  · rcases Finset.mem_filter.mp hq with ⟨hq₁, hq₂⟩
    refine Finset.mem_filter.mpr ⟨hmem' q hq₁, ?_⟩
    rw [rot90Config_apply]
    exact (congrArg (fun r ↦ x r = true) (Prod.ext (by simp; omega) (by simp))).mpr hq₂

@[simp, grind =] theorem mooreLiveCount_flipXConfig (x : ℤ × ℤ → Bool) (p : ℤ × ℤ) :
    mooreLiveCount (flipXConfig x) p = mooreLiveCount x (-p.1, p.2) := by
  have hmem : ∀ d ∈ mooreNeighbors, (-d.1, d.2) ∈ mooreNeighbors := by decide
  rw [mooreLiveCount_def, mooreLiveCount_def]
  refine Finset.card_bij (fun d _ ↦ (-d.1, d.2)) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_)
    fun q hq ↦ ⟨(-q.1, q.2), ?_, Prod.ext (by simp) rfl⟩
  · rcases Finset.mem_filter.mp hd with ⟨hd₁, hd₂⟩
    rw [flipXConfig_apply] at hd₂
    exact Finset.mem_filter.mpr ⟨hmem d hd₁,
      (congrArg (fun q ↦ x q = true) (Prod.ext (by simp; omega) (by simp))).mp hd₂⟩
  · exact Prod.ext (by have h1 : -d₁.1 = -d₂.1 := congrArg Prod.fst h; omega)
      (by simpa using congrArg Prod.snd h)
  · rcases Finset.mem_filter.mp hq with ⟨hq₁, hq₂⟩
    refine Finset.mem_filter.mpr ⟨hmem q hq₁, ?_⟩
    rw [flipXConfig_apply]
    exact (congrArg (fun r ↦ x r = true) (Prod.ext (by simp; omega) (by simp))).mpr hq₂

/-- Every outer-totalistic cellular automaton commutes with `rot90Config`. -/
theorem outerTotalisticCA_rot90Config (B S : Finset ℕ) (x : ℤ × ℤ → Bool) :
    outerTotalisticCA B S (rot90Config x) = rot90Config (outerTotalisticCA B S x) :=
  funext fun _ ↦ by simp [outerTotalisticCA_apply]

/-- Every iterate of an outer-totalistic cellular automaton commutes with `rot90Config`. -/
theorem outerTotalisticCA_iterate_rot90Config (B S : Finset ℕ) (t : ℕ) (x : ℤ × ℤ → Bool) :
    (outerTotalisticCA B S)^[t] (rot90Config x) = rot90Config ((outerTotalisticCA B S)^[t] x) :=
  Function.Commute.iterate_left (outerTotalisticCA_rot90Config B S) t x

/-- Every outer-totalistic cellular automaton commutes with `flipXConfig`. -/
theorem outerTotalisticCA_flipXConfig (B S : Finset ℕ) (x : ℤ × ℤ → Bool) :
    outerTotalisticCA B S (flipXConfig x) = flipXConfig (outerTotalisticCA B S x) :=
  funext fun _ ↦ by simp [outerTotalisticCA_apply]

/-- Every iterate of an outer-totalistic cellular automaton commutes with `flipXConfig`. -/
theorem outerTotalisticCA_iterate_flipXConfig (B S : Finset ℕ) (t : ℕ) (x : ℤ × ℤ → Bool) :
    (outerTotalisticCA B S)^[t] (flipXConfig x) = flipXConfig ((outerTotalisticCA B S)^[t] x) :=
  Function.Commute.iterate_left (outerTotalisticCA_flipXConfig B S) t x

end DihedralSymmetries

/-! ### Configuration unions, finite patterns, oscillators, spaceships, and omniperiodicity -/

section DynamicalDefinitions

/-- Pointwise Boolean disjunction `c ↦ x c || y c` of two configurations on `ℤ × ℤ`. -/
def configUnion (x y : ℤ × ℤ → Bool) : ℤ × ℤ → Bool := fun c ↦ x c || y c

/-- Definitional expansion of `Dynamics.configUnion`. -/
theorem configUnion_def (x y : ℤ × ℤ → Bool) : configUnion x y = fun c ↦ x c || y c := rfl

@[simp, grind =] theorem configUnion_apply (x y : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    configUnion x y c = (x c || y c) := rfl

/-- Commutativity of `Dynamics.configUnion`. -/
theorem configUnion_comm (x y : ℤ × ℤ → Bool) : configUnion x y = configUnion y x :=
  funext fun c ↦ Bool.or_comm (x c) (y c)

/-- Associativity of `Dynamics.configUnion`. -/
theorem configUnion_assoc (x y z : ℤ × ℤ → Bool) :
    configUnion (configUnion x y) z = configUnion x (configUnion y z) :=
  funext fun c ↦ Bool.or_assoc (x c) (y c) (z c)

@[simp] theorem configUnion_false_left (x : ℤ × ℤ → Bool) : configUnion (fun _ ↦ false) x = x :=
  funext fun c ↦ Bool.false_or (x c)

@[simp] theorem configUnion_false_right (x : ℤ × ℤ → Bool) : configUnion x (fun _ ↦ false) = x :=
  funext fun c ↦ Bool.or_false (x c)

/-- Finite-family Boolean union `c ↦ decide (∃ i ∈ s, xs i c = true)` of configurations. -/
def configIUnion {ι : Type*} (s : Finset ι) (xs : ι → ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  fun c ↦ decide (∃ i ∈ s, xs i c = true)

/-- Definitional expansion of `Dynamics.configIUnion`. -/
theorem configIUnion_def {ι : Type*} (s : Finset ι) (xs : ι → ℤ × ℤ → Bool) :
    configIUnion s xs = fun c ↦ decide (∃ i ∈ s, xs i c = true) := rfl

@[simp, grind =] theorem configIUnion_apply {ι : Type*} (s : Finset ι) (xs : ι → ℤ × ℤ → Bool)
    (c : ℤ × ℤ) : configIUnion s xs c = decide (∃ i ∈ s, xs i c = true) := rfl

@[simp] theorem configIUnion_empty {ι : Type*} (xs : ι → ℤ × ℤ → Bool) :
    configIUnion (∅ : Finset ι) xs = fun _ ↦ false := funext fun _ ↦ by simp

@[simp] theorem configIUnion_singleton {ι : Type*} (i : ι) (xs : ι → ℤ × ℤ → Bool) :
    configIUnion ({i} : Finset ι) xs = xs i := funext fun _ ↦ by simp

/-- Inserting an index into `Dynamics.configIUnion` splits off a `Dynamics.configUnion`. -/
theorem configIUnion_insert {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (xs : ι → ℤ × ℤ → Bool) :
    configIUnion (insert a s) xs = configUnion (xs a) (configIUnion s xs) := by
  funext c
  simp only [configIUnion_apply, Finset.mem_insert, exists_eq_or_imp, configUnion_apply]
  cases xs a c <;> simp

/-- Indicator configuration `c ↦ decide (c ∈ P)` of a finite set `P : Finset (ℤ × ℤ)`. -/
def patternOfFinset (P : Finset (ℤ × ℤ)) : ℤ × ℤ → Bool := fun c ↦ decide (c ∈ P)

/-- Definitional expansion of `Dynamics.patternOfFinset`. -/
theorem patternOfFinset_def (P : Finset (ℤ × ℤ)) : patternOfFinset P = fun c ↦ decide (c ∈ P) := rfl

@[simp, grind =] theorem patternOfFinset_apply (P : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    patternOfFinset P c = decide (c ∈ P) := rfl

@[simp] theorem configUnion_patternOfFinset (P Q : Finset (ℤ × ℤ)) :
    configUnion (patternOfFinset P) (patternOfFinset Q) = patternOfFinset (P ∪ Q) := by
  funext c; simp [configUnion_apply, Bool.decide_or]

/-- Shifting `patternOfFinset P` by `v` translates the live cell finset by `-v`. -/
theorem shift_patternOfFinset (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    SymbolicDynamics.FullShift.shift v (patternOfFinset P) =
      patternOfFinset (P.image fun p ↦ p - v) := by
  funext c
  simp only [SymbolicDynamics.FullShift.shift_apply, patternOfFinset_apply, Finset.mem_image]
  refine decide_eq_decide.mpr ⟨fun h ↦ ⟨v + c, h, add_sub_cancel_left v c⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩; simpa [add_sub_cancel] using hp

/-- Computable finite-set one-step update for `outerTotalisticCA B S` when `0 ∉ B`. -/
def stepFinset (B S : Finset ℕ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (P.biUnion fun p ↦ mooreWindow.image fun d ↦ p - d).filter fun c ↦
    if c ∈ P then (mooreNeighbors.filter fun d ↦ c + d ∈ P).card ∈ S
    else (mooreNeighbors.filter fun d ↦ c + d ∈ P).card ∈ B

/-- Definitional expansion of `Dynamics.stepFinset`. -/
theorem stepFinset_def (B S : Finset ℕ) (P : Finset (ℤ × ℤ)) :
    stepFinset B S P =
      (P.biUnion fun p ↦ mooreWindow.image fun d ↦ p - d).filter fun c ↦
        if c ∈ P then (mooreNeighbors.filter fun d ↦ c + d ∈ P).card ∈ S
        else (mooreNeighbors.filter fun d ↦ c + d ∈ P).card ∈ B := rfl

/-- When `0 ∉ B`, `outerTotalisticCA B S (patternOfFinset P)` equals
`patternOfFinset (stepFinset B S P)`. -/
theorem outerTotalisticCA_patternOfFinset {B S : Finset ℕ} (hB : 0 ∉ B) (P : Finset (ℤ × ℤ)) :
    outerTotalisticCA B S (patternOfFinset P) = patternOfFinset (stepFinset B S P) := by
  funext c
  have hcnt : mooreLiveCount (patternOfFinset P) c =
      (mooreNeighbors.filter fun d ↦ c + d ∈ P).card := by simp [mooreLiveCount_def]
  rw [outerTotalisticCA_apply, hcnt, patternOfFinset_apply, patternOfFinset_apply]
  by_cases hc : c ∈ P
  · have hmem : c ∈ P.biUnion fun p ↦ mooreWindow.image fun d ↦ p - d :=
      Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨0, zero_mem_mooreWindow, sub_zero c⟩⟩
    simp [stepFinset_def, hc, hmem]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine decide_eq_decide.mpr ?_
    rw [stepFinset_def, Finset.mem_filter, ite_eq_right hc]
    refine ⟨fun hmemB ↦ ⟨?_, hmemB⟩, fun h ↦ h.2⟩
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ hB (h0 ▸ hmemB))
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hcd⟩
    exact Finset.mem_biUnion.mpr ⟨c + d, hcd,
      Finset.mem_image.mpr ⟨d, mem_mooreWindow_of_mem_mooreNeighbors hd_mem,
        add_sub_cancel_right c d⟩⟩

/-- Iterated finite-set evolution identity for `outerTotalisticCA B S` when `0 ∉ B`. -/
theorem outerTotalisticCA_iterate_patternOfFinset {B S : Finset ℕ} (hB : 0 ∉ B) (t : ℕ)
    (P : Finset (ℤ × ℤ)) :
    (outerTotalisticCA B S)^[t] (patternOfFinset P) = patternOfFinset ((stepFinset B S)^[t] P) := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, outerTotalisticCA_patternOfFinset hB, ih,
      Function.iterate_succ_apply]

/-- A configuration `x : ℤ × ℤ → Bool` is a **finite pattern** if `{c | x c = true}` is finite. -/
def IsFinitePattern (x : ℤ × ℤ → Bool) : Prop := {c | x c = true}.Finite

/-- Definitional expansion of `Dynamics.IsFinitePattern`. -/
theorem isFinitePattern_def (x : ℤ × ℤ → Bool) : IsFinitePattern x = {c | x c = true}.Finite := rfl

/-- The all-`false` configuration is a finite pattern. -/
theorem IsFinitePattern.false : IsFinitePattern (fun _ ↦ false) := by simp [isFinitePattern_def]

/-- Every `patternOfFinset P` is a finite pattern. -/
theorem isFinitePattern_patternOfFinset (P : Finset (ℤ × ℤ)) :
    IsFinitePattern (patternOfFinset P) :=
  P.finite_toSet.subset fun _ hc ↦ by simpa [patternOfFinset_apply] using hc

/-- Finite patterns are closed under `Dynamics.configUnion`. -/
theorem IsFinitePattern.configUnion {x y : ℤ × ℤ → Bool}
    (hx : IsFinitePattern x) (hy : IsFinitePattern y) :
    IsFinitePattern (Dynamics.configUnion x y) :=
  (hx.union hy).subset fun _ hc ↦ by
    simpa [Set.mem_ofPred_eq, configUnion_apply, Bool.or_eq_true] using hc

/-- Finite patterns are closed under `Dynamics.configIUnion`. -/
theorem IsFinitePattern.configIUnion {ι : Type*} (s : Finset ι) {xs : ι → ℤ × ℤ → Bool}
    (h : ∀ i ∈ s, IsFinitePattern (xs i)) : IsFinitePattern (Dynamics.configIUnion s xs) := by
  refine (s.finite_toSet.biUnion h).subset fun c hc ↦ ?_
  simp only [Set.mem_ofPred_eq, configIUnion_apply, decide_eq_true_eq] at hc
  rcases hc with ⟨i, hi, hxi⟩; exact Set.mem_biUnion hi hxi

/-- Finite patterns are preserved under `SymbolicDynamics.FullShift.shift v`. -/
theorem IsFinitePattern.shift (v : ℤ × ℤ) {x : ℤ × ℤ → Bool} (hx : IsFinitePattern x) :
    IsFinitePattern (SymbolicDynamics.FullShift.shift v x) :=
  hx.preimage (add_right_injective v).injOn

/-- Finite patterns are preserved under `Dynamics.rot90Config`. -/
theorem IsFinitePattern.rot90Config {x : ℤ × ℤ → Bool} (hx : IsFinitePattern x) :
    IsFinitePattern (Dynamics.rot90Config x) :=
  hx.preimage fun _ _ _ _ h ↦ Prod.ext (by have := congrArg Prod.snd h; omega)
    (by have := congrArg Prod.fst h; omega)

/-- Finite patterns are preserved under `Dynamics.flipXConfig`. -/
theorem IsFinitePattern.flipXConfig {x : ℤ × ℤ → Bool} (hx : IsFinitePattern x) :
    IsFinitePattern (Dynamics.flipXConfig x) :=
  hx.preimage fun _ _ _ _ h ↦ Prod.ext (by have := congrArg Prod.fst h; omega)
    (by have := congrArg Prod.snd h; omega)

/-- When `0 ∉ B`, `outerTotalisticCA B S` maps every finite pattern to a finite pattern. -/
theorem isFinitePattern_outerTotalisticCA {B S : Finset ℕ} (hB : 0 ∉ B)
    {x : ℤ × ℤ → Bool} (hx : IsFinitePattern x) : IsFinitePattern (outerTotalisticCA B S x) := by
  refine (mooreWindow.finite_toSet.biUnion fun d _ ↦
    hx.image fun p : ℤ × ℤ ↦ p - d).subset fun c hc ↦ ?_
  simp only [Set.mem_ofPred_eq, outerTotalisticCA_apply] at hc
  by_cases hxc : x c = true
  · exact Set.mem_biUnion zero_mem_mooreWindow ⟨c, hxc, sub_zero c⟩
  · simp only [hxc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    obtain ⟨d, hd⟩ := Finset.card_pos.mp
      (Nat.pos_of_ne_zero fun h0 ↦ hB ((mooreLiveCount_def x c ▸ h0) ▸ hc))
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hcd⟩
    exact Set.mem_biUnion (mem_mooreWindow_of_mem_mooreNeighbors hd_mem)
      ⟨c + d, hcd, add_sub_cancel_right c d⟩

/-- When `0 ∉ B`, every iterate of `outerTotalisticCA B S` preserves finite patterns. -/
theorem isFinitePattern_outerTotalisticCA_iterate {B S : Finset ℕ} (hB : 0 ∉ B) (t : ℕ)
    {x : ℤ × ℤ → Bool} (hx : IsFinitePattern x) :
    IsFinitePattern ((outerTotalisticCA B S)^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact isFinitePattern_outerTotalisticCA hB ih

/-- A configuration `x` is an **oscillator** of period `p` under `F` if `x` is nonempty, `0 < p`,
and `Function.minimalPeriod F x = p`. -/
def IsOscillator (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ) : Prop :=
  (∃ c, x c = true) ∧ 0 < p ∧ Function.minimalPeriod F x = p

/-- Definitional expansion of `Dynamics.IsOscillator`. -/
theorem isOscillator_def (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ) :
    IsOscillator F x p = ((∃ c, x c = true) ∧ 0 < p ∧ Function.minimalPeriod F x = p) := rfl

@[simp, grind =] theorem isOscillator_iff {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool}
    {p : ℕ} : IsOscillator F x p ↔ (∃ c, x c = true) ∧ 0 < p ∧ Function.minimalPeriod F x = p :=
  Iff.rfl

/-- Positivity-guarded equivalence for `Dynamics.IsOscillator`. -/
theorem isOscillator_iff_of_pos {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool} {p : ℕ}
    (hp : 0 < p) : IsOscillator F x p ↔ (∃ c, x c = true) ∧ Function.minimalPeriod F x = p :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hne, hmin⟩ ↦ ⟨hne, hp, hmin⟩⟩

/-- Every oscillator has at least one live cell. -/
theorem IsOscillator.nonempty {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool} {p : ℕ}
    (h : IsOscillator F x p) : ∃ c, x c = true := h.1

/-- Every oscillator has strictly positive period `0 < p`. -/
theorem IsOscillator.pos {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool} {p : ℕ}
    (h : IsOscillator F x p) : 0 < p := h.2.1

/-- Minimal period extraction for `Dynamics.IsOscillator`. -/
theorem IsOscillator.minimalPeriod_eq {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)}
    {x : ℤ × ℤ → Bool} {p : ℕ} (h : IsOscillator F x p) : Function.minimalPeriod F x = p := h.2.2

/-- An oscillator of period `p` is a `p`-periodic point of `F`. -/
theorem IsOscillator.periodic {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool} {p : ℕ}
    (h : IsOscillator F x p) : Function.IsPeriodicPt F p x :=
  h.2.2 ▸ Function.isPeriodicPt_minimalPeriod F x

/-- An oscillator of period `p` satisfies `F^[p] x = x`. -/
theorem IsOscillator.iterate_eq {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool} {p : ℕ}
    (h : IsOscillator F x p) : F^[p] x = x := h.periodic

/-- The forward orbit `t ↦ F^[t] x` of an oscillator of period `p` has exact least period `p`. -/
theorem IsOscillator.hasLeastPeriod_iterate {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)}
    {x : ℤ × ℤ → Bool} {p : ℕ} (h : IsOscillator F x p) : HasLeastPeriod (fun t ↦ F^[t] x) p := by
  refine ⟨h.pos, fun t ↦ ?_, fun k hk hper ↦ ?_⟩
  · change F^[t + p] x = F^[t] x; rw [Function.iterate_add_apply, h.iterate_eq]
  · have hk_per : Function.IsPeriodicPt F k x := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hper 0
    exact Nat.le_of_dvd hk (h.minimalPeriod_eq ▸
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hk_per)

/-- Prime-divisor criterion: if `x` is nonempty, `0 < p`, `F^[p] x = x`, and `F^[p / q] x ≠ x` for
every prime `q ∣ p`, then `IsOscillator F x p`. -/
theorem isOscillator_of_prime_dvd_ne {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)}
    {x : ℤ × ℤ → Bool} {p : ℕ} (hne : ∃ c, x c = true) (hp : 0 < p) (hper : F^[p] x = x)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ p → F^[p / q] x ≠ x) : IsOscillator F x p := by
  refine ⟨hne, hp, ?_⟩
  have hdvd : Function.minimalPeriod F x ∣ p :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (show Function.IsPeriodicPt F p x from hper)
  by_contra hne_per; rcases hdvd with ⟨m, hm⟩
  have hm_gt : 1 < m := by
    have hm0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hm; omega
    have hm1 : m ≠ 1 := fun h1 ↦ hne_per (by simp [h1] at hm; exact hm.symm)
    omega
  let q := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd m with ⟨k, hk⟩
  have hmul : p = q * (Function.minimalPeriod F x * k) := by rw [hm, hk]; ring
  have hdiv : p / q = Function.minimalPeriod F x * k := by
    rw [hmul, Nat.mul_div_cancel_left _ hq_prime.pos]
  exact hprime q hq_prime ⟨_, hmul⟩ (hdiv ▸ (Function.isPeriodicPt_minimalPeriod F x).mul_const k)

/-- A **finite oscillator** of period `p` under `F` is a finite pattern with `IsOscillator F x p`.
-/
def IsFiniteOscillator (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ) : Prop :=
  IsFinitePattern x ∧ IsOscillator F x p

/-- Definitional expansion of `Dynamics.IsFiniteOscillator`. -/
theorem isFiniteOscillator_def (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ) :
    IsFiniteOscillator F x p = (IsFinitePattern x ∧ IsOscillator F x p) := rfl

@[simp, grind =] theorem isFiniteOscillator_iff {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)}
    {x : ℤ × ℤ → Bool} {p : ℕ} :
    IsFiniteOscillator F x p ↔ IsFinitePattern x ∧ IsOscillator F x p := Iff.rfl

/-- A **still life** under `F` is a finite oscillator of period `1`. -/
def IsStillLife (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) : Prop :=
  IsFiniteOscillator F x 1

/-- Definitional expansion of `Dynamics.IsStillLife`. -/
theorem isStillLife_def (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) :
    IsStillLife F x = IsFiniteOscillator F x 1 := rfl

/-- `x` is a still life of `F` if and only if `x` is a nonempty finite pattern fixed by `F`. -/
theorem isStillLife_iff {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool} :
    IsStillLife F x ↔ IsFinitePattern x ∧ (∃ c, x c = true) ∧ F x = x := by
  rw [isStillLife_def, isFiniteOscillator_iff, isOscillator_iff]
  refine ⟨fun ⟨hfin, hne, _, hmin⟩ ↦ ⟨hfin, hne, ?_⟩, fun ⟨hfin, hne, hfix⟩ ↦ ?_⟩
  · have hper : Function.IsPeriodicPt F 1 x := hmin ▸ Function.isPeriodicPt_minimalPeriod F x
    simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hper
  · have hpt : Function.IsPeriodicPt F 1 x := hfix
    exact ⟨hfin, hne, Nat.zero_lt_one,
      Nat.dvd_one.mp (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hpt)⟩

/-- A **spaceship** of period `p` and displacement `v` under `F` is a nonempty finite pattern with
`0 < p`, `v ≠ 0`, `F^[p] x = shift (-v) x`, and `F^[k] x ≠ shift w x` for `0 < k < p`. -/
def IsSpaceship (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ)
    (v : ℤ × ℤ) : Prop :=
  IsFinitePattern x ∧ (∃ c, x c = true) ∧ 0 < p ∧ v ≠ 0 ∧
    F^[p] x = SymbolicDynamics.FullShift.shift (-v) x ∧
    ∀ k, 0 < k → k < p → ∀ w, F^[k] x ≠ SymbolicDynamics.FullShift.shift w x

/-- Definitional expansion of `Dynamics.IsSpaceship`. -/
theorem isSpaceship_def (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ)
    (v : ℤ × ℤ) :
    IsSpaceship F x p v =
      (IsFinitePattern x ∧ (∃ c, x c = true) ∧ 0 < p ∧ v ≠ 0 ∧
        F^[p] x = SymbolicDynamics.FullShift.shift (-v) x ∧
        ∀ k, 0 < k → k < p → ∀ w, F^[k] x ≠ SymbolicDynamics.FullShift.shift w x) := rfl

/-- A finite oscillator `x` of period `p` is **strictly volatile** if every cell ever alive in its
forward orbit has exact least positive cell period `p`. -/
def IsStrictlyVolatile (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ) : Prop :=
  IsFiniteOscillator F x p ∧
    ∀ c, (∃ t, (F^[t] x) c = true) → HasLeastPeriod (fun t ↦ (F^[t] x) c) p

/-- Definitional expansion of `Dynamics.IsStrictlyVolatile`. -/
theorem isStrictlyVolatile_def (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) (x : ℤ × ℤ → Bool) (p : ℕ) :
    IsStrictlyVolatile F x p =
      (IsFiniteOscillator F x p ∧
        ∀ c, (∃ t, (F^[t] x) c = true) → HasLeastPeriod (fun t ↦ (F^[t] x) c) p) := rfl

/-- Every still life is strictly volatile of period `1`. -/
theorem IsStillLife.isStrictlyVolatile {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} {x : ℤ × ℤ → Bool}
    (h : IsStillLife F x) : IsStrictlyVolatile F x 1 := by
  rcases isStillLife_iff.mp h with ⟨_, _, hfix⟩
  have hpt : Function.IsFixedPt F x := hfix
  refine ⟨h, fun c _ ↦ ⟨Nat.zero_lt_one, fun t ↦ ?_, fun k hk _ ↦ hk⟩⟩
  dsimp only; rw [hpt.iterate (t + 1), hpt.iterate t]

/-- A cellular automaton `F` is **omniperiodic** if it has a finite oscillator of every period
`p ≥ 1`. -/
def IsOmniperiodic (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ x, IsFiniteOscillator F x p

/-- Definitional expansion of `Dynamics.IsOmniperiodic`. -/
theorem isOmniperiodic_def (F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) :
    IsOmniperiodic F = ∀ p : ℕ, 1 ≤ p → ∃ x, IsFiniteOscillator F x p := rfl

@[simp, grind =] theorem isOmniperiodic_iff {F : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)} :
    IsOmniperiodic F ↔ ∀ p : ℕ, 1 ≤ p → ∃ x, IsFiniteOscillator F x p := Iff.rfl

end DynamicalDefinitions

/-! ### Chebyshev separation, disjoint-support decoupling, and the LCM period theorem -/

section DecouplingAndLCM

/-- Subsets `A, B ⊆ ℤ × ℤ` are `d`-separated in Chebyshev ($\ell_\infty$) distance if every
`a ∈ A` and `b ∈ B` satisfy `d ≤ max (a.1 - b.1).natAbs (a.2 - b.2).natAbs`. -/
def IsSeparated (A B : Set (ℤ × ℤ)) (d : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, d ≤ max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

/-- Definitional expansion of `Dynamics.IsSeparated`. -/
theorem isSeparated_def (A B : Set (ℤ × ℤ)) (d : ℕ) :
    IsSeparated A B d = ∀ a ∈ A, ∀ b ∈ B, d ≤ max (a.1 - b.1).natAbs (a.2 - b.2).natAbs := rfl

/-- Symmetry of `Dynamics.IsSeparated`. -/
theorem isSeparated_symm {A B : Set (ℤ × ℤ)} {d : ℕ} (h : IsSeparated A B d) :
    IsSeparated B A d := fun b hb a ha ↦ by
  have hab := h a ha b hb
  rwa [← Int.natAbs_neg (a.1 - b.1), neg_sub, ← Int.natAbs_neg (a.2 - b.2), neg_sub] at hab

/-- Monotonicity of `Dynamics.IsSeparated` under shrinking sets and decreasing separation bound. -/
theorem isSeparated_mono {A₁ A₂ B₁ B₂ : Set (ℤ × ℤ)} {d₁ d₂ : ℕ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hd : d₁ ≤ d₂) (h : IsSeparated A₂ B₂ d₂) :
    IsSeparated A₁ B₁ d₁ := fun a ha b hb ↦ hd.trans (h a (hA ha) b (hB hb))

/-- Shifting two configurations by `v` preserves Chebyshev support separation. -/
theorem isSeparated_shift (v : ℤ × ℤ) {x y : ℤ × ℤ → Bool} {d : ℕ} :
    IsSeparated {c | SymbolicDynamics.FullShift.shift v x c = true}
      {c | SymbolicDynamics.FullShift.shift v y c = true} d ↔
      IsSeparated {c | x c = true} {c | y c = true} d := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · have ha' : SymbolicDynamics.FullShift.shift v x (a - v) = true := by
      simpa [SymbolicDynamics.FullShift.shift_apply, add_sub_cancel] using ha
    have hb' : SymbolicDynamics.FullShift.shift v y (b - v) = true := by
      simpa [SymbolicDynamics.FullShift.shift_apply, add_sub_cancel] using hb
    simpa using h (a - v) ha' (b - v) hb'
  · simpa using h (v + a) ha (v + b) hb

/-- Rotating two configurations by $90^\circ$ preserves Chebyshev support separation. -/
theorem isSeparated_rot90 {x y : ℤ × ℤ → Bool} {d : ℕ} :
    IsSeparated {c | rot90Config x c = true} {c | rot90Config y c = true} d ↔
      IsSeparated {c | x c = true} {c | y c = true} d := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · have ha' : rot90Config x (a.2, -a.1) = true := by simpa [rot90Config_apply] using ha
    have hb' : rot90Config y (b.2, -b.1) = true := by simpa [rot90Config_apply] using hb
    have hsep := h (a.2, -a.1) ha' (b.2, -b.1) hb'
    have h1 : ((-a.1) - (-b.1)).natAbs = (a.1 - b.1).natAbs := by omega
    dsimp only at hsep; rwa [h1, max_comm] at hsep
  · have hsep := h (-a.2, a.1) ha (-b.2, b.1) hb
    have h1 : ((-a.2) - (-b.2)).natAbs = (a.2 - b.2).natAbs := by omega
    dsimp only at hsep; rwa [h1, max_comm] at hsep

/-- Positive Chebyshev separation implies disjointness of supports. -/
theorem IsSeparated.disjoint {A B : Set (ℤ × ℤ)} {d : ℕ} (hd : 0 < d) (h : IsSeparated A B d) :
    Disjoint A B := by
  rw [Set.disjoint_left]; intro a ha hb; have hle := h a ha a hb; simp at hle; omega

private lemma outerTotalisticCA_eq_false_of_mooreWindow_false {B S : Finset ℕ} (hB : 0 ∉ B)
    {x : ℤ × ℤ → Bool} {c : ℤ × ℤ} (h : ∀ u ∈ mooreWindow, x (c + u) = false) :
    outerTotalisticCA B S x c = false := by
  have h0 : x c = false := by simpa using h 0 zero_mem_mooreWindow
  have hcnt : mooreLiveCount x c = 0 :=
    mooreLiveCount_eq_zero_iff.mpr fun d hd ↦ h d (mem_mooreWindow_of_mem_mooreNeighbors hd)
  simp [outerTotalisticCA_apply, h0, hcnt, hB]

/-- **Binary disjoint-support decoupling**: when `0 ∉ B` and the live supports of `x` and `y` are
`3`-separated in Chebyshev distance, `outerTotalisticCA B S` distributes over `configUnion x y`. -/
theorem outerTotalisticCA_configUnion_of_isSeparated {B S : Finset ℕ} (hB : 0 ∉ B)
    {x y : ℤ × ℤ → Bool} (hsep : IsSeparated {c | x c = true} {c | y c = true} 3) :
    outerTotalisticCA B S (configUnion x y) =
      configUnion (outerTotalisticCA B S x) (outerTotalisticCA B S y) := by
  funext c; by_cases hy : ∃ v ∈ mooreWindow, y (c + v) = true
  · rcases hy with ⟨v, hv_mem, hv_true⟩
    have hx_false : ∀ u ∈ mooreWindow, x (c + u) = false := fun u hu_mem ↦ by
      by_contra hxu
      have h3 := hsep (c + u) (Bool.eq_true_of_not_eq_false hxu) (c + v) hv_true
      rw [mem_mooreWindow_iff] at hu_mem hv_mem
      have h1 : ((c + u).1 - (c + v).1).natAbs ≤ 2 := by simp only [Prod.fst_add]; omega
      have h2 : ((c + u).2 - (c + v).2).natAbs ≤ 2 := by simp only [Prod.snd_add]; omega
      omega
    have hcongr : outerTotalisticCA B S (configUnion x y) c = outerTotalisticCA B S y c :=
      outerTotalisticCA_apply_congr B S fun u hu ↦ by simp [configUnion_apply, hx_false u hu]
    rw [hcongr, configUnion_apply, outerTotalisticCA_eq_false_of_mooreWindow_false hB hx_false,
      Bool.false_or]
  · push Not at hy
    have hy₀ : ∀ v ∈ mooreWindow, y (c + v) = false := fun v hv ↦ Bool.eq_false_iff.mpr (hy v hv)
    have hcongr : outerTotalisticCA B S (configUnion x y) c = outerTotalisticCA B S x c :=
      outerTotalisticCA_apply_congr B S fun u hu ↦ by simp [configUnion_apply, hy₀ u hu]
    rw [hcongr, configUnion_apply, outerTotalisticCA_eq_false_of_mooreWindow_false hB hy₀,
      Bool.or_false]

/-- **Iterated binary decoupling**: if `0 ∉ B` and `F^[k] x`, `F^[k] y` remain `3`-separated for all
`k < t`, then `F^[t]` distributes over `configUnion x y`. -/
theorem outerTotalisticCA_iterate_configUnion_of_isSeparated {B S : Finset ℕ} (hB : 0 ∉ B)
    {x y : ℤ × ℤ → Bool} {t : ℕ}
    (hsep : ∀ k < t, IsSeparated {c | ((outerTotalisticCA B S)^[k] x) c = true}
      {c | ((outerTotalisticCA B S)^[k] y) c = true} 3) :
    (outerTotalisticCA B S)^[t] (configUnion x y) =
      configUnion ((outerTotalisticCA B S)^[t] x) ((outerTotalisticCA B S)^[t] y) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih fun k hk ↦ hsep k (Nat.lt_succ_of_lt hk),
      outerTotalisticCA_configUnion_of_isSeparated hB (hsep t (Nat.lt_succ_self t)),
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **One-step finite-family decoupling**: when `0 ∉ B` and pairwise distinct members of `xs` over
`s` have `3`-separated supports, `outerTotalisticCA B S` distributes over `configIUnion s xs`. -/
theorem outerTotalisticCA_configIUnion_of_isSeparated {ι : Type*} {B S : Finset ℕ} (hB : 0 ∉ B)
    (s : Finset ι) {xs : ι → ℤ × ℤ → Bool}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsSeparated {c | xs i c = true} {c | xs j c = true} 3) :
    outerTotalisticCA B S (configIUnion s xs) =
      configIUnion s (fun i ↦ outerTotalisticCA B S (xs i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [configIUnion_empty, configIUnion_empty, outerTotalisticCA_false_of_zero_notMem hB]
  | insert a s ha ih =>
    have hsep_as : IsSeparated {c | xs a c = true} {c | configIUnion s xs c = true} 3 := by
      intro c₁ hc₁ c₂ hc₂
      simp only [Set.mem_ofPred_eq, configIUnion_apply, decide_eq_true_eq] at hc₂
      rcases hc₂ with ⟨j, hj, hxj⟩
      exact hsep a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h_eq ↦ ha (h_eq ▸ hj)) c₁ hc₁ c₂ hxj
    rw [configIUnion_insert, outerTotalisticCA_configUnion_of_isSeparated hB hsep_as,
      ih fun i hi j hj ↦ hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj),
      configIUnion_insert]

/-- **Iterated finite-family decoupling**: when `0 ∉ B` and for every `k < t` all pairwise distinct
components in `s` have `3`-separated supports, `(outerTotalisticCA B S)^[t]` distributes over
`configIUnion s xs`. -/
theorem outerTotalisticCA_iterate_configIUnion_of_isSeparated {ι : Type*} {B S : Finset ℕ}
    (hB : 0 ∉ B) (s : Finset ι) {xs : ι → ℤ × ℤ → Bool} {t : ℕ}
    (hsep : ∀ k < t, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      IsSeparated {c | ((outerTotalisticCA B S)^[k] (xs i)) c = true}
        {c | ((outerTotalisticCA B S)^[k] (xs j)) c = true} 3) :
    (outerTotalisticCA B S)^[t] (configIUnion s xs) =
      configIUnion s (fun i ↦ (outerTotalisticCA B S)^[t] (xs i)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih fun k hk ↦ hsep k (Nat.lt_succ_of_lt hk),
      outerTotalisticCA_configIUnion_of_isSeparated hB s (hsep t (Nat.lt_succ_self t))]
    exact congrArg (configIUnion s) (funext fun i ↦ (Function.iterate_succ_apply' _ t _).symm)

private lemma eq_of_configUnion_eq_of_disjoint {x₁ y₁ x₂ y₂ : ℤ × ℤ → Bool}
    (heq : configUnion x₁ y₁ = configUnion x₂ y₂)
    (hd₁ : Disjoint {c | x₁ c = true} {c | y₂ c = true})
    (hd₂ : Disjoint {c | x₂ c = true} {c | y₁ c = true}) : x₁ = x₂ := by
  funext c; have hor := congrFun heq c; simp only [configUnion_apply] at hor
  cases hx₁ : x₁ c <;> cases hx₂ : x₂ c
  · rfl
  · simp [hx₁, hx₂, Bool.eq_false_iff.mpr (Set.disjoint_left.mp hd₂ hx₂)] at hor
  · simp [hx₁, hx₂, Bool.eq_false_iff.mpr (Set.disjoint_left.mp hd₁ hx₁)] at hor
  · rfl

/-- **Disjoint LCM period theorem**: when `0 ∉ B`, `x` and `y` are finite oscillators of
`outerTotalisticCA B S` of periods `m` and `n`, and all forward-orbit pairs `(F^[t₁] x, F^[t₂] y)`
have `3`-separated supports, `configUnion x y` is a finite oscillator of exact period
`Nat.lcm m n`. -/
theorem isFiniteOscillator_configUnion_lcm {B S : Finset ℕ} (hB : 0 ∉ B)
    {x y : ℤ × ℤ → Bool} {m n : ℕ}
    (hx : IsFiniteOscillator (outerTotalisticCA B S) x m)
    (hy : IsFiniteOscillator (outerTotalisticCA B S) y n)
    (hsep : ∀ t₁ t₂ : ℕ, IsSeparated {c | ((outerTotalisticCA B S)^[t₁] x) c = true}
      {c | ((outerTotalisticCA B S)^[t₂] y) c = true} 3) :
    IsFiniteOscillator (outerTotalisticCA B S) (configUnion x y) (Nat.lcm m n) := by
  let F := outerTotalisticCA B S
  have hiter : ∀ t : ℕ, F^[t] (configUnion x y) = configUnion (F^[t] x) (F^[t] y) :=
    fun t ↦ outerTotalisticCA_iterate_configUnion_of_isSeparated hB fun k _ ↦ hsep k k
  rcases hx with ⟨hx_fin, hx_osc⟩; rcases hy with ⟨hy_fin, hy_osc⟩
  rcases hx_osc.nonempty with ⟨c₀, hc₀⟩
  have hL_per : Function.IsPeriodicPt F (Nat.lcm m n) (configUnion x y) := by
    change F^[Nat.lcm m n] (configUnion x y) = configUnion x y
    rcases Nat.dvd_lcm_left m n with ⟨km, hkm⟩; rcases Nat.dvd_lcm_right m n with ⟨kn, hkn⟩
    rw [hiter, show F^[Nat.lcm m n] x = x from hkm ▸ hx_osc.periodic.mul_const km,
      show F^[Nat.lcm m n] y = y from hkn ▸ hy_osc.periodic.mul_const kn]
  refine ⟨hx_fin.configUnion hy_fin, ⟨c₀, by simp [configUnion_apply, hc₀]⟩,
    Nat.lcm_pos hx_osc.pos hy_osc.pos,
    Nat.dvd_antisymm (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hL_per) ?_⟩
  let p := Function.minimalPeriod F (configUnion x y)
  have hp_eq : configUnion (F^[p] x) (F^[p] y) = configUnion x y :=
    (hiter p).symm.trans (Function.isPeriodicPt_minimalPeriod F (configUnion x y))
  have hxp : Function.IsPeriodicPt F p x := eq_of_configUnion_eq_of_disjoint hp_eq
    ((hsep p 0).disjoint (by decide)) ((hsep 0 p).disjoint (by decide))
  have hyp : Function.IsPeriodicPt F p y := eq_of_configUnion_eq_of_disjoint
    ((configUnion_comm _ _).trans (hp_eq.trans (configUnion_comm _ _)))
    ((isSeparated_symm (hsep 0 p)).disjoint (by decide))
    ((isSeparated_symm (hsep p 0)).disjoint (by decide))
  exact Nat.lcm_dvd
    (hx_osc.minimalPeriod_eq ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hxp)
    (hy_osc.minimalPeriod_eq ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hyp)

end DecouplingAndLCM

/-! ### Conway's Game of Life and concrete dynamical witnesses -/

section ConwayLifeAndWitnesses

/-- **Conway's Game of Life** (`B3/S23`): `outerTotalisticCA {3} {2, 3}` on `ℤ × ℤ → Bool`. -/
def conwayLife : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) := outerTotalisticCA {3} {2, 3}

/-- Definitional expansion of `Dynamics.conwayLife`. -/
theorem conwayLife_def : conwayLife = outerTotalisticCA {3} {2, 3} := rfl

@[simp, grind =] theorem conwayLife_apply (x : ℤ × ℤ → Bool) (c : ℤ × ℤ) :
    conwayLife x c =
      if x c then decide (mooreLiveCount x c = 2 ∨ mooreLiveCount x c = 3)
      else decide (mooreLiveCount x c = 3) := by simp [conwayLife_def, outerTotalisticCA_apply]

/-- `Dynamics.conwayLife` is continuous for the product topology on `ℤ × ℤ → Bool`. -/
@[fun_prop] theorem continuous_conwayLife : Continuous conwayLife :=
  continuous_outerTotalisticCA {3} {2, 3}

/-- `Dynamics.conwayLife` commutes with all lattice shifts on `ℤ × ℤ`. -/
theorem conwayLife_shift (v : ℤ × ℤ) (x : ℤ × ℤ → Bool) :
    conwayLife (SymbolicDynamics.FullShift.shift v x) =
      SymbolicDynamics.FullShift.shift v (conwayLife x) :=
  outerTotalisticCA_shift {3} {2, 3} v x

/-- `Dynamics.conwayLife` commutes with $90^\circ$ rotation `rot90Config`. -/
theorem conwayLife_rot90Config (x : ℤ × ℤ → Bool) :
    conwayLife (rot90Config x) = rot90Config (conwayLife x) :=
  outerTotalisticCA_rot90Config {3} {2, 3} x

/-- `Dynamics.conwayLife` commutes with horizontal reflection `flipXConfig`. -/
theorem conwayLife_flipXConfig (x : ℤ × ℤ → Bool) :
    conwayLife (flipXConfig x) = flipXConfig (conwayLife x) :=
  outerTotalisticCA_flipXConfig {3} {2, 3} x

/-- `Dynamics.conwayLife` preserves finite patterns. -/
theorem isFinitePattern_conwayLife {x : ℤ × ℤ → Bool} (hx : IsFinitePattern x) :
    IsFinitePattern (conwayLife x) := isFinitePattern_outerTotalisticCA (by decide) hx

/-- The $2 \times 2$ block configuration `{(0, 0), (1, 0), (0, 1), (1, 1)}` in `ℤ × ℤ → Bool`. -/
def blockConfig : ℤ × ℤ → Bool := patternOfFinset {(0, 0), (1, 0), (0, 1), (1, 1)}

/-- Definitional expansion of `Dynamics.blockConfig`. -/
theorem blockConfig_def : blockConfig = patternOfFinset {(0, 0), (1, 0), (0, 1), (1, 1)} := rfl

/-- `blockConfig` is a still life of `conwayLife`. -/
theorem isStillLife_blockConfig : IsStillLife conwayLife blockConfig := by
  rw [isStillLife_iff]
  refine ⟨isFinitePattern_patternOfFinset _, ⟨(0, 0), by decide⟩, ?_⟩
  rw [conwayLife_def, blockConfig_def, outerTotalisticCA_patternOfFinset (by decide)]
  exact congrArg patternOfFinset (by decide)

/-- The horizontal $3$-cell blinker configuration `{(-1, 0), (0, 0), (1, 0)}` in `ℤ × ℤ → Bool`. -/
def blinkerConfig : ℤ × ℤ → Bool := patternOfFinset {(-1, 0), (0, 0), (1, 0)}

/-- Definitional expansion of `Dynamics.blinkerConfig`. -/
theorem blinkerConfig_def : blinkerConfig = patternOfFinset {(-1, 0), (0, 0), (1, 0)} := rfl

/-- `blinkerConfig` is a finite oscillator of period `2` in Conway's Game of Life. -/
theorem isFiniteOscillator_blinkerConfig : IsFiniteOscillator conwayLife blinkerConfig 2 := by
  refine ⟨isFinitePattern_patternOfFinset _,
    isOscillator_of_prime_dvd_ne ⟨(0, 0), by decide⟩ (by decide) ?_ ?_⟩
  · rw [conwayLife_def, blinkerConfig_def,
      outerTotalisticCA_iterate_patternOfFinset (by decide) 2]
    exact congrArg patternOfFinset (by decide)
  · intro q hq hdvd hfix
    have hq2 : q = 2 := ((Nat.Prime.dvd_iff_eq Nat.prime_two hq.ne_one).mp hdvd).symm
    subst hq2; have h1 := congrFun hfix (1, 0)
    rw [Nat.div_self (by decide), Function.iterate_one, conwayLife_def, blinkerConfig_def,
      outerTotalisticCA_patternOfFinset (by decide)] at h1
    exact absurd h1 (by decide)

/-- `blinkerConfig` is not strictly volatile of period `2`, since `(0, 0)` stays alive at all
times. -/
theorem not_isStrictlyVolatile_blinkerConfig :
    ¬ IsStrictlyVolatile conwayLife blinkerConfig 2 := by
  intro ⟨_, hvol⟩
  have h1 : conwayLife blinkerConfig = patternOfFinset {(0, -1), (0, 0), (0, 1)} := by
    rw [conwayLife_def, blinkerConfig_def, outerTotalisticCA_patternOfFinset (by decide)]
    exact congrArg patternOfFinset (by decide)
  have hconst : ∀ t : ℕ, (conwayLife^[t] blinkerConfig) (0, 0) = true := fun t ↦ by
    rw [(Nat.div_add_mod t 2).symm, add_comm, Function.iterate_add_apply,
      (isFiniteOscillator_blinkerConfig.2.periodic.mul_const (t / 2)).eq]
    rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h0 | h1'
    · rw [h0]; decide
    · rw [h1', Function.iterate_one, h1]; decide
  have hle := (hvol (0, 0) ⟨0, by decide⟩).le_of_periodic Nat.zero_lt_one
    fun t ↦ by dsimp only; rw [hconst, hconst]
  omega

/-- The $5$-cell glider configuration `{(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)}` in `ℤ × ℤ → Bool`.
-/
def gliderConfig : ℤ × ℤ → Bool := patternOfFinset {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)}

/-- Definitional expansion of `Dynamics.gliderConfig`. -/
theorem gliderConfig_def :
    gliderConfig = patternOfFinset {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)} := rfl

private lemma not_patternOfFinset_eq_shift_gliderConfig {P : Finset (ℤ × ℤ)}
    (hP : ∀ c ∈ P, ¬ (c + (1, 0) ∈ P ∧ c + (2, 0) ∈ P)) (w : ℤ × ℤ) :
    patternOfFinset P ≠ SymbolicDynamics.FullShift.shift w gliderConfig := by
  intro heq; let c₀ : ℤ × ℤ := (0, 2) - w
  have hval : ∀ d : ℤ × ℤ, c₀ + d ∈ P ↔ gliderConfig ((0, 2) + d) = true := fun d ↦ by
    have h := congrFun heq (c₀ + d)
    rw [patternOfFinset_apply, SymbolicDynamics.FullShift.shift_apply, ← add_assoc,
      add_sub_cancel] at h
    exact ⟨fun hm ↦ h.symm.trans (decide_eq_true hm), fun hg ↦ of_decide_eq_true (h.trans hg)⟩
  have hc₀ : c₀ ∈ P := by simpa using (hval 0).mpr (by decide)
  exact hP c₀ hc₀ ⟨(hval (1, 0)).mpr (by decide), (hval (2, 0)).mpr (by decide)⟩

/-- `gliderConfig` is a spaceship of period `4` and displacement `(1, 1)` in Conway's Game of
Life. -/
theorem isSpaceship_gliderConfig : IsSpaceship conwayLife gliderConfig 4 (1, 1) := by
  refine ⟨isFinitePattern_patternOfFinset _, ⟨(1, 0), by decide⟩, by decide, by decide, ?_, ?_⟩
  · rw [conwayLife_def, gliderConfig_def, outerTotalisticCA_iterate_patternOfFinset (by decide) 4,
      shift_patternOfFinset]; exact congrArg patternOfFinset (by decide)
  · intro k hk0 hk4 w
    rw [conwayLife_def, gliderConfig_def, outerTotalisticCA_iterate_patternOfFinset (by decide) k,
      ← gliderConfig_def]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
      exact not_patternOfFinset_eq_shift_gliderConfig (by decide) w

/-- Chebyshev separation `2` is insufficient for decoupling in Conway's Game of Life. -/
theorem exists_isSeparated_two_conwayLife_ne :
    ∃ x y : ℤ × ℤ → Bool, IsFinitePattern x ∧ IsFinitePattern y ∧
      IsSeparated {c | x c = true} {c | y c = true} 2 ∧
      conwayLife (configUnion x y) ≠ configUnion (conwayLife x) (conwayLife y) := by
  refine ⟨patternOfFinset {(0, 0), (1, 0)}, patternOfFinset {(0, 2)},
    isFinitePattern_patternOfFinset _, isFinitePattern_patternOfFinset _, ?_, fun heq ↦ ?_⟩
  · have hdec : ∀ a ∈ ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)), ∀ b ∈ ({(0, 2)} : Finset (ℤ × ℤ)),
        2 ≤ max (a.1 - b.1).natAbs (a.2 - b.2).natAbs := by decide
    exact fun a ha b hb ↦ hdec a (of_decide_eq_true ha) b (of_decide_eq_true hb)
  · have h01 := congrFun heq (0, 1)
    rw [configUnion_patternOfFinset, conwayLife_def, configUnion_apply,
      outerTotalisticCA_patternOfFinset (by decide), outerTotalisticCA_patternOfFinset (by decide),
      outerTotalisticCA_patternOfFinset (by decide)] at h01
    exact absurd h01 (by decide)

/-- For every survival set `S : Finset ℕ`, the birthless outer-totalistic cellular automaton
`outerTotalisticCA ∅ S` is not omniperiodic. -/
theorem not_isOmniperiodic_outerTotalisticCA_empty_left (S : Finset ℕ) :
    ¬ IsOmniperiodic (outerTotalisticCA ∅ S) := by
  intro homni; rcases homni 2 (by decide) with ⟨x, _, _, _, hmin⟩
  let F := outerTotalisticCA ∅ S
  have hmono : ∀ (z : ℤ × ℤ → Bool) (c : ℤ × ℤ), F z c = true → z c = true := fun z c hz ↦ by
    by_contra hzc; simp [F, outerTotalisticCA_apply, Bool.eq_false_iff.mpr hzc] at hz
  have hper2 : F (F x) = x := by
    have hp : Function.IsPeriodicPt F 2 x := hmin ▸ Function.isPeriodicPt_minimalPeriod F x
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using hp
  have hfix : F x = x := by
    funext c; cases hfx : F x c <;> cases hxc : x c
    · rfl
    · have hff : F (F x) c = true := by rw [hper2]; exact hxc
      exact absurd (hmono (F x) c hff) (by simp [hfx])
    · exact absurd (hmono x c hfx) (by simp [hxc])
    · rfl
  have h1 : Function.minimalPeriod F x = 1 := Nat.dvd_one.mp
    (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (show Function.IsPeriodicPt F 1 x from hfix))
  exact absurd (h1.symm.trans hmin) (by decide)

/-- The empty-rule outer-totalistic cellular automaton `outerTotalisticCA ∅ ∅` is not
omniperiodic. -/
theorem not_isOmniperiodic_outerTotalisticCA_empty :
    ¬ IsOmniperiodic (outerTotalisticCA ∅ ∅) := not_isOmniperiodic_outerTotalisticCA_empty_left ∅

end ConwayLifeAndWitnesses

end Dynamics
