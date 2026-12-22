module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.Instances.Real.DyadicGrid

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Irrational
import TauCeti.Topology.Instances.Real.TwistedExtension

/-!
# Closed Additive Subgroups, Bloch--Floquet Factorization, Dyadic Approximation, and Irrationals

This module develops four bodies of general topological theory on linearly ordered Archimedean
groups, the Euclidean real line `ℝ`, compact intervals `Set.Icc a b`, and the subspace
`{x : ℝ // Irrational x}` of irrational real numbers, extending
`TauCeti.Topology.Instances.Real.DyadicGrid` and
`TauCeti.Topology.Instances.Real.TwistedExtension`:

1. **Closed additive subgroups in densely linearly ordered Archimedean groups**: complete
   trichotomy characterizing `IsClosed (H : Set G)` as `H = ⊥ ∨ (∃ g > 0, H = .zmultiples g) ∨
   H = ⊤`, uniqueness of the positive generator `g > 0`, and recovery of the fundamental period
   `p = sInf ((H : Set ℝ) ∩ Set.Ioi 0) > 0` for proper nontrivial closed additive subgroups of `ℝ`.
2. **Continuous Bloch--Floquet factorization**: for `d > 0`, `c > 0`, and any real topological
   module `V` (`ContinuousSMul ℝ V`), continuous functions `g : ℝ → V` satisfying the twisted
   periodicity relation `g (t + d) = c • g t` correspond bijectively to continuous `d`-periodic
   factors `p : ℝ → V` via `g t = c ^ (t / d) • p t`, with unique periodic factor
   `blochPeriodicFactor c d g t = c ^ (-(t / d)) • g t`, complementing
   `TauCeti.exists_continuous_add_eq_apply_eqOn`.
3. **Sharp midpoint dyadic approximation on compact intervals**: every `t ∈ Set.Icc a b` lies
   within `(b - a) / 2 ^ (n + 1)` of a level-`n` `TauCeti.dyadicPoint`, yielding uniform level-`n`
   mesh approximation of continuous maps `Set.Icc a b → E` into pseudometric spaces and Hausdorff
   extensionality from equality on all `TauCeti.dyadicPoint` grid points.
4. **Topological structure of `{x : ℝ // Irrational x}`**: `PolishSpace`, clopen rational Dedekind
   cuts `{x : {x : ℝ // Irrational x} | (x : ℝ) < (q : ℝ)}` and their complements,
   `TotallySeparatedSpace` and `TotallyDisconnectedSpace`, empty interior of every compact subset,
   and failure of `LocallyCompactSpace`, `SigmaCompactSpace`, and `CompactSpace`.

## Main declarations

* `AddSubgroup.zmultiples_eq_zmultiples_iff_of_pos`: uniqueness of positive generators of cyclic
  additive subgroups in linearly ordered additive commutative groups.
* `AddSubgroup.isClosed_iff_eq_bot_or_zmultiples_or_eq_top`: closed-subgroup trichotomy in
  nontrivial densely linearly ordered Archimedean additive groups.
* `Real.fundamentalPeriod`, `Real.fundamentalPeriod_pos`, `Real.fundamentalPeriod_mem`,
  `Real.zmultiples_fundamentalPeriod_eq`: positive fundamental period `sInf (H ∩ (0, ∞))` of a
  proper nontrivial closed additive subgroup `H ≤ ℝ`.
* `Real.blochPeriodicFactor`, `Real.continuous_and_add_eq_smul_iff_exists_periodic`,
  `Real.existsUnique_periodic_bloch_factorization`: continuous Bloch--Floquet factorization and
  uniqueness of the periodic factor.
* `Real.exists_dyadicPoint_abs_sub_le`, `Real.exists_nat_forall_dyadicPoint_dist_lt`,
  `Real.eq_of_forall_dyadicPoint_eq`: sharp `(b - a) / 2 ^ (n + 1)` midpoint dyadic bound, uniform
  approximation of continuous maps on `Set.Icc a b`, and Hausdorff determination on dyadic grids.
* `Irrational.instPolishSpaceSubtype`, `Irrational.isClopen_lt_ratCast`,
  `Irrational.instTotallySeparatedSpaceSubtype` (hence `TotallyDisconnectedSpace`),
  `Irrational.interior_eq_empty_of_isCompact`, `Irrational.not_locallyCompactSpace_subtype`,
  `Irrational.not_sigmaCompactSpace_subtype`, `Irrational.not_compactSpace_subtype`: Polish
  zero-dimensionality and non-local/non-`σ`-compactness of the irrationals.

## References

* Marek Balcerzak, Paolo Leonetti, *Linear relations modulo meager sets*, arXiv:2607.23113
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set Topology

/-! ### Closed additive subgroups in densely linearly ordered Archimedean groups -/

section OrderedAddGroup

namespace AddSubgroup

section Uniqueness

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Two positive elements of a linearly ordered additive commutative group generate the same
`ℤ`-multiples subgroup if and only if they are equal. -/
theorem zmultiples_eq_zmultiples_iff_of_pos {g₁ g₂ : G} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    zmultiples g₁ = zmultiples g₂ ↔ g₁ = g₂ := by
  rw [zmultiples_eq_zmultiples_iff (not_isOfFinAddOrder_of_isAddTorsionFree hg₁.ne')]
  exact or_iff_left (ne_of_lt ((neg_lt_zero.mpr hg₁).trans hg₂))

end Uniqueness

section OrderTopology

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [TopologicalSpace G] [OrderTopology G]

/-- Every cyclic additive subgroup `zmultiples g` is closed in the order topology of a linearly
ordered additive commutative group. -/
theorem isClosed_zmultiples (g : G) : IsClosed (zmultiples g : Set G) :=
  (zmultiples g).isClosed_of_discreteTopology

section Archimedean

variable [Archimedean G] [DenselyOrdered G] [Nontrivial G]

/-- **Closed-subgroup trichotomy.** In a nontrivial densely linearly ordered Archimedean additive
commutative group with its order topology, an additive subgroup `H` is closed if and only if
`H = ⊥`, `H = zmultiples g` for some `g > 0`, or `H = ⊤`. -/
theorem isClosed_iff_eq_bot_or_zmultiples_or_eq_top {H : AddSubgroup G} :
    IsClosed (H : Set G) ↔ H = ⊥ ∨ (∃ g : G, 0 < g ∧ H = zmultiples g) ∨ H = ⊤ := by
  refine ⟨fun hclosed ↦ ?_, ?_⟩
  · by_cases hdense : Dense (H : Set G)
    · refine Or.inr (Or.inr ?_)
      rw [← coe_eq_univ, ← hclosed.closure_eq]
      exact hdense.closure_eq
    · have hcyc : IsAddCyclic H := (xor_iff_not_iff'.mp H.dense_xor_isAddCyclic).mp hdense
      obtain ⟨g₀, rfl⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hcyc
      rcases lt_trichotomy g₀ 0 with hneg | rfl | hpos
      · refine Or.inr (Or.inl ⟨-g₀, neg_pos.mpr hneg, ?_⟩)
        exact zmultiples_neg.symm
      · rw [zmultiples_zero_eq_bot]
        exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨g₀, hpos, rfl⟩)
  · rintro (rfl | ⟨g, -, rfl⟩ | rfl)
    · rw [coe_bot]
      exact isClosed_singleton
    · exact isClosed_zmultiples g
    · rw [coe_top]
      exact isClosed_univ

/-- A proper nontrivial closed additive subgroup in a nontrivial densely linearly ordered
Archimedean additive group has a unique positive generator `g > 0`. -/
theorem existsUnique_pos_zmultiples_of_isClosed {H : AddSubgroup G}
    (hclosed : IsClosed (H : Set G)) (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃! g : G, 0 < g ∧ H = zmultiples g := by
  rcases (isClosed_iff_eq_bot_or_zmultiples_or_eq_top.mp hclosed) with rfl | ⟨g, hg, rfl⟩ | rfl
  · exact (hbot rfl).elim
  · refine ⟨g, ⟨hg, rfl⟩, fun g' ⟨hg', hg'eq⟩ ↦ ?_⟩
    exact (zmultiples_eq_zmultiples_iff_of_pos hg' hg).mp hg'eq.symm
  · exact (htop rfl).elim

end Archimedean

end OrderTopology

end AddSubgroup

end OrderedAddGroup

/-! ### Fundamental period of proper nontrivial closed subgroups of `ℝ` -/

namespace Real

/-- The fundamental positive period `sInf ((H : Set ℝ) ∩ (0, ∞))` associated with an additive
subgroup `H ≤ ℝ`. When `H` is closed, nontrivial, and proper, `fundamentalPeriod H` is the unique
positive generator of `H`. -/
noncomputable def fundamentalPeriod (H : AddSubgroup ℝ) : ℝ :=
  sInf ((H : Set ℝ) ∩ Ioi 0)

/-- Definitional unfolding of `Real.fundamentalPeriod`. -/
theorem fundamentalPeriod_def (H : AddSubgroup ℝ) :
    fundamentalPeriod H = sInf ((H : Set ℝ) ∩ Ioi 0) := by
  rw [fundamentalPeriod]

private lemma fundamentalPeriod_zmultiples_of_pos {g : ℝ} (hg : 0 < g) :
    fundamentalPeriod (AddSubgroup.zmultiples g) = g := by
  rw [fundamentalPeriod_def]
  exact (AddSubgroup.isLeast_of_closure_iff_eq_abs.mpr ⟨(abs_of_pos hg).symm, hg⟩).csInf_eq

/-- For a closed additive subgroup `H ≤ ℝ` with `H ≠ ⊥` and `H ≠ ⊤`, the fundamental period
`sInf (H ∩ (0, ∞))` is strictly positive. -/
theorem fundamentalPeriod_pos {H : AddSubgroup ℝ} (hclosed : IsClosed (H : Set ℝ))
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) : 0 < fundamentalPeriod H := by
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ :=
    AddSubgroup.existsUnique_pos_zmultiples_of_isClosed hclosed hbot htop
  rwa [fundamentalPeriod_zmultiples_of_pos hg]

/-- For a closed additive subgroup `H ≤ ℝ` with `H ≠ ⊥` and `H ≠ ⊤`, `fundamentalPeriod H`
belongs to `H`. -/
theorem fundamentalPeriod_mem {H : AddSubgroup ℝ} (hclosed : IsClosed (H : Set ℝ))
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) : fundamentalPeriod H ∈ H := by
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ :=
    AddSubgroup.existsUnique_pos_zmultiples_of_isClosed hclosed hbot htop
  rw [fundamentalPeriod_zmultiples_of_pos hg]
  exact AddSubgroup.mem_zmultiples g

/-- Every proper nontrivial closed additive subgroup `H ≤ ℝ` is generated by its fundamental
period `sInf (H ∩ (0, ∞))`. -/
theorem zmultiples_fundamentalPeriod_eq {H : AddSubgroup ℝ} (hclosed : IsClosed (H : Set ℝ))
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    AddSubgroup.zmultiples (fundamentalPeriod H) = H := by
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ :=
    AddSubgroup.existsUnique_pos_zmultiples_of_isClosed hclosed hbot htop
  rw [fundamentalPeriod_zmultiples_of_pos hg]

/-- Active positive witness: `ℤ = zmultiples (1 : ℝ)` is closed, nontrivial, and proper in `ℝ`
with fundamental period `1`. -/
theorem isClosed_zmultiples_one_witness :
    IsClosed (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) ∧
      AddSubgroup.zmultiples (1 : ℝ) ≠ ⊥ ∧
      AddSubgroup.zmultiples (1 : ℝ) ≠ ⊤ ∧
      fundamentalPeriod (AddSubgroup.zmultiples (1 : ℝ)) = 1 := by
  refine ⟨AddSubgroup.isClosed_zmultiples 1, ?_, ?_, fundamentalPeriod_zmultiples_of_pos one_pos⟩
  · intro h
    have h1 : (1 : ℝ) ∈ (⊥ : AddSubgroup ℝ) := h ▸ AddSubgroup.mem_zmultiples (1 : ℝ)
    exact one_ne_zero (AddSubgroup.mem_bot.mp h1)
  · intro h
    have hhalf : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [h]
      trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hhalf
    rw [zsmul_one] at hk
    have hk2 : (k : ℝ) * 2 = 1 := by linarith
    have hk_int : k * 2 = 1 := by exact_mod_cast hk2
    omega

/-- Negative witness: the additive subgroup `(Rat.castHom ℝ).range` of rational reals is neither
closed nor cyclic in `ℝ`. -/
theorem not_isClosed_ratRange_witness :
    ¬ IsClosed ((Rat.castHom ℝ).range : Set ℝ) := by
  intro hclosed
  have hclosure : ((Rat.castHom ℝ).range : Set ℝ) = univ := by
    rw [← hclosed.closure_eq]
    exact Rat.denseRange_cast.closure_eq
  have hsqrt : Real.sqrt 2 ∈ ((Rat.castHom ℝ).range : Set ℝ) := by
    rw [hclosure]
    trivial
  rcases hsqrt with ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

/-! ### Continuous Bloch--Floquet factorization -/

section BlochFloquetAlgebra

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- The untwisted periodic factor `t ↦ c ^ (-(t / d)) • g t` associated with a real map
`g : ℝ → V`, multiplier `c`, and period `d`. -/
noncomputable def blochPeriodicFactor (c d : ℝ) (g : ℝ → V) (t : ℝ) : V :=
  c ^ (-(t / d)) • g t

/-- Definitional unfolding of `Real.blochPeriodicFactor`. -/
theorem blochPeriodicFactor_def (c d : ℝ) (g : ℝ → V) :
    blochPeriodicFactor c d g = fun t ↦ c ^ (-(t / d)) • g t := by
  funext t
  rw [blochPeriodicFactor]

/-- Pointwise evaluation of `Real.blochPeriodicFactor`. -/
@[simp, grind =]
theorem blochPeriodicFactor_apply (c d : ℝ) (g : ℝ → V) (t : ℝ) :
    blochPeriodicFactor c d g t = c ^ (-(t / d)) • g t := by
  rw [blochPeriodicFactor]

/-- Multiplying `blochPeriodicFactor c d g t` by `c ^ (t / d)` recovers `g t` when `c > 0`. -/
theorem smul_blochPeriodicFactor {c : ℝ} (hc : 0 < c) (d : ℝ) (g : ℝ → V) (t : ℝ) :
    c ^ (t / d) • blochPeriodicFactor c d g t = g t := by
  rw [blochPeriodicFactor_apply, smul_smul, ← Real.rpow_add hc, add_neg_cancel,
    Real.rpow_zero, one_smul]

/-- If `g (t + d) = c • g t` for all `t` with `d > 0` and `c > 0`, then
`blochPeriodicFactor c d g` is `d`-periodic. -/
theorem periodic_blochPeriodicFactor {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {g : ℝ → V}
    (htwist : ∀ t, g (t + d) = c • g t) :
    Periodic (blochPeriodicFactor c d g) d := by
  intro t
  have hexp : -((t + d) / d) = -(t / d) + (-1 : ℝ) := by
    rw [add_div, div_self hd.ne']
    ring
  have hscalar : c ^ (-(t / d) + (-1 : ℝ)) * c = c ^ (-(t / d)) := by
    rw [Real.rpow_add hc, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rw [blochPeriodicFactor_apply, blochPeriodicFactor_apply, htwist t, hexp, smul_smul, hscalar]

end BlochFloquetAlgebra

section BlochFloquetTopology

variable {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]

/-- Continuity of `blochPeriodicFactor c d g` when `c > 0` and `g` is continuous. -/
@[continuity, fun_prop]
theorem continuous_blochPeriodicFactor {c : ℝ} (hc : 0 < c) {d : ℝ} {g : ℝ → V}
    (hg : Continuous g) : Continuous (blochPeriodicFactor c d g) := by
  rw [blochPeriodicFactor_def]
  have hexp : Continuous fun t : ℝ ↦ c ^ (-(t / d)) :=
    (Real.continuous_const_rpow hc.ne').comp ((continuous_id.div_const d).neg)
  exact hexp.smul hg

/-- **Continuous Bloch--Floquet factorization.** For `d > 0`, `c > 0`, and a real topological
module `V`, a map `g : ℝ → V` is continuous and satisfies `g (t + d) = c • g t` for all `t` if and
only if there exists a continuous `d`-periodic map `p : ℝ → V` such that
`g t = c ^ (t / d) • p t` for all `t`. -/
theorem continuous_and_add_eq_smul_iff_exists_periodic {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {g : ℝ → V} :
    (Continuous g ∧ ∀ t, g (t + d) = c • g t) ↔
      ∃ p : ℝ → V, Continuous p ∧ Periodic p d ∧ ∀ t, g t = c ^ (t / d) • p t := by
  refine ⟨fun ⟨hg, htwist⟩ ↦ ⟨blochPeriodicFactor c d g,
    continuous_blochPeriodicFactor hc hg, periodic_blochPeriodicFactor hc hd htwist,
    fun t ↦ (smul_blochPeriodicFactor hc d g t).symm⟩, ?_⟩
  rintro ⟨p, hp_cont, hp_per, hgp⟩
  have hg_eq : g = fun t ↦ c ^ (t / d) • p t := funext hgp
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [hg_eq]
    exact ((Real.continuous_const_rpow hc.ne').comp (continuous_id.div_const d)).smul hp_cont
  · have hexp : (t + d) / d = t / d + 1 := by
      rw [add_div, div_self hd.ne']
    rw [hgp (t + d), hgp t, hp_per t, hexp, Real.rpow_add_one hc.ne', mul_comm, mul_smul]

/-- Uniqueness of the continuous `d`-periodic factor in the Bloch--Floquet decomposition: if
`g` is continuous and `g (t + d) = c • g t` (`d > 0`, `c > 0`), there is a unique `d`-periodic
continuous map `p : ℝ → V` with `g t = c ^ (t / d) • p t`, namely `blochPeriodicFactor c d g`. -/
theorem existsUnique_periodic_bloch_factorization {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {g : ℝ → V} (hg : Continuous g) (htwist : ∀ t, g (t + d) = c • g t) :
    ∃! p : ℝ → V, Continuous p ∧ Periodic p d ∧ ∀ t, g t = c ^ (t / d) • p t := by
  refine ⟨blochPeriodicFactor c d g,
    ⟨continuous_blochPeriodicFactor hc hg, periodic_blochPeriodicFactor hc hd htwist,
      fun t ↦ (smul_blochPeriodicFactor hc d g t).symm⟩, ?_⟩
  rintro p ⟨-, -, hgp⟩
  ext t
  rw [blochPeriodicFactor_apply, hgp t, smul_smul, ← Real.rpow_add hc, neg_add_cancel,
    Real.rpow_zero, one_smul]

/-- Combining `TauCeti.exists_continuous_add_eq_apply_eqOn` with Bloch--Floquet factorization:
every map continuous on `[0, d]` satisfying `f d = c • f 0` (`d > 0`, `c > 0`) extends to a global
Bloch--Floquet product `t ↦ c ^ (t / d) • p t` with `p` continuous and `d`-periodic. -/
theorem exists_continuous_periodic_bloch_extension {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {f : ℝ → V} (hf : ContinuousOn f (Icc 0 d)) (hfd : f d = c • f 0) :
    ∃ p : ℝ → V, Continuous p ∧ Periodic p d ∧
      EqOn (fun t ↦ c ^ (t / d) • p t) f (Icc 0 d) := by
  obtain ⟨g, hg_cont, hg_twist, hgf⟩ :=
    TauCeti.exists_continuous_add_eq_apply_eqOn hd (Homeomorph.smulOfNeZero c hc.ne') hf hfd
  obtain ⟨p, hp_cont, hp_per, hgp⟩ :=
    (continuous_and_add_eq_smul_iff_exists_periodic hc hd).mp ⟨hg_cont, hg_twist⟩
  refine ⟨p, hp_cont, hp_per, fun t ht ↦ ?_⟩
  dsimp only
  rw [← hgp t, hgf ht]

end BlochFloquetTopology

/-! ### Sharp midpoint dyadic approximation on compact intervals -/

section DyadicApproximation

/-- **Sharp midpoint dyadic approximation.** For `a ≤ b`, every point `t ∈ [a, b]`, and every
level `n : ℕ`, there exists a grid index `k : Fin (2 ^ n + 1)` such that
`|t - TauCeti.dyadicPoint hab n k| ≤ (b - a) / 2 ^ (n + 1)`. -/
theorem exists_dyadicPoint_abs_sub_le {a b : ℝ} (hab : a ≤ b) (t : Icc a b) (n : ℕ) :
    ∃ k : Fin (2 ^ n + 1),
      |(t : ℝ) - (TauCeti.dyadicPoint hab n k : ℝ)| ≤ (b - a) / (2 : ℝ) ^ (n + 1) := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨0, ?_⟩
    have ht : (t : ℝ) = a := le_antisymm t.property.2 t.property.1
    simp [ht]
  · rcases eq_or_lt_of_le t.property.2 with htb | htb
    · refine ⟨⟨2 ^ n, Nat.lt_succ_self _⟩, ?_⟩
      have hval : (TauCeti.dyadicPoint hab n ⟨2 ^ n, Nat.lt_succ_self _⟩ : ℝ) = b := by
        rw [TauCeti.coe_dyadicPoint, TauCeti.dyadicNode_two_pow]
      rw [htb, hval, sub_self, abs_zero]
      positivity
    · set h : ℝ := (b - a) / (2 : ℝ) ^ n with hh_def
      have hh : 0 < h := div_pos (sub_pos.mpr hlt) (by positivity)
      have hhalf : h / 2 = (b - a) / (2 : ℝ) ^ (n + 1) := by
        rw [hh_def, pow_succ, div_div]
      set j : ℕ := ⌊((t : ℝ) - a) / h⌋₊
      have hta_nonneg : 0 ≤ ((t : ℝ) - a) / h := div_nonneg (sub_nonneg.mpr t.property.1) hh.le
      have hj_lt : j < 2 ^ n := by
        rw [Nat.floor_lt hta_nonneg]
        rw [div_lt_iff₀ hh, hh_def]
        have hmul : ((2 ^ n : ℕ) : ℝ) * ((b - a) / (2 : ℝ) ^ n) = b - a := by
          push_cast
          exact mul_div_cancel₀ (b - a) (by positivity)
        linarith
      have hj_lo : a + (j : ℝ) * h ≤ (t : ℝ) := by
        have := (le_div_iff₀ hh).mp (Nat.floor_le hta_nonneg)
        linarith
      have hj_hi : (t : ℝ) < a + ((j + 1 : ℕ) : ℝ) * h := by
        have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (((t : ℝ) - a) / h))
        push_cast
        linarith
      rcases le_total ((t : ℝ) - (a + (j : ℝ) * h)) (h / 2) with hleft | hright
      · refine ⟨⟨j, by omega⟩, ?_⟩
        rw [TauCeti.coe_dyadicPoint, TauCeti.dyadicNode_def, ← hhalf]
        dsimp only
        rw [mul_div_assoc, ← hh_def, abs_of_nonneg (by linarith)]
        exact hleft
      · refine ⟨⟨j + 1, by omega⟩, ?_⟩
        rw [TauCeti.coe_dyadicPoint, TauCeti.dyadicNode_def, ← hhalf]
        dsimp only
        have hnonpos : (t : ℝ) - (a + ((j + 1 : ℕ) : ℝ) * h) ≤ 0 := by linarith
        rw [mul_div_assoc, ← hh_def, abs_of_nonpos hnonpos]
        push_cast at hj_hi ⊢
        linarith

/-- **Uniform dyadic grid approximation of continuous maps on `[a, b]`.** For any pseudometric
space `E`, continuous map `f : Icc a b → E`, and `ε > 0`, for all sufficiently large levels `n`,
every `t ∈ [a, b]` has a level-`n` dyadic grid point whose image under `f` lies within `ε` of
`f t`. -/
theorem exists_nat_forall_dyadicPoint_dist_lt {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} (hab : a ≤ b) {f : Icc a b → E} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc a b, ∃ k : Fin (2 ^ n + 1),
      dist (f t) (f (TauCeti.dyadicPoint hab n k)) < ε := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨0, fun n _ t ↦ ⟨0, ?_⟩⟩
    have ht : t = TauCeti.dyadicPoint (le_refl a) n 0 := by
      ext
      have h1 : (t : ℝ) = a := le_antisymm t.property.2 t.property.1
      simp [h1]
    rw [ht, dist_self]
    exact hε
  · have hba : 0 < b - a := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hba) (one_half_lt_one (α := ℝ))
    refine ⟨N, fun n hn t ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_dyadicPoint_abs_sub_le hab t n
    refine ⟨k, hdist ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hpow_mono : (b - a) / (2 : ℝ) ^ (n + 1) ≤ (b - a) / (2 : ℝ) ^ N := by
      refine div_le_div_of_nonneg_left hba.le (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_lt : (b - a) / (2 : ℝ) ^ N < δ := by
      have h1 : (b - a) / (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ N * (b - a) := by
        rw [one_div_pow]
        ring
      rw [h1]
      exact (lt_div_iff₀ hba).mp hN
    exact (hk.trans hpow_mono).trans_lt hpow_lt

/-- Two continuous maps from `[a, b]` (`a ≤ b`) into a Hausdorff space that agree at every
`TauCeti.dyadicPoint` grid point are equal everywhere on `[a, b]`. -/
theorem eq_of_forall_dyadicPoint_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : Icc a b → E} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ (n : ℕ) (k : Fin (2 ^ n + 1)),
      f₁ (TauCeti.dyadicPoint hab n k) = f₂ (TauCeti.dyadicPoint hab n k)) :
    f₁ = f₂ := by
  refine Continuous.ext_on (TauCeti.dense_iUnion_range_dyadicPoint hab) hf₁ hf₂ ?_
  rintro x ⟨_, ⟨n, rfl⟩, ⟨k, rfl⟩⟩
  exact heq n k

/-- Sharpness witness for `exists_dyadicPoint_abs_sub_le`: at `t = 1 / 2 ∈ [0, 1]` and level
`n = 0`, every level-`0` dyadic point has distance at least `(1 - 0) / 2 ^ (0 + 1) = 1 / 2` from
`t`. -/
theorem dyadicPoint_midpoint_sharp_witness :
    ∀ k : Fin (2 ^ 0 + 1),
      (1 - 0 : ℝ) / (2 : ℝ) ^ (0 + 1) ≤
        |(1 / 2 : ℝ) - (TauCeti.dyadicPoint (zero_le_one' ℝ) 0 k : ℝ)| := by
  intro k
  fin_cases k <;> norm_num [TauCeti.coe_dyadicPoint, TauCeti.dyadicNode_def]

end DyadicApproximation

end Real

/-! ### Polish zero-dimensionality and non-local-compactness of `{x : ℝ // Irrational x}` -/

namespace Irrational

/-- The subspace `{x : ℝ // Irrational x}` of irrational real numbers is a Polish space, being a
`Gδ` subset of the Polish space `ℝ`. -/
instance instPolishSpaceSubtype : PolishSpace {x : ℝ // Irrational x} :=
  IsGδ.setOfPred_irrational.polishSpace

/-- Complement of a rational Dedekind cut in `{x : ℝ // Irrational x}`: since no irrational number
equals `(q : ℝ)`, `{x | (x : ℝ) < q}ᶜ = {x | q < (x : ℝ)}`. -/
@[simp]
theorem compl_lt_ratCast (q : ℚ) :
    ({x : {x : ℝ // Irrational x} | (x : ℝ) < (q : ℝ)})ᶜ =
      {x : {x : ℝ // Irrational x} | (q : ℝ) < (x : ℝ)} := by
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
  refine ⟨fun hle ↦ hle.lt_of_ne fun heq ↦ x.property ⟨q, heq⟩, le_of_lt⟩

/-- For every rational number `q : ℚ`, the lower Dedekind cut `{x | (x : ℝ) < q}` is clopen in
`{x : ℝ // Irrational x}`. -/
theorem isClopen_lt_ratCast (q : ℚ) :
    IsClopen {x : {x : ℝ // Irrational x} | (x : ℝ) < (q : ℝ)} := by
  refine ⟨?_, isOpen_lt continuous_subtypeVal continuous_const⟩
  rw [← isOpen_compl_iff, compl_lt_ratCast]
  exact isOpen_lt continuous_const continuous_subtypeVal

/-- For every rational number `q : ℚ`, the upper Dedekind cut `{x | q < (x : ℝ)}` is clopen in
`{x : ℝ // Irrational x}`. -/
theorem isClopen_ratCast_lt (q : ℚ) :
    IsClopen {x : {x : ℝ // Irrational x} | (q : ℝ) < (x : ℝ)} := by
  rw [← compl_lt_ratCast]
  exact (isClopen_lt_ratCast q).compl

/-- The space `{x : ℝ // Irrational x}` of irrational numbers is totally separated: any two
distinct irrationals are separated by a rational clopen Dedekind cut. -/
instance instTotallySeparatedSpaceSubtype : TotallySeparatedSpace {x : ℝ // Irrational x} := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hxy) with hlt | hgt
  · obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hlt
    exact ⟨{z | (z : ℝ) < (q : ℝ)}, isClopen_lt_ratCast q, hxq,
      by rw [compl_lt_ratCast]; exact hqy⟩
  · obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hgt
    exact ⟨{z | (q : ℝ) < (z : ℝ)}, isClopen_ratCast_lt q, hqx,
      by simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; exact hyq.le⟩

/-- **Compact subsets of `{x : ℝ // Irrational x}` have empty interior.** Any nonempty open set in
`{x : ℝ // Irrational x}` is dense in an open interval of `ℝ`, whose rational points cannot belong
to a compact (hence closed in `ℝ`) subset of irrationals. -/
theorem interior_eq_empty_of_isCompact {K : Set {x : ℝ // Irrational x}} (hK : IsCompact K) :
    interior K = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  have hK_real_closed : IsClosed ((Subtype.val '' K) : Set ℝ) :=
    (hK.image continuous_subtypeVal).isClosed
  rw [mem_interior_iff_mem_nhds, nhds_induced, mem_comap] at hx₀
  obtain ⟨U, hU_nhds, hUK⟩ := hx₀
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show (x₀ : ℝ) < (x₀ : ℝ) + ε by linarith)
  have hq_ball : (q : ℝ) ∈ Metric.ball (x₀ : ℝ) ε := by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, hq_hi⟩
  have hq_closure : (q : ℝ) ∈ closure (Subtype.val '' K) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hopen : IsOpen (Metric.ball (q : ℝ) δ ∩ Metric.ball (x₀ : ℝ) ε) :=
      isOpen_ball.inter isOpen_ball
    have hne : (Metric.ball (q : ℝ) δ ∩ Metric.ball (x₀ : ℝ) ε).Nonempty :=
      ⟨q, mem_ball_self hδ, hq_ball⟩
    obtain ⟨y, ⟨hyδ, hyε⟩, hy_irr⟩ := dense_irrational.inter_open_nonempty _ hopen hne
    refine ⟨y, ⟨⟨y, hy_irr⟩, hUK (hballU hyε), rfl⟩, ?_⟩
    rwa [dist_comm]
  have hq_mem : (q : ℝ) ∈ Subtype.val '' K := by
    rwa [hK_real_closed.closure_eq] at hq_closure
  rcases hq_mem with ⟨⟨y, hy_irr⟩, -, hyq⟩
  exact hy_irr ⟨q, hyq.symm⟩

/-- The space `{x : ℝ // Irrational x}` of irrational numbers is not locally compact. -/
theorem not_locallyCompactSpace_subtype :
    ¬ LocallyCompactSpace {x : ℝ // Irrational x} := by
  intro hloc
  let x₀ : {x : ℝ // Irrational x} := ⟨Real.sqrt 2, irrational_sqrt_two⟩
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  have hx₀ : x₀ ∈ interior K := mem_interior_iff_mem_nhds.mpr hK_nhds
  rw [interior_eq_empty_of_isCompact hK_comp] at hx₀
  exact notMem_empty x₀ hx₀

/-- The space `{x : ℝ // Irrational x}` of irrational numbers is not compact. -/
theorem not_compactSpace_subtype : ¬ CompactSpace {x : ℝ // Irrational x} := by
  intro hcomp
  have h_univ : interior (univ : Set {x : ℝ // Irrational x}) = ∅ :=
    interior_eq_empty_of_isCompact isCompact_univ
  rw [interior_univ] at h_univ
  exact notMem_empty (⟨Real.sqrt 2, irrational_sqrt_two⟩ : {x : ℝ // Irrational x})
    (h_univ ▸ mem_univ _)

/-- The space `{x : ℝ // Irrational x}` of irrational numbers is not `σ`-compact, by Baire's
category theorem for Polish spaces and `interior_eq_empty_of_isCompact`. -/
theorem not_sigmaCompactSpace_subtype :
    ¬ SigmaCompactSpace {x : ℝ // Irrational x} := by
  intro hsigma
  obtain ⟨⟨K, hK_comp, hK_union⟩⟩ := hsigma
  have hbaire : BaireSpace {x : ℝ // Irrational x} :=
    IsGδ.setOfPred_irrational.baireSpace_of_dense dense_irrational
  have hclosed : ∀ n, IsClosed (K n) := fun n ↦ (hK_comp n).isClosed
  have hnd : ∀ n, IsNowhereDense (K n) := fun n ↦ by
    rw [IsNowhereDense, (hclosed n).closure_eq]
    exact interior_eq_empty_of_isCompact (hK_comp n)
  have hempty : interior (⋃ n, K n) = ∅ :=
    @interior_iUnion_eq_empty_of_isClosed_nat _ _ hbaire K hclosed hnd
  rw [hK_union, interior_univ] at hempty
  exact notMem_empty (⟨Real.sqrt 2, irrational_sqrt_two⟩ : {x : ℝ // Irrational x})
    (hempty ▸ mem_univ _)

end Irrational
