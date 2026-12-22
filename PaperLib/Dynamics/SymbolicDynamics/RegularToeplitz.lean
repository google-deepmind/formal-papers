module

public import PaperLib.Dynamics.Topological.Odometer.Downarowicz
public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity

import Mathlib.Data.Nat.Factorial.Basic

/-!
# Universal Odometer, Regular Toeplitz Sequences, and Basic Properties

This module develops the universal odometer $\varprojlim_k \mathbb{Z}/(k+1)!\mathbb{Z}$ and the
foundational theory of regular and universal regular Toeplitz sequences and subshifts: periodic
parts, period structures, asymptotic density convergence, essential periods, minimality, and
non-vacuity witnesses.

## Main declarations

- `Dynamics.universalOdometer`, `Dynamics.universalOdometerAddOne`,
  `Dynamics.isMinimalSubset_universalOdometerAddOne`,
  `Dynamics.eq_zero_of_nsmul_eq_zero_universalOdometer`: the universal odometer
  $\varprojlim_k \mathbb{Z}/(k+1)!\mathbb{Z}$, its minimal continuous $+1$ translation, and
  torsion-freeness.
- `Dynamics.periodicPart`, `Dynamics.IsPeriodStructure`, `Dynamics.periodicDensity`,
  `Dynamics.tendsto_periodicPart_density`, `Dynamics.IsEssentialPeriod`,
  `Dynamics.IsRegularToeplitzSeq`, `Dynamics.IsUniversalRegularToeplitzSeq`,
  `Dynamics.IsRegularToeplitzSubshift`: periodic skeletons, asymptotic density convergence,
  essential periods, and regular/universal regular Toeplitz sequences and subshifts.
- `Dynamics.IsRegularToeplitzSubshift.isMinimal`: minimality of regular Toeplitz subshifts.
- `Dynamics.exists_nontrivial_isRegularToeplitzSeq`,
  `Dynamics.exists_nontrivial_not_isRegularToeplitzSeq`,
  `Dynamics.exists_nontrivial_isRegularToeplitzSubshift`,
  `Dynamics.exists_nontrivial_not_isRegularToeplitzSubshift`: non-vacuity and separation witnesses
  on `Bool`.

## References

* Krzysztof Frączek, Adam Kanigowski, Mariusz Lemańczyk, *Prime number theorem for regular
  Toeplitz subshifts*, arXiv:2004.10418 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift
open PaperLib.Dynamics
open scoped Topology BigOperators

namespace Dynamics

/-! ### 1. Universal Odometer -/

section UniversalOdometer

/-- The universal odometer $\varprojlim_{k \in \mathbb{N}} \mathbb{Z}/(k+1)!\mathbb{Z}$, realized
as `PaperLib.Dynamics.InvLimOdometer (fun k ↦ k + 2)`. -/
abbrev universalOdometer : Type := InvLimOdometer (fun k : ℕ ↦ k + 2)

/-- The canonical $+1$ translation on `Dynamics.universalOdometer`. -/
def universalOdometerAddOne (g : universalOdometer) : universalOdometer :=
  InvLimOdometer.addOne (fun k : ℕ ↦ k + 2) g

/-- Definitional expansion of `Dynamics.universalOdometerAddOne`. -/
theorem universalOdometerAddOne_def (g : universalOdometer) :
    universalOdometerAddOne g = InvLimOdometer.addOne (fun k : ℕ ↦ k + 2) g := rfl

/-- The $+1$ translation on `Dynamics.universalOdometer` is continuous. -/
@[fun_prop]
theorem continuous_universalOdometerAddOne : Continuous universalOdometerAddOne :=
  InvLimOdometer.continuous_addOne (fun k : ℕ ↦ k + 2)

/-- The $k$-th partial product of `fun k ↦ k + 2` equals `(k + 1)!`. -/
@[simp]
theorem partialProd_universalOdometer (k : ℕ) :
    Odometer.partialProd (fun j : ℕ ↦ j + 2) k = (k + 1).factorial := by
  induction k with
  | zero =>
    rw [Odometer.partialProd_zero]
    decide
  | succ k ih =>
    rw [Odometer.partialProd_succ, ih, mul_comm, ← Nat.factorial_succ]

/-- For every positive `d : ℕ`, `d` divides `Odometer.partialProd (fun j ↦ j + 2) d`. -/
theorem dvd_partialProd_universalOdometer {d : ℕ} (hd : 0 < d) :
    d ∣ Odometer.partialProd (fun j : ℕ ↦ j + 2) d := by
  rw [partialProd_universalOdometer]
  exact Nat.dvd_factorial hd (Nat.le_succ d)

/-- `Dynamics.universalOdometer` is compact. -/
theorem compactSpace_universalOdometer : CompactSpace universalOdometer :=
  compactSpace_invLimOdometer_of_pos fun k ↦ Nat.succ_pos (k + 1)

/-- `Dynamics.universalOdometer` is Hausdorff. -/
theorem t2Space_universalOdometer : T2Space universalOdometer := inferInstance

/-- `Dynamics.universalOdometer` is totally disconnected. -/
theorem totallyDisconnectedSpace_universalOdometer :
    TotallyDisconnectedSpace universalOdometer := inferInstance

/-- The $+1$ translation `Dynamics.universalOdometerAddOne` is minimal on
`Dynamics.universalOdometer`. -/
theorem isMinimalSubset_universalOdometerAddOne :
    IsMinimalSubset universalOdometerAddOne Set.univ := by
  rw [isMinimalSubset_univ_iff continuous_universalOdometerAddOne]
  refine ⟨⟨0⟩, fun g ↦ ?_⟩
  have hdense : Dense (range fun n : ℕ ↦ (InvLimOdometer.addOne (fun k ↦ k + 2))^[n] 0) :=
    InvLimOdometer.dense_forwardOrbit_zero (fun k ↦ Nat.succ_pos (k + 1))
  have hhomeo : Dense ((g + ·) '' range fun n : ℕ ↦
      (InvLimOdometer.addOne (fun k ↦ k + 2))^[n] 0) :=
    (Homeomorph.addLeft g).surjective.denseRange.dense_image
      (Homeomorph.addLeft g).continuous hdense
  have hEq : (g + ·) '' (range fun n : ℕ ↦ (InvLimOdometer.addOne (fun k ↦ k + 2))^[n] 0) =
      range (fun n : ℕ ↦ universalOdometerAddOne^[n] g) := by
    ext z
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change (InvLimOdometer.addOne (fun k ↦ k + 2))^[n] g = _
      rw [InvLimOdometer.iterate_apply, InvLimOdometer.iterate_apply, zero_add]
    · rintro ⟨n, rfl⟩
      refine ⟨(InvLimOdometer.addOne (fun k ↦ k + 2))^[n] 0, ⟨n, rfl⟩, ?_⟩
      change g + _ = (InvLimOdometer.addOne (fun k ↦ k + 2))^[n] g
      rw [InvLimOdometer.iterate_apply, InvLimOdometer.iterate_apply, zero_add]
  rw [← hEq]
  exact hhomeo

/-- `Dynamics.universalOdometer` is torsion-free as an additive group. -/
theorem eq_zero_of_nsmul_eq_zero_universalOdometer {n : ℕ} (hn : 0 < n)
    {g : universalOdometer} (hg : n • g = 0) : g = 0 := by
  apply Subtype.ext
  funext k
  change g.val k = 0
  set M : ℕ := Odometer.partialProd (fun j : ℕ ↦ j + 2) k
  have hM_pos : 0 < M := Odometer.partialProd_pos (fun j ↦ Nat.succ_pos (j + 1)) k
  set j : ℕ := n * M
  have hkj : k ≤ j := by
    have hM_ge : k + 1 ≤ M := by
      rw [show M = (k + 1).factorial from partialProd_universalOdometer k]
      exact Nat.self_le_factorial (k + 1)
    have h1 : 1 * M ≤ n * M := Nat.mul_le_mul_right M hn
    omega
  have hj_dvd : n * M ∣ Odometer.partialProd (fun j : ℕ ↦ j + 2) j :=
    dvd_partialProd_universalOdometer (Nat.mul_pos hn hM_pos)
  have hgj_zero : (n : ZMod (Odometer.partialProd (fun j : ℕ ↦ j + 2) j)) * g.val j = 0 := by
    have h := congrArg (fun z : universalOdometer ↦ z.val j) hg
    simpa [AddSubgroup.coe_nsmul, nsmul_eq_mul] using h
  have hnz_j : NeZero (Odometer.partialProd (fun i : ℕ ↦ i + 2) j) :=
    ⟨(Odometer.partialProd_pos (fun i ↦ Nat.succ_pos (i + 1)) j).ne'⟩
  have hdvd_val : Odometer.partialProd (fun i : ℕ ↦ i + 2) j ∣ n * (g.val j).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hgj_zero
  have hdvd_nM : n * M ∣ n * (g.val j).val := dvd_trans hj_dvd hdvd_val
  have hdvd_M : M ∣ (g.val j).val := (Nat.mul_dvd_mul_iff_left hn).mp hdvd_nM
  have hcompat := g.property.castHom_of_le hkj
  rw [← hcompat]
  have hcast : ZMod.castHom (Odometer.partialProd_dvd_of_le (fun i : ℕ ↦ i + 2) hkj)
      (ZMod (Odometer.partialProd (fun j : ℕ ↦ j + 2) k)) (g.val j) =
      ((g.val j).val : ZMod (Odometer.partialProd (fun j : ℕ ↦ j + 2) k)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (g.val j), map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact hdvd_M

end UniversalOdometer

/-! ### 2. Periodic Parts, Period Structures, and Regular Toeplitz Sequences -/

section RegularToeplitzDefs

variable {A : Type*}

/-- The `p`-periodic part $\mathrm{Per}_p(x) = \{n \in \mathbb{Z} \mid \forall k \in \mathbb{Z},\;
x(n + k p) = x(n)\}$ of a bi-infinite sequence `x : ℤ → A`. -/
def periodicPart (x : ℤ → A) (p : ℕ) : Set ℤ :=
  {n : ℤ | ∀ k : ℤ, x (n + k * (p : ℤ)) = x n}

/-- Definitional expansion of `Dynamics.periodicPart`. -/
theorem periodicPart_def (x : ℤ → A) (p : ℕ) :
    periodicPart x p = {n : ℤ | ∀ k : ℤ, x (n + k * (p : ℤ)) = x n} := rfl

@[simp, grind =]
theorem mem_periodicPart_iff {x : ℤ → A} {p : ℕ} {n : ℤ} :
    n ∈ periodicPart x p ↔ ∀ k : ℤ, x (n + k * (p : ℤ)) = x n := Iff.rfl

/-- Membership in `periodicPart x p` is invariant under adding multiples of `p`. -/
theorem periodicPart_add_mul_iff {x : ℤ → A} {p : ℕ} (n m : ℤ) :
    n + m * (p : ℤ) ∈ periodicPart x p ↔ n ∈ periodicPart x p := by
  constructor
  · intro h k
    have h1 := h (k - m)
    have h2 := h (-m)
    rw [show n + m * (p : ℤ) + (k - m) * (p : ℤ) = n + k * (p : ℤ) by ring] at h1
    rw [show n + m * (p : ℤ) + -m * (p : ℤ) = n by ring] at h2
    exact h1.trans h2.symm
  · intro h k
    rw [show n + m * (p : ℤ) + k * (p : ℤ) = n + (m + k) * (p : ℤ) by ring]
    exact (h (m + k)).trans (h m).symm

/-- If `n ≡ m [ZMOD p]`, then `n ∈ periodicPart x p ↔ m ∈ periodicPart x p`. -/
theorem periodicPart_congr_mod {x : ℤ → A} {p : ℕ} {n m : ℤ}
    (h : (p : ℤ) ∣ m - n) : n ∈ periodicPart x p ↔ m ∈ periodicPart x p := by
  rcases h with ⟨k, hk⟩
  have hm : m = n + k * (p : ℤ) := by linarith
  rw [hm, periodicPart_add_mul_iff]

/-- If `n ∈ periodicPart x p` and `p ∣ q`, then `n ∈ periodicPart x q`. -/
theorem periodicPart_mono_dvd {x : ℤ → A} {p q : ℕ} (hpq : p ∣ q) :
    periodicPart x p ⊆ periodicPart x q := by
  rcases hpq with ⟨c, rfl⟩
  intro n hn k
  rw [Nat.cast_mul, show n + k * ((p : ℤ) * (c : ℤ)) = n + (k * c) * (p : ℤ) by ring]
  exact hn (k * c)

/-- A sequence `p : ℕ → ℕ` is a period structure if every term is positive and `p m ∣ p (m + 1)`. -/
def IsPeriodStructure (p : ℕ → ℕ) : Prop :=
  (∀ m : ℕ, 0 < p m) ∧ (∀ m : ℕ, p m ∣ p (m + 1))

/-- Definitional expansion of `Dynamics.IsPeriodStructure`. -/
theorem isPeriodStructure_def (p : ℕ → ℕ) :
    IsPeriodStructure p = ((∀ m : ℕ, 0 < p m) ∧ (∀ m : ℕ, p m ∣ p (m + 1))) := rfl

@[simp, grind =]
theorem isPeriodStructure_iff {p : ℕ → ℕ} :
    IsPeriodStructure p ↔ (∀ m : ℕ, 0 < p m) ∧ (∀ m : ℕ, p m ∣ p (m + 1)) := Iff.rfl

/-- Every term of a period structure is strictly positive. -/
theorem IsPeriodStructure.pos {p : ℕ → ℕ} (hp : IsPeriodStructure p) (m : ℕ) : 0 < p m := hp.1 m

/-- Every term of a period structure divides its successor. -/
theorem IsPeriodStructure.dvd_succ {p : ℕ → ℕ} (hp : IsPeriodStructure p) (m : ℕ) :
    p m ∣ p (m + 1) := hp.2 m

/-- Divisibility along a period structure is monotone in the index. -/
theorem IsPeriodStructure.dvd_of_le {p : ℕ → ℕ} (hp : IsPeriodStructure p) {m n : ℕ}
    (hmn : m ≤ n) : p m ∣ p n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact dvd_refl _
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hmn with hle | rfl
    · exact dvd_trans (ih hle) (hp.2 n)
    · exact dvd_refl _

/-- Fraction of residue classes modulo `p` belonging to `periodicPart x p`. -/
noncomputable def periodicDensity (x : ℤ → A) (p : ℕ) : ℝ := by
  classical
  exact (((Finset.range p).filter (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart x p)).card : ℝ) / (p : ℝ)

/-- Definitional expansion of `Dynamics.periodicDensity`. -/
theorem periodicDensity_def (x : ℤ → A) (p : ℕ) :
    periodicDensity x p =
      (by classical
        exact (((Finset.range p).filter
          (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart x p)).card : ℝ) / (p : ℝ)) := rfl

/-- `Dynamics.periodicDensity` is always nonnegative. -/
theorem periodicDensity_nonneg (x : ℤ → A) (p : ℕ) : 0 ≤ periodicDensity x p := by
  classical
  rw [periodicDensity_def]
  positivity

/-- `Dynamics.periodicDensity` is always at most `1`. -/
theorem periodicDensity_le_one (x : ℤ → A) (p : ℕ) : periodicDensity x p ≤ 1 := by
  classical
  rw [periodicDensity_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hp)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)

private lemma card_filter_periodicPart_Ico_block (x : ℤ → A) {p : ℕ} (hp : 0 < p) (a : ℤ) :
    by classical
      exact ((Finset.Ico a (a + (p : ℤ))).filter (fun n : ℤ ↦ n ∈ periodicPart x p)).card =
        ((Finset.range p).filter (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart x p)).card := by
  classical
  refine Finset.card_bij (fun n _ ↦ (n % (p : ℤ)).toNat) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
    have hmod_nn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hpz.ne'
    have hmod_lt : n % (p : ℤ) < p := Int.emod_lt_of_pos n hpz
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg hmod_nn]
    exact (periodicPart_congr_mod (n := n) (m := n % (p : ℤ))
      ⟨-(n / (p : ℤ)), by linarith [Int.emod_add_mul_ediv n (p : ℤ)]⟩).mp hn.2
  · intro n₁ hn₁ n₂ hn₂ hEq
    rw [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
    have h1 := Int.emod_nonneg n₁ hpz.ne'
    have h2 := Int.emod_nonneg n₂ hpz.ne'
    have hmod : n₁ % (p : ℤ) = n₂ % (p : ℤ) := by omega
    have hdvd : (p : ℤ) ∣ n₁ - n₂ := Int.ModEq.dvd hmod.symm
    rcases hdvd with ⟨k, hk⟩
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have : k ≤ -1 := by omega
      have : n₁ - n₂ ≤ -(p : ℤ) := by nlinarith
      omega
    · omega
    · have : 1 ≤ k := by omega
      have : (p : ℤ) ≤ n₁ - n₂ := by nlinarith
      omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
    let r : ℤ := ((i : ℤ) - a) % (p : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hpz.ne'
    have hr_lt : r < p := Int.emod_lt_of_pos _ hpz
    refine ⟨a + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · have hdvd : (p : ℤ) ∣ (a + r) - (i : ℤ) := by
        have := Int.emod_add_mul_ediv ((i : ℤ) - a) (p : ℤ)
        exact ⟨-(((i : ℤ) - a) / (p : ℤ)), by dsimp [r]; linarith⟩
      exact (periodicPart_congr_mod hdvd).mp hi.2
    · have hmod : (a + r) % (p : ℤ) = (i : ℤ) := by
        have h1 : (a + r) % (p : ℤ) = (i : ℤ) % (p : ℤ) := by
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have := Int.emod_add_mul_ediv ((i : ℤ) - a) (p : ℤ)
          exact Int.emod_eq_zero_of_dvd ⟨-(((i : ℤ) - a) / (p : ℤ)), by dsimp [r]; linarith⟩
        rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg i) (by exact_mod_cast hi.1)]
      rw [hmod]
      exact Int.toNat_natCast i

private lemma card_filter_periodicPart_Ico_mul (x : ℤ → A) {p : ℕ} (hp : 0 < p) (a : ℤ) (q : ℕ) :
    by classical
      exact ((Finset.Ico a (a + ((q * p : ℕ) : ℤ))).filter
          (fun n : ℤ ↦ n ∈ periodicPart x p)).card =
        q * ((Finset.range p).filter (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart x p)).card := by
  classical
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico a (a + (((q + 1) * p : ℕ) : ℤ)) =
        Finset.Ico a (a + ((q * p : ℕ) : ℤ)) ∪
          Finset.Ico (a + ((q * p : ℕ) : ℤ)) (a + ((q * p : ℕ) : ℤ) + (p : ℤ)) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_union]
      rw [show (((q + 1) * p : ℕ) : ℤ) = ((q * p : ℕ) : ℤ) + (p : ℤ) by push_cast; ring]
      omega
    have hdisj : Disjoint (Finset.Ico a (a + ((q * p : ℕ) : ℤ)))
        (Finset.Ico (a + ((q * p : ℕ) : ℤ)) (a + ((q * p : ℕ) : ℤ) + (p : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_Ico] at hz1 hz2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj), ih, card_filter_periodicPart_Ico_block x hp]
    ring

/-- The symmetric asymptotic density of `periodicPart x p` in `[-N, N]` converges to
`periodicDensity x p` for every `0 < p`. -/
theorem tendsto_periodicPart_density (x : ℤ → A) {p : ℕ} (hp : 0 < p) :
    by classical
      exact Tendsto (fun N : ℕ ↦
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
          (fun n : ℤ ↦ n ∈ periodicPart x p)).card : ℝ) / (2 * (N : ℝ) + 1))
        atTop (𝓝 (periodicDensity x p)) := by
  classical
  set c : ℕ := ((Finset.range p).filter (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart x p)).card
  have hc_le : c ≤ p := (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hbound : ∀ N : ℕ,
      |(((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n : ℤ ↦ n ∈ periodicPart x p)).card : ℝ) / (2 * (N : ℝ) + 1) -
        periodicDensity x p| ≤ (p : ℝ) / (2 * (N : ℝ) + 1) := by
    intro N
    set L : ℕ := 2 * N + 1
    set q : ℕ := L / p
    have hIcc : Finset.Icc (-(N : ℤ)) (N : ℤ) = Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (L : ℤ)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_Ico]; dsimp [L]; omega
    have hsub1 : Finset.Ico (-(N : ℤ)) (-(N : ℤ) + ((q * p : ℕ) : ℤ)) ⊆
        Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [hIcc]
      intro z hz
      simp only [Finset.mem_Ico] at hz ⊢
      have hqp : q * p ≤ L := Nat.div_mul_le_self L p
      omega
    have hsub2 : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
        Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (((q + 1) * p : ℕ) : ℤ)) := by
      rw [hIcc]
      intro z hz
      simp only [Finset.mem_Ico] at hz ⊢
      have hqp : L < (q + 1) * p := by
        have h1 := Nat.div_add_mod L p
        have h2 := Nat.mod_lt L hp
        dsimp [q]
        rw [add_mul, one_mul, mul_comm (L / p) p]
        omega
      omega
    have hcard_lo : q * c ≤ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n : ℤ ↦ n ∈ periodicPart x p)).card := by
      rw [← card_filter_periodicPart_Ico_mul x hp (-(N : ℤ)) q]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hsub1)
    have hcard_hi : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n : ℤ ↦ n ∈ periodicPart x p)).card ≤ (q + 1) * c := by
      rw [← card_filter_periodicPart_Ico_mul x hp (-(N : ℤ)) (q + 1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hsub2)
    have hL_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hL_cast : (L : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [L]; push_cast; ring
    have hqp_lo : (q : ℝ) * p ≤ (L : ℝ) := by exact_mod_cast Nat.div_mul_le_self L p
    have hqp_hi : (L : ℝ) ≤ ((q : ℝ) + 1) * p := by
      have h1 : L ≤ (q + 1) * p := by
        have h2 := Nat.div_add_mod L p; have h3 := Nat.mod_lt L hp
        dsimp [q]; rw [add_mul, one_mul, mul_comm (L / p) p]; omega
      exact_mod_cast h1
    have hdens : periodicDensity x p = (c : ℝ) / (p : ℝ) := rfl
    have hc_le_r : (c : ℝ) ≤ p := by exact_mod_cast hc_le
    rw [hdens, abs_le]
    have hlo_r : (q : ℝ) * c ≤ (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n : ℤ ↦ n ∈ periodicPart x p)).card : ℝ) := by exact_mod_cast hcard_lo
    have hhi_r : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n : ℤ ↦ n ∈ periodicPart x p)).card : ℝ) ≤ ((q : ℝ) + 1) * c := by
      exact_mod_cast hcard_hi
    have hmul_lo : (L : ℝ) * (c : ℝ) ≤ (q : ℝ) * (c : ℝ) * (p : ℝ) + (p : ℝ) * (p : ℝ) := by
      have h1 : ((L : ℝ) - (p : ℝ)) ≤ (q : ℝ) * (p : ℝ) := by nlinarith
      have h2 : ((L : ℝ) - (p : ℝ)) * (c : ℝ) ≤ (q : ℝ) * (p : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg c)
      nlinarith
    have hmul_hi : ((q : ℝ) + 1) * (c : ℝ) * (p : ℝ) ≤ (L : ℝ) * (c : ℝ) + (p : ℝ) * (p : ℝ) := by
      have h1 : ((q : ℝ) + 1) * (p : ℝ) ≤ (L : ℝ) + (p : ℝ) := by nlinarith
      have h2 : ((q : ℝ) + 1) * (p : ℝ) * (c : ℝ) ≤ ((L : ℝ) + (p : ℝ)) * (c : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg c)
      nlinarith
    rw [← hL_cast]
    have hL_ne : (L : ℝ) ≠ 0 := by linarith
    have hL_rpos : (0 : ℝ) < L := by linarith
    set K : ℝ := (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n : ℤ ↦ n ∈ periodicPart x p)).card : ℝ)
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ hp_pos]
      have h1 : (c : ℝ) * (L : ℝ) ≤ (K + (p : ℝ)) * (p : ℝ) := by nlinarith
      have h2 : (K / (L : ℝ) + (p : ℝ) / (L : ℝ)) * (p : ℝ) =
          (K + (p : ℝ)) * (p : ℝ) / (L : ℝ) := by ring
      rw [h2, le_div_iff₀ hL_rpos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hL_rpos]
      have h1 : K * (p : ℝ) ≤ ((p : ℝ) + (L : ℝ) * (c : ℝ) / (p : ℝ)) * (p : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hp_pos.ne']
        nlinarith
      have h2 : ((p : ℝ) / (L : ℝ) + (c : ℝ) / (p : ℝ)) * (L : ℝ) =
          (p : ℝ) + (L : ℝ) * (c : ℝ) / (p : ℝ) := by
        field_simp [hp_pos.ne', hL_ne]
      rw [h2]
      exact le_of_mul_le_mul_right h1 hp_pos
  have hzero : Tendsto (fun N : ℕ ↦ (p : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hzero
  simpa only [Real.norm_eq_abs] using hbound N

/-- A positive integer `p` is an **essential period** of `x : ℤ → A` if no integer shift `r` not
divisible by `p` fixes `x` on `periodicPart x p`. -/
def IsEssentialPeriod (x : ℤ → A) (p : ℕ) : Prop :=
  0 < p ∧ ∀ r : ℤ, ¬ ((p : ℤ) ∣ r) → ∃ n ∈ periodicPart x p, x (n + r) ≠ x n

/-- Definitional expansion of `Dynamics.IsEssentialPeriod`. -/
theorem isEssentialPeriod_def (x : ℤ → A) (p : ℕ) :
    IsEssentialPeriod x p =
      (0 < p ∧ ∀ r : ℤ, ¬ ((p : ℤ) ∣ r) → ∃ n ∈ periodicPart x p, x (n + r) ≠ x n) := rfl

@[simp, grind =]
theorem isEssentialPeriod_iff {x : ℤ → A} {p : ℕ} :
    IsEssentialPeriod x p ↔
      0 < p ∧ ∀ r : ℤ, ¬ ((p : ℤ) ∣ r) → ∃ n ∈ periodicPart x p, x (n + r) ≠ x n := Iff.rfl

/-- A bi-infinite sequence `x : ℤ → A` is **regular Toeplitz** if it admits a period structure `p`
whose periodic parts cover `ℤ` and have asymptotic density converging to `1`. -/
def IsRegularToeplitzSeq (x : ℤ → A) : Prop :=
  ∃ p : ℕ → ℕ, IsPeriodStructure p ∧ (⋃ m : ℕ, periodicPart x (p m) = Set.univ) ∧
    Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1)

/-- Definitional expansion of `Dynamics.IsRegularToeplitzSeq`. -/
theorem isRegularToeplitzSeq_def (x : ℤ → A) :
    IsRegularToeplitzSeq x =
      (∃ p : ℕ → ℕ, IsPeriodStructure p ∧ (⋃ m : ℕ, periodicPart x (p m) = Set.univ) ∧
        Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1)) := rfl

@[simp, grind =]
theorem isRegularToeplitzSeq_iff {x : ℤ → A} :
    IsRegularToeplitzSeq x ↔
      ∃ p : ℕ → ℕ, IsPeriodStructure p ∧ (⋃ m : ℕ, periodicPart x (p m) = Set.univ) ∧
        Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1) := Iff.rfl

/-- A bi-infinite sequence `x : ℤ → A` is **universal regular Toeplitz** if it admits a period
structure `p` of essential periods divisible by every positive integer, whose periodic parts cover
`ℤ` with density tending to `1`. -/
def IsUniversalRegularToeplitzSeq (x : ℤ → A) : Prop :=
  ∃ p : ℕ → ℕ, IsPeriodStructure p ∧ (∀ m : ℕ, IsEssentialPeriod x (p m)) ∧
    (∀ d : ℕ, 0 < d → ∃ m : ℕ, d ∣ p m) ∧ (⋃ m : ℕ, periodicPart x (p m) = Set.univ) ∧
    Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1)

/-- Definitional expansion of `Dynamics.IsUniversalRegularToeplitzSeq`. -/
theorem isUniversalRegularToeplitzSeq_def (x : ℤ → A) :
    IsUniversalRegularToeplitzSeq x =
      (∃ p : ℕ → ℕ, IsPeriodStructure p ∧ (∀ m : ℕ, IsEssentialPeriod x (p m)) ∧
        (∀ d : ℕ, 0 < d → ∃ m : ℕ, d ∣ p m) ∧ (⋃ m : ℕ, periodicPart x (p m) = Set.univ) ∧
        Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1)) := rfl

@[simp, grind =]
theorem isUniversalRegularToeplitzSeq_iff {x : ℤ → A} :
    IsUniversalRegularToeplitzSeq x ↔
      ∃ p : ℕ → ℕ, IsPeriodStructure p ∧ (∀ m : ℕ, IsEssentialPeriod x (p m)) ∧
        (∀ d : ℕ, 0 < d → ∃ m : ℕ, d ∣ p m) ∧ (⋃ m : ℕ, periodicPart x (p m) = Set.univ) ∧
        Tendsto (fun m : ℕ ↦ periodicDensity x (p m)) atTop (𝓝 1) := Iff.rfl

/-- Every universal regular Toeplitz sequence is regular Toeplitz. -/
theorem IsUniversalRegularToeplitzSeq.isRegularToeplitzSeq {x : ℤ → A}
    (hx : IsUniversalRegularToeplitzSeq x) : IsRegularToeplitzSeq x := by
  rcases hx with ⟨p, hp, _, _, hunion, hlim⟩
  exact ⟨p, hp, hunion, hlim⟩

/-- Every universal regular Toeplitz sequence is aperiodic. -/
theorem IsUniversalRegularToeplitzSeq.aperiodic {x : ℤ → A}
    (hx : IsUniversalRegularToeplitzSeq x) :
    ∀ q : ℕ, 0 < q → ∃ n : ℤ, x (n + (q : ℤ)) ≠ x n := by
  rcases hx with ⟨p, _, hess, hdiv, _, _⟩
  intro q hq
  obtain ⟨m, hm⟩ := hdiv (2 * q) (by omega)
  have hndvd : ¬ ((p m : ℤ) ∣ (q : ℤ)) := by
    intro h
    have hnat : p m ∣ q := Int.ofNat_dvd.mp h
    have hle1 : 2 * q ≤ p m := Nat.le_of_dvd (hess m).1 hm
    have hle2 : p m ≤ q := Nat.le_of_dvd hq hnat
    omega
  obtain ⟨n, -, hne⟩ := (hess m).2 (q : ℤ) hndvd
  exact ⟨n, hne⟩

/-- A two-sided subshift `X : Subshift A ℤ` is a **regular Toeplitz subshift** if it equals
`Subshift.hull {x}` for some regular Toeplitz sequence `x : ℤ → A`. -/
def IsRegularToeplitzSubshift [TopologicalSpace A] (X : Subshift A ℤ) : Prop :=
  ∃ x : ℤ → A, IsRegularToeplitzSeq x ∧ X = Subshift.hull ({x} : Set (ℤ → A))

/-- Definitional expansion of `Dynamics.IsRegularToeplitzSubshift`. -/
theorem isRegularToeplitzSubshift_def [TopologicalSpace A] (X : Subshift A ℤ) :
    IsRegularToeplitzSubshift X =
      (∃ x : ℤ → A, IsRegularToeplitzSeq x ∧ X = Subshift.hull ({x} : Set (ℤ → A))) := rfl

@[simp, grind =]
theorem isRegularToeplitzSubshift_iff [TopologicalSpace A] {X : Subshift A ℤ} :
    IsRegularToeplitzSubshift X ↔
      ∃ x : ℤ → A, IsRegularToeplitzSeq x ∧ X = Subshift.hull ({x} : Set (ℤ → A)) := Iff.rfl

private lemma exists_period_covering_range {x : ℤ → A} {p : ℕ → ℕ}
    (hp : IsPeriodStructure p) (hunion : ⋃ m : ℕ, periodicPart x (p m) = Set.univ)
    (a : ℤ) (n : ℕ) :
    ∃ m : ℕ, ∀ j < n, a + (j : ℤ) ∈ periodicPart x (p m) := by
  have hall : ∀ j : Fin n, ∃ m : ℕ, a + (j.val : ℤ) ∈ periodicPart x (p m) := fun j ↦ by
    have hmem : a + (j.val : ℤ) ∈ ⋃ m : ℕ, periodicPart x (p m) := hunion.symm ▸ mem_univ _
    exact mem_iUnion.mp hmem
  choose f hf using hall
  let M : ℕ := Finset.univ.sup f
  refine ⟨M, fun j hj ↦ ?_⟩
  have hle : f (⟨j, hj⟩ : Fin n) ≤ M := Finset.le_sup (f := f) (Finset.mem_univ (⟨j, hj⟩ : Fin n))
  exact periodicPart_mono_dvd (hp.dvd_of_le hle) (hf ⟨j, hj⟩)

/-- Every regular Toeplitz subshift over a finite discrete alphabet is minimal. -/
theorem IsRegularToeplitzSubshift.isMinimal [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℤ} (hX : IsRegularToeplitzSubshift X) :
    IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ := by
  rcases hX with ⟨x, ⟨p, hp, hunion, _⟩, rfl⟩
  rw [← isUniformlyRecurrentBiInfinite_iff_isMinimalSubset_hull]
  intro w hw
  rcases hw with ⟨a, ha⟩
  obtain ⟨m, hm⟩ := exists_period_covering_range hp hunion a w.length
  refine ⟨p m + w.length, fun b ↦ ?_⟩
  have hp_pos : (0 : ℤ) < p m := Nat.cast_pos.mpr (hp.pos m)
  let r : ℤ := (a - b) % (p m : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ hp_pos.ne'
  have hr_lt : r < p m := Int.emod_lt_of_pos _ hp_pos
  have hsub : InfiniteWord.biSlice x (b + r) w.length = InfiniteWord.biSlice x a w.length := by
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [InfiniteWord.length_biSlice] at hj
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    have hk : ∃ k : ℤ, b + r = a + k * (p m : ℤ) := by
      refine ⟨-((a - b) / (p m : ℤ)), ?_⟩
      have := Int.emod_add_mul_ediv (a - b) (p m : ℤ)
      dsimp [r]; linarith
    rcases hk with ⟨k, hk⟩
    rw [show b + r + (j : ℤ) = (a + (j : ℤ)) + k * (p m : ℤ) by linarith]
    exact hm j hj k
  refine ⟨b + r, by omega, by omega, hsub.trans ha⟩

end RegularToeplitzDefs

/-! ### 3. Non-Vacuity and Separation Witnesses on `Bool` -/

section Witnesses

/-- Positive witness for `Dynamics.IsRegularToeplitzSeq` on the nontrivial alphabet `Bool`. -/
theorem exists_nontrivial_isRegularToeplitzSeq :
    ∃ x : ℤ → Bool, IsRegularToeplitzSeq x := by
  refine ⟨fun _ ↦ false, fun _ ↦ 1, ⟨fun _ ↦ Nat.one_pos, fun _ ↦ dvd_refl 1⟩, ?_, ?_⟩
  · exact eq_univ_of_forall fun n ↦ mem_iUnion.mpr ⟨0, fun _ ↦ rfl⟩
  · have h1 : ∀ m : ℕ, periodicDensity (fun _ : ℤ ↦ false) 1 = 1 := fun _ ↦ by
      classical
      rw [periodicDensity_def]
      have hf : (Finset.range 1).filter (fun i : ℕ ↦ (i : ℤ) ∈ periodicPart (fun _ : ℤ ↦ false) 1) =
          Finset.range 1 := Finset.filter_true_of_mem fun _ _ _ ↦ rfl
      rw [hf]; norm_num
    rw [funext h1]
    exact tendsto_const_nhds

/-- Negative witness for `Dynamics.IsRegularToeplitzSeq` on `Bool`: the indicator of `{0}` is not
regular Toeplitz. -/
theorem exists_nontrivial_not_isRegularToeplitzSeq :
    ∃ x : ℤ → Bool, ¬ IsRegularToeplitzSeq x := by
  refine ⟨fun n : ℤ ↦ decide (n = 0), ?_⟩
  rintro ⟨p, hp, hunion, _⟩
  have h0 : (0 : ℤ) ∈ ⋃ m : ℕ, periodicPart (fun n : ℤ ↦ decide (n = 0)) (p m) :=
    hunion.symm ▸ mem_univ 0
  rcases mem_iUnion.mp h0 with ⟨m, hm⟩
  have h1 := hm 1
  simp only [zero_add, one_mul, decide_true] at h1
  have : (p m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hp.pos m).ne'
  simp only [decide_eq_true_eq] at h1
  exact this h1

/-- Positive witness for `Dynamics.IsRegularToeplitzSubshift` on `Bool`. -/
theorem exists_nontrivial_isRegularToeplitzSubshift :
    ∃ X : Subshift Bool ℤ, IsRegularToeplitzSubshift X :=
  let ⟨x, hx⟩ := exists_nontrivial_isRegularToeplitzSeq
  ⟨Subshift.hull ({x} : Set (ℤ → Bool)), x, hx, rfl⟩

/-- Negative witness for `Dynamics.IsRegularToeplitzSubshift` on `Bool`: the full shift `⊤` is not
a regular Toeplitz subshift (it is not minimal). -/
theorem exists_nontrivial_not_isRegularToeplitzSubshift :
    ∃ X : Subshift Bool ℤ, ¬ IsRegularToeplitzSubshift X := by
  refine ⟨⊤, fun htop ↦ ?_⟩
  have hmin := htop.isMinimal
  let cF : Subshift Bool ℤ := Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))
  have hne : (cF : Set (ℤ → Bool)).Nonempty := ⟨fun _ ↦ false, Subshift.subset_hull _ rfl⟩
  have hEq := ((Subshift.isMinimalSubset_restrictShift_iff_forall_subshift (⊤ : Subshift Bool ℤ)).mp
    hmin).2 cF hne le_top
  have htrue : (fun _ : ℤ ↦ true) ∈ cF := hEq ▸ trivial
  have hslice := (mem_hull_singleton_iff (fun _ : ℤ ↦ false) (fun _ : ℤ ↦ true)).mp htrue 0 1
  rcases hslice with ⟨i, hi⟩
  have h0 := congrArg (·[0]?) hi
  rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact Nat.zero_lt_one),
    List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact Nat.zero_lt_one),
    InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at h0
  cases h0

end Witnesses

end Dynamics
