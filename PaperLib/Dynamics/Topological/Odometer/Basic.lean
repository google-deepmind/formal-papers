module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Instances.Discrete

/-!
# $S$-Adic Odometers, Carry Arithmetic, and Inverse-Limit Odometers

This module develops the foundational carriers, product and inverse-limit topologies, base-sequence
arithmetic, and $+1$ dynamics for general $S$-adic odometers associated with a base sequence
$s : \mathbb{N} \to \mathbb{N}$ (using $0$-based indexing so that $(s_1, s_2, \dots)$ in $1$-based
notation corresponds to $k \mapsto s_k$ for $k \in \mathbb{N}$).

## Main definitions

- `PaperLib.Dynamics.Odometer`, `PaperLib.Dynamics.Odometer.equivPi`,
  `PaperLib.Dynamics.Odometer.homeomorphPi`: bundled digit carrier
  $\mathbb{Z}(s) = \prod_{k \in \mathbb{N}} \mathbb{Z}/s_k\mathbb{Z}$ and product topology.
- `PaperLib.Dynamics.Odometer.IsBaseSeq`, `PaperLib.Dynamics.Odometer.constBaseSeq`,
  `PaperLib.Dynamics.Odometer.consBaseSeq`, `PaperLib.Dynamics.Odometer.partialProd`,
  `PaperLib.Dynamics.Odometer.doublePhase`: odometer base sequences, canonical constant/cons
  families, partial products $s_0 \cdots s_{k-1}$, and phase doubling.
- `PaperLib.Dynamics.Odometer.one`, `PaperLib.Dynamics.Odometer.carry`,
  `PaperLib.Dynamics.Odometer.carryAdd`, `PaperLib.Dynamics.Odometer.addOne`: carry arithmetic and
  the intrinsic $+1$ map.
- `PaperLib.Dynamics.IsInvLimCompatible`, `PaperLib.Dynamics.invLimOdometerSubgroup`,
  `PaperLib.Dynamics.InvLimOdometer`, `PaperLib.Dynamics.InvLimOdometer.one`,
  `PaperLib.Dynamics.InvLimOdometer.addOne`: inverse-limit realization
  $\widetilde{\mathbb{Z}}(s) = \varprojlim_k \mathbb{Z}/(s_0 \cdots s_{k-1})\mathbb{Z}$ and its
  $+\tilde{1}$ translation dynamics.

## Main results

- `PaperLib.Dynamics.compactSpace_odometer_of_pos`: compact Hausdorff totally disconnected
  zero-dimensional second-countable properties of `Odometer s`.
- `PaperLib.Dynamics.Odometer.addOne_eq_add_one`,
  `PaperLib.Dynamics.Odometer.continuous_addOne`: continuity and carry-addition identity for `+1`.
- `PaperLib.Dynamics.isClosed_invLimOdometerSubgroup`,
  `PaperLib.Dynamics.compactSpace_invLimOdometer_of_pos`: closedness and compactness of the
  inverse-limit realization.

## References

- Tomasz Downarowicz, *Survey of odometers and Toeplitz flows*, Algebraic and Topological Dynamics,
  Contemp. Math. **385**, Amer. Math. Soc. (2005), 7–37, DOI `10.1090/conm/385/07188`.
- Jorge Buescu and Ian Stewart, *Liapunov stability and adding machines*, Ergodic Theory Dynam.
  Systems **15** (1995), 271–290, DOI `10.1017/S0143385700008373`.
-/

public section

open Set Function
open scoped Topology BigOperators

namespace PaperLib.Dynamics

/-- The $S$-adic odometer carrier
$\mathbb{Z}(S) = \prod_{k \in \mathbb{N}} \mathbb{Z}/s_k\mathbb{Z}$ whose elements are sequences of
residue digits modulo the bases `s k`. -/
@[ext]
structure Odometer (s : ℕ → ℕ) : Type where
  /-- The coordinate digits $(z_k)_{k \in \mathbb{N}}$ in
  $\prod_{k \in \mathbb{N}} \mathbb{Z}/s_k\mathbb{Z}$. -/
  digits : ∀ k : ℕ, ZMod (s k)

namespace Odometer

section CarrierAndTopology

/-- Canonical equivalence between `Odometer s` and the raw product `∀ k : ℕ, ZMod (s k)`. -/
@[expose]
def equivPi (s : ℕ → ℕ) : Odometer s ≃ ∀ k : ℕ, ZMod (s k) where
  toFun z := z.digits
  invFun z := ⟨z⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivPi_apply (s : ℕ → ℕ) (z : Odometer s) : equivPi s z = z.digits := rfl

@[simp, grind =]
theorem equivPi_symm_apply (s : ℕ → ℕ) (z : ∀ k : ℕ, ZMod (s k)) :
    (equivPi s).symm z = ⟨z⟩ := rfl

/-- Product topology on `Odometer s` induced by the digit projection `Odometer.digits`. -/
instance instTopologicalSpace (s : ℕ → ℕ) : TopologicalSpace (Odometer s) :=
  TopologicalSpace.induced Odometer.digits inferInstance

/-- `Odometer.digits` induces the product topology on `Odometer s`. -/
theorem isInducing_digits (s : ℕ → ℕ) :
    Topology.IsInducing (Odometer.digits : Odometer s → ∀ k : ℕ, ZMod (s k)) := ⟨rfl⟩

/-- Continuity of the coordinate-sequence projection `Odometer.digits`. -/
@[fun_prop]
theorem continuous_digits (s : ℕ → ℕ) :
    Continuous (Odometer.digits : Odometer s → ∀ k : ℕ, ZMod (s k)) :=
  (isInducing_digits s).continuous

/-- Continuity of evaluation at coordinate `k` on `Odometer s`. -/
@[fun_prop]
theorem continuous_digit (s : ℕ → ℕ) (k : ℕ) : Continuous fun z : Odometer s ↦ z.digits k :=
  (continuous_apply k).comp (continuous_digits s)

/-- A map into `Odometer s` is continuous iff all coordinate functions are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {s : ℕ → ℕ} {f : X → Odometer s} :
    Continuous f ↔ ∀ k : ℕ, Continuous fun x ↦ (f x).digits k := by
  rw [(isInducing_digits s).continuous_iff, continuous_pi_iff]
  rfl

/-- Canonical homeomorphism between `Odometer s` and the product `∀ k : ℕ, ZMod (s k)`. -/
@[expose]
def homeomorphPi (s : ℕ → ℕ) : Odometer s ≃ₜ ∀ k : ℕ, ZMod (s k) where
  toEquiv := equivPi s
  continuous_toFun := continuous_digits s
  continuous_invFun := (isInducing_digits s).continuous_iff.mpr continuous_id

@[simp, grind =]
theorem homeomorphPi_apply (s : ℕ → ℕ) (z : Odometer s) : homeomorphPi s z = z.digits := rfl

@[simp, grind =]
theorem homeomorphPi_symm_apply (s : ℕ → ℕ) (z : ∀ k : ℕ, ZMod (s k)) :
    (homeomorphPi s).symm z = ⟨z⟩ := rfl

/-- Compactness of `Odometer s` when all base entries are nonzero. -/
instance instCompactSpace (s : ℕ → ℕ) [∀ k, NeZero (s k)] : CompactSpace (Odometer s) :=
  (homeomorphPi s).symm.compactSpace

/-- `Odometer s` is Hausdorff. -/
instance instT2Space (s : ℕ → ℕ) : T2Space (Odometer s) :=
  (homeomorphPi s).symm.t2Space

/-- `Odometer s` is totally disconnected. -/
instance instTotallyDisconnectedSpace (s : ℕ → ℕ) : TotallyDisconnectedSpace (Odometer s) :=
  (homeomorphPi s).symm.totallyDisconnectedSpace

/-- `Odometer s` is zero-dimensional with a neighborhood basis of finite-coordinate clopen
cylinders. -/
instance instZeroDimensionalSpace (s : ℕ → ℕ) : ZeroDimensionalSpace (Odometer s) := by
  refine ZeroDimensionalSpace.of_hasBasis fun z ↦ ⟨Finset ℕ, fun _ ↦ True,
    fun F ↦ {w : Odometer s | ∀ k ∈ F, w.digits k = z.digits k}, fun F _ ↦ ?_, ?_⟩
  · dsimp only
    rw [show {w : Odometer s | ∀ k ∈ F, w.digits k = z.digits k} =
        ⋂ k ∈ F, (fun w : Odometer s ↦ w.digits k) ⁻¹' {z.digits k} by ext w; simp]
    exact F.finite_toSet.isClopen_biInter fun k _ ↦
      (isClopen_discrete _).preimage (continuous_digit s k)
  · rw [(isInducing_digits s).nhds_eq_comap, Filter.hasBasis_iff]
    intro U
    constructor
    · intro hU
      obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
      rw [nhds_pi, Filter.mem_pi'] at hV
      obtain ⟨F, t, ht, hFt⟩ := hV
      exact ⟨F, trivial, fun w hw ↦ hVU (hFt fun k hk ↦ hw k hk ▸ mem_of_mem_nhds (ht k))⟩
    · rintro ⟨F, -, hFU⟩
      refine Filter.mem_of_superset ?_ hFU
      refine Filter.mem_comap.mpr
        ⟨(↑F : Set ℕ).pi fun k ↦ {z.digits k}, ?_, fun _ hw k hk ↦ hw k hk⟩
      exact (isOpen_set_pi F.finite_toSet fun _ _ ↦ isOpen_discrete _).mem_nhds fun _ _ ↦ rfl

/-- `Odometer s` is second-countable as a countable product of countable discrete spaces. -/
instance instSecondCountableTopology (s : ℕ → ℕ) : SecondCountableTopology (Odometer s) := by
  have : ∀ k : ℕ, SecondCountableTopology (ZMod (s k)) := fun k ↦ by
    cases s k with
    | zero =>
      have hc : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
      exact @DiscreteTopology.secondCountableTopology_of_countable _ _ inferInstance hc
    | succ n => exact DiscreteTopology.secondCountableTopology_of_countable
  exact (isInducing_digits s).secondCountableTopology

end CarrierAndTopology

end Odometer

/-- An odometer space with strictly positive base sequence is compact. -/
theorem compactSpace_odometer_of_pos {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    CompactSpace (Odometer s) := by
  have : ∀ k, NeZero (s k) := fun k ↦ ⟨(hs k).ne'⟩
  infer_instance

namespace Odometer

section BaseSeqAndPartialProd

/-- Constant base sequence $k \mapsto n$. -/
@[expose]
def constBaseSeq (n : ℕ) : ℕ → ℕ := fun _ ↦ n

@[simp, grind =]
theorem constBaseSeq_apply (n k : ℕ) : constBaseSeq n k = n := rfl

/-- Base sequence $(m, n, n, \dots)$ with initial entry `m` followed by constant `n`. -/
@[expose]
def consBaseSeq (m n : ℕ) : ℕ → ℕ
  | 0 => m
  | _ + 1 => n

@[simp, grind =]
theorem consBaseSeq_zero (m n : ℕ) : consBaseSeq m n 0 = m := rfl

@[simp, grind =]
theorem consBaseSeq_succ (m n k : ℕ) : consBaseSeq m n (k + 1) = n := rfl

/-- When the initial base equals the tail base, `consBaseSeq n n` agrees with `constBaseSeq n`. -/
theorem consBaseSeq_self (n : ℕ) : consBaseSeq n n = constBaseSeq n := by
  ext (_ | k) <;> rfl

/-- A sequence `s : ℕ → ℕ` is an odometer base sequence if every entry satisfies `2 ≤ s k`. -/
@[expose]
def IsBaseSeq (s : ℕ → ℕ) : Prop := ∀ k : ℕ, 2 ≤ s k

/-- Definitional unfolding of `Odometer.IsBaseSeq`. -/
theorem isBaseSeq_def (s : ℕ → ℕ) : IsBaseSeq s = ∀ k : ℕ, 2 ≤ s k := rfl

theorem isBaseSeq_iff {s : ℕ → ℕ} : IsBaseSeq s ↔ ∀ k : ℕ, 2 ≤ s k := Iff.rfl

/-- Lower bound `2 ≤ s k` from `Odometer.IsBaseSeq`. -/
theorem IsBaseSeq.two_le {s : ℕ → ℕ} (hs : IsBaseSeq s) (k : ℕ) : 2 ≤ s k := hs k

/-- Strict lower bound `1 < s k` from `Odometer.IsBaseSeq`. -/
theorem IsBaseSeq.one_lt {s : ℕ → ℕ} (hs : IsBaseSeq s) (k : ℕ) : 1 < s k := hs k

/-- Positivity `0 < s k` from `Odometer.IsBaseSeq`. -/
theorem IsBaseSeq.pos {s : ℕ → ℕ} (hs : IsBaseSeq s) (k : ℕ) : 0 < s k := by
  have := hs k
  omega

/-- Nonzero condition `s k ≠ 0` from `Odometer.IsBaseSeq`. -/
theorem IsBaseSeq.ne_zero {s : ℕ → ℕ} (hs : IsBaseSeq s) (k : ℕ) : s k ≠ 0 :=
  (hs.pos k).ne'

/-- `NeZero (s k)` witness from `Odometer.IsBaseSeq`. -/
theorem IsBaseSeq.neZero {s : ℕ → ℕ} (hs : IsBaseSeq s) (k : ℕ) : NeZero (s k) :=
  ⟨hs.ne_zero k⟩

/-- Pointwise `NeZero` family from `Odometer.IsBaseSeq`. -/
theorem IsBaseSeq.pi_neZero {s : ℕ → ℕ} (hs : IsBaseSeq s) : ∀ k : ℕ, NeZero (s k) :=
  fun k ↦ hs.neZero k

/-- Characterization of when `constBaseSeq n` is an odometer base sequence. -/
theorem isBaseSeq_constBaseSeq_iff {n : ℕ} : IsBaseSeq (constBaseSeq n) ↔ 2 ≤ n :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Characterization of when `consBaseSeq m n` is an odometer base sequence. -/
theorem isBaseSeq_consBaseSeq_iff {m n : ℕ} : IsBaseSeq (consBaseSeq m n) ↔ 2 ≤ m ∧ 2 ≤ n :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hm, hn⟩ k ↦ by cases k <;> simp [hm, hn]⟩

/-- Positive witness for `Odometer.IsBaseSeq` given by the dyadic base sequence `constBaseSeq 2`. -/
theorem exists_isBaseSeq : ∃ s : ℕ → ℕ, IsBaseSeq s :=
  ⟨constBaseSeq 2, isBaseSeq_constBaseSeq_iff.mpr le_rfl⟩

/-- Negative witness for `Odometer.IsBaseSeq` given by the degenerate sequence `constBaseSeq 1`. -/
theorem exists_not_isBaseSeq : ∃ s : ℕ → ℕ, ¬ IsBaseSeq s :=
  ⟨constBaseSeq 1, fun h ↦ by have := h 0; simp at this⟩

/-- Partial product $s_0 s_1 \cdots s_{k-1}$ of the first `k` bases of `s`. -/
@[expose]
def partialProd (s : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, s i

/-- Definitional unfolding of `Odometer.partialProd`. -/
theorem partialProd_def (s : ℕ → ℕ) (k : ℕ) :
    partialProd s k = ∏ i ∈ Finset.range k, s i := rfl

@[simp, grind =]
theorem partialProd_zero (s : ℕ → ℕ) : partialProd s 0 = 1 := by
  simp [partialProd]

@[simp, grind =]
theorem partialProd_succ (s : ℕ → ℕ) (k : ℕ) :
    partialProd s (k + 1) = partialProd s k * s k :=
  Finset.prod_range_succ s k

/-- First partial product `partialProd s 1` equals `s 0`. -/
theorem partialProd_one (s : ℕ → ℕ) : partialProd s 1 = s 0 := by simp

/-- Every partial product of a strictly positive base sequence is strictly positive. -/
theorem partialProd_pos {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ) : 0 < partialProd s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialProd_succ]
    exact Nat.mul_pos ih (hs k)

/-- Nonzeroness of partial products for a strictly positive base sequence. -/
theorem partialProd_ne_zero {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ) : partialProd s k ≠ 0 :=
  (partialProd_pos hs k).ne'

/-- `NeZero` witness for `partialProd s k` from a strictly positive base sequence. -/
theorem partialProd_neZero {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ) : NeZero (partialProd s k) :=
  ⟨partialProd_ne_zero hs k⟩

/-- `NeZero` instance for `partialProd s k` from `[∀ k, NeZero (s k)]`. -/
@[expose]
instance instNeZeroPartialProd (s : ℕ → ℕ) [∀ k, NeZero (s k)] (k : ℕ) :
    NeZero (partialProd s k) :=
  partialProd_neZero (fun j ↦ Nat.pos_of_ne_zero (NeZero.ne (s j))) k

/-- For an odometer base sequence `s`, every positive partial product `partialProd s k` (`0 < k`) is
at least `2`. -/
theorem partialProd_ge_two_of_pos {s : ℕ → ℕ} (hs : IsBaseSeq s) {k : ℕ} (hk : 0 < k) :
    2 ≤ partialProd s k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [partialProd_succ]
  calc
    2 = 1 * 2 := (one_mul 2).symm
    _ ≤ partialProd s m * s m := Nat.mul_le_mul (partialProd_pos hs.pos m) (hs m)

/-- Each partial product divides the next one: `partialProd s k ∣ partialProd s (k + 1)`. -/
theorem partialProd_dvd_succ (s : ℕ → ℕ) (k : ℕ) : partialProd s k ∣ partialProd s (k + 1) :=
  ⟨s k, partialProd_succ s k⟩

/-- Monotonicity of partial products under divisibility:
`j ≤ k → partialProd s j ∣ partialProd s k`. -/
theorem partialProd_dvd_of_le (s : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    partialProd s j ∣ partialProd s k :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hjk)

/-- Each base `s i` with `i < k` divides `partialProd s k`. -/
theorem dvd_partialProd_of_lt (s : ℕ → ℕ) {i k : ℕ} (hik : i < k) :
    s i ∣ partialProd s k :=
  Finset.dvd_prod_of_mem s (Finset.mem_range.mpr hik)

/-- If `s 0` is even, then `2` divides every positive partial product `partialProd s (k + 1)`. -/
theorem two_dvd_partialProd_succ_of_even_zero {s : ℕ → ℕ} (hs : Even (s 0)) (k : ℕ) :
    2 ∣ partialProd s (k + 1) :=
  (even_iff_two_dvd.mp hs).trans (dvd_partialProd_of_lt s (Nat.succ_pos k))

/-- If `s 0` is even, then every positive partial product `partialProd s (k + 1)` is even. -/
theorem even_partialProd_succ_of_even_zero {s : ℕ → ℕ} (hs : Even (s 0)) (k : ℕ) :
    Even (partialProd s (k + 1)) :=
  even_iff_two_dvd.mpr (two_dvd_partialProd_succ_of_even_zero hs k)

/-- If every base `s j` is odd, then every partial product `partialProd s k` is odd. -/
theorem odd_partialProd_of_forall_odd {s : ℕ → ℕ} (hs : ∀ k, Odd (s k)) (k : ℕ) :
    Odd (partialProd s k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialProd_succ]
    exact ih.mul (hs k)

/-- Partial product of the constant base sequence `constBaseSeq n`. -/
theorem partialProd_constBaseSeq (n k : ℕ) : partialProd (constBaseSeq n) k = n ^ k := by
  simp [partialProd]

/-- Positive partial product of `consBaseSeq m n`. -/
theorem partialProd_consBaseSeq_succ (m n k : ℕ) :
    partialProd (consBaseSeq m n) (k + 1) = m * n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialProd_succ, ih, consBaseSeq_succ, pow_succ, mul_assoc]

/-- Positivity of partial products for `consBaseSeq m n` when `0 < m` and `0 < n`. -/
theorem partialProd_consBaseSeq_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    0 < partialProd (consBaseSeq m n) k :=
  partialProd_pos (fun j ↦ by cases j <;> simp [hm, hn]) k

/-- Phase-doubling map $r \mapsto 2r \pmod{2m}$ from `ZMod m` into `ZMod (2 * m)` for odd-base
glider time indexing. -/
@[expose]
def doublePhase (m : ℕ) (r : ZMod m) : ZMod (2 * m) := (2 * r.val : ℕ)

/-- Definitional unfolding of `Odometer.doublePhase`. -/
theorem doublePhase_def (m : ℕ) (r : ZMod m) :
    doublePhase m r = ((2 * r.val : ℕ) : ZMod (2 * m)) := rfl

@[simp, grind =]
theorem doublePhase_zero (m : ℕ) : doublePhase m 0 = 0 := by
  simp [doublePhase]

/-- Doubling a phase intertwines `+ 1` modulo `m` with `+ 2` modulo `2 * m` when `m ≠ 0`. -/
theorem doublePhase_add_one {m : ℕ} [NeZero m] (r : ZMod m) :
    doublePhase m (r + 1) = doublePhase m r + 2 := by
  rw [doublePhase_def, doublePhase_def]
  have hr : r.val < m := ZMod.val_lt r
  have hm1 : r.val + 1 ≤ m := hr
  rcases eq_or_lt_of_le hm1 with h_eq | h_lt
  · have hr1 : r + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val r, ← Nat.cast_one, ← Nat.cast_add, h_eq, ZMod.natCast_self]
    rw [hr1, ZMod.val_zero, mul_zero, Nat.cast_zero, eq_comm]
    calc
      ((2 * r.val : ℕ) : ZMod (2 * m)) + 2
        = ((2 * r.val + 2 : ℕ) : ZMod (2 * m)) := by rw [Nat.cast_add, Nat.cast_two]
      _ = ((2 * m : ℕ) : ZMod (2 * m)) := by
        have h2m : 2 * r.val + 2 = 2 * m := by omega
        rw [h2m]
      _ = 0 := ZMod.natCast_self (2 * m)
  · have h1m : 1 < m := lt_of_le_of_lt (Nat.le_add_left 1 r.val) h_lt
    have : Fact (1 < m) := ⟨h1m⟩
    have hval : (r + 1).val = r.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one m, Nat.mod_eq_of_lt h_lt]
    rw [hval, mul_add, mul_one, Nat.cast_add, Nat.cast_two]

/-- Doubling a phase intertwines `+ n` modulo `m` with `+ 2 * n` modulo `2 * m` when `m ≠ 0`. -/
theorem doublePhase_add_natCast {m : ℕ} [NeZero m] (r : ZMod m) (n : ℕ) :
    doublePhase m (r + n) = doublePhase m r + 2 * (n : ZMod (2 * m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      doublePhase m (r + ↑(n + 1))
        = doublePhase m ((r + ↑n) + 1) := by rw [Nat.cast_succ, add_assoc]
      _ = doublePhase m r + 2 * ↑n + 2 := by rw [doublePhase_add_one, ih]
      _ = doublePhase m r + 2 * ↑(n + 1) := by rw [Nat.cast_succ, mul_add, mul_one, add_assoc]

/-- For `m ≠ 0`, `Odometer.doublePhase m` is injective. -/
theorem doublePhase_injective {m : ℕ} [NeZero m] : Function.Injective (doublePhase m) := by
  intro r₁ r₂ h
  have hlt₁ : 2 * r₁.val < 2 * m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt r₁) Nat.two_pos
  have hlt₂ : 2 * r₂.val < 2 * m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt r₂) Nat.two_pos
  have hv := congrArg ZMod.val h
  rw [doublePhase_def, doublePhase_def, ZMod.val_natCast_of_lt hlt₁,
    ZMod.val_natCast_of_lt hlt₂] at hv
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left Nat.two_pos hv)

@[simp, grind =]
theorem doublePhase_eq_zero_iff {m : ℕ} [NeZero m] {r : ZMod m} :
    doublePhase m r = 0 ↔ r = 0 := by
  rw [← doublePhase_zero m]
  exact (doublePhase_injective (m := m)).eq_iff

end BaseSeqAndPartialProd

section CarryArithmetic

/-- Pointwise zero element of `Odometer s`. -/
instance instZero (s : ℕ → ℕ) : Zero (Odometer s) := ⟨⟨fun _ ↦ 0⟩⟩

@[simp, grind =]
theorem zero_digits (s : ℕ → ℕ) (k : ℕ) : (0 : Odometer s).digits k = 0 := rfl

/-- The canonical generator $(1, 0, 0, \dots)$ of `Odometer s`. -/
@[expose]
protected def one (s : ℕ → ℕ) : Odometer s := ⟨fun k ↦ if k = 0 then 1 else 0⟩

/-- Canonical `One` instance on `Odometer s` given by `Odometer.one s`. -/
instance instOne (s : ℕ → ℕ) : One (Odometer s) := ⟨Odometer.one s⟩

/-- Definitional identification of `(1 : Odometer s)` with `Odometer.one s`. -/
theorem one_def (s : ℕ → ℕ) : (1 : Odometer s) = Odometer.one s := rfl

@[simp, grind =]
theorem one_zero_digits (s : ℕ → ℕ) : (Odometer.one s).digits 0 = 1 := rfl

@[simp, grind =]
theorem one_succ_digits (s : ℕ → ℕ) (k : ℕ) : (Odometer.one s).digits (k + 1) = 0 := rfl

/-- For every odometer base sequence `s`, `Odometer.one s` is nonzero. -/
theorem one_ne_zero {s : ℕ → ℕ} (hs : IsBaseSeq s) : Odometer.one s ≠ 0 := by
  intro h
  have h0 : (1 : ZMod (s 0)) = 0 := congrArg (fun z : Odometer s ↦ z.digits 0) h
  rw [ZMod.one_eq_zero_iff] at h0
  have := hs 0
  omega

/-- Carry bit at coordinate `k` when adding `z, w : Odometer s`. -/
@[expose]
def carry (s : ℕ → ℕ) (z w : Odometer s) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if s k ≤ (z.digits k).val + (w.digits k).val + carry s z w k then 1 else 0

@[simp, grind =]
theorem carry_zero (s : ℕ → ℕ) (z w : Odometer s) : carry s z w 0 = 0 := rfl

/-- Recursive carry step at `k + 1`. -/
theorem carry_succ (s : ℕ → ℕ) (z w : Odometer s) (k : ℕ) :
    carry s z w (k + 1) =
      if s k ≤ (z.digits k).val + (w.digits k).val + carry s z w k then 1 else 0 := rfl

/-- Every carry bit is strictly less than `2` (so equals `0` or `1`). -/
theorem carry_lt_two (s : ℕ → ℕ) (z w : Odometer s) (k : ℕ) : carry s z w k < 2 := by
  cases k with
  | zero => simp
  | succ k => rw [carry_succ]; split_ifs <;> omega

/-- Symmetry of the carry sequence in the two summands `z` and `w`. -/
theorem carry_comm (s : ℕ → ℕ) (z w : Odometer s) (k : ℕ) : carry s z w k = carry s w z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [carry_succ, carry_succ, ih, Nat.add_comm (z.digits k).val]

/-- Euclidean division decomposition of `(z.digits k).val + (w.digits k).val + carry s z w k`
modulo `s k` when all bases `s j` are positive. -/
theorem val_add_carry_eq {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (z w : Odometer s) (k : ℕ) :
    (z.digits k).val + (w.digits k).val + carry s z w k =
      ((z.digits k).val + (w.digits k).val + carry s z w k) % s k +
        s k * carry s z w (k + 1) := by
  have hnz : NeZero (s k) := ⟨(hs k).ne'⟩
  have hz : (z.digits k).val < s k := ZMod.val_lt _
  have hw : (w.digits k).val < s k := ZMod.val_lt _
  have hc : carry s z w k ≤ 1 := Nat.lt_succ_iff.mp (carry_lt_two s z w k)
  set N := (z.digits k).val + (w.digits k).val + carry s z w k
  rw [carry_succ]
  split_ifs with h
  · have hmod : N % s k = N - s k := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, mul_one]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), mul_zero, add_zero]

/-- For positive bases, `carry s z w (k + 1)` equals the quotient of
`(z.digits k).val + (w.digits k).val + carry s z w k` by `s k`. -/
theorem carry_succ_eq_div {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (z w : Odometer s) (k : ℕ) :
    carry s z w (k + 1) = ((z.digits k).val + (w.digits k).val + carry s z w k) / s k := by
  have hnz : NeZero (s k) := ⟨(hs k).ne'⟩
  have hz : (z.digits k).val < s k := ZMod.val_lt _
  have hw : (w.digits k).val < s k := ZMod.val_lt _
  have hc : carry s z w k ≤ 1 := Nat.lt_succ_iff.mp (carry_lt_two s z w k)
  set N := (z.digits k).val + (w.digits k).val + carry s z w k
  rw [carry_succ]
  split_ifs with h
  · rw [Nat.div_eq_sub_div (hs k) h, Nat.div_eq_of_lt (by omega)]
  · rw [Nat.div_eq_of_lt (by omega)]

/-- Addition with carrying on `Odometer s`. -/
@[expose]
def carryAdd (s : ℕ → ℕ) (z w : Odometer s) : Odometer s :=
  ⟨fun k ↦ (((z.digits k).val + (w.digits k).val + carry s z w k : ℕ) : ZMod (s k))⟩

/-- Carry-addition `Add` instance on `Odometer s`. -/
instance instAdd (s : ℕ → ℕ) : Add (Odometer s) := ⟨Odometer.carryAdd s⟩

/-- Definitional expansion of `+` on `Odometer s` as `Odometer.carryAdd`. -/
theorem add_def (s : ℕ → ℕ) (z w : Odometer s) : z + w = carryAdd s z w := rfl

@[simp, grind =]
theorem add_digits (s : ℕ → ℕ) (z w : Odometer s) (k : ℕ) :
    (z + w).digits k = (((z.digits k).val + (w.digits k).val + carry s z w k : ℕ) : ZMod (s k)) :=
  rfl

/-- Digit-value identity for carry addition: when all bases are positive,
`((z + w).digits k).val + s k * carry s z w (k + 1)` equals
`(z.digits k).val + (w.digits k).val + carry s z w k`. -/
theorem val_add_digits_add_mul_carry {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (z w : Odometer s) (k : ℕ) :
    ((z + w).digits k).val + s k * carry s z w (k + 1) =
      (z.digits k).val + (w.digits k).val + carry s z w k := by
  rw [add_digits, ZMod.val_natCast, ← val_add_carry_eq hs]

/-- Carry addition on `Odometer s` is commutative. -/
theorem add_comm (s : ℕ → ℕ) (z w : Odometer s) : z + w = w + z := by
  ext k
  simp [carry_comm s z w k, Nat.add_comm]

/-- When all bases are positive, adding `0` on the left produces zero carries. -/
theorem carry_zero_left {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (w : Odometer s) (k : ℕ) :
    carry s 0 w k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnz : NeZero (s k) := ⟨(hs k).ne'⟩
    have hw : (w.digits k).val < s k := ZMod.val_lt _
    rw [carry_succ, ih, zero_digits, ZMod.val_zero]
    exact ite_eq_right (by omega)

/-- Left identity `0 + w = w` for carry addition under positive bases. -/
theorem zero_add {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (w : Odometer s) : 0 + w = w := by
  ext k
  have hnz : NeZero (s k) := ⟨(hs k).ne'⟩
  rw [add_digits, zero_digits, ZMod.val_zero, carry_zero_left hs w k, Nat.zero_add, Nat.add_zero,
    ZMod.natCast_zmod_val]

/-- Right identity `z + 0 = z` for carry addition under positive bases. -/
theorem add_zero {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (z : Odometer s) : z + 0 = z :=
  (add_comm s z 0).trans (zero_add hs z)

/-- The intrinsic $+1$ map on `Odometer s`, incrementing the least coordinate `k` not preceded by
saturated digits `z.digits i + 1 = 0` and wrapping preceding coordinates to `0`. -/
@[expose]
def addOne (s : ℕ → ℕ) (z : Odometer s) : Odometer s :=
  ⟨fun k ↦ if ∀ i < k, z.digits i + 1 = 0 then z.digits k + 1 else z.digits k⟩

/-- Definitional unfolding of `Odometer.addOne`. -/
theorem addOne_def (s : ℕ → ℕ) (z : Odometer s) :
    addOne s z =
      ⟨fun k ↦ if ∀ i < k, z.digits i + 1 = 0 then z.digits k + 1 else z.digits k⟩ := rfl

@[simp, grind =]
theorem addOne_digits (s : ℕ → ℕ) (z : Odometer s) (k : ℕ) :
    (addOne s z).digits k =
      if ∀ i < k, z.digits i + 1 = 0 then z.digits k + 1 else z.digits k := rfl

private lemma digit_add_one_eq_zero_iff {m : ℕ} [NeZero m] (a : ZMod m) :
    a + 1 = 0 ↔ a.val + 1 = m := by
  have ha : a.val < m := ZMod.val_lt a
  have hcast : a + 1 = ((a.val + 1 : ℕ) : ZMod m) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hd
    exact Nat.le_antisymm (Nat.succ_le_of_lt ha) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  · intro heq
    rw [heq]

private lemma carry_add_one_eq {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s) (k : ℕ) :
    carry s z (Odometer.one s) k =
      if (∀ i < k, z.digits i + 1 = 0) ∧ 0 < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnz : NeZero (s k) := hs.neZero k
    have hz : (z.digits k).val < s k := ZMod.val_lt _
    cases k with
    | zero =>
      have : Fact (1 < s 0) := ⟨hs.one_lt 0⟩
      rw [carry_succ, carry_zero, one_zero_digits, ZMod.val_one (s 0), Nat.add_zero]
      have hiff : s 0 ≤ (z.digits 0).val + 1 ↔ ∀ i < 1, z.digits i + 1 = 0 := by
        rw [show s 0 ≤ (z.digits 0).val + 1 ↔ (z.digits 0).val + 1 = s 0 by omega,
          ← digit_add_one_eq_zero_iff]
        refine ⟨fun h i hi ↦ ?_, fun h ↦ h 0 Nat.zero_lt_one⟩
        obtain rfl : i = 0 := by omega
        exact h
      by_cases h1 : s 0 ≤ (z.digits 0).val + 1
      · rw [ite_eq_left h1, ite_eq_left ⟨hiff.mp h1, Nat.zero_lt_one⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h.1))]
    | succ k =>
      rw [carry_succ, ih, one_succ_digits, ZMod.val_zero]
      simp only [Nat.add_zero]
      have hsucc_pos : 0 < k + 1 := Nat.succ_pos k
      by_cases hall : ∀ i < k + 1, z.digits i + 1 = 0
      · have hcarry :
            (if (∀ i < k + 1, z.digits i + 1 = 0) ∧ 0 < k + 1 then 1 else 0) = 1 :=
          ite_eq_left ⟨hall, hsucc_pos⟩
        rw [hcarry]
        have hiff : s (k + 1) ≤ (z.digits (k + 1)).val + 1 ↔
            ∀ i < k + 2, z.digits i + 1 = 0 := by
          rw [show s (k + 1) ≤ (z.digits (k + 1)).val + 1 ↔
              (z.digits (k + 1)).val + 1 = s (k + 1) by omega,
            ← digit_add_one_eq_zero_iff]
          refine ⟨fun heq i hi ↦ ?_, fun h ↦ h (k + 1) (Nat.lt_succ_self _)⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
          · exact hall i hilt
          · exact heq
        by_cases h1 : s (k + 1) ≤ (z.digits (k + 1)).val + 1
        · rw [ite_eq_left h1, ite_eq_left ⟨hiff.mp h1, Nat.succ_pos _⟩]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h.1))]
      · have hcarry :
            (if (∀ i < k + 1, z.digits i + 1 = 0) ∧ 0 < k + 1 then 1 else 0) = 0 :=
          ite_eq_right (fun h ↦ hall h.1)
        rw [hcarry]
        simp only [Nat.add_zero]
        have hnot1 : ¬ s (k + 1) ≤ (z.digits (k + 1)).val := Nat.not_le_of_lt hz
        have hnot2 : ¬ ((∀ i < k + 2, z.digits i + 1 = 0) ∧ 0 < k + 2) := fun h ↦
          hall fun i hi ↦ h.1 i (Nat.lt_succ_of_lt hi)
        rw [ite_eq_right hnot1, ite_eq_right hnot2]

/-- For every odometer base sequence `s`, the intrinsic $+1$ map agrees with carry addition by
`Odometer.one s`. -/
theorem addOne_eq_add_one {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s) :
    addOne s z = z + Odometer.one s := by
  ext k
  have hnz : NeZero (s k) := hs.neZero k
  cases k with
  | zero =>
    have : Fact (1 < s 0) := ⟨hs.one_lt 0⟩
    rw [addOne_digits, add_digits, carry_zero, one_zero_digits, ZMod.val_one (s 0), Nat.add_zero,
      Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ite_eq_left (fun _ h ↦ by omega)]
  | succ k =>
    rw [addOne_digits, add_digits, carry_add_one_eq hs z (k + 1), one_succ_digits, ZMod.val_zero]
    by_cases h : ∀ i < k + 1, z.digits i + 1 = 0
    · rw [ite_eq_left h, ite_eq_left ⟨h, Nat.succ_pos k⟩]
      simp only [Nat.add_zero]
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h hc.1)]
      simp only [Nat.add_zero, ZMod.natCast_zmod_val]

/-- The $+1$ map `Odometer.addOne s` is continuous on `Odometer s`. -/
@[fun_prop]
theorem continuous_addOne (s : ℕ → ℕ) : Continuous (addOne s) := by
  refine continuous_iff.mpr fun k ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
  rw [ContinuousAt, nhds_discrete (α := ZMod (s k)), Filter.tendsto_def]
  intro S hS
  let U : Set (Odometer s) :=
    ⋂ i ∈ Finset.range (k + 1), (fun w : Odometer s ↦ w.digits i) ⁻¹' {z.digits i}
  have hUopen : IsOpen U := isOpen_biInter_finset fun i _ ↦
    (isOpen_discrete _).preimage (continuous_digit s i)
  have hzU : z ∈ U := by
    simp [U]
  refine Filter.mem_of_superset (hUopen.mem_nhds hzU) fun w hw ↦ ?_
  have hw' : ∀ i ≤ k, w.digits i = z.digits i := fun i hi ↦ by
    have hmem := mem_iInter₂.mp hw i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    simpa using hmem
  have heq : (addOne s w).digits k = (addOne s z).digits k := by
    rw [addOne_digits, addOne_digits, hw' k le_rfl]
    have hiff : (∀ i < k, w.digits i + 1 = 0) ↔ ∀ i < k, z.digits i + 1 = 0 :=
      forall₂_congr fun i hi ↦ by rw [hw' i (Nat.le_of_lt hi)]
    by_cases h1 : ∀ i < k, w.digits i + 1 = 0
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hiff.mpr h2))]
  rw [Set.mem_preimage, heq]
  exact Filter.mem_pure.mp hS

/-- For every odometer base sequence `s`, `Odometer.addOne s` has no fixed points. -/
theorem addOne_ne_self {s : ℕ → ℕ} (hs : IsBaseSeq s) (z : Odometer s) : addOne s z ≠ z := by
  intro h
  have h0 : z.digits 0 + 1 = z.digits 0 + 0 := by
    have hz : (addOne s z).digits 0 = z.digits 0 := congrArg (fun w : Odometer s ↦ w.digits 0) h
    simpa using hz
  have h1 : (1 : ZMod (s 0)) = 0 := add_left_cancel h0
  rw [ZMod.one_eq_zero_iff] at h1
  have := hs 0
  omega

end CarryArithmetic

end Odometer

section InverseLimit

/-- Compatibility predicate for sequences in $\prod_{k \in \mathbb{N}} \mathbb{Z}/(s_0\cdots
s_{k-1})\mathbb{Z}$ under the canonical projection homomorphisms `ZMod.castHom`. -/
@[expose]
def IsInvLimCompatible (s : ℕ → ℕ)
    (y : ∀ k : ℕ, ZMod (Odometer.partialProd s k)) : Prop :=
  ∀ k : ℕ,
    ZMod.castHom (Odometer.partialProd_dvd_succ s k)
      (ZMod (Odometer.partialProd s k)) (y (k + 1)) = y k

/-- Definitional unfolding of `PaperLib.Dynamics.IsInvLimCompatible`. -/
theorem isInvLimCompatible_def (s : ℕ → ℕ)
    (y : ∀ k : ℕ, ZMod (Odometer.partialProd s k)) :
    IsInvLimCompatible s y =
      ∀ k : ℕ, ZMod.castHom (Odometer.partialProd_dvd_succ s k)
        (ZMod (Odometer.partialProd s k)) (y (k + 1)) = y k := rfl

theorem isInvLimCompatible_iff {s : ℕ → ℕ}
    {y : ∀ k : ℕ, ZMod (Odometer.partialProd s k)} :
    IsInvLimCompatible s y ↔
      ∀ k : ℕ, ZMod.castHom (Odometer.partialProd_dvd_succ s k)
        (ZMod (Odometer.partialProd s k)) (y (k + 1)) = y k := Iff.rfl

/-- Compatible inverse-limit sequences commute with `ZMod.castHom` across all levels `j ≤ k`. -/
theorem IsInvLimCompatible.castHom_of_le {s : ℕ → ℕ}
    {y : ∀ k : ℕ, ZMod (Odometer.partialProd s k)} (hy : IsInvLimCompatible s y)
    {j k : ℕ} (hjk : j ≤ k) :
    ZMod.castHom (Odometer.partialProd_dvd_of_le s hjk)
      (ZMod (Odometer.partialProd s j)) (y k) = y j := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    simp
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hjk with hle | rfl
    · have hcomp := congrArg (fun f ↦ f (y (k + 1)))
        (ZMod.castHom_comp (Odometer.partialProd_dvd_of_le s hle)
          (Odometer.partialProd_dvd_succ s k))
      rw [RingHom.comp_apply, hy k, ih hle] at hcomp
      exact hcomp.symm
    · simp

/-- Positive witness for `PaperLib.Dynamics.IsInvLimCompatible` given by the constant `1`
sequence. -/
theorem exists_isInvLimCompatible (s : ℕ → ℕ) :
    ∃ y : ∀ k : ℕ, ZMod (Odometer.partialProd s k), IsInvLimCompatible s y :=
  ⟨fun _ ↦ 1, fun _ ↦ map_one _⟩

/-- Negative witness for `PaperLib.Dynamics.IsInvLimCompatible` over any odometer base sequence
`s`. -/
theorem exists_not_isInvLimCompatible {s : ℕ → ℕ} (hs : Odometer.IsBaseSeq s) :
    ∃ y : ∀ k : ℕ, ZMod (Odometer.partialProd s k), ¬ IsInvLimCompatible s y := by
  refine ⟨fun k ↦ if k = 1 then 1 else 0, fun h ↦ ?_⟩
  have h1 := h 1
  simp only [Nat.reduceEqDiff, ↓reduceIte, map_zero] at h1
  rw [eq_comm, ZMod.one_eq_zero_iff] at h1
  have hge := Odometer.partialProd_ge_two_of_pos hs Nat.one_pos
  omega

/-- The inverse-limit odometer $\widetilde{\mathbb{Z}}(s)$ realized as an additive subgroup of
$\prod_{k \in \mathbb{N}} \mathbb{Z}/(s_0 \cdots s_{k-1})\mathbb{Z}$. -/
@[expose]
def invLimOdometerSubgroup (s : ℕ → ℕ) :
    AddSubgroup (∀ k : ℕ, ZMod (Odometer.partialProd s k)) where
  carrier := {y | IsInvLimCompatible s y}
  zero_mem' k := by simp
  add_mem' {x y} hx hy k := by simp [map_add, hx k, hy k]
  neg_mem' {x} hx k := by simp [map_neg, hx k]

/-- Definitional carrier of `PaperLib.Dynamics.invLimOdometerSubgroup`. -/
theorem invLimOdometerSubgroup_def (s : ℕ → ℕ) :
    (invLimOdometerSubgroup s : Set (∀ k : ℕ, ZMod (Odometer.partialProd s k))) =
      {y | IsInvLimCompatible s y} := rfl

@[simp, grind =]
theorem mem_invLimOdometerSubgroup_iff {s : ℕ → ℕ}
    {y : ∀ k : ℕ, ZMod (Odometer.partialProd s k)} :
    y ∈ invLimOdometerSubgroup s ↔ IsInvLimCompatible s y := Iff.rfl

/-- `PaperLib.Dynamics.invLimOdometerSubgroup s` is closed in the product space
`∀ k : ℕ, ZMod (Odometer.partialProd s k)`. -/
theorem isClosed_invLimOdometerSubgroup (s : ℕ → ℕ) :
    IsClosed
      (invLimOdometerSubgroup s : Set (∀ k : ℕ, ZMod (Odometer.partialProd s k))) := by
  have hset : (invLimOdometerSubgroup s : Set (∀ k : ℕ, ZMod (Odometer.partialProd s k))) =
      ⋂ k : ℕ, {y | ZMod.castHom (Odometer.partialProd_dvd_succ s k)
        (ZMod (Odometer.partialProd s k)) (y (k + 1)) = y k} := by
    ext y
    simp [isInvLimCompatible_iff]
  rw [hset]
  refine isClosed_iInter fun k ↦ isClosed_eq ?_ (continuous_apply k)
  exact continuous_of_discreteTopology.comp (continuous_apply (k + 1))

/-- The inverse-limit odometer $\widetilde{\mathbb{Z}}(s)$ as a topological additive subgroup. -/
abbrev InvLimOdometer (s : ℕ → ℕ) : Type := ↥(invLimOdometerSubgroup s)

/-- Compactness of `InvLimOdometer s` when all base entries are nonzero. -/
instance instCompactSpaceInvLimOdometer (s : ℕ → ℕ) [∀ k, NeZero (s k)] :
    CompactSpace (InvLimOdometer s) :=
  isCompact_iff_compactSpace.mp (isClosed_invLimOdometerSubgroup s).isCompact

/-- The inverse-limit odometer with strictly positive base sequence is compact. -/
theorem compactSpace_invLimOdometer_of_pos {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    CompactSpace (InvLimOdometer s) := by
  have : ∀ k, NeZero (s k) := fun k ↦ ⟨(hs k).ne'⟩
  infer_instance

namespace InvLimOdometer

/-- Canonical generator $\tilde{1} = (1, 1, \dots)$ of `InvLimOdometer s`. -/
@[expose]
def one (s : ℕ → ℕ) : InvLimOdometer s :=
  ⟨fun _ ↦ 1, fun _ ↦ map_one _⟩

@[simp, grind =]
theorem coe_one_apply (s : ℕ → ℕ) (k : ℕ) :
    (one s : ∀ j, ZMod (Odometer.partialProd s j)) k = 1 := rfl

/-- For every odometer base sequence `s`, the generator $\tilde{1}$ is nonzero in
`InvLimOdometer s`. -/
theorem one_ne_zero {s : ℕ → ℕ} (hs : Odometer.IsBaseSeq s) : one s ≠ 0 := by
  intro h
  have h1 : (1 : ZMod (Odometer.partialProd s 1)) = 0 := by
    simpa using congrArg (fun z : InvLimOdometer s ↦ z.val 1) h
  rw [ZMod.one_eq_zero_iff] at h1
  have hge := Odometer.partialProd_ge_two_of_pos hs Nat.one_pos
  omega

/-- The $+\tilde{1}$ translation map $z \mapsto z + \tilde{1}$ on `InvLimOdometer s`. -/
@[expose]
def addOne (s : ℕ → ℕ) (z : InvLimOdometer s) : InvLimOdometer s := z + one s

/-- Definitional unfolding of `InvLimOdometer.addOne`. -/
theorem addOne_def (s : ℕ → ℕ) (z : InvLimOdometer s) : addOne s z = z + one s := rfl

@[simp, grind =]
theorem coe_addOne_apply (s : ℕ → ℕ) (z : InvLimOdometer s) (k : ℕ) :
    (addOne s z : ∀ j, ZMod (Odometer.partialProd s j)) k =
      (z : ∀ j, ZMod (Odometer.partialProd s j)) k + 1 := rfl

/-- The $+\tilde{1}$ map `InvLimOdometer.addOne s` is continuous. -/
@[fun_prop]
theorem continuous_addOne (s : ℕ → ℕ) : Continuous (addOne s) :=
  continuous_id.add continuous_const

/-- Iterating `InvLimOdometer.addOne s` `n` times translates by `n • InvLimOdometer.one s`. -/
theorem iterate_apply (s : ℕ → ℕ) (n : ℕ) (z : InvLimOdometer s) :
    (addOne s)^[n] z = z + n • one s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, addOne_def, add_assoc, ← succ_nsmul]

@[simp, grind =]
theorem coe_iterate_apply (s : ℕ → ℕ) (n : ℕ) (z : InvLimOdometer s) (k : ℕ) :
    ((addOne s)^[n] z : ∀ j, ZMod (Odometer.partialProd s j)) k =
      (z : ∀ j, ZMod (Odometer.partialProd s j)) k + (n : ZMod (Odometer.partialProd s k)) := by
  rw [iterate_apply]
  simp [AddSubgroup.coe_add]

/-- Coordinate evaluation of the `n`-th iterate of `InvLimOdometer.addOne s` starting at `0`. -/
theorem coe_iterate_zero_apply (s : ℕ → ℕ) (n k : ℕ) :
    ((addOne s)^[n] 0 : ∀ j, ZMod (Odometer.partialProd s j)) k = n := by
  simp

end InvLimOdometer

end InverseLimit

end PaperLib.Dynamics

