module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Non-Autonomous Conformal Iterated Function Systems, Symbolic Coding, and Area Packing

This module develops the foundational theory of non-autonomous conformal iterated function systems
(non-autonomous CIFSs) on bounded convex nonempty open domains `Ω ⊆ ℂ` over time-varying finite
alphabets `I : ℕ → Finset ι` and holomorphic branch families `Φ : ℕ → ι → ℂ → ℂ`:

1. **Admissible words, prefix compositions, and thermodynamic carriers** (`Dynamics.nonautoWords`,
   `Dynamics.nonautoComp`, `Dynamics.nonautoLimitSet`, `Dynamics.nonautoSupDerivNorm`,
   `Dynamics.nonautoPartitionSum`, `Dynamics.nonautoLowerPressure`, `Dynamics.nonautoBowenDim`):
   finite Cartesian product word sets, recursive prefix compositions, exact concatenation
   identities along `Fin.append` and `Fin.snoc`, and guarded `EReal` lower topological pressure.
2. **Subexponential alphabet growth and boundary extension criteria**
   (`Dynamics.HasSubexponentialGrowth`, `Dynamics.closure_image_subset_of_continuousOn_closure`,
   `Dynamics.exists_continuousOn_closure_mapsTo_of_closure_image_subset`): equivalence between
   `log #(I n) / (n + 1) → 0` and `log #(I n) / n → 0`, linear-step criterion
   `(I (n + 1)).card ≤ (I n).card + d`, exponential upper envelope `|I n| ≤ C * exp (ε * n)`, and
   equivalence between compact-closure contraction `closure (f '' Ω) ⊆ Ω` and continuous boundary
   extension into `Ω`.
3. **Non-autonomous CIFS regularity, distortion, and conformal area packing**
   (`Dynamics.IsNonautonomousCIFS`): nonvanishing derivatives, pairwise disjoint cylinder images,
   quasi-multiplicativity of supremum derivative norms, cylinder diameter bounds, and the planar
   Lebesgue area packing inequality `nonautoPartitionSum Ω I Φ 2 n ≤ K ^ 2`.
4. **Limit set and symbolic coding bijection** (`Dynamics.nonautoCodingMap`,
   `Dynamics.IsNonautonomousCIFS.bijOn_nonautoCodingMap`,
   `Dynamics.IsNonautonomousCIFS.nonautoCodingHomeomorph`): compactness of the limit set and
   bijectivity, Lipschitz cylinder oscillation, continuity, and homeomorphism of the coding map.

## Main declarations

- `Dynamics.nonautoWords`, `Dynamics.nonautoComp`, `Dynamics.nonautoLimitSet`,
  `Dynamics.nonautoSupDerivNorm`, `Dynamics.nonautoPartitionSum`, `Dynamics.nonautoLowerPressure`,
  `Dynamics.nonautoBowenDim`, `Dynamics.HasSubexponentialGrowth`, `Dynamics.IsNonautonomousCIFS`,
  `Dynamics.nonautoCodingMap`.
- `Dynamics.nonautoComp_append`, `Dynamics.nonautoComp_add`, `Dynamics.nonautoComp_snoc`,
  `Dynamics.le_nonautoLowerPressure_of_eventually_le`,
  `Dynamics.nonautoLowerPressure_eq_coe_liminf`.
- `Dynamics.hasSubexponentialGrowth_iff_tendsto_div_nat`,
  `Dynamics.hasSubexponentialGrowth_of_card_succ_le_add`,
  `Dynamics.hasSubexponentialGrowth_of_card_succ_le`, `Dynamics.hasSubexponentialGrowth_const`,
  `Dynamics.HasSubexponentialGrowth.exists_card_le_mul_exp`,
  `Dynamics.closure_image_subset_of_continuousOn_closure`,
  `Dynamics.exists_continuousOn_closure_mapsTo_of_closure_image_subset`.
- `Dynamics.IsNonautonomousCIFS.pairwiseDisjoint_image_nonautoComp`,
  `Dynamics.IsNonautonomousCIFS.nonautoSupDerivNorm_pos`,
  `Dynamics.IsNonautonomousCIFS.nonautoSupDerivNorm_append_le`,
  `Dynamics.IsNonautonomousCIFS.le_mul_nonautoSupDerivNorm_append`,
  `Dynamics.IsNonautonomousCIFS.diam_image_nonautoComp_le`,
  `Dynamics.IsNonautonomousCIFS.nonautoPartitionSum_two_le`.
- `Dynamics.IsNonautonomousCIFS.isCompact_nonautoLimitSet`,
  `Dynamics.IsNonautonomousCIFS.bijOn_nonautoCodingMap`,
  `Dynamics.IsNonautonomousCIFS.nonautoCodingHomeomorph`.

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Admissible Words, Prefix Compositions, and Core Carriers -/

section Carriers

variable {ι : Type*}

/-- Finite Cartesian product `∏_{k < n} I k` of admissible length-`n` words for a sequence of
finite alphabets `I : ℕ → Finset ι`. -/
def nonautoWords (I : ℕ → Finset ι) (n : ℕ) : Finset (Fin n → ι) :=
  Fintype.piFinset fun k : Fin n ↦ I k

/-- Definitional unfolding of `Dynamics.nonautoWords`. -/
theorem nonautoWords_def (I : ℕ → Finset ι) (n : ℕ) :
    nonautoWords I n = Fintype.piFinset fun k : Fin n ↦ I k :=
  rfl

@[simp, grind =]
theorem mem_nonautoWords {I : ℕ → Finset ι} {n : ℕ} {w : Fin n → ι} :
    w ∈ nonautoWords I n ↔ ∀ k : Fin n, w k ∈ I k := by
  simp [nonautoWords_def]

@[simp]
theorem card_nonautoWords (I : ℕ → Finset ι) (n : ℕ) :
    (nonautoWords I n).card = ∏ k : Fin n, (I k).card := by
  simp [nonautoWords_def]

/-- When each `I k` (`k < n`) is nonempty, `nonautoWords I n` is nonempty. -/
theorem nonautoWords_nonempty {I : ℕ → Finset ι} {n : ℕ}
    (hne : ∀ k : Fin n, (I k).Nonempty) : (nonautoWords I n).Nonempty :=
  ⟨fun k ↦ (hne k).choose, mem_nonautoWords.mpr fun k ↦ (hne k).choose_spec⟩

theorem append_mem_nonautoWords {I : ℕ → Finset ι} {m n : ℕ} {u : Fin m → ι} {v : Fin n → ι} :
    Fin.append u v ∈ nonautoWords I (m + n) ↔
      u ∈ nonautoWords I m ∧ v ∈ nonautoWords (fun k ↦ I (m + k)) n := by
  simp only [mem_nonautoWords]
  exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd n i),
      fun j ↦ by simpa using h (Fin.natAdd m j)⟩,
    fun ⟨hu, hv⟩ k ↦ Fin.addCases (fun i ↦ by simpa using hu i) (fun j ↦ by simpa using hv j) k⟩

theorem snoc_mem_nonautoWords {I : ℕ → Finset ι} {n : ℕ} {u : Fin n → ι} {a : ι} :
    Fin.snoc u a ∈ nonautoWords I (n + 1) ↔ u ∈ nonautoWords I n ∧ a ∈ I n := by
  simp only [mem_nonautoWords]
  exact ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
      by simpa [Fin.snoc_last] using h (Fin.last n)⟩,
    fun ⟨hu, ha⟩ k ↦ Fin.lastCases (by simpa [Fin.snoc_last] using ha)
      (fun i ↦ by simpa [Fin.snoc_castSucc] using hu i) k⟩

/-- Recursive non-autonomous prefix composition `F_w = Φ_{0, w_0} ∘ ⋯ ∘ Φ_{n-1, w_{n-1}}` on `ℂ`
for a word `w : Fin n → ι`. -/
def nonautoComp (Φ : ℕ → ι → ℂ → ℂ) : ∀ {n : ℕ}, (Fin n → ι) → ℂ → ℂ
  | 0 => fun _ ↦ id
  | _ + 1 => fun w z ↦ Φ 0 (w 0) (nonautoComp (fun k ↦ Φ (k + 1)) (fun j ↦ w j.succ) z)

/-- Definitional unfolding of `Dynamics.nonautoComp` at length `0`. -/
@[simp, grind =]
theorem nonautoComp_zero (Φ : ℕ → ι → ℂ → ℂ) (w : Fin 0 → ι) : nonautoComp Φ w = id := rfl

/-- Definitional unfolding of `Dynamics.nonautoComp` at length `n + 1`. -/
@[simp, grind =]
theorem nonautoComp_succ (Φ : ℕ → ι → ℂ → ℂ) {n : ℕ} (w : Fin (n + 1) → ι) (z : ℂ) :
    nonautoComp Φ w z = Φ 0 (w 0) (nonautoComp (fun k ↦ Φ (k + 1)) (fun j ↦ w j.succ) z) :=
  rfl

/-- Evaluation of `Dynamics.nonautoComp` on a single-letter word `Fin 1 → ι`. -/
theorem nonautoComp_one (Φ : ℕ → ι → ℂ → ℂ) (w : Fin 1 → ι) (z : ℂ) :
    nonautoComp Φ w z = Φ 0 (w 0) z :=
  rfl

/-- Congruence of `Dynamics.nonautoComp` across equal word lengths and pointwise equal maps. -/
theorem nonautoComp_congr {Φ₁ Φ₂ : ℕ → ι → ℂ → ℂ} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {w₁ : Fin n₁ → ι} {w₂ : Fin n₂ → ι}
    (hΦ : ∀ (k : ℕ) (hk : k < n₁), Φ₁ k (w₁ ⟨k, hk⟩) = Φ₂ k (w₂ ⟨k, hn ▸ hk⟩))
    (hw : ∀ k : Fin n₁, w₁ k = w₂ (Fin.cast hn k)) (z : ℂ) :
    nonautoComp Φ₁ w₁ z = nonautoComp Φ₂ w₂ z := by
  subst hn
  have hw_eq : w₁ = w₂ := funext fun k ↦ hw k
  subst hw_eq
  induction n₁ generalizing Φ₁ Φ₂ with
  | zero => rfl
  | succ m ih =>
    simp only [nonautoComp_succ]
    rw [ih (fun k hk ↦ hΦ (k + 1) (Nat.succ_lt_succ hk)) (fun _ ↦ rfl)]
    exact congrFun (hΦ 0 (Nat.zero_lt_succ m)) _

/-- **Concatenation identity** for `Dynamics.nonautoComp`: composing along `Fin.append u v` equals
composing `nonautoComp Φ u` with the `m`-shifted composition `nonautoComp (fun k ↦ Φ (m + k)) v`. -/
theorem nonautoComp_append (Φ : ℕ → ι → ℂ → ℂ) {m n : ℕ}
    (u : Fin m → ι) (v : Fin n → ι) (z : ℂ) :
    nonautoComp Φ (Fin.append u v) z =
      nonautoComp Φ u (nonautoComp (fun k ↦ Φ (m + k)) v z) := by
  induction m generalizing Φ with
  | zero =>
    simp only [nonautoComp_zero, id_eq]
    refine nonautoComp_congr (Nat.zero_add n) (fun k hk ↦ ?_) (fun k ↦ ?_) z
    · have hk0 : (0 + k : ℕ) = k := Nat.zero_add k
      have hk' : (⟨k, hk⟩ : Fin (0 + n)) = Fin.natAdd 0 ⟨k, Nat.zero_add n ▸ hk⟩ := by ext; simp
      rw [hk0, hk', Fin.append_right]
    · have hk : k = Fin.natAdd 0 (Fin.cast (Nat.zero_add n) k) := by ext; simp
      conv_lhs => rw [hk]
      exact Fin.append_right u v _
  | succ m ih =>
    have hcast : nonautoComp Φ (Fin.append u v) z =
        nonautoComp Φ (Fin.append u v ∘ Fin.cast (Nat.succ_add m n).symm) z :=
      nonautoComp_congr (Nat.succ_add m n) (w₁ := Fin.append u v)
        (w₂ := Fin.append u v ∘ Fin.cast (Nat.succ_add m n).symm)
        (fun _ _ ↦ rfl) (fun _ ↦ by simp) z
    rw [hcast, nonautoComp_succ, nonautoComp_succ]
    have h0 : (Fin.append u v ∘ Fin.cast (Nat.succ_add m n).symm) 0 = u 0 := by
      change Fin.append u v ⟨0, _⟩ = u 0
      have hidx : (⟨0, Nat.zero_lt_of_lt (Nat.lt_add_right n (Nat.zero_lt_succ m))⟩ :
          Fin ((m + 1) + n)) = Fin.castAdd n (0 : Fin (m + 1)) := by ext; rfl
      rw [hidx, Fin.append_left]
    have htail : (fun j : Fin (m + n) ↦
        (Fin.append u v ∘ Fin.cast (Nat.succ_add m n).symm) j.succ) =
        Fin.append (fun i : Fin m ↦ u i.succ) v := by
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) j
      · change Fin.append u v ⟨i.val + 1, _⟩ =
          Fin.append (fun i : Fin m ↦ u i.succ) v (Fin.castAdd n i)
        rw [Fin.append_left]
        have hidx : (⟨i.val + 1, by omega⟩ : Fin ((m + 1) + n)) = Fin.castAdd n i.succ := by
          ext; rfl
        rw [hidx, Fin.append_left]
      · change Fin.append u v ⟨(m + l.val) + 1, _⟩ =
          Fin.append (fun i : Fin m ↦ u i.succ) v (Fin.natAdd m l)
        rw [Fin.append_right]
        have hidx : (⟨(m + l.val) + 1, by omega⟩ : Fin ((m + 1) + n)) = Fin.natAdd (m + 1) l := by
          ext; simp [Nat.succ_add]
        rw [hidx, Fin.append_right]
    rw [h0, htail, ih (fun k ↦ Φ (k + 1)) (fun i ↦ u i.succ)]
    congr 2
    refine nonautoComp_congr rfl (w₁ := v) (w₂ := v) (fun k _ ↦ ?_) (fun _ ↦ rfl) z
    rw [Nat.add_right_comm, Nat.succ_add]

/-- Splitting identity for `Dynamics.nonautoComp` on a word `w : Fin (m + n) → ι`. -/
theorem nonautoComp_add (Φ : ℕ → ι → ℂ → ℂ) {m n : ℕ} (w : Fin (m + n) → ι) (z : ℂ) :
    nonautoComp Φ w z =
      nonautoComp Φ (fun i : Fin m ↦ w (Fin.castAdd n i))
        (nonautoComp (fun k ↦ Φ (m + k)) (fun j : Fin n ↦ w (Fin.natAdd m j)) z) := by
  have hw : w = Fin.append (fun i : Fin m ↦ w (Fin.castAdd n i))
      (fun j : Fin n ↦ w (Fin.natAdd m j)) :=
    funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  conv_lhs => rw [hw]
  exact nonautoComp_append Φ _ _ z

/-- Right-append (`Fin.snoc`) identity for `Dynamics.nonautoComp`. -/
theorem nonautoComp_snoc (Φ : ℕ → ι → ℂ → ℂ) {m : ℕ} (u : Fin m → ι) (a : ι) (z : ℂ) :
    nonautoComp Φ (Fin.snoc u a) z = nonautoComp Φ u (Φ m a z) := by
  have hsnoc : Fin.snoc u a = Fin.append u (fun _ : Fin 1 ↦ a) := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hl : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
      rw [Fin.snoc_last, hl, Fin.append_right]
    · have hc : i.castSucc = Fin.castAdd 1 i := by ext; rfl
      rw [Fin.snoc_castSucc, hc, Fin.append_left]
  rw [hsnoc, nonautoComp_append]
  rfl

/-- Prefix-splitting identity for `Dynamics.nonautoComp` along an infinite sequence `ω : ℕ → ι`. -/
theorem nonautoComp_prefix_add (Φ : ℕ → ι → ℂ → ℂ) (ω : ℕ → ι) (m n : ℕ) (z : ℂ) :
    nonautoComp Φ (fun k : Fin (m + n) ↦ ω k) z =
      nonautoComp Φ (fun i : Fin m ↦ ω i)
        (nonautoComp (fun k ↦ Φ (m + k)) (fun j : Fin n ↦ ω (m + j)) z) :=
  nonautoComp_add Φ (fun k : Fin (m + n) ↦ ω k) z

/-- The **limit set** (or attractor) `J = ⋂_{n ≥ 0} ⋃_{w ∈ I_{n+1}} F_w(Ω)` of a non-autonomous
iterated function system `(Ω, I, Φ)`. -/
def nonautoLimitSet (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ) : Set ℂ :=
  ⋂ n : ℕ, ⋃ w ∈ nonautoWords I (n + 1), nonautoComp Φ w '' Ω

/-- Definitional unfolding of `Dynamics.nonautoLimitSet`. -/
theorem nonautoLimitSet_def (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ) :
    nonautoLimitSet Ω I Φ = ⋂ n : ℕ, ⋃ w ∈ nonautoWords I (n + 1), nonautoComp Φ w '' Ω :=
  rfl

theorem mem_nonautoLimitSet_iff {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ} {z : ℂ} :
    z ∈ nonautoLimitSet Ω I Φ ↔
      ∀ n : ℕ, ∃ w ∈ nonautoWords I (n + 1), z ∈ nonautoComp Φ w '' Ω := by
  simp [nonautoLimitSet_def]

/-- Supremum norm `‖F_w'‖_∞ = sup_{z ∈ Ω} ‖deriv (nonautoComp Φ w) z‖` of the complex derivative
of `nonautoComp Φ w` on `Ω`. -/
noncomputable def nonautoSupDerivNorm (Ω : Set ℂ) (Φ : ℕ → ι → ℂ → ℂ) {n : ℕ}
    (w : Fin n → ι) : ℝ :=
  sSup ((fun z ↦ ‖deriv (nonautoComp Φ w) z‖) '' Ω)

/-- Definitional unfolding of `Dynamics.nonautoSupDerivNorm`. -/
theorem nonautoSupDerivNorm_def (Ω : Set ℂ) (Φ : ℕ → ι → ℂ → ℂ) {n : ℕ} (w : Fin n → ι) :
    nonautoSupDerivNorm Ω Φ w = sSup ((fun z ↦ ‖deriv (nonautoComp Φ w) z‖) '' Ω) :=
  rfl

/-- Level-`n` partition sum `Z_n(t) = ∑_{w ∈ I_n} ‖F_w'‖_∞ ^ t`. -/
noncomputable def nonautoPartitionSum (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ)
    (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w ∈ nonautoWords I n, (nonautoSupDerivNorm Ω Φ w) ^ t

/-- Definitional unfolding of `Dynamics.nonautoPartitionSum`. -/
theorem nonautoPartitionSum_def (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ)
    (t : ℝ) (n : ℕ) :
    nonautoPartitionSum Ω I Φ t n =
      ∑ w ∈ nonautoWords I n, (nonautoSupDerivNorm Ω Φ w) ^ t :=
  rfl

/-- Extended-real lower topological pressure
`P̲(t) = liminf_{n → ∞} (log Z_{n+1}(t) / (n + 1)) ∈ EReal` of `(Ω, I, Φ)`. -/
noncomputable def nonautoLowerPressure (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ)
    (t : ℝ) : EReal :=
  Filter.liminf
    (fun n : ℕ ↦
      ((Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `Dynamics.nonautoLowerPressure`. -/
theorem nonautoLowerPressure_def (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ)
    (t : ℝ) :
    nonautoLowerPressure Ω I Φ t =
      Filter.liminf
        (fun n : ℕ ↦
          ((Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop :=
  rfl

/-- Direct lower-bound criterion for `Dynamics.nonautoLowerPressure` from an eventual `EReal`
lower bound on `log Z_{n+1}(t) / (n + 1)`. -/
theorem le_nonautoLowerPressure_of_eventually_le {Ω : Set ℂ} {I : ℕ → Finset ι}
    {Φ : ℕ → ι → ℂ → ℂ} {t : ℝ} {p : EReal}
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      p ≤ ((Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) :
    p ≤ nonautoLowerPressure Ω I Φ t :=
  Filter.le_liminf_of_le (by isBoundedDefault) h

/-- Direct real lower-bound criterion for `Dynamics.nonautoLowerPressure`. -/
theorem coe_le_nonautoLowerPressure_of_eventually_le {Ω : Set ℂ} {I : ℕ → Finset ι}
    {Φ : ℕ → ι → ℂ → ℂ} {t c : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      c ≤ Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ)) :
    (c : EReal) ≤ nonautoLowerPressure Ω I Φ t :=
  le_nonautoLowerPressure_of_eventually_le (h.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)

/-- Guarded real bridge: when the normalized log-partition sequence is bounded below and
cobounded below (for example bounded above) in `ℝ`, `nonautoLowerPressure` coincides with the
coerced real `liminf`. -/
theorem nonautoLowerPressure_eq_coe_liminf {Ω : Set ℂ} {I : ℕ → Finset ι}
    {Φ : ℕ → ι → ℂ → ℂ} {t : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ)))
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ))) :
    nonautoLowerPressure Ω I Φ t =
      ((Filter.liminf
        (fun n : ℕ ↦ Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop : ℝ) : EReal) := by
  let u : ℕ → ℝ :=
    fun n ↦ Real.log (nonautoPartitionSum Ω I Φ t (n + 1)) / ((n + 1 : ℕ) : ℝ)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    cases y using EReal.rec with
    | bot => exact False.elim (not_lt_bot hy)
    | top => exact le_top
    | coe r =>
      have hr : Filter.liminf u Filter.atTop < r := EReal.coe_lt_coe_iff.mp hy
      exact Filter.liminf_le_of_frequently_le'
        ((Filter.frequently_lt_of_liminf_lt hcobdd hr).mono fun _ hn ↦
          EReal.coe_le_coe_iff.mpr hn.le)
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    cases y using EReal.rec with
    | bot => exact bot_le
    | top => exact False.elim (not_top_lt hy)
    | coe r =>
      have hr : r < Filter.liminf u Filter.atTop := EReal.coe_lt_coe_iff.mp hy
      exact coe_le_nonautoLowerPressure_of_eventually_le
        ((Filter.eventually_lt_of_lt_liminf hr hbdd).mono fun _ h ↦ h.le)

/-- **Bowen dimension** `s_B = inf {t ≥ 0 | nonautoLowerPressure Ω I Φ t < 0}` of `(Ω, I, Φ)`. -/
noncomputable def nonautoBowenDim (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ nonautoLowerPressure Ω I Φ t < 0}

/-- Definitional unfolding of `Dynamics.nonautoBowenDim`. -/
theorem nonautoBowenDim_def (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ) :
    nonautoBowenDim Ω I Φ = sInf {t : ℝ | 0 ≤ t ∧ nonautoLowerPressure Ω I Φ t < 0} :=
  rfl

end Carriers

/-! ### 2. Subexponential Alphabet Growth and Boundary Extension Criteria -/

section SubexponentialAndBoundary

variable {ι : Type*}

/-- Subexponential alphabet growth: every `I n` is nonempty and
`log #(I n) / (n + 1) → 0` as `n → ∞`. -/
def HasSubexponentialGrowth (I : ℕ → Finset ι) : Prop :=
  (∀ n, (I n).Nonempty) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((I n).card : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 0)

theorem hasSubexponentialGrowth_iff {I : ℕ → Finset ι} :
    HasSubexponentialGrowth I ↔
      (∀ n, (I n).Nonempty) ∧
        Filter.Tendsto (fun n : ℕ ↦ Real.log ((I n).card : ℝ) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Every level alphabet of a subexponentially growing sequence is nonempty. -/
theorem HasSubexponentialGrowth.nonempty {I : ℕ → Finset ι}
    (h : HasSubexponentialGrowth I) (n : ℕ) : (I n).Nonempty :=
  h.1 n

/-- Defining limit `log #(I n) / (n + 1) → 0` of `Dynamics.HasSubexponentialGrowth`. -/
theorem HasSubexponentialGrowth.tendsto {I : ℕ → Finset ι}
    (h : HasSubexponentialGrowth I) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((I n).card : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 0) :=
  h.2

/-- Equivalence of `Dynamics.HasSubexponentialGrowth` with `log #(I n) / n → 0` as `n → ∞`. -/
theorem hasSubexponentialGrowth_iff_tendsto_div_nat {I : ℕ → Finset ι} :
    HasSubexponentialGrowth I ↔
      (∀ n, (I n).Nonempty) ∧
        Filter.Tendsto (fun n : ℕ ↦ Real.log ((I n).card : ℝ) / (n : ℝ))
          Filter.atTop (𝓝 0) := by
  have hrat1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [add_div, div_self hn0]
  have hrat2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa using (hrat1.inv₀ one_ne_zero).congr'
      (Filter.Eventually.of_forall fun n ↦ inv_div ((n + 1 : ℕ) : ℝ) (n : ℝ))
  refine and_congr_right fun _ ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hm := h1.mul hrat1
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · have hm := h2.mul hrat2
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

/-- Any sequence of nonempty finite alphabets satisfying `(I (n + 1)).card ≤ (I n).card + 1` has
subexponential growth. -/
theorem hasSubexponentialGrowth_of_card_succ_le {I : ℕ → Finset ι}
    (hne : ∀ n, (I n).Nonempty) (hstep : ∀ n, (I (n + 1)).card ≤ (I n).card + 1) :
    HasSubexponentialGrowth I := by
  refine ⟨hne, ?_⟩
  have hle : ∀ n, (I n).card ≤ (I 0).card + n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => exact (hstep n).trans (by omega)
  have hlog_id : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  let c : ℕ := max 1 (I 0).card
  have hc1 : 0 < c := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (I 0).card)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((c : ℝ) * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log c / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
      have h1' : Filter.Tendsto (fun n : ℕ ↦ Real.log c / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      exact h1'.congr' (Filter.Eventually.of_forall fun n ↦ by push_cast; rfl)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (𝓝 0) :=
      hlog_id.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h12 := h1.add h2
    rw [add_zero] at h12
    exact h12.congr' (Filter.Eventually.of_forall fun n ↦ by
      dsimp only
      rw [Real.log_mul hc_pos.ne' (by positivity), add_div])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hne n).card_pos)) (by positivity))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  refine div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (hne n).card_pos) ?_)
    (by positivity)
  have hnat : (I n).card ≤ c * (n + 1) := by
    calc (I n).card ≤ (I 0).card + n := hle n
      _ ≤ c + c * n := Nat.add_le_add (le_max_right 1 _) (Nat.le_mul_of_pos_left n hc1)
      _ = c * (n + 1) := by ring
  exact_mod_cast hnat

/-- A constant nonempty finite alphabet sequence has subexponential growth. -/
theorem hasSubexponentialGrowth_const {S : Finset ι} (hS : S.Nonempty) :
    HasSubexponentialGrowth (fun _ ↦ S) :=
  hasSubexponentialGrowth_of_card_succ_le (fun _ ↦ hS) (fun _ ↦ Nat.le_succ _)

/-- Under `Dynamics.HasSubexponentialGrowth`, for every `ε > 0` there exists `C ≥ 1` such that
`((I n).card : ℝ) ≤ C * Real.exp (ε * n)` for all `n : ℕ`. -/
theorem HasSubexponentialGrowth.exists_card_le_mul_exp {I : ℕ → Finset ι}
    (h : HasSubexponentialGrowth I) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ n : ℕ, ((I n).card : ℝ) ≤ C * Real.exp (ε * (n : ℝ)) := by
  have htend := (hasSubexponentialGrowth_iff_tendsto_div_nat.mp h).2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let M : ℕ := (Finset.range (max 1 N)).sup fun k ↦ (I k).card
  refine ⟨max 1 (M : ℝ), le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : max 1 N ≤ n
  · have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    have hdist := hN n ((le_max_right 1 N).trans hn)
    have hnn : 0 ≤ Real.log ((I n).card : ℝ) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (h.nonempty n).card_pos)) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    have hlog : Real.log ((I n).card : ℝ) ≤ ε * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      linarith [(div_le_iff₀ hn_pos).mp hdist.le]
    calc ((I n).card : ℝ)
        = Real.exp (Real.log ((I n).card : ℝ)) :=
          (Real.exp_log (Nat.cast_pos.mpr (h.nonempty n).card_pos)).symm
      _ ≤ 1 * Real.exp (ε * (n : ℝ)) := by rw [one_mul]; exact Real.exp_le_exp.mpr hlog
      _ ≤ max 1 (M : ℝ) * Real.exp (ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hn
    calc ((I n).card : ℝ)
        ≤ (M : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun k ↦ (I k).card) (Finset.mem_range.mpr hn)
      _ ≤ max 1 (M : ℝ) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max 1 (M : ℝ) * Real.exp (ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity))
            ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _))

/-- Positive `[Nontrivial]` witness: `Finset.range (n + 1)` on `ℕ` has subexponential growth. -/
theorem hasSubexponentialGrowth_range_succ :
    HasSubexponentialGrowth (fun n : ℕ ↦ Finset.range (n + 1)) :=
  hasSubexponentialGrowth_of_card_succ_le
    (fun n ↦ ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩) (fun n ↦ by simp)

/-- Non-vacuity witness for `Dynamics.HasSubexponentialGrowth` on `ℕ`. -/
theorem exists_hasSubexponentialGrowth :
    ∃ I : ℕ → Finset ℕ, HasSubexponentialGrowth I :=
  ⟨fun n ↦ Finset.range (n + 1), hasSubexponentialGrowth_range_succ⟩

/-- Negative `[Nontrivial]` witness: `Finset.range (2 ^ (n + 1))` on `ℕ` has exponential growth
rate `log 2 > 0` and therefore fails `Dynamics.HasSubexponentialGrowth`. -/
theorem not_hasSubexponentialGrowth_range_pow_two :
    ¬ HasSubexponentialGrowth (fun n : ℕ ↦ Finset.range (2 ^ (n + 1))) := by
  intro h
  have hconst : (fun n : ℕ ↦
      Real.log ((Finset.range (2 ^ (n + 1))).card : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      fun _ ↦ Real.log 2 := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hn1]
  have ht := h.tendsto
  rw [hconst] at ht
  exact (Real.log_pos one_lt_two).ne' (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Non-tautology witness for `Dynamics.HasSubexponentialGrowth` on `ℕ`. -/
theorem exists_not_hasSubexponentialGrowth :
    ∃ I : ℕ → Finset ℕ, ¬ HasSubexponentialGrowth I :=
  ⟨fun n ↦ Finset.range (2 ^ (n + 1)), not_hasSubexponentialGrowth_range_pow_two⟩

/-- **Compact-closure contraction from continuous boundary extension**: if `Ω ⊆ ℂ` is bounded and
`f : ℂ → ℂ` is continuous on `closure Ω` and maps `closure Ω` into `Ω`, then
`closure (f '' Ω) ⊆ Ω`. -/
theorem closure_image_subset_of_continuousOn_closure {Ω : Set ℂ} {f : ℂ → ℂ}
    (hbdd : Bornology.IsBounded Ω) (hcont : ContinuousOn f (closure Ω))
    (hmaps : Set.MapsTo f (closure Ω) Ω) :
    closure (f '' Ω) ⊆ Ω :=
  (closure_minimal (Set.image_mono subset_closure)
    (hbdd.isCompact_closure.image_of_continuousOn hcont).isClosed).trans
    (Set.mapsTo_iff_image_subset.mp hmaps)

/-- **Converse boundary extension**: if `Ω ⊆ ℂ` is open and convex, `f : ℂ → ℂ` is complex
differentiable on `Ω` with bounded derivative on `Ω`, and `closure (f '' Ω) ⊆ Ω`, then `f` extends
to a map `g : ℂ → ℂ` continuous on `closure Ω` with `Set.EqOn g f Ω` and
`Set.MapsTo g (closure Ω) Ω`. -/
theorem exists_continuousOn_closure_mapsTo_of_closure_image_subset {Ω : Set ℂ} {f : ℂ → ℂ}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (hf : DifferentiableOn ℂ f Ω)
    (hbdd : ∃ M : ℝ, ∀ z ∈ Ω, ‖deriv f z‖ ≤ M) (hcl : closure (f '' Ω) ⊆ Ω) :
    ∃ g : ℂ → ℂ, Set.EqOn g f Ω ∧ ContinuousOn g (closure Ω) ∧ Set.MapsTo g (closure Ω) Ω := by
  obtain ⟨M, hM⟩ := hbdd
  let C : ℝ≥0 := Real.toNNReal (max 0 M)
  have hlip : LipschitzOnWith C f Ω := by
    refine hconv.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z hz ↦ hf.differentiableAt (hopen.mem_nhds hz)) fun z hz ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left 0 M)]
    exact (hM z hz).trans (le_max_right 0 M)
  obtain ⟨g₁, hg₁_lip, hg₁_eq⟩ :=
    (Complex.reCLM.lipschitzWith.comp_lipschitzOnWith hlip).extend_real
  obtain ⟨g₂, hg₂_lip, hg₂_eq⟩ :=
    (Complex.imCLM.lipschitzWith.comp_lipschitzOnWith hlip).extend_real
  let g : ℂ → ℂ := fun z ↦ (g₁ z : ℂ) + (g₂ z : ℂ) * Complex.I
  have hg_eq : Set.EqOn g f Ω := fun z hz ↦ by
    dsimp only [g]
    rw [← hg₁_eq hz, ← hg₂_eq hz]
    exact Complex.re_add_im (f z)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp hg₁_lip.continuous).add
      ((Complex.continuous_ofReal.comp hg₂_lip.continuous).mul continuous_const)
  refine ⟨g, hg_eq, hg_cont.continuousOn, Set.mapsTo_iff_image_subset.mpr ?_⟩
  exact (image_closure_subset_closure_image hg_cont).trans (hg_eq.image_eq.symm ▸ hcl)

end SubexponentialAndBoundary

/-! ### 3. Non-Autonomous Conformal IFS, Distortion, and Area Packing -/

section NonautonomousCIFS

variable {ι : Type*}

/-- **Non-autonomous conformal iterated function system (non-autonomous CIFS)** on `Ω ⊆ ℂ` with
finite alphabets `I : ℕ → Finset ι` and branches `Φ : ℕ → ι → ℂ → ℂ`:
`Ω` is open, nonempty, bounded, and convex; each active branch `Φ n i` (`i ∈ I n`) is holomorphic
and injective on `Ω` with `closure (Φ n i '' Ω) ⊆ Ω`; each level satisfies the Open Set Condition;
prefix compositions satisfy Uniform Bounded Distortion; and single steps satisfy Uniform
Contraction. -/
def IsNonautonomousCIFS (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
    (∀ n, ∀ i ∈ I n,
      DifferentiableOn ℂ (Φ n i) Ω ∧ Set.InjOn (Φ n i) Ω ∧ closure (Φ n i '' Ω) ⊆ Ω) ∧
    (∀ n, (I n : Set ι).PairwiseDisjoint fun i ↦ Φ n i '' Ω) ∧
    (∃ K ≥ (1 : ℝ), ∀ n ≥ 1, ∀ w ∈ nonautoWords I n, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖deriv (nonautoComp Φ w) z₁‖ ≤ K * ‖deriv (nonautoComp Φ w) z₂‖) ∧
    (∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ n, ∀ i ∈ I n, ∀ z ∈ Ω, ‖deriv (Φ n i) z‖ ≤ s)

@[grind =]
theorem isNonautonomousCIFS_iff {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ} :
    IsNonautonomousCIFS Ω I Φ ↔
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
        (∀ n, ∀ i ∈ I n,
          DifferentiableOn ℂ (Φ n i) Ω ∧ Set.InjOn (Φ n i) Ω ∧ closure (Φ n i '' Ω) ⊆ Ω) ∧
        (∀ n, (I n : Set ι).PairwiseDisjoint fun i ↦ Φ n i '' Ω) ∧
        (∃ K ≥ (1 : ℝ), ∀ n ≥ 1, ∀ w ∈ nonautoWords I n, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
          ‖deriv (nonautoComp Φ w) z₁‖ ≤ K * ‖deriv (nonautoComp Φ w) z₂‖) ∧
        (∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ n, ∀ i ∈ I n, ∀ z ∈ Ω, ‖deriv (Φ n i) z‖ ≤ s) :=
  Iff.rfl

private theorem mapsTo_and_diff_and_inj_shift {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}
    (hstep : ∀ k, ∀ i ∈ I k,
      DifferentiableOn ℂ (Φ k i) Ω ∧ Set.InjOn (Φ k i) Ω ∧ Set.MapsTo (Φ k i) Ω Ω)
    {n : ℕ} {w : Fin n → ι} (hw : w ∈ nonautoWords I n) :
    DifferentiableOn ℂ (nonautoComp Φ w) Ω ∧
      Set.InjOn (nonautoComp Φ w) Ω ∧ Set.MapsTo (nonautoComp Φ w) Ω Ω := by
  induction n generalizing Φ I with
  | zero =>
    simp [nonautoComp_zero, differentiableOn_id, Function.injective_id.injOn, Set.mapsTo_id]
  | succ m ih =>
    obtain ⟨hd0, hi0, hm0⟩ := hstep 0 (w 0) (mem_nonautoWords.mp hw 0)
    obtain ⟨hdt, hit, hmt⟩ := ih (I := fun k ↦ I (k + 1)) (Φ := fun k ↦ Φ (k + 1))
      (fun k i hi ↦ hstep (k + 1) i hi)
      (mem_nonautoWords.mpr fun j ↦ mem_nonautoWords.mp hw j.succ)
    have hcomp : nonautoComp Φ w =
        Φ 0 (w 0) ∘ nonautoComp (fun k ↦ Φ (k + 1)) (fun j ↦ w j.succ) :=
      funext (nonautoComp_succ Φ w)
    rw [hcomp]
    exact ⟨hd0.comp hdt hmt, hi0.comp hit hmt, hm0.comp hmt⟩

private theorem pairwiseDisjoint_shift {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}
    (hstep : ∀ k, ∀ i ∈ I k,
      DifferentiableOn ℂ (Φ k i) Ω ∧ Set.InjOn (Φ k i) Ω ∧ Set.MapsTo (Φ k i) Ω Ω)
    (hosc : ∀ k, (I k : Set ι).PairwiseDisjoint fun i ↦ Φ k i '' Ω) (n : ℕ) :
    (nonautoWords I n : Set (Fin n → ι)).PairwiseDisjoint (fun w ↦ nonautoComp Φ w '' Ω) := by
  induction n generalizing Φ I with
  | zero => exact fun w₁ _ w₂ _ hne ↦ False.elim (hne (Subsingleton.elim w₁ w₂))
  | succ m ih =>
    intro w₁ hw₁ w₂ hw₂ hne
    have hw₁' : w₁ ∈ nonautoWords I (m + 1) := hw₁
    have hw₂' : w₂ ∈ nonautoWords I (m + 1) := hw₂
    let t₁ : Fin m → ι := fun j ↦ w₁ j.succ
    let t₂ : Fin m → ι := fun j ↦ w₂ j.succ
    have ht₁ : t₁ ∈ nonautoWords (fun k ↦ I (k + 1)) m :=
      mem_nonautoWords.mpr fun j ↦ mem_nonautoWords.mp hw₁' j.succ
    have ht₂ : t₂ ∈ nonautoWords (fun k ↦ I (k + 1)) m :=
      mem_nonautoWords.mpr fun j ↦ mem_nonautoWords.mp hw₂' j.succ
    have hsub₁ : nonautoComp (fun k ↦ Φ (k + 1)) t₁ '' Ω ⊆ Ω := Set.mapsTo_iff_image_subset.mp
      (mapsTo_and_diff_and_inj_shift (fun k i hi ↦ hstep (k + 1) i hi) ht₁).2.2
    have hsub₂ : nonautoComp (fun k ↦ Φ (k + 1)) t₂ '' Ω ⊆ Ω := Set.mapsTo_iff_image_subset.mp
      (mapsTo_and_diff_and_inj_shift (fun k i hi ↦ hstep (k + 1) i hi) ht₂).2.2
    have himg₁ : nonautoComp Φ w₁ '' Ω =
        Φ 0 (w₁ 0) '' (nonautoComp (fun k ↦ Φ (k + 1)) t₁ '' Ω) := by
      rw [← Set.image_comp]; rfl
    have himg₂ : nonautoComp Φ w₂ '' Ω =
        Φ 0 (w₂ 0) '' (nonautoComp (fun k ↦ Φ (k + 1)) t₂ '' Ω) := by
      rw [← Set.image_comp]; rfl
    change Disjoint (nonautoComp Φ w₁ '' Ω) (nonautoComp Φ w₂ '' Ω)
    rw [himg₁, himg₂]
    by_cases h0 : w₁ 0 = w₂ 0
    · have ht_ne : t₁ ≠ t₂ := fun hteq ↦ hne <| funext fun k ↦
        Fin.cases h0 (fun j ↦ congrFun hteq j) k
      have hdisj := ih (I := fun k ↦ I (k + 1)) (Φ := fun k ↦ Φ (k + 1))
        (fun k i hi ↦ hstep (k + 1) i hi) (fun k ↦ hosc (k + 1)) ht₁ ht₂ ht_ne
      rw [← h0]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hxeq : x₁ = x₂ := (hstep 0 (w₁ 0) (mem_nonautoWords.mp hw₁' 0)).2.1
        (hsub₁ hx₁) (hsub₂ hx₂) heq.symm
      exact Set.disjoint_left.mp hdisj hx₁ (hxeq ▸ hx₂)
    · exact (hosc 0 (mem_nonautoWords.mp hw₁' 0) (mem_nonautoWords.mp hw₂' 0) h0).mono
        (Set.image_mono hsub₁) (Set.image_mono hsub₂)

private theorem norm_deriv_shift_le_pow {Ω : Set ℂ} (hopen : IsOpen Ω)
    {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ} {s : ℝ} (hs0 : 0 ≤ s)
    (hstep : ∀ k, ∀ i ∈ I k,
      DifferentiableOn ℂ (Φ k i) Ω ∧ Set.InjOn (Φ k i) Ω ∧ Set.MapsTo (Φ k i) Ω Ω ∧
        ∀ z ∈ Ω, ‖deriv (Φ k i) z‖ ≤ s)
    {n : ℕ} {w : Fin n → ι} (hw : w ∈ nonautoWords I n) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (nonautoComp Φ w) z‖ ≤ s ^ n := by
  induction n generalizing Φ I z with
  | zero => simp [nonautoComp_zero]
  | succ m ih =>
    have hw0 : w 0 ∈ I 0 := mem_nonautoWords.mp hw 0
    let wt : Fin m → ι := fun j ↦ w j.succ
    have hwt : wt ∈ nonautoWords (fun k ↦ I (k + 1)) m :=
      mem_nonautoWords.mpr fun j ↦ mem_nonautoWords.mp hw j.succ
    obtain ⟨hdt, _, hmt⟩ := mapsTo_and_diff_and_inj_shift
      (fun k i hi ↦ ⟨(hstep (k + 1) i hi).1, (hstep (k + 1) i hi).2.1, (hstep (k + 1) i hi).2.2.1⟩)
      hwt
    have hcomp : nonautoComp Φ w = Φ 0 (w 0) ∘ nonautoComp (fun k ↦ Φ (k + 1)) wt :=
      funext (nonautoComp_succ Φ w)
    have hzt : nonautoComp (fun k ↦ Φ (k + 1)) wt z ∈ Ω := hmt hz
    rw [hcomp, deriv_comp z
      ((hstep 0 (w 0) hw0).1.differentiableAt (hopen.mem_nhds hzt))
      (hdt.differentiableAt (hopen.mem_nhds hz)), norm_mul, pow_succ']
    exact mul_le_mul ((hstep 0 (w 0) hw0).2.2.2 _ hzt)
      (ih (I := fun k ↦ I (k + 1)) (Φ := fun k ↦ Φ (k + 1))
        (fun k i hi ↦ hstep (k + 1) i hi) hwt hz)
      (norm_nonneg _) hs0

namespace IsNonautonomousCIFS

variable {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}

theorem isOpen (h : IsNonautonomousCIFS Ω I Φ) : IsOpen Ω := h.1

theorem nonempty (h : IsNonautonomousCIFS Ω I Φ) : Ω.Nonempty := h.2.1

theorem isBounded (h : IsNonautonomousCIFS Ω I Φ) : Bornology.IsBounded Ω := h.2.2.1

theorem convex (h : IsNonautonomousCIFS Ω I Φ) : Convex ℝ Ω := h.2.2.2.1

theorem differentiableOn_step (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {i : ι} (hi : i ∈ I n) :
    DifferentiableOn ℂ (Φ n i) Ω := (h.2.2.2.2.1 n i hi).1

theorem injOn_step (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {i : ι} (hi : i ∈ I n) :
    Set.InjOn (Φ n i) Ω := (h.2.2.2.2.1 n i hi).2.1

theorem closure_image_subset_step (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {i : ι} (hi : i ∈ I n) :
    closure (Φ n i '' Ω) ⊆ Ω := (h.2.2.2.2.1 n i hi).2.2

theorem mapsTo_step (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {i : ι} (hi : i ∈ I n) :
    Set.MapsTo (Φ n i) Ω Ω :=
  Set.mapsTo_iff_image_subset.mpr (subset_closure.trans (h.closure_image_subset_step hi))

theorem pairwiseDisjoint_step (h : IsNonautonomousCIFS Ω I Φ) (n : ℕ) :
    (I n : Set ι).PairwiseDisjoint fun i ↦ Φ n i '' Ω := h.2.2.2.2.2.1 n

theorem exists_distortion (h : IsNonautonomousCIFS Ω I Φ) :
    ∃ K ≥ (1 : ℝ), ∀ n : ℕ, ∀ w ∈ nonautoWords I n, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖deriv (nonautoComp Φ w) z₁‖ ≤ K * ‖deriv (nonautoComp Φ w) z₂‖ := by
  obtain ⟨K, hK1, hdist⟩ := h.2.2.2.2.2.2.1
  refine ⟨K, hK1, fun n w hw z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [nonautoComp_zero, deriv_id]; rw [norm_one]; linarith
  · exact hdist n hn w hw z₁ hz₁ z₂ hz₂

theorem exists_contraction (h : IsNonautonomousCIFS Ω I Φ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ n, ∀ i ∈ I n, ∀ z ∈ Ω, ‖deriv (Φ n i) z‖ ≤ s :=
  h.2.2.2.2.2.2.2

/-- Every open nonempty bounded domain `Ω ⊆ ℂ` has strictly positive finite diameter. -/
theorem diam_pos (h : IsNonautonomousCIFS Ω I Φ) : 0 < Metric.diam Ω := by
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp h.isOpen z₀ hz₀
  let z₁ : ℂ := z₀ + (ρ / 2 : ℝ)
  have hz₁ : z₁ ∈ Ω := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z₁, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
    linarith)
  have hdist : ρ / 2 = dist z₁ z₀ := by
    rw [dist_eq_norm]
    simp only [z₁, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
  exact (half_pos hρ).trans_le (hdist ▸ Metric.dist_le_diam_of_mem h.isBounded hz₁ hz₀)

/-- Every shifted prefix composition `nonautoComp (fun k ↦ Φ (m + k)) v` of an admissible word is
complex differentiable on `Ω`. -/
theorem differentiableOn_nonautoComp_shift (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    DifferentiableOn ℂ (nonautoComp (fun k ↦ Φ (m + k)) v) Ω :=
  (mapsTo_and_diff_and_inj_shift (I := fun k ↦ I (m + k)) (Φ := fun k ↦ Φ (m + k))
    (fun k _ hi ↦ ⟨h.differentiableOn_step (n := m + k) hi, h.injOn_step (n := m + k) hi,
      h.mapsTo_step (n := m + k) hi⟩) hv).1

/-- Every shifted prefix composition `nonautoComp (fun k ↦ Φ (m + k)) v` of an admissible word is
injective on `Ω`. -/
theorem injOn_nonautoComp_shift (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    Set.InjOn (nonautoComp (fun k ↦ Φ (m + k)) v) Ω :=
  (mapsTo_and_diff_and_inj_shift (I := fun k ↦ I (m + k)) (Φ := fun k ↦ Φ (m + k))
    (fun k _ hi ↦ ⟨h.differentiableOn_step (n := m + k) hi, h.injOn_step (n := m + k) hi,
      h.mapsTo_step (n := m + k) hi⟩) hv).2.1

/-- Every shifted prefix composition `nonautoComp (fun k ↦ Φ (m + k)) v` of an admissible word
maps `Ω` into `Ω`. -/
theorem mapsTo_nonautoComp_shift (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    Set.MapsTo (nonautoComp (fun k ↦ Φ (m + k)) v) Ω Ω :=
  (mapsTo_and_diff_and_inj_shift (I := fun k ↦ I (m + k)) (Φ := fun k ↦ Φ (m + k))
    (fun k _ hi ↦ ⟨h.differentiableOn_step (n := m + k) hi, h.injOn_step (n := m + k) hi,
      h.mapsTo_step (n := m + k) hi⟩) hv).2.2

/-- Every admissible prefix composition `nonautoComp Φ w` (`w ∈ nonautoWords I n`) is complex
differentiable on `Ω`. -/
theorem differentiableOn_nonautoComp (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {w : Fin n → ι}
    (hw : w ∈ nonautoWords I n) : DifferentiableOn ℂ (nonautoComp Φ w) Ω := by
  simpa using h.differentiableOn_nonautoComp_shift (m := 0) (by simpa using hw)

/-- Every admissible prefix composition `nonautoComp Φ w` (`w ∈ nonautoWords I n`) is injective
on `Ω`. -/
theorem injOn_nonautoComp (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {w : Fin n → ι}
    (hw : w ∈ nonautoWords I n) : Set.InjOn (nonautoComp Φ w) Ω := by
  simpa using h.injOn_nonautoComp_shift (m := 0) (by simpa using hw)

/-- Every admissible prefix composition `nonautoComp Φ w` (`w ∈ nonautoWords I n`) maps `Ω` into
`Ω`. -/
theorem mapsTo_nonautoComp (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ} {w : Fin n → ι}
    (hw : w ∈ nonautoWords I n) : Set.MapsTo (nonautoComp Φ w) Ω Ω := by
  simpa using h.mapsTo_nonautoComp_shift (m := 0) (by simpa using hw)

/-- The complex derivative of any admissible shifted composition vanishes nowhere on `Ω`. -/
theorem deriv_nonautoComp_shift_ne_zero (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) {z : ℂ} (hz : z ∈ Ω) :
    deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn (h.differentiableOn_nonautoComp_shift hv) h.isOpen
    (h.injOn_nonautoComp_shift hv) hz

/-- The complex derivative of `nonautoComp Φ w` (`w ∈ nonautoWords I n`) vanishes nowhere on `Ω`. -/
theorem deriv_nonautoComp_ne_zero (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) {z : ℂ} (hz : z ∈ Ω) :
    deriv (nonautoComp Φ w) z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn (h.differentiableOn_nonautoComp hw) h.isOpen
    (h.injOn_nonautoComp hw) hz

/-- Chain rule for `Dynamics.nonautoComp` along word concatenation `Fin.append u v` on `Ω`. -/
theorem deriv_nonautoComp_append (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {u : Fin m → ι} (hu : u ∈ nonautoWords I m)
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) {z : ℂ} (hz : z ∈ Ω) :
    deriv (nonautoComp Φ (Fin.append u v)) z =
      deriv (nonautoComp Φ u) (nonautoComp (fun k ↦ Φ (m + k)) v z) *
        deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z := by
  have hcomp : nonautoComp Φ (Fin.append u v) =
      nonautoComp Φ u ∘ nonautoComp (fun k ↦ Φ (m + k)) v :=
    funext (nonautoComp_append Φ u v)
  rw [hcomp]
  exact deriv_comp z
    ((h.differentiableOn_nonautoComp hu).differentiableAt
      (h.isOpen.mem_nhds (h.mapsTo_nonautoComp_shift hv hz)))
    ((h.differentiableOn_nonautoComp_shift hv).differentiableAt (h.isOpen.mem_nhds hz))

/-- Compact-closure nesting of cylinders: `closure (F_{ua}(Ω)) ⊆ F_u(Ω)` for every
`u ∈ nonautoWords I m` and `a ∈ I m`. -/
theorem closure_image_nonautoComp_snoc_subset (h : IsNonautonomousCIFS Ω I Φ) {m : ℕ}
    {u : Fin m → ι} (hu : u ∈ nonautoWords I m) {a : ι} (ha : a ∈ I m) :
    closure (nonautoComp Φ (Fin.snoc u a) '' Ω) ⊆ nonautoComp Φ u '' Ω := by
  let K : Set ℂ := closure (Φ m a '' Ω)
  have hK_sub : K ⊆ Ω := h.closure_image_subset_step ha
  have hK_comp : IsCompact K :=
    (h.isBounded.subset hK_sub).isCompact_closure.of_isClosed_subset isClosed_closure
      subset_closure
  have himg_comp : IsCompact (nonautoComp Φ u '' K) :=
    hK_comp.image_of_continuousOn ((h.differentiableOn_nonautoComp hu).continuousOn.mono hK_sub)
  have hsub : nonautoComp Φ (Fin.snoc u a) '' Ω ⊆ nonautoComp Φ u '' K := by
    rintro _ ⟨z, hz, rfl⟩
    rw [nonautoComp_snoc]
    exact ⟨Φ m a z, subset_closure ⟨z, hz, rfl⟩, rfl⟩
  exact (closure_minimal hsub himg_comp.isClosed).trans (Set.image_mono hK_sub)

/-- At every generation `n`, the cylinder images `{F_w(Ω) | w ∈ nonautoWords I n}` are pairwise
disjoint. -/
theorem pairwiseDisjoint_image_nonautoComp (h : IsNonautonomousCIFS Ω I Φ) (n : ℕ) :
    (nonautoWords I n : Set (Fin n → ι)).PairwiseDisjoint (fun w ↦ nonautoComp Φ w '' Ω) :=
  pairwiseDisjoint_shift (I := I) (Φ := Φ)
    (fun m _ hi ↦ ⟨h.differentiableOn_step (n := m) hi, h.injOn_step (n := m) hi,
      h.mapsTo_step (n := m) hi⟩)
    h.pairwiseDisjoint_step n

/-- Pointwise derivative norm bound on shifted words: if `s ∈ (0, 1)` witnesses uniform
contraction, then `‖deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z‖ ≤ s ^ n` on `Ω`. -/
theorem norm_deriv_nonautoComp_shift_le_pow (h : IsNonautonomousCIFS Ω I Φ) {s : ℝ}
    (hs0 : 0 ≤ s) (hcontr : ∀ k, ∀ i ∈ I k, ∀ z ∈ Ω, ‖deriv (Φ k i) z‖ ≤ s) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z‖ ≤ s ^ n :=
  norm_deriv_shift_le_pow (I := fun k ↦ I (m + k)) (Φ := fun k ↦ Φ (m + k)) h.isOpen hs0
    (fun k i hi ↦ ⟨h.differentiableOn_step (n := m + k) hi, h.injOn_step (n := m + k) hi,
      h.mapsTo_step (n := m + k) hi, hcontr (m + k) i hi⟩) hv hz

/-- `BddAbove` for the derivative-norm image of any shifted admissible word on `Ω`. -/
theorem bddAbove_norm_deriv_nonautoComp_shift (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    BddAbove ((fun z ↦ ‖deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z‖) '' Ω) := by
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  refine ⟨s ^ n, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h.norm_deriv_nonautoComp_shift_le_pow hs.1.le hcontr hv hz

/-- For `z ∈ Ω` and `v ∈ nonautoWords (fun k ↦ I (m + k)) n`,
`‖deriv F^{(m)}_v z‖ ≤ nonautoSupDerivNorm Ω (fun k ↦ Φ (m + k)) v`. -/
theorem norm_deriv_le_nonautoSupDerivNorm_shift (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z‖ ≤
      nonautoSupDerivNorm Ω (fun k ↦ Φ (m + k)) v :=
  le_csSup (h.bddAbove_norm_deriv_nonautoComp_shift hv) ⟨z, hz, rfl⟩

/-- For `z ∈ Ω` and `w ∈ nonautoWords I n`, `‖deriv F_w z‖ ≤ nonautoSupDerivNorm Ω Φ w`. -/
theorem norm_deriv_le_nonautoSupDerivNorm (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (nonautoComp Φ w) z‖ ≤ nonautoSupDerivNorm Ω Φ w := by
  simpa using h.norm_deriv_le_nonautoSupDerivNorm_shift (m := 0) (by simpa using hw) hz

/-- Strict positivity of `nonautoSupDerivNorm` on every shifted admissible word. -/
theorem nonautoSupDerivNorm_shift_pos (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    0 < nonautoSupDerivNorm Ω (fun k ↦ Φ (m + k)) v := by
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  exact (norm_pos_iff.mpr (h.deriv_nonautoComp_shift_ne_zero hv hz₀)).trans_le
    (h.norm_deriv_le_nonautoSupDerivNorm_shift hv hz₀)

/-- Strict positivity `0 < nonautoSupDerivNorm Ω Φ w` for every `w ∈ nonautoWords I n`. -/
theorem nonautoSupDerivNorm_pos (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) :
    0 < nonautoSupDerivNorm Ω Φ w := by
  simpa using h.nonautoSupDerivNorm_shift_pos (m := 0) (by simpa using hw)

theorem nonautoSupDerivNorm_nonneg (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) :
    0 ≤ nonautoSupDerivNorm Ω Φ w :=
  (h.nonautoSupDerivNorm_pos hw).le

/-- At word length `0`, `nonautoSupDerivNorm Ω Φ w = 1` on any nonempty domain `Ω`. -/
theorem nonautoSupDerivNorm_zero (h : IsNonautonomousCIFS Ω I Φ) (w : Fin 0 → ι) :
    nonautoSupDerivNorm Ω Φ w = 1 := by
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  rw [nonautoSupDerivNorm_def]
  have himg : ((fun z ↦ ‖deriv (nonautoComp Φ w) z‖) '' Ω) = {(1 : ℝ)} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨z₀, hz₀, by simp [nonautoComp_zero]⟩,
       fun _ ⟨_, _, hr⟩ ↦ by simpa [nonautoComp_zero] using hr.symm⟩
  rw [himg, csSup_singleton]

/-- Exponential contraction bound `nonautoSupDerivNorm Ω Φ w ≤ s ^ n`. -/
theorem nonautoSupDerivNorm_le_pow (h : IsNonautonomousCIFS Ω I Φ) {s : ℝ}
    (hs0 : 0 ≤ s) (hcontr : ∀ k, ∀ i ∈ I k, ∀ z ∈ Ω, ‖deriv (Φ k i) z‖ ≤ s)
    {n : ℕ} {w : Fin n → ι} (hw : w ∈ nonautoWords I n) :
    nonautoSupDerivNorm Ω Φ w ≤ s ^ n := by
  rw [nonautoSupDerivNorm_def]
  refine csSup_le (h.nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa using h.norm_deriv_nonautoComp_shift_le_pow (m := 0) hs0 hcontr (by simpa using hw) hz

/-- Uniform bounded distortion lower bound: `nonautoSupDerivNorm Ω Φ w ≤ K * ‖deriv F_w z‖` for
all `z ∈ Ω`. -/
theorem nonautoSupDerivNorm_le_mul_norm_deriv (h : IsNonautonomousCIFS Ω I Φ) {K : ℝ}
    (hK : ∀ m : ℕ, ∀ u ∈ nonautoWords I m, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖deriv (nonautoComp Φ u) z₁‖ ≤ K * ‖deriv (nonautoComp Φ u) z₂‖)
    {n : ℕ} {w : Fin n → ι} (hw : w ∈ nonautoWords I n) {z : ℂ} (hz : z ∈ Ω) :
    nonautoSupDerivNorm Ω Φ w ≤ K * ‖deriv (nonautoComp Φ w) z‖ := by
  rw [nonautoSupDerivNorm_def]
  refine csSup_le (h.nonempty.image _) ?_
  rintro _ ⟨z₁, hz₁, rfl⟩
  exact hK n w hw z₁ hz₁ z hz

/-- Submultiplicativity of `nonautoSupDerivNorm` under word concatenation `Fin.append u v`. -/
theorem nonautoSupDerivNorm_append_le (h : IsNonautonomousCIFS Ω I Φ) {m n : ℕ}
    {u : Fin m → ι} (hu : u ∈ nonautoWords I m)
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    nonautoSupDerivNorm Ω Φ (Fin.append u v) ≤
      nonautoSupDerivNorm Ω Φ u * nonautoSupDerivNorm Ω (fun k ↦ Φ (m + k)) v := by
  rw [nonautoSupDerivNorm_def]
  refine csSup_le (h.nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [h.deriv_nonautoComp_append hu hv hz, norm_mul]
  exact mul_le_mul
    (h.norm_deriv_le_nonautoSupDerivNorm hu (h.mapsTo_nonautoComp_shift hv hz))
    (h.norm_deriv_le_nonautoSupDerivNorm_shift hv hz) (norm_nonneg _)
    (h.nonautoSupDerivNorm_nonneg hu)

/-- Supermultiplicativity up to `K` of `nonautoSupDerivNorm` under `Fin.append u v`, using bounded
distortion of the prefix `u` only. -/
theorem le_mul_nonautoSupDerivNorm_append (h : IsNonautonomousCIFS Ω I Φ) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ p : ℕ, ∀ u' ∈ nonautoWords I p, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖deriv (nonautoComp Φ u') z₁‖ ≤ K * ‖deriv (nonautoComp Φ u') z₂‖)
    {m n : ℕ} {u : Fin m → ι} (hu : u ∈ nonautoWords I m)
    {v : Fin n → ι} (hv : v ∈ nonautoWords (fun k ↦ I (m + k)) n) :
    nonautoSupDerivNorm Ω Φ u * nonautoSupDerivNorm Ω (fun k ↦ Φ (m + k)) v ≤
      K * nonautoSupDerivNorm Ω Φ (Fin.append u v) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hu_pos : 0 < nonautoSupDerivNorm Ω Φ u := h.nonautoSupDerivNorm_pos hu
  have huv : Fin.append u v ∈ nonautoWords I (m + n) := append_mem_nonautoWords.mpr ⟨hu, hv⟩
  have hv_le : nonautoSupDerivNorm Ω (fun k ↦ Φ (m + k)) v ≤
      K * nonautoSupDerivNorm Ω Φ (Fin.append u v) / nonautoSupDerivNorm Ω Φ u := by
    rw [nonautoSupDerivNorm_def]
    refine csSup_le (h.nonempty.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [le_div_iff₀ hu_pos, mul_comm]
    calc nonautoSupDerivNorm Ω Φ u * ‖deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z‖
        ≤ (K * ‖deriv (nonautoComp Φ u) (nonautoComp (fun k ↦ Φ (m + k)) v z)‖) *
            ‖deriv (nonautoComp (fun k ↦ Φ (m + k)) v) z‖ :=
          mul_le_mul_of_nonneg_right
            (h.nonautoSupDerivNorm_le_mul_norm_deriv hK hu (h.mapsTo_nonautoComp_shift hv hz))
            (norm_nonneg _)
      _ = K * ‖deriv (nonautoComp Φ (Fin.append u v)) z‖ := by
          rw [mul_assoc, ← norm_mul, ← h.deriv_nonautoComp_append hu hv hz]
      _ ≤ K * nonautoSupDerivNorm Ω Φ (Fin.append u v) :=
          mul_le_mul_of_nonneg_left (h.norm_deriv_le_nonautoSupDerivNorm huv hz) hK_pos.le
  rwa [le_div_iff₀ hu_pos, mul_comm] at hv_le

/-- Lipschitz bound `‖F_w(z₁) - F_w(z₂)‖ ≤ nonautoSupDerivNorm Ω Φ w * ‖z₁ - z₂‖` on convex `Ω`. -/
theorem norm_nonautoComp_sub_le (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    ‖nonautoComp Φ w z₁ - nonautoComp Φ w z₂‖ ≤ nonautoSupDerivNorm Ω Φ w * ‖z₁ - z₂‖ :=
  h.convex.norm_image_sub_le_of_norm_deriv_le
    (fun _ hz ↦ (h.differentiableOn_nonautoComp hw).differentiableAt (h.isOpen.mem_nhds hz))
    (fun _ hz ↦ h.norm_deriv_le_nonautoSupDerivNorm hw hz) hz₂ hz₁

/-- Cylinder diameter bound `diam (F_w '' Ω) ≤ nonautoSupDerivNorm Ω Φ w * diam Ω`. -/
theorem diam_image_nonautoComp_le (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) :
    Metric.diam (nonautoComp Φ w '' Ω) ≤ nonautoSupDerivNorm Ω Φ w * Metric.diam Ω := by
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (h.nonautoSupDerivNorm_nonneg hw) Metric.diam_nonneg) ?_
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
  rw [dist_eq_norm]
  exact (h.norm_nonautoComp_sub_le hw hz₁ hz₂).trans
    (mul_le_mul_of_nonneg_left
      (dist_eq_norm z₁ z₂ ▸ Metric.dist_le_diam_of_mem h.isBounded hz₁ hz₂)
      (h.nonautoSupDerivNorm_nonneg hw))

/-- Extended diameter bound
`ediam (F_w '' Ω) ≤ ENNReal.ofReal (nonautoSupDerivNorm Ω Φ w * diam Ω)`. -/
theorem ediam_image_nonautoComp_le (h : IsNonautonomousCIFS Ω I Φ) {n : ℕ}
    {w : Fin n → ι} (hw : w ∈ nonautoWords I n) :
    Metric.ediam (nonautoComp Φ w '' Ω) ≤
      ENNReal.ofReal (nonautoSupDerivNorm Ω Φ w * Metric.diam Ω) := by
  refine Metric.ediam_le_of_forall_dist_le ?_
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
  rw [dist_eq_norm]
  exact (h.norm_nonautoComp_sub_le hw hz₁ hz₂).trans
    (mul_le_mul_of_nonneg_left
      (dist_eq_norm z₁ z₂ ▸ Metric.dist_le_diam_of_mem h.isBounded hz₁ hz₂)
      (h.nonautoSupDerivNorm_nonneg hw))

/-- Conformal Jacobian lower bound on measurable subsets `S ⊆ Ω`:
`K⁻² * ‖F_w'‖_∞ ^ 2 * volume S ≤ volume (F_w '' S)`. -/
theorem mul_volume_le_volume_image_nonautoComp (h : IsNonautonomousCIFS Ω I Φ) {K : ℝ}
    (hK1 : 1 ≤ K)
    (hK : ∀ m : ℕ, ∀ u ∈ nonautoWords I m, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖deriv (nonautoComp Φ u) z₁‖ ≤ K * ‖deriv (nonautoComp Φ u) z₂‖)
    {n : ℕ} {w : Fin n → ι} (hw : w ∈ nonautoWords I n)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ω) :
    MeasurableSet (nonautoComp Φ w '' S) ∧
      ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2) * volume S ≤
        volume (nonautoComp Φ w '' S) := by
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv (nonautoComp Φ w) z)).restrictScalars ℝ
  have hfderiv : ∀ z ∈ S, HasFDerivWithinAt (nonautoComp Φ w) (f' z) S z := fun z hz ↦
    (((h.differentiableOn_nonautoComp hw).differentiableAt
      (h.isOpen.mem_nhds (hS_sub hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinjS : Set.InjOn (nonautoComp Φ w) S := (h.injOn_nonautoComp hw).mono hS_sub
  refine ⟨Set.image_eq_range (nonautoComp Φ w) S ▸
    (measurableEmbedding_of_fderivWithin hS_meas hfderiv hinjS).measurableSet_range, ?_⟩
  have hvol_img : volume (nonautoComp Φ w '' S) =
      ∫⁻ z in S, ENNReal.ofReal |(f' z).det| ∂volume := by
    simpa using MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hS_meas hfderiv hinjS (fun _ ↦ (1 : ℝ≥0∞))
  rw [hvol_img]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  calc ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2) * volume S
      = ∫⁻ _z in S, ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2) ∂volume := by
          rw [MeasureTheory.setLIntegral_const]
    _ ≤ ∫⁻ z in S, ENNReal.ofReal |(f' z).det| ∂volume := by
          refine MeasureTheory.setLIntegral_mono' hS_meas fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
          have hdet : (f' z).det = ‖deriv (nonautoComp Φ w) z‖ ^ 2 := by
            let d : ℂ := deriv (nonautoComp Φ w) z
            let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ d
            have hL_eq : L.toLinearMap = d • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by ext; simp [L]
            have hL_det : L.toLinearMap.det = d := by
              rw [hL_eq, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one,
                mul_one]
            change (L.toLinearMap.restrictScalars ℝ).det = ‖d‖ ^ 2
            rw [LinearMap.det_restrictScalars, hL_det, Algebra.norm_complex_eq]
            exact Complex.normSq_eq_norm_sq _
          rw [hdet, abs_of_nonneg (sq_nonneg _), ← mul_pow]
          have hlo : K⁻¹ * nonautoSupDerivNorm Ω Φ w ≤ ‖deriv (nonautoComp Φ w) z‖ :=
            (inv_mul_le_iff₀ hK_pos).mpr
              (h.nonautoSupDerivNorm_le_mul_norm_deriv hK hw (hS_sub hz))
          exact pow_le_pow_left₀
            (mul_nonneg (inv_nonneg.mpr hK_pos.le) (h.nonautoSupDerivNorm_nonneg hw)) hlo 2

/-- **Area packing inequality**: for any uniform bounded distortion constant `K ≥ 1` of
`(Ω, I, Φ)` and every `n : ℕ`, `nonautoPartitionSum Ω I Φ 2 n ≤ K ^ 2`. -/
theorem nonautoPartitionSum_two_le (h : IsNonautonomousCIFS Ω I Φ) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ m : ℕ, ∀ u ∈ nonautoWords I m, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖deriv (nonautoComp Φ u) z₁‖ ≤ K * ‖deriv (nonautoComp Φ u) z₂‖) (n : ℕ) :
    nonautoPartitionSum Ω I Φ 2 n ≤ K ^ 2 := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.mp h.isOpen z₀ hz₀
  have hvol_pos : 0 < volume Ω :=
    (Metric.measure_ball_pos volume z₀ hρ₀).trans_le (measure_mono hball₀)
  obtain ⟨R, hR⟩ := h.isBounded.subset_ball (0 : ℂ)
  have hvol_top : volume Ω ≠ ⊤ := ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  have hmeas_sum : (∑ w ∈ nonautoWords I n,
      ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2) * volume Ω) ≤ volume Ω := by
    calc ∑ w ∈ nonautoWords I n,
          ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2) * volume Ω
        ≤ ∑ w ∈ nonautoWords I n, volume (nonautoComp Φ w '' Ω) :=
          Finset.sum_le_sum fun w hw ↦
            (h.mul_volume_le_volume_image_nonautoComp hK1 hK hw h.isOpen.measurableSet
              Subset.rfl).2
      _ = volume (⋃ w ∈ nonautoWords I n, nonautoComp Φ w '' Ω) :=
          (measure_biUnion_finset (h.pairwiseDisjoint_image_nonautoComp n) fun w hw ↦
            (h.mul_volume_le_volume_image_nonautoComp hK1 hK hw h.isOpen.measurableSet
              Subset.rfl).1).symm
      _ ≤ volume Ω := measure_mono <| Set.iUnion₂_subset fun _ hw ↦
          Set.mapsTo_iff_image_subset.mp (h.mapsTo_nonautoComp hw)
  rw [← Finset.sum_mul] at hmeas_sum
  have hsum_le_one : (∑ w ∈ nonautoWords I n,
      ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2)) ≤ 1 := by
    have h1 : (∑ w ∈ nonautoWords I n,
        ENNReal.ofReal (K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ w ^ 2)) * volume Ω ≤ 1 * volume Ω := by
      simpa using hmeas_sum
    exact (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hvol_top).mp h1
  have hreal : K⁻¹ ^ 2 * nonautoPartitionSum Ω I Φ 2 n ≤ 1 := by
    have hofReal : ENNReal.ofReal (K⁻¹ ^ 2 * nonautoPartitionSum Ω I Φ 2 n) ≤
        ENNReal.ofReal 1 := by
      rw [nonautoPartitionSum_def, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun w hw ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hK_pos.le) 2)
          (Real.rpow_nonneg (h.nonautoSupDerivNorm_nonneg hw) 2))]
      simpa [Real.rpow_two] using hsum_le_one
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hofReal
  have hmul := mul_le_mul_of_nonneg_left hreal (sq_nonneg K)
  have hK2 : K ^ 2 * K⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hK_pos.ne', one_pow]
  calc nonautoPartitionSum Ω I Φ 2 n
      = (K ^ 2 * K⁻¹ ^ 2) * nonautoPartitionSum Ω I Φ 2 n := by rw [hK2, one_mul]
    _ = K ^ 2 * (K⁻¹ ^ 2 * nonautoPartitionSum Ω I Φ 2 n) := by ring
    _ ≤ K ^ 2 * 1 := hmul
    _ = K ^ 2 := mul_one _

end IsNonautonomousCIFS

end NonautonomousCIFS

/-! ### 4. Limit Set and Symbolic Coding Bijection -/

section Coding

variable {ι : Type*}

/-- Symbolic coding map `π : (∀ n : ℕ, ↥(I n)) → ℂ` sending an infinite admissible sequence `ω`
to the limit of `nonautoComp Φ (fun k : Fin n ↦ (ω k).1) z₀` for `z₀ ∈ Ω`. -/
noncomputable def nonautoCodingMap (Ω : Set ℂ) {I : ℕ → Finset ι} (Φ : ℕ → ι → ℂ → ℂ)
    (ω : ∀ n : ℕ, ↥(I n)) : ℂ :=
  limUnder Filter.atTop fun n : ℕ ↦
    nonautoComp Φ (fun k : Fin n ↦ (ω k).val) (Classical.epsilon fun z ↦ z ∈ Ω)

/-- Definitional unfolding of `Dynamics.nonautoCodingMap`. -/
theorem nonautoCodingMap_def (Ω : Set ℂ) {I : ℕ → Finset ι} (Φ : ℕ → ι → ℂ → ℂ)
    (ω : ∀ n : ℕ, ↥(I n)) :
    nonautoCodingMap Ω Φ ω =
      limUnder Filter.atTop fun n : ℕ ↦
        nonautoComp Φ (fun k : Fin n ↦ (ω k).val) (Classical.epsilon fun z ↦ z ∈ Ω) :=
  rfl

namespace IsNonautonomousCIFS

variable {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}

/-- Characterization of `nonautoLimitSet` as the decreasing intersection of compact cylinder-closure
unions. -/
theorem nonautoLimitSet_eq_iInter_closure (h : IsNonautonomousCIFS Ω I Φ) :
    nonautoLimitSet Ω I Φ =
      ⋂ n : ℕ, ⋃ w ∈ nonautoWords I (n + 1), closure (nonautoComp Φ w '' Ω) := by
  rw [nonautoLimitSet_def]
  refine Subset.antisymm (Set.iInter_mono fun _ ↦ Set.iUnion₂_mono fun _ _ ↦ subset_closure) ?_
  intro z hz
  rw [Set.mem_iInter] at hz ⊢
  intro n
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hz (n + 1))
  have hsnoc : w = Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) := (Fin.snoc_init_self w).symm
  rw [hsnoc] at hw hzw
  obtain ⟨hu, ha⟩ := snoc_mem_nonautoWords.mp hw
  exact Set.mem_iUnion₂.mpr ⟨Fin.init w, hu, h.closure_image_nonautoComp_snoc_subset hu ha hzw⟩

/-- The limit set `nonautoLimitSet Ω I Φ` is contained in `Ω`. -/
theorem nonautoLimitSet_subset (h : IsNonautonomousCIFS Ω I Φ) :
    nonautoLimitSet Ω I Φ ⊆ Ω := by
  intro z hz
  obtain ⟨w, hw, x, hx, rfl⟩ := (mem_nonautoLimitSet_iff.mp hz) 0
  exact h.mapsTo_nonautoComp hw hx

/-- The limit set `nonautoLimitSet Ω I Φ` is compact. -/
theorem isCompact_nonautoLimitSet (h : IsNonautonomousCIFS Ω I Φ) :
    IsCompact (nonautoLimitSet Ω I Φ) := by
  rw [h.nonautoLimitSet_eq_iInter_closure]
  have hclosed : IsClosed
      (⋂ n : ℕ, ⋃ w ∈ nonautoWords I (n + 1), closure (nonautoComp Φ w '' Ω)) :=
    isClosed_iInter fun n ↦ (nonautoWords I (n + 1)).finite_toSet.isClosed_biUnion
      fun _ _ ↦ isClosed_closure
  have hsub : (⋂ n : ℕ, ⋃ w ∈ nonautoWords I (n + 1), closure (nonautoComp Φ w '' Ω)) ⊆
      closure Ω :=
    (Set.iInter_subset _ 0).trans <| Set.iUnion₂_subset fun _ hw ↦
      closure_mono (Set.mapsTo_iff_image_subset.mp (h.mapsTo_nonautoComp hw))
  exact h.isBounded.isCompact_closure.of_isClosed_subset hclosed hsub

/-- For every infinite admissible code `ω` and every `z ∈ Ω`, `nonautoComp Φ (ω|_n) z` converges
to `nonautoCodingMap Ω Φ ω`. -/
theorem tendsto_nonautoComp_nonautoCodingMap (h : IsNonautonomousCIFS Ω I Φ)
    (ω : ∀ n : ℕ, ↥(I n)) {z : ℂ} (hz : z ∈ Ω) :
    Filter.Tendsto (fun n : ℕ ↦ nonautoComp Φ (fun k : Fin n ↦ (ω k).val) z)
      Filter.atTop (𝓝 (nonautoCodingMap Ω Φ ω)) := by
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  let z₀ : ℂ := Classical.epsilon fun w ↦ w ∈ Ω
  have hz₀ : z₀ ∈ Ω := Classical.epsilon_spec h.nonempty
  let pre : ∀ n : ℕ, Fin n → ι := fun n k ↦ (ω k).val
  have hpre : ∀ n, pre n ∈ nonautoWords I n := fun n ↦ mem_nonautoWords.mpr fun k ↦ (ω k).property
  have hcauchy : CauchySeq (fun n : ℕ ↦ nonautoComp Φ (pre n) z₀) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    have hs_tend : Filter.Tendsto (fun m : ℕ ↦ s ^ m * Metric.diam Ω) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).mul_const (Metric.diam Ω)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_tend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem_n : nonautoComp Φ (pre n) z₀ ∈ nonautoComp Φ (pre N) '' Ω := by
      have heq : n = N + (n - N) := (Nat.add_sub_of_le hn).symm
      have hval : nonautoComp Φ (pre n) z₀ =
          nonautoComp Φ (pre N)
            (nonautoComp (fun k ↦ Φ (N + k)) (fun j : Fin (n - N) ↦ (ω (N + j)).val) z₀) := by
        calc nonautoComp Φ (pre n) z₀
            = nonautoComp Φ (fun k : Fin (N + (n - N)) ↦ (ω k).val) z₀ :=
              nonautoComp_congr heq (w₁ := pre n)
                (w₂ := fun k : Fin (N + (n - N)) ↦ (ω k).val) (fun _ _ ↦ rfl) (fun _ ↦ rfl) z₀
          _ = _ := nonautoComp_prefix_add Φ (fun k ↦ (ω k).val) N (n - N) z₀
      rw [hval]
      exact ⟨_, h.mapsTo_nonautoComp_shift
        (mem_nonautoWords.mpr fun j ↦ (ω (N + j)).property) hz₀, rfl⟩
    have hmem_N : nonautoComp Φ (pre N) z₀ ∈ nonautoComp Φ (pre N) '' Ω := ⟨z₀, hz₀, rfl⟩
    have hdist_le : dist (nonautoComp Φ (pre n) z₀) (nonautoComp Φ (pre N) z₀) ≤
        s ^ N * Metric.diam Ω := by
      calc dist (nonautoComp Φ (pre n) z₀) (nonautoComp Φ (pre N) z₀)
          ≤ Metric.diam (nonautoComp Φ (pre N) '' Ω) :=
            Metric.dist_le_diam_of_mem
              (h.isBounded.subset (Set.mapsTo_iff_image_subset.mp
                (h.mapsTo_nonautoComp (hpre N)))) hmem_n hmem_N
        _ ≤ nonautoSupDerivNorm Ω Φ (pre N) * Metric.diam Ω :=
            h.diam_image_nonautoComp_le (hpre N)
        _ ≤ s ^ N * Metric.diam Ω :=
            mul_le_mul_of_nonneg_right
              (h.nonautoSupDerivNorm_le_pow hs.1.le hcontr (hpre N)) Metric.diam_nonneg
    have hNs := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hs.1.le N) Metric.diam_nonneg)] at hNs
    exact hdist_le.trans_lt hNs
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_eq : nonautoCodingMap Ω Φ ω = L := hL.limUnder_eq
  rw [hlim_eq]
  have hdiff_tend : Filter.Tendsto
      (fun n : ℕ ↦ nonautoComp Φ (pre n) z - nonautoComp Φ (pre n) z₀) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun n ↦ (h.norm_nonautoComp_sub_le (hpre n) hz hz₀).trans
        (mul_le_mul_of_nonneg_right
          (h.nonautoSupDerivNorm_le_pow hs.1.le hcontr (hpre n)) (norm_nonneg _)))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).mul_const ‖z - z₀‖)
  simpa using hdiff_tend.add hL

/-- For every `n : ℕ` and every `ω`, `nonautoCodingMap Ω Φ ω` lies in the `n`-th cylinder image
`nonautoComp Φ (fun k : Fin n ↦ (ω k).1) '' Ω`. -/
theorem nonautoCodingMap_mem_image (h : IsNonautonomousCIFS Ω I Φ)
    (ω : ∀ n : ℕ, ↥(I n)) (n : ℕ) :
    nonautoCodingMap Ω Φ ω ∈ nonautoComp Φ (fun k : Fin n ↦ (ω k).val) '' Ω := by
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  let u : Fin n → ι := fun k ↦ (ω k).val
  let w : Fin (n + 1) → ι := Fin.snoc u (ω n).val
  have hu : u ∈ nonautoWords I n := mem_nonautoWords.mpr fun k ↦ (ω k).property
  have hmem_cl : nonautoCodingMap Ω Φ ω ∈ closure (nonautoComp Φ w '' Ω) := by
    refine isClosed_closure.mem_of_tendsto (h.tendsto_nonautoComp_nonautoCodingMap ω hz₀) ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with m hm
    refine subset_closure ?_
    have heq : m = (n + 1) + (m - (n + 1)) := (Nat.add_sub_of_le hm).symm
    have hval : nonautoComp Φ (fun k : Fin m ↦ (ω k).val) z₀ =
        nonautoComp Φ w
          (nonautoComp (fun k ↦ Φ ((n + 1) + k))
            (fun j : Fin (m - (n + 1)) ↦ (ω ((n + 1) + j)).val) z₀) := by
      calc nonautoComp Φ (fun k : Fin m ↦ (ω k).val) z₀
          = nonautoComp Φ (fun k : Fin ((n + 1) + (m - (n + 1))) ↦ (ω k).val) z₀ :=
            nonautoComp_congr heq (w₁ := fun k : Fin m ↦ (ω k).val)
              (w₂ := fun k : Fin ((n + 1) + (m - (n + 1))) ↦ (ω k).val)
              (fun _ _ ↦ rfl) (fun _ ↦ rfl) z₀
        _ = nonautoComp Φ (fun i : Fin (n + 1) ↦ (ω i).val)
              (nonautoComp (fun k ↦ Φ ((n + 1) + k))
                (fun j : Fin (m - (n + 1)) ↦ (ω ((n + 1) + j)).val) z₀) :=
            nonautoComp_prefix_add Φ (fun k ↦ (ω k).val) (n + 1) (m - (n + 1)) z₀
        _ = _ := by
            have hw_eq : (fun i : Fin (n + 1) ↦ (ω i).val) = w :=
              funext fun i ↦ Fin.lastCases (by simp [w]) (fun _ ↦ by simp [w, u]) i
            rw [hw_eq]
    rw [hval]
    exact ⟨_, h.mapsTo_nonautoComp_shift
      (mem_nonautoWords.mpr fun j ↦ (ω ((n + 1) + j)).property) hz₀, rfl⟩
  exact h.closure_image_nonautoComp_snoc_subset hu (ω n).property hmem_cl

/-- Every coded point `nonautoCodingMap Ω Φ ω` belongs to `nonautoLimitSet Ω I Φ`. -/
theorem nonautoCodingMap_mem_nonautoLimitSet (h : IsNonautonomousCIFS Ω I Φ)
    (ω : ∀ n : ℕ, ↥(I n)) :
    nonautoCodingMap Ω Φ ω ∈ nonautoLimitSet Ω I Φ :=
  mem_nonautoLimitSet_iff.mpr fun n ↦
    ⟨fun k : Fin (n + 1) ↦ (ω k).val, mem_nonautoWords.mpr fun k ↦ (ω k).property,
      h.nonautoCodingMap_mem_image ω (n + 1)⟩

/-- If `ω₁` and `ω₂` agree on coordinates `< n`, then
`dist (π ω₁) (π ω₂) ≤ nonautoSupDerivNorm Ω Φ (ω₁|_n) * diam Ω`. -/
theorem dist_nonautoCodingMap_le (h : IsNonautonomousCIFS Ω I Φ)
    {ω₁ ω₂ : ∀ k : ℕ, ↥(I k)} {n : ℕ} (heq : ∀ k : Fin n, ω₁ k = ω₂ k) :
    dist (nonautoCodingMap Ω Φ ω₁) (nonautoCodingMap Ω Φ ω₂) ≤
      nonautoSupDerivNorm Ω Φ (fun k : Fin n ↦ (ω₁ k).val) * Metric.diam Ω := by
  let u : Fin n → ι := fun k ↦ (ω₁ k).val
  have hu : u ∈ nonautoWords I n := mem_nonautoWords.mpr fun k ↦ (ω₁ k).property
  have hu₂ : (fun k : Fin n ↦ (ω₂ k).val) = u := funext fun k ↦ congrArg Subtype.val (heq k).symm
  have hm₁ : nonautoCodingMap Ω Φ ω₁ ∈ nonautoComp Φ u '' Ω := h.nonautoCodingMap_mem_image ω₁ n
  have hm₂ : nonautoCodingMap Ω Φ ω₂ ∈ nonautoComp Φ u '' Ω := by
    simpa [hu₂] using h.nonautoCodingMap_mem_image ω₂ n
  exact (Metric.dist_le_diam_of_mem
    (h.isBounded.subset (Set.mapsTo_iff_image_subset.mp (h.mapsTo_nonautoComp hu))) hm₁ hm₂).trans
    (h.diam_image_nonautoComp_le hu)

/-- Injectivity of `Dynamics.nonautoCodingMap` under the Open Set Condition. -/
theorem injective_nonautoCodingMap (h : IsNonautonomousCIFS Ω I Φ) :
    Function.Injective (nonautoCodingMap Ω Φ (I := I)) := by
  classical
  intro ω₁ ω₂ hπ
  by_contra hne
  have hex : ∃ m : ℕ, ω₁ m ≠ ω₂ m := not_forall.mp fun hall ↦ hne (funext hall)
  let m : ℕ := Nat.find hex
  have hm_ne : (ω₁ m).val ≠ (ω₂ m).val := fun hv ↦ Nat.find_spec hex (Subtype.ext hv)
  have hw_ne : (fun k : Fin (m + 1) ↦ (ω₁ k).val) ≠ (fun k : Fin (m + 1) ↦ (ω₂ k).val) :=
    fun hweq ↦ hm_ne (congrFun hweq (Fin.last m))
  have hdisj := h.pairwiseDisjoint_image_nonautoComp (m + 1)
    (mem_nonautoWords.mpr fun k ↦ (ω₁ k).property)
    (mem_nonautoWords.mpr fun k ↦ (ω₂ k).property) hw_ne
  exact Set.disjoint_left.mp hdisj
    (h.nonautoCodingMap_mem_image ω₁ (m + 1))
    (hπ ▸ h.nonautoCodingMap_mem_image ω₂ (m + 1))

/-- **Symbolic coding bijection**: `nonautoCodingMap Ω Φ` maps `Set.univ` bijectively onto
`nonautoLimitSet Ω I Φ`. -/
theorem bijOn_nonautoCodingMap (h : IsNonautonomousCIFS Ω I Φ) :
    Set.BijOn (nonautoCodingMap Ω Φ (I := I)) Set.univ (nonautoLimitSet Ω I Φ) := by
  refine ⟨fun ω _ ↦ h.nonautoCodingMap_mem_nonautoLimitSet ω, h.injective_nonautoCodingMap.injOn,
    fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  have hex_unique : ∀ n : ℕ, ∃! w : Fin (n + 1) → ι,
      w ∈ nonautoWords I (n + 1) ∧ x ∈ nonautoComp Φ w '' Ω := fun n ↦ by
    obtain ⟨w, hw, hxw⟩ := (mem_nonautoLimitSet_iff.mp hx) n
    refine ⟨w, ⟨hw, hxw⟩, fun w' ⟨hw', hxw'⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (h.pairwiseDisjoint_image_nonautoComp (n + 1) hw' hw hne) hxw' hxw
  choose wn hwn hwn_uniq using hex_unique
  have hconsist : ∀ n : ℕ, Fin.init (wn (n + 1)) = wn n := fun n ↦ by
    have hsnoc : wn (n + 1) = Fin.snoc (Fin.init (wn (n + 1))) (wn (n + 1) (Fin.last (n + 1))) :=
      (Fin.snoc_init_self _).symm
    obtain ⟨hu, ha⟩ := snoc_mem_nonautoWords.mp (hsnoc ▸ (hwn (n + 1)).1)
    obtain ⟨z, hz, hzx⟩ := (hwn (n + 1)).2
    rw [hsnoc, nonautoComp_snoc] at hzx
    exact hwn_uniq n (Fin.init (wn (n + 1)))
      ⟨hu, ⟨Φ (n + 1) (wn (n + 1) (Fin.last (n + 1))) z, h.mapsTo_step ha hz, hzx⟩⟩
  have hcoord : ∀ (k n : ℕ) (hkn : k ≤ n), wn n ⟨k, Nat.lt_succ_of_le hkn⟩ = wn k (Fin.last k) := by
    intro k n hkn
    induction hkn with
    | refl => rfl
    | @step m hkm ih =>
      calc wn (m + 1) ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkm)⟩
          = Fin.init (wn (m + 1)) ⟨k, Nat.lt_succ_of_le hkm⟩ := rfl
        _ = wn m ⟨k, Nat.lt_succ_of_le hkm⟩ := by rw [hconsist m]
        _ = wn k (Fin.last k) := ih
  let ω : ∀ k : ℕ, ↥(I k) := fun k ↦
    ⟨wn k (Fin.last k), mem_nonautoWords.mp (hwn k).1 (Fin.last k)⟩
  have hω_eq : ∀ n : ℕ, (fun j : Fin (n + 1) ↦ (ω j).val) = wn n := fun n ↦
    funext fun j ↦ (hcoord j.val n (Nat.le_of_lt_succ j.isLt)).symm
  refine ⟨ω, trivial, dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (show Filter.Tendsto (fun n : ℕ ↦ s ^ (n + 1) * Metric.diam Ω) Filter.atTop (𝓝 0) by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).comp
        (Filter.tendsto_add_atTop_nat 1)).mul_const (Metric.diam Ω)) fun n ↦ ?_
  have hπ_mem : nonautoCodingMap Ω Φ ω ∈ nonautoComp Φ (wn n) '' Ω := by
    simpa [hω_eq n] using h.nonautoCodingMap_mem_image ω (n + 1)
  calc dist (nonautoCodingMap Ω Φ ω) x
      ≤ Metric.diam (nonautoComp Φ (wn n) '' Ω) :=
        Metric.dist_le_diam_of_mem
          (h.isBounded.subset (Set.mapsTo_iff_image_subset.mp
            (h.mapsTo_nonautoComp (hwn n).1))) hπ_mem (hwn n).2
    _ ≤ nonautoSupDerivNorm Ω Φ (wn n) * Metric.diam Ω := h.diam_image_nonautoComp_le (hwn n).1
    _ ≤ s ^ (n + 1) * Metric.diam Ω :=
        mul_le_mul_of_nonneg_right
          (h.nonautoSupDerivNorm_le_pow hs.1.le hcontr (hwn n).1) Metric.diam_nonneg

/-- Exact range `Set.range (nonautoCodingMap Ω Φ) = nonautoLimitSet Ω I Φ`. -/
@[simp]
theorem range_nonautoCodingMap (h : IsNonautonomousCIFS Ω I Φ) :
    Set.range (nonautoCodingMap Ω Φ (I := I)) = nonautoLimitSet Ω I Φ := by
  rw [← Set.image_univ]
  exact h.bijOn_nonautoCodingMap.image_eq

/-- When every `I n` is nonempty, `nonautoLimitSet Ω I Φ` is nonempty. -/
theorem nonempty_nonautoLimitSet (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty) :
    (nonautoLimitSet Ω I Φ).Nonempty :=
  ⟨nonautoCodingMap Ω Φ (fun n ↦ ⟨(hne n).choose, (hne n).choose_spec⟩),
    h.nonautoCodingMap_mem_nonautoLimitSet _⟩

/-- Continuity of `Dynamics.nonautoCodingMap` whenever `ι` is a `T1Space` (in particular for
discrete alphabets). -/
theorem continuous_nonautoCodingMap [TopologicalSpace ι] [T1Space ι]
    (h : IsNonautonomousCIFS Ω I Φ) :
    Continuous (nonautoCodingMap Ω Φ (I := I)) := by
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hs_tend : Filter.Tendsto (fun n : ℕ ↦ s ^ n * Metric.diam Ω) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).mul_const (Metric.diam Ω)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_tend) ε hε
  have hNs := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hs.1.le N) Metric.diam_nonneg)] at hNs
  let U : Set (∀ n : ℕ, ↥(I n)) := ⋂ k : Fin N, (fun ω' : ∀ n : ℕ, ↥(I n) ↦ ω' k) ⁻¹' {ω k}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦ by
    have _ : DiscreteTopology ↥(I k) := Finite.instDiscreteTopology
    exact (isOpen_discrete {ω k}).preimage
      (continuous_apply (A := fun n : ℕ ↦ ↥(I n)) (k : ℕ))
  refine Filter.mem_of_superset (hU_open.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl)) fun ω' hω' ↦ ?_
  calc dist (nonautoCodingMap Ω Φ ω') (nonautoCodingMap Ω Φ ω)
      ≤ nonautoSupDerivNorm Ω Φ (fun k : Fin N ↦ (ω' k).val) * Metric.diam Ω :=
        h.dist_nonautoCodingMap_le fun k ↦ Set.mem_iInter.mp hω' k
    _ ≤ s ^ N * Metric.diam Ω :=
        mul_le_mul_of_nonneg_right
          (h.nonautoSupDerivNorm_le_pow hs.1.le hcontr
            (mem_nonautoWords.mpr fun k ↦ (ω' k).property)) Metric.diam_nonneg
    _ < ε := hNs

/-- **Symbolic coding homeomorphism** `(∀ n : ℕ, ↥(I n)) ≃ₜ ↥(nonautoLimitSet Ω I Φ)` when `ι` is
a `T1Space`. -/
noncomputable def nonautoCodingHomeomorph [TopologicalSpace ι] [T1Space ι]
    (h : IsNonautonomousCIFS Ω I Φ) :
    (∀ n : ℕ, ↥(I n)) ≃ₜ ↥(nonautoLimitSet Ω I Φ) := by
  have _ : ∀ n, DiscreteTopology ↥(I n) := fun _ ↦ Finite.instDiscreteTopology
  let e : (∀ n : ℕ, ↥(I n)) ≃ ↥(nonautoLimitSet Ω I Φ) :=
    Equiv.ofBijective
      (fun ω ↦ ⟨nonautoCodingMap Ω Φ ω, h.nonautoCodingMap_mem_nonautoLimitSet ω⟩)
      ⟨fun ω₁ ω₂ heq ↦ h.injective_nonautoCodingMap (congrArg Subtype.val heq),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨ω, -, rfl⟩ := h.bijOn_nonautoCodingMap.surjOn hx
         exact ⟨ω, rfl⟩⟩
  have he_cont : Continuous e :=
    h.continuous_nonautoCodingMap.subtype_mk fun ω ↦ h.nonautoCodingMap_mem_nonautoLimitSet ω
  exact he_cont.homeoOfEquivCompactToT2

@[simp]
theorem coe_nonautoCodingHomeomorph_apply [TopologicalSpace ι] [T1Space ι]
    (h : IsNonautonomousCIFS Ω I Φ) (ω : ∀ n : ℕ, ↥(I n)) :
    (h.nonautoCodingHomeomorph ω : ℂ) = nonautoCodingMap Ω Φ ω :=
  rfl

end IsNonautonomousCIFS

end Coding

end Dynamics
