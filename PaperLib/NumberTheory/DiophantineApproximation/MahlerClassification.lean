module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.NumberTheory.DiophantineApproximation.AlgebraicExponent
public import TauCeti.NumberTheory.DiophantineApproximation.Mahler.Exponent

import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic
import PaperLib.NumberTheory.DiophantineApproximation.Metric.DenseScaleSieve
import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer
import PaperLib.NumberTheory.DiophantineApproximation.Metric.Hausdorff
import PaperLib.NumberTheory.DiophantineApproximation.Metric.InhomogeneousDuffinSchaeffer
import PaperLib.NumberTheory.DiophantineApproximation.Metric.KoukoulopoulosMaynard
import PaperLib.NumberTheory.DiophantineApproximation.Metric.LinearForm

/-!
# Mahler's Classification of Real Numbers

This module formalizes Mahler's 1932 classification of real numbers into $A$-, $S$-, $T$-, and
$U$-numbers (together with the refined $U_m$-number hierarchy and Koksma's normalized growth order)
on top of `TauCeti.mahlerExponent` and `TauCeti.algebraicApproximationExponent`:

- Mahler's normalized growth order (`TauCeti.mahlerOrder`) and Koksma's normalized growth order
  (`TauCeti.koksmaOrder`), evaluated as $\limsup_{n \to \infty} w_n(\xi) / n$ and
  $\limsup_{n \to \infty} w^*_n(\xi) / n$ in $\mathbb{R}_{\ge 0}^\infty$, together with the
  universal comparison `TauCeti.koksmaOrder_le_mahlerOrder`.
- Mahler's four classes (`TauCeti.IsMahlerANumber`, `TauCeti.IsMahlerSNumber`,
  `TauCeti.IsMahlerTNumber`, `TauCeti.IsMahlerUNumber`) and the minimal infinite-exponent degree
  refinement (`TauCeti.IsMahlerUType`), their exhaustive and pairwise-disjoint four-way partition
  of $\mathbb{R}$ (`TauCeti.isMahlerANumber_or_s_or_t_or_u`), and unique $U_m$-indexing of every
  $U$-number (`TauCeti.isMahlerUNumber_iff_existsUnique_isMahlerUType`).
- Full invariance of `TauCeti.mahlerOrder`, `TauCeti.IsMahlerANumber`, `TauCeti.IsMahlerSNumber`,
  `TauCeti.IsMahlerTNumber`, `TauCeti.IsMahlerUNumber`, and `TauCeti.IsMahlerUType` under
  nonsingular rational Möbius transformations $\xi \mapsto (a \xi + b) / (c \xi + d)$
  ($a d - b c \neq 0$), rational translations, nonzero rational rescalings, negation, and
  multiplicative inversion.
- Exact identification of $A$-numbers with real numbers algebraic over $\mathbb{Q}$
  (`TauCeti.isMahlerANumber_iff_isAlgebraic`), Dirichlet's transcendental lower bounds
  $w_n(\xi) \ge n$ and $w(\xi) \ge 1$ (`Transcendental.natCast_le_mahlerExponent`,
  `Transcendental.one_le_mahlerOrder`), the spectral gap $(0, 1)$
  (`TauCeti.mahlerOrder_eq_zero_or_one_le`, `TauCeti.not_mahlerOrder_mem_Ioo_zero_one`), and the
  partition of transcendental real numbers into $S$-, $T$-, and $U$-numbers
  (`TauCeti.transcendental_iff_mahler_s_or_t_or_u`).
- Exact identification of $U_1$-numbers with Liouville numbers
  (`TauCeti.isMahlerUType_one_iff_liouville`), concrete algebraic and Liouville witnesses, and
  vanishing Hausdorff dimension and Lebesgue measure of the set of $U_1$-numbers
  (`TauCeti.dimH_setOf_isMahlerUType_one`, `TauCeti.volume_setOf_isMahlerUType_one`).

## Main declarations

- `TauCeti.mahlerOrder`, `TauCeti.koksmaOrder`: Mahler's and Koksma's normalized growth orders
  $w(\xi), w^*(\xi) \in [0, +\infty]$.
- `TauCeti.IsMahlerANumber`, `TauCeti.IsMahlerSNumber`, `TauCeti.IsMahlerTNumber`,
  `TauCeti.IsMahlerUNumber`, `TauCeti.IsMahlerUType`: Mahler's four classes and $U_m$-types.
- `TauCeti.isMahlerANumber_or_s_or_t_or_u`,
  `TauCeti.isMahlerUNumber_iff_existsUnique_isMahlerUType`,
  `TauCeti.koksmaOrder_le_mahlerOrder`: exhaustive pairwise-disjoint four-way partition, unique
  $U_m$-type decomposition, and Koksma–Mahler order inequality.
- `TauCeti.mahlerOrder_mul_add_div_mul_add`, `TauCeti.isMahlerANumber_mul_add_div_mul_add_iff`,
  `TauCeti.isMahlerSNumber_mul_add_div_mul_add_iff`,
  `TauCeti.isMahlerTNumber_mul_add_div_mul_add_iff`,
  `TauCeti.isMahlerUNumber_mul_add_div_mul_add_iff`,
  `TauCeti.isMahlerUType_mul_add_div_mul_add_iff`: invariance under nonsingular rational Möbius
  transformations.
- `TauCeti.isMahlerANumber_iff_isAlgebraic`, `Transcendental.one_le_mahlerOrder`,
  `TauCeti.mahlerOrder_eq_zero_or_one_le`, `TauCeti.not_mahlerOrder_mem_Ioo_zero_one`,
  `TauCeti.transcendental_iff_mahler_s_or_t_or_u`: algebraic characterization of $A$-numbers and
  the $(0, 1)$ spectral gap.
- `TauCeti.isMahlerUType_one_iff_liouville`, `TauCeti.dimH_setOf_isMahlerUType_one`,
  `TauCeti.volume_setOf_isMahlerUType_one`: equivalence between $U_1$-numbers and Liouville
  numbers, Hausdorff dimension zero, and Lebesgue measure zero.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace TauCeti

/-! ### Mahler's and Koksma's Normalized Growth Orders and Mahler Classes -/

section Definitions

/-- Mahler's normalized growth order $w(\xi) := \limsup_{n \to \infty} w_n(\xi) / n \in
[0, +\infty]$ of a real number $\xi \in \mathbb{R}$. -/
noncomputable def mahlerOrder (ξ : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ mahlerExponent n ξ / n) atTop

/-- Explicit `Filter.limsup` definition of `TauCeti.mahlerOrder`. -/
theorem mahlerOrder_def (ξ : ℝ) :
    mahlerOrder ξ = limsup (fun n : ℕ ↦ mahlerExponent n ξ / n) atTop :=
  rfl

/-- Koksma's normalized growth order $w^*(\xi) := \limsup_{n \to \infty} w^*_n(\xi) / n \in
[0, +\infty]$ of a real number $\xi \in \mathbb{R}$. -/
noncomputable def koksmaOrder (ξ : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ algebraicApproximationExponent n ξ / n) atTop

/-- Explicit `Filter.limsup` definition of `TauCeti.koksmaOrder`. -/
theorem koksmaOrder_def (ξ : ℝ) :
    koksmaOrder ξ = limsup (fun n : ℕ ↦ algebraicApproximationExponent n ξ / n) atTop :=
  rfl

/-- A real number $\xi$ is a Mahler $A$-number if its normalized Mahler order vanishes:
$w(\xi) = 0$. -/
def IsMahlerANumber (ξ : ℝ) : Prop :=
  mahlerOrder ξ = 0

/-- Explicit definition of `TauCeti.IsMahlerANumber`. -/
theorem isMahlerANumber_def (ξ : ℝ) : IsMahlerANumber ξ ↔ mahlerOrder ξ = 0 :=
  Iff.rfl

/-- Unfolding characterization of `TauCeti.IsMahlerANumber`. -/
@[simp, grind =]
theorem isMahlerANumber_iff {ξ : ℝ} : IsMahlerANumber ξ ↔ mahlerOrder ξ = 0 :=
  Iff.rfl

/-- A real number $\xi$ is a Mahler $S$-number if $0 < w(\xi) < +\infty$. -/
def IsMahlerSNumber (ξ : ℝ) : Prop :=
  0 < mahlerOrder ξ ∧ mahlerOrder ξ < ⊤

/-- Explicit definition of `TauCeti.IsMahlerSNumber`. -/
theorem isMahlerSNumber_def (ξ : ℝ) :
    IsMahlerSNumber ξ ↔ 0 < mahlerOrder ξ ∧ mahlerOrder ξ < ⊤ :=
  Iff.rfl

/-- Unfolding characterization of `TauCeti.IsMahlerSNumber`. -/
@[simp, grind =]
theorem isMahlerSNumber_iff {ξ : ℝ} :
    IsMahlerSNumber ξ ↔ 0 < mahlerOrder ξ ∧ mahlerOrder ξ < ⊤ :=
  Iff.rfl

/-- A real number $\xi$ is a Mahler $T$-number if $w(\xi) = +\infty$ while $w_n(\xi) < +\infty$
for every degree $n \in \mathbb{N}$. -/
def IsMahlerTNumber (ξ : ℝ) : Prop :=
  mahlerOrder ξ = ⊤ ∧ ∀ n : ℕ, mahlerExponent n ξ ≠ ⊤

/-- Explicit definition of `TauCeti.IsMahlerTNumber`. -/
theorem isMahlerTNumber_def (ξ : ℝ) :
    IsMahlerTNumber ξ ↔ mahlerOrder ξ = ⊤ ∧ ∀ n : ℕ, mahlerExponent n ξ ≠ ⊤ :=
  Iff.rfl

/-- Unfolding characterization of `TauCeti.IsMahlerTNumber`. -/
@[simp, grind =]
theorem isMahlerTNumber_iff {ξ : ℝ} :
    IsMahlerTNumber ξ ↔ mahlerOrder ξ = ⊤ ∧ ∀ n : ℕ, mahlerExponent n ξ ≠ ⊤ :=
  Iff.rfl

/-- A real number $\xi$ is a Mahler $U$-number if $w_n(\xi) = +\infty$ for some degree
$n \in \mathbb{N}$. -/
def IsMahlerUNumber (ξ : ℝ) : Prop :=
  ∃ n : ℕ, mahlerExponent n ξ = ⊤

/-- Explicit definition of `TauCeti.IsMahlerUNumber`. -/
theorem isMahlerUNumber_def (ξ : ℝ) :
    IsMahlerUNumber ξ ↔ ∃ n : ℕ, mahlerExponent n ξ = ⊤ :=
  Iff.rfl

/-- Unfolding characterization of `TauCeti.IsMahlerUNumber`. -/
@[simp, grind =]
theorem isMahlerUNumber_iff {ξ : ℝ} :
    IsMahlerUNumber ξ ↔ ∃ n : ℕ, mahlerExponent n ξ = ⊤ :=
  Iff.rfl

/-- Because $w_0(\xi) = 0$, a real number $\xi$ is a $U$-number if and only if $w_n(\xi) = +\infty$
for some positive degree $n \ge 1$. -/
theorem isMahlerUNumber_iff_exists_one_le {ξ : ℝ} :
    IsMahlerUNumber ξ ↔ ∃ n : ℕ, 1 ≤ n ∧ mahlerExponent n ξ = ⊤ := by
  rw [isMahlerUNumber_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_, hn⟩, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hn
  · exact Nat.pos_of_ne_zero hn0

/-- A real number $\xi$ is a Mahler $U$-number of type $m$ ($U_m$-number) if $m \ge 1$,
$w_m(\xi) = +\infty$, and $w_k(\xi) < +\infty$ for all $k < m$. -/
def IsMahlerUType (m : ℕ) (ξ : ℝ) : Prop :=
  1 ≤ m ∧ mahlerExponent m ξ = ⊤ ∧ ∀ k < m, mahlerExponent k ξ ≠ ⊤

/-- Explicit definition of `TauCeti.IsMahlerUType`. -/
theorem isMahlerUType_def (m : ℕ) (ξ : ℝ) :
    IsMahlerUType m ξ ↔ 1 ≤ m ∧ mahlerExponent m ξ = ⊤ ∧ ∀ k < m, mahlerExponent k ξ ≠ ⊤ :=
  Iff.rfl

/-- Unfolding characterization of `TauCeti.IsMahlerUType`. -/
@[simp, grind =]
theorem isMahlerUType_iff {m : ℕ} {ξ : ℝ} :
    IsMahlerUType m ξ ↔ 1 ≤ m ∧ mahlerExponent m ξ = ⊤ ∧ ∀ k < m, mahlerExponent k ξ ≠ ⊤ :=
  Iff.rfl

/-- No real number is a Mahler $U$-number of type `0`. -/
@[simp high]
theorem not_isMahlerUType_zero (ξ : ℝ) : ¬ IsMahlerUType 0 ξ := by
  simp [IsMahlerUType]

end Definitions

/-! ### Exhaustive Pairwise-Disjoint Four-Way Partition and Koksma Comparison -/

section Partition

/-- Every Mahler $U$-number has infinite normalized Mahler growth order $w(\xi) = +\infty$. -/
theorem IsMahlerUNumber.mahlerOrder_eq_top {ξ : ℝ} (h : IsMahlerUNumber ξ) :
    mahlerOrder ξ = ⊤ := by
  obtain ⟨n₀, hn₀_pos, hn₀_top⟩ := isMahlerUNumber_iff_exists_one_le.1 h
  rw [mahlerOrder_def]
  have hev : ∀ᶠ n : ℕ in atTop, mahlerExponent n ξ / (n : ℝ≥0∞) = ⊤ := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have htop : mahlerExponent n ξ = ⊤ := top_unique (hn₀_top ▸ mahlerExponent_mono ξ hn)
    rw [htop, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  exact (Filter.limsup_congr hev).trans (limsup_const ⊤)

/-- Whenever $w(\xi) < +\infty$, every degree-$n$ Mahler exponent $w_n(\xi)$ is finite. -/
theorem mahlerExponent_ne_top_of_mahlerOrder_lt_top {ξ : ℝ} (h : mahlerOrder ξ < ⊤) (n : ℕ) :
    mahlerExponent n ξ ≠ ⊤ := fun hn ↦
  h.ne (IsMahlerUNumber.mahlerOrder_eq_top ⟨n, hn⟩)

/-- Every Mahler $A$-number has finite degree-$n$ Mahler exponent $w_n(\xi) < +\infty$ for all
$n \in \mathbb{N}$. -/
theorem IsMahlerANumber.mahlerExponent_ne_top {ξ : ℝ} (h : IsMahlerANumber ξ) (n : ℕ) :
    mahlerExponent n ξ ≠ ⊤ :=
  mahlerExponent_ne_top_of_mahlerOrder_lt_top (h.trans_lt ENNReal.zero_lt_top) n

/-- Equivalence between $w(\xi) = 0$ and the conjunction $w(\xi) = 0 \wedge \forall n,\ w_n(\xi) <
+\infty$. -/
theorem isMahlerANumber_iff_mahlerOrder_eq_zero_and_forall_ne_top {ξ : ℝ} :
    IsMahlerANumber ξ ↔ mahlerOrder ξ = 0 ∧ ∀ n : ℕ, mahlerExponent n ξ ≠ ⊤ :=
  ⟨fun h ↦ ⟨h, h.mahlerExponent_ne_top⟩, fun h ↦ h.1⟩

/-- Every Mahler $S$-number has finite degree-$n$ Mahler exponent $w_n(\xi) < +\infty$ for all
$n \in \mathbb{N}$. -/
theorem IsMahlerSNumber.mahlerExponent_ne_top {ξ : ℝ} (h : IsMahlerSNumber ξ) (n : ℕ) :
    mahlerExponent n ξ ≠ ⊤ :=
  mahlerExponent_ne_top_of_mahlerOrder_lt_top h.2 n

/-- **Exhaustive four-way Mahler partition**: every real number is an $A$-number, an $S$-number, a
$T$-number, or a $U$-number. -/
theorem isMahlerANumber_or_s_or_t_or_u (ξ : ℝ) :
    IsMahlerANumber ξ ∨ IsMahlerSNumber ξ ∨ IsMahlerTNumber ξ ∨ IsMahlerUNumber ξ := by
  rcases eq_or_ne (mahlerOrder ξ) 0 with h0 | h0
  · exact Or.inl h0
  · rcases eq_or_ne (mahlerOrder ξ) ⊤ with htop | htop
    · by_cases hu : ∃ n : ℕ, mahlerExponent n ξ = ⊤
      · exact Or.inr (Or.inr (Or.inr hu))
      · push Not at hu
        exact Or.inr (Or.inr (Or.inl ⟨htop, hu⟩))
    · exact Or.inr (Or.inl ⟨pos_iff_ne_zero.2 h0, htop.lt_top⟩)

/-- An $A$-number is not an $S$-number. -/
theorem IsMahlerANumber.not_isMahlerSNumber {ξ : ℝ} (h : IsMahlerANumber ξ) :
    ¬ IsMahlerSNumber ξ := fun hs ↦ hs.1.ne' h

/-- An $A$-number is not a $T$-number. -/
theorem IsMahlerANumber.not_isMahlerTNumber {ξ : ℝ} (h : IsMahlerANumber ξ) :
    ¬ IsMahlerTNumber ξ := fun ht ↦ ENNReal.zero_ne_top (h.symm.trans ht.1)

/-- An $A$-number is not a $U$-number. -/
theorem IsMahlerANumber.not_isMahlerUNumber {ξ : ℝ} (h : IsMahlerANumber ξ) :
    ¬ IsMahlerUNumber ξ := fun ⟨n, hn⟩ ↦ h.mahlerExponent_ne_top n hn

/-- An $S$-number is not an $A$-number. -/
theorem IsMahlerSNumber.not_isMahlerANumber {ξ : ℝ} (h : IsMahlerSNumber ξ) :
    ¬ IsMahlerANumber ξ := fun ha ↦ ha.not_isMahlerSNumber h

/-- An $S$-number is not a $T$-number. -/
theorem IsMahlerSNumber.not_isMahlerTNumber {ξ : ℝ} (h : IsMahlerSNumber ξ) :
    ¬ IsMahlerTNumber ξ := fun ht ↦ h.2.ne ht.1

/-- An $S$-number is not a $U$-number. -/
theorem IsMahlerSNumber.not_isMahlerUNumber {ξ : ℝ} (h : IsMahlerSNumber ξ) :
    ¬ IsMahlerUNumber ξ := fun ⟨n, hn⟩ ↦ h.mahlerExponent_ne_top n hn

/-- A $T$-number is not an $A$-number. -/
theorem IsMahlerTNumber.not_isMahlerANumber {ξ : ℝ} (h : IsMahlerTNumber ξ) :
    ¬ IsMahlerANumber ξ := fun ha ↦ ha.not_isMahlerTNumber h

/-- A $T$-number is not an $S$-number. -/
theorem IsMahlerTNumber.not_isMahlerSNumber {ξ : ℝ} (h : IsMahlerTNumber ξ) :
    ¬ IsMahlerSNumber ξ := fun hs ↦ hs.not_isMahlerTNumber h

/-- A $T$-number is not a $U$-number. -/
theorem IsMahlerTNumber.not_isMahlerUNumber {ξ : ℝ} (h : IsMahlerTNumber ξ) :
    ¬ IsMahlerUNumber ξ := fun ⟨n, hn⟩ ↦ h.2 n hn

/-- A $U$-number is not an $A$-number. -/
theorem IsMahlerUNumber.not_isMahlerANumber {ξ : ℝ} (h : IsMahlerUNumber ξ) :
    ¬ IsMahlerANumber ξ := fun ha ↦ ha.not_isMahlerUNumber h

/-- A $U$-number is not an $S$-number. -/
theorem IsMahlerUNumber.not_isMahlerSNumber {ξ : ℝ} (h : IsMahlerUNumber ξ) :
    ¬ IsMahlerSNumber ξ := fun hs ↦ hs.not_isMahlerUNumber h

/-- A $U$-number is not a $T$-number. -/
theorem IsMahlerUNumber.not_isMahlerTNumber {ξ : ℝ} (h : IsMahlerUNumber ξ) :
    ¬ IsMahlerTNumber ξ := fun ht ↦ ht.not_isMahlerUNumber h

/-- Every $U_m$-number is a $U$-number. -/
theorem IsMahlerUType.isMahlerUNumber {m : ℕ} {ξ : ℝ} (h : IsMahlerUType m ξ) :
    IsMahlerUNumber ξ :=
  ⟨m, h.2.1⟩

/-- Uniqueness of the $U$-type index: if $\xi$ is both a $U_{m_1}$-number and a $U_{m_2}$-number,
then $m_1 = m_2$. -/
theorem IsMahlerUType.eq_of_isMahlerUType {m₁ m₂ : ℕ} {ξ : ℝ}
    (h₁ : IsMahlerUType m₁ ξ) (h₂ : IsMahlerUType m₂ ξ) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (h₂.2.2 m₁ hlt h₁.2.1).elim
  · rfl
  · exact (h₁.2.2 m₂ hgt h₂.2.1).elim

/-- A real number is a $U$-number if and only if it is a $U_m$-number for some
$m \in \mathbb{N}$. -/
theorem isMahlerUNumber_iff_exists_isMahlerUType {ξ : ℝ} :
    IsMahlerUNumber ξ ↔ ∃ m : ℕ, IsMahlerUType m ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hm⟩ ↦ hm.isMahlerUNumber⟩
  classical
  let m := Nat.find h
  have hm_spec : mahlerExponent m ξ = ⊤ := Nat.find_spec h
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0] at hm_spec; simp at hm_spec
    · exact Nat.pos_of_ne_zero h0
  exact ⟨m, hm_pos, hm_spec, fun k hk ↦ Nat.find_min h hk⟩

/-- Every $U$-number is a $U_m$-number for a unique degree index $m \in \mathbb{N}$ (automatically
satisfying $m \ge 1$). -/
theorem isMahlerUNumber_iff_existsUnique_isMahlerUType {ξ : ℝ} :
    IsMahlerUNumber ξ ↔ ∃! m : ℕ, IsMahlerUType m ξ := by
  rw [isMahlerUNumber_iff_exists_isMahlerUType]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm, fun _ hm' ↦ hm'.eq_of_isMahlerUType hm⟩, fun ⟨m, hm, _⟩ ↦ ⟨m, hm⟩⟩

/-- **Koksma–Mahler order inequality**: $w^*(\xi) \le w(\xi)$ for every real number $\xi$. -/
theorem koksmaOrder_le_mahlerOrder (ξ : ℝ) : koksmaOrder ξ ≤ mahlerOrder ξ := by
  rw [koksmaOrder_def, mahlerOrder_def]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (algebraicApproximationExponent_le_mahlerExponent n ξ) n)

end Partition

/-! ### Invariance Under Nonsingular Rational Möbius Transformations -/

section Mobius

/-- Mahler's normalized growth order $w(\xi)$ is invariant under every nonsingular rational Möbius
transformation $\xi \mapsto (a \xi + b) / (c \xi + d)$ with $a d - b c \neq 0$. -/
theorem mahlerOrder_mul_add_div_mul_add (ξ : ℝ) {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    mahlerOrder ((a * ξ + b) / (c * ξ + d)) = mahlerOrder ξ := by
  simp only [mahlerOrder_def, mahlerExponent_mul_add_div_mul_add _ ξ h]

/-- Adding a rational number preserves `mahlerOrder`. -/
@[simp]
theorem mahlerOrder_add_ratCast (ξ : ℝ) (q : ℚ) :
    mahlerOrder (ξ + q) = mahlerOrder ξ := by
  simp only [mahlerOrder_def, mahlerExponent_add_ratCast]

/-- Multiplying by a nonzero rational number preserves `mahlerOrder`. -/
@[simp]
theorem mahlerOrder_ratCast_mul (q : ℚ) (ξ : ℝ) (hq : q ≠ 0) :
    mahlerOrder (q * ξ) = mahlerOrder ξ := by
  simp only [mahlerOrder_def, mahlerExponent_ratCast_mul _ q ξ hq]

/-- Negation preserves `mahlerOrder`. -/
@[simp]
theorem mahlerOrder_neg (ξ : ℝ) : mahlerOrder (-ξ) = mahlerOrder ξ := by
  simp only [mahlerOrder_def, mahlerExponent_neg]

/-- Multiplicative inversion preserves `mahlerOrder`. -/
@[simp]
theorem mahlerOrder_inv (ξ : ℝ) : mahlerOrder ξ⁻¹ = mahlerOrder ξ := by
  simp only [mahlerOrder_def, mahlerExponent_inv]

/-- Nonsingular rational Möbius invariance of Mahler $A$-numbers. -/
theorem isMahlerANumber_mul_add_div_mul_add_iff {ξ : ℝ} {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    IsMahlerANumber ((a * ξ + b) / (c * ξ + d)) ↔ IsMahlerANumber ξ := by
  simp only [isMahlerANumber_iff, mahlerOrder_mul_add_div_mul_add ξ h]

/-- Rational translation invariance of Mahler $A$-numbers. -/
theorem isMahlerANumber_add_ratCast_iff {ξ : ℝ} {q : ℚ} :
    IsMahlerANumber (ξ + q) ↔ IsMahlerANumber ξ := by
  simp only [isMahlerANumber_iff, mahlerOrder_add_ratCast]

/-- Nonzero rational scaling invariance of Mahler $A$-numbers. -/
theorem isMahlerANumber_ratCast_mul_iff {q : ℚ} {ξ : ℝ} (hq : q ≠ 0) :
    IsMahlerANumber (q * ξ) ↔ IsMahlerANumber ξ := by
  simp only [isMahlerANumber_iff, mahlerOrder_ratCast_mul q ξ hq]

/-- Negation invariance of Mahler $A$-numbers. -/
theorem isMahlerANumber_neg_iff {ξ : ℝ} : IsMahlerANumber (-ξ) ↔ IsMahlerANumber ξ := by
  simp only [isMahlerANumber_iff, mahlerOrder_neg]

/-- Inversion invariance of Mahler $A$-numbers. -/
theorem isMahlerANumber_inv_iff {ξ : ℝ} : IsMahlerANumber ξ⁻¹ ↔ IsMahlerANumber ξ := by
  simp only [isMahlerANumber_iff, mahlerOrder_inv]

/-- Nonsingular rational Möbius invariance of Mahler $S$-numbers. -/
theorem isMahlerSNumber_mul_add_div_mul_add_iff {ξ : ℝ} {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    IsMahlerSNumber ((a * ξ + b) / (c * ξ + d)) ↔ IsMahlerSNumber ξ := by
  simp only [isMahlerSNumber_iff, mahlerOrder_mul_add_div_mul_add ξ h]

/-- Rational translation invariance of Mahler $S$-numbers. -/
theorem isMahlerSNumber_add_ratCast_iff {ξ : ℝ} {q : ℚ} :
    IsMahlerSNumber (ξ + q) ↔ IsMahlerSNumber ξ := by
  simp only [isMahlerSNumber_iff, mahlerOrder_add_ratCast]

/-- Nonzero rational scaling invariance of Mahler $S$-numbers. -/
theorem isMahlerSNumber_ratCast_mul_iff {q : ℚ} {ξ : ℝ} (hq : q ≠ 0) :
    IsMahlerSNumber (q * ξ) ↔ IsMahlerSNumber ξ := by
  simp only [isMahlerSNumber_iff, mahlerOrder_ratCast_mul q ξ hq]

/-- Negation invariance of Mahler $S$-numbers. -/
theorem isMahlerSNumber_neg_iff {ξ : ℝ} : IsMahlerSNumber (-ξ) ↔ IsMahlerSNumber ξ := by
  simp only [isMahlerSNumber_iff, mahlerOrder_neg]

/-- Inversion invariance of Mahler $S$-numbers. -/
theorem isMahlerSNumber_inv_iff {ξ : ℝ} : IsMahlerSNumber ξ⁻¹ ↔ IsMahlerSNumber ξ := by
  simp only [isMahlerSNumber_iff, mahlerOrder_inv]

/-- Nonsingular rational Möbius invariance of Mahler $T$-numbers. -/
theorem isMahlerTNumber_mul_add_div_mul_add_iff {ξ : ℝ} {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    IsMahlerTNumber ((a * ξ + b) / (c * ξ + d)) ↔ IsMahlerTNumber ξ := by
  simp only [isMahlerTNumber_iff, mahlerOrder_mul_add_div_mul_add ξ h,
    mahlerExponent_mul_add_div_mul_add _ ξ h]

/-- Rational translation invariance of Mahler $T$-numbers. -/
theorem isMahlerTNumber_add_ratCast_iff {ξ : ℝ} {q : ℚ} :
    IsMahlerTNumber (ξ + q) ↔ IsMahlerTNumber ξ := by
  simp only [isMahlerTNumber_iff, mahlerOrder_add_ratCast, mahlerExponent_add_ratCast]

/-- Nonzero rational scaling invariance of Mahler $T$-numbers. -/
theorem isMahlerTNumber_ratCast_mul_iff {q : ℚ} {ξ : ℝ} (hq : q ≠ 0) :
    IsMahlerTNumber (q * ξ) ↔ IsMahlerTNumber ξ := by
  simp only [isMahlerTNumber_iff, mahlerOrder_ratCast_mul q ξ hq,
    mahlerExponent_ratCast_mul _ q ξ hq]

/-- Negation invariance of Mahler $T$-numbers. -/
theorem isMahlerTNumber_neg_iff {ξ : ℝ} : IsMahlerTNumber (-ξ) ↔ IsMahlerTNumber ξ := by
  simp only [isMahlerTNumber_iff, mahlerOrder_neg, mahlerExponent_neg]

/-- Inversion invariance of Mahler $T$-numbers. -/
theorem isMahlerTNumber_inv_iff {ξ : ℝ} : IsMahlerTNumber ξ⁻¹ ↔ IsMahlerTNumber ξ := by
  simp only [isMahlerTNumber_iff, mahlerOrder_inv, mahlerExponent_inv]

/-- Nonsingular rational Möbius invariance of Mahler $U$-numbers. -/
theorem isMahlerUNumber_mul_add_div_mul_add_iff {ξ : ℝ} {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    IsMahlerUNumber ((a * ξ + b) / (c * ξ + d)) ↔ IsMahlerUNumber ξ := by
  simp only [isMahlerUNumber_iff, mahlerExponent_mul_add_div_mul_add _ ξ h]

/-- Rational translation invariance of Mahler $U$-numbers. -/
theorem isMahlerUNumber_add_ratCast_iff {ξ : ℝ} {q : ℚ} :
    IsMahlerUNumber (ξ + q) ↔ IsMahlerUNumber ξ := by
  simp only [isMahlerUNumber_iff, mahlerExponent_add_ratCast]

/-- Nonzero rational scaling invariance of Mahler $U$-numbers. -/
theorem isMahlerUNumber_ratCast_mul_iff {q : ℚ} {ξ : ℝ} (hq : q ≠ 0) :
    IsMahlerUNumber (q * ξ) ↔ IsMahlerUNumber ξ := by
  simp only [isMahlerUNumber_iff, mahlerExponent_ratCast_mul _ q ξ hq]

/-- Negation invariance of Mahler $U$-numbers. -/
theorem isMahlerUNumber_neg_iff {ξ : ℝ} : IsMahlerUNumber (-ξ) ↔ IsMahlerUNumber ξ := by
  simp only [isMahlerUNumber_iff, mahlerExponent_neg]

/-- Inversion invariance of Mahler $U$-numbers. -/
theorem isMahlerUNumber_inv_iff {ξ : ℝ} : IsMahlerUNumber ξ⁻¹ ↔ IsMahlerUNumber ξ := by
  simp only [isMahlerUNumber_iff, mahlerExponent_inv]

/-- Nonsingular rational Möbius invariance of Mahler $U_m$-numbers. -/
theorem isMahlerUType_mul_add_div_mul_add_iff {m : ℕ} {ξ : ℝ} {a b c d : ℚ}
    (h : a * d - b * c ≠ 0) :
    IsMahlerUType m ((a * ξ + b) / (c * ξ + d)) ↔ IsMahlerUType m ξ := by
  simp only [isMahlerUType_iff, mahlerExponent_mul_add_div_mul_add _ ξ h]

/-- Rational translation invariance of Mahler $U_m$-numbers. -/
theorem isMahlerUType_add_ratCast_iff {m : ℕ} {ξ : ℝ} {q : ℚ} :
    IsMahlerUType m (ξ + q) ↔ IsMahlerUType m ξ := by
  simp only [isMahlerUType_iff, mahlerExponent_add_ratCast]

/-- Nonzero rational scaling invariance of Mahler $U_m$-numbers. -/
theorem isMahlerUType_ratCast_mul_iff {m : ℕ} {q : ℚ} {ξ : ℝ} (hq : q ≠ 0) :
    IsMahlerUType m (q * ξ) ↔ IsMahlerUType m ξ := by
  simp only [isMahlerUType_iff, mahlerExponent_ratCast_mul _ q ξ hq]

/-- Negation invariance of Mahler $U_m$-numbers. -/
theorem isMahlerUType_neg_iff {m : ℕ} {ξ : ℝ} : IsMahlerUType m (-ξ) ↔ IsMahlerUType m ξ := by
  simp only [isMahlerUType_iff, mahlerExponent_neg]

/-- Inversion invariance of Mahler $U_m$-numbers. -/
theorem isMahlerUType_inv_iff {m : ℕ} {ξ : ℝ} : IsMahlerUType m ξ⁻¹ ↔ IsMahlerUType m ξ := by
  simp only [isMahlerUType_iff, mahlerExponent_inv]

end Mobius

/-! ### Identification of $A$-Numbers with Algebraic Numbers and the $(0, 1)$ Spectral Gap -/

section AlgebraicAndGap

/-- Every real number algebraic over $\mathbb{Q}$ has normalized Mahler order $w(\xi) = 0$. -/
theorem _root_.IsAlgebraic.mahlerOrder_eq_zero {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    mahlerOrder ξ = 0 := by
  rw [← nonpos_iff_eq_zero, mahlerOrder_def]
  let C : ℝ≥0∞ := ((minpoly ℚ ξ).natDegree - 1 : ℕ)
  have hle : ∀ᶠ n : ℕ in atTop, mahlerExponent n ξ / (n : ℝ≥0∞) ≤ C * (n : ℝ≥0∞)⁻¹ :=
    Eventually.of_forall fun n ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hξ.mahlerExponent_le n) zero_le
  have htend : Tendsto (fun n : ℕ ↦ C * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.natCast_ne_top _))
  exact (limsup_le_limsup hle).trans_eq htend.limsup_eq

/-- Every real number algebraic over $\mathbb{Q}$ is a Mahler $A$-number. -/
theorem _root_.IsAlgebraic.isMahlerANumber {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) :
    IsMahlerANumber ξ :=
  hξ.mahlerOrder_eq_zero

/-- **Dirichlet's transcendental lower bound for Mahler's exponent**: if $\xi \in \mathbb{R}$ is
transcendental over $\mathbb{Q}$, then $w_n(\xi) \ge n$ for every degree $n \in \mathbb{N}$. -/
theorem _root_.Transcendental.natCast_le_mahlerExponent {ξ : ℝ} (hξ : Transcendental ℚ ξ)
    (n : ℕ) : (n : ℝ≥0∞) ≤ mahlerExponent n ξ :=
  TauCeti.natCast_le_mahlerExponent fun h ↦ hξ h.1

/-- **Dirichlet's lower bound for Mahler's growth order**: if $\xi \in \mathbb{R}$ is
transcendental over $\mathbb{Q}$, then $w(\xi) \ge 1$. -/
theorem _root_.Transcendental.one_le_mahlerOrder {ξ : ℝ} (hξ : Transcendental ℚ ξ) :
    1 ≤ mahlerOrder ξ := by
  rw [mahlerOrder_def]
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0∞) ≤ mahlerExponent n ξ / (n : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (by omega)).ne'
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    calc (1 : ℝ≥0∞) = (n : ℝ≥0∞) / (n : ℝ≥0∞) := (ENNReal.div_self hn0 hntop).symm
      _ ≤ mahlerExponent n ξ / (n : ℝ≥0∞) :=
          ENNReal.div_le_div_right (hξ.natCast_le_mahlerExponent n) n
  exact (limsup_const (1 : ℝ≥0∞)).symm.trans_le (limsup_le_limsup hev)

/-- Normalized Mahler order vanishes if and only if $\xi$ is algebraic over $\mathbb{Q}$. -/
theorem mahlerOrder_eq_zero_iff_isAlgebraic {ξ : ℝ} :
    mahlerOrder ξ = 0 ↔ IsAlgebraic ℚ ξ := by
  refine ⟨fun h ↦ ?_, IsAlgebraic.mahlerOrder_eq_zero⟩
  by_contra htr
  have h1 := Transcendental.one_le_mahlerOrder htr
  rw [h] at h1
  exact zero_lt_one.not_ge h1

/-- **Mahler's characterization of $A$-numbers**: a real number is a Mahler $A$-number if and only
if it is algebraic over $\mathbb{Q}$. -/
theorem isMahlerANumber_iff_isAlgebraic {ξ : ℝ} :
    IsMahlerANumber ξ ↔ IsAlgebraic ℚ ξ :=
  mahlerOrder_eq_zero_iff_isAlgebraic

/-- **Mahler's spectral gap**: for every real number $\xi$, either $w(\xi) = 0$ or
$w(\xi) \ge 1$. -/
theorem mahlerOrder_eq_zero_or_one_le (ξ : ℝ) :
    mahlerOrder ξ = 0 ∨ 1 ≤ mahlerOrder ξ := by
  by_cases hξ : IsAlgebraic ℚ ξ
  · exact Or.inl hξ.mahlerOrder_eq_zero
  · exact Or.inr (Transcendental.one_le_mahlerOrder hξ)

/-- No real number has normalized Mahler growth order strictly between $0$ and $1$. -/
theorem not_mahlerOrder_mem_Ioo_zero_one (ξ : ℝ) :
    ¬ (0 < mahlerOrder ξ ∧ mahlerOrder ξ < 1) := by
  rintro ⟨hpos, hlt⟩
  rcases mahlerOrder_eq_zero_or_one_le ξ with h0 | h1
  · exact hpos.ne' h0
  · exact hlt.not_ge h1

/-- Every Mahler $S$-number satisfies $1 \le w(\xi) < +\infty$. -/
theorem IsMahlerSNumber.one_le_mahlerOrder {ξ : ℝ} (h : IsMahlerSNumber ξ) :
    1 ≤ mahlerOrder ξ :=
  (mahlerOrder_eq_zero_or_one_le ξ).resolve_left h.1.ne'

/-- A real number is transcendental over $\mathbb{Q}$ if and only if it is an $S$-number, a
$T$-number, or a $U$-number. -/
theorem transcendental_iff_mahler_s_or_t_or_u {ξ : ℝ} :
    Transcendental ℚ ξ ↔ IsMahlerSNumber ξ ∨ IsMahlerTNumber ξ ∨ IsMahlerUNumber ξ := by
  change ¬ IsAlgebraic ℚ ξ ↔ _
  rw [← isMahlerANumber_iff_isAlgebraic]
  refine ⟨fun hnotA ↦ (isMahlerANumber_or_s_or_t_or_u ξ).resolve_left hnotA, ?_⟩
  rintro (hs | ht | hu)
  · exact hs.not_isMahlerANumber
  · exact ht.not_isMahlerANumber
  · exact hu.not_isMahlerANumber

end AlgebraicAndGap

/-! ### Characterization of $U_1$-Numbers, Concrete Witnesses, and Metric Nullity -/

section LiouvilleAndWitnesses

/-- **Characterization of $U_1$-numbers**: a real number is a Mahler $U_1$-number if and only if it
is a Liouville number. -/
theorem isMahlerUType_one_iff_liouville {ξ : ℝ} :
    IsMahlerUType 1 ξ ↔ Liouville ξ := by
  rw [isMahlerUType_iff]
  refine ⟨fun ⟨_, h1, _⟩ ↦ ?_, fun hL ↦ ⟨le_rfl, ?_, ?_⟩⟩
  · rw [← irrationalityExponent_eq_top_iff]
    have hadd := mahlerExponent_one_add_one ξ
    rw [h1, top_add] at hadd
    exact hadd.symm
  · have hadd := mahlerExponent_one_add_one ξ
    rw [(irrationalityExponent_eq_top_iff ξ).2 hL, ENNReal.add_eq_top] at hadd
    exact hadd.resolve_right ENNReal.one_ne_top
  · intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    simp

/-- Rational numbers have normalized Mahler order $0$. -/
@[simp]
theorem mahlerOrder_ratCast (q : ℚ) : mahlerOrder (q : ℝ) = 0 :=
  (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q).mahlerOrder_eq_zero

/-- Rational numbers have normalized Koksma order $0$. -/
@[simp]
theorem koksmaOrder_ratCast (q : ℚ) : koksmaOrder (q : ℝ) = 0 :=
  le_antisymm ((koksmaOrder_le_mahlerOrder q).trans_eq (mahlerOrder_ratCast q)) zero_le

/-- Every rational number is a Mahler $A$-number. -/
theorem isMahlerANumber_ratCast (q : ℚ) : IsMahlerANumber (q : ℝ) :=
  mahlerOrder_ratCast q

/-- $\sqrt{2}$ is a Mahler $A$-number. -/
theorem isMahlerANumber_sqrt_two : IsMahlerANumber √2 := by
  rw [isMahlerANumber_iff_isAlgebraic]
  exact ⟨X ^ 2 - C 2, X_pow_sub_C_ne_zero two_pos 2, by simp⟩

/-- For every integer base $m \ge 2$, Liouville's constant $\sum_{k=0}^\infty m^{-k!}$ is a Mahler
$U_1$-number. -/
theorem isMahlerUType_one_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    IsMahlerUType 1 (liouvilleNumber m) :=
  isMahlerUType_one_iff_liouville.2 (liouville_liouvilleNumber hm)

/-- For every integer base $m \ge 2$, Liouville's constant $\sum_{k=0}^\infty m^{-k!}$ is a Mahler
$U$-number. -/
theorem isMahlerUNumber_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    IsMahlerUNumber (liouvilleNumber m) :=
  (isMahlerUType_one_liouvilleNumber hm).isMahlerUNumber

/-- Non-vacuity witness: there exists a real Mahler $A$-number ($\sqrt{2}$). -/
theorem exists_isMahlerANumber : ∃ ξ : ℝ, IsMahlerANumber ξ :=
  ⟨√2, isMahlerANumber_sqrt_two⟩

/-- Non-tautology witness: there exists a real number that is not a Mahler $A$-number
($\sum_{k=0}^\infty 10^{-k!}$). -/
theorem exists_not_isMahlerANumber : ∃ ξ : ℝ, ¬ IsMahlerANumber ξ :=
  ⟨liouvilleNumber 10, (isMahlerUNumber_liouvilleNumber (by norm_num)).not_isMahlerANumber⟩

/-- Non-vacuity witness: there exists a real Mahler $U$-number ($\sum_{k=0}^\infty 10^{-k!}$). -/
theorem exists_isMahlerUNumber : ∃ ξ : ℝ, IsMahlerUNumber ξ :=
  ⟨liouvilleNumber 10, isMahlerUNumber_liouvilleNumber (by norm_num)⟩

/-- Non-tautology witness: there exists a real number that is not a Mahler $U$-number
($\sqrt{2}$). -/
theorem exists_not_isMahlerUNumber : ∃ ξ : ℝ, ¬ IsMahlerUNumber ξ :=
  ⟨√2, isMahlerANumber_sqrt_two.not_isMahlerUNumber⟩

/-- Non-vacuity witness: there exists a real Mahler $U_1$-number ($\sum_{k=0}^\infty 10^{-k!}$). -/
theorem exists_isMahlerUType_one : ∃ ξ : ℝ, IsMahlerUType 1 ξ :=
  ⟨liouvilleNumber 10, isMahlerUType_one_liouvilleNumber (by norm_num)⟩

/-- Non-tautology witness: there exists a real number that is not a Mahler $U_1$-number
($\sqrt{2}$). -/
theorem exists_not_isMahlerUType_one : ∃ ξ : ℝ, ¬ IsMahlerUType 1 ξ :=
  ⟨√2, fun h ↦ isMahlerANumber_sqrt_two.not_isMahlerUNumber h.isMahlerUNumber⟩

/-- The set of Mahler $U_1$-numbers in $\mathbb{R}$ has Hausdorff dimension zero. -/
theorem dimH_setOf_isMahlerUType_one : dimH {ξ : ℝ | IsMahlerUType 1 ξ} = 0 := by
  have heq : {ξ : ℝ | IsMahlerUType 1 ξ} = {ξ : ℝ | Liouville ξ} := by
    ext ξ
    exact isMahlerUType_one_iff_liouville
  rw [heq, dimH_setOf_liouville]

/-- The set of Mahler $U_1$-numbers in $\mathbb{R}$ has Lebesgue measure zero. -/
theorem volume_setOf_isMahlerUType_one : volume {ξ : ℝ | IsMahlerUType 1 ξ} = 0 := by
  have heq : {ξ : ℝ | IsMahlerUType 1 ξ} = {ξ : ℝ | Liouville ξ} := by
    ext ξ
    exact isMahlerUType_one_iff_liouville
  rw [heq, volume_setOfPred_liouville]

end LiouvilleAndWitnesses

end TauCeti
