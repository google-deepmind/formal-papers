module

public import PaperLib.Dynamics.Homogeneous.Nilmanifold

import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.Basic
import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.ModularHeisenberg
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries

/-!
# Nilpotent Filtrations, Polynomial Sequences, Nilmanifolds, and Nilsystems

This module develops group filtrations, discrete Hall–Petresco polynomial sequences, the
Lazard–Leibniz subgroup theorem, compact nilmanifolds and niltranslations, the real Heisenberg
nilmanifold `TauCeti.HeisenbergGroup ℝ ⧸ TauCeti.HeisenbergGroup.intLattice` ($\mathrm{Heis}_3(
\mathbb{R}) / \mathrm{Heis}_3(\mathbb{Z})$) built on `TauCeti.HeisenbergGroup`, and the
measure-preserving two-torus Heisenberg skew-product system.

## Main declarations

* `Group.IsFiltration`, `Group.HasFiltrationDegree`, `Group.lowerCentralFiltration`,
  `Group.isFiltration_lowerCentralFiltration`, `Group.discreteMulDeriv`,
  `Group.iterDiscreteMulDeriv`, `Group.IsPolySeq`, `Group.polySeqSubgroup`.
* `Subgroup.IsNilmanifoldLattice`, `QuotientGroup.niltranslation`,
  `TauCeti.HeisenbergGroup.instIsCocompactIntLattice`,
  `TauCeti.HeisenbergGroup.instIsUniformLatticeIntLattice`,
  `TauCeti.HeisenbergGroup.instIsNilmanifoldLatticeIntLattice`,
  `TauCeti.HeisenbergGroup.zpow_mul_eq`, `TauCeti.HeisenbergGroup.zpow_mul_eq_real`,
  `AddCircle.heisenbergSkew` (with `TauCeti.HeisenbergGroup.intLattice` from
  `TauCeti.Topology.Algebra.Group.Heisenberg.Basic`).
-/

public section

open MeasureTheory Subgroup Topology AddCircle
open scoped commutatorElement

namespace Group

section Filtrations
variable {G : Type*} [Group G]

/-- A sequence `F : ℕ → Subgroup G` is a group filtration on `G` if `F 0 = ⊤`, `F 1 = ⊤`, `F` is
antitone, and `⁅F i, F j⁆ ≤ F (i + j)` for all `i, j : ℕ`. -/
def IsFiltration (F : ℕ → Subgroup G) : Prop :=
  F 0 = ⊤ ∧ F 1 = ⊤ ∧ Antitone F ∧ ∀ i j : ℕ, ⁅F i, F j⁆ ≤ F (i + j)

/-- Definitional propositional equality unfolding `Group.IsFiltration`. -/
theorem isFiltration_def (F : ℕ → Subgroup G) :
    IsFiltration F = (F 0 = ⊤ ∧ F 1 = ⊤ ∧ Antitone F ∧ ∀ i j : ℕ, ⁅F i, F j⁆ ≤ F (i + j)) := by rfl

/-- Equivalence unfolding `Group.IsFiltration`. -/
@[simp, grind =] theorem isFiltration_iff (F : ℕ → Subgroup G) :
    IsFiltration F ↔ F 0 = ⊤ ∧ F 1 = ⊤ ∧ Antitone F ∧ ∀ i j : ℕ, ⁅F i, F j⁆ ≤ F (i + j) := by rfl

/-- Every term `F i` of a group filtration is normal in `G`. -/
theorem IsFiltration.normal {F : ℕ → Subgroup G} (hF : IsFiltration F) (i : ℕ) : (F i).Normal := by
  rw [← Subgroup.commutator_top_left_le_iff, ← hF.2.1]
  exact (hF.2.2.2 1 i).trans (hF.2.2.1 (Nat.le_add_left i 1))

/-- A subgroup sequence `F : ℕ → Subgroup G` has filtration degree `≤ s` if `F (s + 1) = ⊥`. -/
def HasFiltrationDegree (F : ℕ → Subgroup G) (s : ℕ) : Prop := F (s + 1) = ⊥

/-- Definitional propositional equality unfolding `Group.HasFiltrationDegree`. -/
theorem hasFiltrationDegree_def (F : ℕ → Subgroup G) (s : ℕ) :
    HasFiltrationDegree F s = (F (s + 1) = ⊥) := by rfl

/-- Equivalence unfolding `Group.HasFiltrationDegree`. -/
@[simp, grind =] theorem hasFiltrationDegree_iff (F : ℕ → Subgroup G) (s : ℕ) :
    HasFiltrationDegree F s ↔ F (s + 1) = ⊥ := by rfl

/-- Upward monotonicity of filtration degree along `s ≤ t` for any group filtration `F`. -/
theorem HasFiltrationDegree.mono {F : ℕ → Subgroup G} (hF : IsFiltration F) {s t : ℕ}
    (hst : s ≤ t) (hs : HasFiltrationDegree F s) : HasFiltrationDegree F t :=
  le_bot_iff.mp <|
    (hF.2.2.1 (Nat.add_le_add_right hst 1)).trans ((hasFiltrationDegree_iff F s).mp hs).le

variable (G) in
/-- Canonical lower central filtration `G_(0) = ⊤` and `G_(i + 1) = ⊤.lowerCentralSeries i`. -/
def lowerCentralFiltration : ℕ → Subgroup G
  | 0 => ⊤
  | i + 1 => (⊤ : Subgroup G).lowerCentralSeries i

variable (G) in
/-- Definitional unfolding of `Group.lowerCentralFiltration`. -/
theorem lowerCentralFiltration_def : lowerCentralFiltration G = fun n ↦ match n with
    | 0 => ⊤ | i + 1 => (⊤ : Subgroup G).lowerCentralSeries i := by rfl

/-- The degree-$0$ term of `Group.lowerCentralFiltration G` is `⊤`. -/
@[simp, grind =] theorem lowerCentralFiltration_zero : lowerCentralFiltration G 0 = ⊤ := by rfl

/-- The degree-$1$ term of `Group.lowerCentralFiltration G` is `⊤`. -/
theorem lowerCentralFiltration_one : lowerCentralFiltration G 1 = ⊤ := by rfl

/-- The degree-$2$ term of `Group.lowerCentralFiltration G` is the commutator subgroup `⁅⊤, ⊤⁆`. -/
theorem lowerCentralFiltration_two : lowerCentralFiltration G 2 = ⁅(⊤ : Subgroup G), ⊤⁆ := by rfl

/-- The degree-$(i + 1)$ term of `Group.lowerCentralFiltration G` is `⊤.lowerCentralSeries i`. -/
@[simp, grind =] theorem lowerCentralFiltration_succ (i : ℕ) :
    lowerCentralFiltration G (i + 1) = (⊤ : Subgroup G).lowerCentralSeries i := by rfl

/-- Every term of `Group.lowerCentralFiltration G` is normal in `G`. -/
instance instNormalLowerCentralFiltration (i : ℕ) : (lowerCentralFiltration G i).Normal := by
  rcases i with _ | i
  · rw [lowerCentralFiltration_zero]; infer_instance
  · rw [lowerCentralFiltration_succ]; infer_instance

/-- Antitonicity of `Group.lowerCentralFiltration G`. -/
theorem antitone_lowerCentralFiltration : Antitone (lowerCentralFiltration G) :=
  antitone_nat_of_succ_le fun
    | 0 => by rw [lowerCentralFiltration_zero]; exact le_top
    | i + 1 => by
      rw [lowerCentralFiltration_succ, lowerCentralFiltration_succ]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ i)

/-- Grading law `[G_(i), G_(j)] ≤ G_(i + j)` for the canonical lower central filtration. -/
theorem commutator_lowerCentralFiltration_le (i j : ℕ) :
    ⁅lowerCentralFiltration G i, lowerCentralFiltration G j⁆ ≤
      lowerCentralFiltration G (i + j) := by
  rcases i with _ | i
  · rw [lowerCentralFiltration_zero, zero_add]; exact Subgroup.commutator_le_right ⊤ _
  · rcases j with _ | j
    · rw [lowerCentralFiltration_zero, add_zero]; exact Subgroup.commutator_le_left _ ⊤
    · rw [(by omega : i + 1 + (j + 1) = (i + j + 1) + 1), lowerCentralFiltration_succ,
        lowerCentralFiltration_succ, lowerCentralFiltration_succ]
      exact Subgroup.commutator_lowerCentralSeries_le ⊤ i j

variable (G) in
/-- **Lower central filtration theorem**: `Group.lowerCentralFiltration G` is a group filtration. -/
theorem isFiltration_lowerCentralFiltration : IsFiltration (lowerCentralFiltration G) :=
  ⟨rfl, rfl, antitone_lowerCentralFiltration, commutator_lowerCentralFiltration_le⟩

/-- `Group.lowerCentralFiltration G` has degree `≤ s` iff `⊤.lowerCentralSeries s = ⊥`. -/
@[grind =] theorem hasFiltrationDegree_lowerCentralFiltration_iff (s : ℕ) :
    HasFiltrationDegree (lowerCentralFiltration G) s ↔
      (⊤ : Subgroup G).lowerCentralSeries s = ⊥ := by rfl

/-- **Nilpotency class characterization of lower central filtration degree**: `G` is nilpotent of
class `≤ s` iff `Group.lowerCentralFiltration G` has degree `≤ s`, guarding `Group.nilpotencyClass`
with `Group.IsNilpotent G`. -/
theorem hasFiltrationDegree_lowerCentralFiltration_iff_isNilpotent (s : ℕ) :
    HasFiltrationDegree (lowerCentralFiltration G) s ↔
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s := by
  rw [hasFiltrationDegree_lowerCentralFiltration_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨_, hs⟩ ↦ ?_⟩
  · have : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s, hs⟩
    exact ⟨this, Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hs⟩
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hs

end Filtrations

section PolySeq
variable {G : Type*} [Group G]

/-- Discrete right-ratio derivative `(∂_h g)(n) = g(n + h) * (g n)⁻¹` along step `h : ℤ`. -/
def discreteMulDeriv (h : ℤ) (g : ℤ → G) (n : ℤ) : G := g (n + h) * (g n)⁻¹

/-- Definitional unfolding of `Group.discreteMulDeriv`. -/
theorem discreteMulDeriv_def (h : ℤ) (g : ℤ → G) :
    discreteMulDeriv h g = fun n ↦ g (n + h) * (g n)⁻¹ := by rfl

/-- Pointwise evaluation of `Group.discreteMulDeriv`. -/
@[simp, grind =] theorem discreteMulDeriv_apply (h : ℤ) (g : ℤ → G) (n : ℤ) :
    discreteMulDeriv h g n = g (n + h) * (g n)⁻¹ := by rfl

/-- The discrete multiplicative derivative at step `0` is identically `1`. -/
@[simp] theorem discreteMulDeriv_zero (g : ℤ → G) : discreteMulDeriv 0 g = 1 := by ext; simp

/-- The discrete multiplicative derivative of the constant sequence `1` is `1`. -/
@[simp] theorem discreteMulDeriv_one (h : ℤ) : discreteMulDeriv h (1 : ℤ → G) = 1 := by ext; simp

/-- The discrete multiplicative derivative of any constant sequence is `1`. -/
@[simp] theorem discreteMulDeriv_const (h : ℤ) (c : G) :
    discreteMulDeriv h (fun _ : ℤ ↦ c) = 1 := by ext; simp

/-- Iterated discrete right-ratio derivative along a step list `hs : List ℤ`. -/
def iterDiscreteMulDeriv : List ℤ → (ℤ → G) → ℤ → G
  | [], g => g
  | h :: hs, g => iterDiscreteMulDeriv hs (discreteMulDeriv h g)

/-- `Group.iterDiscreteMulDeriv` expressed as a left fold of `Group.discreteMulDeriv`. -/
theorem iterDiscreteMulDeriv_def (hs : List ℤ) (g : ℤ → G) :
    iterDiscreteMulDeriv hs g = hs.foldl (fun u h ↦ discreteMulDeriv h u) g := by
  induction hs generalizing g with | nil => rfl | cons h _hs ih => exact ih (discreteMulDeriv h g)

/-- The iterated discrete derivative along the empty step list is the identity. -/
@[simp, grind =] theorem iterDiscreteMulDeriv_nil (g : ℤ → G) : iterDiscreteMulDeriv [] g = g := by
  rfl

/-- Step unfolding of `Group.iterDiscreteMulDeriv` on a non-empty step list `h :: hs`. -/
@[simp, grind =] theorem iterDiscreteMulDeriv_cons (h : ℤ) (hs : List ℤ) (g : ℤ → G) :
    iterDiscreteMulDeriv (h :: hs) g = iterDiscreteMulDeriv hs (discreteMulDeriv h g) := by rfl

/-- Concatenating step lists composes `Group.iterDiscreteMulDeriv`. -/
@[simp, grind =] theorem iterDiscreteMulDeriv_append (hs₁ hs₂ : List ℤ) (g : ℤ → G) :
    iterDiscreteMulDeriv (hs₁ ++ hs₂) g =
      iterDiscreteMulDeriv hs₂ (iterDiscreteMulDeriv hs₁ g) := by
  induction hs₁ generalizing g with | nil => rfl | cons h _hs₁ ih => exact ih (discreteMulDeriv h g)

/-- Any iterated discrete derivative of the constant sequence `1` equals `1`. -/
@[simp] theorem iterDiscreteMulDeriv_one (hs : List ℤ) :
    iterDiscreteMulDeriv hs (1 : ℤ → G) = 1 := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_one, ih]

/-- Commutation of iterated discrete derivatives with time translation `n ↦ g (n + m)`. -/
theorem iterDiscreteMulDeriv_shift (hs : List ℤ) (g : ℤ → G) (m n : ℤ) :
    iterDiscreteMulDeriv hs (fun k ↦ g (k + m)) n = iterDiscreteMulDeriv hs g (n + m) := by
  induction hs generalizing g n with
  | nil => rfl
  | cons h hs ih =>
    have hstep : discreteMulDeriv h (fun k ↦ g (k + m)) = fun k ↦ discreteMulDeriv h g (k + m) := by
      ext k; simp [discreteMulDeriv_apply, add_right_comm]
    rw [iterDiscreteMulDeriv_cons, iterDiscreteMulDeriv_cons, hstep, ih]

/-- Discrete Hall–Petresco polynomial sequence predicate adapted to `F : ℕ → Subgroup G`:
`iterDiscreteMulDeriv hs g n ∈ F hs.length` for every `hs : List ℤ` and `n : ℤ`. -/
def IsPolySeq (F : ℕ → Subgroup G) (g : ℤ → G) : Prop :=
  ∀ (hs : List ℤ) (n : ℤ), iterDiscreteMulDeriv hs g n ∈ F hs.length

/-- Definitional propositional equality unfolding `Group.IsPolySeq`. -/
theorem isPolySeq_def (F : ℕ → Subgroup G) (g : ℤ → G) :
    IsPolySeq F g = ∀ (hs : List ℤ) (n : ℤ), iterDiscreteMulDeriv hs g n ∈ F hs.length := by rfl

/-- Equivalence unfolding `Group.IsPolySeq`. -/
@[simp, grind =] theorem isPolySeq_iff (F : ℕ → Subgroup G) (g : ℤ → G) :
    IsPolySeq F g ↔ ∀ (hs : List ℤ) (n : ℤ), iterDiscreteMulDeriv hs g n ∈ F hs.length := by rfl

/-- Constant sequence `1 : ℤ → G` belongs to `Poly(ℤ, F)` for any subgroup sequence `F`. -/
theorem IsPolySeq.one (F : ℕ → Subgroup G) : IsPolySeq F 1 := by
  intro hs n; rw [iterDiscreteMulDeriv_one]; exact one_mem _

/-- Every constant sequence `n ↦ c` belongs to `Poly(ℤ, F)` for any group filtration `F`. -/
theorem isPolySeq_const {F : ℕ → Subgroup G} (hF : IsFiltration F) (c : G) :
    IsPolySeq F (fun _ : ℤ ↦ c) := by
  rintro (_ | ⟨h, hs⟩) n
  · rw [List.length_nil, hF.1]; exact Subgroup.mem_top _
  · rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_const, iterDiscreteMulDeriv_one]
    exact one_mem _

/-- Every affine homomorphism trajectory `n ↦ a ^ n * x₀` belongs to `Poly(ℤ, F)` for any group
filtration `F`. -/
theorem isPolySeq_zpow_mul {F : ℕ → Subgroup G} (hF : IsFiltration F) (a x₀ : G) :
    IsPolySeq F (fun n : ℤ ↦ a ^ n * x₀) := by
  rintro (_ | ⟨h₁, hs⟩) n
  · rw [List.length_nil, hF.1]; exact Subgroup.mem_top _
  · have hd₁ : discreteMulDeriv h₁ (fun k : ℤ ↦ a ^ k * x₀) = fun _ : ℤ ↦ a ^ h₁ := by
      ext k; simp only [discreteMulDeriv_apply, zpow_add]; group
    rw [iterDiscreteMulDeriv_cons, hd₁]
    rcases hs with _ | ⟨h₂, hs⟩
    · rw [List.length_singleton, hF.2.1]; exact Subgroup.mem_top _
    · rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_const, iterDiscreteMulDeriv_one]
      exact one_mem _

/-- Time-shift invariance of `Group.IsPolySeq` under `n ↦ g (n + m)`. -/
theorem IsPolySeq.shift {F : ℕ → Subgroup G} {g : ℤ → G} (hg : IsPolySeq F g) (m : ℤ) :
    IsPolySeq F (fun n : ℤ ↦ g (n + m)) := by
  intro hs n; rw [iterDiscreteMulDeriv_shift]; exact hg hs (n + m)

/-- Every product of consecutive integers `n * (n - 1)` is divisible by `2`, guarding Euclidean
integer division `(n * (n - 1)) / 2`. -/
theorem two_dvd_mul_sub_one (n : ℤ) : 2 ∣ n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma mul_sub_one_ediv_two_add (n h : ℤ) :
    (n + h) * (n + h - 1) / 2 = n * (n - 1) / 2 + h * n + h * (h - 1) / 2 := by
  obtain ⟨a, ha⟩ := two_dvd_mul_sub_one n; obtain ⟨b, hb⟩ := two_dvd_mul_sub_one h
  have hsum : (n + h) * (n + h - 1) = 2 * (a + h * n + b) := by
    calc (n + h) * (n + h - 1) = n * (n - 1) + 2 * (h * n) + h * (h - 1) := by ring
      _ = 2 * (a + h * n + b) := by rw [ha, hb]; ring
  rw [hsum, ha, hb, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- **Central quadratic binomial polynomiality**: for any group filtration `F` and central
`z ∈ F 2` (`z ∈ Subgroup.center G`), `n ↦ z ^ (n * (n - 1) / 2)` belongs to `Poly(ℤ, F)`. -/
theorem isPolySeq_central_binomial {F : ℕ → Subgroup G} (hF : IsFiltration F) {z : G}
    (hz₂ : z ∈ F 2) (hzc : z ∈ Subgroup.center G) :
    IsPolySeq F (fun n : ℤ ↦ z ^ (n * (n - 1) / 2)) := by
  rintro (_ | ⟨h₁, hs⟩) n
  · rw [List.length_nil, hF.1]; exact Subgroup.mem_top _
  · have hd₁ : discreteMulDeriv h₁ (fun k : ℤ ↦ z ^ (k * (k - 1) / 2)) =
        fun k : ℤ ↦ z ^ (h₁ * k + h₁ * (h₁ - 1) / 2) := by
      ext k; simp only [discreteMulDeriv_apply]
      rw [mul_sub_one_ediv_two_add k h₁, add_assoc, zpow_add]
      have hcomm : z ^ (k * (k - 1) / 2) * z ^ (h₁ * k + h₁ * (h₁ - 1) / 2) =
          z ^ (h₁ * k + h₁ * (h₁ - 1) / 2) * z ^ (k * (k - 1) / 2) :=
        Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hzc ⟨_, rfl⟩) _
      rw [hcomm, mul_inv_cancel_right]
    rw [iterDiscreteMulDeriv_cons, hd₁]
    rcases hs with _ | ⟨h₂, hs⟩
    · exact hF.2.2.1 (by decide : 1 ≤ 2) (zpow_mem hz₂ _)
    · have hd₂ : discreteMulDeriv h₂ (fun k : ℤ ↦ z ^ (h₁ * k + h₁ * (h₁ - 1) / 2)) =
          fun _ : ℤ ↦ z ^ (h₁ * h₂) := by
        ext k; simp only [discreteMulDeriv_apply]
        rw [(by ring : h₁ * (k + h₂) + h₁ * (h₁ - 1) / 2 = h₁ * h₂ + (h₁ * k + h₁ * (h₁ - 1) / 2)),
          zpow_add, mul_inv_cancel_right]
      rw [iterDiscreteMulDeriv_cons, hd₂]
      rcases hs with _ | ⟨h₃, hs⟩
      · exact zpow_mem hz₂ (h₁ * h₂)
      · rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_const, iterDiscreteMulDeriv_one]
        exact one_mem _

private def IsTruncPolySeq (F : ℕ → Subgroup G) (m M : ℕ) (u : ℤ → G) : Prop :=
  ∀ (hs : List ℤ), hs.length ≤ M → ∀ n : ℤ, iterDiscreteMulDeriv hs u n ∈ F (m + hs.length)

private lemma isTruncPolySeq_zero (F : ℕ → Subgroup G) (m : ℕ) (u : ℤ → G) :
    IsTruncPolySeq F m 0 u ↔ ∀ n : ℤ, u n ∈ F m :=
  ⟨fun h n ↦ by simpa using h [] le_rfl n, fun h hs hlen n ↦ by
    rcases hs with _ | _ <;> [simpa using h n; simp at hlen]⟩

private lemma isTruncPolySeq_succ (F : ℕ → Subgroup G) (m M : ℕ) (u : ℤ → G) :
    IsTruncPolySeq F m (M + 1) u ↔
      (∀ n : ℤ, u n ∈ F m) ∧ ∀ h : ℤ, IsTruncPolySeq F (m + 1) M (discreteMulDeriv h u) :=
  ⟨fun hu ↦ ⟨fun n ↦ by simpa using hu [] (Nat.zero_le _) n, fun h hs hlen n ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hu (h :: hs) (Nat.succ_le_succ hlen) n⟩,
    fun ⟨hu0, hud⟩ hs hlen n ↦ by
      rcases hs with _ | ⟨h, hs⟩
      · simpa using hu0 n
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hud h hs (Nat.le_of_succ_le_succ hlen) n⟩

private lemma isTruncPolySeq_of_succ {F : ℕ → Subgroup G} {m M : ℕ} {u : ℤ → G}
    (hu : IsTruncPolySeq F m (M + 1) u) : IsTruncPolySeq F m M u :=
  fun hs hlen n ↦ hu hs (Nat.le_succ_of_le hlen) n

private lemma isTruncPolySeq_mono_weight {F : ℕ → Subgroup G} (hF : IsFiltration F)
    {m₁ m₂ M : ℕ} (hm : m₁ ≤ m₂) {u : ℤ → G} (hu : IsTruncPolySeq F m₂ M u) :
    IsTruncPolySeq F m₁ M u :=
  fun hs hlen n ↦ hF.2.2.1 (Nat.add_le_add_right hm hs.length) (hu hs hlen n)

private lemma isTruncPolySeq_shift {F : ℕ → Subgroup G} {m M : ℕ} {u : ℤ → G}
    (hu : IsTruncPolySeq F m M u) (k : ℤ) : IsTruncPolySeq F m M (fun n ↦ u (n + k)) := by
  intro hs hlen n; rw [iterDiscreteMulDeriv_shift]; exact hu hs hlen (n + k)

private lemma discreteMulDeriv_mul_eq (h : ℤ) (u v : ℤ → G) :
    discreteMulDeriv h (u * v) =
      (fun n ↦ ⁅u (n + h), discreteMulDeriv h v n⁆) * discreteMulDeriv h v *
        discreteMulDeriv h u := by
  ext n; simp only [Pi.mul_apply, discreteMulDeriv_apply, commutatorElement_def]; group

private lemma discreteMulDeriv_inv_eq (h : ℤ) (u : ℤ → G) :
    discreteMulDeriv h u⁻¹ =
      (fun n ↦ ⁅(fun k ↦ u (k + h))⁻¹ n, (discreteMulDeriv h u)⁻¹ n⁆) *
        (discreteMulDeriv h u)⁻¹ := by
  ext n; simp only [Pi.mul_apply, Pi.inv_apply, discreteMulDeriv_apply, commutatorElement_def]
  group

private lemma discreteMulDeriv_commutator_eq (h : ℤ) (u v : ℤ → G) :
    discreteMulDeriv h (fun k ↦ ⁅u k, v k⁆) =
      (fun n ↦ ⁅discreteMulDeriv h u n, ⁅u n, v (n + h)⁆⁆) *
      (fun n ↦ ⁅u n, discreteMulDeriv h v n⁆) *
      (fun n ↦ ⁅discreteMulDeriv h v n, ⁅u n, v n⁆⁆) *
      (fun n ↦ ⁅⁅u n, v n⁆, ⁅discreteMulDeriv h u n, v (n + h)⁆⁆) *
      (fun n ↦ ⁅discreteMulDeriv h u n, v (n + h)⁆) := by
  ext n
  have hu : u (n + h) = discreteMulDeriv h u n * u n := by simp only [discreteMulDeriv_apply]; group
  have hv : v (n + h) = discreteMulDeriv h v n * v n := by simp only [discreteMulDeriv_apply]; group
  simp only [Pi.mul_apply, discreteMulDeriv_apply]; rw [hu, hv]; simp only [commutatorElement_def]
  group

private theorem truncPolySeq_closure {F : ℕ → Subgroup G} (hF : IsFiltration F) :
    ∀ M : ℕ,
      (∀ m : ℕ, IsTruncPolySeq F m M 1 ∧
        (∀ {u v : ℤ → G}, IsTruncPolySeq F m M u → IsTruncPolySeq F m M v →
          IsTruncPolySeq F m M (u * v)) ∧
        (∀ {u : ℤ → G}, IsTruncPolySeq F m M u → IsTruncPolySeq F m M u⁻¹)) ∧
      (∀ m r : ℕ, ∀ {u v : ℤ → G},
        IsTruncPolySeq F m M u → IsTruncPolySeq F r M v →
          IsTruncPolySeq F (m + r) M (fun n ↦ ⁅u n, v n⁆))
  | 0 => ⟨fun m ↦ ⟨(isTruncPolySeq_zero F m 1).mpr fun _ ↦ one_mem _,
      fun hu hv ↦ (isTruncPolySeq_zero F m _).mpr fun n ↦
        mul_mem ((isTruncPolySeq_zero F m _).mp hu n) ((isTruncPolySeq_zero F m _).mp hv n),
      fun hu ↦ (isTruncPolySeq_zero F m _).mpr fun n ↦
        inv_mem ((isTruncPolySeq_zero F m _).mp hu n)⟩,
    fun m r _ _ hu hv ↦ (isTruncPolySeq_zero F (m + r) _).mpr fun n ↦
      hF.2.2.2 m r (Subgroup.commutator_mem_commutator
        ((isTruncPolySeq_zero F m _).mp hu n) ((isTruncPolySeq_zero F r _).mp hv n))⟩
  | M + 1 => by
    obtain ⟨ih_grp, ih_comm⟩ := truncPolySeq_closure hF M
    refine ⟨fun m ↦ ⟨fun hs _ n ↦ by rw [iterDiscreteMulDeriv_one]; exact one_mem _,
      fun {u v} hu hv ↦ ?_, fun {u} hu ↦ ?_⟩, fun m r u v hu hv ↦ ?_⟩
    · have huM := isTruncPolySeq_of_succ hu; rw [isTruncPolySeq_succ] at hu hv ⊢
      refine ⟨fun n ↦ mul_mem (hu.1 n) (hv.1 n), fun h ↦ ?_⟩; rw [discreteMulDeriv_mul_eq]
      have hc := isTruncPolySeq_mono_weight hF (by omega : m + 1 ≤ m + (m + 1))
        (ih_comm m (m + 1) (isTruncPolySeq_shift huM h) (hv.2 h))
      exact (ih_grp (m + 1)).2.1 ((ih_grp (m + 1)).2.1 hc (hv.2 h)) (hu.2 h)
    · have huM := isTruncPolySeq_of_succ hu; rw [isTruncPolySeq_succ] at hu ⊢
      refine ⟨fun n ↦ inv_mem (hu.1 n), fun h ↦ ?_⟩; rw [discreteMulDeriv_inv_eq]
      have hdu_inv := (ih_grp (m + 1)).2.2 (hu.2 h)
      have hc := isTruncPolySeq_mono_weight hF (by omega : m + 1 ≤ m + (m + 1))
        (ih_comm m (m + 1) ((ih_grp m).2.2 (isTruncPolySeq_shift huM h)) hdu_inv)
      exact (ih_grp (m + 1)).2.1 hc hdu_inv
    · have huM := isTruncPolySeq_of_succ hu; have hvM := isTruncPolySeq_of_succ hv
      rw [isTruncPolySeq_succ] at hu hv ⊢
      refine ⟨fun n ↦ hF.2.2.2 m r (Subgroup.commutator_mem_commutator (hu.1 n) (hv.1 n)),
        fun h ↦ ?_⟩
      rw [discreteMulDeriv_commutator_eq]
      have hv_sh := isTruncPolySeq_shift hvM h; have huv := ih_comm m r huM hvM
      have hdu_vsh := ih_comm (m + 1) r (hu.2 h) hv_sh
      have t1 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ (m + 1) + (m + r))
        (ih_comm (m + 1) (m + r) (hu.2 h) (ih_comm m r huM hv_sh))
      have t2 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ m + (r + 1))
        (ih_comm m (r + 1) huM (hv.2 h))
      have t3 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ (r + 1) + (m + r))
        (ih_comm (r + 1) (m + r) (hv.2 h) huv)
      have t4 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ (m + r) + (m + 1 + r))
        (ih_comm (m + r) (m + 1 + r) huv hdu_vsh)
      have t5 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ m + 1 + r) hdu_vsh
      exact (ih_grp (m + r + 1)).2.1 ((ih_grp (m + r + 1)).2.1
        ((ih_grp (m + r + 1)).2.1 ((ih_grp (m + r + 1)).2.1 t1 t2) t3) t4) t5

private lemma isPolySeq_iff_forall_isTruncPolySeq (F : ℕ → Subgroup G) (g : ℤ → G) :
    IsPolySeq F g ↔ ∀ M : ℕ, IsTruncPolySeq F 0 M g :=
  ⟨fun hg _ hs _ n ↦ by simpa using hg hs n, fun h hs n ↦ by simpa using h hs.length hs le_rfl n⟩

/-- **Lazard–Leibniz multiplication closure**: for any group filtration `F` (without assuming
finite degree), `f * g ∈ Poly(ℤ, F)` whenever `f, g ∈ Poly(ℤ, F)`. -/
theorem IsPolySeq.mul {F : ℕ → Subgroup G} (hF : IsFiltration F) {f g : ℤ → G}
    (hf : IsPolySeq F f) (hg : IsPolySeq F g) : IsPolySeq F (f * g) :=
  (isPolySeq_iff_forall_isTruncPolySeq F _).mpr fun M ↦
    ((truncPolySeq_closure hF M).1 0).2.1
      ((isPolySeq_iff_forall_isTruncPolySeq F f).mp hf M)
      ((isPolySeq_iff_forall_isTruncPolySeq F g).mp hg M)

/-- **Lazard–Leibniz inversion closure**: for any group filtration `F` (without assuming finite
degree), `f⁻¹ ∈ Poly(ℤ, F)` whenever `f ∈ Poly(ℤ, F)`. -/
theorem IsPolySeq.inv {F : ℕ → Subgroup G} (hF : IsFiltration F) {f : ℤ → G}
    (hf : IsPolySeq F f) : IsPolySeq F f⁻¹ :=
  (isPolySeq_iff_forall_isTruncPolySeq F _).mpr fun M ↦
    ((truncPolySeq_closure hF M).1 0).2.2 ((isPolySeq_iff_forall_isTruncPolySeq F f).mp hf M)

/-- **Lazard–Leibniz commutator closure**: for any group filtration `F`,
`n ↦ ⁅f n, g n⁆ ∈ Poly(ℤ, F)` whenever `f, g ∈ Poly(ℤ, F)`. -/
theorem IsPolySeq.commutator {F : ℕ → Subgroup G} (hF : IsFiltration F) {f g : ℤ → G}
    (hf : IsPolySeq F f) (hg : IsPolySeq F g) : IsPolySeq F (fun n ↦ ⁅f n, g n⁆) :=
  (isPolySeq_iff_forall_isTruncPolySeq F _).mpr fun M ↦
    (truncPolySeq_closure hF M).2 0 0
      ((isPolySeq_iff_forall_isTruncPolySeq F f).mp hf M)
      ((isPolySeq_iff_forall_isTruncPolySeq F g).mp hg M)

/-- **Lazard–Leibniz subgroup**: for any group filtration `F` on `G`, `Poly(ℤ, F)` is a subgroup
of the pointwise function group `ℤ → G`. -/
def polySeqSubgroup (F : ℕ → Subgroup G) (hF : IsFiltration F) : Subgroup (ℤ → G) :=
  ⟨⟨⟨{g | IsPolySeq F g}, IsPolySeq.mul hF⟩, IsPolySeq.one F⟩, IsPolySeq.inv hF⟩

/-- Definitional unfolding of the carrier set of `Group.polySeqSubgroup`. -/
theorem polySeqSubgroup_def (F : ℕ → Subgroup G) (hF : IsFiltration F) :
    (polySeqSubgroup F hF : Set (ℤ → G)) = {g | IsPolySeq F g} := by rfl

/-- Membership in `Group.polySeqSubgroup F hF` is equivalent to `Group.IsPolySeq F`. -/
@[simp, grind =] theorem mem_polySeqSubgroup_iff {F : ℕ → Subgroup G} (hF : IsFiltration F)
    {g : ℤ → G} : g ∈ polySeqSubgroup F hF ↔ IsPolySeq F g := by rfl

end PolySeq
end Group

/-- A subgroup `Γ ≤ G` of a topological group `G` is a compact `s`-step nilmanifold lattice if `G`
has lower central filtration degree `≤ s` (`G_(s + 1) = ⊥`) and `Γ` is a uniform lattice in `G`. -/
class Subgroup.IsNilmanifoldLattice {G : Type*} [Group G] [TopologicalSpace G]
    (s : ℕ) (Γ : Subgroup G) : Prop extends PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
      Γ where
  /-- Ambient lower central filtration degree `≤ s`. -/
  hasFiltrationDegree : Group.HasFiltrationDegree (Group.lowerCentralFiltration G) s

namespace Subgroup

section NilmanifoldLattice
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Definitional propositional equality unfolding `Subgroup.IsNilmanifoldLattice`. -/
theorem isNilmanifoldLattice_def (s : ℕ) (Γ : Subgroup G) :
    (_root_.Subgroup.IsNilmanifoldLattice s Γ) =
      (Group.HasFiltrationDegree (Group.lowerCentralFiltration G) s ∧
        (_root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ)) :=
  propext ⟨fun h ↦ ⟨h.hasFiltrationDegree, h.toIsUniformLattice⟩,
    fun ⟨hd, hu⟩ ↦ { toIsUniformLattice := hu, hasFiltrationDegree := hd }⟩

/-- Characterization of `Subgroup.IsNilmanifoldLattice` via filtration degree and latticehood. -/
@[simp, grind =] theorem isNilmanifoldLattice_iff (s : ℕ) (Γ : Subgroup G) :
    (_root_.Subgroup.IsNilmanifoldLattice s Γ) ↔
      Group.HasFiltrationDegree (Group.lowerCentralFiltration G) s ∧
        (_root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) :=
  ⟨fun h ↦ ⟨h.hasFiltrationDegree, h.toIsUniformLattice⟩,
    fun ⟨hd, hu⟩ ↦ { toIsUniformLattice := hu, hasFiltrationDegree := hd }⟩

/-- Ambient nilpotency and nilpotency class bound `≤ s` for a group admitting a compact `s`-step
nilmanifold lattice. -/
theorem IsNilmanifoldLattice.isNilpotent_and_nilpotencyClass_le {s : ℕ} (Γ : Subgroup G)
    [h : (_root_.Subgroup.IsNilmanifoldLattice s Γ)] : Group.IsNilpotent G ∧ Group.nilpotencyClass G
      ≤ s :=
  (Group.hasFiltrationDegree_lowerCentralFiltration_iff_isNilpotent s).mp h.hasFiltrationDegree

/-- Every uniform lattice `Γ` in a Hausdorff topological group `G` is closed in `G`. -/
theorem IsUniformLattice.isClosed [IsTopologicalGroup G] [T2Space G] (Γ : Subgroup G)
    [h : (_root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ)] : IsClosed (Γ : Set G)
      :=
  @Subgroup.isClosed_of_discreteTopology G _ _ _ _ Γ h.discreteTopology

/-- For any uniform lattice `Γ` in a Hausdorff topological group `G`, `G ⧸ Γ` is compact
Hausdorff. -/
theorem IsUniformLattice.t2Space_and_compactSpace_quotient [IsTopologicalGroup G] [T2Space G]
    (Γ : Subgroup G) [(_root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ)] : T2Space
      (G ⧸ Γ) ∧ CompactSpace (G ⧸ Γ) :=
  ⟨inferInstance, inferInstance⟩

end NilmanifoldLattice
end Subgroup

namespace QuotientGroup

section Niltranslation
variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Niltranslation** `L_a : G ⧸ Γ ≃ₜ G ⧸ Γ` on `G ⧸ Γ` sending `gΓ` to `(a * g)Γ` (`a • x`),
with explicit continuous inverse `L_{a⁻¹}`. -/
def niltranslation (Γ : Subgroup G) (a : G) : G ⧸ Γ ≃ₜ G ⧸ Γ :=
  ⟨⟨fun x ↦ a • x, fun x ↦ a⁻¹ • x, fun x ↦ inv_smul_smul a x, fun x ↦ smul_inv_smul a x⟩,
    continuous_const_smul a, continuous_const_smul a⁻¹⟩

/-- Definitional unfolding of the underlying map of `QuotientGroup.niltranslation`. -/
theorem niltranslation_def (Γ : Subgroup G) (a : G) :
    (niltranslation Γ a : G ⧸ Γ → G ⧸ Γ) = fun x ↦ a • x := by rfl

/-- Pointwise evaluation of `QuotientGroup.niltranslation`. -/
@[simp, grind =] theorem niltranslation_apply (Γ : Subgroup G) (a : G) (x : G ⧸ Γ) :
    niltranslation Γ a x = a • x := by rfl

/-- Pointwise evaluation of `(QuotientGroup.niltranslation Γ a).symm`. -/
@[simp, grind =] theorem niltranslation_symm_apply (Γ : Subgroup G) (a : G) (x : G ⧸ Γ) :
    (niltranslation Γ a).symm x = a⁻¹ • x := by rfl

/-- The inverse homeomorphism of `niltranslation Γ a` is `niltranslation Γ a⁻¹`. -/
theorem niltranslation_symm (Γ : Subgroup G) (a : G) :
    (niltranslation Γ a).symm = niltranslation Γ a⁻¹ := by ext x; rfl

/-- Niltranslation by the identity element `1 : G` is the identity homeomorphism. -/
@[simp] theorem niltranslation_one (Γ : Subgroup G) : niltranslation Γ (1 : G) = 1 := by
  ext x; simp

/-- Niltranslation is multiplicative in the translating element `a : G`. -/
@[simp] theorem niltranslation_mul (Γ : Subgroup G) (a b : G) :
    niltranslation Γ (a * b) = niltranslation Γ a * niltranslation Γ b := by ext x; simp [mul_smul]

/-- Integer powers `(L_a)^n` in `G ⧸ Γ ≃ₜ G ⧸ Γ` agree with `L_{a^n}`. -/
theorem niltranslation_zpow (Γ : Subgroup G) (a : G) (n : ℤ) :
    (niltranslation Γ a) ^ n = niltranslation Γ (a ^ n) :=
  (({ toFun := niltranslation Γ, map_one' := niltranslation_one Γ,
      map_mul' := niltranslation_mul Γ } : G →* (G ⧸ Γ ≃ₜ G ⧸ Γ)).map_zpow a n).symm

/-- Integer powers of `niltranslation Γ a` act on a coset `gΓ` by left multiplication by `a ^ n`. -/
@[simp, grind =] theorem niltranslation_zpow_mk (Γ : Subgroup G) (a : G) (n : ℤ) (g : G) :
    ((niltranslation Γ a) ^ n) (g : G ⧸ Γ) = ((a ^ n * g : G) : G ⧸ Γ) := by
  rw [niltranslation_zpow, niltranslation_apply]; rfl

/-- Natural-number iterates of `niltranslation Γ a` act on a coset `gΓ` by `a ^ n`. -/
@[simp, grind =] theorem niltranslation_iterate_mk (Γ : Subgroup G) (a : G) (n : ℕ) (g : G) :
    (niltranslation Γ a)^[n] (g : G ⧸ Γ) = ((a ^ n * g : G) : G ⧸ Γ) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, niltranslation_apply]
    change (niltranslation Γ a)^[n] ((a * g : G) : G ⧸ Γ) = ((a ^ (n + 1) * g : G) : G ⧸ Γ)
    rw [ih, ← mul_assoc, ← pow_succ]

end Niltranslation

section NilsequenceBounded
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Boundedness of continuous nilmanifold observables along trajectories**: on any cocompact
coset space `G ⧸ Γ`, for every `F : C(G ⧸ Γ, ℂ)` and `p : ℤ → G`, `n ↦ F (p n • Γ)` is bounded. -/
theorem isBounded_range_nilsequence (Γ : Subgroup G) [Γ.IsCocompact]
    (F : C(G ⧸ Γ, ℂ)) (p : ℤ → G) :
    Bornology.IsBounded (Set.range fun n : ℤ ↦ F (QuotientGroup.mk (s := Γ) (p n))) :=
  (isCompact_range F.continuous).isBounded.subset (Set.range_comp_subset_range _ _)

/-- **Boundedness of continuous polynomial nilsequences**: for every cocompact subgroup `Γ ≤ G`,
filtration `F_G`, `F : C(G ⧸ Γ, ℂ)`, and `p : Group.polySeqSubgroup F_G hF`, `n ↦ F (p(n)Γ)` is
bounded on `ℤ`. -/
theorem isBounded_range_polySeqSubgroup (Γ : Subgroup G) [Γ.IsCocompact]
    {F_G : ℕ → Subgroup G} (hF : Group.IsFiltration F_G) (F : C(G ⧸ Γ, ℂ))
    (p : Group.polySeqSubgroup F_G hF) :
    Bornology.IsBounded (Set.range fun n : ℤ ↦ F (QuotientGroup.mk (s := Γ) (p.val n))) :=
  isBounded_range_nilsequence Γ F p.val

end NilsequenceBounded
end QuotientGroup

namespace TauCeti.HeisenbergGroup

section GroupFiltrationAndOrbits
variable {R : Type*} [Ring R]

/-- Coordinate characterization of the center of `TauCeti.HeisenbergGroup R` over any ring `R`:
`a ∈ Subgroup.center (TauCeti.HeisenbergGroup R)` iff `a.x = 0` and `a.y = 0`. -/
@[simp, grind =] theorem mem_center_iff_xy_eq_zero {a : HeisenbergGroup R} :
    a ∈ Subgroup.center (HeisenbergGroup R) ↔ a.x = 0 ∧ a.y = 0 := by
  rw [center_eq_zAxis, mem_zAxis_iff]

/-- **Center characterization of `TauCeti.HeisenbergGroup R`**: over any ring `R`,
`a ∈ Subgroup.center (TauCeti.HeisenbergGroup R)` iff `a = ⟨0, 0, z⟩` for some `z : R`. -/
@[grind =] theorem mem_center_iff {a : HeisenbergGroup R} :
    a ∈ Subgroup.center (HeisenbergGroup R) ↔ ∃ z : R, a = ⟨0, 0, z⟩ := by
  rw [mem_center_iff_xy_eq_zero]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨a.z, by ext <;> simp [hx, hy]⟩, by rintro ⟨z, rfl⟩; exact ⟨rfl, rfl⟩⟩

/-- **2-step lower central series vanishing** in `TauCeti.HeisenbergGroup R` over any ring `R`. -/
theorem lowerCentralSeries_two_eq_bot :
    (⊤ : Subgroup (HeisenbergGroup R)).lowerCentralSeries 2 = ⊥ :=
  PaperLib.Group.IsTwoStepNilpotent.lowerCentralSeries_two_eq_bot

/-- **2-step filtration degree of `TauCeti.HeisenbergGroup R`**: `Heis_3(R)_(3) = ⊥` over any ring
`R`. -/
theorem hasFiltrationDegree_lowerCentralFiltration :
    Group.HasFiltrationDegree (Group.lowerCentralFiltration (HeisenbergGroup R)) 2 :=
  (Group.hasFiltrationDegree_lowerCentralFiltration_iff 2).mpr lowerCentralSeries_two_eq_bot

/-- **Quadratic Heisenberg orbit formula over rings**: for `a, g₀ : TauCeti.HeisenbergGroup R` and
`n : ℤ`, `a ^ n * g₀` equals
`⟨g₀.x + n • a.x, g₀.y + n • a.y, g₀.z + n • a.z + n • (a.x * g₀.y) +
(n * (n - 1) / 2) • (a.x * a.y)⟩`. -/
theorem zpow_mul_eq (a g₀ : HeisenbergGroup R) (n : ℤ) :
    a ^ n * g₀ = ⟨g₀.x + n • a.x, g₀.y + n • a.y,
      g₀.z + n • a.z + n • (a.x * g₀.y) + (n * (n - 1) / 2) • (a.x * a.y)⟩ := by
  rw [PaperLib.HeisenbergGroup.zpow_mk]
  ext
  · simp only [mul_x]; abel
  · simp only [mul_y]; abel
  · simp only [mul_z, zsmul_eq_mul, mul_assoc]; abel

end GroupFiltrationAndOrbits

section RealNilmanifold

/-- **Quadratic Heisenberg orbit formula over `ℝ`**: for `a = ⟨α, β, γ⟩`, `g₀ = ⟨x₀, y₀, z₀⟩`, and
`n : ℤ`, `a ^ n * g₀` has coordinates `(x₀ + n * α, y₀ + n * β,
z₀ + n * γ + n * α * y₀ + (n * (n - 1) / 2) * (α * β))`. -/
theorem zpow_mul_eq_real (α β γ x₀ y₀ z₀ : ℝ) (n : ℤ) :
    (⟨α, β, γ⟩ : HeisenbergGroup ℝ) ^ n * ⟨x₀, y₀, z₀⟩ =
      ⟨x₀ + n * α, y₀ + n * β,
        z₀ + n * γ + n * α * y₀ + ((n : ℝ) * (n - 1) / 2) * (α * β)⟩ := by
  rw [zpow_mul_eq]; obtain ⟨k, hk⟩ := Group.two_dvd_mul_sub_one n
  have hdiv : ((n * (n - 1) / 2 : ℤ) : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    rw [hk, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hk_real : (n : ℝ) * (n - 1) = 2 * (k : ℝ) := by exact_mod_cast hk
    rw [hk_real]; ring
  ext <;> simp [zsmul_eq_mul, hdiv]
  ring

/-- `Heis_3(ℤ)` (`TauCeti.HeisenbergGroup.intLattice`) is cocompact in `Heis_3(ℝ)`. -/
instance instIsCocompactIntLattice : intLattice.IsCocompact := ⟨inferInstance⟩

/-- `Heis_3(ℤ)` (`TauCeti.HeisenbergGroup.intLattice`) is a discrete cocompact subgroup
(uniform lattice) in `Heis_3(ℝ)`. -/
instance instIsUniformLatticeIntLattice :
    _root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice intLattice := ⟨inferInstance⟩

/-- `Heis_3(ℤ)` (`TauCeti.HeisenbergGroup.intLattice`) is a compact `2`-step nilmanifold lattice
in `Heis_3(ℝ)`. -/
instance instIsNilmanifoldLatticeIntLattice : (_root_.Subgroup.IsNilmanifoldLattice 2 intLattice) :=
  ⟨hasFiltrationDegree_lowerCentralFiltration⟩

end RealNilmanifold
end TauCeti.HeisenbergGroup

namespace AddCircle

section SkewProduct
variable {p : ℝ}

/-- The **2-torus Heisenberg skew-product** homeomorphism
`S_α : AddCircle p × AddCircle p ≃ₜ AddCircle p × AddCircle p` sending `(u, v)` to
`(u + α, v + u)`, with explicit continuous inverse `(u, v) ↦ (u - α, v - u + α)`. -/
def heisenbergSkew (α : AddCircle p) :
    AddCircle p × AddCircle p ≃ₜ AddCircle p × AddCircle p :=
  ⟨⟨fun q ↦ (q.1 + α, q.2 + q.1), fun q ↦ (q.1 - α, q.2 - q.1 + α),
      fun q ↦ by ext <;> dsimp <;> abel, fun q ↦ by ext <;> dsimp <;> abel⟩,
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_fst),
    (continuous_fst.sub continuous_const).prodMk
      ((continuous_snd.sub continuous_fst).add continuous_const)⟩

/-- Definitional unfolding of `AddCircle.heisenbergSkew`. -/
theorem heisenbergSkew_def (α : AddCircle p) :
    (heisenbergSkew α : AddCircle p × AddCircle p → AddCircle p × AddCircle p) =
      fun q ↦ (q.1 + α, q.2 + q.1) := by rfl

/-- Pointwise evaluation of `AddCircle.heisenbergSkew`. -/
@[simp, grind =] theorem heisenbergSkew_apply (α : AddCircle p) (q : AddCircle p × AddCircle p) :
    heisenbergSkew α q = (q.1 + α, q.2 + q.1) := by rfl

/-- Pointwise evaluation of `(AddCircle.heisenbergSkew α).symm`. -/
@[simp, grind =] theorem heisenbergSkew_symm_apply (α : AddCircle p)
    (q : AddCircle p × AddCircle p) : (heisenbergSkew α).symm q = (q.1 - α, q.2 - q.1 + α) := by rfl

/-- **Quadratic binomial iterate formula for `AddCircle.heisenbergSkew`**:
`(heisenbergSkew α)^[n] (u, v) = (u + n • α, v + n • u + Nat.choose n 2 • α)`. -/
@[simp, grind =] theorem heisenbergSkew_iterate_apply (α : AddCircle p) (n : ℕ)
    (u v : AddCircle p) :
    (heisenbergSkew α)^[n] (u, v) = (u + n • α, v + n • u + Nat.choose n 2 • α) := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, heisenbergSkew_apply, ih]
    have hchoose : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
      simpa [Nat.add_comm] using Nat.choose_succ_succ' n 1
    ext <;> dsimp <;> [rw [succ_nsmul]; rw [hchoose, succ_nsmul, smul_add, add_nsmul]] <;> abel

/-- **Haar measure preservation of `AddCircle.heisenbergSkew`**: for `0 < p` and `α : AddCircle p`,
`heisenbergSkew α` preserves `haarAddCircle.prod haarAddCircle`. -/
theorem measurePreserving_heisenbergSkew [Fact (0 < p)] (α : AddCircle p) :
    MeasurePreserving (heisenbergSkew α)
      (haarAddCircle.prod haarAddCircle) (haarAddCircle.prod haarAddCircle) :=
  MeasurePreserving.skew_product (g := fun u v ↦ v + u)
    (measurePreserving_add_right haarAddCircle α) (measurable_snd.add measurable_fst)
    (Filter.Eventually.of_forall fun u ↦ (measurePreserving_add_right haarAddCircle u).map_eq)

end SkewProduct
end AddCircle

namespace Group

/-- Positive and negative `[Nontrivial]` witnesses for `Group.IsFiltration`,
`Group.HasFiltrationDegree`, and `Group.IsPolySeq` on `TauCeti.HeisenbergGroup ℤ` and
`Equiv.Perm (Fin 3)`. -/
theorem exists_nontrivial_filtration_and_polySeq_witnesses :
    Nontrivial (TauCeti.HeisenbergGroup ℤ) ∧
      (∃ F : ℕ → Subgroup (TauCeti.HeisenbergGroup ℤ), IsFiltration F) ∧
      (∃ F : ℕ → Subgroup (TauCeti.HeisenbergGroup ℤ), ¬ IsFiltration F) ∧
      HasFiltrationDegree (lowerCentralFiltration (TauCeti.HeisenbergGroup ℤ)) 2 ∧
      (Nontrivial (Equiv.Perm (Fin 3)) ∧
        ¬ HasFiltrationDegree (lowerCentralFiltration (Equiv.Perm (Fin 3))) 2) ∧
      (∃ g : ℤ → TauCeti.HeisenbergGroup ℤ,
        IsPolySeq (lowerCentralFiltration (TauCeti.HeisenbergGroup ℤ)) g) ∧
      ∃ g : ℤ → TauCeti.HeisenbergGroup ℤ,
        ¬ IsPolySeq (lowerCentralFiltration (TauCeti.HeisenbergGroup ℤ)) g := by
  refine ⟨TauCeti.HeisenbergGroup.equivProd.nontrivial,
    ⟨lowerCentralFiltration _, isFiltration_lowerCentralFiltration _⟩,
    ⟨fun _ ↦ ⊥, fun h ↦ ?_⟩, TauCeti.HeisenbergGroup.hasFiltrationDegree_lowerCentralFiltration,
    ⟨inferInstance, fun h ↦
      PaperLib.Group.not_isNilpotent_perm_fin_three
        ((hasFiltrationDegree_lowerCentralFiltration_iff_isNilpotent 2).mp h).1⟩,
    ⟨fun n : ℤ ↦ (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ (n * (n - 1) / 2),
      isPolySeq_central_binomial (isFiltration_lowerCentralFiltration _)
        (by
          rw [lowerCentralFiltration_two, ← commutator_def,
            TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff]
          exact ⟨rfl, rfl⟩)
        (TauCeti.HeisenbergGroup.mem_center_iff_xy_eq_zero.mpr ⟨rfl, rfl⟩)⟩,
    ⟨fun n : ℤ ↦ if n = 0 then ⟨1, 0, 0⟩ else 1, fun hg ↦ ?_⟩⟩
  · have h1 : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ∈
        (⊥ : Subgroup (TauCeti.HeisenbergGroup ℤ)) :=
      (show (⊥ : Subgroup (TauCeti.HeisenbergGroup ℤ)) = ⊤ from h.1).symm ▸ Subgroup.mem_top _
    exact one_ne_zero (congrArg TauCeti.HeisenbergGroup.x (Subgroup.mem_bot.mp h1))
  · have hmem := hg [1, 1, 1] 0
    have hbot := (hasFiltrationDegree_iff _ 2).mp
      (TauCeti.HeisenbergGroup.hasFiltrationDegree_lowerCentralFiltration (R := ℤ))
    rw [List.length_cons, List.length_cons, List.length_singleton, hbot, Subgroup.mem_bot] at hmem
    have hx := congrArg TauCeti.HeisenbergGroup.x hmem
    simp [iterDiscreteMulDeriv_cons, iterDiscreteMulDeriv_nil, discreteMulDeriv_apply] at hx

end Group

namespace Subgroup

/-- Positive and negative `[Nontrivial]` witnesses for `Subgroup.IsNilmanifoldLattice 2` on
`TauCeti.HeisenbergGroup ℝ`. -/
theorem exists_nontrivial_isNilmanifoldLattice_witnesses :
    Nontrivial (TauCeti.HeisenbergGroup ℝ) ∧
      (∃ Γ : Subgroup (TauCeti.HeisenbergGroup ℝ), (_root_.Subgroup.IsNilmanifoldLattice 2 Γ)) ∧
      (∃ Γ : Subgroup (TauCeti.HeisenbergGroup ℝ), ¬ (_root_.Subgroup.IsNilmanifoldLattice 2 Γ)) :=
        by
  refine ⟨TauCeti.HeisenbergGroup.equivProd.nontrivial,
    ⟨TauCeti.HeisenbergGroup.intLattice, inferInstance⟩, ⟨⊥, fun h ↦ ?_⟩⟩
  have : CompactSpace (TauCeti.HeisenbergGroup ℝ) :=
    Subgroup.isCocompact_bot_iff.mp h.toIsUniformLattice.toIsCocompact
  have : CompactSpace (ℝ × ℝ × ℝ) := TauCeti.HeisenbergGroup.homeomorphProd.compactSpace
  have hc_real : CompactSpace ℝ :=
    (show Function.Surjective (Prod.fst : ℝ × ℝ × ℝ → ℝ) from fun x ↦ ⟨(x, 0, 0), rfl⟩).compactSpace
      continuous_fst
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) hc_real

end Subgroup
