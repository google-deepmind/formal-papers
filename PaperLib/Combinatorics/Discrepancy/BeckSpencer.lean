module

public import Mathlib.InformationTheory.Hamming

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Beck–Spencer Fractional Hypercube Rounding and Distance Avoidance

Given a finite coordinate index type `ι` and binary words `x, y : ι → Fin 2`, the Hamming distance
`hammingDist x y` counts the coordinates on which `x` and `y` disagree. This module develops the
Beck–Spencer fractional hypercube floating-variable rounding method (Beck–Spencer 1983; Alon 1992)
on the canonical continuous unit hypercube `Set.Icc (0 : ι → ℝ) 1` and derives simultaneous Hamming
distance-avoidance theorems over arbitrary finite coordinate index types `[Fintype ι]` as well as
`Fin n`.

Relaxing binary words `y : ι → Fin 2` to fractional points `z ∈ Set.Icc (0 : ι → ℝ) 1` via the real
bit encoding `bitToReal` and the coordinatewise fractional Hamming weight `fracHammingWeight`
defines a real-valued fractional Hamming distance `fracHammingDist x z` whose value at the hypercube
center `fun _ ↦ 1 / 2` equals `(Fintype.card ι : ℝ) / 2` simultaneously for every binary word `x`.
Whenever `z` has `r = #(floatingCoords z) ≥ 1` strictly fractional coordinates in `(0, 1)`,
rank–nullity provides a nonzero perturbation supported on `floatingCoords z` that annihilates the
directional derivatives of `fracHammingDist (x i)` for `i < r - 1` and has nonnegative directional
derivative at `r - 1`. Advancing to the nearest hypercube boundary step `boundaryStep` freezes at
least one floating coordinate into `{0, 1}`. Iterating this step yields an integral word
`y : ι → Fin 2` satisfying both the clamping-free natural-number bound
`(Fintype.card ι + 1) / 2 ≤ hammingDist (x k) y + k` and the exact integer ceiling bound
`⌈(Fintype.card ι : ℝ) / 2⌉ - (k : ℤ) ≤ (hammingDist (x k) y : ℤ)` for all `k : ℕ`, as well as
guarded non-clamping subtraction bounds `b - k.1 ≤ hammingDist (x k) y` for `k : Fin b` whenever
`b ≤ (Fintype.card ι + 1) / 2`.

## Main declarations

- `Discrepancy.bitToReal`, `Discrepancy.fracHammingWeight`, `Discrepancy.fracHammingDist`:
  real `{0, 1}` bit encoding, coordinatewise fractional Hamming weight, and fractional Hamming
  distance on `[Fintype ι]`.
- `Discrepancy.floatingCoords`, `Discrepancy.roundToBit`: finite set `{j : ι | 0 < z j ∧ z j < 1}`
  of floating coordinates and coordinatewise `{0, 1}` rounding on `ι → ℝ`.
- `Discrepancy.card_add_one_div_two_le_hammingDist_add_of_fracHammingDist_ge_half`,
  `Discrepancy.int_ceil_div_two_sub_le_hammingDist_of_fracHammingDist_ge_half`:
  clamping-free `ℕ` additive and `ℤ` ceiling fractional-to-integral Hamming distance comparisons.
- `Discrepancy.floatingConstraintLinearMap`, `Discrepancy.exists_floating_direction`,
  `Discrepancy.extendFromFinset`, `Discrepancy.boundaryStep`,
  `Discrepancy.exists_beck_spencer_rounding_step`: kernel-direction existence, zero-extension,
  hypercube boundary step size, and single floating-variable rounding step.
- `Discrepancy.exists_integral_extension_of_mem_Icc`,
  `Discrepancy.exists_integral_extension_int_ceil_of_mem_Icc`,
  `Discrepancy.exists_hammingDist_add_ge_div_two`,
  `Discrepancy.exists_int_ceil_div_two_sub_le_hammingDist`,
  `Discrepancy.exists_hammingDist_ge_of_le_div_two`,
  `Discrepancy.beck_spencer_hypercube_avoidance_fintype`,
  `Discrepancy.beck_spencer_hypercube_avoidance`: unconditional Beck–Spencer hypercube
  distance-avoidance theorems on `[Fintype ι]` and `Fin n`.
-/

@[expose] public section

namespace Discrepancy

open Finset

section BitAndFractionalHamming

/-- Real encoding of a binary digit $b \in \mathrm{Fin}\, 2$ into $\{0, 1\} \subseteq \mathbb{R}$,
mapping $0$ to $0$ and $1$ to $1$. -/
def bitToReal (b : Fin 2) : ℝ := if b = 0 then 0 else 1

/-- Definitional characterization of `Discrepancy.bitToReal`. -/
theorem bitToReal_def (b : Fin 2) : bitToReal b = if b = 0 then 0 else 1 := rfl

/-- The real bit encoding of `0 : Fin 2` is $0$. -/
@[simp, grind =] theorem bitToReal_zero : bitToReal 0 = 0 := rfl

/-- The real bit encoding of `1 : Fin 2` is $1$. -/
@[simp, grind =] theorem bitToReal_one : bitToReal 1 = 1 := rfl

/-- Every encoded binary digit `bitToReal b` equals $0$ or $1$. -/
theorem bitToReal_eq_zero_or_one (b : Fin 2) : bitToReal b = 0 ∨ bitToReal b = 1 := by
  fin_cases b <;> simp

/-- For every binary digit $b \in \mathrm{Fin}\, 2$, `bitToReal b` is nonnegative. -/
theorem bitToReal_nonneg (b : Fin 2) : 0 ≤ bitToReal b := by fin_cases b <;> simp

/-- For every binary digit $b \in \mathrm{Fin}\, 2$, `bitToReal b` is at most $1$. -/
theorem bitToReal_le_one (b : Fin 2) : bitToReal b ≤ 1 := by fin_cases b <;> simp

/-- Every encoded binary digit `bitToReal b` lies in the unit interval $[0, 1]$. -/
theorem bitToReal_mem_Icc (b : Fin 2) : bitToReal b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bitToReal_nonneg b, bitToReal_le_one b⟩

/-- The real bit encoding `bitToReal` is injective on `Fin 2`. -/
theorem bitToReal_injective : Function.Injective bitToReal := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- For any index type $\iota$ and binary word $y : \iota \to \mathrm{Fin}\, 2$, the coordinatewise
real encoding `fun j ↦ bitToReal (y j)` lies in the unit hypercube $[0, 1]^\iota$. -/
theorem bitToReal_comp_mem_Icc {ι : Type*} (y : ι → Fin 2) :
    (fun j ↦ bitToReal (y j)) ∈ Set.Icc (0 : ι → ℝ) 1 :=
  ⟨fun j ↦ bitToReal_nonneg (y j), fun j ↦ bitToReal_le_one (y j)⟩

/-- For any index type $\iota$, the hypercube center $z_0 = (1/2)_{j \in \iota}$ lies in the unit
hypercube $[0, 1]^\iota$. -/
theorem half_mem_Icc (ι : Type*) :
    (fun _ : ι ↦ (1 / 2 : ℝ)) ∈ Set.Icc (0 : ι → ℝ) 1 :=
  ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- On any nonempty index type $\iota$, the constant vector $(2)_{j \in \iota}$ does not belong to
the unit hypercube $[0, 1]^\iota$. -/
theorem two_notMem_Icc (ι : Type*) [Nonempty ι] :
    (fun _ : ι ↦ (2 : ℝ)) ∉ Set.Icc (0 : ι → ℝ) 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  intro hz
  have hle : (2 : ℝ) ≤ 1 := hz.2 j₀
  norm_num at hle

/-- On any nonempty index type $\iota$, there exists a nonzero vector belonging to the unit
hypercube $[0, 1]^\iota$. -/
theorem exists_ne_zero_mem_Icc (ι : Type*) [Nonempty ι] :
    ∃ z : ι → ℝ, z ≠ 0 ∧ z ∈ Set.Icc (0 : ι → ℝ) 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨fun _ ↦ 1 / 2, fun h ↦ ?_, half_mem_Icc ι⟩
  have h0 := congr_fun h j₀
  norm_num at h0

/-- On any nonempty index type $\iota$, there exists a nonzero vector not belonging to the unit
hypercube $[0, 1]^\iota$. -/
theorem exists_ne_zero_notMem_Icc (ι : Type*) [Nonempty ι] :
    ∃ z : ι → ℝ, z ≠ 0 ∧ z ∉ Set.Icc (0 : ι → ℝ) 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨fun _ ↦ 2, fun h ↦ ?_, two_notMem_Icc ι⟩
  have h0 := congr_fun h j₀
  norm_num at h0

/-- Coordinatewise fractional Hamming weight of $t \in \mathbb{R}$ relative to a binary digit
$b \in \mathrm{Fin}\, 2$, equal to $t$ when $b = 0$ and $1 - t$ when $b = 1$. -/
def fracHammingWeight (b : Fin 2) (t : ℝ) : ℝ := if b = 0 then t else 1 - t

/-- Definitional characterization of `Discrepancy.fracHammingWeight`. -/
theorem fracHammingWeight_def (b : Fin 2) (t : ℝ) :
    fracHammingWeight b t = if b = 0 then t else 1 - t := rfl

/-- At digit `0 : Fin 2`, `Discrepancy.fracHammingWeight 0 t` equals $t$. -/
@[simp, grind =] theorem fracHammingWeight_zero (t : ℝ) : fracHammingWeight 0 t = t := rfl

/-- At digit `1 : Fin 2`, `Discrepancy.fracHammingWeight 1 t` equals $1 - t$. -/
@[simp, grind =] theorem fracHammingWeight_one (t : ℝ) : fracHammingWeight 1 t = 1 - t := rfl

/-- At $t = 1 / 2$, `fracHammingWeight b (1 / 2)` equals $1 / 2$ for every
$b \in \mathrm{Fin}\, 2$. -/
theorem fracHammingWeight_half (b : Fin 2) : fracHammingWeight b (1 / 2) = 1 / 2 := by
  fin_cases b <;> norm_num

/-- For binary digits $a, b \in \mathrm{Fin}\, 2$, `fracHammingWeight a (bitToReal b)` equals $1$
when $a \ne b$ and $0$ when $a = b$. -/
theorem fracHammingWeight_bitToReal (a b : Fin 2) :
    fracHammingWeight a (bitToReal b) = if a ≠ b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp

/-- For any binary digit $b \in \mathrm{Fin}\, 2$, `fracHammingWeight b (bitToReal b)` vanishes. -/
@[simp]
theorem fracHammingWeight_bitToReal_self (b : Fin 2) :
    fracHammingWeight b (bitToReal b) = 0 := by
  fin_cases b <;> simp

/-- For binary digits $a, b \in \mathrm{Fin}\, 2$, `fracHammingWeight a (bitToReal b)` is
nonnegative. -/
theorem fracHammingWeight_bitToReal_nonneg (a b : Fin 2) :
    0 ≤ fracHammingWeight a (bitToReal b) := by
  rw [fracHammingWeight_bitToReal]
  split_ifs <;> norm_num

/-- Affine perturbation identity for `fracHammingWeight`: adding $d$ changes `fracHammingWeight b t`
by $d$ when $b = 0$ and by $-d$ when $b = 1$. -/
theorem fracHammingWeight_add (b : Fin 2) (t d : ℝ) :
    fracHammingWeight b (t + d) =
      fracHammingWeight b t + (if b = 0 then 1 else -1) * d := by
  rw [fracHammingWeight_def, fracHammingWeight_def]
  split_ifs <;> ring

/-- For $t \in [0, 1]$ and $b \in \mathrm{Fin}\, 2$, `fracHammingWeight b t` is nonnegative. -/
theorem fracHammingWeight_nonneg {t : ℝ} (b : Fin 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ fracHammingWeight b t := by
  fin_cases b <;> simp <;> linarith

/-- For $t \in [0, 1]$ and $b \in \mathrm{Fin}\, 2$, `fracHammingWeight b t` is at most $1$. -/
theorem fracHammingWeight_le_one {t : ℝ} (b : Fin 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fracHammingWeight b t ≤ 1 := by
  fin_cases b <;> simp <;> linarith

/-- If $t \in [0, 1]$, then `fracHammingWeight b t` belongs to $[0, 1]$ for every
$b \in \mathrm{Fin}\, 2$. -/
theorem fracHammingWeight_mem_Icc {t : ℝ} (b : Fin 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fracHammingWeight b t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fracHammingWeight_nonneg b ht.1 ht.2, fracHammingWeight_le_one b ht.1 ht.2⟩

/-- For $t \in (0, 1)$ and $b \in \mathrm{Fin}\, 2$, `fracHammingWeight b t` is strictly
positive. -/
theorem fracHammingWeight_pos {t : ℝ} (b : Fin 2) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < fracHammingWeight b t := by
  fin_cases b <;> simp <;> linarith

/-- For $t \in (0, 1)$ and $b \in \mathrm{Fin}\, 2$, `fracHammingWeight b t` is strictly less than
$1$. -/
theorem fracHammingWeight_lt_one {t : ℝ} (b : Fin 2) (ht0 : 0 < t) (ht1 : t < 1) :
    fracHammingWeight b t < 1 := by
  fin_cases b <;> simp <;> linarith

/-- If $t \in (0, 1)$, then `fracHammingWeight b t` belongs to $(0, 1)$ for every
$b \in \mathrm{Fin}\, 2$. -/
theorem fracHammingWeight_mem_Ioo {t : ℝ} (b : Fin 2) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    fracHammingWeight b t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨fracHammingWeight_pos b ht.1 ht.2, fracHammingWeight_lt_one b ht.1 ht.2⟩

/-- Fractional Hamming distance $\sum_{j \in \iota} w_{\mathrm{H}}(x_j, z_j)$ between a binary word
$x : \iota \to \mathrm{Fin}\, 2$ and a real vector $z : \iota \to \mathbb{R}$ over a finite
coordinate index type $\iota$. -/
def fracHammingDist {ι : Type*} [Fintype ι] (x : ι → Fin 2) (z : ι → ℝ) : ℝ :=
  ∑ j : ι, fracHammingWeight (x j) (z j)

/-- Definitional characterization of `Discrepancy.fracHammingDist`. -/
theorem fracHammingDist_def {ι : Type*} [Fintype ι] (x : ι → Fin 2) (z : ι → ℝ) :
    fracHammingDist x z = ∑ j : ι, fracHammingWeight (x j) (z j) := rfl

/-- On an empty coordinate index type $\iota$, `Discrepancy.fracHammingDist` vanishes. -/
@[simp]
theorem fracHammingDist_empty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (x : ι → Fin 2) (z : ι → ℝ) :
    fracHammingDist x z = 0 := by
  simp [fracHammingDist_def]

/-- Reindexing coordinates along an equivalence $e : \iota \simeq \kappa$ preserves
`fracHammingDist`. -/
theorem fracHammingDist_congr_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : κ → Fin 2) (z : κ → ℝ) :
    fracHammingDist (x ∘ e) (z ∘ e) = fracHammingDist x z :=
  Fintype.sum_equiv e (fun j ↦ fracHammingWeight (x (e j)) (z (e j)))
    (fun k ↦ fracHammingWeight (x k) (z k)) fun _ ↦ rfl

/-- At the hypercube center $z_0 = (1/2)_{j \in \iota}$, the fractional Hamming distance to every
binary word $x : \iota \to \mathrm{Fin}\, 2$ equals $|\iota| / 2$. -/
theorem fracHammingDist_half {ι : Type*} [Fintype ι] (x : ι → Fin 2) :
    fracHammingDist x (fun _ ↦ (1 / 2 : ℝ)) = (Fintype.card ι : ℝ) / 2 := by
  simp only [fracHammingDist_def, fracHammingWeight_half, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- On integral vertices encoded via `bitToReal`, `fracHammingDist` coincides with the Hamming
distance `hammingDist`. -/
@[simp]
theorem fracHammingDist_bitToReal {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    fracHammingDist x (fun j ↦ bitToReal (y j)) = (hammingDist x y : ℝ) := by
  simp only [fracHammingDist_def, fracHammingWeight_bitToReal, hammingDist, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Affine linearity of `fracHammingDist` under vector perturbations $z + d$. -/
theorem fracHammingDist_add {ι : Type*} [Fintype ι] (x : ι → Fin 2) (z d : ι → ℝ) :
    fracHammingDist x (z + d) =
      fracHammingDist x z + ∑ j : ι, (if x j = 0 then 1 else -1 : ℝ) * d j := by
  simp only [fracHammingDist_def, Pi.add_apply, fracHammingWeight_add, sum_add_distrib]

/-- For every binary word $x : \iota \to \mathrm{Fin}\, 2$ and unit hypercube point
$z \in [0, 1]^\iota$, `fracHammingDist x z` is nonnegative. -/
theorem fracHammingDist_nonneg {ι : Type*} [Fintype ι] (x : ι → Fin 2) {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) :
    0 ≤ fracHammingDist x z :=
  sum_nonneg fun j _ ↦ fracHammingWeight_nonneg (x j) (hz.1 j) (hz.2 j)

/-- For every binary word $x : \iota \to \mathrm{Fin}\, 2$ and unit hypercube point
$z \in [0, 1]^\iota$, `fracHammingDist x z` is at most $|\iota|$. -/
theorem fracHammingDist_le_card {ι : Type*} [Fintype ι] (x : ι → Fin 2) {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) :
    fracHammingDist x z ≤ Fintype.card ι := by
  rw [fracHammingDist_def]
  calc ∑ j : ι, fracHammingWeight (x j) (z j)
    _ ≤ ∑ _j : ι, (1 : ℝ) :=
        sum_le_sum fun j _ ↦ fracHammingWeight_le_one (x j) (hz.1 j) (hz.2 j)
    _ = Fintype.card ι := by simp

/-- For every binary word $x : \iota \to \mathrm{Fin}\, 2$ and unit hypercube point
$z \in [0, 1]^\iota$, `fracHammingDist x z` lies in $[0, |\iota|]$. -/
theorem fracHammingDist_mem_Icc {ι : Type*} [Fintype ι] (x : ι → Fin 2) {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) :
    fracHammingDist x z ∈ Set.Icc (0 : ℝ) (Fintype.card ι) :=
  ⟨fracHammingDist_nonneg x hz, fracHammingDist_le_card x hz⟩

end BitAndFractionalHamming

section FloatingCoordsAndRounding

/-- Finite set $\{j \in \iota \mid 0 < z_j < 1\}$ of strictly fractional (*floating*) coordinates of
a vector $z : \iota \to \mathbb{R}$ over a finite coordinate index type $\iota$. -/
noncomputable def floatingCoords {ι : Type*} [Fintype ι] (z : ι → ℝ) : Finset ι :=
  have := Classical.decPred fun j : ι ↦ 0 < z j ∧ z j < 1
  univ.filter fun j ↦ 0 < z j ∧ z j < 1

/-- Definitional characterization of `Discrepancy.floatingCoords` as `Finset.univ.filter`. -/
theorem floatingCoords_def {ι : Type*} [Fintype ι] (z : ι → ℝ)
    [DecidablePred fun j : ι ↦ 0 < z j ∧ z j < 1] :
    floatingCoords z = univ.filter fun j ↦ 0 < z j ∧ z j < 1 := by
  ext j
  simp [floatingCoords]

/-- Membership characterization of `Discrepancy.floatingCoords`. -/
@[simp, grind =]
theorem mem_floatingCoords_iff {ι : Type*} [Fintype ι] {z : ι → ℝ} {j : ι} :
    j ∈ floatingCoords z ↔ 0 < z j ∧ z j < 1 := by
  classical
  simp [floatingCoords_def]

/-- At the hypercube center $z_0 = (1/2)_{j \in \iota}$, every coordinate is floating. -/
theorem floatingCoords_half (ι : Type*) [Fintype ι] :
    floatingCoords (fun _ : ι ↦ (1 / 2 : ℝ)) = univ := by
  ext j
  simp only [mem_floatingCoords_iff, mem_univ, iff_true]
  constructor <;> norm_num

/-- At the hypercube center $z_0 = (1/2)_{j \in \iota}$, the number of floating coordinates equals
$|\iota|$. -/
theorem card_floatingCoords_half (ι : Type*) [Fintype ι] :
    #(floatingCoords (fun _ : ι ↦ (1 / 2 : ℝ))) = Fintype.card ι := by
  rw [floatingCoords_half, card_univ]

/-- Every integral vertex encoded via `bitToReal` has no floating coordinates. -/
@[simp]
theorem floatingCoords_bitToReal {ι : Type*} [Fintype ι] (y : ι → Fin 2) :
    floatingCoords (fun j ↦ bitToReal (y j)) = ∅ := by
  ext j
  simp only [mem_floatingCoords_iff, notMem_empty, iff_false, not_and_or, not_lt]
  generalize y j = b
  fin_cases b <;> simp

/-- On any nontrivial finite index type $\iota$, there exists a unit hypercube point
$z \in [0, 1]^\iota$ whose set of floating coordinates is both nonempty and a proper subset of
`Finset.univ`. -/
theorem exists_mem_Icc_floatingCoords_nonempty_and_ne_univ (ι : Type*) [Fintype ι] [Nontrivial ι] :
    ∃ z : ι → ℝ, z ∈ Set.Icc (0 : ι → ℝ) 1 ∧
      (floatingCoords z).Nonempty ∧ floatingCoords z ≠ univ := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let z : ι → ℝ := fun k ↦ if k = i then 1 / 2 else 0
  refine ⟨z, ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨i, ?_⟩, fun huniv ↦ ?_⟩
  · dsimp [z]; split_ifs <;> norm_num
  · dsimp [z]; split_ifs <;> norm_num
  · rw [mem_floatingCoords_iff]; simp [z]; norm_num
  · have hj : j ∈ floatingCoords z := huniv ▸ mem_univ j
    rw [mem_floatingCoords_iff] at hj
    simp [z, hij.symm] at hj

/-- If $z \in [0, 1]^\iota$ and $j \notin \mathrm{floatingCoords}(z)$, then $z_j = 0$ or
$z_j = 1$. -/
theorem eq_zero_or_eq_one_of_notMem_floatingCoords {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) {j : ι} (hj : j ∉ floatingCoords z) :
    z j = 0 ∨ z j = 1 := by
  rw [mem_floatingCoords_iff, not_and_or, not_lt, not_lt] at hj
  rcases hj with hle | hge
  · exact Or.inl (le_antisymm hle (hz.1 j))
  · exact Or.inr (le_antisymm (hz.2 j) hge)

/-- Canonical coordinatewise $\{0, 1\}$-rounding of a vector $z : \iota \to \mathbb{R}$, mapping
coordinate $j$ to $0$ if $z_j = 0$ and to $1$ if $z_j \ne 0$. -/
noncomputable def roundToBit {ι : Type*} (z : ι → ℝ) (j : ι) : Fin 2 :=
  have := Classical.propDecidable (z j = 0)
  if z j = 0 then 0 else 1

/-- Definitional characterization of `Discrepancy.roundToBit`. -/
theorem roundToBit_def {ι : Type*} (z : ι → ℝ) (j : ι) [Decidable (z j = 0)] :
    roundToBit z j = if z j = 0 then 0 else 1 := by dsimp [roundToBit]; congr!

/-- Whenever $z_j = 0$, `Discrepancy.roundToBit z j` equals `0 : Fin 2`. -/
@[simp, grind =]
theorem roundToBit_of_eq_zero {ι : Type*} {z : ι → ℝ} {j : ι} (hz : z j = 0) :
    roundToBit z j = 0 := by
  classical
  simp [roundToBit_def, hz]

/-- Whenever $z_j \ne 0$, `Discrepancy.roundToBit z j` equals `1 : Fin 2`. -/
@[simp, grind =]
theorem roundToBit_of_ne_zero {ι : Type*} {z : ι → ℝ} {j : ι} (hz : z j ≠ 0) :
    roundToBit z j = 1 := by
  classical
  simp [roundToBit_def, hz]

/-- Coordinatewise `Discrepancy.roundToBit` is a left inverse to `Discrepancy.bitToReal`. -/
@[simp]
theorem roundToBit_bitToReal {ι : Type*} (y : ι → Fin 2) (j : ι) :
    roundToBit (fun i ↦ bitToReal (y i)) j = y j := by
  classical
  rw [roundToBit_def]
  generalize y j = b
  fin_cases b <;> simp

/-- For any $z \in [0, 1]^\iota$ and non-floating coordinate $j \notin \mathrm{floatingCoords}(z)$,
encoding `roundToBit z j` via `bitToReal` recovers $z_j$. -/
theorem bitToReal_roundToBit_of_notMem_floatingCoords {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) {j : ι} (hj : j ∉ floatingCoords z) :
    bitToReal (roundToBit z j) = z j := by
  rcases eq_zero_or_eq_one_of_notMem_floatingCoords hz hj with h0 | h1
  · simp [h0]
  · simp [h1]

end FloatingCoordsAndRounding

section FractionalIntegralComparison

private lemma ceil_natCast_div_two (n : ℕ) :
    ⌈(n : ℝ) / 2⌉ = (((n + 1) / 2 : ℕ) : ℤ) := by
  set q : ℕ := (n + 1) / 2
  refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
  · have hnat : 2 * q < n + 2 := by omega
    have hreal : (2 : ℝ) * (q : ℝ) < (n : ℝ) + 2 := by exact_mod_cast hnat
    rw [Int.cast_natCast]
    linarith
  · have hnat : n ≤ 2 * q := by omega
    have hreal : (n : ℝ) ≤ (2 : ℝ) * (q : ℝ) := by exact_mod_cast hnat
    rw [Int.cast_natCast]
    linarith

/-- If $\mathrm{floatingCoords}(z) = \emptyset$ and $y : \iota \to \mathrm{Fin}\, 2$ agrees with
$z$ outside $\mathrm{floatingCoords}(z)$, then `hammingDist x y` equals `fracHammingDist x z`. -/
theorem hammingDist_eq_fracHammingDist_of_floatingCoords_eq_empty {ι : Type*} [Fintype ι]
    (x y : ι → Fin 2) {z : ι → ℝ}
    (hzy : ∀ j ∉ floatingCoords z, z j = bitToReal (y j))
    (hemp : floatingCoords z = ∅) :
    (hammingDist x y : ℝ) = fracHammingDist x z := by
  rw [← fracHammingDist_bitToReal, fracHammingDist_def, fracHammingDist_def]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : j ∉ floatingCoords z := by simp [hemp]
  rw [hzy j hj]

/-- If $\mathrm{floatingCoords}(z)$ is nonempty and $y : \iota \to \mathrm{Fin}\, 2$ agrees with
$z$ outside $\mathrm{floatingCoords}(z)$, then
$\mathrm{fracHammingDist}(x, z) - |\mathrm{floatingCoords}(z)| < \mathrm{hammingDist}(x, y)$. -/
theorem fracHammingDist_sub_card_floatingCoords_lt_hammingDist {ι : Type*} [Fintype ι]
    (x y : ι → Fin 2) {z : ι → ℝ}
    (hzy : ∀ j ∉ floatingCoords z, z j = bitToReal (y j))
    (hne : (floatingCoords z).Nonempty) :
    fracHammingDist x z - (#(floatingCoords z) : ℝ) < (hammingDist x y : ℝ) := by
  classical
  let F := floatingCoords z
  rw [← fracHammingDist_bitToReal]
  have hsplit_z : fracHammingDist x z =
      (∑ j ∈ F, fracHammingWeight (x j) (z j)) +
        ∑ j ∈ Fᶜ, fracHammingWeight (x j) (z j) := by
    simp [fracHammingDist_def, F, sum_add_sum_compl]
  have hsplit_y : fracHammingDist x (fun j ↦ bitToReal (y j)) =
      (∑ j ∈ F, fracHammingWeight (x j) (bitToReal (y j))) +
        ∑ j ∈ Fᶜ, fracHammingWeight (x j) (bitToReal (y j)) := by
    simp [fracHammingDist_def, F, sum_add_sum_compl]
  have hcompl_eq :
      (∑ j ∈ Fᶜ, fracHammingWeight (x j) (z j)) =
        ∑ j ∈ Fᶜ, fracHammingWeight (x j) (bitToReal (y j)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_compl] at hj
    rw [hzy j hj]
  have hcard : (#F : ℝ) = ∑ _j ∈ F, (1 : ℝ) := by simp
  have hF_lt :
      (∑ j ∈ F, (fracHammingWeight (x j) (z j) - 1)) <
        ∑ j ∈ F, fracHammingWeight (x j) (bitToReal (y j)) := by
    refine sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
    obtain ⟨hz0, hz1⟩ := mem_floatingCoords_iff.mp hj
    have hlt1 : fracHammingWeight (x j) (z j) < 1 := fracHammingWeight_lt_one (x j) hz0 hz1
    have hnonneg : 0 ≤ fracHammingWeight (x j) (bitToReal (y j)) :=
      fracHammingWeight_bitToReal_nonneg (x j) (y j)
    linarith
  rw [sum_sub_distrib, ← hcard] at hF_lt
  linarith [hsplit_z, hsplit_y, hcompl_eq, hF_lt]

/-- Clamping-free natural-number comparison: if $y : \iota \to \mathrm{Fin}\, 2$ agrees with $z$
outside $\mathrm{floatingCoords}(z)$, $\mathrm{fracHammingDist}(x, z) \ge |\iota| / 2$, and
$|\mathrm{floatingCoords}(z)| \le k$, then
$\lfloor (|\iota| + 1) / 2 \rfloor \le \mathrm{hammingDist}(x, y) + k$. -/
theorem card_add_one_div_two_le_hammingDist_add_of_fracHammingDist_ge_half
    {ι : Type*} [Fintype ι] {k : ℕ} {x y : ι → Fin 2} {z : ι → ℝ}
    (hzy : ∀ j ∉ floatingCoords z, z j = bitToReal (y j))
    (hdist : (Fintype.card ι : ℝ) / 2 ≤ fracHammingDist x z)
    (hcard : #(floatingCoords z) ≤ k) :
    (Fintype.card ι + 1) / 2 ≤ hammingDist x y + k := by
  by_cases hne : (floatingCoords z).Nonempty
  · have hlt := fracHammingDist_sub_card_floatingCoords_lt_hammingDist x y hzy hne
    have hcard_real : (#(floatingCoords z) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcard
    have hgt : (Fintype.card ι : ℝ) < 2 * ((hammingDist x y : ℝ) + (k : ℝ)) := by linarith
    have hgt_nat : Fintype.card ι < 2 * (hammingDist x y + k) := by exact_mod_cast hgt
    omega
  · rw [not_nonempty_iff_eq_empty] at hne
    have heq := hammingDist_eq_fracHammingDist_of_floatingCoords_eq_empty x y hzy hne
    have hge : (Fintype.card ι : ℝ) ≤ 2 * (hammingDist x y : ℝ) := by linarith
    have hge_nat : Fintype.card ι ≤ 2 * hammingDist x y := by exact_mod_cast hge
    omega

/-- Exact integer ceiling comparison: if $y : \iota \to \mathrm{Fin}\, 2$ agrees with $z$ outside
$\mathrm{floatingCoords}(z)$, $\mathrm{fracHammingDist}(x, z) \ge |\iota| / 2$, and
$|\mathrm{floatingCoords}(z)| \le k$, then
$\lceil |\iota| / 2 \rceil - k \le \mathrm{hammingDist}(x, y)$ in $\mathbb{Z}$. -/
theorem int_ceil_div_two_sub_le_hammingDist_of_fracHammingDist_ge_half
    {ι : Type*} [Fintype ι] {k : ℕ} {x y : ι → Fin 2} {z : ι → ℝ}
    (hzy : ∀ j ∉ floatingCoords z, z j = bitToReal (y j))
    (hdist : (Fintype.card ι : ℝ) / 2 ≤ fracHammingDist x z)
    (hcard : #(floatingCoords z) ≤ k) :
    ⌈(Fintype.card ι : ℝ) / 2⌉ - (k : ℤ) ≤ (hammingDist x y : ℤ) := by
  have hnat := card_add_one_div_two_le_hammingDist_add_of_fracHammingDist_ge_half hzy hdist hcard
  rw [ceil_natCast_div_two]
  omega

end FractionalIntegralComparison

section RoundingStep

/-- Linear map $L_m : (F \to \mathbb{R}) \toₗ[\mathbb{R}] (\mathrm{Fin}\, m \to \mathbb{R})$ sending
a perturbation $d : F \to \mathbb{R}$ on a finite coordinate set $F \subseteq \iota$ to the tuple of
first $m$ directional derivatives of `fracHammingDist (x i)`. -/
def floatingConstraintLinearMap {ι : Type*} (F : Finset ι) (m : ℕ)
    (x : ℕ → ι → Fin 2) : (F → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun d i := ∑ j : F, (if x i.val j.val = 0 then 1 else -1 : ℝ) * d j
  map_add' d₁ d₂ := by ext i; simp [mul_add, sum_add_distrib]
  map_smul' c d := by ext i; simp [mul_sum, mul_left_comm]

/-- Definitional characterization of `Discrepancy.floatingConstraintLinearMap`. -/
theorem floatingConstraintLinearMap_def {ι : Type*} (F : Finset ι) (m : ℕ)
    (x : ℕ → ι → Fin 2) (d : F → ℝ) :
    floatingConstraintLinearMap F m x d =
      fun i : Fin m ↦ ∑ j : F, (if x i.val j.val = 0 then 1 else -1 : ℝ) * d j :=
  rfl

/-- Pointwise evaluation formula for `Discrepancy.floatingConstraintLinearMap`. -/
@[simp, grind =]
theorem floatingConstraintLinearMap_apply {ι : Type*} (F : Finset ι) (m : ℕ)
    (x : ℕ → ι → Fin 2) (d : F → ℝ) (i : Fin m) :
    floatingConstraintLinearMap F m x d i =
      ∑ j : F, (if x i.val j.val = 0 then 1 else -1 : ℝ) * d j :=
  rfl

/-- For any finite coordinate subset $F \subseteq \iota$ of cardinality $r = |F| \ge 1$ and any
sequence of binary words $x : \mathbb{N} \to \iota \to \mathrm{Fin}\, 2$, there exists a nonzero
vector $d : F \to \mathbb{R}$ annihilating the first $r - 1$ directional derivative functionals and
having nonnegative pairing with the $(r - 1)$-st functional. -/
theorem exists_floating_direction {ι : Type*} (F : Finset ι) (hF : 1 ≤ #F)
    (x : ℕ → ι → Fin 2) :
    ∃ d : F → ℝ, d ≠ 0 ∧
      (∀ i < #F - 1, ∑ j : F, (if x i j.val = 0 then 1 else -1 : ℝ) * d j = 0) ∧
      0 ≤ ∑ j : F, (if x (#F - 1) j.val = 0 then 1 else -1 : ℝ) * d j := by
  let L := floatingConstraintLinearMap F (#F - 1) x
  have hfinrank : Module.finrank ℝ (Fin (#F - 1) → ℝ) < Module.finrank ℝ (F → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfinrank
  obtain ⟨d₀, hd₀_ker, hd₀_ne⟩ := (Submodule.ne_bot_iff (LinearMap.ker L)).mp hker
  rw [LinearMap.mem_ker] at hd₀_ker
  have hd₀_orth : ∀ i < #F - 1,
      ∑ j : F, (if x i j.val = 0 then 1 else -1 : ℝ) * d₀ j = 0 := by
    intro i hi
    have hi_eq := congr_fun hd₀_ker ⟨i, hi⟩
    rwa [← floatingConstraintLinearMap_apply F (#F - 1) x d₀ ⟨i, hi⟩]
  let S : (F → ℝ) → ℝ := fun d ↦ ∑ j : F, (if x (#F - 1) j.val = 0 then 1 else -1 : ℝ) * d j
  by_cases hS : 0 ≤ S d₀
  · exact ⟨d₀, hd₀_ne, hd₀_orth, hS⟩
  · refine ⟨-d₀, neg_ne_zero.mpr hd₀_ne, fun i hi ↦ ?_, ?_⟩
    · simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hd₀_orth i hi, neg_zero]
    · have hS_neg : S (-d₀) = -S d₀ := by
        simp only [S, Pi.neg_apply, mul_neg, sum_neg_distrib]
      linarith

/-- Zero-extension of a vector $d : F \to \mathbb{R}$ supported on $F \subseteq \iota$ to the full
coordinate space $\iota \to \mathbb{R}$. -/
noncomputable def extendFromFinset {ι : Type*} (F : Finset ι) (d : F → ℝ) (j : ι) : ℝ :=
  have := Classical.propDecidable (j ∈ F)
  if hj : j ∈ F then d ⟨j, hj⟩ else 0

/-- Definitional characterization of `Discrepancy.extendFromFinset`. -/
theorem extendFromFinset_def {ι : Type*} (F : Finset ι) (d : F → ℝ) (j : ι)
    [Decidable (j ∈ F)] :
    extendFromFinset F d j = if hj : j ∈ F then d ⟨j, hj⟩ else 0 := by
  dsimp [extendFromFinset]; congr!

/-- On a coordinate $j \in F$, `Discrepancy.extendFromFinset F d j` evaluates to $d_j$. -/
@[simp, grind =]
theorem extendFromFinset_of_mem {ι : Type*} {F : Finset ι} (d : F → ℝ) {j : ι} (hj : j ∈ F) :
    extendFromFinset F d j = d ⟨j, hj⟩ := by
  classical
  simp [extendFromFinset_def, hj]

/-- Outside $F$, `Discrepancy.extendFromFinset F d` vanishes. -/
@[simp, grind =]
theorem extendFromFinset_of_notMem {ι : Type*} {F : Finset ι} (d : F → ℝ) {j : ι} (hj : j ∉ F) :
    extendFromFinset F d j = 0 := by
  classical
  simp [extendFromFinset_def, hj]

/-- Extending the zero vector on $F$ by zero yields the zero vector on $\iota$. -/
@[simp]
theorem extendFromFinset_zero {ι : Type*} (F : Finset ι) :
    extendFromFinset F (0 : F → ℝ) = 0 := by
  ext j
  by_cases hj : j ∈ F <;> simp [hj]

/-- Pairing any weight vector $w : \iota \to \mathbb{R}$ against `extendFromFinset F d` over a
finite index type $\iota$ reduces to the sum over $F$. -/
theorem sum_mul_extendFromFinset {ι : Type*} [Fintype ι] (F : Finset ι) (w : ι → ℝ)
    (d : F → ℝ) :
    (∑ j : ι, w j * extendFromFinset F d j) = ∑ j : F, w j.val * d j := by
  classical
  rw [← sum_subset (subset_univ F)]
  · rw [← sum_coe_sort F]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [extendFromFinset_of_mem d j.property]
  · intro j _ hj
    rw [extendFromFinset_of_notMem d hj, mul_zero]

/-- Step size along direction $\delta \in \mathbb{R}$ from $u \in (0, 1)$ to the boundary
$\{0, 1\}$, defined as $(1 - u) / \delta$ when $\delta > 0$, $-u / \delta$ when $\delta < 0$, and
$0$ when $\delta = 0$. -/
noncomputable def boundaryStep (u δ : ℝ) : ℝ :=
  have := Classical.propDecidable (0 < δ)
  have := Classical.propDecidable (δ < 0)
  if 0 < δ then (1 - u) / δ else if δ < 0 then -u / δ else 0

/-- Definitional characterization of `Discrepancy.boundaryStep`. -/
theorem boundaryStep_def (u δ : ℝ) [Decidable (0 < δ)] [Decidable (δ < 0)] :
    boundaryStep u δ = if 0 < δ then (1 - u) / δ else if δ < 0 then -u / δ else 0 := by
  dsimp [boundaryStep]; congr!

/-- For $\delta > 0$, `boundaryStep u δ` equals $(1 - u) / \delta$. -/
theorem boundaryStep_of_pos (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    boundaryStep u δ = (1 - u) / δ := by
  classical
  simp [boundaryStep_def, hδ]

/-- For $\delta < 0$, `boundaryStep u δ` equals $-u / \delta$. -/
theorem boundaryStep_of_neg (u : ℝ) {δ : ℝ} (hδ : δ < 0) :
    boundaryStep u δ = -u / δ := by
  classical
  simp [boundaryStep_def, not_lt_of_gt hδ, hδ]

/-- Along the zero direction $\delta = 0$, `Discrepancy.boundaryStep u 0` equals $0$. -/
@[simp, grind =]
theorem boundaryStep_zero_right (u : ℝ) : boundaryStep u 0 = 0 := by
  classical
  simp [boundaryStep_def]

/-- For $u \in (0, 1)$ and $\delta \ne 0$, the boundary step size `boundaryStep u δ` is strictly
positive. -/
theorem boundaryStep_pos {u δ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hδ : δ ≠ 0) :
    0 < boundaryStep u δ := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · rw [boundaryStep_of_neg u hneg]
    exact div_pos_of_neg_of_neg (by linarith) hneg
  · exact (hδ rfl).elim
  · rw [boundaryStep_of_pos u hpos]
    exact div_pos (by linarith) hpos

/-- If $u \in [0, 1]$ and $0 \le t \le \mathrm{boundaryStep}(u, \delta)$, then $u + t \delta$
remains in $[0, 1]$. -/
theorem mem_Icc_of_le_boundaryStep {u δ t : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht0 : 0 ≤ t) (ht : t ≤ boundaryStep u δ) :
    u + t * δ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · rw [boundaryStep_of_neg u hneg] at ht
    have hneg_pos : 0 < -δ := neg_pos.mpr hneg
    have ht' : t ≤ u / (-δ) := by convert ht using 1; ring
    have hmul : t * (-δ) ≤ u := (le_div_iff₀ hneg_pos).mp ht'
    have hnonpos : t * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hneg.le
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · simpa using hu
  · rw [boundaryStep_of_pos u hpos] at ht
    have hmul : t * δ ≤ 1 - u := (le_div_iff₀ hpos).mp ht
    have hnonneg : 0 ≤ t * δ := mul_nonneg ht0 hpos.le
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- At $t = \mathrm{boundaryStep}(u, \delta)$ for $\delta \ne 0$, the perturbed coordinate
$u + t \delta$ hits $0$ or $1$. -/
theorem eq_zero_or_eq_one_of_eq_boundaryStep (u : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    u + boundaryStep u δ * δ = 0 ∨ u + boundaryStep u δ * δ = 1 := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · rw [boundaryStep_of_neg u hneg, div_mul_cancel₀ _ hneg.ne]
    exact Or.inl (by ring)
  · exact (hδ rfl).elim
  · rw [boundaryStep_of_pos u hpos, div_mul_cancel₀ _ hpos.ne']
    exact Or.inr (by ring)

/-- **Beck–Spencer Floating-Variable Rounding Step**: for any unit hypercube point
$z \in [0, 1]^\iota$ with $r = |\mathrm{floatingCoords}(z)| \ge 1$ and any sequence of binary words
$x : \mathbb{N} \to \iota \to \mathrm{Fin}\, 2$, there exists a unit hypercube point
$z' \in [0, 1]^\iota$ agreeing with $z$ outside $\mathrm{floatingCoords}(z)$ such that
$\mathrm{floatingCoords}(z') \subsetneq \mathrm{floatingCoords}(z)$,
$\mathrm{fracHammingDist}(x_i, z') = \mathrm{fracHammingDist}(x_i, z)$ for all $i < r - 1$, and
$\mathrm{fracHammingDist}(x_{r-1}, z) \le \mathrm{fracHammingDist}(x_{r-1}, z')$. -/
theorem exists_beck_spencer_rounding_step {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) (hF : 1 ≤ #(floatingCoords z))
    (x : ℕ → ι → Fin 2) :
    ∃ z' : ι → ℝ, z' ∈ Set.Icc (0 : ι → ℝ) 1 ∧
      (∀ j ∉ floatingCoords z, z' j = z j) ∧
      floatingCoords z' ⊂ floatingCoords z ∧
      (∀ i < #(floatingCoords z) - 1,
        fracHammingDist (x i) z' = fracHammingDist (x i) z) ∧
      fracHammingDist (x (#(floatingCoords z) - 1)) z ≤
        fracHammingDist (x (#(floatingCoords z) - 1)) z' := by
  classical
  let F := floatingCoords z
  obtain ⟨d, hd_ne, hd_orth, hd_last⟩ := exists_floating_direction F hF x
  let dExt : ι → ℝ := extendFromFinset F d
  have hexists_supp : ∃ j ∈ F, dExt j ≠ 0 := by
    by_contra! hall
    apply hd_ne
    ext ⟨j, hj⟩
    simpa [dExt, extendFromFinset_of_mem d hj] using hall j hj
  let S : Finset ι := F.filter fun j ↦ dExt j ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hjF, hdj⟩ := hexists_supp
    exact ⟨j, mem_filter.mpr ⟨hjF, hdj⟩⟩
  let tStar : ℝ := S.inf' hS_ne fun j ↦ boundaryStep (z j) (dExt j)
  have htStar_pos : 0 < tStar := by
    rw [lt_inf'_iff]
    intro j hjS
    obtain ⟨hjF, hdj⟩ := mem_filter.mp hjS
    obtain ⟨hz0, hz1⟩ := mem_floatingCoords_iff.mp hjF
    exact boundaryStep_pos hz0 hz1 hdj
  let z' : ι → ℝ := z + fun j ↦ tStar * dExt j
  have hz'_mem_at : ∀ j : ι, z' j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    by_cases hjS : j ∈ S
    · have ht_le : tStar ≤ boundaryStep (z j) (dExt j) :=
        inf'_le (fun k ↦ boundaryStep (z k) (dExt k)) hjS
      exact mem_Icc_of_le_boundaryStep ⟨hz.1 j, hz.2 j⟩ htStar_pos.le ht_le
    · have hdj : dExt j = 0 := by
        by_cases hjF : j ∈ F
        · exact not_not.mp fun hne ↦ hjS (mem_filter.mpr ⟨hjF, hne⟩)
        · exact extendFromFinset_of_notMem d hjF
      simpa [z', hdj] using ⟨hz.1 j, hz.2 j⟩
  have hz'_cube : z' ∈ Set.Icc (0 : ι → ℝ) 1 :=
    ⟨fun j ↦ (hz'_mem_at j).1, fun j ↦ (hz'_mem_at j).2⟩
  have hz'_fixed : ∀ j ∉ F, z' j = z j := by
    intro j hjF
    simp [z', dExt, extendFromFinset_of_notMem d hjF]
  have hz'_sub : floatingCoords z' ⊆ F := by
    intro j hj'
    by_contra hjF
    have heq := hz'_fixed j hjF
    rw [mem_floatingCoords_iff, heq] at hj'
    exact hjF (mem_floatingCoords_iff.mpr hj')
  obtain ⟨jStar, hjStarS, hjStar_eq⟩ :=
    exists_mem_eq_inf' hS_ne fun j ↦ boundaryStep (z j) (dExt j)
  have hjStarF : jStar ∈ F := (mem_filter.mp hjStarS).1
  have hjStar_ne : dExt jStar ≠ 0 := (mem_filter.mp hjStarS).2
  have hjStar_notMem : jStar ∉ floatingCoords z' := by
    rw [mem_floatingCoords_iff]
    have hbd := eq_zero_or_eq_one_of_eq_boundaryStep (z jStar) hjStar_ne
    have hz'j : z' jStar = z jStar + boundaryStep (z jStar) (dExt jStar) * dExt jStar := by
      dsimp [z', tStar]
      rw [hjStar_eq]
    rcases hbd with h0 | h1 <;> rw [hz'j]
    · rw [h0]; simp
    · rw [h1]; simp
  have hz'_ssub : floatingCoords z' ⊂ F :=
    ssubset_iff_of_subset hz'_sub |>.mpr ⟨jStar, hjStarF, hjStar_notMem⟩
  have hdist_step : ∀ k : ℕ,
      fracHammingDist (x k) z' =
        fracHammingDist (x k) z +
          tStar * ∑ j : F, (if x k j.val = 0 then 1 else -1 : ℝ) * d j := by
    intro k
    rw [fracHammingDist_add]
    congr 1
    have hmul :
        (∑ j : ι, (if x k j = 0 then 1 else -1 : ℝ) * (tStar * dExt j)) =
          tStar * ∑ j : ι, (if x k j = 0 then 1 else -1 : ℝ) * dExt j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [hmul, sum_mul_extendFromFinset]
  refine ⟨z', hz'_cube, hz'_fixed, hz'_ssub, fun i hi ↦ ?_, ?_⟩
  · rw [hdist_step i, hd_orth i hi, mul_zero, add_zero]
  · rw [hdist_step (#F - 1)]
    have hnonneg : 0 ≤ tStar * ∑ j : F, (if x (#F - 1) j.val = 0 then 1 else -1 : ℝ) * d j :=
      mul_nonneg htStar_pos.le hd_last
    linarith

end RoundingStep

section DistanceAvoidance

private lemma exists_integral_extension_aux {ι : Type*} [Fintype ι] :
    ∀ (m : ℕ) {z : ι → ℝ}, z ∈ Set.Icc (0 : ι → ℝ) 1 → #(floatingCoords z) ≤ m →
      ∀ (x : ℕ → ι → Fin 2),
        ∃ y : ι → Fin 2,
          (∀ j ∉ floatingCoords z, z j = bitToReal (y j)) ∧
          ∀ k < #(floatingCoords z),
            (Fintype.card ι : ℝ) / 2 ≤ fracHammingDist (x k) z →
              (Fintype.card ι + 1) / 2 ≤ hammingDist (x k) y + k
  | 0, z, hz, hm, _ => by
    refine ⟨roundToBit z, fun j hj ↦ (bitToReal_roundToBit_of_notMem_floatingCoords hz hj).symm,
      fun k hk _ ↦ ?_⟩
    omega
  | m + 1, z, hz, hm, x => by
    by_cases hF0 : #(floatingCoords z) = 0
    · refine ⟨roundToBit z, fun j hj ↦ (bitToReal_roundToBit_of_notMem_floatingCoords hz hj).symm,
        fun k hk _ ↦ ?_⟩
      omega
    · have hF1 : 1 ≤ #(floatingCoords z) := Nat.one_le_iff_ne_zero.mpr hF0
      obtain ⟨z', hz', hz'_fixed, hz'_ssub, hz'_eq, hz'_le⟩ :=
        exists_beck_spencer_rounding_step hz hF1 x
      have hcard_lt : #(floatingCoords z') < #(floatingCoords z) := card_lt_card hz'_ssub
      have hcard_le : #(floatingCoords z') ≤ m := by omega
      obtain ⟨y, hy_fixed, hy_dist⟩ := exists_integral_extension_aux m hz' hcard_le x
      refine ⟨y, fun j hj ↦ ?_, fun k hk hdist_z ↦ ?_⟩
      · have hj' : j ∉ floatingCoords z' := fun hmem ↦ hj (hz'_ssub.subset hmem)
        rw [← hz'_fixed j hj, hy_fixed j hj']
      · have hdist_z' : (Fintype.card ι : ℝ) / 2 ≤ fracHammingDist (x k) z' := by
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hk_lt | rfl
          · rw [hz'_eq k hk_lt]
            exact hdist_z
          · exact hdist_z.trans hz'_le
        by_cases hk' : k < #(floatingCoords z')
        · exact hy_dist k hk' hdist_z'
        · exact card_add_one_div_two_le_hammingDist_add_of_fracHammingDist_ge_half hy_fixed
            hdist_z' (not_lt.mp hk')

/-- **Beck–Spencer Inductive Integral Extension (Additive `ℕ` Form)**: for any finite coordinate
index type $\iota$, unit hypercube point $z \in [0, 1]^\iota$, and sequence of binary words
$x : \mathbb{N} \to \iota \to \mathrm{Fin}\, 2$, there exists a binary word
$y : \iota \to \mathrm{Fin}\, 2$ agreeing with $z$ outside $\mathrm{floatingCoords}(z)$ such that
$\lfloor (|\iota| + 1) / 2 \rfloor \le \mathrm{hammingDist}(x_k, y) + k$ for every
$k < |\mathrm{floatingCoords}(z)|$ with $\mathrm{fracHammingDist}(x_k, z) \ge |\iota| / 2$. -/
theorem exists_integral_extension_of_mem_Icc {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) (x : ℕ → ι → Fin 2) :
    ∃ y : ι → Fin 2,
      (∀ j ∉ floatingCoords z, z j = bitToReal (y j)) ∧
      ∀ k < #(floatingCoords z),
        (Fintype.card ι : ℝ) / 2 ≤ fracHammingDist (x k) z →
          (Fintype.card ι + 1) / 2 ≤ hammingDist (x k) y + k :=
  exists_integral_extension_aux #(floatingCoords z) hz le_rfl x

/-- **Beck–Spencer Inductive Integral Extension (Exact `ℤ` Ceiling Form)**: for any finite
coordinate index type $\iota$, unit hypercube point $z \in [0, 1]^\iota$, and sequence of binary
words $x : \mathbb{N} \to \iota \to \mathrm{Fin}\, 2$, there exists a binary word
$y : \iota \to \mathrm{Fin}\, 2$ agreeing with $z$ outside $\mathrm{floatingCoords}(z)$ such that
$\lceil |\iota| / 2 \rceil - k \le \mathrm{hammingDist}(x_k, y)$ in $\mathbb{Z}$ for every
$k < |\mathrm{floatingCoords}(z)|$ with $\mathrm{fracHammingDist}(x_k, z) \ge |\iota| / 2$. -/
theorem exists_integral_extension_int_ceil_of_mem_Icc {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : z ∈ Set.Icc (0 : ι → ℝ) 1) (x : ℕ → ι → Fin 2) :
    ∃ y : ι → Fin 2,
      (∀ j ∉ floatingCoords z, z j = bitToReal (y j)) ∧
      ∀ k < #(floatingCoords z),
        (Fintype.card ι : ℝ) / 2 ≤ fracHammingDist (x k) z →
          ⌈(Fintype.card ι : ℝ) / 2⌉ - (k : ℤ) ≤ (hammingDist (x k) y : ℤ) := by
  obtain ⟨y, hy_fixed, hy_dist⟩ := exists_integral_extension_of_mem_Icc hz x
  refine ⟨y, hy_fixed, fun k hk hdist ↦ ?_⟩
  have hnat := hy_dist k hk hdist
  rw [ceil_natCast_div_two]
  omega

/-- **Beck–Spencer Hypercube Distance-Avoidance Theorem (Clamping-Free Additive `ℕ` Form)**: for
every finite coordinate index type $\iota$ and every sequence of binary words
$x : \mathbb{N} \to \iota \to \mathrm{Fin}\, 2$, there exists a binary word
$y : \iota \to \mathrm{Fin}\, 2$ such that
$\lfloor (|\iota| + 1) / 2 \rfloor \le \mathrm{hammingDist}(x_k, y) + k$ for all
$k \in \mathbb{N}$. -/
theorem exists_hammingDist_add_ge_div_two (ι : Type*) [Fintype ι] (x : ℕ → ι → Fin 2) :
    ∃ y : ι → Fin 2, ∀ k : ℕ, (Fintype.card ι + 1) / 2 ≤ hammingDist (x k) y + k := by
  obtain ⟨y, _, hy⟩ := exists_integral_extension_of_mem_Icc (half_mem_Icc ι) x
  rw [card_floatingCoords_half] at hy
  refine ⟨y, fun k ↦ ?_⟩
  by_cases hk : k < Fintype.card ι
  · exact hy k hk (fracHammingDist_half (x k)).symm.le
  · omega

/-- **Beck–Spencer Hypercube Distance-Avoidance Theorem (Exact `ℤ` Ceiling Form)**: for every
finite coordinate index type $\iota$ and every sequence of binary words
$x : \mathbb{N} \to \iota \to \mathrm{Fin}\, 2$, there exists a binary word
$y : \iota \to \mathrm{Fin}\, 2$ such that
$\lceil |\iota| / 2 \rceil - k \le \mathrm{hammingDist}(x_k, y)$ in $\mathbb{Z}$ for all
$k \in \mathbb{N}$. -/
theorem exists_int_ceil_div_two_sub_le_hammingDist (ι : Type*) [Fintype ι]
    (x : ℕ → ι → Fin 2) :
    ∃ y : ι → Fin 2,
      ∀ k : ℕ, ⌈(Fintype.card ι : ℝ) / 2⌉ - (k : ℤ) ≤ (hammingDist (x k) y : ℤ) := by
  obtain ⟨y, hy⟩ := exists_hammingDist_add_ge_div_two ι x
  refine ⟨y, fun k ↦ ?_⟩
  have hnat := hy k
  rw [ceil_natCast_div_two]
  omega

/-- **Beck–Spencer Hypercube Distance-Avoidance Theorem (Bounded Tuple Form)**: for every finite
coordinate index type $\iota$, bound $b \le \lfloor (|\iota| + 1) / 2 \rfloor$, and family of
centers $x : \mathrm{Fin}\, b \to \iota \to \mathrm{Fin}\, 2$, there exists a binary word
$y : \iota \to \mathrm{Fin}\, 2$ such that $b - k \le \mathrm{hammingDist}(x_k, y)$ for all
$k \in \mathrm{Fin}\, b$. -/
theorem exists_hammingDist_ge_of_le_div_two {ι : Type*} [Fintype ι] {b : ℕ}
    (hb : b ≤ (Fintype.card ι + 1) / 2) (x : Fin b → ι → Fin 2) :
    ∃ y : ι → Fin 2, ∀ k : Fin b, b - k.val ≤ hammingDist (x k) y := by
  let xSeq : ℕ → ι → Fin 2 := fun k ↦ if hk : k < b then x ⟨k, hk⟩ else 0
  obtain ⟨y, hy⟩ := exists_hammingDist_add_ge_div_two ι xSeq
  refine ⟨y, fun k ↦ ?_⟩
  have hxk : xSeq k.val = x k := by simp [xSeq, k.isLt]
  have hle : b ≤ hammingDist (x k) y + k.val := hxk ▸ hb.trans (hy k.val)
  exact Nat.sub_le_of_le_add hle

/-- **Unconditional Beck–Spencer Hypercube Distance-Avoidance Theorem (`[Fintype ι]` Form)**: for
every finite coordinate index type $\iota$ and every family of
$b = \lfloor (|\iota| + 1) / 2 \rfloor = \lceil |\iota| / 2 \rceil$ centers
$x : \mathrm{Fin}\, ((|\iota| + 1) / 2) \to \iota \to \mathrm{Fin}\, 2$, there exists a binary word
$y : \iota \to \mathrm{Fin}\, 2$ such that
$\lfloor (|\iota| + 1) / 2 \rfloor - k \le \mathrm{hammingDist}(x_k, y)$ for all
$k \in \mathrm{Fin}\, ((|\iota| + 1) / 2)$. -/
theorem beck_spencer_hypercube_avoidance_fintype (ι : Type*) [Fintype ι]
    (x : Fin ((Fintype.card ι + 1) / 2) → ι → Fin 2) :
    ∃ y : ι → Fin 2,
      ∀ k : Fin ((Fintype.card ι + 1) / 2),
        (Fintype.card ι + 1) / 2 - k.val ≤ hammingDist (x k) y :=
  exists_hammingDist_ge_of_le_div_two le_rfl x

/-- Specialization of `Discrepancy.exists_hammingDist_add_ge_div_two` to the standard hypercube
`Fin n → Fin 2`. -/
theorem exists_hammingDist_add_ge_div_two_fin (n : ℕ) (x : ℕ → Fin n → Fin 2) :
    ∃ y : Fin n → Fin 2, ∀ k : ℕ, (n + 1) / 2 ≤ hammingDist (x k) y + k := by
  simpa [Fintype.card_fin] using exists_hammingDist_add_ge_div_two (Fin n) x

/-- Specialization of `Discrepancy.exists_int_ceil_div_two_sub_le_hammingDist` to the standard
hypercube `Fin n → Fin 2`. -/
theorem exists_int_ceil_div_two_sub_le_hammingDist_fin (n : ℕ) (x : ℕ → Fin n → Fin 2) :
    ∃ y : Fin n → Fin 2,
      ∀ k : ℕ, ⌈(n : ℝ) / 2⌉ - (k : ℤ) ≤ (hammingDist (x k) y : ℤ) := by
  simpa [Fintype.card_fin] using exists_int_ceil_div_two_sub_le_hammingDist (Fin n) x

/-- Specialization of `Discrepancy.exists_hammingDist_ge_of_le_div_two` to the standard hypercube
`Fin n → Fin 2`. -/
theorem exists_hammingDist_ge_of_le_div_two_fin (n : ℕ) {b : ℕ} (hb : b ≤ (n + 1) / 2)
    (x : Fin b → Fin n → Fin 2) :
    ∃ y : Fin n → Fin 2, ∀ k : Fin b, b - k.val ≤ hammingDist (x k) y :=
  exists_hammingDist_ge_of_le_div_two (by simpa [Fintype.card_fin] using hb) x

/-- **Unconditional Beck–Spencer Hypercube Distance-Avoidance Theorem (`Fin n` Form)**: for every
dimension $n \in \mathbb{N}$ and every family of $\lfloor (n + 1) / 2 \rfloor = \lceil n / 2 \rceil$
centers $x : \mathrm{Fin}\, ((n + 1) / 2) \to \mathrm{Fin}\, n \to \mathrm{Fin}\, 2$, there exists a
binary word $y : \mathrm{Fin}\, n \to \mathrm{Fin}\, 2$ outside every Hamming ball of radius
$\lfloor (n + 1) / 2 \rfloor - 1 - k$ around $x_k$, i.e. satisfying
$(n + 1) / 2 - k \le \mathrm{hammingDist}(x_k, y)$ for all $k \in \mathrm{Fin}\, ((n + 1) / 2)$. -/
theorem beck_spencer_hypercube_avoidance (n : ℕ)
    (x : Fin ((n + 1) / 2) → Fin n → Fin 2) :
    ∃ y : Fin n → Fin 2,
      ∀ k : Fin ((n + 1) / 2), (n + 1) / 2 - k.val ≤ hammingDist (x k) y :=
  exists_hammingDist_ge_of_le_div_two_fin n le_rfl x

end DistanceAvoidance

end Discrepancy
