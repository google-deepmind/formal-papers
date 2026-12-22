module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Solutions to Ternary Linear Equations in Rectangular Boxes

This module establishes Heath-Brown's geometry-of-numbers upper bound on the number of primitive
integer solutions $(x, y, z) \in \mathbb{Z}^3$ to a homogeneous ternary linear equation
$a x + b y + c z = 0$ (and its positive-orthant inhomogeneous form $a x + b y = c z$) inside a
rectangular box $|x| \le X$, $|y| \le Y$, $|z| \le Z$.

## Main declarations

- `Int.ternaryPrimitiveSet`: the set of primitive triples $(x, y, z) \in \mathbb{Z}^3$ with
  $a x + b y + c z = 0$, $\gcd(x, y, z) = 1$, and $|x| \le X$, $|y| \le Y$, $|z| \le Z$.
- `Int.ternaryPrimitiveSet_finite`: finiteness of `Int.ternaryPrimitiveSet`.
- `Int.ncard_ternaryPrimitiveSet_le`: Heath-Brown's bound
  `#(Int.ternaryPrimitiveSet a b c X Y Z) ≤ 2 + 24 * (X * Y * Z) /`
  `max (|a| * X) (max (|b| * Y) (|c| * Z))`
  for nonzero coprime integers $a, b, c$ and positive real bounds $X, Y, Z > 0$.
- `Nat.ternaryPrimitivePosFinset`, `Nat.card_ternaryPrimitivePosFinset_le`: positive-integer
  specialization for $a x + b y = c z$ with $1 \le x \le X$, $1 \le y \le Y$, $1 \le z \le Z$.
- `Int.ncard_ternaryPrimitiveSet_one_one_neg_one_one`: exact non-vacuity evaluation on
  $x + y - z = 0$ in $[-1, 1]^3$.

## References

* Christian Bernert, Tim Browning, Jared Duker Lichtman, Joni Teräväinen, *Bounds on the
  exceptional set in the $abc$ conjecture*, arXiv:2410.12234 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace Int

/-- The set of primitive integer solutions $(x, y, z) \in \mathbb{Z}^3$ to $a x + b y + c z = 0$
inside the rectangular box $[-X, X] \times [-Y, Y] \times [-Z, Z]$. -/
@[expose] def ternaryPrimitiveSet (a b c : ℤ) (X Y Z : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {p | a * p.1 + b * p.2.1 + c * p.2.2 = 0 ∧
    Int.gcd p.1 (Int.gcd p.2.1 p.2.2) = 1 ∧
    |(p.1 : ℝ)| ≤ X ∧ |(p.2.1 : ℝ)| ≤ Y ∧ |(p.2.2 : ℝ)| ≤ Z}

/-- Definitional equality for `Int.ternaryPrimitiveSet`. -/
theorem ternaryPrimitiveSet_def (a b c : ℤ) (X Y Z : ℝ) :
    ternaryPrimitiveSet a b c X Y Z =
      {p | a * p.1 + b * p.2.1 + c * p.2.2 = 0 ∧
        Int.gcd p.1 (Int.gcd p.2.1 p.2.2) = 1 ∧
        |(p.1 : ℝ)| ≤ X ∧ |(p.2.1 : ℝ)| ≤ Y ∧ |(p.2.2 : ℝ)| ≤ Z} := by
  rfl

/-- Membership characterization for `Int.ternaryPrimitiveSet`. -/
@[simp, grind =]
theorem mem_ternaryPrimitiveSet_iff {a b c : ℤ} {X Y Z : ℝ} {p : ℤ × ℤ × ℤ} :
    p ∈ ternaryPrimitiveSet a b c X Y Z ↔
      a * p.1 + b * p.2.1 + c * p.2.2 = 0 ∧
      Int.gcd p.1 (Int.gcd p.2.1 p.2.2) = 1 ∧
      |(p.1 : ℝ)| ≤ X ∧ |(p.2.1 : ℝ)| ≤ Y ∧ |(p.2.2 : ℝ)| ≤ Z := by
  rfl

private lemma finite_abs_le (B : ℝ) : {x : ℤ | |(x : ℝ)| ≤ B}.Finite := by
  refine (Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset ?_
  intro x hx
  simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hx ⊢
  have h1 : (x : ℝ) ≤ (⌈B⌉ : ℝ) := (le_abs_self _).trans (hx.trans (Int.le_ceil B))
  have h2 : ((-⌈B⌉ : ℤ) : ℝ) ≤ (x : ℝ) := by
    push_cast
    linarith [neg_le_of_abs_le hx, Int.le_ceil B]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

/-- Finiteness of `Int.ternaryPrimitiveSet`. -/
theorem ternaryPrimitiveSet_finite (a b c : ℤ) (X Y Z : ℝ) :
    (ternaryPrimitiveSet a b c X Y Z).Finite := by
  have hsub : ternaryPrimitiveSet a b c X Y Z ⊆
      {x : ℤ | |(x : ℝ)| ≤ X} ×ˢ ({y : ℤ | |(y : ℝ)| ≤ Y} ×ˢ {z : ℤ | |(z : ℝ)| ≤ Z}) := by
    rintro ⟨x, y, z⟩ h
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  exact ((finite_abs_le X).prod ((finite_abs_le Y).prod (finite_abs_le Z))).subset hsub

/-! ### Planar Lattice Reduction for $a x + b y \equiv 0 \pmod c$ -/

private def modLat (a b c : ℤ) : Set (ℤ × ℤ) :=
  {v | c ∣ a * v.1 + b * v.2}

private lemma mem_modLat_iff {a b c : ℤ} {v : ℤ × ℤ} :
    v ∈ modLat a b c ↔ c ∣ a * v.1 + b * v.2 :=
  Iff.rfl

private lemma modLat_add {a b c : ℤ} {u v : ℤ × ℤ} (hu : u ∈ modLat a b c)
    (hv : v ∈ modLat a b c) : (u.1 + v.1, u.2 + v.2) ∈ modLat a b c := by
  rw [mem_modLat_iff] at hu hv ⊢
  have h : a * (u.1 + v.1) + b * (u.2 + v.2) = (a * u.1 + b * u.2) + (a * v.1 + b * v.2) := by
    ring
  rw [h]
  exact Int.dvd_add hu hv

private lemma modLat_smul {a b c : ℤ} (k : ℤ) {u : ℤ × ℤ} (hu : u ∈ modLat a b c) :
    (k * u.1, k * u.2) ∈ modLat a b c := by
  rw [mem_modLat_iff] at hu ⊢
  have h : a * (k * u.1) + b * (k * u.2) = k * (a * u.1 + b * u.2) := by ring
  rw [h]
  exact dvd_mul_of_dvd_right hu

private lemma modLat_sub {a b c : ℤ} {u v : ℤ × ℤ} (hu : u ∈ modLat a b c)
    (hv : v ∈ modLat a b c) : (u.1 - v.1, u.2 - v.2) ∈ modLat a b c := by
  simpa [sub_eq_add_neg] using modLat_add hu (modLat_smul (-1) hv)

private lemma c_fst_mem_modLat (a b c : ℤ) : (c, 0) ∈ modLat a b c := by
  rw [mem_modLat_iff]; simp

private lemma c_snd_mem_modLat (a b c : ℤ) : (0, c) ∈ modLat a b c := by
  rw [mem_modLat_iff]; simp

private lemma exists_modLat_basis (a b c : ℤ) (hc : c ≠ 0)
    (hcop : Int.gcd a (Int.gcd b c) = 1) :
    ∃ u₁ u₂ : ℤ × ℤ, u₁ ∈ modLat a b c ∧ u₂ ∈ modLat a b c ∧
      |u₁.1 * u₂.2 - u₁.2 * u₂.1| = |c| ∧
      ∀ v ∈ modLat a b c, ∃ m₁ m₂ : ℤ, v = (m₁ * u₁.1 + m₂ * u₂.1, m₁ * u₁.2 + m₂ * u₂.2) := by
  let g : ℤ := (Int.gcd a c : ℤ)
  have hg_pos : 0 < g := by
    dsimp [g]
    exact_mod_cast Int.gcd_pos_of_ne_zero_right a hc
  have hga : g ∣ a := Int.gcd_dvd_left a c
  have hgc : g ∣ c := Int.gcd_dvd_right a c
  have hcop_gb : Int.gcd g b = 1 := by
    have hgb1 : (Int.gcd g b : ℤ) ∣ g := Int.gcd_dvd_left g b
    have hgb2 : (Int.gcd g b : ℤ) ∣ b := Int.gcd_dvd_right g b
    have hbc : Int.gcd g b ∣ Int.gcd b c := Int.dvd_gcd hgb2 (hgb1.trans hgc)
    have habc : Int.gcd g b ∣ Int.gcd a (Int.gcd b c) :=
      Int.dvd_gcd (hgb1.trans hga) (Int.ofNat_dvd.mpr hbc)
    rw [hcop] at habc
    exact Nat.dvd_one.mp habc
  obtain ⟨a', ha'⟩ := hga
  obtain ⟨c', hc'⟩ := hgc
  have hcop_ac' : Int.gcd a' c' = 1 := by
    have hgcd : g.natAbs * Int.gcd a' c' = Int.gcd (g * a') (g * c') := by
      rw [Int.gcd_mul_left]
    rw [← ha', ← hc'] at hgcd
    have hg_nat : g.natAbs = Int.gcd a c := Int.natAbs_natCast _
    rw [hg_nat] at hgcd
    have hpos_nat : 0 < Int.gcd a c := Int.gcd_pos_of_ne_zero_right a hc
    exact Nat.eq_of_mul_eq_mul_left hpos_nat (hgcd.trans (mul_one _).symm)
  have hbez := Int.gcd_eq_gcd_ab a' c'
  rw [hcop_ac', Nat.cast_one] at hbez
  let q₁ : ℤ := -(b * Int.gcdA a' c')
  refine ⟨(c', 0), (q₁, g), ?_, ?_, ?_, ?_⟩
  · rw [mem_modLat_iff, ha', hc']
    exact ⟨a', by ring⟩
  · rw [mem_modLat_iff, ha', hc']
    have hmul : g * a' * q₁ + b * g = g * (b * (1 - a' * Int.gcdA a' c')) := by
      dsimp [q₁]; ring
    have h1 : 1 - a' * Int.gcdA a' c' = c' * Int.gcdB a' c' := by linarith [hbez]
    rw [hmul, h1]
    exact ⟨b * Int.gcdB a' c', by ring⟩
  · dsimp
    rw [show c' * g - 0 * q₁ = g * c' by ring, ← hc']
  · intro ⟨x, y⟩ hxy
    rw [mem_modLat_iff] at hxy
    have hgy : g ∣ y := by
      have hg_dvd_by : g ∣ b * y := by
        obtain ⟨k, hk⟩ := hxy
        refine ⟨c' * k - a' * x, ?_⟩
        rw [ha', hc'] at hk
        linarith
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop_gb).dvd_of_dvd_mul_left hg_dvd_by
    obtain ⟨m₂, hm₂⟩ := hgy
    have hres : (x - m₂ * q₁, 0) ∈ modLat a b c := by
      have h2 : (q₁, g) ∈ modLat a b c := by
        rw [mem_modLat_iff, ha', hc']
        have h1 : 1 - a' * Int.gcdA a' c' = c' * Int.gcdB a' c' := by linarith [hbez]
        have hmul : g * a' * q₁ + b * g = g * (b * (1 - a' * Int.gcdA a' c')) := by
          dsimp [q₁]; ring
        rw [hmul, h1]
        exact ⟨b * Int.gcdB a' c', by ring⟩
      have hs := modLat_sub hxy (modLat_smul m₂ h2)
      simpa [hm₂, mul_comm m₂ g] using hs
    rw [mem_modLat_iff, mul_zero, add_zero] at hres
    have hc'_dvd : c' ∣ a' * (x - m₂ * q₁) := by
      obtain ⟨k, hk⟩ := hres
      rw [ha', hc'] at hk
      have hk' : a' * (x - m₂ * q₁) = c' * k := by
        have : g * (a' * (x - m₂ * q₁)) = g * (c' * k) := by linarith
        exact mul_left_cancel₀ hg_pos.ne' this
      exact ⟨k, hk'⟩
    have hc'_dvd_x : c' ∣ x - m₂ * q₁ :=
      (Int.isCoprime_iff_gcd_eq_one.mpr ((Int.gcd_comm a' c').symm ▸ hcop_ac')).dvd_of_dvd_mul_left
        hc'_dvd
    obtain ⟨m₁, hm₁⟩ := hc'_dvd_x
    refine ⟨m₁, m₂, Prod.ext ?_ ?_⟩
    · linarith
    · simp [hm₂, mul_comm]

private noncomputable def scaledDot (X Y : ℝ) (u v : ℤ × ℤ) : ℝ :=
  (u.1 : ℝ) * v.1 / X ^ 2 + (u.2 : ℝ) * v.2 / Y ^ 2

private noncomputable def scaledNormSq (X Y : ℝ) (v : ℤ × ℤ) : ℝ :=
  scaledDot X Y v v

private lemma scaledNormSq_eq (X Y : ℝ) (v : ℤ × ℤ) :
    scaledNormSq X Y v = (v.1 : ℝ) ^ 2 / X ^ 2 + (v.2 : ℝ) ^ 2 / Y ^ 2 := by
  dsimp [scaledNormSq, scaledDot]
  ring

private lemma scaledNormSq_nonneg {X Y : ℝ} (v : ℤ × ℤ) : 0 ≤ scaledNormSq X Y v := by
  rw [scaledNormSq_eq]
  positivity

private lemma scaledNormSq_pos_of_ne_zero {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : 0 < scaledNormSq X Y v := by
  rw [scaledNormSq_eq]
  have h1 : 0 ≤ (v.1 : ℝ) ^ 2 / X ^ 2 := by positivity
  have h2 : 0 ≤ (v.2 : ℝ) ^ 2 / Y ^ 2 := by positivity
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h ↦ hv (Prod.ext hv1 h)
    have hv2r : (v.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv2
    have : 0 < (v.2 : ℝ) ^ 2 / Y ^ 2 := div_pos (sq_pos_of_ne_zero hv2r) (sq_pos_of_pos hY)
    linarith
  · have hv1r : (v.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv1
    have : 0 < (v.1 : ℝ) ^ 2 / X ^ 2 := div_pos (sq_pos_of_ne_zero hv1r) (sq_pos_of_pos hX)
    linarith

private lemma scaledNormSq_add_smul {X Y : ℝ} (u v : ℤ × ℤ) (k : ℤ) :
    scaledNormSq X Y (u.1 + k * v.1, u.2 + k * v.2) =
      scaledNormSq X Y u + 2 * (k : ℝ) * scaledDot X Y u v + (k : ℝ) ^ 2 * scaledNormSq X Y v := by
  dsimp [scaledNormSq, scaledDot]
  push_cast
  ring

private lemma lagrange_scaledDot {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (u v : ℤ × ℤ) :
    ((u.1 : ℝ) * v.2 - (u.2 : ℝ) * v.1) ^ 2 / (X ^ 2 * Y ^ 2) =
      scaledNormSq X Y u * scaledNormSq X Y v - (scaledDot X Y u v) ^ 2 := by
  dsimp [scaledNormSq, scaledDot]
  field_simp [hX.ne', hY.ne']
  ring

private lemma det_sub_abs_le_scaledNormSq {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (u v : ℤ × ℤ) :
    ((u.1 : ℝ) * v.2 - (u.2 : ℝ) * v.1) ^ 2 / (X ^ 2 * Y ^ 2) ≤
      scaledNormSq X Y u * scaledNormSq X Y v := by
  rw [lagrange_scaledDot hX hY u v]
  linarith [sq_nonneg (scaledDot X Y u v)]

private lemma exists_reduced_basis (a b c : ℤ) (hc : c ≠ 0)
    (hcop : Int.gcd a (Int.gcd b c) = 1) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ v₁ v₂ : ℤ × ℤ, v₁ ∈ modLat a b c ∧ v₂ ∈ modLat a b c ∧
      v₁ ≠ (0, 0) ∧ v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0 ∧
      |v₁.1 * v₂.2 - v₁.2 * v₂.1| = |c| ∧
      scaledNormSq X Y v₁ ≤ scaledNormSq X Y v₂ ∧
      2 * |scaledDot X Y v₁ v₂| ≤ scaledNormSq X Y v₁ ∧
      ∀ w ∈ modLat a b c, ∃ m₁ m₂ : ℤ, w = (m₁ * v₁.1 + m₂ * v₂.1, m₁ * v₁.2 + m₂ * v₂.2) := by
  let R : ℝ := max (scaledNormSq X Y (c, 0)) (scaledNormSq X Y (0, c))
  have hfin : {v : ℤ × ℤ | scaledNormSq X Y v ≤ R}.Finite := by
    refine ((finite_abs_le (X * Real.sqrt (max R 0))).prod
      (finite_abs_le (Y * Real.sqrt (max R 0)))).subset ?_
    rintro ⟨x, y⟩ hv
    simp only [Set.mem_ofPred_eq, scaledNormSq_eq] at hv
    have hx2 : (x : ℝ) ^ 2 / X ^ 2 ≤ max R 0 := by
      have hy : 0 ≤ (y : ℝ) ^ 2 / Y ^ 2 := by positivity
      linarith [le_max_left R 0]
    have hy2 : (y : ℝ) ^ 2 / Y ^ 2 ≤ max R 0 := by
      have hx : 0 ≤ (x : ℝ) ^ 2 / X ^ 2 := by positivity
      linarith [le_max_left R 0]
    have hax : |(x : ℝ)| ≤ X * Real.sqrt (max R 0) := by
      have hxsq : (x : ℝ) ^ 2 ≤ (X * Real.sqrt (max R 0)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_max_right R 0)]
        have := mul_le_mul_of_nonneg_left hx2 (sq_nonneg X)
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos hX).ne'] at this
      exact abs_le_of_sq_le_sq' hxsq (by positivity) |>.2 |> fun h2 ↦
        abs_le.mpr ⟨(abs_le_of_sq_le_sq' hxsq (by positivity)).1, h2⟩
    have hay : |(y : ℝ)| ≤ Y * Real.sqrt (max R 0) := by
      have hysq : (y : ℝ) ^ 2 ≤ (Y * Real.sqrt (max R 0)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_max_right R 0)]
        have := mul_le_mul_of_nonneg_left hy2 (sq_nonneg Y)
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos hY).ne'] at this
      exact abs_le.mpr (abs_le_of_sq_le_sq' hysq (by positivity))
    exact ⟨hax, hay⟩
  let S₁ : Set (ℤ × ℤ) := {v ∈ modLat a b c | v ≠ (0, 0) ∧ scaledNormSq X Y v ≤ R}
  have hS₁_fin : S₁.Finite := hfin.subset fun _ hv ↦ hv.2.2
  have hS₁_ne : S₁.Nonempty := ⟨(c, 0), c_fst_mem_modLat a b c, by simp [hc], le_max_left _ _⟩
  obtain ⟨v₁, hv₁_mem, hv₁_min⟩ := hS₁_fin.toFinset.exists_min_image (scaledNormSq X Y)
    (by simpa [Set.Finite.mem_toFinset] using hS₁_ne)
  rw [Set.Finite.mem_toFinset] at hv₁_mem
  have hv₁_min_all : ∀ v ∈ modLat a b c, v ≠ (0, 0) → scaledNormSq X Y v₁ ≤ scaledNormSq X Y v := by
    intro v hv hv0
    by_cases hvR : scaledNormSq X Y v ≤ R
    · exact hv₁_min v (hS₁_fin.mem_toFinset.mpr ⟨hv, hv0, hvR⟩)
    · exact hv₁_mem.2.2.trans (le_of_not_ge hvR)
  let S₂ : Set (ℤ × ℤ) :=
    {v ∈ modLat a b c | v₁.1 * v.2 - v₁.2 * v.1 ≠ 0 ∧ scaledNormSq X Y v ≤ R}
  have hS₂_fin : S₂.Finite := hfin.subset fun _ hv ↦ hv.2.2
  have hS₂_ne : S₂.Nonempty := by
    by_cases hv12 : v₁.2 = 0
    · have hv11 : v₁.1 ≠ 0 := fun h ↦ hv₁_mem.2.1 (Prod.ext h hv12)
      refine ⟨(0, c), c_snd_mem_modLat a b c, ?_, le_max_right _ _⟩
      simp [hv12, mul_ne_zero hv11 hc]
    · refine ⟨(c, 0), c_fst_mem_modLat a b c, ?_, le_max_left _ _⟩
      simp [mul_ne_zero hv12 hc]
  obtain ⟨v₂, hv₂_mem, hv₂_min⟩ := hS₂_fin.toFinset.exists_min_image (scaledNormSq X Y)
    (by simpa [Set.Finite.mem_toFinset] using hS₂_ne)
  rw [Set.Finite.mem_toFinset] at hv₂_mem
  have hv₂_min_all : ∀ v ∈ modLat a b c, v₁.1 * v.2 - v₁.2 * v.1 ≠ 0 →
      scaledNormSq X Y v₂ ≤ scaledNormSq X Y v := by
    intro v hv hdet
    by_cases hvR : scaledNormSq X Y v ≤ R
    · exact hv₂_min v (hS₂_fin.mem_toFinset.mpr ⟨hv, hdet, hvR⟩)
    · exact hv₂_mem.2.2.trans (le_of_not_ge hvR)
  have hv₁₂_le : scaledNormSq X Y v₁ ≤ scaledNormSq X Y v₂ :=
    hv₁_min_all v₂ hv₂_mem.1 (fun h ↦ hv₂_mem.2.1 (by simp [h]))
  have hdot_le : 2 * |scaledDot X Y v₁ v₂| ≤ scaledNormSq X Y v₁ := by
    have hp : scaledNormSq X Y v₂ ≤ scaledNormSq X Y (v₂.1 + 1 * v₁.1, v₂.2 + 1 * v₁.2) := by
      refine hv₂_min_all _ (by simpa using modLat_add hv₂_mem.1 hv₁_mem.1) ?_
      have hdet : v₁.1 * (v₂.2 + 1 * v₁.2) - v₁.2 * (v₂.1 + 1 * v₁.1) =
          v₁.1 * v₂.2 - v₁.2 * v₂.1 := by ring
      rw [hdet]
      exact hv₂_mem.2.1
    have hm : scaledNormSq X Y v₂ ≤ scaledNormSq X Y (v₂.1 + (-1) * v₁.1, v₂.2 + (-1) * v₁.2) := by
      refine hv₂_min_all _ (by simpa [sub_eq_add_neg] using modLat_sub hv₂_mem.1 hv₁_mem.1) ?_
      have hdet : v₁.1 * (v₂.2 + (-1) * v₁.2) - v₁.2 * (v₂.1 + (-1) * v₁.1) =
          v₁.1 * v₂.2 - v₁.2 * v₂.1 := by ring
      rw [hdet]
      exact hv₂_mem.2.1
    rw [scaledNormSq_add_smul] at hp hm
    have hdot_sym : scaledDot X Y v₂ v₁ = scaledDot X Y v₁ v₂ := by
      dsimp [scaledDot]; ring
    rw [hdot_sym] at hp hm
    push_cast at hp hm
    have hle_abs : |scaledDot X Y v₁ v₂| ≤ scaledNormSq X Y v₁ / 2 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hspan : ∀ w ∈ modLat a b c,
      ∃ m₁ m₂ : ℤ, w = (m₁ * v₁.1 + m₂ * v₂.1, m₁ * v₁.2 + m₂ * v₂.2) := by
    intro w hw
    let D : ℝ := (v₁.1 : ℝ) * v₂.2 - (v₁.2 : ℝ) * v₂.1
    have hD_ne : D ≠ 0 := by
      dsimp [D]
      exact_mod_cast hv₂_mem.2.1
    let s₁ : ℝ := ((w.1 : ℝ) * v₂.2 - (w.2 : ℝ) * v₂.1) / D
    let s₂ : ℝ := ((v₁.1 : ℝ) * w.2 - (v₁.2 : ℝ) * w.1) / D
    let m₁ : ℤ := round s₁
    let m₂ : ℤ := round s₂
    let t₁ : ℝ := s₁ - m₁
    let t₂ : ℝ := s₂ - m₂
    have ht₁ : |t₁| ≤ 1 / 2 := abs_sub_round s₁
    have ht₂ : |t₂| ≤ 1 / 2 := abs_sub_round s₂
    let w' : ℤ × ℤ := (w.1 - (m₁ * v₁.1 + m₂ * v₂.1), w.2 - (m₁ * v₁.2 + m₂ * v₂.2))
    have hw'_mem : w' ∈ modLat a b c :=
      modLat_sub hw (modLat_add (modLat_smul m₁ hv₁_mem.1) (modLat_smul m₂ hv₂_mem.1))
    have hw1 : (w.1 : ℝ) = s₁ * v₁.1 + s₂ * v₂.1 := by
      dsimp [s₁, s₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD_ne]
      dsimp [D]; ring
    have hw2 : (w.2 : ℝ) = s₁ * v₁.2 + s₂ * v₂.2 := by
      dsimp [s₁, s₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD_ne]
      dsimp [D]; ring
    have hw'1 : (w'.1 : ℝ) = t₁ * v₁.1 + t₂ * v₂.1 := by
      dsimp [w', t₁, t₂]; push_cast; linarith
    have hw'2 : (w'.2 : ℝ) = t₁ * v₁.2 + t₂ * v₂.2 := by
      dsimp [w', t₁, t₂]; push_cast; linarith
    have hN_w' : scaledNormSq X Y w' =
        t₁ ^ 2 * scaledNormSq X Y v₁ + 2 * t₁ * t₂ * scaledDot X Y v₁ v₂ +
          t₂ ^ 2 * scaledNormSq X Y v₂ := by
      dsimp [scaledNormSq, scaledDot]
      rw [hw'1, hw'2]
      ring
    have hcross : |2 * t₁ * t₂ * scaledDot X Y v₁ v₂| ≤ (1 / 4) * scaledNormSq X Y v₁ := by
      have htabs : |t₁| * |t₂| ≤ 1 / 4 := by
        nlinarith [abs_nonneg t₁, abs_nonneg t₂]
      have hrew : |2 * t₁ * t₂ * scaledDot X Y v₁ v₂| =
          (|t₁| * |t₂|) * (2 * |scaledDot X Y v₁ v₂|) := by
        rw [show 2 * t₁ * t₂ * scaledDot X Y v₁ v₂ = t₁ * (t₂ * (2 * scaledDot X Y v₁ v₂)) by ring,
          abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [hrew]
      exact mul_le_mul htabs hdot_le (by positivity) (by positivity)
    have ht1_sq : t₁ ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp ht₁).1 (abs_le.mp ht₁).2
      linarith
    have ht2_sq : t₂ ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp ht₂).1 (abs_le.mp ht₂).2
      linarith
    have hN_lt : scaledNormSq X Y w' < scaledNormSq X Y v₂ := by
      have h_tri : 2 * t₁ * t₂ * scaledDot X Y v₁ v₂ ≤ (1 / 4) * scaledNormSq X Y v₁ :=
        (le_abs_self _).trans hcross
      have h1 : t₁ ^ 2 * scaledNormSq X Y v₁ ≤ (1 / 4) * scaledNormSq X Y v₁ :=
        mul_le_mul_of_nonneg_right ht1_sq (scaledNormSq_nonneg v₁)
      have h2 : t₂ ^ 2 * scaledNormSq X Y v₂ ≤ (1 / 4) * scaledNormSq X Y v₂ :=
        mul_le_mul_of_nonneg_right ht2_sq (scaledNormSq_nonneg v₂)
      have hv2_pos : 0 < scaledNormSq X Y v₂ :=
        (scaledNormSq_pos_of_ne_zero hX hY hv₁_mem.2.1).trans_le hv₁₂_le
      linarith
    have hdet_zero : v₁.1 * w'.2 - v₁.2 * w'.1 = 0 := by
      by_contra hnz
      exact absurd (hv₂_min_all w' hw'_mem hnz) (not_le_of_gt hN_lt)
    have ht2_zero : t₂ = 0 := by
      have hdet_eq : (v₁.1 : ℝ) * w'.2 - (v₁.2 : ℝ) * w'.1 = t₂ * D := by
        rw [hw'1, hw'2]; dsimp [D]; ring
      have hz : t₂ * D = 0 := by
        rw [← hdet_eq]
        exact_mod_cast hdet_zero
      exact (mul_eq_zero.mp hz).resolve_right hD_ne
    have hN_w'_1 : scaledNormSq X Y w' = t₁ ^ 2 * scaledNormSq X Y v₁ := by
      rw [hN_w', ht2_zero]; ring
    have hw'_zero : w' = (0, 0) := by
      by_contra hnz
      have hv1_pos : 0 < scaledNormSq X Y v₁ := scaledNormSq_pos_of_ne_zero hX hY hv₁_mem.2.1
      have hlt : scaledNormSq X Y w' < scaledNormSq X Y v₁ := by
        rw [hN_w'_1]
        nlinarith
      exact absurd (hv₁_min_all w' hw'_mem hnz) (not_le_of_gt hlt)
    refine ⟨m₁, m₂, Prod.ext ?_ ?_⟩
    · have := congrArg Prod.fst hw'_zero; dsimp [w'] at this; omega
    · have := congrArg Prod.snd hw'_zero; dsimp [w'] at this; omega
  obtain ⟨u₁, u₂, hu₁_mem, hu₂_mem, hdet_u, hspan_u⟩ := exists_modLat_basis a b c hc hcop
  obtain ⟨p₁, q₁, hpq₁⟩ := hspan_u v₁ hv₁_mem.1
  obtain ⟨p₂, q₂, hpq₂⟩ := hspan_u v₂ hv₂_mem.1
  obtain ⟨r₁, s₁, hrs₁⟩ := hspan u₁ hu₁_mem
  obtain ⟨r₂, s₂, hrs₂⟩ := hspan u₂ hu₂_mem
  have hdet_v_eq : v₁.1 * v₂.2 - v₁.2 * v₂.1 =
      (p₁ * q₂ - q₁ * p₂) * (u₁.1 * u₂.2 - u₁.2 * u₂.1) := by
    have hv11 := congrArg Prod.fst hpq₁; have hv12 := congrArg Prod.snd hpq₁
    have hv21 := congrArg Prod.fst hpq₂; have hv22 := congrArg Prod.snd hpq₂
    dsimp at hv11 hv12 hv21 hv22
    rw [hv11, hv12, hv21, hv22]; ring
  have hdet_u_eq : u₁.1 * u₂.2 - u₁.2 * u₂.1 =
      (r₁ * s₂ - s₁ * r₂) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by
    have hu11 := congrArg Prod.fst hrs₁; have hu12 := congrArg Prod.snd hrs₁
    have hu21 := congrArg Prod.fst hrs₂; have hu22 := congrArg Prod.snd hrs₂
    dsimp at hu11 hu12 hu21 hu22
    rw [hu11, hu12, hu21, hu22]; ring
  have hdet_u_ne : u₁.1 * u₂.2 - u₁.2 * u₂.1 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_u
    exact hc (abs_eq_zero.mp hdet_u.symm)
  have hprod_one : (p₁ * q₂ - q₁ * p₂) * (r₁ * s₂ - s₁ * r₂) = 1 := by
    have hmul : (u₁.1 * u₂.2 - u₁.2 * u₂.1) * ((p₁ * q₂ - q₁ * p₂) * (r₁ * s₂ - s₁ * r₂)) =
        (u₁.1 * u₂.2 - u₁.2 * u₂.1) * 1 := by
      calc
        (u₁.1 * u₂.2 - u₁.2 * u₂.1) * ((p₁ * q₂ - q₁ * p₂) * (r₁ * s₂ - s₁ * r₂))
            = (r₁ * s₂ - s₁ * r₂) * ((p₁ * q₂ - q₁ * p₂) * (u₁.1 * u₂.2 - u₁.2 * u₂.1)) := by ring
        _ = (r₁ * s₂ - s₁ * r₂) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by rw [← hdet_v_eq]
        _ = (u₁.1 * u₂.2 - u₁.2 * u₂.1) * 1 := by rw [← hdet_u_eq, mul_one]
    exact mul_left_cancel₀ hdet_u_ne hmul
  have habs_unit : |p₁ * q₂ - q₁ * p₂| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod_one with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hdet_v : |v₁.1 * v₂.2 - v₁.2 * v₂.1| = |c| := by
    rw [hdet_v_eq, abs_mul, habs_unit, one_mul, hdet_u]
  exact ⟨v₁, v₂, hv₁_mem.1, hv₂_mem.1, hv₁_mem.2.1, hv₂_mem.2.1, hdet_v, hv₁₂_le, hdot_le, hspan⟩

private lemma card_int_Icc_symm_le {B : ℝ} (hB : 0 ≤ B) :
    ((Finset.Icc (-⌊B⌋) ⌊B⌋).card : ℝ) ≤ 2 * B + 1 := by
  have h0 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  rw [Int.card_Icc]
  have htoNat : ((⌊B⌋ + 1 - -⌊B⌋).toNat : ℤ) = 2 * ⌊B⌋ + 1 := by omega
  have hcast : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = 2 * (⌊B⌋ : ℝ) + 1 := by
    exact_mod_cast htoNat
  rw [hcast]
  linarith [Int.floor_le B]

private lemma card_int_Icc_symm_erase_zero_le {B : ℝ} (hB : 1 ≤ B) :
    (((Finset.Icc (-⌊B⌋) ⌊B⌋).erase 0).card : ℝ) ≤ 2 * B := by
  have h0 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr (by linarith)
  have hmem : (0 : ℤ) ∈ Finset.Icc (-⌊B⌋) ⌊B⌋ := Finset.mem_Icc.mpr ⟨by omega, h0⟩
  rw [Finset.card_erase_of_mem hmem]
  have hpos : 1 ≤ (Finset.Icc (-⌊B⌋) ⌊B⌋).card := Finset.card_pos.mpr ⟨0, hmem⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith [card_int_Icc_symm_le (by linarith : 0 ≤ B)]

private lemma card_finset_coords_le {S : Set (ℤ × ℤ × ℤ)} (hS_fin : S.Finite)
    {coords : ℤ × ℤ × ℤ → ℤ × ℤ} {B₁ B₂ X Y Z : ℝ} {c : ℤ}
    (hc : c ≠ 0) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hB₁_pos : 0 < B₁) (hB₂_le_B₁ : B₂ ≤ B₁)
    (hprod_B : B₁ * B₂ ≤ 4 * (X * Y) / |(c : ℝ)|)
    (hinj : Set.InjOn coords S)
    (hbounds : ∀ p ∈ S,
      |((coords p).1 : ℝ)| ≤ B₁ ∧ |((coords p).2 : ℝ)| ≤ B₂ ∧
      ((coords p).2 = 0 → (coords p).1 = 1 ∨ (coords p).1 = -1)) :
    (S.ncard : ℝ) ≤ 2 + 24 * (X * Y * Z) / (|(c : ℝ)| * Z) := by
  classical
  have hc_pos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
  obtain ⟨F, hF_coe⟩ : ∃ F : Finset (ℤ × ℤ × ℤ), (F : Set (ℤ × ℤ × ℤ)) = S :=
    ⟨hS_fin.toFinset, hS_fin.coe_toFinset⟩
  have hcard_eq : S.ncard = (F.image coords).card := by
    rw [← hF_coe, Set.ncard_coe_finset]
    symm
    exact Finset.card_image_of_injOn (by rwa [hF_coe])
  rw [hcard_eq]
  by_cases hB₂_lt : B₂ < 1
  · have hsub : F.image coords ⊆ {(1, 0), (-1, 0)} := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hpF, rfl⟩
      have hpS : p ∈ S := by rwa [← hF_coe, Finset.mem_coe]
      obtain ⟨_, hm2, hm0⟩ := hbounds p hpS
      have hm2_zero : (coords p).2 = 0 := by
        have hlt : |((coords p).2 : ℝ)| < 1 := hm2.trans_lt hB₂_lt
        have := abs_lt.mp hlt
        have h1 : (-1 : ℤ) < (coords p).2 := by exact_mod_cast this.1
        have h2 : (coords p).2 < (1 : ℤ) := by exact_mod_cast this.2
        omega
      rcases hm0 hm2_zero with h1 | h1 <;> simp [Prod.ext_iff, h1, hm2_zero]
    have hle2 : (F.image coords).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hle2_r : ((F.image coords).card : ℝ) ≤ 2 := by exact_mod_cast hle2
    have hpos_rhs : 0 ≤ 24 * (X * Y * Z) / (|(c : ℝ)| * Z) := by positivity
    linarith only [hle2_r, hpos_rhs]
  · push Not at hB₂_lt
    have hB₁_ge1 : 1 ≤ B₁ := hB₂_lt.trans hB₂_le_B₁
    let I₁ : Finset ℤ := Finset.Icc (-⌊B₁⌋) ⌊B₁⌋
    let I₂_nz : Finset ℤ := (Finset.Icc (-⌊B₂⌋) ⌊B₂⌋).erase 0
    have hsub : F.image coords ⊆ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) ∪ I₁ ×ˢ I₂_nz := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hpF, rfl⟩
      have hpS : p ∈ S := by rwa [← hF_coe, Finset.mem_coe]
      obtain ⟨hm1, hm2, hm0⟩ := hbounds p hpS
      by_cases hm2_zero : (coords p).2 = 0
      · apply Finset.mem_union_left
        rcases hm0 hm2_zero with h1 | h1 <;> simp [Prod.ext_iff, h1, hm2_zero]
      · apply Finset.mem_union_right
        rw [Finset.mem_product]
        refine ⟨Finset.mem_Icc.mpr ?_, Finset.mem_erase.mpr ⟨hm2_zero, Finset.mem_Icc.mpr ?_⟩⟩
        · have hm1_pair := abs_le.mp hm1
          have h_up : (coords p).1 ≤ ⌊B₁⌋ := Int.le_floor.mpr hm1_pair.2
          have h_lo : -⌊B₁⌋ ≤ (coords p).1 := by
            have hneg : ((-(coords p).1 : ℤ) : ℝ) ≤ B₁ := by
              rw [Int.cast_neg]
              linarith only [hm1_pair.1]
            have := Int.le_floor.mpr hneg
            omega
          exact ⟨h_lo, h_up⟩
        · have hm2_pair := abs_le.mp hm2
          have h_up : (coords p).2 ≤ ⌊B₂⌋ := Int.le_floor.mpr hm2_pair.2
          have h_lo : -⌊B₂⌋ ≤ (coords p).2 := by
            have hneg : ((-(coords p).2 : ℤ) : ℝ) ≤ B₂ := by
              rw [Int.cast_neg]
              linarith only [hm2_pair.1]
            have := Int.le_floor.mpr hneg
            omega
          exact ⟨h_lo, h_up⟩
    have hcard_un : ((F.image coords).card : ℝ) ≤ 2 + (I₁.card : ℝ) * (I₂_nz.card : ℝ) := by
      have h1 : (F.image coords).card ≤
          ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)).card + (I₁ ×ˢ I₂_nz).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)).card ≤ 2 := Finset.card_insert_le _ _
      rw [Finset.card_product] at h1
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have hI₁_le : (I₁.card : ℝ) ≤ 3 * B₁ := by
      have h2B1 : (I₁.card : ℝ) ≤ 2 * B₁ + 1 := card_int_Icc_symm_le hB₁_pos.le
      linarith only [h2B1, hB₁_ge1]
    have hI₂_le : (I₂_nz.card : ℝ) ≤ 2 * B₂ :=
      card_int_Icc_symm_erase_zero_le hB₂_lt
    have hmul_cards : (I₁.card : ℝ) * (I₂_nz.card : ℝ) ≤
        24 * (X * Y * Z) / (|(c : ℝ)| * Z) := by
      calc (I₁.card : ℝ) * (I₂_nz.card : ℝ)
          ≤ (3 * B₁) * (2 * B₂) :=
            mul_le_mul hI₁_le hI₂_le (Nat.cast_nonneg _) (by positivity)
        _ = 6 * (B₁ * B₂) := by ring
        _ ≤ 6 * (4 * (X * Y) / |(c : ℝ)|) := mul_le_mul_of_nonneg_left hprod_B (by norm_num)
        _ = 24 * (X * Y * Z) / (|(c : ℝ)| * Z) := by
            field_simp [hc_pos.ne', hZ.ne']
            ring
    linarith only [hcard_un, hmul_cards]

private def basisCoords (v₁ v₂ : ℤ × ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 * v₂.2 - p.2.1 * v₂.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1),
   (v₁.1 * p.2.1 - v₁.2 * p.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1))

private lemma ncard_ternaryPrimitiveSet_le_dominant_c {a b c : ℤ} (hc : c ≠ 0)
    (hcop : Int.gcd a (Int.gcd b c) = 1) {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ((ternaryPrimitiveSet a b c X Y Z).ncard : ℝ) ≤
      2 + 24 * (X * Y * Z) / (|(c : ℝ)| * Z) := by
  obtain ⟨v₁, v₂, hv₁, _, hv₁0, hdet_ne, hdet_abs, hv₁₂_le, hdot_le, hspan⟩ :=
    exists_reduced_basis a b c hc hcop hX hY
  have hc_pos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
  have hv₁_pos : 0 < scaledNormSq X Y v₁ := scaledNormSq_pos_of_ne_zero hX hY hv₁0
  have hv₂_pos : 0 < scaledNormSq X Y v₂ := hv₁_pos.trans_le hv₁₂_le
  have hdet_sq_up : (c : ℝ) ^ 2 / (X ^ 2 * Y ^ 2) ≤
      scaledNormSq X Y v₁ * scaledNormSq X Y v₂ := by
    have habs_r : |(v₁.1 : ℝ) * v₂.2 - (v₁.2 : ℝ) * v₂.1| = |(c : ℝ)| := by
      exact_mod_cast hdet_abs
    have hD_sq : ((v₁.1 : ℝ) * v₂.2 - (v₁.2 : ℝ) * v₂.1) ^ 2 = (c : ℝ) ^ 2 := by
      rw [← sq_abs, ← sq_abs (c : ℝ), habs_r]
    rw [← hD_sq]
    exact det_sub_abs_le_scaledNormSq hX hY v₁ v₂
  have hcoords_spec : ∀ p ∈ ternaryPrimitiveSet a b c X Y Z,
      p.1 = (basisCoords v₁ v₂ p).1 * v₁.1 + (basisCoords v₁ v₂ p).2 * v₂.1 ∧
      p.2.1 = (basisCoords v₁ v₂ p).1 * v₁.2 + (basisCoords v₁ v₂ p).2 * v₂.2 := by
    intro p hp
    have hlat : (p.1, p.2.1) ∈ modLat a b c := by
      rw [mem_modLat_iff]
      exact ⟨-p.2.2, by linarith [hp.1]⟩
    obtain ⟨m₁, m₂, hm⟩ := hspan (p.1, p.2.1) hlat
    have hp1 : p.1 = m₁ * v₁.1 + m₂ * v₂.1 := congrArg Prod.fst hm
    have hp2 : p.2.1 = m₁ * v₁.2 + m₂ * v₂.2 := congrArg Prod.snd hm
    have hm1_eq : (basisCoords v₁ v₂ p).1 = m₁ := by
      dsimp [basisCoords]
      have hnum : p.1 * v₂.2 - p.2.1 * v₂.1 = m₁ * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by
        rw [hp1, hp2]; ring
      rw [hnum, Int.mul_ediv_cancel _ hdet_ne]
    have hm2_eq : (basisCoords v₁ v₂ p).2 = m₂ := by
      dsimp [basisCoords]
      have hnum : v₁.1 * p.2.1 - v₁.2 * p.1 = m₂ * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by
        rw [hp1, hp2]; ring
      rw [hnum, Int.mul_ediv_cancel _ hdet_ne]
    exact ⟨by rw [hm1_eq, hm2_eq]; exact hp1, by rw [hm1_eq, hm2_eq]; exact hp2⟩
  have hcoords_inj : Set.InjOn (basisCoords v₁ v₂) (ternaryPrimitiveSet a b c X Y Z) := by
    intro p hp q hq heq
    have hp_sp := hcoords_spec p hp
    have hq_sp := hcoords_spec q hq
    have hx : p.1 = q.1 := by rw [hp_sp.1, hq_sp.1, heq]
    have hy : p.2.1 = q.2.1 := by rw [hp_sp.2, hq_sp.2, heq]
    have hz : p.2.2 = q.2.2 := by
      have hcz : c * p.2.2 = c * q.2.2 := by
        linarith [hp.1, hq.1, congrArg (a * ·) hx, congrArg (b * ·) hy]
      exact mul_left_cancel₀ hc hcz
    exact Prod.ext hx (Prod.ext hy hz)
  refine card_finset_coords_le (ternaryPrimitiveSet_finite a b c X Y Z) hc hX hY hZ
    (B₁ := Real.sqrt (8 / (3 * scaledNormSq X Y v₁)))
    (B₂ := Real.sqrt (8 / (3 * scaledNormSq X Y v₂)))
    (by positivity) ?_ ?_ hcoords_inj ?_
  · exact Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  · have hprod_sq :
        (Real.sqrt (8 / (3 * scaledNormSq X Y v₁)) *
          Real.sqrt (8 / (3 * scaledNormSq X Y v₂))) ^ 2 ≤
        (4 * (X * Y) / |(c : ℝ)|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpos_cXY : 0 < (c : ℝ) ^ 2 / (X ^ 2 * Y ^ 2) :=
        div_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc)) (by positivity)
      calc (8 / (3 * scaledNormSq X Y v₁)) * (8 / (3 * scaledNormSq X Y v₂))
          = (64 / 9 : ℝ) / (scaledNormSq X Y v₁ * scaledNormSq X Y v₂) := by ring
        _ ≤ (64 / 9 : ℝ) / ((c : ℝ) ^ 2 / (X ^ 2 * Y ^ 2)) :=
            div_le_div_of_nonneg_left (by norm_num) hpos_cXY hdet_sq_up
        _ ≤ 16 / ((c : ℝ) ^ 2 / (X ^ 2 * Y ^ 2)) :=
            div_le_div_of_nonneg_right (by norm_num) hpos_cXY.le
        _ = (4 * (X * Y) / |(c : ℝ)|) ^ 2 := by
            rw [div_pow, mul_pow, sq_abs]
            field_simp [hc_pos.ne', hX.ne', hY.ne']
            ring
    exact (abs_le_of_sq_le_sq' hprod_sq (by positivity)).2
  · intro p hp
    have hsp := hcoords_spec p hp
    set m₁ : ℤ := (basisCoords v₁ v₂ p).1
    set m₂ : ℤ := (basisCoords v₁ v₂ p).2
    have hN_le : scaledNormSq X Y (p.1, p.2.1) ≤ 2 := by
      rw [scaledNormSq_eq]
      have hx_sq : (p.1 : ℝ) ^ 2 ≤ X ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos hX] using hp.2.2.1)
      have hy_sq : (p.2.1 : ℝ) ^ 2 ≤ Y ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos hY] using hp.2.2.2.1)
      have h1 : (p.1 : ℝ) ^ 2 / X ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hX)).mpr hx_sq
      have h2 : (p.2.1 : ℝ) ^ 2 / Y ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hY)).mpr hy_sq
      linarith only [h1, h2]
    have hN_exp : scaledNormSq X Y (p.1, p.2.1) =
        (m₁ : ℝ) ^ 2 * scaledNormSq X Y v₁ +
        2 * (m₁ : ℝ) * (m₂ : ℝ) * scaledDot X Y v₁ v₂ +
        (m₂ : ℝ) ^ 2 * scaledNormSq X Y v₂ := by
      dsimp [scaledNormSq, scaledDot]
      rw [hsp.1, hsp.2]
      push_cast
      ring
    have hcross_abs : |2 * (m₁ : ℝ) * (m₂ : ℝ) * scaledDot X Y v₁ v₂| ≤
        |(m₁ : ℝ)| * |(m₂ : ℝ)| * scaledNormSq X Y v₁ := by
      calc |2 * (m₁ : ℝ) * (m₂ : ℝ) * scaledDot X Y v₁ v₂|
          = (|(m₁ : ℝ)| * |(m₂ : ℝ)|) * (2 * |scaledDot X Y v₁ v₂|) := by
            rw [show 2 * (m₁ : ℝ) * (m₂ : ℝ) * scaledDot X Y v₁ v₂ =
              (m₁ : ℝ) * ((m₂ : ℝ) * (2 * scaledDot X Y v₁ v₂)) by ring,
              abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
        _ ≤ (|(m₁ : ℝ)| * |(m₂ : ℝ)|) * scaledNormSq X Y v₁ :=
            mul_le_mul_of_nonneg_left hdot_le (by positivity)
        _ = |(m₁ : ℝ)| * |(m₂ : ℝ)| * scaledNormSq X Y v₁ := by ring
    have htri : -(|(m₁ : ℝ)| * |(m₂ : ℝ)| * scaledNormSq X Y v₁) ≤
        2 * (m₁ : ℝ) * (m₂ : ℝ) * scaledDot X Y v₁ v₂ := (abs_le.mp hcross_abs).1
    have hlow1 : (3 / 4 : ℝ) * (m₁ : ℝ) ^ 2 * scaledNormSq X Y v₁ ≤
        scaledNormSq X Y (p.1, p.2.1) := by
      have hm2_dom : (m₂ : ℝ) ^ 2 * scaledNormSq X Y v₁ ≤ (m₂ : ℝ) ^ 2 * scaledNormSq X Y v₂ :=
        mul_le_mul_of_nonneg_left hv₁₂_le (sq_nonneg _)
      have hsq_nonneg : 0 ≤ ((1 / 2 : ℝ) * |(m₁ : ℝ)| - |(m₂ : ℝ)|) ^ 2 * scaledNormSq X Y v₁ := by
        positivity
      have hid : ((1 / 2 : ℝ) * |(m₁ : ℝ)| - |(m₂ : ℝ)|) ^ 2 =
          (1 / 4 : ℝ) * (m₁ : ℝ) ^ 2 - |(m₁ : ℝ)| * |(m₂ : ℝ)| + (m₂ : ℝ) ^ 2 := by
        have h1s : |(m₁ : ℝ)| ^ 2 = (m₁ : ℝ) ^ 2 := sq_abs _
        have h2s : |(m₂ : ℝ)| ^ 2 = (m₂ : ℝ) ^ 2 := sq_abs _
        nlinarith only [h1s, h2s]
      rw [hid] at hsq_nonneg
      linarith only [hN_exp, htri, hm2_dom, hsq_nonneg]
    have hlow2 : (3 / 4 : ℝ) * (m₂ : ℝ) ^ 2 * scaledNormSq X Y v₂ ≤
        scaledNormSq X Y (p.1, p.2.1) := by
      have hm2_dom : (1 / 4 : ℝ) * (m₂ : ℝ) ^ 2 * scaledNormSq X Y v₁ ≤
          (1 / 4 : ℝ) * (m₂ : ℝ) ^ 2 * scaledNormSq X Y v₂ :=
        mul_le_mul_of_nonneg_left hv₁₂_le (by positivity)
      have hsq_nonneg : 0 ≤ (|(m₁ : ℝ)| - (1 / 2 : ℝ) * |(m₂ : ℝ)|) ^ 2 * scaledNormSq X Y v₁ := by
        positivity
      have hid : (|(m₁ : ℝ)| - (1 / 2 : ℝ) * |(m₂ : ℝ)|) ^ 2 =
          (m₁ : ℝ) ^ 2 - |(m₁ : ℝ)| * |(m₂ : ℝ)| + (1 / 4 : ℝ) * (m₂ : ℝ) ^ 2 := by
        have h1s : |(m₁ : ℝ)| ^ 2 = (m₁ : ℝ) ^ 2 := sq_abs _
        have h2s : |(m₂ : ℝ)| ^ 2 = (m₂ : ℝ) ^ 2 := sq_abs _
        nlinarith only [h1s, h2s]
      rw [hid] at hsq_nonneg
      linarith only [hN_exp, htri, hm2_dom, hsq_nonneg]
    have hm1_abs : |(m₁ : ℝ)| ≤ Real.sqrt (8 / (3 * scaledNormSq X Y v₁)) := by
      have hsq : (m₁ : ℝ) ^ 2 ≤ (Real.sqrt (8 / (3 * scaledNormSq X Y v₁))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
        linarith only [hlow1, hN_le]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    have hm2_abs : |(m₂ : ℝ)| ≤ Real.sqrt (8 / (3 * scaledNormSq X Y v₂)) := by
      have hsq : (m₂ : ℝ) ^ 2 ≤ (Real.sqrt (8 / (3 * scaledNormSq X Y v₂))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
        linarith only [hlow2, hN_le]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    refine ⟨hm1_abs, hm2_abs, fun hm2_zero ↦ ?_⟩
    obtain ⟨k, hk⟩ := hv₁
    have hx_m1 : p.1 = m₁ * v₁.1 := by simpa [m₁, m₂, hm2_zero] using hsp.1
    have hy_m1 : p.2.1 = m₁ * v₁.2 := by simpa [m₁, m₂, hm2_zero] using hsp.2
    have hz_m1 : p.2.2 = m₁ * (-k) := by
      have hcz : c * p.2.2 = c * (m₁ * (-k)) := by
        have hlin := hp.1
        rw [hx_m1, hy_m1] at hlin
        have hv1_eq : a * (m₁ * v₁.1) + b * (m₁ * v₁.2) = m₁ * (c * k) := by
          calc a * (m₁ * v₁.1) + b * (m₁ * v₁.2)
              = m₁ * (a * v₁.1 + b * v₁.2) := by ring
            _ = m₁ * (c * k) := by rw [hk]
        linarith only [hlin, hv1_eq]
      exact mul_left_cancel₀ hc hcz
    have hdvd_nat : m₁.natAbs ∣ Int.gcd p.1 (Int.gcd p.2.1 p.2.2) := by
      have hm1_dvd : (m₁.natAbs : ℤ) ∣ m₁ := Int.natAbs_dvd.mpr dvd_rfl
      have hyz : m₁.natAbs ∣ Int.gcd p.2.1 p.2.2 :=
        Int.dvd_gcd (hm1_dvd.trans ⟨v₁.2, hy_m1⟩) (hm1_dvd.trans ⟨-k, hz_m1⟩)
      exact Int.dvd_gcd (hm1_dvd.trans ⟨v₁.1, hx_m1⟩) (Int.ofNat_dvd.mpr hyz)
    rw [hp.2.1] at hdvd_nat
    exact Int.natAbs_eq_iff.mp (Nat.dvd_one.mp hdvd_nat)

private lemma gcd_three_swap_xz {x y z : ℤ} (h : Int.gcd x (Int.gcd y z) = 1) :
    Int.gcd z (Int.gcd y x) = 1 := by
  have hdvd : Int.gcd z (Int.gcd y x) ∣ Int.gcd x (Int.gcd y z) := by
    let g : ℤ := (Int.gcd z (Int.gcd y x) : ℤ)
    have hgz : g ∣ z := Int.gcd_dvd_left z _
    have hgyx : g ∣ (Int.gcd y x : ℤ) := Int.gcd_dvd_right z _
    have hgy : g ∣ y := hgyx.trans (Int.gcd_dvd_left y x)
    have hgx : g ∣ x := hgyx.trans (Int.gcd_dvd_right y x)
    have hgyz : Int.gcd z (Int.gcd y x) ∣ Int.gcd y z := Int.dvd_gcd hgy hgz
    exact Int.dvd_gcd hgx (Int.ofNat_dvd.mpr hgyz)
  rw [h] at hdvd
  exact Nat.dvd_one.mp hdvd

private lemma ternaryPrimitiveSet_swap_yz (a b c : ℤ) (X Y Z : ℝ) :
    (ternaryPrimitiveSet a b c X Y Z).ncard =
      (ternaryPrimitiveSet a c b X Z Y).ncard := by
  let e : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, p.2.2, p.2.1)
      invFun := fun p ↦ (p.1, p.2.2, p.2.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have himg : e '' ternaryPrimitiveSet a b c X Y Z = ternaryPrimitiveSet a c b X Z Y := by
    ext ⟨x, z, y⟩
    simp only [Set.mem_image, mem_ternaryPrimitiveSet_iff, e, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨x', y', z'⟩, ⟨heq, hgcd, hx, hy, hz⟩, hpair⟩
      cases hpair
      refine ⟨by linarith, ?_, hx, hz, hy⟩
      rwa [Int.gcd_comm z' y']
    · rintro ⟨heq, hgcd, hx, hz, hy⟩
      refine ⟨(x, y, z), ⟨by linarith, ?_, hx, hy, hz⟩, rfl⟩
      rwa [Int.gcd_comm y z]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma ternaryPrimitiveSet_swap_xz (a b c : ℤ) (X Y Z : ℝ) :
    (ternaryPrimitiveSet a b c X Y Z).ncard =
      (ternaryPrimitiveSet c b a Z Y X).ncard := by
  let e : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun p ↦ (p.2.2, p.2.1, p.1)
      invFun := fun p ↦ (p.2.2, p.2.1, p.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have himg : e '' ternaryPrimitiveSet a b c X Y Z = ternaryPrimitiveSet c b a Z Y X := by
    ext ⟨z, y, x⟩
    simp only [Set.mem_image, mem_ternaryPrimitiveSet_iff, e, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨x', y', z'⟩, ⟨heq, hgcd, hx, hy, hz⟩, hpair⟩
      cases hpair
      exact ⟨by linarith, gcd_three_swap_xz hgcd, hz, hy, hx⟩
    · rintro ⟨heq, hgcd, hz, hy, hx⟩
      exact ⟨(x, y, z), ⟨by linarith, gcd_three_swap_xz hgcd, hx, hy, hz⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Heath-Brown's geometry-of-numbers bound (`[Heath-Brown 1984, Lemma 3]`): for nonzero coprime
integers $a, b, c$ and positive bounds $X, Y, Z > 0$, the number of primitive integer solutions to
$a x + b y + c z = 0$ in $[-X, X] \times [-Y, Y] \times [-Z, Z]$ is at most
$2 + \frac{24 X Y Z}{\max(|a| X, |b| Y, |c| Z)}$. -/
theorem ncard_ternaryPrimitiveSet_le {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hcop : Int.gcd a (Int.gcd b c) = 1) {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ((ternaryPrimitiveSet a b c X Y Z).ncard : ℝ) ≤
      2 + 24 * (X * Y * Z) / max (|(a : ℝ)| * X) (max (|(b : ℝ)| * Y) (|(c : ℝ)| * Z)) := by
  rcases le_or_gt (max (|(b : ℝ)| * Y) (|(c : ℝ)| * Z)) (|(a : ℝ)| * X) with hmax_a | hmax_bc
  · rw [max_eq_left hmax_a, ternaryPrimitiveSet_swap_xz a b c X Y Z]
    have hbound := ncard_ternaryPrimitiveSet_le_dominant_c ha (gcd_three_swap_xz hcop) hZ hY hX
    rwa [show Z * Y * X = X * Y * Z by ring] at hbound
  · rw [max_eq_right hmax_bc.le]
    rcases le_or_gt (|(c : ℝ)| * Z) (|(b : ℝ)| * Y) with hmax_b | hmax_c
    · rw [max_eq_left hmax_b, ternaryPrimitiveSet_swap_yz a b c X Y Z]
      have hcop_acb : Int.gcd a (Int.gcd c b) = 1 := by rwa [Int.gcd_comm c b]
      have hbound := ncard_ternaryPrimitiveSet_le_dominant_c hb hcop_acb hX hZ hY
      rwa [show X * Z * Y = X * Y * Z by ring] at hbound
    · rw [max_eq_right hmax_c.le]
      exact ncard_ternaryPrimitiveSet_le_dominant_c hc hcop hX hY hZ

/-- Non-vacuity and exactness check: the equation $x + y - z = 0$ in $[-1, 1]^3$ has exactly $6$
primitive integer solutions: $\pm(1, 0, 1)$, $\pm(0, 1, 1)$, and $\pm(1, -1, 0)$. -/
theorem ncard_ternaryPrimitiveSet_one_one_neg_one_one :
    (ternaryPrimitiveSet 1 1 (-1) 1 1 1).ncard = 6 := by
  let F : Finset (ℤ × ℤ × ℤ) :=
    {(1, 0, 1), (-1, 0, -1), (0, 1, 1), (0, -1, -1), (1, -1, 0), (-1, 1, 0)}
  have heq : ternaryPrimitiveSet 1 1 (-1) 1 1 1 = (F : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [mem_ternaryPrimitiveSet_iff, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hlin, hgcd, hx, hy, hz⟩
      have hx1 : -1 ≤ x ∧ x ≤ 1 := by
        have := abs_le.mp hx
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hy1 : -1 ≤ y ∧ y ≤ 1 := by
        have := abs_le.mp hy
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hz1 : -1 ≤ z ∧ z ≤ 1 := by
        have := abs_le.mp hz
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hnot0 : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
        rintro ⟨rfl, rfl, rfl⟩
        simp at hgcd
      omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
  rw [heq, Set.ncard_coe_finset]
  decide

end Int

namespace Nat

/-- The finset of positive primitive integer solutions $(x, y, z) \in \mathbb{N}^3$ to
$a x + b y = c z$ inside $[1, X] \times [1, Y] \times [1, Z]$. -/
@[expose] def ternaryPrimitivePosFinset (a b c X Y Z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 X ×ˢ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Z)).filter fun p ↦
    a * p.1 + b * p.2.1 = c * p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1

/-- Definitional equality for `Nat.ternaryPrimitivePosFinset`. -/
theorem ternaryPrimitivePosFinset_def (a b c X Y Z : ℕ) :
    ternaryPrimitivePosFinset a b c X Y Z =
      (Finset.Icc 1 X ×ˢ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Z)).filter fun p ↦
        a * p.1 + b * p.2.1 = c * p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1 :=
  rfl

/-- Membership characterization for `Nat.ternaryPrimitivePosFinset`. -/
@[simp, grind =]
theorem mem_ternaryPrimitivePosFinset_iff {a b c X Y Z : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ ternaryPrimitivePosFinset a b c X Y Z ↔
      1 ≤ p.1 ∧ p.1 ≤ X ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ Y ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ Z ∧
      a * p.1 + b * p.2.1 = c * p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1 := by
  rw [ternaryPrimitivePosFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
  tauto

/-- Positive-integer specialization of Heath-Brown's ternary linear bound: for positive coprime
natural numbers $a, b, c$ and positive box bounds $X, Y, Z \ge 1$, the number of primitive triples
$(x, y, z) \in [1, X] \times [1, Y] \times [1, Z]$ with $a x + b y = c z$ is at most
$2 + \frac{24 X Y Z}{\max(a X, b Y, c Z)}$. -/
theorem card_ternaryPrimitivePosFinset_le {a b c X Y Z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Nat.gcd a (Nat.gcd b c) = 1)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ((ternaryPrimitivePosFinset a b c X Y Z).card : ℝ) ≤
      2 + 24 * ((X : ℝ) * Y * Z) / max ((a : ℝ) * X) (max ((b : ℝ) * Y) ((c : ℝ) * Z)) := by
  let f : ℕ × ℕ × ℕ → ℤ × ℤ × ℤ := fun p ↦ (p.1, p.2.1, p.2.2)
  have hf_inj : Function.Injective f := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
    simp only [f, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hmaps : (f '' (ternaryPrimitivePosFinset a b c X Y Z : Set (ℕ × ℕ × ℕ))) ⊆
      Int.ternaryPrimitiveSet (a : ℤ) (b : ℤ) (-(c : ℤ)) (X : ℝ) (Y : ℝ) (Z : ℝ) := by
    rintro _ ⟨⟨x, y, z⟩, hp, rfl⟩
    rw [Finset.mem_coe, mem_ternaryPrimitivePosFinset_iff] at hp
    rcases hp with ⟨hx1, hxX, hy1, hyY, hz1, hzZ, heq, hgcd⟩
    rw [Int.mem_ternaryPrimitiveSet_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have heqZ : (a : ℤ) * x + (b : ℤ) * y = (c : ℤ) * z := by exact_mod_cast heq
      linarith
    · dsimp [f]
      simpa [Int.gcd_natCast_natCast] using hgcd
    · dsimp [f]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
      exact_mod_cast hxX
    · dsimp [f]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y)]
      exact_mod_cast hyY
    · dsimp [f]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) z)]
      exact_mod_cast hzZ
  have hcard_le : (ternaryPrimitivePosFinset a b c X Y Z).card ≤
      (Int.ternaryPrimitiveSet (a : ℤ) (b : ℤ) (-(c : ℤ)) (X : ℝ) (Y : ℝ) (Z : ℝ)).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hf_inj]
    exact Set.ncard_le_ncard hmaps (Int.ternaryPrimitiveSet_finite _ _ _ _ _ _)
  have hcopZ : Int.gcd (a : ℤ) (Int.gcd (b : ℤ) (-(c : ℤ))) = 1 := by
    simpa [Int.gcd_neg, Int.gcd_natCast_natCast] using hcop
  have hbound := Int.ncard_ternaryPrimitiveSet_le
    (Int.natCast_ne_zero.mpr ha.ne') (Int.natCast_ne_zero.mpr hb.ne')
    (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hc.ne')) hcopZ
    (Nat.cast_pos.mpr hX) (Nat.cast_pos.mpr hY) (Nat.cast_pos.mpr hZ)
  have habs_a : |((a : ℤ) : ℝ)| = (a : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
  have habs_b : |((b : ℤ) : ℝ)| = (b : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)]
  have habs_c : |((-(c : ℤ) : ℤ) : ℝ)| = (c : ℝ) := by
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)]
  rw [habs_a, habs_b, habs_c] at hbound
  exact (by exact_mod_cast hcard_le : ((ternaryPrimitivePosFinset a b c X Y Z).card : ℝ) ≤ _).trans
    hbound

end Nat

end
