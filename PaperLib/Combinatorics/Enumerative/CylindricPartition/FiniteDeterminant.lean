module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.CylindricLGV
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Finite Gessel--Krattenthaler Cylindric Determinant Theorem

Size-preserving bijection between bounded cylindric partitions of skew shape $(L^r) / \nu / d$ and
cylindrically non-intersecting East--North lattice-path configurations, together with the finite
Gessel--Krattenthaler cylindric Lindström--Gessel--Viennot determinant formula (`[GK1997]`) over
any field.

## Main declarations

- `PaperLib.CylindricPartition.nonIntersecting_zero_id_iff_heights`: characterization of
  cylindrical non-intersection for $(k, \sigma) = (0, 1)$ via strict East-step height inequalities
  between adjacent rows (including cyclic wrap-around).
- `PaperLib.CylindricPartition.boundedToNonIntersecting`,
  `PaperLib.CylindricPartition.nonIntersectingToBounded`,
  `PaperLib.CylindricPartition.boundedCylindricPartitionEquivNonIntersecting`,
  `PaperLib.CylindricPartition.cylConfigWeight_boundedCylindricPartitionEquiv`: size-preserving
  bijection between `BoundedCylindricPartition c N L` and cylindrically non-intersecting path
  configurations for $L \ge \nu_0$, with `@[simp, grind =]` component and inverse evaluation
  lemmas.
- `PaperLib.CylindricPartition.gkDetExp`, `PaperLib.CylindricPartition.gkFiniteMat`,
  `PaperLib.CylindricPartition.det_gkFiniteMat_eq_zero_of_not_mem`,
  `PaperLib.CylindricPartition.gkBoundedPoly_eq_sum_det_box`,
  `PaperLib.CylindricPartition.gkBoundedPoly_eq_sum_det`: the finite Gessel--Krattenthaler
  cylindric determinant formula over any field $K$ with $q \ne 0$.
- `PaperLib.CylindricPartition.gkBoundedPoly_ones_zero_two_half`,
  `PaperLib.CylindricPartition.gkBoundedPoly_ones_one_two_half_ne_zero`: concrete non-vacuity
  witnesses on rank $3$ for $c = (1, 1, 1)$ at $q = 1 / 2 \in \mathbb{Q}$.
-/

public section

namespace PaperLib.CylindricPartition

/-! ### Height Characterization and Bijection with Bounded Cylindric Partitions -/

section FixedPointsAndBijection

variable {r : ℕ} [NeZero r]

private theorem exists_shared_vertex_of_yMin_le_yMax {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (P : LatticePath A₁ E₁) (Q : LatticePath A₂ E₂)
    (hA1 : A₁.1 ≤ A₂.1) (hA2 : A₂.2 < A₁.2)
    {x : ℤ} (hxA : A₂.1 ≤ x) (hxE1 : x ≤ E₁.1) (hxE2 : x ≤ E₂.1)
    (hle : P.yMin x ≤ Q.yMax x) :
    ∃ p : ℤ × ℤ, p ∈ P.vertices ∧ p ∈ Q.vertices := by
  set span : ℕ := (x - A₂.1).toNat
  have hex : ∃ m ≤ span, P.yMin (A₂.1 + (m : ℤ)) ≤ Q.yMax (A₂.1 + (m : ℤ)) :=
    ⟨span, le_rfl, by rw [show A₂.1 + (span : ℤ) = x by omega]; exact hle⟩
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  set x₀ : ℤ := A₂.1 + (m₀ : ℤ)
  have hx₀_ge : A₂.1 ≤ x₀ := by omega
  have hx₀_le : x₀ ≤ x := by omega
  have hoverlap : Q.yMin x₀ ≤ P.yMax x₀ := by
    by_cases hm0 : m₀ = 0
    · have hx0eq : x₀ = A₂.1 := by omega
      rw [hx0eq, Q.yMin_start]
      have h1 := P.yMin_mono hA1 (le_trans hxA hxE1)
      rw [P.yMin_start] at h1
      have h2 := P.yMin_le_yMax A₂.1
      omega
    · have hprev := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
      push Not at hprev
      have hlt := hprev (by omega)
      have heq' : A₂.1 + ((m₀ - 1 : ℕ) : ℤ) = x₀ - 1 := by omega
      rw [heq'] at hlt
      have hstep := Q.yMin_succ_eq_yMax (x := x₀ - 1) (by omega) (by omega)
      rw [sub_add_cancel] at hstep
      have hmono := P.yMax_mono (x₁ := x₀ - 1) (x₂ := x₀) (by omega) (by omega) (by omega)
      have hle' := P.yMin_le_yMax (x₀ - 1)
      omega
  refine ⟨(x₀, max (P.yMin x₀) (Q.yMin x₀)), ?_, ?_⟩
  · rw [P.mem_vertices_iff]
    exact ⟨by omega, by omega, le_max_left _ _, max_le (P.yMin_le_yMax x₀) hoverlap⟩
  · rw [Q.mem_vertices_iff]
    exact ⟨hx₀_ge, by omega, le_max_right _ _, max_le hm₀.2 (Q.yMin_le_yMax x₀)⟩

private theorem nonIntersecting_zero_id_imp_heights {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    {P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i)}
    (hni : IsCylNonIntersecting ⟨fun _ ↦ 0, by simp, 1, P⟩) :
    (∀ (i : Fin r) (hi : i.val + 1 < r) (t : ℕ) (ht : t < L - profileTail c i),
      (P ⟨i.val + 1, hi⟩).eastHeight ⟨t, by
          have := profileTail_antitone c (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
          have := profileTail_le_zero c ⟨i.val + 1, hi⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩ <
        (P i).eastHeight ⟨t, by
          have := profileTail_le_zero c i
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩) ∧
    (∀ (t : ℕ) (ht : t + profileSum c < L),
      (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
          have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩ - (r : ℤ) <
        (P ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩).eastHeight ⟨t + profileSum c, by
          simp only [cylShiftStart_def, cylEnd_def, profileTail_last]; omega⟩) := by
  let cfg : CylConfig c N L := ⟨fun _ ↦ 0, by simp, 1, P⟩
  have hdx : ∀ i : Fin r,
      ((cylEnd c N L i).1 - (cylShiftStart c i 0).1) = (L : ℤ) - (profileTail c i : ℤ) :=
    fun i ↦ by simp only [cylEnd_def, cylShiftStart_def]; ring
  have hd := (isCylNonIntersecting_iff_disjoint_translate cfg).mp hni
  constructor
  · intro i hi t ht
    set j : Fin r := ⟨i.val + 1, hi⟩
    set x : ℤ := (i.val : ℤ) + 1 + (t : ℤ)
    have _hnu_i := profileTail_le_zero c i
    have hnu_j : profileTail c j ≤ profileTail c i :=
      profileTail_antitone c (show i ≤ j by simp [j, Fin.le_def])
    have hj_val : (j.val : ℤ) = (i.val : ℤ) + 1 := by simp [j]
    have hymin_i : (P i).yMin x = (P i).eastHeight ⟨t, by rw [hdx i]; omega⟩ := by
      rw [LatticePath.yMin_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def, x]; omega)]
      congr 1; apply Fin.ext; simp only [cylShiftStart_def, x]; omega
    have hymax_j : (P j).yMax x = (P j).eastHeight ⟨t, by rw [hdx j]; omega⟩ := by
      rw [LatticePath.yMax_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def, x]; omega)]
      congr 1; apply Fin.ext; simp only [cylShiftStart_def, x]; omega
    by_contra hge; push Not at hge
    obtain ⟨p, hp_i, hp_j⟩ := exists_shared_vertex_of_yMin_le_yMax (P i) (P j)
      (by simp only [cylShiftStart_def]; omega)
      (by simp only [cylShiftStart_def]; omega)
      (x := x)
      (by simp only [cylShiftStart_def, x]; omega)
      (by simp only [cylEnd_def, x]; omega)
      (by simp only [cylEnd_def, x]; omega)
      (by rw [hymin_i, hymax_j]; exact hge)
    have htr : p ∈ ((P j).translate (0 * (cylPeriod c).1, 0 * (cylPeriod c).2)).vertices := by
      rw [LatticePath.mem_vertices_translate]; simpa using hp_j
    exact hd i j 0 (Or.inl fun h ↦ by have := congrArg Fin.val h; omega) p hp_i htr
  · intro t ht
    set i0 : Fin r := ⟨0, NeZero.pos r⟩
    set ilast : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
    set v : ℤ × ℤ := (1 * (cylPeriod c).1, 1 * (cylPeriod c).2)
    let Q := (P i0).translate v
    set x : ℤ := (r : ℤ) + (profileSum c : ℤ) + (t : ℤ)
    have hr : 0 < r := NeZero.pos r
    have hnu0 := profileTail_le_profileSum c i0
    have hnu0' : profileTail c ⟨0, NeZero.pos r⟩ ≤ profileSum c := hnu0
    have hilast_val : (ilast.val : ℤ) = (r : ℤ) - 1 := by simp only [ilast]; omega
    have hnulast : profileTail c ilast = 0 := profileTail_last c
    have hymin_last : (P ilast).yMin x =
        (P ilast).eastHeight ⟨t + profileSum c, by rw [hdx ilast, hnulast]; omega⟩ := by
      rw [LatticePath.yMin_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def, hnulast, x]; omega)]
      congr 1; apply Fin.ext; simp only [cylShiftStart_def, x]; omega
    have hymax_Q : Q.yMax x =
        (P i0).eastHeight ⟨t, by rw [hdx i0]; omega⟩ - (r : ℤ) := by
      have htr := (P i0).yMax_translate v (t : ℤ)
      have hxeq : (t : ℤ) + v.1 = x := by simp [v, cylPeriod_def, x]; ring
      rw [← hxeq, htr, LatticePath.yMax_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def, i0]; omega)]
      simp only [v, cylPeriod_def, one_mul]
      have hfin : (⟨((t : ℤ) - (cylShiftStart c i0 0).1).toNat, by
          simp only [cylShiftStart_def, cylEnd_def, i0]; omega⟩ :
          Fin ((cylEnd c N L i0).1 - (cylShiftStart c i0 0).1).toNat) =
          ⟨t, by rw [hdx i0]; omega⟩ := by
        apply Fin.ext; simp [cylShiftStart_def, i0]
      rw [hfin]; ring
    by_contra hge; push Not at hge
    obtain ⟨p, hp_last, hp_Q⟩ := exists_shared_vertex_of_yMin_le_yMax (P ilast) Q
      (by simp only [cylShiftStart_def, v, cylPeriod_def, ilast, i0]; omega)
      (by simp only [cylShiftStart_def, v, cylPeriod_def, ilast, i0]; omega)
      (x := x)
      (by simp only [cylShiftStart_def, v, cylPeriod_def, x, i0]; omega)
      (by simp only [cylEnd_def, hnulast, x, ilast]; omega)
      (by simp only [cylEnd_def, v, cylPeriod_def, x, i0]; omega)
      (by rw [hymin_last, hymax_Q]; exact hge)
    exact hd ilast i0 1 (Or.inr one_ne_zero) p hp_last hp_Q

private theorem heights_imp_step_yMax_lt_yMin {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    {P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i)}
    (hadj : ∀ (i : Fin r) (hi : i.val + 1 < r) (t : ℕ) (ht : t < L - profileTail c i),
      (P ⟨i.val + 1, hi⟩).eastHeight ⟨t, by
          have := profileTail_antitone c (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
          have := profileTail_le_zero c ⟨i.val + 1, hi⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩ <
        (P i).eastHeight ⟨t, by
          have := profileTail_le_zero c i
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩)
    (hwrap : ∀ (t : ℕ) (ht : t + profileSum c < L),
      (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
          have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩ - (r : ℤ) <
        (P ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩).eastHeight ⟨t + profileSum c, by
          simp only [cylShiftStart_def, cylEnd_def, profileTail_last]; omega⟩)
    (i : Fin r) (m : ℤ) (x : ℤ)
    (hx1 : (cylShiftStart c (nextIdx i) (if i.val + 1 < r then m else m + 1)).1 ≤ x)
    (hx2 : x ≤ (cylShiftEnd c N L i m).1) :
    ((P (nextIdx i)).translate
      ((if i.val + 1 < r then m else m + 1) * (cylPeriod c).1,
       (if i.val + 1 < r then m else m + 1) * (cylPeriod c).2)).yMax x <
      ((P i).translate (m * (cylPeriod c).1, m * (cylPeriod c).2)).yMin x := by
  have hdx : ∀ u : Fin r,
      ((cylEnd c N L u).1 - (cylShiftStart c u 0).1) = (L : ℤ) - (profileTail c u : ℤ) :=
    fun u ↦ by simp only [cylEnd_def, cylShiftStart_def]; ring
  have htr_i := (P i).yMin_translate (m * (cylPeriod c).1, m * (cylPeriod c).2)
    (x - m * (cylPeriod c).1)
  rw [sub_add_cancel] at htr_i
  rw [htr_i]
  by_cases hi : i.val + 1 < r
  · rw [ite_eq_left hi]
    have hni : nextIdx i = ⟨i.val + 1, hi⟩ := by ext; exact nextIdx_val_of_lt hi
    have htr_j := (P (nextIdx i)).yMax_translate (m * (cylPeriod c).1, m * (cylPeriod c).2)
      (x - m * (cylPeriod c).1)
    rw [sub_add_cancel] at htr_j
    rw [htr_j]
    have hnu_i := profileTail_le_zero c i
    have hnu_j : profileTail c ⟨i.val + 1, hi⟩ ≤ profileTail c i :=
      profileTail_antitone c (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
    set x' : ℤ := x - m * (cylPeriod c).1
    have hx1' : ((i.val : ℤ) + 1) ≤ x' := by
      simp only [cylShiftStart_def, ite_eq_left hi, hni] at hx1; dsimp only [x']; omega
    have hx2' : x' ≤ (L : ℤ) - (profileTail c i : ℤ) + (i.val : ℤ) := by
      simp only [cylShiftEnd_def, cylEnd_def] at hx2; dsimp only [x']; omega
    set t : ℕ := (x' - (i.val : ℤ) - 1).toNat
    have ht_lt : t < L - profileTail c i := by omega
    have hymin : (P i).yMin x' = (P i).eastHeight ⟨t, by rw [hdx i]; omega⟩ := by
      rw [LatticePath.yMin_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def]; omega)]
      congr 1; apply Fin.ext; simp [cylShiftStart_def, t]
    have hymax : (P (nextIdx i)).yMax x' =
        (P ⟨i.val + 1, hi⟩).eastHeight ⟨t, by rw [hdx ⟨i.val + 1, hi⟩]; omega⟩ := by
      rw [hni, LatticePath.yMax_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def]; omega)]
      congr 1; apply Fin.ext; simp only [cylShiftStart_def, t]; omega
    rw [hymin, hymax]
    have := hadj i hi t ht_lt; omega
  · rw [ite_eq_right hi]
    have hilast : i = ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ := by
      ext; simp only; have := i.isLt; omega
    have hni : nextIdx i = ⟨0, NeZero.pos r⟩ := by
      ext; exact nextIdx_val_last (by have := i.isLt; omega)
    have htr_j := (P (nextIdx i)).yMax_translate
      ((m + 1) * (cylPeriod c).1, (m + 1) * (cylPeriod c).2)
      (x - (m + 1) * (cylPeriod c).1)
    rw [sub_add_cancel] at htr_j
    rw [htr_j]
    set x' : ℤ := x - m * (cylPeriod c).1
    have hx1' : ((profileSum c + r : ℕ) : ℤ) ≤ x' := by
      simp only [cylShiftStart_def, ite_eq_right hi, hni, cylPeriod_def] at hx1
      dsimp only [x']; simp only [cylPeriod_def]; linarith
    have hx2' : x' ≤ (L : ℤ) + ((r - 1 : ℕ) : ℤ) := by
      simp only [cylShiftEnd_def, cylEnd_def, hilast, profileTail_last] at hx2
      dsimp only [x']; omega
    set t : ℕ := (x' - ((profileSum c + r : ℕ) : ℤ)).toNat
    have _hr_pos : 0 < r := NeZero.pos r
    have ht_lt : t + profileSum c < L := by omega
    have hymin : (P i).yMin x' =
        (P ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩).eastHeight
          ⟨t + profileSum c, by rw [hdx _, profileTail_last]; omega⟩ := by
      rw [hilast, LatticePath.yMin_def,
        dite_eq_left (by simp only [cylShiftStart_def, cylEnd_def, profileTail_last]; omega)]
      congr 1; apply Fin.ext; simp only [cylShiftStart_def, t]; omega
    have hymax : (P (nextIdx i)).yMax (x - (m + 1) * (cylPeriod c).1) =
        (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
          have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
          rw [hdx _]; omega⟩ := by
      have hsub : x - (m + 1) * (cylPeriod c).1 = (t : ℤ) := by
        have h1 : x - (m + 1) * (cylPeriod c).1 = x' - ((profileSum c + r : ℕ) : ℤ) := by
          simp only [x', cylPeriod_def]; ring
        rw [h1]; dsimp only [t]; omega
      rw [hni, hsub, LatticePath.yMax_def,
        dite_eq_left (by
          have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega)]
      congr 1; apply Fin.ext; simp [cylShiftStart_def]
    rw [hymin, hymax]
    have := hwrap t ht_lt
    simp only [cylPeriod_def]
    linarith

private theorem heights_imp_nonIntersecting_zero_id {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    {P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i)}
    (hadj : ∀ (i : Fin r) (hi : i.val + 1 < r) (t : ℕ) (ht : t < L - profileTail c i),
      (P ⟨i.val + 1, hi⟩).eastHeight ⟨t, by
          have := profileTail_antitone c (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
          have := profileTail_le_zero c ⟨i.val + 1, hi⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩ <
        (P i).eastHeight ⟨t, by
          have := profileTail_le_zero c i
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩)
    (hwrap : ∀ (t : ℕ) (ht : t + profileSum c < L),
      (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
          have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
          simp only [cylShiftStart_def, cylEnd_def]; omega⟩ - (r : ℤ) <
        (P ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩).eastHeight ⟨t + profileSum c, by
          simp only [cylShiftStart_def, cylEnd_def, profileTail_last]; omega⟩) :
    IsCylNonIntersecting ⟨fun _ ↦ 0, by simp, 1, P⟩ := by
  let cfg : CylConfig c N L := ⟨fun _ ↦ 0, by simp, 1, P⟩
  rw [isCylNonIntersecting_iff_disjoint_translate cfg]
  have hr : 0 < (r : ℤ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hstep_ineq := heights_imp_step_yMax_lt_yMin hL hadj hwrap
  have hgap : ∀ (k : ℕ), 1 ≤ k →
      ∀ (i₁ i₂ : Fin r) (m₁ m₂ : ℤ),
        (m₂ * (r : ℤ) + (i₂.val : ℤ)) - (m₁ * (r : ℤ) + (i₁.val : ℤ)) = (k : ℤ) →
        ∀ x : ℤ,
          (cylShiftStart c i₂ m₂).1 ≤ x → x ≤ (cylShiftEnd c N L i₁ m₁).1 →
          ((P i₂).translate (m₂ * (cylPeriod c).1, m₂ * (cylPeriod c).2)).yMax x <
            ((P i₁).translate (m₁ * (cylPeriod c).1, m₁ * (cylPeriod c).2)).yMin x := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro i₁ i₂ m₁ m₂ hdiff x hx1 hx2
      let i' : Fin r := nextIdx i₁
      let m' : ℤ := if i₁.val + 1 < r then m₁ else m₁ + 1
      have hstep_z : m' * (r : ℤ) + (i'.val : ℤ) = m₁ * (r : ℤ) + (i₁.val : ℤ) + 1 := by
        by_cases hi : i₁.val + 1 < r
        · simp only [m', i', ite_eq_left hi, nextIdx_val_of_lt hi]; push_cast; ring
        · have hlast : i₁.val + 1 = r := by have := i₁.isLt; omega
          simp only [m', i', ite_eq_right hi, nextIdx_val_last hlast]; push_cast; linarith
      by_cases hk0 : k = 0
      · subst hk0
        have hEq : m₂ * (r : ℤ) + (i₂.val : ℤ) = m' * (r : ℤ) + (i'.val : ℤ) := by omega
        have hi_eq : i₂ = i' := by
          have h1 := congrArg (· % (r : ℤ)) hEq
          simp only [Int.mul_add_emod_self_right,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i₂.isLt),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i'.isLt)] at h1
          exact Fin.ext (Int.ofNat.inj h1)
        subst hi_eq
        have hm_eq : m₂ = m' := by
          have : (m₂ - m') * (r : ℤ) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_right hr.ne']
        subst hm_eq
        exact hstep_ineq i₁ m₁ x hx1 hx2
      · have hSE_start : (cylShiftStart c i' m').1 < (cylShiftStart c i₂ m₂).1 :=
          (cylShiftStart_strict_SE c (by
            have hi2 : (i₂.val : ℤ) < (r : ℤ) := Nat.cast_lt.mpr i₂.isLt
            have hi' : (i'.val : ℤ) < (r : ℤ) := Nat.cast_lt.mpr i'.isLt
            rcases lt_trichotomy m' m₂ with hm | hm | hm
            · exact Or.inl hm
            · rw [hm] at hstep_z; exact Or.inr ⟨hm, by omega⟩
            · exfalso
              have _hm_le : m₂ + 1 ≤ m' := hm
              have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by omega
              have _hi'_nn : (0 : ℤ) ≤ (i'.val : ℤ) := Nat.cast_nonneg _
              have hdiff' :
                  m₂ * (r : ℤ) + (i₂.val : ℤ) - (m' * (r : ℤ) + (i'.val : ℤ)) = (k : ℤ) := by
                omega
              nlinarith)).1
        have hSE_end : (cylShiftEnd c N L i₁ m₁).1 < (cylShiftEnd c N L i' m').1 :=
          (cylShiftEnd_strict_SE c N L (by
            by_cases hi : i₁.val + 1 < r
            · exact Or.inr ⟨by simp [m', hi], by
                change i₁.val < (nextIdx i₁).val; rw [nextIdx_val_of_lt hi]; omega⟩
            · exact Or.inl (by simp [m', hi]))).1
        have h1 := hstep_ineq i₁ m₁ x (le_trans (le_of_lt hSE_start) hx1) hx2
        have h2 := ih (by omega) i' i₂ m' m₂ (by omega) x hx1 (le_trans hx2 (le_of_lt hSE_end))
        have hmid :=
          ((P i').translate (m' * (cylPeriod c).1, m' * (cylPeriod c).2)).yMin_le_yMax x
        exact lt_trans (lt_of_lt_of_le h2 hmid) h1
  intro i j m him p hp hq
  rw [LatticePath.mem_vertices_iff] at hp hq
  have hdiff_ne : (m * (r : ℤ) + (j.val : ℤ)) - (0 * (r : ℤ) + (i.val : ℤ)) ≠ 0 := by
    intro h0
    have hi : (i.val : ℤ) < (r : ℤ) := Nat.cast_lt.mpr i.isLt
    have hj : (j.val : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j.isLt
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · nlinarith
    · rcases him with hij | hm0
      · exact hij (Fin.ext (by omega))
      · exact hm0 rfl
    · nlinarith
  have hp_tr : p ∈ ((P i).translate (0 * (cylPeriod c).1, 0 * (cylPeriod c).2)).vertices := by
    rw [LatticePath.mem_vertices_translate]
    simpa using (LatticePath.mem_vertices_iff (P i) p).mpr hp
  have hq_tr : p ∈ ((P j).translate (m * (cylPeriod c).1, m * (cylPeriod c).2)).vertices :=
    (LatticePath.mem_vertices_iff _ p).mpr hq
  rw [LatticePath.mem_vertices_iff] at hp_tr hq_tr
  rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
  · have hlt_y := hgap ((0 * (r : ℤ) + (i.val : ℤ)) - (m * (r : ℤ) + (j.val : ℤ))).toNat
      (by omega) j i m 0 (by omega) p.1
      (by simpa [cylShiftStart_def] using hp_tr.1)
      (by simpa [cylShiftEnd_def, cylEnd_def] using hq_tr.2.1)
    omega
  · have hlt_y := hgap ((m * (r : ℤ) + (j.val : ℤ)) - (0 * (r : ℤ) + (i.val : ℤ))).toNat
      (by omega) i j 0 m (by omega) p.1
      (by simpa [cylShiftStart_def] using hq_tr.1)
      (by simpa [cylShiftEnd_def, cylEnd_def] using hp_tr.2.1)
    omega

/-- For a tuple of paths with `k = 0` and `perm = 1` (assuming `L ≥ profileTail c 0`),
cylindrical non-intersection is equivalent to the `r` adjacent non-intersection inequalities
between consecutive rows (including the cyclic wrap-around `P_{r-1}` vs `P_0 + v`). -/
theorem nonIntersecting_zero_id_iff_heights {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    (P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i)) :
    IsCylNonIntersecting ⟨fun _ ↦ 0, by simp, 1, P⟩ ↔
      (∀ (i : Fin r) (hi : i.val + 1 < r) (t : ℕ) (ht : t < L - profileTail c i),
        (P ⟨i.val + 1, hi⟩).eastHeight ⟨t, by
            have := profileTail_antitone c (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
            have := profileTail_le_zero c ⟨i.val + 1, hi⟩
            simp only [cylShiftStart_def, cylEnd_def]; omega⟩ <
          (P i).eastHeight ⟨t, by
            have := profileTail_le_zero c i
            simp only [cylShiftStart_def, cylEnd_def]; omega⟩) ∧
      (∀ (t : ℕ) (ht : t + profileSum c < L),
        (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
            have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
            simp only [cylShiftStart_def, cylEnd_def]; omega⟩ - (r : ℤ) <
          (P ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩).eastHeight ⟨t + profileSum c, by
            simp only [cylShiftStart_def, cylEnd_def, profileTail_last]; omega⟩) :=
  ⟨nonIntersecting_zero_id_imp_heights hL,
    fun ⟨h1, h2⟩ ↦ heights_imp_nonIntersecting_zero_id hL h1 h2⟩

/-- Forward map sending a bounded cylindric partition `Λ` (`L ≥ profileTail c 0`) to its
associated cylindrically non-intersecting path configuration. -/
@[expose] noncomputable def boundedToNonIntersecting {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L) (Λ : BoundedCylindricPartition c N L) :
    {cfg : CylConfig c N L // IsCylNonIntersecting cfg} := by
  have hx : ∀ i : Fin r, (cylShiftStart c i 0).1 ≤ (cylEnd c N L i).1 := fun i ↦ by
    have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
  have hy : ∀ i : Fin r, (cylShiftStart c i 0).2 ≤ (cylEnd c N L i).2 := fun i ↦ by
    simp only [cylEnd_def, cylShiftStart_def]; omega
  let f : ∀ i : Fin r,
      {g : Fin ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat → ℤ //
        Monotone g ∧ ∀ t, (cylShiftStart c i 0).2 ≤ g t ∧ g t ≤ (cylEnd c N L i).2} :=
    fun i ↦
      ⟨fun t ↦ (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) - (i.val : ℤ),
       fun a b hab ↦ by
         dsimp only
         have ha := Λ.val.antitone i (show L - profileTail c i - 1 - b.val ≤
           L - profileTail c i - 1 - a.val by omega)
         omega,
       fun t ↦ by
         dsimp only
         have hb := le_trans
           (Λ.val.part_le_maxPart i (L - profileTail c i - 1 - t.val)) Λ.property.1
         simp only [cylShiftStart_def, cylEnd_def]; omega⟩
  let P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i) := fun i ↦
    (LatticePath.equivMonotone (hx i) (hy i)).symm (f i)
  have hP_east : ∀ (i : Fin r) (t : Fin ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat),
      (P i).eastHeight t =
        (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) - (i.val : ℤ) := fun i t ↦ by
    have h := (LatticePath.equivMonotone (hx i) (hy i)).apply_symm_apply (f i)
    exact congrFun (congrArg Subtype.val h) t
  refine ⟨⟨fun _ ↦ 0, by simp, 1, P⟩, (nonIntersecting_zero_id_iff_heights hL P).mpr ⟨?_, ?_⟩⟩
  · intro i hi t ht
    rw [hP_east, hP_east]
    dsimp only
    have hsub := profileTail_eq_add_succ c hi
    have hprof := Λ.val.profile_le i (L - profileTail c i - 1 - t)
    have hni : nextIdx i = ⟨i.val + 1, hi⟩ := by ext; exact nextIdx_val_of_lt hi
    rw [hni] at hprof
    have hidx : L - profileTail c ⟨i.val + 1, hi⟩ - 1 - t =
        (L - profileTail c i - 1 - t) + c ⟨i.val + 1, hi⟩ := by omega
    rw [hidx]; omega
  · intro t ht
    rw [hP_east, hP_east]
    dsimp only
    have hlast : nextIdx ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = ⟨0, NeZero.pos r⟩ := by
      ext; exact nextIdx_val_last (by simp only; have := NeZero.pos r; omega)
    have hprof := Λ.val.profile_le ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
      (L - 0 - 1 - (t + profileSum c))
    rw [hlast] at hprof
    have hsum0 := profileTail_zero_add_head c
    have hidx : L - profileTail c ⟨0, NeZero.pos r⟩ - 1 - t =
        (L - 0 - 1 - (t + profileSum c)) + c ⟨0, NeZero.pos r⟩ := by omega
    simp only [profileTail_last]
    rw [hidx]; have := NeZero.pos r; omega

/-- Inverse map reconstructing a bounded cylindric partition (`L ≥ profileTail c 0`) from a
cylindrically non-intersecting path configuration. -/
@[expose] def nonIntersectingToBounded {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    (cfg : {cfg : CylConfig c N L // IsCylNonIntersecting cfg}) :
    BoundedCylindricPartition c N L := by
  have hlen : ∀ i : Fin r,
      ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat = L - profileTail c i := fun i ↦ by
    have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
  have hfix := fixedConfig_eq_zero_id cfg.property
  let P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i) := fun i ↦
    ⟨(cfg.val.paths i).steps, by
      have hstep := (cfg.val.paths i).endPoint_eq
      have hki : cfg.val.k i = 0 := congrFun hfix.1 i
      have hpi : cfg.val.perm i = i := by rw [hfix.2]; rfl
      have h1 : cylShiftStart c i (cfg.val.k i) = cylShiftStart c i 0 := by rw [hki]
      have h2 : cylEnd c N L (cfg.val.perm i) = cylEnd c N L i := by rw [hpi]
      rw [← h1, ← h2]; exact hstep⟩
  have hP_ni : IsCylNonIntersecting ⟨fun _ ↦ 0, by simp, 1, P⟩ := by
    have heq : (⟨fun _ ↦ 0, by simp, 1, P⟩ : CylConfig c N L) = cfg.val := by
      cases cfg with
      | mk cfg1 hni =>
        cases cfg1 with
        | mk k0 ks0 p0 ps0 =>
          dsimp only at hfix
          rcases hfix with ⟨rfl, rfl⟩
          rfl
    rw [heq]; exact cfg.property
  have hheights := (nonIntersecting_zero_id_iff_heights hL P).mp hP_ni
  let partFn : Fin r → ℕ → ℕ := fun i j ↦
    if hj : j < L - profileTail c i then
      ((P i).eastHeight ⟨L - profileTail c i - 1 - j, by rw [hlen i]; omega⟩ + (i.val : ℤ)).toNat
    else 0
  have hpart_int : ∀ (i : Fin r) (j : ℕ) (hj : j < L - profileTail c i),
      (partFn i j : ℤ) =
        (P i).eastHeight ⟨L - profileTail c i - 1 - j, by rw [hlen i]; omega⟩ + (i.val : ℤ) := by
    intro i j hj
    simp only [partFn, dite_eq_left hj]
    refine Int.toNat_of_nonneg ?_
    have hbd := ((P i).eastHeight_bounds ⟨L - profileTail c i - 1 - j, by rw [hlen i]; omega⟩).1
    simp only [cylShiftStart_def, zero_mul, add_zero] at hbd
    exact neg_le_iff_add_nonneg.mp hbd
  let Λ : CylindricPartition c :=
    { part := partFn
      antitone := fun i a b hab ↦ by
        by_cases hb : b < L - profileTail c i
        · have ha : a < L - profileTail c i := lt_of_le_of_lt hab hb
          have h1 := hpart_int i a ha; have h2 := hpart_int i b hb
          have hm := (P i).eastHeight_mono
            (a := ⟨L - profileTail c i - 1 - b, by rw [hlen i]; omega⟩)
            (b := ⟨L - profileTail c i - 1 - a, by rw [hlen i]; omega⟩)
            (by simp only [Fin.mk_le_mk]; omega)
          linarith
        · simp only [partFn, dite_eq_right hb, Nat.zero_le]
      eventually_zero := fun i ↦ ⟨L - profileTail c i, fun j hj ↦ by
        simp only [partFn, dite_eq_right (not_lt.mpr hj)]⟩
      profile_le := fun i j ↦ by
        by_cases hni_lt : j + c (nextIdx i) < L - profileTail c (nextIdx i)
        · by_cases hi : i.val + 1 < r
          · have hni : nextIdx i = ⟨i.val + 1, hi⟩ := by ext; exact nextIdx_val_of_lt hi
            have hsub := profileTail_eq_add_succ c hi
            have hj : j < L - profileTail c i := by rw [hni] at hni_lt; omega
            have h1 := hpart_int (nextIdx i) (j + c (nextIdx i)) hni_lt
            have h2 := hpart_int i j hj
            set t : ℕ := L - profileTail c i - 1 - j
            have ht : t < L - profileTail c i := by omega
            have hadj := hheights.1 i hi t ht
            have hidx1 : L - profileTail c (nextIdx i) - 1 - (j + c (nextIdx i)) = t := by
              rw [hni]; omega
            have hcast :
                (P (nextIdx i)).eastHeight
                  ⟨L - profileTail c (nextIdx i) - 1 - (j + c (nextIdx i)),
                    by rw [hlen _]; omega⟩ =
                (P ⟨i.val + 1, hi⟩).eastHeight ⟨t, by
                  have := profileTail_antitone c (show i ≤ ⟨i.val + 1, hi⟩ by simp [Fin.le_def])
                  have := profileTail_le_zero c ⟨i.val + 1, hi⟩
                  simp only [cylShiftStart_def, cylEnd_def]; omega⟩ := by
              have heq_f : ∀ (u v : Fin r) (_huv : u = v) (m₁ m₂ : ℕ) (_hm : m₁ = m₂)
                  (h1' : m₁ < ((cylEnd c N L u).1 - (cylShiftStart c u 0).1).toNat)
                  (h2' : m₂ < ((cylEnd c N L v).1 - (cylShiftStart c v 0).1).toNat),
                  (P u).eastHeight ⟨m₁, h1'⟩ = (P v).eastHeight ⟨m₂, h2'⟩ := by
                rintro u _ rfl m _ rfl _ _; rfl
              exact heq_f (nextIdx i) ⟨i.val + 1, hi⟩ hni _ t hidx1 _ _
            rw [hcast] at h1
            have hval : (nextIdx i).val = i.val + 1 := nextIdx_val_of_lt hi
            have hle_z : (partFn (nextIdx i) (j + c (nextIdx i)) : ℤ) ≤ (partFn i j : ℤ) := by
              dsimp only [t] at h1 hadj
              rw [hval] at h1
              push_cast at h1
              linarith
            exact Int.ofNat_le.mp hle_z
          · have hilast : i = ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ := by
              ext; simp only; have := i.isLt; omega
            have hni : nextIdx i = ⟨0, NeZero.pos r⟩ := by
              ext; exact nextIdx_val_last (by have := i.isLt; omega)
            have hsum0 := profileTail_zero_add_head c
            have hj : j < L - profileTail c i := by
              rw [hilast, profileTail_last]; rw [hni] at hni_lt; omega
            have h1 := hpart_int (nextIdx i) (j + c (nextIdx i)) hni_lt
            have h2 := hpart_int i j hj
            set t : ℕ := L - profileTail c ⟨0, NeZero.pos r⟩ - 1 - (j + c ⟨0, NeZero.pos r⟩)
            have ht : t + profileSum c < L := by rw [hni] at hni_lt; omega
            have hwr := hheights.2 t ht
            have hidx1 : L - profileTail c (nextIdx i) - 1 - (j + c (nextIdx i)) = t := by
              rw [hni]
            have hidx2 : L - profileTail c i - 1 - j = t + profileSum c := by
              rw [hilast, profileTail_last]; rw [hni] at hni_lt; omega
            have heq_f : ∀ (u v : Fin r) (_huv : u = v) (m₁ m₂ : ℕ) (_hm : m₁ = m₂)
                (h1' : m₁ < ((cylEnd c N L u).1 - (cylShiftStart c u 0).1).toNat)
                (h2' : m₂ < ((cylEnd c N L v).1 - (cylShiftStart c v 0).1).toNat),
                (P u).eastHeight ⟨m₁, h1'⟩ = (P v).eastHeight ⟨m₂, h2'⟩ := by
              rintro u _ rfl m _ rfl _ _; rfl
            rw [heq_f (nextIdx i) ⟨0, NeZero.pos r⟩ hni _ t hidx1 _
              (by have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩; rw [hlen]; omega)] at h1
            rw [heq_f i ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ hilast _ _ hidx2 _
              (by rw [hlen, profileTail_last]; omega)] at h2
            have hval1 : (nextIdx i).val = 0 := by rw [hni]
            have hval2 : i.val = r - 1 := by rw [hilast]
            have hle_z : (partFn (nextIdx i) (j + c (nextIdx i)) : ℤ) ≤ (partFn i j : ℤ) := by
              have hval1_z : ((nextIdx i).val : ℤ) = 0 := by rw [hval1]; rfl
              have _h1' : (partFn (nextIdx i) (j + c (nextIdx i)) : ℤ) =
                  (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
                    have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
                    simp only [cylShiftStart_def, cylEnd_def]; omega⟩ := by
                calc (partFn (nextIdx i) (j + c (nextIdx i)) : ℤ)
                    = (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
                        have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
                        rw [hlen]; omega⟩ + ((nextIdx i).val : ℤ) := h1
                  _ = (P ⟨0, NeZero.pos r⟩).eastHeight ⟨t, by
                        have := profileTail_le_profileSum c ⟨0, NeZero.pos r⟩
                        simp only [cylShiftStart_def, cylEnd_def]; omega⟩ + 0 :=
                      congrArg₂ (· + ·) rfl hval1_z
                  _ = _ := add_zero _
              have _hr_pos : 1 ≤ r := NeZero.pos r
              have hval2_z : (i.val : ℤ) = (r : ℤ) - 1 := by rw [hval2]; omega
              have _h2' : (partFn i j : ℤ) =
                  (P ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩).eastHeight
                    ⟨t + profileSum c, by
                      simp only [cylShiftStart_def, cylEnd_def, profileTail_last]; omega⟩ +
                    ((r : ℤ) - 1) :=
                h2.trans (congrArg₂ (· + ·) rfl hval2_z)
              linarith
            exact Int.ofNat_le.mp hle_z
        · simp only [partFn, dite_eq_right hni_lt, Nat.zero_le] }
  refine ⟨Λ, (Λ.maxPart_le_iff N).mpr fun i j ↦ ?_, fun i j hj ↦ ?_⟩
  · by_cases hlt : j < L - profileTail c i
    · have h1 := hpart_int i j hlt
      have hbd := ((P i).eastHeight_bounds ⟨L - profileTail c i - 1 - j, by rw [hlen i]; omega⟩).2
      simp only [cylEnd_def] at hbd
      exact Int.ofNat_le.mp (show (partFn i j : ℤ) ≤ (N : ℤ) by
        rw [h1]; exact le_sub_iff_add_le.mp hbd)
    · simp only [Λ, partFn, dite_eq_right hlt, Nat.zero_le]
  · simp only [Λ, partFn, dite_eq_right (not_lt.mpr hj)]

/-- Size-preserving bijection between `BoundedCylindricPartition c N L` and cylindrically
non-intersecting configurations `{cfg : CylConfig c N L // IsCylNonIntersecting cfg}`, valid
whenever `L ≥ profileTail c 0`. -/
@[expose] noncomputable def boundedCylindricPartitionEquivNonIntersecting
    {c : Fin r → ℕ} {N L : ℕ} (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L) :
    BoundedCylindricPartition c N L ≃
      {cfg : CylConfig c N L // IsCylNonIntersecting cfg} where
  toFun := boundedToNonIntersecting hL
  invFun := nonIntersectingToBounded hL
  left_inv Λ := by
    have hlen : ∀ i : Fin r,
        ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat = L - profileTail c i := fun i ↦ by
      have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
    have hx : ∀ i : Fin r, (cylShiftStart c i 0).1 ≤ (cylEnd c N L i).1 := fun i ↦ by
      have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
    have hy : ∀ i : Fin r, (cylShiftStart c i 0).2 ≤ (cylEnd c N L i).2 := fun i ↦ by
      simp only [cylEnd_def, cylShiftStart_def]; omega
    apply Subtype.ext; ext i j
    by_cases hj : j < L - profileTail c i
    · dsimp only [boundedToNonIntersecting, nonIntersectingToBounded]
      rw [dite_eq_left hj]
      let f : {g : Fin ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat → ℤ //
          Monotone g ∧ ∀ t, (cylShiftStart c i 0).2 ≤ g t ∧ g t ≤ (cylEnd c N L i).2} :=
        ⟨fun t ↦ (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) - (i.val : ℤ),
          fun a b hab ↦ by
            dsimp only
            have ha := Λ.val.antitone i (show L - profileTail c i - 1 - b.val ≤
              L - profileTail c i - 1 - a.val by omega)
            omega,
          fun t ↦ by
            dsimp only
            have hb := le_trans
              (Λ.val.part_le_maxPart i (L - profileTail c i - 1 - t.val)) Λ.property.1
            simp only [cylShiftStart_def, cylEnd_def]; omega⟩
      have hev := congrFun (congrArg Subtype.val
        ((LatticePath.equivMonotone (hx i) (hy i)).apply_symm_apply f))
        ⟨L - profileTail c i - 1 - j, by rw [hlen i]; omega⟩
      dsimp only [LatticePath.equivMonotone_apply] at hev
      change (((((LatticePath.equivMonotone (hx i) (hy i)).symm f).eastHeight
        ⟨L - profileTail c i - 1 - j, by rw [hlen i]; omega⟩) + (i.val : ℤ)).toNat) = Λ.val.part i j
      rw [hev]
      dsimp only [f]
      have hidx : L - profileTail c i - 1 - (L - profileTail c i - 1 - j) = j := by omega
      rw [hidx]; omega
    · dsimp only [boundedToNonIntersecting, nonIntersectingToBounded]
      rw [dite_eq_right hj]
      exact (Λ.property.2 i j (not_lt.mp hj)).symm
  right_inv cfg := by
    have hlen : ∀ i : Fin r,
        ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat = L - profileTail c i := fun i ↦ by
      have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
    have hx : ∀ i : Fin r, (cylShiftStart c i 0).1 ≤ (cylEnd c N L i).1 := fun i ↦ by
      have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
    have hy : ∀ i : Fin r, (cylShiftStart c i 0).2 ≤ (cylEnd c N L i).2 := fun i ↦ by
      simp only [cylEnd_def, cylShiftStart_def]; omega
    rcases cfg with ⟨⟨k0, ks0, p0, ps0⟩, hni⟩
    have hfix := fixedConfig_eq_zero_id hni
    dsimp only at hfix
    rcases hfix with ⟨rfl, rfl⟩
    apply Subtype.ext
    refine CylConfig.ext_steps rfl rfl fun i ↦ ?_
    dsimp only [boundedToNonIntersecting, nonIntersectingToBounded]
    suffices hpath : (LatticePath.equivMonotone (hx i) (hy i)).symm _ = ps0 i from
      congrArg LatticePath.steps hpath
    apply (LatticePath.equivMonotone (hx i) (hy i)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext; funext t
    dsimp only [LatticePath.equivMonotone_apply]
    have ht_lt : t.val < L - profileTail c i := hlen i ▸ t.isLt
    have ht : L - profileTail c i - 1 - t.val < L - profileTail c i := by omega
    rw [dite_eq_left ht]
    have hidx : L - profileTail c i - 1 - (L - profileTail c i - 1 - t.val) = t.val := by omega
    have hbd := ((ps0 i).eastHeight_bounds t).1
    simp only [cylShiftStart_def, zero_mul, add_zero] at hbd
    have hfin : (⟨L - profileTail c i - 1 - (L - profileTail c i - 1 - t.val),
        hidx.symm ▸ t.isLt⟩ : Fin ((cylEnd c N L i).1 - (cylShiftStart c i 0).1).toNat) = t :=
      Fin.ext hidx
    rw [hfin]
    have hnn : 0 ≤ (ps0 i).eastHeight t + (i.val : ℤ) := neg_le_iff_add_nonneg.mp hbd
    change (((ps0 i).eastHeight t + (i.val : ℤ)).toNat : ℤ) - (i.val : ℤ) = (ps0 i).eastHeight t
    rw [Int.toNat_of_nonneg hnn]; ring

@[simp, grind =]
theorem boundedCylindricPartitionEquivNonIntersecting_k {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L) (Λ : BoundedCylindricPartition c N L) :
    (boundedCylindricPartitionEquivNonIntersecting hL Λ).val.k = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem boundedCylindricPartitionEquivNonIntersecting_perm {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L) (Λ : BoundedCylindricPartition c N L) :
    (boundedCylindricPartitionEquivNonIntersecting hL Λ).val.perm = 1 := rfl

@[simp, grind =]
theorem boundedCylindricPartitionEquivNonIntersecting_eastHeight {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L) (Λ : BoundedCylindricPartition c N L)
    (i : Fin r)
    (t : Fin ((cylEnd c N L ((boundedCylindricPartitionEquivNonIntersecting hL Λ).val.perm i)).1 -
      (cylShiftStart c i ((boundedCylindricPartitionEquivNonIntersecting hL Λ).val.k i)).1).toNat) :
    ((boundedCylindricPartitionEquivNonIntersecting hL Λ).val.paths i).eastHeight t =
      (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) - (i.val : ℤ) := by
  have hx : (cylShiftStart c i 0).1 ≤ (cylEnd c N L i).1 := by
    have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega
  have hy : (cylShiftStart c i 0).2 ≤ (cylEnd c N L i).2 := by
    simp only [cylEnd_def, cylShiftStart_def]; omega
  exact congrFun (congrArg Subtype.val ((LatticePath.equivMonotone hx hy).apply_symm_apply _)) t

@[simp, grind =]
theorem boundedCylindricPartitionEquivNonIntersecting_symm_part {c : Fin r → ℕ} {N L : ℕ}
    (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    (P : ∀ i : Fin r, LatticePath (cylShiftStart c i 0) (cylEnd c N L i))
    (hni : IsCylNonIntersecting ⟨fun _ ↦ 0, by simp, 1, P⟩) (i : Fin r) (j : ℕ) :
    ((boundedCylindricPartitionEquivNonIntersecting hL).symm
        ⟨⟨fun _ ↦ 0, by simp, 1, P⟩, hni⟩).val.part i j =
      if hj : j < L - profileTail c i then
        ((P i).eastHeight ⟨L - profileTail c i - 1 - j, by
          have := profileTail_le_zero c i; simp only [cylEnd_def, cylShiftStart_def]; omega⟩ +
          (i.val : ℤ)).toNat
      else 0 := rfl

/-- The bijection `boundedCylindricPartitionEquivNonIntersecting` sends each bounded cylindric
partition `Λ` to a non-intersecting path configuration whose `cylConfigWeight` equals `Λ.1.size`. -/
theorem cylConfigWeight_boundedCylindricPartitionEquiv
    {c : Fin r → ℕ} {N L : ℕ} (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    (Λ : BoundedCylindricPartition c N L) :
    cylConfigWeight (boundedCylindricPartitionEquivNonIntersecting hL Λ).val =
      (Λ.val.size : ℤ) := by
  set cfg := (boundedCylindricPartitionEquivNonIntersecting hL Λ).val
  have hlen (i : Fin r) :
      ((cylEnd c N L (cfg.perm i)).1 - (cylShiftStart c i (cfg.k i)).1).toNat =
        L - profileTail c i := by
    have := profileTail_le_zero c i
    simp only [cfg, boundedCylindricPartitionEquivNonIntersecting_k,
      boundedCylindricPartitionEquivNonIntersecting_perm, Equiv.Perm.one_apply, cylEnd_def,
      cylShiftStart_def]; omega
  rw [cylConfigWeight_def,
    Λ.val.size_eq_sum (L := L) (fun i j hj ↦ Λ.property.2 i j (le_trans (Nat.sub_le L _) hj))]
  push_cast
  have hphi : windingPhi c cfg.k = 0 := by simp [cfg]
  rw [hphi, sub_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (cfg.paths i).sum_eastHeight_eq_eastHeightSum]
  have heast (t : Fin ((cylEnd c N L (cfg.perm i)).1 - (cylShiftStart c i (cfg.k i)).1).toNat) :
      (cfg.paths i).eastHeight t =
        (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) - (i.val : ℤ) :=
    boundedCylindricPartitionEquivNonIntersecting_eastHeight hL Λ i t
  simp_rw [heast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hlen i, nsmul_eq_mul]
  have hnu := profileTail_le_zero c i
  have hcast : ((L - profileTail c i : ℕ) : ℤ) = (L : ℤ) - (profileTail c i : ℤ) := by omega
  have hsum_eq := Fintype.sum_equiv (finCongr (hlen i))
    (fun t : Fin ((cylEnd c N L (cfg.perm i)).1 - (cylShiftStart c i (cfg.k i)).1).toNat ↦
      (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ))
    (fun t : Fin (L - profileTail c i) ↦ (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ))
    (fun _ ↦ rfl)
  rw [hcast, hsum_eq, show (∑ t : Fin (L - profileTail c i),
      (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ)) -
      ((L : ℤ) - (profileTail c i : ℤ)) * (i.val : ℤ) +
      (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ)) =
      ∑ t : Fin (L - profileTail c i), (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) by ring]
  have hrev :
      ∑ t : Fin (L - profileTail c i), (Λ.val.part i (L - profileTail c i - 1 - t.val) : ℤ) =
      ∑ j ∈ Finset.range (L - profileTail c i), (Λ.val.part i j : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (Λ.val.part i j : ℤ)) (L - profileTail c i)]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun t ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2; omega
  rw [hrev]
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le L _)) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; simp [Λ.property.2 i j hj]

end FixedPointsAndBijection

/-! ### Finite Cylindric Determinant Formula -/

section FiniteDeterminant

variable {r : ℕ}

/-- Exponent of `q` in the `(i, j)` entry of the Gessel--Krattenthaler cylindric determinant
matrix (using 0-indexed `i, j : Fin r`). -/
@[expose] def gkDetExp (c : Fin r → ℕ) (k : Fin r → ℤ) (i j : Fin r) : ℤ :=
  (r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (k i * (k i - 1) / 2) +
    ((profileSum c + r : ℕ) : ℤ) * ((i.val : ℤ) + 1) * k i +
    ((profileTail c j : ℤ) - ((j.val : ℤ) + 1)) *
      ((r : ℤ) * k i + (i.val : ℤ) - (j.val : ℤ))

theorem gkDetExp_def (c : Fin r → ℕ) (k : Fin r → ℤ) (i j : Fin r) :
    gkDetExp c k i j =
      (r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (k i * (k i - 1) / 2) +
        ((profileSum c + r : ℕ) : ℤ) * ((i.val : ℤ) + 1) * k i +
        ((profileTail c j : ℤ) - ((j.val : ℤ) + 1)) *
          ((r : ℤ) * k i + (i.val : ℤ) - (j.val : ℤ)) := rfl

/-- The `r × r` matrix in the finite Gessel--Krattenthaler cylindric determinant formula for
shape `(L^r) / ν / d` and maximum part at most `N`. -/
@[expose] def gkFiniteMat {K : Type*} [Field K] (c : Fin r → ℕ) (N L : ℕ) (q : K)
    (k : Fin r → ℤ) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j ↦
    q ^ gkDetExp c k i j *
      qBinomZ q ((N : ℤ) + (L : ℤ) - (profileTail c j : ℤ) - (profileSum c : ℤ) * k i)
        ((L : ℤ) - (profileTail c j : ℤ) - ((profileSum c + r : ℕ) : ℤ) * k i +
          (j.val : ℤ) - (i.val : ℤ))

@[simp, grind =]
theorem gkFiniteMat_apply {K : Type*} [Field K] (c : Fin r → ℕ) (N L : ℕ) (q : K)
    (k : Fin r → ℤ) (i j : Fin r) :
    gkFiniteMat c N L q k i j =
      q ^ gkDetExp c k i j *
        qBinomZ q ((N : ℤ) + (L : ℤ) - (profileTail c j : ℤ) - (profileSum c : ℤ) * k i)
          ((L : ℤ) - (profileTail c j : ℤ) - ((profileSum c + r : ℕ) : ℤ) * k i +
            (j.val : ℤ) - (i.val : ℤ)) := rfl

private theorem two_mul_ediv_two' (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

/-- Algebraic exponent identity connecting the path-enumeration exponents
`∑_i (dx_i * Ay_i) - Φ(k) + ∑_i i * (L - ν_i)` to `∑_i gkDetExp c k i (σ i)`. -/
private theorem sum_gkDetExp_eq {c : Fin r → ℕ} {L : ℕ} {k : Fin r → ℤ}
    (hk : ∑ i : Fin r, k i = 0) (σ : Equiv.Perm (Fin r)) :
    (∑ i : Fin r,
      (((cylEnd c 0 L (σ i)).1 - (cylShiftStart c i (k i)).1) * (cylShiftStart c i (k i)).2)) -
      windingPhi c k + ∑ i : Fin r, (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ)) =
      ∑ i : Fin r, gkDetExp c k i (σ i) := by
  have hsum_σval : ∑ i : Fin r, ((σ i).val : ℤ) = ∑ i : Fin r, (i.val : ℤ) :=
    Fintype.sum_equiv σ (fun i ↦ ((σ i).val : ℤ)) (fun i ↦ (i.val : ℤ)) (fun _ ↦ rfl)
  have hsum_σsq : ∑ i : Fin r, ((σ i).val : ℤ) ^ 2 = ∑ i : Fin r, (i.val : ℤ) ^ 2 :=
    Fintype.sum_equiv σ (fun i ↦ ((σ i).val : ℤ) ^ 2) (fun i ↦ (i.val : ℤ) ^ 2) (fun _ ↦ rfl)
  have hsum_σnu_val : ∑ i : Fin r, ((σ i).val : ℤ) * (profileTail c (σ i) : ℤ) =
      ∑ i : Fin r, (i.val : ℤ) * (profileTail c i : ℤ) :=
    Fintype.sum_equiv σ (fun i ↦ ((σ i).val : ℤ) * (profileTail c (σ i) : ℤ))
      (fun i ↦ (i.val : ℤ) * (profileTail c i : ℤ)) (fun _ ↦ rfl)
  have hsum_k2 : ∑ i : Fin r, (2 * (k i * (k i - 1) / 2)) = ∑ i : Fin r, k i ^ 2 := by
    have h1 : ∀ i : Fin r, 2 * (k i * (k i - 1) / 2) = k i ^ 2 - k i := fun i ↦ by
      have := two_mul_ediv_two' (k i); linarith
    simp_rw [h1, Finset.sum_sub_distrib, hk, sub_zero]
  have hterm : ∀ i : Fin r,
      gkDetExp c k i (σ i) -
        (((cylEnd c 0 L (σ i)).1 - (cylShiftStart c i (k i)).1) *
            (cylShiftStart c i (k i)).2 -
          ((r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (k i * (k i - 1) / 2) +
            (r : ℤ) * (i.val : ℤ) * k i)) =
        ((r : ℤ) * ((profileSum c + r : ℕ) : ℤ)) * (2 * (k i * (k i - 1) / 2) - k i ^ 2) +
          ((profileSum c + r : ℕ) : ℤ) * k i +
          (r : ℤ) * ((L : ℤ) - 1) * k i +
          (L : ℤ) * (i.val : ℤ) -
          ((σ i).val : ℤ) * (profileTail c (σ i) : ℤ) +
          (((σ i).val : ℤ) ^ 2 - (i.val : ℤ) ^ 2) +
          (((σ i).val : ℤ) - (i.val : ℤ)) := fun i ↦ by
    simp only [gkDetExp_def, cylEnd_def, cylShiftStart_def, cylPeriod_def]; ring
  have hcomb :
      (∑ i : Fin r, gkDetExp c k i (σ i)) -
        ((∑ i : Fin r,
          (((cylEnd c 0 L (σ i)).1 - (cylShiftStart c i (k i)).1) *
            (cylShiftStart c i (k i)).2)) - windingPhi c k) =
      ∑ i : Fin r,
        (gkDetExp c k i (σ i) -
          (((cylEnd c 0 L (σ i)).1 - (cylShiftStart c i (k i)).1) *
              (cylShiftStart c i (k i)).2 -
            ((r : ℤ) * ((profileSum c + r : ℕ) : ℤ) * (k i * (k i - 1) / 2) +
              (r : ℤ) * (i.val : ℤ) * k i))) := by
    simp only [windingPhi_def, Finset.sum_sub_distrib]
  have hsum1 :
      ∑ i : Fin r,
        (((r : ℤ) * ((profileSum c + r : ℕ) : ℤ)) * (2 * (k i * (k i - 1) / 2) - k i ^ 2) +
          ((profileSum c + r : ℕ) : ℤ) * k i +
          (r : ℤ) * ((L : ℤ) - 1) * k i +
          (L : ℤ) * (i.val : ℤ) -
          ((σ i).val : ℤ) * (profileTail c (σ i) : ℤ) +
          (((σ i).val : ℤ) ^ 2 - (i.val : ℤ) ^ 2) +
          (((σ i).val : ℤ) - (i.val : ℤ))) =
      ∑ i : Fin r, (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_k2,
      sub_self, mul_zero, zero_add, hk, hsum_σnu_val, hsum_σsq, hsum_σval, add_zero]
    have hmulL : (L : ℤ) * ∑ i : Fin r, (i.val : ℤ) = ∑ i : Fin r, (L : ℤ) * (i.val : ℤ) :=
      Finset.mul_sum ..
    rw [hmulL, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfinal : (∑ i : Fin r, gkDetExp c k i (σ i)) -
      ((∑ i : Fin r,
        (((cylEnd c 0 L (σ i)).1 - (cylShiftStart c i (k i)).1) *
          (cylShiftStart c i (k i)).2)) - windingPhi c k) =
      ∑ i : Fin r, (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ)) := by
    rw [hcomb]; simp_rw [hterm]; exact hsum1
  linarith

variable [NeZero r]

/-- Whenever `k : Fin r → ℤ` has `∑ i, k i = 0` and falls outside `zeroSumBox r N`, the finite
determinant `(gkFiniteMat c N L q k).det` vanishes. -/
theorem det_gkFiniteMat_eq_zero_of_not_mem {K : Type*} [Field K] (c : Fin r → ℕ) (N L : ℕ)
    (q : K) {k : Fin r → ℤ} (hsum : ∑ i : Fin r, k i = 0)
    (hout : k ∉ zeroSumBox r (N : ℤ)) :
    (gkFiniteMat c N L q k).det = 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hneg : ∃ i : Fin r, (N : ℤ) + (r : ℤ) * k i + (i.val : ℤ) - ((σ i).val : ℤ) < 0 := by
    by_contra hall; push Not at hall
    exact hout (mem_zeroSumBox.mpr ⟨winding_bound_of_nonneg hsum hall, hsum⟩)
  obtain ⟨i, hi⟩ := hneg
  have hzero : (gkFiniteMat c N L q k).transpose (σ i) i = 0 := by
    simp only [Matrix.transpose_apply, gkFiniteMat_apply]
    rw [qBinomZ_of_lt q (by push_cast; linarith), mul_zero]
  rw [Finset.prod_eq_zero (f := fun j ↦ (gkFiniteMat c N L q k).transpose (σ j) j)
    (Finset.mem_univ i) hzero, mul_zero]

private theorem sum_cylConfig_eq_sum_nonIntersecting {K : Type*} [Field K]
    {c : Fin r → ℕ} {N L : ℕ} [Fintype (CylConfig c N L)]
    [DecidablePred (IsCylNonIntersecting (c := c) (N := N) (L := L))] (q : K) :
    ∑ cfg : CylConfig c N L, ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg =
      ∑ cfg ∈ Finset.univ.filter (fun cfg : CylConfig c N L ↦ IsCylNonIntersecting cfg),
        ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg := by
  let f : CylConfig c N L → K := fun cfg ↦
    ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg
  have hsplit : ∑ cfg : CylConfig c N L, f cfg =
      (∑ cfg ∈ Finset.univ.filter (fun cfg : CylConfig c N L ↦ IsCylNonIntersecting cfg), f cfg) +
      (∑ cfg ∈ Finset.univ.filter (fun cfg : CylConfig c N L ↦ ¬ IsCylNonIntersecting cfg),
        f cfg) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  have hzero :
      ∑ cfg ∈ Finset.univ.filter (fun cfg : CylConfig c N L ↦ ¬ IsCylNonIntersecting cfg),
        f cfg = 0 := by
    let S_int : Finset (CylConfig c N L) :=
      Finset.univ.filter (fun cfg : CylConfig c N L ↦ ¬ IsCylNonIntersecting cfg)
    let S_pos : Finset (CylConfig c N L) := S_int.filter (fun cfg ↦ Equiv.Perm.sign cfg.perm = 1)
    let S_neg : Finset (CylConfig c N L) := S_int.filter (fun cfg ↦ Equiv.Perm.sign cfg.perm ≠ 1)
    have hmaps_int : ∀ cfg ∈ S_int, cylInvolution cfg ∈ S_int := fun cfg hcfg ↦ by
      rw [Finset.mem_filter] at hcfg ⊢
      refine ⟨Finset.mem_univ _, fun hni ↦ hcfg.2 ?_⟩
      have hback := cylInvolution_of_nonIntersecting hni
      rw [cylInvolution_involutive] at hback
      rwa [hback]
    have hpair : ∑ cfg ∈ S_pos, f cfg = -∑ cfg ∈ S_neg, f cfg := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' cylInvolution cylInvolution ?_ ?_
        (fun cfg _ ↦ cylInvolution_involutive cfg) (fun cfg _ ↦ cylInvolution_involutive cfg)
        fun cfg hcfg ↦ ?_
      · intro cfg hcfg
        rw [Finset.mem_filter] at hcfg ⊢
        refine ⟨hmaps_int cfg hcfg.1, ?_⟩
        rw [cylInvolution_sign_of_not_nonIntersecting (Finset.mem_filter.mp hcfg.1).2, hcfg.2]
        decide
      · intro cfg hcfg
        rw [Finset.mem_filter] at hcfg ⊢
        refine ⟨hmaps_int cfg hcfg.1, ?_⟩
        have hne1 : Equiv.Perm.sign cfg.perm = -1 :=
          (Int.units_eq_one_or (Equiv.Perm.sign cfg.perm)).resolve_left hcfg.2
        rw [cylInvolution_sign_of_not_nonIntersecting (Finset.mem_filter.mp hcfg.1).2, hne1,
          neg_neg]
      · rw [Finset.mem_filter] at hcfg
        simp only [f, cylInvolution_weight,
          cylInvolution_sign_of_not_nonIntersecting (Finset.mem_filter.mp hcfg.1).2,
          Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    have hpart : ∑ cfg ∈ S_int, f cfg = (∑ cfg ∈ S_pos, f cfg) + ∑ cfg ∈ S_neg, f cfg :=
      (Finset.sum_filter_add_sum_filter_not S_int (fun cfg ↦ Equiv.Perm.sign cfg.perm = 1) f).symm
    change ∑ cfg ∈ S_int, f cfg = 0
    rw [hpart, hpair, neg_add_cancel]
  change ∑ cfg : CylConfig c N L, f cfg = _
  rw [hsplit, hzero, add_zero]

/-- Finite Gessel--Krattenthaler cylindric determinant formula: for any rank `r ≥ 1`, profile
`c : Fin r → ℕ`, `N L : ℕ` with `L ≥ profileTail c 0`, box bound `B ≥ N`, and field `K` with
`q ≠ 0`, `gkBoundedPoly c N L q` equals `∑ k ∈ zeroSumBox r B, (gkFiniteMat c N L q k).det`. -/
theorem gkBoundedPoly_eq_sum_det_box {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (c : Fin r → ℕ) (N L : ℕ) (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L)
    {B : ℤ} (hB : (N : ℤ) ≤ B) :
    gkBoundedPoly c N L q =
      ∑ k ∈ zeroSumBox r B, (gkFiniteMat c N L q k).det := by
  classical
  have hbox : ∑ k ∈ zeroSumBox r B, (gkFiniteMat c N L q k).det =
      ∑ k ∈ zeroSumBox r (N : ℤ), (gkFiniteMat c N L q k).det :=
    (Finset.sum_subset (zeroSumBox_mono hB) fun k hk hnot ↦
      det_gkFiniteMat_eq_zero_of_not_mem c N L q (mem_zeroSumBox.mp hk).2 hnot).symm
  rw [hbox]
  let ConfigSigma : Type :=
    (k : {k : Fin r → ℤ // k ∈ zeroSumBox r (N : ℤ)}) ×
    (σ : Equiv.Perm (Fin r)) ×
    (∀ i : Fin r, LatticePath (cylShiftStart c i (k.val i)) (cylEnd c N L (σ i)))
  let toConfig : ConfigSigma → CylConfig c N L := fun x ↦
    ⟨x.1.val, (mem_zeroSumBox.mp x.1.property).2, x.2.1, x.2.2⟩
  let ofConfig : CylConfig c N L → ConfigSigma := fun cfg ↦
    ⟨⟨cfg.k, cfg.k_mem_zeroSumBox⟩, cfg.perm, cfg.paths⟩
  let cfgEquiv : ConfigSigma ≃ CylConfig c N L :=
    { toFun := toConfig, invFun := ofConfig
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have instFin : Fintype (CylConfig c N L) := Fintype.ofEquiv ConfigSigma cfgEquiv
  have hprod_zpow : ∀ (f : Fin r → ℤ), ∏ i : Fin r, q ^ f i = q ^ (∑ i : Fin r, f i) := fun f ↦ by
    have haux : ∀ s : Finset (Fin r), ∏ i ∈ s, q ^ f i = q ^ (∑ i ∈ s, f i) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hq0, ih]
    exact haux Finset.univ
  have hdet_expand :
      ∑ k ∈ zeroSumBox r (N : ℤ), (gkFiniteMat c N L q k).det =
        ∑ cfg : CylConfig c N L,
          ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg := by
    rw [← Fintype.sum_equiv cfgEquiv
      (fun x : ConfigSigma ↦ ((Equiv.Perm.sign x.2.1 : ℤ) : K) * q ^ cylConfigWeight (toConfig x))
      (fun cfg : CylConfig c N L ↦ ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (zeroSumBox r (N : ℤ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin r, (gkFiniteMat c N L q k.val) i (σ i) =
      ∑ P : (∀ i : Fin r, LatticePath (cylShiftStart c i (k.val i)) (cylEnd c N L (σ i))),
        ((Equiv.Perm.sign σ : ℤ) : K) * q ^ cylConfigWeight (toConfig ⟨k, σ, P⟩)
    rw [← Finset.mul_sum]
    congr 1
    have hprod_paths :
        ∑ P : (∀ i : Fin r, LatticePath (cylShiftStart c i (k.val i)) (cylEnd c N L (σ i))),
          q ^ cylConfigWeight (toConfig ⟨k, σ, P⟩) =
        q ^ (-windingPhi c k.val + ∑ i : Fin r, (i.val : ℤ) * ((L : ℤ) - (profileTail c i : ℤ))) *
          ∏ i : Fin r,
            ∑ P : LatticePath (cylShiftStart c i (k.val i)) (cylEnd c N L (σ i)),
              q ^ eastHeightSum (cylShiftStart c i (k.val i)) P.steps := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [hprod_zpow, ← zpow_add₀ hq0, cylConfigWeight_def]
      congr 1; simp only [toConfig]; ring
    rw [hprod_paths]
    have hfactor : ∀ i : Fin r,
        ∑ P : LatticePath (cylShiftStart c i (k.val i)) (cylEnd c N L (σ i)),
          q ^ eastHeightSum (cylShiftStart c i (k.val i)) P.steps =
        q ^ (((cylEnd c 0 L (σ i)).1 - (cylShiftStart c i (k.val i)).1) *
            (cylShiftStart c i (k.val i)).2) *
          qBinomZ q ((N : ℤ) + (L : ℤ) - (profileTail c (σ i) : ℤ) - (profileSum c : ℤ) * k.val i)
            ((L : ℤ) - (profileTail c (σ i) : ℤ) - ((profileSum c + r : ℕ) : ℤ) * k.val i +
              ((σ i).val : ℤ) - (i.val : ℤ)) := fun i ↦ by
      have hdx_eq : (cylEnd c N L (σ i)).1 - (cylShiftStart c i (k.val i)).1 =
          (L : ℤ) - (profileTail c (σ i) : ℤ) - ((profileSum c + r : ℕ) : ℤ) * k.val i +
            ((σ i).val : ℤ) - (i.val : ℤ) := by
        simp only [cylEnd_def, cylShiftStart_def, cylPeriod_def]; ring
      have hdy_eq : (cylEnd c N L (σ i)).2 - (cylShiftStart c i (k.val i)).2 =
          (N : ℤ) + (r : ℤ) * k.val i + (i.val : ℤ) - ((σ i).val : ℤ) := by
        simp only [cylEnd_def, cylShiftStart_def, cylPeriod_def]; ring
      have hdx0 : (cylEnd c 0 L (σ i)).1 = (cylEnd c N L (σ i)).1 := rfl
      by_cases hle : (cylShiftStart c i (k.val i)).1 ≤ (cylEnd c N L (σ i)).1 ∧
          (cylShiftStart c i (k.val i)).2 ≤ (cylEnd c N L (σ i)).2
      · rw [LatticePath.sum_zpow_eastHeightSum_eq_qBinom hq0 hle.1 hle.2, hdx0]
        congr 1
        have htop : (cylEnd c N L (σ i)).1 - (cylShiftStart c i (k.val i)).1 +
            ((cylEnd c N L (σ i)).2 - (cylShiftStart c i (k.val i)).2) =
            (N : ℤ) + (L : ℤ) - (profileTail c (σ i) : ℤ) - (profileSum c : ℤ) * k.val i := by
          rw [hdx_eq, hdy_eq]; push_cast; ring
        rw [htop, hdx_eq, qBinomZ_of_nonneg q (by omega) (by omega)]
      · rw [LatticePath.sum_zpow_eastHeightSum_eq_zero_of_not_le q hle]
        rw [not_and_or, not_le, not_le] at hle
        rcases hle with hx | hy
        · rw [qBinomZ_of_neg_right q (by omega), mul_zero]
        · rw [qBinomZ_of_lt q (by push_cast; linarith), mul_zero]
    simp_rw [hfactor, Finset.prod_mul_distrib, gkFiniteMat_apply, Finset.prod_mul_distrib,
      hprod_zpow, ← mul_assoc, ← zpow_add₀ hq0]
    rw [← sum_gkDetExp_eq (mem_zeroSumBox.mp k.property).2 σ]
    exact congrArg (· * _) (congrArg (q ^ ·) (by ring))
  rw [hdet_expand, sum_cylConfig_eq_sum_nonIntersecting q, gkBoundedPoly_def]
  have hfilter_eq :
      ∑ cfg ∈ Finset.univ.filter (fun cfg : CylConfig c N L ↦ IsCylNonIntersecting cfg),
        ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg =
      ∑ cfg : {cfg : CylConfig c N L // IsCylNonIntersecting cfg},
        ((Equiv.Perm.sign cfg.val.perm : ℤ) : K) * q ^ cylConfigWeight cfg.val :=
    Finset.sum_subtype (Finset.univ.filter (fun cfg : CylConfig c N L ↦ IsCylNonIntersecting cfg))
      (fun cfg ↦ by simp)
      (fun cfg ↦ ((Equiv.Perm.sign cfg.perm : ℤ) : K) * q ^ cylConfigWeight cfg)
  rw [hfilter_eq]
  refine Fintype.sum_equiv (boundedCylindricPartitionEquivNonIntersecting hL)
    (fun Λ ↦ q ^ Λ.val.size)
    (fun cfg ↦ ((Equiv.Perm.sign cfg.val.perm : ℤ) : K) * q ^ cylConfigWeight cfg.val) fun Λ ↦ ?_
  rw [boundedCylindricPartitionEquivNonIntersecting_perm, map_one, Units.val_one, Int.cast_one,
    one_mul, cylConfigWeight_boundedCylindricPartitionEquiv hL Λ, zpow_natCast]

/-- Finite Gessel--Krattenthaler cylindric determinant formula over the canonical zero-sum winding
box `zeroSumBox r N`: for any rank `r ≥ 1`, profile `c : Fin r → ℕ`, `N L : ℕ` with
`L ≥ profileTail c 0`, and field `K` with `q ≠ 0`,
`gkBoundedPoly c N L q = ∑ k ∈ zeroSumBox r N, (gkFiniteMat c N L q k).det`. -/
theorem gkBoundedPoly_eq_sum_det {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (c : Fin r → ℕ) (N L : ℕ) (hL : profileTail c ⟨0, NeZero.pos r⟩ ≤ L) :
    gkBoundedPoly c N L q =
      ∑ k ∈ zeroSumBox r (N : ℤ), (gkFiniteMat c N L q k).det :=
  gkBoundedPoly_eq_sum_det_box hq0 c N L hL le_rfl

end FiniteDeterminant

/-! ### Non-Vacuity Witnesses -/

section Examples

/-- Concrete non-vacuity witness for the finite cylindric determinant formula at `N = 0`, `L = 2`,
profile `c = (1, 1, 1)`, and `q = 1 / 2`: the determinant sum evaluates to `1`. -/
theorem gkBoundedPoly_ones_zero_two_half :
    ∑ k ∈ zeroSumBox 3 (0 : ℤ),
      (gkFiniteMat (![1, 1, 1] : Fin 3 → ℕ) 0 2 (1 / 2 : ℚ) k).det = 1 := by
  let c : Fin 3 → ℕ := ![1, 1, 1]
  have hL : profileTail c 0 ≤ 2 := by decide
  have hdet := gkBoundedPoly_eq_sum_det (q := (1 / 2 : ℚ)) (by norm_num) c 0 2 hL
  simp only [Nat.cast_zero] at hdet
  rw [← hdet, gkBoundedPoly_def]
  have huniq (Λ : BoundedCylindricPartition c 0 2) :
      Λ = ⟨empty c, by simp, fun _ _ _ ↦ rfl⟩ :=
    Subtype.ext (Λ.val.maxPart_eq_zero_iff.mp (Nat.le_zero.mp Λ.property.1))
  rw [Finset.sum_eq_single ⟨empty c, by simp, fun _ _ _ ↦ rfl⟩
    (fun Λ _ hne ↦ False.elim (hne (huniq Λ)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp

/-- Concrete non-vacuity witness for the finite cylindric determinant formula at `N = 1`, `L = 2`,
profile `c = (1, 1, 1)`, and `q = 1 / 2`: the determinant sum is strictly positive (hence nonzero).
-/
theorem gkBoundedPoly_ones_one_two_half_ne_zero :
    ∑ k ∈ zeroSumBox 3 (1 : ℤ),
      (gkFiniteMat (![1, 1, 1] : Fin 3 → ℕ) 1 2 (1 / 2 : ℚ) k).det ≠ 0 := by
  let c : Fin 3 → ℕ := ![1, 1, 1]
  have hL : profileTail c 0 ≤ 2 := by decide
  have hdet := gkBoundedPoly_eq_sum_det (q := (1 / 2 : ℚ)) (by norm_num) c 1 2 hL
  simp only [Nat.cast_one] at hdet
  rw [← hdet, gkBoundedPoly_def]
  exact ne_of_gt (Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨⟨empty c, by simp, fun _ _ _ ↦ rfl⟩, Finset.mem_univ _, by simp⟩)

end Examples

end PaperLib.CylindricPartition
