module

public import PaperLib.Topology.SurfaceMappingClass.CommPolygon
public import PaperLib.Topology.SurfaceMappingClass.DiskPolygon

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Maps.Basic

/-!
# Regular Polygon Radial Homeomorphism for Disk Quotients

Constructs the radial homeomorphism `TopologicalSpace.diskToRegularPolygon` from the closed unit
disk `Metric.closedBall (0 : ℂ) 1` to `regularPolygon n` (`n ≥ 3`), proving that circular boundary
arcs map to polygonal edges (`TopologicalSpace.diskToRegularPolygon_diskArc`), and deduces
`TopologicalSpace.diskPolyQuotientCommEquiv`:
`DiskPolyQuotient (4 * g) (commPair g) ≃ₜ CommPolygonQuotient g`.
-/

public section

noncomputable section

open Complex Real Set unitInterval

namespace TopologicalSpace

private lemma regularPolyVertex_eq (n : ℕ) (k : Fin n) :
    regularPolyVertex n k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / n) := rfl

private lemma regularPolygon_eq (n : ℕ) :
    regularPolygon n = convexHull ℝ (Set.range (regularPolyVertex n)) := rfl

private lemma regularPolyParam_eq (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t =
      (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1) := rfl

private lemma commPolygonRel_iff (g : ℕ) [NeZero g] (x y : regularPolygon (4 * g)) :
    commPolygonRel g x y ↔
      ∃ (i : Fin (4 * g)) (t : I),
        x.val = regularPolyParam (4 * g) i t ∧
        y.val = regularPolyParam (4 * g) (commPair g i) (unitInterval.symm t) := Iff.rfl

private lemma commPolygonSetoid_r_iff (g : ℕ) [NeZero g] (x y : regularPolygon (4 * g)) :
    (commPolygonSetoid g).r x y ↔ Relation.EqvGen (commPolygonRel g) x y := Iff.rfl

private lemma continuous_of_finite_closed_cover {X Y : Type*} {ι : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {S : ι → Set X}
    (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ x, ∃ i, x ∈ S i)
    (hcont : ∀ i, ContinuousOn f (S i)) : Continuous f := by
  classical
  rw [continuous_iff_isClosed]
  intro t ht
  have heq : f ⁻¹' t = ⋃ i : ι, (S i ∩ f ⁻¹' t) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := hcover x; ⟨i, hi, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  have hpre : IsClosed ((S i).domRestrict f ⁻¹' t) :=
    ht.preimage (continuousOn_iff_continuous_domRestrict.mp (hcont i))
  have hcl : IsClosed ((Subtype.val : S i → X) '' ((S i).domRestrict f ⁻¹' t)) :=
    (hclosed i).isClosedMap_subtypeVal _ hpre
  convert hcl using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
  exact ⟨fun ⟨hx, hfx⟩ ↦ ⟨x, hx, hfx, rfl⟩, fun ⟨_, hx, hfx, h⟩ ↦ h ▸ ⟨hx, hfx⟩⟩


section DiskToRegularPolygon

/-- Outward normal linear functional `h_k(z) = Re(exp(-2πi(k + 1/2)/n) · z)` for side `k`
of the regular `n`-gon. -/
private def polySideFunc (n : ℕ) (k : Fin n) (z : ℂ) : ℝ :=
  (Complex.exp (-2 * Real.pi * Complex.I * ((k.val : ℝ) + 1 / 2) / n) * z).re

private lemma polySideFunc_add (n : ℕ) (k : Fin n) (z w : ℂ) :
    polySideFunc n k (z + w) = polySideFunc n k z + polySideFunc n k w := by
  simp [polySideFunc, mul_add]

private lemma polySideFunc_smul (n : ℕ) (k : Fin n) (a : ℝ) (z : ℂ) :
    polySideFunc n k (a • z) = a * polySideFunc n k z := by
  simp [polySideFunc, Complex.real_smul, mul_left_comm]

private lemma polySideFunc_vertex (n : ℕ) (k j : Fin n) :
    polySideFunc n k (regularPolyVertex n j) =
      Real.cos (2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ) - 1 / 2) / n) := by
  rw [polySideFunc, regularPolyVertex_eq, ← Complex.exp_add]
  have harg : -2 * ↑Real.pi * Complex.I * (((k.val : ℝ) : ℂ) + 1 / 2) / ↑n +
      2 * ↑Real.pi * Complex.I * ((j.val : ℝ) : ℂ) / ↑n =
      ((2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ) - 1 / 2) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma polySideFunc_vertex_le {n : ℕ} (hn : 3 ≤ n) (k j : Fin n) :
    polySideFunc n k (regularPolyVertex n j) ≤ Real.cos (Real.pi / n) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [polySideFunc_vertex]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℤ := (j.val : ℤ) - (k.val : ℤ)
  let d : ℤ := if 0 ≤ m then m else m + n
  have hd0 : 0 ≤ d := by dsimp only [d, m]; split_ifs <;> omega
  have hdn : d < n := by dsimp only [d, m]; split_ifs <;> omega
  have hcos_eq : Real.cos (2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ) - 1 / 2) / n) =
      Real.cos (2 * Real.pi * ((d : ℝ) - 1 / 2) / n) := by
    dsimp only [d, m]
    split_ifs with h
    · push_cast; rfl
    · have hsub : 2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ) - 1 / 2) / n =
          2 * Real.pi * (((j.val : ℝ) - (k.val : ℝ) + (n : ℝ)) - 1 / 2) / n - 2 * Real.pi := by
        field_simp [hnR.ne']; ring
      push_cast
      rw [hsub, Real.cos_sub_two_pi]
  rw [hcos_eq]
  by_cases hd0' : d = 0
  · rw [hd0']
    have : 2 * Real.pi * ((0 : ℝ) - 1 / 2) / n = -(Real.pi / n) := by ring
    rw [Int.cast_zero, this, Real.cos_neg]
  · by_cases hd1 : d = 1
    · rw [hd1]
      have : 2 * Real.pi * ((1 : ℝ) - 1 / 2) / n = Real.pi / n := by ring
      rw [Int.cast_one, this]
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ d)
      have hd_le : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : d ≤ (n : ℤ) - 1)
      let θ : ℝ := 2 * Real.pi * ((d : ℝ) - 1 / 2) / n
      change Real.cos θ ≤ Real.cos (Real.pi / n)
      have hpin_pos : 0 ≤ Real.pi / n := by positivity
      have hpin_lt : Real.pi / n ≤ θ := by
        dsimp only [θ]
        rw [div_le_div_iff_of_pos_right hnR]
        nlinarith [Real.pi_pos]
      by_cases hθpi : θ ≤ Real.pi
      · exact Real.strictAntiOn_cos.antitoneOn ⟨hpin_pos, by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [div_le_iff₀ hnR]; nlinarith [Real.pi_pos]⟩ ⟨by linarith, hθpi⟩ hpin_lt
      · push Not at hθpi
        rw [← Real.cos_two_pi_sub]
        have h2pi_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have h2pi_ge : Real.pi / n ≤ 2 * Real.pi - θ := by
          dsimp only [θ]
          have : 2 * Real.pi - 2 * Real.pi * ((d : ℝ) - 1 / 2) / n =
              2 * Real.pi * ((n : ℝ) - (d : ℝ) + 1 / 2) / n := by field_simp [hnR.ne']; ring
          rw [this, div_le_div_iff_of_pos_right hnR]
          nlinarith [Real.pi_pos]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hpin_pos, by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [div_le_iff₀ hnR]; nlinarith [Real.pi_pos]⟩ ⟨by linarith, h2pi_le⟩ h2pi_ge

private lemma polySideFunc_vertex_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k j : Fin n)
    (hj1 : j ≠ k) (hj2 : j ≠ k + 1) :
    polySideFunc n k (regularPolyVertex n j) < Real.cos (Real.pi / n) := by
  rw [polySideFunc_vertex]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℤ := (j.val : ℤ) - (k.val : ℤ)
  let d : ℤ := if 0 ≤ m then m else m + n
  have hd0 : 0 ≤ d := by dsimp only [d, m]; split_ifs <;> omega
  have hdn : d < n := by dsimp only [d, m]; split_ifs <;> omega
  have hd_ne0 : d ≠ 0 := by
    intro h0
    apply hj1
    apply Fin.ext
    dsimp only [d, m] at h0
    split_ifs at h0 <;> omega
  have hd_ne1 : d ≠ 1 := by
    intro h1
    apply hj2
    apply Fin.ext
    dsimp only [d, m] at h1
    rw [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    split_ifs at h1 with hm
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hk : k.val + 1 = n := by omega
      rw [hk, Nat.mod_self]; omega
  have hcos_eq : Real.cos (2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ) - 1 / 2) / n) =
      Real.cos (2 * Real.pi * ((d : ℝ) - 1 / 2) / n) := by
    dsimp only [d, m]
    split_ifs with h
    · push_cast; rfl
    · have hsub : 2 * Real.pi * ((j.val : ℝ) - (k.val : ℝ) - 1 / 2) / n =
          2 * Real.pi * (((j.val : ℝ) - (k.val : ℝ) + (n : ℝ)) - 1 / 2) / n - 2 * Real.pi := by
        field_simp [hnR.ne']; ring
      push_cast
      rw [hsub, Real.cos_sub_two_pi]
  rw [hcos_eq]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ d)
  have hd_le : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : d ≤ (n : ℤ) - 1)
  let θ : ℝ := 2 * Real.pi * ((d : ℝ) - 1 / 2) / n
  change Real.cos θ < Real.cos (Real.pi / n)
  have hpin_pos : 0 ≤ Real.pi / n := by positivity
  have hpin_lt : Real.pi / n < θ := by
    dsimp only [θ]
    rw [div_lt_div_iff_of_pos_right hnR]
    nlinarith [Real.pi_pos]
  by_cases hθpi : θ ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨hpin_pos, by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hnR]; nlinarith [Real.pi_pos]⟩ ⟨by linarith, hθpi⟩ hpin_lt
  · push Not at hθpi
    rw [← Real.cos_two_pi_sub]
    have h2pi_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
    have h2pi_gt : Real.pi / n < 2 * Real.pi - θ := by
      dsimp only [θ]
      have : 2 * Real.pi - 2 * Real.pi * ((d : ℝ) - 1 / 2) / n =
          2 * Real.pi * ((n : ℝ) - (d : ℝ) + 1 / 2) / n := by field_simp [hnR.ne']; ring
      rw [this, div_lt_div_iff_of_pos_right hnR]
      nlinarith [Real.pi_pos]
    exact Real.strictAntiOn_cos ⟨hpin_pos, by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hnR]; nlinarith [Real.pi_pos]⟩ ⟨by linarith, h2pi_le⟩ h2pi_gt

private lemma polySideFunc_le_of_mem {n : ℕ} (hn : 3 ≤ n) (k : Fin n) {z : ℂ}
    (hz : z ∈ regularPolygon n) : polySideFunc n k z ≤ Real.cos (Real.pi / n) := by
  have hconv : Convex ℝ {w : ℂ | polySideFunc n k w ≤ Real.cos (Real.pi / n)} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [polySideFunc_add, polySideFunc_smul, polySideFunc_smul]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    calc a * polySideFunc n k x + b * polySideFunc n k y
        ≤ a * Real.cos (Real.pi / n) + b * Real.cos (Real.pi / n) := add_le_add h1 h2
      _ = Real.cos (Real.pi / n) := by rw [← add_mul, hab, one_mul]
  have hsub : Set.range (regularPolyVertex n) ⊆
      {w : ℂ | polySideFunc n k w ≤ Real.cos (Real.pi / n)} := by
    rintro _ ⟨j, rfl⟩
    exact polySideFunc_vertex_le hn k j
  rw [regularPolygon_eq] at hz
  exact convexHull_min hsub hconv hz

private lemma exp_neg_mid_mul_polyParam (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    Complex.exp (-2 * Real.pi * Complex.I * ((i.val : ℝ) + 1 / 2) / n) *
      regularPolyParam n i t =
      (Real.cos (Real.pi / n) : ℂ) +
        (((2 * (t : ℝ) - 1) * Real.sin (Real.pi / n) : ℝ) : ℂ) * Complex.I := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [regularPolyParam_eq, mul_add, Complex.real_smul, Complex.real_smul]
  have hv0 : Complex.exp (-2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) *
      regularPolyVertex n i = Complex.exp (((-(Real.pi / n) : ℝ) : ℂ) * Complex.I) := by
    rw [regularPolyVertex_eq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hv1 : Complex.exp (-2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) *
      regularPolyVertex n (i + 1) = Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    rw [regularPolyVertex_eq, ← Complex.exp_add]
    by_cases h : i.val + 1 < n
    · have hval : (((i + 1 : Fin n).val : ℝ) : ℂ) = ((i.val : ℝ) : ℂ) + 1 := by
        have hv : (i + 1 : Fin n).val = i.val + 1 := by
          rw [Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt h]
        exact_mod_cast hv
      congr 1; rw [hval]; push_cast; ring
    · have hi : i.val + 1 = n := by omega
      have hval : (i + 1 : Fin n).val = 0 := by
        rw [Fin.val_add, Fin.val_one']
        by_cases hn1 : n = 1
        · subst hn1; omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi, Nat.mod_self]
      have harg : -2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / (n : ℂ) +
          2 * ↑Real.pi * Complex.I * (((i + 1).val : ℝ) : ℂ) / (n : ℂ) =
          (((Real.pi / n : ℝ) : ℂ) * Complex.I) - 2 * ↑Real.pi * Complex.I := by
        have hiC : ((i.val : ℝ) : ℂ) = (n : ℂ) - 1 := by
          have : ((i.val : ℝ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hi
          linear_combination this
        rw [hval, hiC]; push_cast; field_simp [hn]; ring
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hl1 : Complex.exp (-2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) *
      ((1 - (t : ℝ) : ℝ) * regularPolyVertex n i) =
      (1 - (t : ℝ) : ℝ) * Complex.exp (((-(Real.pi / n) : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, hv0]
  have hl2 : Complex.exp (-2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) *
      ((t : ℝ) * regularPolyVertex n (i + 1)) =
      (t : ℝ) * Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, hv1]
  rw [hl1, hl2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma polySideFunc_polyParam_self (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    polySideFunc n i (regularPolyParam n i t) = Real.cos (Real.pi / n) := by
  unfold polySideFunc
  rw [exp_neg_mid_mul_polyParam]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]

/-- Piecewise-linear boundary parametrization `I → regularPolygon n` agreeing with
`regularPolyParam n i t` at `u = (i + t) / n`. -/
private def polyBoundary (n : ℕ) [NeZero n] (u : I) : ℂ :=
  if h : (u : ℝ) < 1 then
    let i : ℕ := Nat.floor ((n : ℝ) * (u : ℝ))
    have hi : i < n := by
      have hnu : (n : ℝ) * (u : ℝ) < (n : ℝ) := by
        have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) u.property.1)).mpr hnu
    have ht0 : 0 ≤ (n : ℝ) * (u : ℝ) - (i : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) u.property.1))
    have ht1 : (n : ℝ) * (u : ℝ) - (i : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one ((n : ℝ) * (u : ℝ))
      linarith
    regularPolyParam n ⟨i, hi⟩ ⟨(n : ℝ) * (u : ℝ) - (i : ℝ), ht0, ht1⟩
  else
    regularPolyVertex n 0

private lemma polyBoundary_eq_on_piece (n : ℕ) [NeZero n] (i : Fin n) (u : I)
    (hlo : (i.val : ℝ) / n ≤ (u : ℝ)) (hhi : (u : ℝ) ≤ ((i.val : ℝ) + 1) / n) :
    polyBoundary n u =
      (1 - ((n : ℝ) * (u : ℝ) - (i.val : ℝ))) • regularPolyVertex n i +
        ((n : ℝ) * (u : ℝ) - (i.val : ℝ)) • regularPolyVertex n (i + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlo' : (i.val : ℝ) ≤ (n : ℝ) * (u : ℝ) := by
    have := (div_le_iff₀ hn).mp hlo; linarith
  have hhi' : (n : ℝ) * (u : ℝ) ≤ (i.val : ℝ) + 1 := by
    have := (le_div_iff₀ hn).mp hhi; linarith
  by_cases hlt : (n : ℝ) * (u : ℝ) < (i.val : ℝ) + 1
  · have hu1 : (u : ℝ) < 1 := by
      have hin : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      nlinarith
    have hfl : Nat.floor ((n : ℝ) * (u : ℝ)) = i.val := by
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) u.property.1)]
      exact ⟨hlo', hlt⟩
    unfold polyBoundary
    simp only [hu1, ↓reduceDIte]
    rw [regularPolyParam_eq]
    have hfin : (⟨Nat.floor ((n : ℝ) * (u : ℝ)),
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) u.property.1)).mpr
            (by nlinarith)⟩ : Fin n) = i :=
      Fin.ext hfl
    simp only [hfl]
  · have heq : (n : ℝ) * (u : ℝ) = (i.val : ℝ) + 1 := le_antisymm hhi' (not_lt.mp hlt)
    have hsub : (n : ℝ) * (u : ℝ) - (i.val : ℝ) = 1 := by linarith
    rw [hsub, sub_self, zero_smul, zero_add, one_smul]
    by_cases hu1 : (u : ℝ) < 1
    · have hlt_n : i.val + 1 < n := by
        have : (i.val : ℝ) + 1 < (n : ℝ) := by nlinarith
        exact_mod_cast this
      have hfl : Nat.floor ((n : ℝ) * (u : ℝ)) = i.val + 1 := by
        rw [heq]; exact_mod_cast Nat.floor_natCast (i.val + 1)
      unfold polyBoundary
      simp only [hu1, ↓reduceDIte]
      rw [regularPolyParam_eq]
      have hfin : (⟨Nat.floor ((n : ℝ) * (u : ℝ)),
          (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) u.property.1)).mpr
              (by nlinarith)⟩ : Fin n) =
          i + 1 := by
        apply Fin.ext
        change Nat.floor ((n : ℝ) * (u : ℝ)) = (i + 1 : Fin n).val
        rw [hfl, Fin.val_add, Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt_n]
      have hzero : (n : ℝ) * (u : ℝ) - (Nat.floor ((n : ℝ) * (u : ℝ)) : ℝ) = 0 := by
        rw [hfl, heq]; push_cast; ring
      simp [hfin, hzero]
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.property.2 (not_lt.mp hu1)
      have hi1 : i.val + 1 = n := by
        have hEq : (i.val : ℝ) + 1 = (n : ℝ) := by
          calc (i.val : ℝ) + 1 = (n : ℝ) * (u : ℝ) := heq.symm
            _ = (n : ℝ) := by rw [hu_eq, mul_one]
        exact_mod_cast hEq
      have hi_add : i + 1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Fin.val_zero]
        by_cases hn1 : n = 1
        · subst hn1; omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi1, Nat.mod_self]
      unfold polyBoundary
      simp only [hu1, ↓reduceDIte, hi_add]

private lemma polyBoundary_arc (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    polyBoundary n ⟨((i.val : ℝ) + (t : ℝ)) / n, by
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      constructor
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hn.le
      · rw [div_le_one hn]
        have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
        linarith [t.property.2]⟩ = regularPolyParam n i t := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [polyBoundary_eq_on_piece n i _
    (div_le_div_of_nonneg_right (by linarith [t.property.1]) hn.le)
    (div_le_div_of_nonneg_right (by linarith [t.property.2]) hn.le)]
  rw [regularPolyParam_eq]
  have hmul : (n : ℝ) * (((i.val : ℝ) + (t : ℝ)) / (n : ℝ)) - (i.val : ℝ) = (t : ℝ) := by
    field_simp [hn.ne']; ring
  rw [hmul]

private lemma polyBoundary_mem (n : ℕ) [NeZero n] (u : I) :
    polyBoundary n u ∈ regularPolygon n := by
  unfold polyBoundary
  split_ifs with h
  · exact regularPolyParam_mem_regularPolygon n _ _
  · exact regularPolyVertex_mem_regularPolygon n 0

private lemma polyBoundary_continuous (n : ℕ) [NeZero n] : Continuous (polyBoundary n) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine continuous_of_finite_closed_cover
    (S := fun i : Fin n ↦
      {u : I | (i.val : ℝ) / n ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((i.val : ℝ) + 1) / n}) ?_ ?_ ?_
  · intro i
    exact (isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)
  · intro u
    by_cases hu1 : (u : ℝ) < 1
    · let i : ℕ := Nat.floor ((n : ℝ) * (u : ℝ))
      have hi : i < n :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) u.property.1)).mpr (by nlinarith)
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hn]
        have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) u.property.1); linarith
      · rw [le_div_iff₀ hn]
        have := Nat.lt_floor_add_one ((n : ℝ) * (u : ℝ)); linarith
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.property.2 (not_lt.mp hu1)
      refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, ?_, ?_⟩
      · rw [hu_eq, div_le_one hn]
        exact_mod_cast Nat.sub_le n 1
      · rw [hu_eq, le_div_iff₀ hn]
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
        linarith
  · intro i
    have heq : EqOn (polyBoundary n)
        (fun u : I ↦ (1 - ((n : ℝ) * (u : ℝ) - (i.val : ℝ))) • regularPolyVertex n i +
          ((n : ℝ) * (u : ℝ) - (i.val : ℝ)) • regularPolyVertex n (i + 1))
        {u : I | (i.val : ℝ) / n ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((i.val : ℝ) + 1) / n} :=
      fun u ⟨hlo, hhi⟩ ↦ polyBoundary_eq_on_piece n i u hlo hhi
    exact ContinuousOn.congr (by fun_prop) heq

private lemma sum_exp_roots_of_unity {n : ℕ} (hn : 3 ≤ n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (∑ k : Fin n, (Complex.exp (2 * Real.pi * Complex.I * s / n)) ^ k.val) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * s / n)
  have hζ_ne : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (2 * Real.pi * Complex.I) * ((s : ℂ) / (n : ℂ)) =
        (2 * Real.pi * Complex.I) * (m : ℂ) := by
      calc (2 * Real.pi * Complex.I) * ((s : ℂ) / (n : ℂ))
          = 2 * Real.pi * Complex.I * (s : ℂ) / (n : ℂ) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
    have hC : (s : ℂ) / (n : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi h1
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC' : (s : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hnC).mp hC
    rcases hs with rfl | rfl
    · have hmnZ : (1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hC'
      have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
      omega
    · have hmnZ : (-1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hC'
      have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨-m, by linarith⟩
      omega
  have hsum_eq : (∑ k : Fin n, ζ ^ k.val) = ∑ k ∈ Finset.range n, ζ ^ k :=
    Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) n
  rw [hsum_eq]
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, ζ ^ k) * (ζ - 1) = ζ ^ m - 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hgeom_n := hgeom n
  have hζn : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hs with rfl | rfl
    · have : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (1 : ℝ) / (n : ℂ)) =
          2 * ↑Real.pi * Complex.I := by push_cast; field_simp [hnC]
      rw [this, Complex.exp_two_pi_mul_I]
    · have : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (-1 : ℝ) / (n : ℂ)) =
          -(2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hnC]
      rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hζn, sub_self] at hgeom_n
  exact (mul_eq_zero.mp hgeom_n).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Polar parametrization of `regularPolygon n` (`n ≥ 3`): `(r, u) ↦ r · polyBoundary n u`. -/
private def polyPolarMap (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ru : I × I) : regularPolygon n :=
  ⟨(ru.1 : ℝ) • polyBoundary n ru.2, by
    have h0 : (0 : ℂ) ∈ regularPolygon n := by
      have hsum : (∑ k : Fin n, ((1 / (n : ℝ)) • regularPolyVertex n k)) = 0 := by
        rw [← Finset.smul_sum]
        have hzero : (∑ k : Fin n, regularPolyVertex n k) = 0 := by
          have hpow : ∀ k : Fin n, regularPolyVertex n k =
              (Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ) / n)) ^ k.val := fun k ↦ by
            rw [regularPolyVertex_eq, ← Complex.exp_natCast_mul]
            congr 1; push_cast; ring
          simp_rw [hpow]
          exact sum_exp_roots_of_unity hn 1 (Or.inl rfl)
        rw [hzero, smul_zero]
      rw [← hsum]
      have hconv : Convex ℝ (regularPolygon n) := convex_convexHull ℝ _
      refine hconv.sum_mem (fun k _ ↦ by positivity) ?_
        (fun k _ ↦ regularPolyVertex_mem_regularPolygon n k)
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hnR]
    have hconv : Convex ℝ (regularPolygon n) := convex_convexHull ℝ _
    have hcomb := hconv h0 (polyBoundary_mem n ru.2)
      (sub_nonneg.mpr ru.1.property.2) ru.1.property.1 (sub_add_cancel 1 (ru.1 : ℝ))
    simpa only [smul_zero, zero_add] using hcomb⟩

private lemma polyPolarMap_continuous (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Continuous (polyPolarMap n hn) := by
  unfold polyPolarMap
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtypeVal.comp continuous_fst).smul
    ((polyBoundary_continuous n).comp continuous_snd)

private lemma polyPolarMap_surjective (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Function.Surjective (polyPolarMap n hn) := by
  rintro ⟨z, hz⟩
  by_cases hz0 : z = 0
  · exact ⟨(0, 0), Subtype.ext (by simp [polyPolarMap, hz0])⟩
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcos_pos : 0 < Real.cos (Real.pi / n) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [Real.pi_pos, div_pos Real.pi_pos hnR]
      · rw [div_lt_div_iff₀ hnR two_pos]
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / n) := by
      apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hnR)
      rw [div_lt_iff₀ hnR]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    have hsin2_pos : 0 < Real.sin (2 * Real.pi / n) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hnR]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n ↦ polySideFunc n k z)
      Finset.univ_nonempty
    let M : ℝ := polySideFunc n i z
    have hM_le : M ≤ Real.cos (Real.pi / n) := polySideFunc_le_of_mem hn i hz
    have hM_pos : 0 < M := by
      by_contra hM
      push Not at hM
      have hall : ∀ k : Fin n, polySideFunc n k z ≤ 0 := fun k ↦
        (himax k (Finset.mem_univ k)).trans hM
      have hsum_zero : ∑ k : Fin n, polySideFunc n k z = 0 := by
        unfold polySideFunc
        rw [← Complex.re_sum, ← Finset.sum_mul]
        have hsum_w : ∑ k : Fin n,
            Complex.exp (-2 * ↑Real.pi * Complex.I * (((k.val : ℝ) : ℂ) + 1 / 2) / ↑n) = 0 := by
          have hfact : ∀ k : Fin n,
              Complex.exp (-2 * ↑Real.pi * Complex.I * (((k.val : ℝ) : ℂ) + 1 / 2) / ↑n) =
                Complex.exp (-Real.pi * Complex.I / n) *
                  (Complex.exp (2 * Real.pi * Complex.I * (-1 : ℝ) / n)) ^ k.val := fun k ↦ by
            rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
            congr 1; push_cast; ring
          simp_rw [hfact, ← Finset.mul_sum]
          rw [sum_exp_roots_of_unity hn (-1) (Or.inr rfl), mul_zero]
        rw [hsum_w, zero_mul, Complex.zero_re]
      have hall0 : ∀ k : Fin n, polySideFunc n k z = 0 := fun k ↦ by
        have hle := hall k
        have hge : 0 ≤ polySideFunc n k z := by
          have hrest : ∑ j ∈ Finset.univ.erase k, polySideFunc n j z ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hall j
          have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ polySideFunc n j z)
            (Finset.mem_univ k)
          linarith
        exact le_antisymm hle hge
      let w0 : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (0 + 1 / 2) / n) * z
      have hw0_re : w0.re = 0 := by
        simpa [w0, polySideFunc] using hall0 ⟨0, by omega⟩
      have hw1_re : (Complex.exp (-2 * Real.pi * Complex.I / n) * w0).re = 0 := by
        have h := hall0 ⟨1, by omega⟩
        unfold polySideFunc at h
        have harg : -2 * ↑Real.pi * Complex.I * (((⟨1, by omega⟩ : Fin n).val : ℝ) + 1 / 2) /
            (n : ℂ) = -2 * ↑Real.pi * Complex.I / (n : ℂ) +
              -2 * ↑Real.pi * Complex.I * (0 + 1 / 2) / (n : ℂ) := by push_cast; ring
        rw [harg, Complex.exp_add, mul_assoc] at h
        exact h
      have hexp_re_im : Complex.exp (-2 * Real.pi * Complex.I / n) =
          (Real.cos (2 * Real.pi / n) : ℂ) - (Real.sin (2 * Real.pi / n) : ℂ) * Complex.I := by
        have : (-2 * Real.pi * Complex.I / (n : ℂ)) =
            ((-(2 * Real.pi / n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp_re_im] at hw1_re
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
        mul_one, Complex.sub_im, zero_sub, neg_mul, sub_neg_eq_add, hw0_re] at hw1_re
      have hw0_im : w0.im = 0 := by nlinarith
      have hw0_zero : w0 = 0 := Complex.ext hw0_re hw0_im
      exact hz0 ((mul_eq_zero.mp hw0_zero).resolve_left (Complex.exp_ne_zero _))
    let r : ℝ := M / Real.cos (Real.pi / n)
    have hr0 : 0 < r := div_pos hM_pos hcos_pos
    have hr1 : r ≤ 1 := (div_le_one hcos_pos).mpr hM_le
    let z' : ℂ := r⁻¹ • z
    have hside_z' : ∀ k : Fin n, polySideFunc n k z' ≤ Real.cos (Real.pi / n) := fun k ↦ by
      rw [polySideFunc_smul]
      have hk := himax k (Finset.mem_univ k)
      have hrm : r⁻¹ * M = Real.cos (Real.pi / n) := by
        dsimp only [r]; field_simp [hcos_pos.ne', hM_pos.ne']
      calc r⁻¹ * polySideFunc n k z ≤ r⁻¹ * M :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hr0.le)
        _ = Real.cos (Real.pi / n) := hrm
    let w : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) * z'
    have hw_re : w.re = Real.cos (Real.pi / n) := by
      change polySideFunc n i z' = Real.cos (Real.pi / n)
      rw [polySideFunc_smul]
      change r⁻¹ * M = Real.cos (Real.pi / n)
      dsimp only [r]; field_simp [hcos_pos.ne', hM_pos.ne']
    have hrel_step : ∀ (δ : ℤ),
        Complex.exp (-2 * Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + ((δ : ℝ) : ℂ) + 1 / 2) / n) *
          z' = Complex.exp (((-(2 * Real.pi * (δ : ℝ) / n) : ℝ) : ℂ) * Complex.I) * w := fun δ ↦ by
      dsimp only [w]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hplus : polySideFunc n (i + 1) z' =
        Real.cos (2 * Real.pi / n) * w.re + Real.sin (2 * Real.pi / n) * w.im := by
      unfold polySideFunc
      have harg : Complex.exp (-2 * ↑Real.pi * Complex.I * (((i + 1).val : ℝ) + 1 / 2) / ↑n) =
          Complex.exp (-2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + ((1 : ℤ) : ℝ) + 1 / 2) /
            ↑n) := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases hlt : i.val + 1 < n
        · have hv : (((i + 1 : Fin n).val : ℝ) : ℂ) = ((i.val : ℝ) : ℂ) + 1 := by
            have : (i + 1 : Fin n).val = i.val + 1 := by
              rw [Fin.val_add, Fin.val_one']
              rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
            exact_mod_cast this
          congr 1; rw [hv]; push_cast; ring
        · have hi : i.val + 1 = n := by omega
          have hv : (i + 1 : Fin n).val = 0 := by
            rw [Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi, Nat.mod_self]
          have hiC : ((i.val : ℝ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hi
          have heq : -2 * ↑Real.pi * Complex.I * (((i + 1).val : ℝ) + 1 / 2) / (n : ℂ) =
              -2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + ((1 : ℤ) : ℝ) + 1 / 2) / (n : ℂ) +
                2 * ↑Real.pi * Complex.I := by
            rw [hv]; push_cast
            have : (i.val : ℂ) + 1 + 1 / 2 = (n : ℂ) + 1 / 2 := by
              have hiC' : (i.val : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hi
              linear_combination hiC'
            rw [this]; field_simp [hnC]; ring
          rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [harg, hrel_step 1]
      simp only [Int.cast_one, mul_one, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      ring
    have hminus : polySideFunc n (i - 1) z' =
        Real.cos (2 * Real.pi / n) * w.re - Real.sin (2 * Real.pi / n) * w.im := by
      unfold polySideFunc
      have harg : Complex.exp (-2 * ↑Real.pi * Complex.I * (((i - 1).val : ℝ) + 1 / 2) / ↑n) =
          Complex.exp (-2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + ((-1 : ℤ) : ℝ) + 1 / 2) /
            ↑n) := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases h0 : i.val = 0
        · have hv : (i - 1 : Fin n).val = n - 1 := by
            have hi0 : i = 0 := Fin.ext h0
            rw [hi0, Fin.val_sub, Fin.val_zero, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n), add_zero, Nat.mod_eq_of_lt (by omega)]
          have hvC : (((i - 1 : Fin n).val : ℝ) : ℂ) = (n : ℂ) - 1 := by
            rw [hv]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          have heq : -2 * ↑Real.pi * Complex.I * (((i - 1).val : ℝ) + 1 / 2) / (n : ℂ) =
              -2 * ↑Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + ((-1 : ℤ) : ℝ) + 1 / 2) / (n : ℂ) -
                2 * ↑Real.pi * Complex.I := by
            rw [hvC, h0]; push_cast; field_simp [hnC]; ring
          rw [heq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        · have hv : (((i - 1 : Fin n).val : ℝ) : ℂ) = ((i.val : ℝ) : ℂ) - 1 := by
            have h1 : (i - 1 : Fin n).val = i.val - 1 := by
              rw [Fin.val_sub, Fin.val_one']
              rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
              have heq : n - 1 + i.val = (i.val - 1) + n := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ i.val)
          congr 1; rw [hv]; push_cast; ring
      rw [harg, hrel_step (-1)]
      have hneg : -(2 * Real.pi * ((-1 : ℤ) : ℝ) / n) = 2 * Real.pi / n := by push_cast; ring
      rw [hneg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have htrig : Real.cos (2 * Real.pi / n) * Real.cos (Real.pi / n) +
        Real.sin (2 * Real.pi / n) * Real.sin (Real.pi / n) = Real.cos (Real.pi / n) := by
      rw [← Real.cos_sub]
      congr 1; ring
    have hw_im_le : w.im ≤ Real.sin (Real.pi / n) := by
      have h1 := hside_z' (i + 1)
      rw [hplus, hw_re] at h1
      nlinarith
    have hw_im_ge : -Real.sin (Real.pi / n) ≤ w.im := by
      have h1 := hside_z' (i - 1)
      rw [hminus, hw_re] at h1
      nlinarith
    let t : ℝ := (w.im / Real.sin (Real.pi / n) + 1) / 2
    have ht_mem : t ∈ I := by
      dsimp only [t]
      constructor
      · have : -1 ≤ w.im / Real.sin (Real.pi / n) := by
          rw [le_div_iff₀ hsin_pos]; linarith
        linarith
      · have : w.im / Real.sin (Real.pi / n) ≤ 1 := by
          rw [div_le_one hsin_pos]; linarith
        linarith
    have hz'_eq : z' = regularPolyParam n i ⟨t, ht_mem⟩ := by
      have hmul : Complex.exp (-2 * Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) * z' =
          Complex.exp (-2 * Real.pi * Complex.I * (((i.val : ℝ) : ℂ) + 1 / 2) / n) *
            regularPolyParam n i ⟨t, ht_mem⟩ := by
        rw [exp_neg_mid_mul_polyParam]
        apply Complex.ext
        · change w.re = _
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, hw_re]
        · change w.im = _
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
            Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
          dsimp only [t]; field_simp [hsin_pos.ne']; ring
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
    let u : I := ⟨((i.val : ℝ) + t) / n, by
      constructor
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) ht_mem.1) hnR.le
      · rw [div_le_one hnR]
        have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
        linarith [ht_mem.2]⟩
    refine ⟨(⟨r, hr0.le, hr1⟩, u), Subtype.ext ?_⟩
    change r • polyBoundary n u = z
    rw [polyBoundary_arc n i ⟨t, ht_mem⟩, ← hz'_eq]
    change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

private lemma polyPolarMap_eq_iff (n : ℕ) [NeZero n] (hn : 3 ≤ n) (a b : I × I) :
    polyPolarMap n hn a = polyPolarMap n hn b ↔ diskPolarMap a = diskPolarMap b := by
  rw [diskPolarMap_eq_iff, Subtype.ext_iff]
  change (a.1 : ℝ) • polyBoundary n a.2 = (b.1 : ℝ) • polyBoundary n b.2 ↔ _
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos_pos : 0 < Real.cos (Real.pi / n) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos hnR]
    · rw [div_lt_div_iff₀ hnR two_pos]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hnR)
    rw [div_lt_iff₀ hnR]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hbd_rep : ∀ u : I, ∃ (i : Fin n) (t : I),
      polyBoundary n u = regularPolyParam n i t ∧
      (u : ℝ) = ((i.val : ℝ) + (t : ℝ)) / n := fun u ↦ by
    by_cases hu1 : (u : ℝ) < 1
    · let i : ℕ := Nat.floor ((n : ℝ) * (u : ℝ))
      have hi : i < n :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) u.property.1)).mpr (by nlinarith)
      let t : I := ⟨(n : ℝ) * (u : ℝ) - (i : ℝ),
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) u.property.1)),
        by have := Nat.lt_floor_add_one ((n : ℝ) * (u : ℝ)); linarith⟩
      refine ⟨⟨i, hi⟩, t, ?_, ?_⟩
      · unfold polyBoundary; simp [hu1, i, t]
      · dsimp only [t]; field_simp [hnR.ne']; ring
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.property.2 (not_lt.mp hu1)
      let i : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
      have hi1 : i + 1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel (by omega), Nat.mod_self]
      refine ⟨i, 1, ?_, ?_⟩
      · unfold polyBoundary; simp [hu1, hi1]
      · rw [hu_eq, Set.Icc.coe_one]
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
        dsimp only [i]; rw [this, div_self hnR.ne']
  constructor
  · intro h
    obtain ⟨i, t₁, hb₁, hu₁⟩ := hbd_rep a.2
    obtain ⟨j, t₂, hb₂, hu₂⟩ := hbd_rep b.2
    rw [hb₁, hb₂] at h
    have hr_eq : (a.1 : ℝ) = (b.1 : ℝ) := by
      have h1 : (a.1 : ℝ) * Real.cos (Real.pi / n) ≤ (b.1 : ℝ) * Real.cos (Real.pi / n) := by
        calc (a.1 : ℝ) * Real.cos (Real.pi / n)
            = polySideFunc n i ((a.1 : ℝ) • regularPolyParam n i t₁) := by
                rw [polySideFunc_smul, polySideFunc_polyParam_self]
          _ = polySideFunc n i ((b.1 : ℝ) • regularPolyParam n j t₂) := by rw [h]
          _ = (b.1 : ℝ) * polySideFunc n i (regularPolyParam n j t₂) := polySideFunc_smul _ _ _ _
          _ ≤ (b.1 : ℝ) * Real.cos (Real.pi / n) := mul_le_mul_of_nonneg_left
                (polySideFunc_le_of_mem hn i
                    (regularPolyParam_mem_regularPolygon n j t₂)) b.1.property.1
      have h2 : (b.1 : ℝ) * Real.cos (Real.pi / n) ≤ (a.1 : ℝ) * Real.cos (Real.pi / n) := by
        calc (b.1 : ℝ) * Real.cos (Real.pi / n)
            = polySideFunc n j ((b.1 : ℝ) • regularPolyParam n j t₂) := by
                rw [polySideFunc_smul, polySideFunc_polyParam_self]
          _ = polySideFunc n j ((a.1 : ℝ) • regularPolyParam n i t₁) := by rw [← h]
          _ = (a.1 : ℝ) * polySideFunc n j (regularPolyParam n i t₁) := polySideFunc_smul _ _ _ _
          _ ≤ (a.1 : ℝ) * Real.cos (Real.pi / n) := mul_le_mul_of_nonneg_left
                (polySideFunc_le_of_mem hn j
                    (regularPolyParam_mem_regularPolygon n i t₁)) a.1.property.1
      exact le_antisymm (le_of_mul_le_mul_right h1 hcos_pos) (le_of_mul_le_mul_right h2 hcos_pos)
    have hr : a.1 = b.1 := Subtype.ext hr_eq
    by_cases ha0 : (a.1 : ℝ) = 0
    · left; exact ⟨Subtype.ext ha0, hr ▸ Subtype.ext ha0⟩
    · right
      refine ⟨hr, ?_⟩
      have hparam : regularPolyParam n i t₁ = regularPolyParam n j t₂ := by
        rw [hr_eq] at h
        have hb0 : (b.1 : ℝ) ≠ 0 := hr_eq ▸ ha0
        simpa [Complex.real_smul, hb0] using h
      by_cases hij : i = j
      · subst hij
        have him := congrArg (fun z ↦ (Complex.exp (-2 * Real.pi * Complex.I *
            ((i.val : ℝ) + 1 / 2) / n) * z).im) hparam
        rw [exp_neg_mid_mul_polyParam, exp_neg_mid_mul_polyParam] at him
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re] at him
        have ht : (t₁ : ℝ) = (t₂ : ℝ) := by nlinarith
        left; exact Subtype.ext (by rw [hu₁, hu₂, ht])
      · have hside_eq : polySideFunc n i (regularPolyParam n j t₂) = Real.cos (Real.pi / n) := by
          rw [← hparam, polySideFunc_polyParam_self]
        rw [regularPolyParam_eq, polySideFunc_add, polySideFunc_smul, polySideFunc_smul] at hside_eq
        have hj0_le := polySideFunc_vertex_le hn i j
        have hj1_le := polySideFunc_vertex_le hn i (j + 1)
        have ht2_0 : 0 ≤ (t₂ : ℝ) := t₂.property.1
        have ht2_1 : 0 ≤ 1 - (t₂ : ℝ) := sub_nonneg.mpr t₂.property.2
        by_cases hj_eq : j = i + 1
        · have hj1_ne1 : j + 1 ≠ i := by
            intro heq
            have h11 : i + (1 + 1 : Fin n) = i + 0 := by
              simpa [add_assoc, hj_eq] using heq
            have h20 : (1 + 1 : Fin n) = 0 := add_left_cancel h11
            have hv := congrArg Fin.val h20
            rw [Fin.val_add, Fin.val_one', Fin.val_zero,
              Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
            omega
          have hj1_ne2 : j + 1 ≠ i + 1 := by
            intro heq
            have h10 : (1 : Fin n) = 0 := by
              have : j + 1 = j + 0 := by simpa [hj_eq] using heq
              exact add_left_cancel this
            have hv := congrArg Fin.val h10
            rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
            omega
          have hlt := polySideFunc_vertex_lt hn i (j + 1) hj1_ne1 hj1_ne2
          have ht2z : (t₂ : ℝ) = 0 := by nlinarith
          have hparam' : regularPolyParam n i t₁ = regularPolyVertex n (i + 1) := by
            rw [hparam, hj_eq, show t₂ = 0 from Subtype.ext ht2z, regularPolyParam_zero]
          have ht1o : (t₁ : ℝ) = 1 := by
            have him := congrArg (fun z ↦ (Complex.exp (-2 * Real.pi * Complex.I *
                ((i.val : ℝ) + 1 / 2) / n) * z).im) (hparam'.trans (regularPolyParam_one n i).symm)
            rw [exp_neg_mid_mul_polyParam, exp_neg_mid_mul_polyParam] at him
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
              Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re,
              Set.Icc.coe_one] at him
            nlinarith
          by_cases hilast : i.val + 1 < n
          · have hjv : (j.val : ℝ) = (i.val : ℝ) + 1 := by
              have : j.val = i.val + 1 := by
                rw [hj_eq, Fin.val_add, Fin.val_one',
                  Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hilast]
              exact_mod_cast this
            left; exact Subtype.ext (by rw [hu₁, hu₂, ht1o, ht2z, hjv, add_zero])
          · have hi1 : i.val + 1 = n := by omega
            have hj0 : j.val = 0 := by
              rw [hj_eq, Fin.val_add, Fin.val_one',
                Nat.mod_eq_of_lt (by omega : 1 < n), hi1, Nat.mod_self]
            right; right
            refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
            · rw [hu₁, ht1o]
              have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi1
              rw [this, div_self hnR.ne', Set.Icc.coe_one]
            · rw [hu₂, hj0, ht2z]; simp
        · have hj_lt := polySideFunc_vertex_lt hn i j (Ne.symm hij) hj_eq
          have ht2o : (t₂ : ℝ) = 1 := by nlinarith
          have hj1_eq : j + 1 = i := by
            by_contra hj1_ne
            have hj1_ne2 : j + 1 ≠ i + 1 := fun h ↦ hij (add_right_cancel h).symm
            have hlt := polySideFunc_vertex_lt hn i (j + 1) hj1_ne hj1_ne2
            nlinarith
          have hparam' : regularPolyParam n i t₁ = regularPolyVertex n i := by
            rw [hparam, show t₂ = 1 from Subtype.ext ht2o, regularPolyParam_one, hj1_eq]
          have ht1z : (t₁ : ℝ) = 0 := by
            have him := congrArg (fun z ↦ (Complex.exp (-2 * Real.pi * Complex.I *
                ((i.val : ℝ) + 1 / 2) / n) * z).im) (hparam'.trans (regularPolyParam_zero n i).symm)
            rw [exp_neg_mid_mul_polyParam, exp_neg_mid_mul_polyParam] at him
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
              Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re,
              Set.Icc.coe_zero] at him
            nlinarith
          by_cases hjlast : j.val + 1 < n
          · have hiv : (i.val : ℝ) = (j.val : ℝ) + 1 := by
              have : i.val = j.val + 1 := by
                rw [← hj1_eq, Fin.val_add, Fin.val_one',
                  Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hjlast]
              exact_mod_cast this
            left; exact Subtype.ext (by rw [hu₁, hu₂, ht1z, ht2o, hiv, add_zero])
          · have hj1 : j.val + 1 = n := by omega
            have hi0 : i.val = 0 := by
              rw [← hj1_eq, Fin.val_add, Fin.val_one',
                Nat.mod_eq_of_lt (by omega : 1 < n), hj1, Nat.mod_self]
            right; left
            refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
            · rw [hu₁, hi0, ht1z]; simp
            · rw [hu₂, ht2o]
              have : (j.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj1
              rw [this, div_self hnR.ne', Set.Icc.coe_one]
  · rintro (⟨ha, hb⟩ | ⟨hr, h2⟩)
    · simp [ha, hb]
    · rw [hr]
      congr 1
      have h0 : polyBoundary n 0 = regularPolyVertex n 0 := by
        have := polyBoundary_arc n ⟨0, by omega⟩ 0
        simpa using this
      have h1 : polyBoundary n 1 = regularPolyVertex n 0 := by
        unfold polyBoundary; simp
      rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · rw [h2]
      · rw [h2a, h2b, h0, h1]
      · rw [h2a, h2b, h0, h1]

/-- Radial homeomorphism from `Metric.closedBall (0 : ℂ) 1` to `regularPolygon n` (`n ≥ 3`),
mapping each boundary arc `diskArc n i t` to `regularPolyParam n i t`. -/
def diskToRegularPolygon (n : ℕ) (hn : 3 ≤ n) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ regularPolygon n := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : CompactSpace (regularPolygon n) :=
    isCompact_iff_compactSpace.mp (isCompact_regularPolygon n)
  have hq : Topology.IsQuotientMap (polyPolarMap n hn) :=
    Topology.IsQuotientMap.of_surjective_continuous
      (polyPolarMap_surjective n hn) (polyPolarMap_continuous n hn)
  exact homeomorphOfIsQuotientMap diskPolarMap_isQuotientMap hq
    fun a b ↦ (polyPolarMap_eq_iff n hn a b).symm

@[simp]
theorem diskToRegularPolygon_diskArc (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) (t : I) :
    (diskToRegularPolygon n hn ⟨diskArc n i t, diskArc_mem_closedBall n i t⟩).val =
      regularPolyParam n i t := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : I := ⟨((i.val : ℝ) + (t : ℝ)) / n, by
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hnR.le
    · rw [div_le_one hnR]
      have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      linarith [t.property.2]⟩
  have hp : diskPolarMap (1, u) = ⟨diskArc n i t, diskArc_mem_closedBall n i t⟩ := by
    apply Subtype.ext
    change (diskPolarMap (1, u)).val = diskArc n i t
    rw [diskPolarMap_val, diskArc_def]
    simp only [Set.Icc.coe_one, one_smul, u]
    congr 1; push_cast; ring
  rw [← hp]
  unfold diskToRegularPolygon
  have happ := homeomorphOfIsQuotientMap_apply diskPolarMap_isQuotientMap
    (Topology.IsQuotientMap.of_surjective_continuous
      (polyPolarMap_surjective n hn) (polyPolarMap_continuous n hn))
    (fun a b ↦ (polyPolarMap_eq_iff n hn a b).symm) (1, u)
  have hval := congrArg Subtype.val happ
  dsimp only [polyPolarMap] at hval
  rw [Set.Icc.coe_one, one_smul] at hval
  exact hval.trans (polyBoundary_arc n i t)

/-- For any `g ≥ 1`, the disk `4g`-gon commutator quotient is homeomorphic to
`CommPolygonQuotient g`. -/
def diskPolyQuotientCommEquiv (g : ℕ) [NeZero g] :
    DiskPolyQuotient (4 * g) (commPair g) ≃ₜ CommPolygonQuotient g := by
  have h4g : 3 ≤ 4 * g := by have := NeZero.pos g; omega
  let e := diskToRegularPolygon (4 * g) h4g
  refine quotientHomeomorphOfQuotientMap
    (rX := diskPolyRel (4 * g) (commPair g)) (rY := commPolygonRel g) e.isQuotientMap ?_ ?_ ?_
  · intro x₁ x₂ h
    rw [e.injective h]
    exact Relation.EqvGen.refl _
  · intro x₁ x₂ hrel
    obtain ⟨i, t, hx₁, hx₂⟩ := (diskPolyRel_iff _ _ _ _).mp hrel
    refine Relation.EqvGen.rel _ _ ((commPolygonRel_iff g _ _).mpr ⟨i, t, ?_, ?_⟩)
    · have hx1' : x₁ = ⟨diskArc (4 * g) i t, diskArc_mem_closedBall (4 * g) i t⟩ :=
        Subtype.ext hx₁
      rw [hx1']; exact diskToRegularPolygon_diskArc (4 * g) h4g i t
    · have hx2' : x₂ = ⟨diskArc (4 * g) (commPair g i) (unitInterval.symm t),
          diskArc_mem_closedBall (4 * g) _ _⟩ := Subtype.ext hx₂
      rw [hx2']
      exact diskToRegularPolygon_diskArc (4 * g) h4g (commPair g i) (unitInterval.symm t)
  · rintro y₁ y₂ hy
    obtain ⟨i, t, hy₁, hy₂⟩ := (commPolygonRel_iff g y₁ y₂).mp hy
    let x₁ : Metric.closedBall (0 : ℂ) 1 :=
      ⟨diskArc (4 * g) i t, diskArc_mem_closedBall (4 * g) i t⟩
    let x₂ : Metric.closedBall (0 : ℂ) 1 :=
      ⟨diskArc (4 * g) (commPair g i) (unitInterval.symm t),
        diskArc_mem_closedBall (4 * g) _ _⟩
    refine ⟨x₁, x₂, Subtype.ext ?_, Subtype.ext ?_,
      Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr ⟨i, t, rfl, rfl⟩)⟩
    · rw [hy₁]; exact diskToRegularPolygon_diskArc (4 * g) h4g i t
    · rw [hy₂]
      exact diskToRegularPolygon_diskArc (4 * g) h4g (commPair g i) (unitInterval.symm t)

end DiskToRegularPolygon

end TopologicalSpace
