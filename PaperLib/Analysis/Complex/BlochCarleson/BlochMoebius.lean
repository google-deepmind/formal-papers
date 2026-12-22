module

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Conformal.Moebius

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Conformal Invariance of the Bloch Space and Dyadic Bloch Martingales

Establishes conformal invariance of `Complex.DiskBlochSpace` under disc automorphisms, the
hyperbolic Lipschitz estimate, standard dyadic intervals `Complex.unitDyadicInterval` on `[0, 1)`,
and the dyadic/Bloch martingale predicates `Complex.IsDyadicMartingale` and
`Complex.IsBlochMartingale` with their tree-climbing increment bounds.

## Main declarations

* `Complex.DiskBlochSpace.compMoebius`, `Complex.DiskBlochSpace.seminorm_compMoebius`,
  `Complex.DiskBlochSpace.norm_compMoebius`,
  `Complex.DiskBlochSpace.norm_sub_le_hyperbolicDist_mul_seminorm`,
  `Complex.DiskBlochSpace.norm_sub_zero_le_neg_log_mul_seminorm`: conformal invariance and
  hyperbolic Lipschitz estimates on `Complex.DiskBlochSpace`.
* `Complex.unitDyadicInterval`, `Complex.unitDyadicInterval_subset_Ico`,
  `Complex.unitDyadicInterval_disjoint`, `Complex.unitDyadicInterval_union_children`,
  `Complex.volume_unitDyadicInterval`, `Complex.biUnion_unitDyadicInterval_descendants`:
  dyadic intervals on `[0, 1)`.
* `Complex.IsDyadicMartingale`, `Complex.IsDyadicMartingale.map_re`,
  `Complex.IsDyadicMartingale.map_im`, `Complex.IsDyadicMartingale.eq_average_descendants`,
  `Complex.IsDyadicMartingale.abs_child_sub_le`,
  `Complex.IsDyadicMartingale.abs_sub_le_of_circDist`,
  `Complex.IsBlochMartingale`: dyadic martingales and Bloch martingales on `[0, 1)`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Conformal Invariance & Hyperbolic Lipschitz Bound -/

section ConformalInvariance

private lemma one_sub_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma moebius_comp_formula_eq (w z : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    (z + w) / (1 + (starRingEnd ℂ) w * z) =
      (TauCeti.unitDiscMoebius (-Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
        (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) : ℂ) := by
  simp [TauCeti.coe_unitDiscMoebius, sub_neg_eq_add]

private lemma norm_deriv_compMoebius_le (b : DiskBlochSpace) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) * ‖deriv (fun ζ ↦ b ((ζ + w) / (1 + (starRingEnd ℂ) w * ζ)) - b w) z‖ ≤
        b.seminorm := by
  intro z hz
  have hnw : ‖-w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - (-w)) / (1 - (starRingEnd ℂ) (-w) * ζ)
  have hφ_eq : (fun ζ ↦ b ((ζ + w) / (1 + (starRingEnd ℂ) w * ζ)) - b w) =
      fun ζ ↦ b (φ ζ) - b w := by ext ζ; simp [φ, sub_neg_eq_add]
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnw
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw
  have hφ_at : HasDerivAt φ (deriv φ z) z :=
    (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hb_at : HasDerivAt b (deriv b (φ z)) (φ z) :=
    (b.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hφ_maps hz))).hasDerivAt
  have hcomp : HasDerivAt (fun ζ ↦ b (φ ζ) - b w) (deriv b (φ z) * deriv φ z) z := by
    simpa [Function.comp_def] using (hb_at.comp z hφ_at).sub_const (b w)
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff hφ_maps hz
  have h1 : (1 - ‖z‖ ^ 2) * ‖deriv φ z‖ ≤ 1 - ‖φ z‖ ^ 2 := by
    rw [div_le_div_iff₀ (one_sub_sq_pos (hφ_maps hz)) (one_sub_sq_pos hz)] at hsp; linarith
  rw [hφ_eq, hcomp.deriv, norm_mul]
  calc (1 - ‖z‖ ^ 2) * (‖deriv b (φ z)‖ * ‖deriv φ z‖)
      = ‖deriv b (φ z)‖ * ((1 - ‖z‖ ^ 2) * ‖deriv φ z‖) := by ring
    _ ≤ ‖deriv b (φ z)‖ * (1 - ‖φ z‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ b.seminorm := by rw [mul_comm]; exact b.one_sub_sq_mul_norm_deriv_le_seminorm (hφ_maps hz)

/-- Conformal pullback `z ↦ b (unitDiscMoebius (-w) z) - b w` of `b : DiskBlochSpace`
centering `w ∈ ball (0 : ℂ) 1` at `0`, normalized to vanish at `0` and outside `ball 0 1`. -/
noncomputable def DiskBlochSpace.compMoebius (b : DiskBlochSpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn
    (fun z ↦ b ((z + w) / (1 + (starRingEnd ℂ) w * z)) - b w)
    (by
      have hnw : ‖-w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
      refine (b.differentiableOn.comp ?_ ?_).sub_const (b w)
      · simpa [sub_neg_eq_add] using
          TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnw
      · simpa [sub_neg_eq_add] using
          TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw)
    (by exact ⟨b.seminorm, norm_deriv_compMoebius_le b hw⟩)

/-- Definitional unfolding of `DiskBlochSpace.compMoebius`. -/
lemma DiskBlochSpace.compMoebius_def (b : DiskBlochSpace) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (z : ℂ) :
    b.compMoebius hw z =
      by classical exact
        if z ∈ ball (0 : ℂ) 1 then b ((z + w) / (1 + (starRingEnd ℂ) w * z)) - b w else 0 := rfl

@[simp, grind =] lemma DiskBlochSpace.compMoebius_apply_of_mem (b : DiskBlochSpace) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    b.compMoebius hw z = b ((z + w) / (1 + (starRingEnd ℂ) w * z)) - b w := by
  rw [DiskBlochSpace.compMoebius, DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz]

/-- Evaluation of `DiskBlochSpace.compMoebius` via `TauCeti.unitDiscMoebius`. -/
lemma DiskBlochSpace.compMoebius_apply_unitDiscMoebius (b : DiskBlochSpace) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    b.compMoebius hw z =
      b (TauCeti.unitDiscMoebius (-Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
        (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) : ℂ) - b w := by
  rw [b.compMoebius_apply_of_mem hw hz, moebius_comp_formula_eq w z hw hz]

lemma DiskBlochSpace.compMoebius_zero (b : DiskBlochSpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : b.compMoebius hw 0 = 0 := by
  rw [b.compMoebius_apply_of_mem hw (mem_ball_self one_pos)]; simp

/-- Evaluating `b.compMoebius hw` at `unitDiscMoebius w z` recovers `b z - b w`. -/
lemma DiskBlochSpace.compMoebius_unitDiscMoebius (b : DiskBlochSpace) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    b.compMoebius hw (TauCeti.unitDiscMoebius (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
      (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) : ℂ) = b z - b w := by
  set wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
  set zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have hmem : (TauCeti.unitDiscMoebius wD zD : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (TauCeti.unitDiscMoebius wD zD).norm_lt_one
  rw [b.compMoebius_apply_unitDiscMoebius hw hmem]
  have hmk : Complex.UnitDisc.mk (TauCeti.unitDiscMoebius wD zD : ℂ)
      (mem_ball_zero_iff.mp hmem) = TauCeti.unitDiscMoebius wD zD := by ext; rfl
  have hinv := congr_fun (TauCeti.unitDiscMoebius_neg_comp_unitDiscMoebius wD) zD
  simp only [Function.comp_apply, id_eq] at hinv
  rw [hmk, hinv]; rfl

/-- Conformal invariance of the Bloch seminorm under `DiskBlochSpace.compMoebius`. -/
@[simp] theorem DiskBlochSpace.seminorm_compMoebius (b : DiskBlochSpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : (b.compMoebius hw).seminorm = b.seminorm := by
  have hle : ∀ (f : DiskBlochSpace) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1),
      (f.compMoebius ha).seminorm ≤ f.seminorm := fun f a ha ↦
    (DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ by
      rw [DiskBlochSpace.compMoebius, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
      exact norm_deriv_compMoebius_le f ha z hz
  refine le_antisymm (hle b hw) ?_
  have hnw : -w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hw
  have hback : EqOn ((b.compMoebius hw).compMoebius hnw) (fun z ↦ b z - b 0) (ball (0 : ℂ) 1) := by
    intro z hz
    set wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
    have hnw_apply : (b.compMoebius hw) (-w) = b 0 - b w := by
      rw [b.compMoebius_apply_of_mem hw hnw]; simp
    have hmk_nw : Complex.UnitDisc.mk (-w) (mem_ball_zero_iff.mp hnw) = -wD := by ext; simp [wD]
    rw [(b.compMoebius hw).compMoebius_apply_unitDiscMoebius hnw hz, hmk_nw, neg_neg,
      b.compMoebius_unitDiscMoebius hw hz, hnw_apply]; ring
  have hsem_back : ((b.compMoebius hw).compMoebius hnw).seminorm = b.seminorm := by
    simp only [DiskBlochSpace.seminorm_def]; congr 1; ext z
    have hev : (((b.compMoebius hw).compMoebius hnw : ℂ → ℂ)) =ᶠ[𝓝 z.val] fun ζ ↦ b ζ - b 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball
          (0 : ℂ) 1, isOpen_ball.mem_nhds z.property, hback⟩
    rw [hev.deriv_eq, deriv_sub_const]
  exact hsem_back ▸ hle (b.compMoebius hw) hnw

/-- Bloch norm of `DiskBlochSpace.compMoebius` equals the Bloch seminorm of `b`. -/
@[simp] theorem DiskBlochSpace.norm_compMoebius (b : DiskBlochSpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : ‖b.compMoebius hw‖ = b.seminorm := by
  rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm, b.compMoebius_zero hw,
    b.seminorm_compMoebius hw, norm_zero, zero_add]

/-- Global hyperbolic Lipschitz bound on `Complex.DiskBlochSpace`: for all `z, w ∈ ball (0 : ℂ) 1`,
`‖b z - b w‖ ≤ TauCeti.hyperbolicDist z w * b.seminorm`. -/
theorem DiskBlochSpace.norm_sub_le_hyperbolicDist_mul_seminorm (b : DiskBlochSpace) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖b z - b w‖ ≤ TauCeti.hyperbolicDist z w * b.seminorm := by
  set wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
  set zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  set u : ℂ := (TauCeti.unitDiscMoebius wD zD : ℂ)
  have hu_mem : u ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (TauCeti.unitDiscMoebius wD zD).norm_lt_one
  have hu_norm : ‖u‖ = TauCeti.pseudoHyperbolicExpr z w := by
    simpa [u, wD, zD] using TauCeti.norm_unitDiscMoebius wD zD
  have hp_mem : TauCeti.pseudoHyperbolicExpr z w ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hu_norm]; exact ⟨by linarith [norm_nonneg u], (mem_ball_zero_iff.mp hu_mem).le⟩
  have hlog := (b.compMoebius hw).norm_sub_zero_le_log_mul_seminorm hu_mem
  rw [b.compMoebius_unitDiscMoebius hw hz, b.compMoebius_zero hw, sub_zero,
    b.seminorm_compMoebius hw, hu_norm, ← Real.artanh_eq_half_log hp_mem,
    ← TauCeti.hyperbolicDist_def] at hlog
  exact hlog

/-- Outer-annulus logarithmic bound: for `z ∈ ball (0 : ℂ) 1` with `1 / 2 ≤ ‖z‖`,
`‖b z - b 0‖ ≤ 3 * (-Real.log (1 - ‖z‖ ^ 2)) * b.seminorm`. -/
theorem DiskBlochSpace.norm_sub_zero_le_neg_log_mul_seminorm (b : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz_half : 1 / 2 ≤ ‖z‖) :
    ‖b z - b 0‖ ≤ 3 * (-Real.log (1 - ‖z‖ ^ 2)) * b.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1sq : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
  have h4 : (4 : ℝ) ≤ (1 - ‖z‖ ^ 2)⁻¹ ^ 5 := by
    have hle : (4 / 3 : ℝ) ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) h1sq]; nlinarith
    linarith [pow_le_pow_left₀ (by norm_num) hle 5, show (4 : ℝ) ≤ (4 / 3 : ℝ) ^ 5 by norm_num]
  have hrat : (1 + ‖z‖) / (1 - ‖z‖) ≤ (1 - ‖z‖ ^ 2)⁻¹ ^ 6 := by
    rw [show (1 + ‖z‖) / (1 - ‖z‖) = (1 + ‖z‖) ^ 2 / (1 - ‖z‖ ^ 2) by field_simp; ring,
      div_eq_mul_inv, show (1 - ‖z‖ ^ 2)⁻¹ ^ 6 = (1 - ‖z‖ ^ 2)⁻¹ ^ 5 * (1 - ‖z‖ ^ 2)⁻¹ by ring]
    exact mul_le_mul (by nlinarith) le_rfl (by positivity) (by positivity)
  have hlog : Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ 6 * (-Real.log (1 - ‖z‖ ^ 2)) := by
    calc Real.log ((1 + ‖z‖) / (1 - ‖z‖))
        ≤ Real.log ((1 - ‖z‖ ^ 2)⁻¹ ^ 6) :=
            Real.log_le_log (div_pos (by linarith) (by linarith)) hrat
      _ = 6 * (-Real.log (1 - ‖z‖ ^ 2)) := by rw [Real.log_pow, Real.log_inv]; ring
  exact (b.norm_sub_zero_le_log_mul_seminorm hz).trans
    (mul_le_mul_of_nonneg_right (by linarith) b.seminorm_nonneg)

end ConformalInvariance

/-! ### 2. Dyadic Intervals, Dyadic Martingales, and Bloch Martingales -/

section DyadicMartingales

/-- The `k`-th dyadic subinterval `[k / 2 ^ n, (k + 1) / 2 ^ n)` of `[0, 1)`. -/
noncomputable def unitDyadicInterval (n k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)

/-- Definitional unfolding of `Complex.unitDyadicInterval`. -/
lemma unitDyadicInterval_def (n k : ℕ) :
    unitDyadicInterval n k =
      Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := rfl

@[simp, grind =] lemma mem_unitDyadicInterval_iff (n k : ℕ) (x : ℝ) :
    x ∈ unitDyadicInterval n k ↔
      (k : ℝ) / (2 : ℝ) ^ n ≤ x ∧ x < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := Iff.rfl

lemma unitDyadicInterval_subset_Ico {n k : ℕ} (hk : k < 2 ^ n) :
    unitDyadicInterval n k ⊆ Set.Ico 0 1 := fun x hx ↦ by
  rw [mem_unitDyadicInterval_iff] at hx
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg k) h2.le) hx.1,
    hx.2.trans_le ((div_le_one h2).mpr (by exact_mod_cast hk))⟩

lemma unitDyadicInterval_disjoint {n k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (unitDyadicInterval n k₁) (unitDyadicInterval n k₂) := by
  rw [Set.disjoint_iff]; intro x ⟨hx1, hx2⟩
  rw [mem_unitDyadicInterval_iff] at hx1 hx2
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [div_le_div_of_nonneg_right (show ((k₁ + 1 : ℕ) : ℝ) ≤ k₂ by exact_mod_cast hlt) h2.le]
  · linarith [div_le_div_of_nonneg_right (show ((k₂ + 1 : ℕ) : ℝ) ≤ k₁ by exact_mod_cast hlt) h2.le]

lemma unitDyadicInterval_union_children (n k : ℕ) :
    unitDyadicInterval (n + 1) (2 * k) ∪ unitDyadicInterval (n + 1) (2 * k + 1) =
      unitDyadicInterval n k := by
  ext x; simp only [mem_union, mem_unitDyadicInterval_iff]
  have ha : (k : ℝ) / (2 : ℝ) ^ n = ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast; rw [pow_succ]; ring
  have hb : (((k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n =
      (((2 * k + 1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1) := by push_cast; rw [pow_succ]; ring
  rw [ha, hb]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans_le (by gcongr; omega)⟩
    · exact ⟨le_trans (by gcongr; omega) h1, h2⟩
  · intro ⟨h1, h2⟩
    rcases lt_or_ge x ((((2 * k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1)) with hlt | hge
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr ⟨hge, h2⟩

lemma volume_unitDyadicInterval (n k : ℕ) :
    volume (unitDyadicInterval n k) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
  rw [unitDyadicInterval_def, Real.volume_Ico]; congr 1; push_cast; rw [inv_pow]; ring

lemma measurableSet_unitDyadicInterval (n k : ℕ) : MeasurableSet (unitDyadicInterval n k) :=
  measurableSet_Ico

lemma mem_unitDyadicInterval_of_descendant {n₀ k₀ k j : ℕ} {x : ℝ} (hj : j < 2 ^ k)
    (hx : x ∈ unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j)) : x ∈ unitDyadicInterval n₀ k₀ := by
  rw [mem_unitDyadicInterval_iff] at hx ⊢
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n₀ + k) := by positivity
  refine ⟨le_trans ?_ hx.1, hx.2.trans_le ?_⟩
  · rw [div_le_div_iff₀ (by positivity) h2, pow_add]
    have : (k₀ : ℝ) * (2 : ℝ) ^ k ≤ ((2 ^ k * k₀ + j : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n₀ by positivity]
  · rw [div_le_div_iff₀ h2 (by positivity), pow_add]
    have hj1 : ((2 ^ k * k₀ + j + 1 : ℕ) : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      exact_mod_cast show 2 ^ k * k₀ + j + 1 ≤ (k₀ + 1) * 2 ^ k by nlinarith
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n₀ by positivity]

/-- Every `x ∈ unitDyadicInterval n₀ k₀` belongs to a unique `k`-th generation subinterval. -/
lemma biUnion_unitDyadicInterval_descendants (n₀ k₀ k : ℕ) :
    (⋃ j ∈ Finset.range (2 ^ k), unitDyadicInterval (n₀ + k) (2 ^ k * k₀ + j)) =
      unitDyadicInterval n₀ k₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (⋃ j ∈ Finset.range (2 ^ (k + 1)),
          unitDyadicInterval (n₀ + (k + 1)) (2 ^ (k + 1) * k₀ + j)) =
        ⋃ j ∈ Finset.range (2 ^ k),
          (unitDyadicInterval (n₀ + k + 1) (2 * (2 ^ k * k₀ + j)) ∪
            unitDyadicInterval (n₀ + k + 1) (2 * (2 ^ k * k₀ + j) + 1)) := by
      ext x; simp only [mem_iUnion, Finset.mem_range, mem_union]
      constructor
      · rintro ⟨j, hj, hxj⟩
        refine ⟨j / 2, by rw [pow_succ] at hj; omega, ?_⟩
        rw [show n₀ + (k + 1) = n₀ + k + 1 by omega] at hxj
        rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
        · left
          have hidx : 2 ^ (k + 1) * k₀ + j = 2 * (2 ^ k * k₀ + j / 2) := by
            rw [pow_succ, show 2 ^ k * 2 * k₀ = 2 * (2 ^ k * k₀) by ring]; omega
          rwa [hidx] at hxj
        · right
          have hidx : 2 ^ (k + 1) * k₀ + j = 2 * (2 ^ k * k₀ + j / 2) + 1 := by
            rw [pow_succ, show 2 ^ k * 2 * k₀ = 2 * (2 ^ k * k₀) by ring]; omega
          rwa [hidx] at hxj
      · rintro ⟨j, hj, hxj | hxj⟩
        · refine ⟨2 * j, by rw [pow_succ]; omega, ?_⟩
          rwa [show n₀ + (k + 1) = n₀ + k + 1 by omega,
            show 2 ^ (k + 1) * k₀ + 2 * j = 2 * (2 ^ k * k₀ + j) by rw [pow_succ]; ring]
        · refine ⟨2 * j + 1, by rw [pow_succ]; omega, ?_⟩
          rwa [show n₀ + (k + 1) = n₀ + k + 1 by omega,
            show 2 ^ (k + 1) * k₀ + (2 * j + 1) = 2 * (2 ^ k * k₀ + j) + 1 by rw [pow_succ]; ring]
    simp_rw [hsplit, unitDyadicInterval_union_children, ih]

/-- A dyadic martingale on `[0, 1)` indexed by generation `n` and dyadic subinterval `k < 2 ^ n`. -/
def IsDyadicMartingale {E : Type*} [AddCommGroup E] [Module ℝ E] (M : ℕ → ℕ → E) : Prop :=
  ∀ n : ℕ, ∀ k < 2 ^ n, M n k = (1 / 2 : ℝ) • (M (n + 1) (2 * k) + M (n + 1) (2 * k + 1))

/-- Definitional unfolding of `Complex.IsDyadicMartingale`. -/
lemma isDyadicMartingale_def {E : Type*} [AddCommGroup E] [Module ℝ E] (M : ℕ → ℕ → E) :
    IsDyadicMartingale M ↔
      ∀ n : ℕ, ∀ k < 2 ^ n, M n k = (1 / 2 : ℝ) • (M (n + 1) (2 * k) + M (n + 1) (2 * k + 1)) :=
  Iff.rfl

@[simp, grind =] lemma isDyadicMartingale_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ → ℕ → E) :
    IsDyadicMartingale M ↔
      ∀ n : ℕ, ∀ k < 2 ^ n, M n k = (1 / 2 : ℝ) • (M (n + 1) (2 * k) + M (n + 1) (2 * k + 1)) :=
  Iff.rfl

lemma IsDyadicMartingale.map_re {M : ℕ → ℕ → ℂ} (hM : IsDyadicMartingale M) :
    IsDyadicMartingale (fun n k ↦ (M n k).re) := fun n k hk ↦ by
  have h := congrArg Complex.re (hM n k hk)
  simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] at h ⊢
  linarith

lemma IsDyadicMartingale.map_im {M : ℕ → ℕ → ℂ} (hM : IsDyadicMartingale M) :
    IsDyadicMartingale (fun n k ↦ (M n k).im) := fun n k hk ↦ by
  have h := congrArg Complex.im (hM n k hk)
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul] at h ⊢
  linarith

private lemma sum_range_two_mul {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

lemma IsDyadicMartingale.eq_average_descendants {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ → ℕ → E} (hM : IsDyadicMartingale M) (n m : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    M n k = ((2 : ℝ)⁻¹ ^ m) • ∑ j ∈ Finset.range (2 ^ m), M (n + m) (2 ^ m * k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih]
    have hsplit : ∑ j ∈ Finset.range (2 ^ (m + 1)), M (n + (m + 1)) (2 ^ (m + 1) * k + j) =
        ∑ j ∈ Finset.range (2 ^ m),
          (M (n + m + 1) (2 * (2 ^ m * k + j)) + M (n + m + 1) (2 * (2 ^ m * k + j) + 1)) := by
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, sum_range_two_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + (m + 1) = n + m + 1 by omega,
        show 2 * 2 ^ m * k + 2 * j = 2 * (2 ^ m * k + j) by ring,
        show 2 * 2 ^ m * k + (2 * j + 1) = 2 * (2 ^ m * k + j) + 1 by ring]
    have hsum : ∑ j ∈ Finset.range (2 ^ m), M (n + m) (2 ^ m * k + j) =
        (1 / 2 : ℝ) • ∑ j ∈ Finset.range (2 ^ m),
          (M (n + m + 1) (2 * (2 ^ m * k + j)) + M (n + m + 1) (2 * (2 ^ m * k + j) + 1)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ hM (n + m) (2 ^ m * k + j)
        (by rw [Finset.mem_range] at hj; rw [pow_add]; nlinarith)
    rw [hsplit, hsum, smul_smul, pow_succ]; congr 1; ring

/-- A real dyadic martingale with uniformly bounded circular adjacent increments on `[0, 1)`. -/
def IsBlochMartingale (S : ℕ → ℕ → ℝ) : Prop :=
  IsDyadicMartingale S ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C

/-- Definitional unfolding of `Complex.IsBlochMartingale`. -/
lemma isBlochMartingale_def (S : ℕ → ℕ → ℝ) :
    IsBlochMartingale S ↔
      IsDyadicMartingale S ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C := Iff.rfl

@[simp, grind =] lemma isBlochMartingale_iff (S : ℕ → ℕ → ℝ) :
    IsBlochMartingale S ↔
      IsDyadicMartingale S ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C := Iff.rfl

lemma IsBlochMartingale.isDyadicMartingale {S : ℕ → ℕ → ℝ} (hS : IsBlochMartingale S) :
    IsDyadicMartingale S := hS.1

/-- Parent-child increment bound for a real dyadic martingale with circular jump bound `C`. -/
lemma IsDyadicMartingale.abs_child_sub_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {n k : ℕ} (hk : k < 2 ^ n) :
    |S (n + 1) (2 * k) - S n k| ≤ C / 2 ∧ |S (n + 1) (2 * k + 1) - S n k| ≤ C / 2 := by
  have havg := hM n k hk; simp only [smul_eq_mul] at havg
  have hdiff := hadj (n + 1) (2 * k) (by rw [pow_succ]; omega)
  rw [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)] at hdiff
  have hl : S (n + 1) (2 * k) - S n k = -(S (n + 1) (2 * k + 1) - S (n + 1) (2 * k)) / 2 := by
    linarith
  have hr : S (n + 1) (2 * k + 1) - S n k = (S (n + 1) (2 * k + 1) - S (n + 1) (2 * k)) / 2 := by
    linarith
  exact ⟨by rw [hl, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; linarith,
    by rw [hr, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith⟩

private lemma abs_ancestor_sub_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C) :
    ∀ r m k : ℕ, r ≤ m → k < 2 ^ m →
      |S m k - S (m - r) (k / 2 ^ r)| ≤ (r : ℝ) * (C / 2) := by
  intro r; induction r with
  | zero => intro m k _ _; simp
  | succ r ih =>
    intro m k hrm hk
    have hstep := ih m k (by omega) hk
    have hk_anc : k / 2 ^ (r + 1) < 2 ^ (m - (r + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (r + 1)), ← pow_add, Nat.sub_add_cancel hrm]
      exact hk
    have hchild := hM.abs_child_sub_le hadj hk_anc
    have hdiv : k / 2 ^ r = 2 * (k / 2 ^ (r + 1)) ∨ k / 2 ^ r = 2 * (k / 2 ^ (r + 1)) + 1 := by
      have : k / 2 ^ (r + 1) = (k / 2 ^ r) / 2 := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
      omega
    have hstep2 : |S (m - r) (k / 2 ^ r) - S (m - (r + 1)) (k / 2 ^ (r + 1))| ≤ C / 2 := by
      rw [show m - r = (m - (r + 1)) + 1 by omega]
      rcases hdiv with h0 | h1 <;> [rw [h0]; rw [h1]] <;> [exact hchild.1; exact hchild.2]
    have htri := abs_add_le (S m k - S (m - r) (k / 2 ^ r))
      (S (m - r) (k / 2 ^ r) - S (m - (r + 1)) (k / 2 ^ (r + 1)))
    rw [sub_add_sub_cancel] at htri; push_cast; linarith

/-- Tree-climbing estimate for a real dyadic martingale with circular jump bound `C`: if the
forward circular index distance `(k₂ + 2 ^ m - k₁) % 2 ^ m` is less than `2 ^ r`, then
`|S m k₁ - S m k₂| ≤ (r + 1) * C`. -/
lemma IsDyadicMartingale.abs_sub_le_of_circDist {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {m k₁ k₂ r : ℕ} (hrm : r ≤ m) (hk₁ : k₁ < 2 ^ m) (hk₂ : k₂ < 2 ^ m)
    (hdist : (k₂ + 2 ^ m - k₁) % 2 ^ m < 2 ^ r) :
    |S m k₁ - S m k₂| ≤ ((r : ℝ) + 1) * C := by
  let q₁ := k₁ / 2 ^ r; let q₂ := k₂ / 2 ^ r
  have hr_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hpow : 2 ^ m = 2 ^ (m - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hrm]
  have hq₁ : q₁ < 2 ^ (m - r) := (Nat.div_lt_iff_lt_mul hr_pos).mpr (hpow ▸ hk₁)
  have hq₂ : q₂ < 2 ^ (m - r) := (Nat.div_lt_iff_lt_mul hr_pos).mpr (hpow ▸ hk₂)
  have hq_adj : q₂ = q₁ ∨ q₂ = (q₁ + 1) % 2 ^ (m - r) := by
    by_cases hle : k₁ ≤ k₂
    · have hd_eq : (k₂ + 2 ^ m - k₁) % 2 ^ m = k₂ - k₁ := by
        rw [show k₂ + 2 ^ m - k₁ = (k₂ - k₁) + 2 ^ m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hk1_ub : k₁ < (q₁ + 1) * 2 ^ r := by
        rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add hr_pos
      have hk2_ub : k₂ < (q₁ + 2) * 2 ^ r := by
        rw [show (q₁ + 2) * 2 ^ r = (q₁ + 1) * 2 ^ r + 2 ^ r by ring]; omega
      have hdiv_lt : q₂ < q₁ + 2 := (Nat.div_lt_iff_lt_mul hr_pos).mpr hk2_ub
      rcases eq_or_lt_of_le (Nat.div_le_div_right hle) with heq | hgt
      · exact Or.inl heq.symm
      · exact Or.inr (by rw [show q₂ = q₁ + 1 by omega, Nat.mod_eq_of_lt (by omega)])
    · have hd_eq : (k₂ + 2 ^ m - k₁) % 2 ^ m = k₂ + 2 ^ m - k₁ := Nat.mod_eq_of_lt (by omega)
      have hk1_lb : (2 ^ (m - r) - 1) * 2 ^ r ≤ k₁ := by
        have : (2 ^ (m - r) - 1) * 2 ^ r = 2 ^ m - 2 ^ r := by
          rw [Nat.sub_mul, one_mul, ← hpow]
        omega
      have hq1_ge : 2 ^ (m - r) - 1 ≤ q₁ := (Nat.le_div_iff_mul_le hr_pos).mpr hk1_lb
      have hq1_eq : q₁ = 2 ^ (m - r) - 1 := by omega
      have hq2_eq : q₂ = 0 := Nat.div_eq_of_lt (by omega)
      exact Or.inr (by rw [hq1_eq, hq2_eq, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mod_self])
  have hmid : |S (m - r) q₁ - S (m - r) q₂| ≤ C := by
    rcases hq_adj with heq | heq
    · rw [heq, sub_self, abs_zero]; exact hC
    · rw [heq, abs_sub_comm]; exact hadj (m - r) q₁ hq₁
  have h1 := abs_ancestor_sub_le hM hadj r m k₁ hrm hk₁
  have h2 := abs_ancestor_sub_le hM hadj r m k₂ hrm hk₂
  have htri1 := abs_add_le (S m k₁ - S (m - r) q₁) (S (m - r) q₁ - S m k₂)
  have htri2 := abs_add_le (S (m - r) q₁ - S (m - r) q₂) (S (m - r) q₂ - S m k₂)
  rw [sub_add_sub_cancel] at htri1 htri2
  rw [abs_sub_comm (S (m - r) q₂) (S m k₂)] at htri2; linarith

end DyadicMartingales

end Complex
