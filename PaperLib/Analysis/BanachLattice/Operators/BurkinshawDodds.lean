module

public import PaperLib.Analysis.BanachLattice.Operators.Lwc
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import TauCeti.Algebra.Order.Group.Lattice

/-!
# Burkinshaw–Dodds Duality, Dual Truncation Projections, and Lwc Witnesses

This module builds on `PaperLib.Analysis.BanachLattice.Operators.Lwc`, developing:

1. **Dual truncation projections and meet/modulus formulas on `OrderedDual E`**:
   - `PaperLib.OrderedDual.inf_apply_of_nonneg`: the dual Riesz–Kantorovich meet formula
     `ofOrderedDual (φ ⊓ ψ) u = sInf {ofOrderedDual φ y + ofOrderedDual ψ (u - y) | 0 ≤ y ≤ u}`.
   - `PaperLib.OrderedDual.truncProj`: the band-like projection `P_x^* f` for `0 ≤ x : E` and
     `0 ≤ f : OrderedDual E`, defined on `z ≥ 0` by
     `sSup (range fun n ↦ ofOrderedDual f (z ⊓ n • x))`, satisfying
     `0 ≤ truncProj x hx f hf ≤ f`, `truncProj x hx f hf x = f x`, and
     `VectorLattice.Disjoint (truncProj x₁ hx₁ f₁ hf₁) (truncProj x₂ hx₂ f₂ hf₂)` whenever
     `VectorLattice.Disjoint x₁ x₂`.
   - `PaperLib.OrderedDual.abs_apply_eq_sSup`, `PaperLib.OrderedDual.abs_apply_le_abs_apply`,
     `PaperLib.OrderedDual.exists_lt_abs_of_le_abs`: the dual Kantorovich modulus identity and
     bounds.
   - `PaperLib.exists_disjoint_splitting_of_pairwise_disjoint_orderedDual`: finite disjoint
     splitting of `0 ≤ u : E` along pairwise disjoint `0 ≤ f_i : OrderedDual E`.
2. **Burkinshaw–Dodds Duality**:
   - `PaperLib.NormedSpace.burkinshaw_dodds`: for nonempty bounded `A : Set E` and
     `B : Set (OrderedDual E)`, every disjoint sequence in `solidClosure A` is uniformly null on
     `B` if and only if every disjoint sequence in `solidClosure B` is uniformly null on `A`.
   - `PaperLib.NormedSpace.burkinshaw_dodds_strongDual`: `StrongDual ℝ E` corollary via
     `toOrderedDual`.

## Main declarations

- `PaperLib.OrderedDual.inf_apply_of_nonneg`, `PaperLib.OrderedDual.truncProj`,
  `PaperLib.OrderedDual.truncProj_apply_of_nonneg`, `PaperLib.OrderedDual.truncProj_nonneg`,
  `PaperLib.OrderedDual.truncProj_le`, `PaperLib.OrderedDual.truncProj_self`,
  `PaperLib.OrderedDual.disjoint_truncProj_of_disjoint`,
  `PaperLib.OrderedDual.abs_apply_le_abs_apply`, `PaperLib.OrderedDual.abs_apply_eq_sSup`,
  `PaperLib.OrderedDual.exists_lt_abs_of_le_abs`,
  `PaperLib.exists_disjoint_splitting_of_pairwise_disjoint_orderedDual`
- `PaperLib.NormedSpace.burkinshaw_dodds`, `PaperLib.NormedSpace.burkinshaw_dodds_strongDual`

## References

* Safak Alpay, Svetlana Gorokhova, Eduard Emelyanov, *Limitedly L-weakly compact operators*,
  arXiv:2306.16338 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function LatticeOrderedAddCommGroup Metric Set Topology
open scoped ENNReal Pointwise

namespace PaperLib

/-! ### Section 1: Dual Meet Formula, Truncation Projections, and Kantorovich Modulus -/

namespace OrderedDual
open _root_.OrderedDual

section DualLatticeFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Meet formula on `OrderedDual E`: for `φ ψ : OrderedDual E` and `0 ≤ u : E`,
`ofOrderedDual (φ ⊓ ψ) u = sInf {ofOrderedDual φ y + ofOrderedDual ψ (u - y) | 0 ≤ y ≤ u}`. -/
theorem inf_apply_of_nonneg (φ ψ : OrderedDual E) {u : E} (hu : 0 ≤ u) :
    ofOrderedDual (φ ⊓ ψ) u =
      sInf {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧
        r = ofOrderedDual φ y + ofOrderedDual ψ (u - y)} := by
  let S : Set ℝ := {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧
    r = ofOrderedDual φ y + ofOrderedDual ψ (u - y)}
  have hSne : S.Nonempty := ⟨ofOrderedDual ψ u, 0, le_rfl, hu, by simp⟩
  have hSbdd : BddBelow S := by
    refine ⟨-(‖φ‖ * ‖u‖ + ‖ψ‖ * ‖u‖), ?_⟩
    rintro _ ⟨y, hy0, hyu, rfl⟩
    have h1 : |ofOrderedDual φ y| ≤ ‖φ‖ * ‖u‖ :=
      (Real.norm_eq_abs _ ▸ (ofOrderedDual φ).le_opNorm y).trans
        (mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_of_le hy0 hyu) (norm_nonneg _))
    have h2 : |ofOrderedDual ψ (u - y)| ≤ ‖ψ‖ * ‖u‖ :=
      (Real.norm_eq_abs _ ▸ (ofOrderedDual ψ).le_opNorm (u - y)).trans
        (mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hyu)
          (sub_le_self u hy0)) (norm_nonneg _))
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro _ ⟨y, hy0, hyu, rfl⟩
    have h1 : ofOrderedDual (φ ⊓ ψ) y ≤ ofOrderedDual φ y :=
      (inf_le_left (a := φ) (b := ψ)) y hy0
    have h2 : ofOrderedDual (φ ⊓ ψ) (u - y) ≤ ofOrderedDual ψ (u - y) :=
      (inf_le_right (a := φ) (b := ψ)) (u - y) (sub_nonneg.mpr hyu)
    have hsum : ofOrderedDual (φ ⊓ ψ) u =
        ofOrderedDual (φ ⊓ ψ) y + ofOrderedDual (φ ⊓ ψ) (u - y) := by
      rw [← map_add, add_sub_cancel]
    linarith
  · have hinf :
        φ ⊓ ψ = -(toOrderedDual (StrongDual.posPart (ofOrderedDual (-φ - -ψ))) + (-ψ)) := rfl
    rw [hinf, map_neg, neg_apply, map_add, ofOrderedDual_toOrderedDual, add_apply,
      StrongDual.posPart_apply_of_nonneg _ hu]
    have hpos_def : StrongDual.posPartCone (ofOrderedDual (-φ - -ψ)) u =
        sSup {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = ofOrderedDual (-φ - -ψ) y} := rfl
    rw [hpos_def]
    have hsup_le : sSup {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧
        r = ofOrderedDual (-φ - -ψ) y} ≤ -sInf S - ofOrderedDual (-ψ) u := by
      refine csSup_le ⟨0, 0, le_rfl, hu, by simp⟩ ?_
      rintro _ ⟨y, hy0, hyu, rfl⟩
      have hcs := csInf_le hSbdd ⟨y, hy0, hyu, rfl⟩
      have heq : ofOrderedDual (-φ - -ψ) y + ofOrderedDual (-ψ) u =
          -(ofOrderedDual φ y + ofOrderedDual ψ (u - y)) := by
        simp only [map_sub, map_neg, sub_apply, neg_apply]; ring
      linarith
    linarith

private noncomputable def truncProjCone
    (x : E) (f : OrderedDual E) (z : E) : ℝ :=
  sSup (range fun n : ℕ ↦ ofOrderedDual f (z ⊓ n • x))

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma bddAbove_truncProjCone
    (x : E) {f : OrderedDual E} (hf : 0 ≤ f) (z : E) :
    BddAbove (range fun n : ℕ ↦ ofOrderedDual f (z ⊓ n • x)) := by
  refine ⟨ofOrderedDual f z, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub := sub_nonneg.mpr (inf_le_left : z ⊓ n • x ≤ z)
  have h := nonneg_iff.mp hf _ hsub
  rw [map_sub] at h; linarith

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma truncProjCone_add
    {x : E} (hx : 0 ≤ x) {f : OrderedDual E} (hf : 0 ≤ f)
    {u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    truncProjCone x f (u + v) = truncProjCone x f u + truncProjCone x f v := by
  have hmono : ∀ a b : E, a ≤ b → ofOrderedDual f a ≤ ofOrderedDual f b := fun a b hab ↦ by
    have h := nonneg_iff.mp hf _ (sub_nonneg.mpr hab); rw [map_sub] at h; linarith
  dsimp [truncProjCone]
  refine le_antisymm ?_ ?_
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    have hinf : (u + v) ⊓ n • x ≤ (u ⊓ n • x) + (v ⊓ n • x) :=
      TauCeti.add_inf_le_inf_add_inf_of_nonneg hu hv (nsmul_nonneg hx n)
    have h1 := hmono _ _ hinf
    rw [map_add] at h1
    have hbu := le_csSup (bddAbove_truncProjCone x hf u) ⟨n, rfl⟩
    have hbv := le_csSup (bddAbove_truncProjCone x hf v) ⟨n, rfl⟩
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup (range_nonempty _)
      (sub_lt_self (sSup (range fun n : ℕ ↦ ofOrderedDual f (u ⊓ n • x))) (half_pos hε))
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (range_nonempty _)
      (sub_lt_self (sSup (range fun k : ℕ ↦ ofOrderedDual f (v ⊓ k • x))) (half_pos hε))
    have hinf_le : (u ⊓ m • x) + (v ⊓ n • x) ≤ (u + v) ⊓ (m + n) • x :=
      le_inf (add_le_add inf_le_left inf_le_left) <| by
        rw [add_nsmul]; exact add_le_add inf_le_right inf_le_right
    have h1 := hmono _ _ hinf_le
    rw [map_add] at h1
    have hbuv := le_csSup (bddAbove_truncProjCone x hf (u + v)) ⟨m + n, rfl⟩
    linarith

omit [HasSolidNorm E] in
private lemma truncProjCone_smul
    {x : E} (hx : 0 ≤ x) {f : OrderedDual E} (hf : 0 ≤ f)
    {c : ℝ} (hc : 0 ≤ c) {u : E} (_hu : 0 ≤ u) :
    truncProjCone x f (c • u) = c * truncProjCone x f u := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [truncProjCone, inf_eq_left.mpr (nsmul_nonneg hx _)]
  · have hmono : ∀ a b : E, a ≤ b → ofOrderedDual f a ≤ ofOrderedDual f b := fun a b hab ↦ by
      have h := nonneg_iff.mp hf _ (sub_nonneg.mpr hab); rw [map_sub] at h; linarith
    dsimp [truncProjCone]
    refine le_antisymm ?_ ?_
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (c⁻¹ * (n : ℝ))
      have hle : (c • u) ⊓ n • x ≤ c • (u ⊓ k • x) := by
        have hinv : c⁻¹ • ((c • u) ⊓ n • x) ≤ u ⊓ k • x := by
          refine le_inf ?_ ?_
          · simpa [inv_smul_smul₀ hcpos.ne'] using
              smul_le_smul_of_nonneg_left (inf_le_left : (c • u) ⊓ n • x ≤ c • u)
                (inv_nonneg.mpr hcpos.le)
          · have h1 := smul_le_smul_of_nonneg_left (inf_le_right : (c • u) ⊓ n • x ≤ n • x)
              (inv_nonneg.mpr hcpos.le)
            rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h1
            have h2 : (c⁻¹ * (n : ℝ)) • x ≤ (k : ℝ) • x := smul_le_smul_of_nonneg_right hk hx
            rw [Nat.cast_smul_eq_nsmul] at h2
            rw [← Nat.cast_smul_eq_nsmul ℝ]
            exact h1.trans h2
        simpa [smul_inv_smul₀ hcpos.ne'] using smul_le_smul_of_nonneg_left hinv hcpos.le
      have h1 := hmono _ _ hle
      rw [map_smul, smul_eq_mul] at h1
      have hbu := le_csSup (bddAbove_truncProjCone x hf u) ⟨k, rfl⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hbu hcpos.le)
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      rw [le_div_iff₀' hcpos]
      obtain ⟨k, hk⟩ := exists_nat_ge (c * (n : ℝ))
      have hle : c • (u ⊓ n • x) ≤ (c • u) ⊓ k • x := by
        refine le_inf (smul_le_smul_of_nonneg_left inf_le_left hcpos.le) ?_
        have h1 := smul_le_smul_of_nonneg_left (inf_le_right : u ⊓ n • x ≤ n • x) hcpos.le
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h1
        have h2 : (c * (n : ℝ)) • x ≤ (k : ℝ) • x := smul_le_smul_of_nonneg_right hk hx
        rw [Nat.cast_smul_eq_nsmul] at h2
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        exact h1.trans h2
      have h1 := hmono _ _ hle
      rw [map_smul, smul_eq_mul] at h1
      exact h1.trans (le_csSup (bddAbove_truncProjCone x hf (c • u)) ⟨k, rfl⟩)

/-- **Dual truncation projection** `PaperLib.OrderedDual.truncProj x hx f hf`: for `0 ≤ x : E`
and `0 ≤ f : OrderedDual E`, the positive dual functional `P_x^* f` defined on `z ≥ 0` by
`sSup_{n : ℕ} f (z ⊓ n • x)`. -/
@[expose]
noncomputable def truncProj (x : E) (hx : 0 ≤ x) (f : OrderedDual E) (hf : 0 ≤ f) :
    OrderedDual E :=
  let φ : E → ℝ := fun w ↦ sSup (range fun n : ℕ ↦ ofOrderedDual f (w ⊓ n • x))
  have hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → φ (u + v) = φ u + φ v := by
    intro _ _ hu hv
    exact truncProjCone_add hx hf hu hv
  have hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → φ (c • u) = c * φ u := by
    intro _ hc _ hu
    exact truncProjCone_smul hx hf hc hu
  have hbound : ∀ z : E, ‖φ z⁺ - φ z⁻‖ ≤ ‖f‖ * ‖z‖ := fun z ↦ by
    have hcone_le : ∀ {w : E}, 0 ≤ w → 0 ≤ φ w ∧ φ w ≤ ofOrderedDual f w := fun {w} hw ↦ by
      refine ⟨?_, csSup_le (range_nonempty _) ?_⟩
      · have hle : ofOrderedDual f (w ⊓ 0 • x) ≤
            sSup (range fun n : ℕ ↦ ofOrderedDual f (w ⊓ n • x)) :=
          le_csSup (bddAbove_truncProjCone x hf w) ⟨0, rfl⟩
        have h0 : ofOrderedDual f (w ⊓ 0 • x) = 0 := by simp [inf_eq_right.mpr hw]
        rw [h0] at hle
        exact hle
      · rintro _ ⟨n, rfl⟩
        have h := nonneg_iff.mp hf _ (sub_nonneg.mpr (inf_le_left : w ⊓ n • x ≤ w))
        rw [map_sub] at h; linarith
    have hp := hcone_le (posPart_nonneg z)
    have hn := hcone_le (negPart_nonneg z)
    rw [Real.norm_eq_abs]
    calc |φ z⁺ - φ z⁻|
        ≤ φ z⁺ + φ z⁻ := by rw [abs_le]; constructor <;> linarith
      _ ≤ ofOrderedDual f z⁺ + ofOrderedDual f z⁻ := add_le_add hp.2 hn.2
      _ = ofOrderedDual f |z| := by rw [← map_add, posPart_add_negPart]
      _ ≤ ‖ofOrderedDual f |z|‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖|z|‖ := (ofOrderedDual f).le_opNorm |z|
      _ = ‖f‖ * ‖z‖ := by rw [norm_abs_eq_norm]
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ φ z⁺ - φ z⁻
      map_add' := fun a b ↦ by
        have h : (a + b)⁺ + (a⁻ + b⁻) = (a⁺ + b⁺) + (a + b)⁻ :=
          sub_eq_sub_iff_add_eq_add.mp <| by
            rw [posPart_sub_negPart]
            conv_lhs => rw [← posPart_sub_negPart a, ← posPart_sub_negPart b]
            abel
        have hσ := congrArg φ h
        rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg a) (negPart_nonneg b)),
          hadd (negPart_nonneg a) (negPart_nonneg b),
          hadd (add_nonneg (posPart_nonneg a) (posPart_nonneg b)) (negPart_nonneg _),
          hadd (posPart_nonneg a) (posPart_nonneg b)] at hσ
        linarith
      map_smul' := fun c a ↦ by
        have hpos {r : ℝ} (hr : 0 ≤ r) (z : E) : (r • z)⁺ = r • z⁺ := by
          rcases hr.eq_or_lt with rfl | hrpos
          · simp
          · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := E) hrpos).map_sup z 0).symm
        have hneg {r : ℝ} (hr : 0 ≤ r) (z : E) : (r • z)⁻ = r • z⁻ := by
          rw [← posPart_neg, ← smul_neg, hpos hr, posPart_neg]
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg a),
            hsmul hc (negPart_nonneg a), mul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • a = (-c) • (-a) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            hsmul hnc (negPart_nonneg a), hsmul hnc (posPart_nonneg a)]
          ring }
  toOrderedDual (L.mkContinuous ‖f‖ hbound)

/-- Evaluation formula for `OrderedDual.truncProj` on nonnegative vectors `0 ≤ z`. -/
theorem truncProj_apply_of_nonneg (x : E) (hx : 0 ≤ x) (f : OrderedDual E) (hf : 0 ≤ f)
    {z : E} (hz : 0 ≤ z) :
    ofOrderedDual (truncProj x hx f hf) z =
      sSup (range fun n : ℕ ↦ ofOrderedDual f (z ⊓ n • x)) := by
  have heval : ofOrderedDual (truncProj x hx f hf) z =
      truncProjCone x f z⁺ - truncProjCone x f z⁻ := rfl
  rw [heval, posPart_eq_self.mpr hz, negPart_eq_zero.mpr hz]
  have h0 : truncProjCone x f 0 = 0 := by
    simp [truncProjCone, inf_eq_left.mpr (nsmul_nonneg hx _)]
  rw [h0, sub_zero]
  rfl

/-- `0 ≤ truncProj x hx f hf`. -/
theorem truncProj_nonneg (x : E) (hx : 0 ≤ x) (f : OrderedDual E) (hf : 0 ≤ f) :
    0 ≤ truncProj x hx f hf := fun z hz ↦ by
  rw [truncProj_apply_of_nonneg x hx f hf hz]
  have hle := le_csSup (bddAbove_truncProjCone x hf z) ⟨0, rfl⟩
  simpa [inf_eq_right.mpr hz] using hle

/-- `truncProj x hx f hf ≤ f`. -/
theorem truncProj_le (x : E) (hx : 0 ≤ x) (f : OrderedDual E) (hf : 0 ≤ f) :
    truncProj x hx f hf ≤ f := fun z hz ↦ by
  rw [truncProj_apply_of_nonneg x hx f hf hz]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  have h := nonneg_iff.mp hf _ (sub_nonneg.mpr (inf_le_left : z ⊓ n • x ≤ z))
  rw [map_sub] at h; linarith

/-- `truncProj x hx f hf` reproduces `f` at `x`:
`ofOrderedDual (truncProj x hx f hf) x = ofOrderedDual f x`. -/
theorem truncProj_self (x : E) (hx : 0 ≤ x) (f : OrderedDual E) (hf : 0 ≤ f) :
    ofOrderedDual (truncProj x hx f hf) x = ofOrderedDual f x := by
  rw [truncProj_apply_of_nonneg x hx f hf hx]
  refine le_antisymm ?_ ?_
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    have h := nonneg_iff.mp hf _ (sub_nonneg.mpr (inf_le_left : x ⊓ n • x ≤ x))
    rw [map_sub] at h; linarith
  · have hle := le_csSup (bddAbove_truncProjCone x hf x) ⟨1, rfl⟩
    simpa [one_smul, inf_idem] using hle

/-- Disjoint vectors `x₁, x₂ ≥ 0` yield disjoint dual truncation projections
`VectorLattice.Disjoint (truncProj x₁ hx₁ f₁ hf₁) (truncProj x₂ hx₂ f₂ hf₂)`. -/
theorem disjoint_truncProj_of_disjoint {x₁ x₂ : E} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hdisj : VectorLattice.Disjoint x₁ x₂)
    (f₁ f₂ : OrderedDual E) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    VectorLattice.Disjoint (truncProj x₁ hx₁ f₁ hf₁) (truncProj x₂ hx₂ f₂ hf₂) := by
  let P₁ := truncProj x₁ hx₁ f₁ hf₁
  let P₂ := truncProj x₂ hx₂ f₂ hf₂
  rw [VectorLattice.disjoint_iff_of_nonneg (truncProj_nonneg x₁ hx₁ f₁ hf₁)
    (truncProj_nonneg x₂ hx₂ f₂ hf₂)]
  refine le_antisymm ?_ (le_inf (truncProj_nonneg x₁ hx₁ f₁ hf₁) (truncProj_nonneg x₂ hx₂ f₂ hf₂))
  intro z hz
  change ofOrderedDual (P₁ ⊓ P₂) z ≤ 0
  rw [inf_apply_of_nonneg P₁ P₂ hz]
  have hz_le : ∀ n : ℕ, ofOrderedDual P₁ (z ⊓ n • x₂) = 0 := fun n ↦ by
    rw [truncProj_apply_of_nonneg x₁ hx₁ f₁ hf₁ (le_inf hz (nsmul_nonneg hx₂ n))]
    refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
    · rintro _ ⟨m, rfl⟩
      have hinf0 : (z ⊓ n • x₂) ⊓ m • x₁ = 0 := by
        refine le_antisymm ?_ (le_inf (le_inf hz (nsmul_nonneg hx₂ n)) (nsmul_nonneg hx₁ m))
        calc (z ⊓ n • x₂) ⊓ m • x₁ ≤ n • x₂ ⊓ m • x₁ := inf_le_inf_right _ inf_le_right
          _ = m • x₁ ⊓ n • x₂ := inf_comm _ _
          _ = 0 := by
            have h12 : x₁ ⊓ x₂ = 0 := (VectorLattice.disjoint_iff_of_nonneg hx₁ hx₂).mp hdisj
            simpa [abs_of_nonneg hx₁, abs_of_nonneg hx₂] using
              nsmul_inf_nsmul_eq_zero h12 m n
      change ofOrderedDual f₁ ((z ⊓ n • x₂) ⊓ m • x₁) ≤ 0
      rw [hinf0, map_zero]
    · have hle : ofOrderedDual f₁ ((z ⊓ n • x₂) ⊓ 0 • x₁) ≤
          sSup (range fun m : ℕ ↦ ofOrderedDual f₁ ((z ⊓ n • x₂) ⊓ m • x₁)) :=
        le_csSup (bddAbove_truncProjCone x₁ hf₁ (z ⊓ n • x₂)) ⟨0, rfl⟩
      simpa [inf_eq_right.mpr (le_inf hz (nsmul_nonneg hx₂ n))] using hle
  have hP₂_inf_zero : ∀ ε > 0, ∃ y : E, 0 ≤ y ∧ y ≤ z ∧
      ofOrderedDual P₁ y + ofOrderedDual P₂ (z - y) < ε := fun ε hε ↦ by
    have hP₂z := truncProj_apply_of_nonneg x₂ hx₂ f₂ hf₂ hz
    by_cases h0 : ofOrderedDual P₂ z = 0
    · refine ⟨0, le_rfl, hz, ?_⟩; simpa [h0] using hε
    · have hlt : ofOrderedDual P₂ z - ε <
          sSup (range fun n : ℕ ↦ ofOrderedDual f₂ (z ⊓ n • x₂)) := by
        rw [← hP₂z]; linarith
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (range_nonempty _) hlt
      let y : E := z ⊓ n • x₂
      have hy0 : 0 ≤ y := le_inf hz (nsmul_nonneg hx₂ n)
      have hyz : y ≤ z := inf_le_left
      have hP₂y : ofOrderedDual f₂ y ≤ ofOrderedDual P₂ y := by
        rw [truncProj_apply_of_nonneg x₂ hx₂ f₂ hf₂ hy0]
        have hle : ofOrderedDual f₂ (y ⊓ n • x₂) ≤
            sSup (range fun k : ℕ ↦ ofOrderedDual f₂ (y ⊓ k • x₂)) :=
          le_csSup (bddAbove_truncProjCone x₂ hf₂ y) ⟨n, rfl⟩
        have heq : y ⊓ n • x₂ = y := inf_eq_left.mpr inf_le_right
        rwa [heq] at hle
      have hP₂sub : ofOrderedDual P₂ (z - y) < ε := by rw [map_sub]; linarith
      refine ⟨y, hy0, hyz, ?_⟩
      rw [hz_le n, zero_add]
      exact hP₂sub
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hy0, hyz, hy_lt⟩ := hP₂_inf_zero ε hε
  have hle : sInf {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ z ∧
      r = ofOrderedDual P₁ y + ofOrderedDual P₂ (z - y)} ≤
      ofOrderedDual P₁ y + ofOrderedDual P₂ (z - y) :=
    csInf_le ⟨0, by
      rintro _ ⟨w, hw0, hwz, rfl⟩
      exact add_nonneg (truncProj_nonneg x₁ hx₁ f₁ hf₁ w hw0)
        (truncProj_nonneg x₂ hx₂ f₂ hf₂ (z - w) (sub_nonneg.mpr hwz))⟩ ⟨y, hy0, hyz, rfl⟩
  linarith

/-- Pointwise modulus bound `|ofOrderedDual g y| ≤ ofOrderedDual |g| |y|` on `OrderedDual E`. -/
theorem abs_apply_le_abs_apply (g : OrderedDual E) (y : E) :
    |ofOrderedDual g y| ≤ ofOrderedDual |g| |y| := by
  have hpos : ∀ z : E, ofOrderedDual g z ≤ ofOrderedDual |g| |z| := fun z ↦ by
    have hp := le_abs_self g z⁺ (posPart_nonneg z)
    have hn := neg_le_abs g z⁻ (negPart_nonneg z)
    have hsub1 : ofOrderedDual g z = ofOrderedDual g z⁺ - ofOrderedDual g z⁻ := by
      rw [← map_sub, posPart_sub_negPart]
    have hsub2 : ofOrderedDual |g| |z| = ofOrderedDual |g| z⁺ + ofOrderedDual |g| z⁻ := by
      rw [← map_add, posPart_add_negPart]
    linarith [show -ofOrderedDual g z⁻ ≤ ofOrderedDual |g| z⁻ by simpa using hn]
  have h1 := hpos y
  have h2 : -ofOrderedDual g y ≤ ofOrderedDual |g| |y| := by
    have h' := hpos (-y)
    rwa [map_neg, abs_neg] at h'
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Dual Kantorovich modulus formula: for `g : OrderedDual E` and `0 ≤ u : E`,
`ofOrderedDual |g| u = sSup {r | ∃ y : E, |y| ≤ u ∧ r = |ofOrderedDual g y|}`. -/
theorem abs_apply_eq_sSup (g : OrderedDual E) {u : E} (hu : 0 ≤ u) :
    ofOrderedDual |g| u =
      sSup {r : ℝ | ∃ y : E, |y| ≤ u ∧ r = |ofOrderedDual g y|} := by
  let S : Set ℝ := {r : ℝ | ∃ y : E, |y| ≤ u ∧ r = |ofOrderedDual g y|}
  have hSne : S.Nonempty := ⟨0, 0, by simpa using hu, by simp⟩
  have hSbdd : BddAbove S := ⟨ofOrderedDual |g| u, by
    rintro _ ⟨y, hyu, rfl⟩
    have hmono : ofOrderedDual |g| |y| ≤ ofOrderedDual |g| u := by
      have h := nonneg_iff.mp (abs_nonneg g) _ (sub_nonneg.mpr hyu)
      rw [map_sub] at h; linarith
    exact (abs_apply_le_abs_apply g y).trans hmono⟩
  refine le_antisymm ?_ (csSup_le hSne fun _ ⟨y, hyu, hr⟩ ↦ hr ▸
    (abs_apply_le_abs_apply g y).trans (by
      have h := nonneg_iff.mp (abs_nonneg g) _ (sub_nonneg.mpr hyu)
      rw [map_sub] at h; linarith))
  have habs_eq : |g| = toOrderedDual (StrongDual.posPart (ofOrderedDual (g - -g))) + (-g) := rfl
  have hpos_def : StrongDual.posPartCone (ofOrderedDual (g - -g)) u =
      sSup {r : ℝ | ∃ w : E, 0 ≤ w ∧ w ≤ u ∧ r = ofOrderedDual (g + g) w} := by
    have h1 : g - -g = g + g := sub_neg_eq_add g g
    rw [h1]; rfl
  rw [habs_eq, map_add, ofOrderedDual_toOrderedDual, add_apply,
    StrongDual.posPart_apply_of_nonneg _ hu, hpos_def, map_neg, neg_apply]
  have hle : sSup {r : ℝ | ∃ w : E, 0 ≤ w ∧ w ≤ u ∧ r = ofOrderedDual (g + g) w} ≤
      sSup S + ofOrderedDual g u := by
    refine csSup_le ⟨0, 0, le_rfl, hu, by simp⟩ ?_
    rintro _ ⟨w, hw0, hwu, rfl⟩
    let y : E := (2 : ℝ) • w - u
    have hyu : |y| ≤ u := sup_le
      (sub_le_iff_le_add.mpr (by rw [two_smul]; exact add_le_add hwu hwu))
      (by rw [neg_sub]; exact sub_le_self u (smul_nonneg (by positivity) hw0))
    have hval : ofOrderedDual (g + g) w - ofOrderedDual g u = ofOrderedDual g y := by
      dsimp [y]
      rw [map_add, add_apply, map_sub, map_smul, smul_eq_mul]
      ring
    have hmem := (le_abs_self (ofOrderedDual g y)).trans (le_csSup hSbdd ⟨y, hyu, rfl⟩)
    linarith
  linarith

/-- Whenever `b ≤ |g|` and `η < ofOrderedDual b u` for `0 ≤ u`, there exists `y : E`
with `|y| ≤ u` and `η < |ofOrderedDual g y|`. -/
theorem exists_lt_abs_of_le_abs {g b : OrderedDual E} (hbg : b ≤ |g|)
    {u : E} (hu : 0 ≤ u) {η : ℝ} (hη : η < ofOrderedDual b u) :
    ∃ y : E, |y| ≤ u ∧ η < |ofOrderedDual g y| := by
  have hbu : ofOrderedDual b u ≤ ofOrderedDual |g| u := hbg u hu
  rw [abs_apply_eq_sSup g hu] at hbu
  have hlt : η < sSup {r : ℝ | ∃ y : E, |y| ≤ u ∧ r = |ofOrderedDual g y|} :=
    hη.trans_le hbu
  obtain ⟨_, ⟨y, hyu, rfl⟩, hy⟩ :=
    exists_lt_of_lt_csSup (⟨0, ⟨0, by simpa using hu, by simp⟩⟩ :
      {r : ℝ | ∃ y : E, |y| ≤ u ∧ r = |ofOrderedDual g y|}.Nonempty) hlt
  exact ⟨y, hyu, hy⟩

end DualLatticeFormulas

end OrderedDual

/-! ### Section 2: Finite Disjoint Splitting Lemma and Burkinshaw–Dodds Duality -/

section BurkinshawDodds

/-- **Finite disjoint splitting lemma**: given `K` pairwise disjoint nonnegative dual functionals
`f 0, ..., f (K - 1) : OrderedDual E`, `0 ≤ u : E`, and `δ > 0`, there exist pairwise disjoint
elements `u' 0, ..., u' (K - 1) ∈ [0, u]` such that `ofOrderedDual (f i) (u - u' i) < δ` for all
`i < K`. -/
theorem exists_disjoint_splitting_of_pairwise_disjoint_orderedDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {K : ℕ} {f : Fin K → OrderedDual E} (hf0 : ∀ i, 0 ≤ f i)
    (hdisj : ∀ i j, i ≠ j → VectorLattice.Disjoint (f i) (f j))
    {u : E} (hu : 0 ≤ u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u' : Fin K → E, (∀ i, 0 ≤ u' i ∧ u' i ≤ u) ∧
      (∀ i j, i ≠ j → VectorLattice.Disjoint (u' i) (u' j)) ∧
      ∀ i, OrderedDual.ofOrderedDual (f i) (u - u' i) < δ := by
  rcases eq_or_ne K 0 with rfl | hK0
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hKpos_nat : 0 < K := Nat.pos_of_ne_zero hK0
  have hne_fin : Nonempty (Fin K) := ⟨⟨0, hKpos_nat⟩⟩
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hKpos_nat⟩, Finset.mem_univ _⟩
  have hpair : ∀ i j : Fin K, i ≠ j → ∃ y : E, 0 ≤ y ∧ y ≤ u ∧
      OrderedDual.ofOrderedDual (f i) y + OrderedDual.ofOrderedDual (f j) (u - y) <
        δ / ((K : ℝ) * (K : ℝ)) := by
    intro i j hij
    have hinf0 : OrderedDual.ofOrderedDual (f i ⊓ f j) u = 0 := by
      have h0 : f i ⊓ f j = 0 :=
        (VectorLattice.disjoint_iff_of_nonneg (hf0 i) (hf0 j)).mp (hdisj i j hij)
      rw [h0, map_zero, zero_apply]
    rw [OrderedDual.inf_apply_of_nonneg (f i) (f j) hu] at hinf0
    have hKpos : (0 : ℝ) < (K : ℝ) * (K : ℝ) := by positivity
    have hlt : sInf {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧
        r = OrderedDual.ofOrderedDual (f i) y + OrderedDual.ofOrderedDual (f j) (u - y)} <
        δ / ((K : ℝ) * (K : ℝ)) := by
      rw [hinf0]; exact div_pos hδ hKpos
    obtain ⟨_, ⟨y, hy0, hyu, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt
      (⟨OrderedDual.ofOrderedDual (f j) u, ⟨0, le_rfl, hu, by simp⟩⟩ :
        {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧
          r = OrderedDual.ofOrderedDual (f i) y + OrderedDual.ofOrderedDual (f j) (u - y)}.Nonempty)
      hlt
    exact ⟨y, hy0, hyu, hy_lt⟩
  let y : Fin K → Fin K → E := fun i j ↦
    if hij : i = j then 0 else Classical.choose (hpair i j hij)
  have hy0 : ∀ i j, 0 ≤ y i j := fun i j ↦ by
    dsimp [y]; split_ifs with hij
    · exact le_rfl
    · exact (Classical.choose_spec (hpair i j hij)).1
  have hyu : ∀ i j, y i j ≤ u := fun i j ↦ by
    dsimp [y]; split_ifs with hij
    · exact hu
    · exact (Classical.choose_spec (hpair i j hij)).2.1
  have hy_small : ∀ i j, i ≠ j →
      OrderedDual.ofOrderedDual (f i) (y i j) + OrderedDual.ofOrderedDual (f j) (u - y i j) <
        δ / ((K : ℝ) * (K : ℝ)) := fun i j hij ↦ by
    dsimp [y]
    split_ifs
    · exact (hij (by assumption)).elim
    · exact (Classical.choose_spec (hpair i j hij)).2.2
  let w : Fin K → Fin K → E := fun i j ↦ u - y i j
  have hw_bounds : ∀ i j, 0 ≤ w i j ∧ w i j ≤ u := fun i j ↦
    ⟨sub_nonneg.mpr (hyu i j), sub_le_self u (hy0 i j)⟩
  let z : Fin K → E := fun i ↦ Finset.univ.inf' huniv_ne (w i)
  have hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ u := fun i ↦
    ⟨Finset.le_inf' _ _ fun j _ ↦ (hw_bounds i j).1,
      (Finset.inf'_le (w i) (Finset.mem_univ i)).trans (hw_bounds i i).2⟩
  have hz_le_w : ∀ i j, z i ≤ w i j := fun i j ↦ Finset.inf'_le (w i) (Finset.mem_univ j)
  have hsub_le : ∀ i, u - z i ≤ ∑ j ∈ Finset.univ, y i j := fun i ↦ by
    have hrec : ∀ (t : Finset (Fin K)) (ht : t.Nonempty),
        u - t.inf' ht (w i) = t.sup' ht (fun j ↦ y i j) := by
      intro t ht
      classical
      induction t using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty ht).elim
      | insert a t' _ ih =>
        by_cases ht' : t'.Nonempty
        · rw [Finset.inf'_insert ht' (w i), Finset.sup'_insert ht' (fun j ↦ y i j),
            sub_inf, ih ht']
          congr 1; dsimp [w]; abel
        · rw [Finset.not_nonempty_iff_eq_empty] at ht'
          subst ht'; simp [w]
    have hsup : u - z i = Finset.univ.sup' huniv_ne (fun j ↦ y i j) :=
      hrec Finset.univ huniv_ne
    rw [hsup]
    exact Finset.sup'_le _ _ fun j _ ↦ Finset.single_le_sum (fun k _ ↦ hy0 i k) (Finset.mem_univ j)
  have hfi_small : ∀ i, OrderedDual.ofOrderedDual (f i) (u - z i) < δ / (K : ℝ) := fun i ↦ by
    have hmono : OrderedDual.ofOrderedDual (f i) (u - z i) ≤
        ∑ j ∈ Finset.univ, OrderedDual.ofOrderedDual (f i) (y i j) := by
      have h := OrderedDual.nonneg_iff.mp (hf0 i) _ (sub_nonneg.mpr (hsub_le i))
      rw [map_sub, map_sum] at h
      linarith
    have hterm : ∀ j : Fin K, OrderedDual.ofOrderedDual (f i) (y i j) <
        δ / ((K : ℝ) * (K : ℝ)) := fun j ↦ by
      by_cases hij : i = j
      · subst hij
        have hy00 : y i i = 0 := by
          dsimp [y]; split_ifs with h
          · rfl
          · exact (h rfl).elim
        rw [hy00, map_zero]
        positivity
      · have hpos : 0 ≤ OrderedDual.ofOrderedDual (f j) (u - y i j) :=
          hf0 j _ (sub_nonneg.mpr (hyu i j))
        linarith [hy_small i j hij]
    have hsum_lt : ∑ j ∈ Finset.univ, OrderedDual.ofOrderedDual (f i) (y i j) <
        ∑ _j ∈ (Finset.univ : Finset (Fin K)), δ / ((K : ℝ) * (K : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun j _ ↦ hterm j
    have hcard : ∑ _j ∈ (Finset.univ : Finset (Fin K)), δ / ((K : ℝ) * (K : ℝ)) = δ / (K : ℝ) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hK0]
    linarith
  have hz_inf_small : ∀ i j, i ≠ j →
      OrderedDual.ofOrderedDual (f j) (z i ⊓ z j) < δ / ((K : ℝ) * (K : ℝ)) := fun i j hij ↦ by
    have hle : z i ⊓ z j ≤ u - y i j := (inf_le_left : z i ⊓ z j ≤ z i).trans (hz_le_w i j)
    have h1 : OrderedDual.ofOrderedDual (f j) (z i ⊓ z j) ≤
        OrderedDual.ofOrderedDual (f j) (u - y i j) := by
      have h := OrderedDual.nonneg_iff.mp (hf0 j) _ (sub_nonneg.mpr hle)
      rw [map_sub] at h; linarith
    have hpos : 0 ≤ OrderedDual.ofOrderedDual (f i) (y i j) := hf0 i _ (hy0 i j)
    linarith [hy_small i j hij]
  let u' : Fin K → E := fun i ↦
    z i - ∑ j ∈ Finset.univ.erase i, (z i ⊓ z j)
  have hu'_posPart : ∀ i, 0 ≤ u' i ⊔ 0 := fun _ ↦ le_sup_right
  refine ⟨fun i ↦ u' i ⊔ 0, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · refine ⟨le_sup_right, sup_le ?_ hu⟩
    exact (sub_le_self (z i) (Finset.sum_nonneg fun j _ ↦
      le_inf (hz_bounds i).1 (hz_bounds j).1)).trans (hz_bounds i).2
  · rw [VectorLattice.disjoint_iff_of_nonneg (hu'_posPart i) (hu'_posPart j)]
    refine le_antisymm ?_ (le_inf (hu'_posPart i) (hu'_posPart j))
    have hi_le : u' i ⊔ 0 ≤ (z i - (z i ⊓ z j)) ⊔ 0 := by
      refine sup_le_sup_right (sub_le_sub_left ?_ (z i)) 0
      exact Finset.single_le_sum (fun k _ ↦ le_inf (hz_bounds i).1 (hz_bounds k).1)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hj_le : u' j ⊔ 0 ≤ (z j - (z i ⊓ z j)) ⊔ 0 := by
      refine sup_le_sup_right (sub_le_sub_left ?_ (z j)) 0
      rw [inf_comm (z i) (z j)]
      exact Finset.single_le_sum (fun k _ ↦ le_inf (hz_bounds j).1 (hz_bounds k).1)
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hdisj_z : ((z i - (z i ⊓ z j)) ⊔ 0) ⊓ ((z j - (z i ⊓ z j)) ⊔ 0) = 0 := by
      let w0 : E := z i - z j
      have h1' : (z i - (z i ⊓ z j)) ⊔ 0 = w0⁺ := by
        have heq : z i - (z i ⊓ z j) = w0⁺ := by
          rw [sub_inf, sub_self, sup_comm, posPart_def]
        rw [heq]; exact sup_eq_left.mpr (posPart_nonneg w0)
      have h2' : (z j - (z i ⊓ z j)) ⊔ 0 = w0⁻ := by
        have hinf : z i ⊓ z j = z j ⊓ z i := inf_comm _ _
        have hneg : z j - z i = -w0 := by dsimp [w0]; abel
        have heq : z j - (z i ⊓ z j) = w0⁻ := by
          rw [hinf, sub_inf, sub_self, sup_comm, hneg, negPart_def]
        rw [heq]; exact sup_eq_left.mpr (negPart_nonneg w0)
      rw [h1', h2']
      exact posPart_inf_negPart_eq_zero w0
    exact (inf_le_inf hi_le hj_le).trans_eq hdisj_z
  · have hle_sub : u - (u' i ⊔ 0) ≤ (u - z i) + ∑ j ∈ Finset.univ.erase i, (z j ⊓ z i) := by
      have h1 : z i - ∑ j ∈ Finset.univ.erase i, (z j ⊓ z i) ≤ u' i ⊔ 0 := by
        refine le_trans ?_ le_sup_left
        dsimp [u']
        refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) (z i)
        rw [inf_comm]
      calc u - (u' i ⊔ 0) ≤ u - (z i - ∑ j ∈ Finset.univ.erase i, (z j ⊓ z i)) :=
            sub_le_sub_left h1 u
        _ = (u - z i) + ∑ j ∈ Finset.univ.erase i, (z j ⊓ z i) := by abel
    have hmono : OrderedDual.ofOrderedDual (f i) (u - (u' i ⊔ 0)) ≤
        OrderedDual.ofOrderedDual (f i) (u - z i) +
          ∑ j ∈ Finset.univ.erase i, OrderedDual.ofOrderedDual (f i) (z j ⊓ z i) := by
      have h := OrderedDual.nonneg_iff.mp (hf0 i) _ (sub_nonneg.mpr hle_sub)
      rw [map_sub, map_add, map_sum] at h
      linarith
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, OrderedDual.ofOrderedDual (f i) (z j ⊓ z i) ≤
        ((K : ℝ) - 1) * (δ / ((K : ℝ) * (K : ℝ))) := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          OrderedDual.ofOrderedDual (f i) (z j ⊓ z i) ≤ δ / ((K : ℝ) * (K : ℝ)) := fun j hj ↦
        (hz_inf_small j i (Finset.mem_erase.mp hj).1).le
      calc ∑ j ∈ Finset.univ.erase i, OrderedDual.ofOrderedDual (f i) (z j ⊓ z i)
          ≤ ∑ _j ∈ Finset.univ.erase i, δ / ((K : ℝ) * (K : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((K : ℝ) - 1) * (δ / ((K : ℝ) * (K : ℝ))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
              nsmul_eq_mul, Nat.cast_sub hKpos_nat, Nat.cast_one]
    have hcalc : δ / (K : ℝ) + ((K : ℝ) - 1) * (δ / ((K : ℝ) * (K : ℝ))) ≤ δ := by
      have hKpos : (0 : ℝ) < K := by positivity
      have heq : δ / (K : ℝ) + ((K : ℝ) - 1) * (δ / ((K : ℝ) * (K : ℝ))) =
          δ * ((2 * (K : ℝ) - 1) / ((K : ℝ) * (K : ℝ))) := by
        field_simp [hKpos.ne']
        ring
      rw [heq]
      refine mul_le_of_le_one_right hδ.le ?_
      rw [div_le_one (by positivity)]
      nlinarith [show (1 : ℝ) ≤ K by exact_mod_cast hKpos_nat]
    linarith [hfi_small i]

end BurkinshawDodds

namespace NormedSpace
open _root_.NormedSpace

section BurkinshawDoddsDuality

/-- Helper lemma: given a pairwise disjoint sequence `b` in `(solidClosure B)_+`, `0 ≤ u : E`,
and `η > 0` with `η ≤ b_n u` for infinitely many `n`, construct a pairwise disjoint sequence
`c_k ∈ [0, u]` and indices `m_k` with `η / 2 < b_{m_k} c_k`. -/
private lemma exists_disjoint_sub_of_infinitely_many_eval_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {B : Set (OrderedDual E)} {M : ℝ} (hBM : ∀ b ∈ B, ‖b‖ ≤ M)
    {b : ℕ → OrderedDual E} (hb0 : ∀ n, 0 ≤ b n) (hbB : ∀ n, b n ∈ solidClosure B)
    (hb_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (b m) (b n))
    {u : E} (hu0 : 0 ≤ u) {η : ℝ} (hη : 0 < η)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, η ≤ OrderedDual.ofOrderedDual (b n) u) :
    ∃ (c : ℕ → E) (m : ℕ → ℕ), (∀ k, 0 ≤ c k ∧ c k ≤ u) ∧
      (∀ j k, j ≠ k → VectorLattice.Disjoint (c j) (c k)) ∧
      (∀ k, η / 2 < OrderedDual.ofOrderedDual (b (m k)) (c k)) := by
  have hBnorm_b : ∀ n, ‖b n‖ ≤ M := fun n ↦ by
    obtain ⟨g, hgB, hbg⟩ := hbB n
    exact (HasSolidNorm.solid hbg).trans (hBM g hgB)
  let K : ℕ → ℕ := fun k ↦ Nat.ceil (4 * (M * ‖u‖ + 1) * (2 : ℝ) ^ (k + 2) / η) + 1
  have hKpos : ∀ k, 0 < K k := fun k ↦ Nat.succ_pos _
  have hstep : ∀ k : ℕ, ∀ (S : Set ℕ) (x : E), (∀ N, ∃ n ≥ N, n ∈ S) → 0 ≤ x → x ≤ u →
      (∀ n ∈ S, η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) ≤ OrderedDual.ofOrderedDual (b n) x) →
      ∃ (S' : Set ℕ) (m' : ℕ) (c' x' : E), (∀ N, ∃ n ≥ N, n ∈ S') ∧
        0 ≤ c' ∧ c' ≤ x ∧ 0 ≤ x' ∧ x' ≤ x ∧ VectorLattice.Disjoint c' x' ∧
        η / 2 < OrderedDual.ofOrderedDual (b m') c' ∧
        (∀ n ∈ S', η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) ≤
          OrderedDual.ofOrderedDual (b n) x') := by
    intro k S x hSinf hx0 hxu hx_big
    let pickNat : ℕ → ℕ := Nat.rec (Classical.choose (hSinf 0))
      fun _ prev ↦ Classical.choose (hSinf (prev + 1))
    have hpickNat_mem : ∀ t, pickNat t ∈ S := fun t ↦ by
      cases t with
      | zero => exact (Classical.choose_spec (hSinf 0)).2
      | succ t => exact (Classical.choose_spec (hSinf (pickNat t + 1))).2
    have hpickNat_strict : StrictMono pickNat := strictMono_nat_of_lt_succ fun t ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hSinf (pickNat t + 1))).1
    let pickFin : Fin (K k) → ℕ := fun i ↦ pickNat i.val
    have hpick_mem : ∀ i, pickFin i ∈ S := fun i ↦ hpickNat_mem i.val
    have hpick_inj : Function.Injective pickFin := fun i j hij ↦
      Fin.ext (hpickNat_strict.injective hij)
    let δk : ℝ := η / (2 * (2 : ℝ) ^ (k + 3))
    have hδk : 0 < δk := by positivity
    obtain ⟨u', hu'_bounds, hu'_disj, hu'_small⟩ :=
      exists_disjoint_splitting_of_pairwise_disjoint_orderedDual
        (fun i ↦ hb0 (pickFin i))
        (fun i j hij ↦ hb_disj _ _ (hpick_inj.ne hij))
        hx0 hδk
    have hsum_u' : ∑ i : Fin (K k), u' i ≤ x := by
      have hpart : ∀ (m : ℕ), m ≤ K k →
          0 ≤ ∑ j ∈ Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < m), u' j ∧
          (∀ i : Fin (K k), m ≤ i → VectorLattice.Disjoint
            (∑ j ∈ Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < m), u' j) (u' i)) ∧
          ∑ j ∈ Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < m), u' j ≤ x := fun m ↦ by
        induction m with
        | zero =>
          intro _
          simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
          exact ⟨le_rfl, fun _ _ ↦ VectorLattice.disjoint_zero_left _, hx0⟩
        | succ m ih =>
          intro hm
          have ih' := ih (Nat.le_of_succ_le hm)
          let fm : Fin (K k) := ⟨m, hm⟩
          have hfilt : Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < m + 1) =
              insert fm (Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, fm]
            rw [Nat.lt_succ_iff_lt_or_eq, or_comm, eq_comm]
          have hnot : fm ∉ Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < m) := by
            simp [fm]
          rw [hfilt, Finset.sum_insert hnot]
          have hdisj_fm := ih'.2.1 fm le_rfl
          have hsup := VectorLattice.add_eq_sup_of_disjoint_of_nonneg (hu'_bounds fm).1 ih'.1
            hdisj_fm.symm
          refine ⟨add_nonneg (hu'_bounds fm).1 ih'.1, fun i hi ↦ ?_,
            hsup ▸ sup_le (hu'_bounds fm).2 ih'.2.2⟩
          have hne_fm : fm ≠ i := fun heq ↦ by
            have : (fm : ℕ) = (i : ℕ) := congrArg Fin.val heq
            change m = (i : ℕ) at this
            omega
          exact VectorLattice.disjoint_add_left (hu'_disj fm i hne_fm)
            (ih'.2.1 i (Nat.le_of_succ_le hi))
      have hfull := hpart (K k) le_rfl
      have hfilt_univ : Finset.univ.filter (fun i : Fin (K k) ↦ (i : ℕ) < K k) = Finset.univ := by
        ext i; simp
      rw [hfilt_univ] at hfull
      exact hfull.2.2
    let Mtail : ℕ := pickFin ⟨K k - 1, Nat.sub_lt (hKpos k) Nat.zero_lt_one⟩ + 1
    let S_tail : Set ℕ := S ∩ Ici Mtail
    have hS_tail_inf : ∀ N, ∃ n ≥ N, n ∈ S_tail := fun N ↦ by
      obtain ⟨n, hnN, hnS⟩ := hSinf (max N Mtail)
      exact ⟨n, le_trans (le_max_left _ _) hnN, hnS, le_trans (le_max_right _ _) hnN⟩
    have hbound_sum : ∀ n : ℕ, ∑ i : Fin (K k), OrderedDual.ofOrderedDual (b n) (u' i) ≤ M * ‖u‖ :=
      fun n ↦ by
        rw [← map_sum]
        have hsum_le_u : ∑ i : Fin (K k), u' i ≤ u := hsum_u'.trans hxu
        have h1 : OrderedDual.ofOrderedDual (b n) (∑ i : Fin (K k), u' i) ≤
            OrderedDual.ofOrderedDual (b n) u := by
          have h := OrderedDual.nonneg_iff.mp (hb0 n) _ (sub_nonneg.mpr hsum_le_u)
          rw [map_sub] at h; linarith
        have h2 : OrderedDual.ofOrderedDual (b n) u ≤ ‖b n‖ * ‖u‖ :=
          (Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual (b n)).le_opNorm u)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hBnorm_b n) (norm_nonneg u)))
    have hpigeon : ∃ i₀ : Fin (K k), ∀ N : ℕ, ∃ n ≥ N, n ∈ S_tail ∧
        OrderedDual.ofOrderedDual (b n) (u' i₀) ≤ M * ‖u‖ / (K k : ℝ) := by
      by_contra hno
      push Not at hno
      choose Nbound hNbound using hno
      let Nmax : ℕ := Finset.univ.sup Nbound
      obtain ⟨n, hnN, hnS⟩ := hS_tail_inf Nmax
      have hgt : ∀ i : Fin (K k), M * ‖u‖ / (K k : ℝ) < OrderedDual.ofOrderedDual (b n) (u' i) :=
        fun i ↦ hNbound i n ((Finset.le_sup (f := Nbound) (Finset.mem_univ i)).trans hnN) hnS
      have hsum_gt : ∑ _i : Fin (K k), (M * ‖u‖ / (K k : ℝ)) <
          ∑ i : Fin (K k), OrderedDual.ofOrderedDual (b n) (u' i) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hKpos k⟩, Finset.mem_univ _⟩ fun i _ ↦ hgt i
      have hcard : ∑ _i : Fin (K k), (M * ‖u‖ / (K k : ℝ)) = M * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hKposR : (K k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hKpos k).ne'
        field_simp [hKposR]
      linarith [hbound_sum n]
    obtain ⟨i₀, hi₀⟩ := hpigeon
    let c' : E := (2 : ℝ) • u' i₀ - x
    let cPos : E := c'⁺
    let x' : E := c'⁻
    have hcPos_le : cPos ≤ x := by
      dsimp [cPos, c']
      refine sup_le (sub_le_iff_le_add.mpr ?_) hx0
      rw [two_smul]
      exact add_le_add (hu'_bounds i₀).2 (hu'_bounds i₀).2
    have hx'_le : x' ≤ x := by
      dsimp [x', c']
      refine sup_le ?_ hx0
      rw [neg_sub]
      exact sub_le_self x (smul_nonneg (by positivity) (hu'_bounds i₀).1)
    have hcx_disj : VectorLattice.Disjoint cPos x' := VectorLattice.disjoint_posPart_negPart c'
    have hcPos_big : η / 2 < OrderedDual.ofOrderedDual (b (pickFin i₀)) cPos := by
      have hc' : c' ≤ cPos := le_posPart c'
      have hmono1 : OrderedDual.ofOrderedDual (b (pickFin i₀)) c' ≤
          OrderedDual.ofOrderedDual (b (pickFin i₀)) cPos := by
        have h := OrderedDual.nonneg_iff.mp (hb0 (pickFin i₀)) _ (sub_nonneg.mpr hc')
        rw [map_sub] at h; linarith
      have hbx : η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) ≤
          OrderedDual.ofOrderedDual (b (pickFin i₀)) x :=
        hx_big (pickFin i₀) (hpick_mem i₀)
      have hsub := hu'_small i₀
      have hval : OrderedDual.ofOrderedDual (b (pickFin i₀)) c' =
          OrderedDual.ofOrderedDual (b (pickFin i₀)) x -
            2 * OrderedDual.ofOrderedDual (b (pickFin i₀)) (x - u' i₀) := by
        dsimp [c']
        rw [map_sub, map_smul, smul_eq_mul, map_sub]
        ring
      have h2 : 2 * δk < η * (1 / 2 : ℝ) ^ (k + 1) := by
        dsimp [δk]
        have hpow : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
        rw [hpow, one_div, inv_pow]
        have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        field_simp
        linarith
      linarith
    let S' : Set ℕ := {n ∈ S_tail | OrderedDual.ofOrderedDual (b n) (u' i₀) ≤ M * ‖u‖ / (K k : ℝ)}
    have hx'_big : ∀ n ∈ S', η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) ≤
        OrderedDual.ofOrderedDual (b n) x' := fun n ⟨hnS, hn_small⟩ ↦ by
      have hle : x - (2 : ℝ) • u' i₀ ≤ x' := by
        have h1 : -c' = x - (2 : ℝ) • u' i₀ := by dsimp [c']; abel
        rw [← h1]
        exact le_posPart (-c')
      have hmono : OrderedDual.ofOrderedDual (b n) (x - (2 : ℝ) • u' i₀) ≤
          OrderedDual.ofOrderedDual (b n) x' := by
        have h := OrderedDual.nonneg_iff.mp (hb0 n) _ (sub_nonneg.mpr hle)
        rw [map_sub] at h; linarith
      have hval : OrderedDual.ofOrderedDual (b n) (x - (2 : ℝ) • u' i₀) =
          OrderedDual.ofOrderedDual (b n) x - 2 * OrderedDual.ofOrderedDual (b n) (u' i₀) := by
        rw [map_sub, map_smul, smul_eq_mul]
      have hK_bound : 2 * (M * ‖u‖ / (K k : ℝ)) ≤ η * (1 / 2 : ℝ) ^ (k + 2) := by
        have hKge : 4 * (M * ‖u‖ + 1) * (2 : ℝ) ^ (k + 2) / η ≤ (K k : ℝ) := by
          dsimp [K]; push_cast; linarith [Nat.le_ceil (4 * (M * ‖u‖ + 1) * (2 : ℝ) ^ (k + 2) / η)]
        have hKposR : (0 : ℝ) < K k := by positivity
        have h1 : M * ‖u‖ / (K k : ℝ) ≤ η / (4 * (2 : ℝ) ^ (k + 2)) := by
          rw [div_le_div_iff₀ hKposR (by positivity)]
          have h2 : 4 * (M * ‖u‖ + 1) * (2 : ℝ) ^ (k + 2) ≤ (K k : ℝ) * η :=
            (div_le_iff₀ hη).mp hKge
          have h3 : M * ‖u‖ * (4 * (2 : ℝ) ^ (k + 2)) ≤ 4 * (M * ‖u‖ + 1) * (2 : ℝ) ^ (k + 2) := by
            have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
            nlinarith
          linarith
        rw [one_div, inv_pow]
        have h4 : 2 * (η / (4 * (2 : ℝ) ^ (k + 2))) ≤ η * ((2 : ℝ) ^ (k + 2))⁻¹ := by
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
          field_simp; linarith
        linarith
      have hbx := hx_big n hnS.1
      have hstep_eq : η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) - η * (1 / 2 : ℝ) ^ (k + 2) =
          η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) := by
        rw [pow_succ]; ring
      linarith
    refine ⟨S', pickFin i₀, cPos, x', hi₀, posPart_nonneg _, hcPos_le, negPart_nonneg _, hx'_le,
      hcx_disj, hcPos_big, hx'_big⟩
  let Inv : ℕ → Set ℕ → E → Prop := fun k S x ↦
    (∀ N, ∃ n ≥ N, n ∈ S) ∧ 0 ≤ x ∧ x ≤ u ∧
      ∀ n ∈ S, η * ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)) ≤ OrderedDual.ofOrderedDual (b n) x
  let ResState : Type _ := Σ (k : ℕ), {p : Set ℕ × E // Inv k p.1 p.2}
  let init : ResState := ⟨0, ⟨({n : ℕ | η ≤ OrderedDual.ofOrderedDual (b n) u}, u),
    hinf, hu0, le_rfl, fun n hn ↦ by
      have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (0 + 1) = 1 := by norm_num
      rw [h1, mul_one]; exact hn⟩⟩
  let stepFn (st : ResState) : ResState :=
    let h := hstep st.1 st.2.val.1 st.2.val.2 st.2.property.1 st.2.property.2.1
        st.2.property.2.2.1 st.2.property.2.2.2
    let S' := Classical.choose h
    let x' := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    have hs := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    ⟨st.1 + 1, ⟨(S', x'), hs.1, hs.2.2.2.1, hs.2.2.2.2.1.trans st.2.property.2.2.1,
        hs.2.2.2.2.2.2.2⟩⟩
  let seqState : ℕ → ResState := Nat.rec init fun _ st ↦ stepFn st
  let stepProof (k : ℕ) := hstep (seqState k).1 (seqState k).2.val.1 (seqState k).2.val.2
    (seqState k).2.property.1 (seqState k).2.property.2.1 (seqState k).2.property.2.2.1
        (seqState k).2.property.2.2.2
  let m : ℕ → ℕ := fun k ↦ Classical.choose (Classical.choose_spec (stepProof k))
  let c : ℕ → E := fun k ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (stepProof k)))
  have hc_prop : ∀ k, 0 ≤ c k ∧ c k ≤ (seqState k).2.val.2 ∧
      VectorLattice.Disjoint (c k) (seqState (k + 1)).2.val.2 ∧
      η / 2 < OrderedDual.ofOrderedDual (b (m k)) (c k) := fun k ↦ by
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (stepProof k))))
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  have hstep_le : ∀ r : ℕ, (seqState (r + 1)).2.val.2 ≤ (seqState r).2.val.2 := fun r ↦ by
    have h := hstep (seqState r).1 (seqState r).2.val.1 (seqState r).2.val.2
      (seqState r).2.property.1 (seqState r).2.property.2.1 (seqState r).2.property.2.2.1
          (seqState r).2.property.2.2.2
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))
    exact hs.2.2.2.2.1
  have hle_state : ∀ j k, j ≤ k → (seqState k).2.val.2 ≤ (seqState j).2.val.2 := fun j k hjk ↦ by
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih => exact (hstep_le m).trans ih
  refine ⟨c, m, fun k ↦ ⟨(hc_prop k).1, (hc_prop k).2.1.trans (seqState k).2.property.2.2.1⟩,
    fun j k hjk ↦ ?_, fun k ↦ (hc_prop k).2.2.2⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hck_le : |c k| ≤ |(seqState (j + 1)).2.val.2| := by
      rw [abs_of_nonneg (hc_prop k).1, abs_of_nonneg (seqState (j + 1)).2.property.2.1]
      exact (hc_prop k).2.1.trans (hle_state (j + 1) k hlt)
    exact VectorLattice.disjoint_of_abs_le_right hck_le (hc_prop j).2.2.1
  · have hcj_le : |c j| ≤ |(seqState (k + 1)).2.val.2| := by
      rw [abs_of_nonneg (hc_prop j).1, abs_of_nonneg (seqState (k + 1)).2.property.2.1]
      exact (hc_prop j).2.1.trans (hle_state (k + 1) j hgt)
    exact (VectorLattice.disjoint_of_abs_le_right hcj_le (hc_prop k).2.2.1).symm

/-- **Burkinshaw–Dodds Duality Theorem**: for a real Banach lattice `E` and nonempty bounded
subsets `A ⊆ E` and `B ⊆ OrderedDual E`, every pairwise disjoint sequence in `solidClosure A`
is uniformly null on `B` if and only if every pairwise disjoint sequence in `solidClosure B` is
uniformly null on `A`. -/
theorem burkinshaw_dodds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    {A : Set E} {B : Set (OrderedDual E)}
    (_hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (_hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) :
    (∀ a : ℕ → E, (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b ∈ B, |OrderedDual.ofOrderedDual b (a n)| < ε) ↔
    (∀ b : ℕ → OrderedDual E, (∀ n, b n ∈ LatticeOrderedAddCommGroup.solidClosure B) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (b m) (b n)) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ a ∈ A, |OrderedDual.ofOrderedDual (b n) a| < ε) := by
  obtain ⟨MA₀, hMA₀⟩ := isBounded_iff_forall_norm_le.mp hAbdd
  let MA : ℝ := max MA₀ 0
  have hMA0 : 0 ≤ MA := le_max_right MA₀ 0
  have hA_norm : ∀ a ∈ A, ‖a‖ ≤ MA := fun a ha ↦ (hMA₀ a ha).trans (le_max_left MA₀ 0)
  obtain ⟨MB₀, hMB₀⟩ := isBounded_iff_forall_norm_le.mp hBbdd
  let MB : ℝ := max MB₀ 0
  have hBM_norm : ∀ b ∈ B, ‖b‖ ≤ MB := fun b hb ↦ (hMB₀ b hb).trans (le_max_left MB₀ 0)
  have hA_to_B_solid :
      (∀ a : ℕ → E, (∀ n, a n ∈ solidClosure A) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b ∈ B, |OrderedDual.ofOrderedDual b (a n)| < ε) →
      (∀ b : ℕ → OrderedDual E, (∀ n, b n ∈ solidClosure B) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (b m) (b n)) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ a ∈ A, |OrderedDual.ofOrderedDual (b n) a| < ε) := by
    intro hA_to_B
    by_contra hnot
    push Not at hnot
    obtain ⟨b, hbB, hb_disj, ε, hε, hfreq⟩ := hnot
    have hseq : ∀ N : ℕ, ∃ k > N, ∃ a ∈ A, ε ≤ |OrderedDual.ofOrderedDual (b k) a| := fun N ↦ by
      obtain ⟨k, hk, a, haA, hka⟩ := hfreq (N + 1)
      exact ⟨k, by omega, a, haA, hka⟩
    choose nxt hnxt_gt a₀ ha₀A ha₀_big using hseq
    let pre : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev
    let φ : ℕ → ℕ := fun n ↦ nxt (pre n)
    have hpre_succ : ∀ n, pre (n + 1) = φ n := fun _ ↦ rfl
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp [φ]
      rw [hpre_succ]
      exact hnxt_gt (φ n)
    let b' : ℕ → OrderedDual E := fun n ↦ |b (φ n)|
    have hb'0 : ∀ n, 0 ≤ b' n := fun n ↦ abs_nonneg _
    have hb'B : ∀ n, b' n ∈ solidClosure B := fun n ↦ by
      obtain ⟨g, hgB, hle⟩ := hbB (φ n)
      exact ⟨g, hgB, by simpa only [b', abs_abs] using hle⟩
    have hb'_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (b' m) (b' n) := fun m n hmn ↦
      VectorLattice.disjoint_abs_left.mpr (VectorLattice.disjoint_abs_right.mpr
        (hb_disj (φ m) (φ n) (hφ_strict.injective.ne hmn)))
    let aPos : ℕ → E := fun n ↦ |a₀ (pre n)|
    have haPos_0 : ∀ n, 0 ≤ aPos n := fun n ↦ abs_nonneg _
    have haPos_norm : ∀ n, ‖aPos n‖ ≤ MA := fun n ↦
      (norm_abs_eq_norm _).trans_le (hA_norm _ (ha₀A (pre n)))
    have haPos_mem : ∀ n, aPos n ∈ solidClosure A := fun n ↦
      ⟨a₀ (pre n), ha₀A (pre n), by simp [aPos]⟩
    have haPos_big : ∀ n, ε ≤ OrderedDual.ofOrderedDual (b' n) (aPos n) := fun n ↦
      (ha₀_big (pre n)).trans (OrderedDual.abs_apply_le_abs_apply (b (φ n)) (a₀ (pre n)))
    by_cases hex_x : ∃ x ∈ solidClosure A, 0 ≤ x ∧
        ∃ η > 0, ∀ N : ℕ, ∃ n ≥ N, η ≤ OrderedDual.ofOrderedDual (b' n) x
    · obtain ⟨x, hxA, hx0, η, hη, hinf⟩ := hex_x
      obtain ⟨c, m, hc_bounds, hc_disj, hc_big⟩ :=
        exists_disjoint_sub_of_infinitely_many_eval_ge hBM_norm hb'0 hb'B hb'_disj hx0 hη hinf
      have hy_ex : ∀ k, ∃ g ∈ B, ∃ y : E, |y| ≤ c k ∧
          η / 2 < |OrderedDual.ofOrderedDual g y| := fun k ↦ by
        obtain ⟨g, hgB, hbg⟩ := hb'B (m k)
        rw [abs_of_nonneg (hb'0 (m k))] at hbg
        obtain ⟨y, hy_le, hy_big⟩ := OrderedDual.exists_lt_abs_of_le_abs
          hbg (hc_bounds k).1 (hc_big k)
        exact ⟨g, hgB, y, hy_le, hy_big⟩
      choose g hgB y hy_le hy_big using hy_ex
      have hyA : ∀ k, y k ∈ solidClosure A := fun k ↦ by
        obtain ⟨a_src, ha_src, hxa⟩ := hxA
        exact ⟨a_src, ha_src, (hy_le k).trans ((hc_bounds k).2.trans ((le_abs_self x).trans hxa))⟩
      have hy_disj : ∀ j k, j ≠ k → VectorLattice.Disjoint (y j) (y k) := fun j k hjk ↦
        VectorLattice.disjoint_of_abs_le_left
          ((hy_le j).trans (abs_of_nonneg (hc_bounds j).1).symm.le)
          (VectorLattice.disjoint_of_abs_le_right
            ((hy_le k).trans (abs_of_nonneg (hc_bounds k).1).symm.le) (hc_disj j k hjk))
      obtain ⟨K₀, hK₀⟩ := hA_to_B y hyA hy_disj (η / 2) (half_pos hη)
      linarith [hK₀ K₀ le_rfl (g K₀) (hgB K₀), hy_big K₀]
    · push Not at hex_x
      have hb'null : ∀ x ∈ solidClosure A, 0 ≤ x →
          Tendsto (fun n ↦ OrderedDual.ofOrderedDual (b' n) x) atTop (𝓝 0) := by
        intro x hxA hx0
        rw [Metric.tendsto_nhds]
        intro η hη
        by_contra hnot_lim
        rw [Filter.not_eventually] at hnot_lim
        have hinf : ∀ N, ∃ n ≥ N, η ≤ OrderedDual.ofOrderedDual (b' n) x := fun N ↦ by
          obtain ⟨n, hnN, hdist⟩ := Filter.frequently_atTop.mp hnot_lim N
          have hpos : 0 ≤ OrderedDual.ofOrderedDual (b' n) x := hb'0 n x hx0
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos, not_lt] at hdist
          exact ⟨n, hnN, hdist⟩
        obtain ⟨N, hN⟩ := hex_x x hxA hx0 η hη
        obtain ⟨n, hnN, _⟩ := hinf N
        linarith [hN n hnN]
      let δ : ℝ := ε / (4 * (MB * MA + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      let C : ℕ → ℝ := fun k ↦ (Nat.ceil (δ⁻¹ * (2 : ℝ) ^ k) : ℝ) + 1
      have hCpos : ∀ k, 0 < C k := fun k ↦ by dsimp [C]; positivity
      have hCge : ∀ k, δ⁻¹ * (2 : ℝ) ^ k ≤ C k := fun k ↦ by
        dsimp [C]; linarith [Nat.le_ceil (δ⁻¹ * (2 : ℝ) ^ k)]
      have hpick : ∀ (k : ℕ) (s : Finset ℕ), ∃ N : ℕ, (∀ j ∈ s, j < N) ∧
          C k * (∑ j ∈ s, OrderedDual.ofOrderedDual (b' N) (aPos j)) < ε / 4 := fun k s ↦ by
        have hlim : Tendsto (fun N ↦ C k * (∑ j ∈ s, OrderedDual.ofOrderedDual (b' N) (aPos j)))
            atTop (𝓝 0) := by
          have hsum : Tendsto (fun N ↦ ∑ j ∈ s, OrderedDual.ofOrderedDual (b' N) (aPos j))
              atTop (𝓝 0) := by
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              simp_rw [Finset.sum_insert ha]
              simpa using (hb'null (aPos a) (haPos_mem a) (haPos_0 a)).add ihs
          simpa using hsum.const_mul (C k)
        obtain ⟨N₁, hN₁⟩ :=
          eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε / 4) (by positivity))
        let N₀ : ℕ := s.sup id + 1
        refine ⟨max N₁ N₀, fun j hj ↦ ?_, hN₁ (max N₁ N₀) (le_max_left _ _)⟩
        have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
        exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right N₁ N₀)
      let stepPair : ℕ → ℕ × Finset ℕ :=
        Nat.rec (0, ∅) fun k prev ↦
          (Classical.choose (hpick (k + 1) (insert prev.1 prev.2)), insert prev.1 prev.2)
      let idx : ℕ → ℕ := fun k ↦ (stepPair k).1
      have hpair_set : ∀ k, (stepPair k).2 = Finset.image idx (Finset.range k) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk =>
          change insert (idx k) (stepPair k).2 = Finset.image idx (Finset.range (k + 1))
          rw [ihk, Finset.range_add_one, Finset.image_insert]
      have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
        have hspec := (Classical.choose_spec (hpick (k + 1) (insert (idx k) (stepPair k).2))).1
        exact hspec (idx k) (Finset.mem_insert_self _ _)
      have hidx_small : ∀ k,
          C k * (∑ j ∈ Finset.range k, OrderedDual.ofOrderedDual (b' (idx k)) (aPos (idx j))) <
            ε / 4 := by
        intro k; rcases k with _ | k
        · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
        · have hspec := (Classical.choose_spec (hpick (k + 1) (insert (idx k) (stepPair k).2))).2
          have heq_set : insert (idx k) (stepPair k).2 =
              Finset.image idx (Finset.range (k + 1)) := by
            rw [hpair_set k, Finset.range_add_one, Finset.image_insert]
          have hidx_succ : idx (k + 1) =
              Classical.choose (hpick (k + 1) (insert (idx k) (stepPair k).2)) := rfl
          rw [← hidx_succ] at hspec
          rw [heq_set, Finset.sum_image (fun a _ b _ hab ↦ hidx_strict.injective hab)] at hspec
          exact hspec
      let z : ℕ → E := fun k ↦ aPos (idx k)
      have hz0 : ∀ k, 0 ≤ z k := fun k ↦ haPos_0 (idx k)
      have hzMA : ∀ k, ‖z k‖ ≤ MA := fun k ↦ haPos_norm (idx k)
      obtain ⟨ht, hd_bounds, hd_disj, hd_lower, _⟩ :=
        exists_disjointify_seq hz0 hMA0 hzMA hδ hCpos hCge
      let t : ℕ → E := fun k ↦ ∑' j : ℕ, ((1 / 2 : ℝ) ^ (k + 1 + j)) • z (k + 1 + j)
      let d : ℕ → E := fun k ↦ (z k - C k • (∑ j ∈ Finset.range k, z j) - δ • t k)⁺
      have hdA : ∀ k, d k ∈ solidClosure A := fun k ↦ by
        refine ⟨a₀ (pre (idx k)), ha₀A (pre (idx k)), ?_⟩
        rw [abs_of_nonneg (hd_bounds k).1]
        exact (hd_bounds k).2
      have hd_big : ∀ k, ε / 2 < OrderedDual.ofOrderedDual (b' (idx k)) (d k) := fun k ↦ by
        have hmono : OrderedDual.ofOrderedDual (b' (idx k))
            (z k - C k • (∑ j ∈ Finset.range k, z j) - δ • t k) ≤
            OrderedDual.ofOrderedDual (b' (idx k)) (d k) := by
          have h := OrderedDual.nonneg_iff.mp (hb'0 (idx k)) _ (sub_nonneg.mpr (hd_lower k))
          rw [map_sub] at h; linarith
        have hval : OrderedDual.ofOrderedDual (b' (idx k))
            (z k - C k • (∑ j ∈ Finset.range k, z j) - δ • t k) =
            OrderedDual.ofOrderedDual (b' (idx k)) (z k) -
              C k * (∑ j ∈ Finset.range k, OrderedDual.ofOrderedDual (b' (idx k)) (z j)) -
              δ * OrderedDual.ofOrderedDual (b' (idx k)) (t k) := by
          rw [map_sub, map_sub, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul]
        have hbnorm : ‖b' (idx k)‖ ≤ MB := by
          obtain ⟨g, hgB, hbg⟩ := hb'B (idx k)
          exact (HasSolidNorm.solid hbg).trans (hBM_norm g hgB)
        have htail_le : δ * OrderedDual.ofOrderedDual (b' (idx k)) (t k) < ε / 4 := by
          have h1 : OrderedDual.ofOrderedDual (b' (idx k)) (t k) ≤ MB * MA :=
            (Real.le_norm_self _).trans
              (((OrderedDual.ofOrderedDual (b' (idx k))).le_opNorm _).trans
                (mul_le_mul hbnorm (ht k).2 (norm_nonneg _) (by positivity)))
          have h2 : δ * (MB * MA) < ε / 4 := by
            dsimp [δ]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (MB * MA + 1))]
            nlinarith [norm_nonneg (0 : E)]
          nlinarith
        linarith [haPos_big (idx k), hidx_small k]
      have hy_ex : ∀ k, ∃ g ∈ B, ∃ y : E, |y| ≤ d k ∧
          ε / 2 < |OrderedDual.ofOrderedDual g y| := fun k ↦ by
        obtain ⟨g, hgB, hbg⟩ := hb'B (idx k)
        rw [abs_of_nonneg (hb'0 (idx k))] at hbg
        obtain ⟨y, hy_le, hy_big⟩ := OrderedDual.exists_lt_abs_of_le_abs
          hbg (hd_bounds k).1 (hd_big k)
        exact ⟨g, hgB, y, hy_le, hy_big⟩
      choose g hgB y hy_le hy_big using hy_ex
      have hyA : ∀ k, y k ∈ solidClosure A := fun k ↦ by
        obtain ⟨a_src, ha_src, hda⟩ := hdA k
        have hd_le_src : d k ≤ |a_src| := by rwa [abs_of_nonneg (hd_bounds k).1] at hda
        exact ⟨a_src, ha_src, (hy_le k).trans hd_le_src⟩
      have hy_disj : ∀ j k, j ≠ k → VectorLattice.Disjoint (y j) (y k) := fun j k hjk ↦
        VectorLattice.disjoint_of_abs_le_left
          ((hy_le j).trans (abs_of_nonneg (hd_bounds j).1).symm.le)
          (VectorLattice.disjoint_of_abs_le_right
            ((hy_le k).trans (abs_of_nonneg (hd_bounds k).1).symm.le) (hd_disj j k hjk))
      obtain ⟨K₀, hK₀⟩ := hA_to_B y hyA hy_disj (ε / 2) (half_pos hε)
      linarith [hK₀ K₀ le_rfl (g K₀) (hgB K₀), hy_big K₀]
  refine ⟨hA_to_B_solid, fun hB_to_A ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨a, haA, ha_disj, ε, hε, hfreq⟩ := hnot
  have hseq : ∀ N : ℕ, ∃ k > N, ∃ g ∈ B, ε ≤ |OrderedDual.ofOrderedDual g (a k)| := fun N ↦ by
    obtain ⟨k, hk, g, hgB, hkg⟩ := hfreq (N + 1)
    exact ⟨k, by omega, g, hgB, hkg⟩
  choose nxt hnxt_gt g₀ hg₀B hg₀_big using hseq
  let pre : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev
  let φ : ℕ → ℕ := fun n ↦ nxt (pre n)
  have hpre_succ : ∀ n, pre (n + 1) = φ n := fun _ ↦ rfl
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [φ]
    rw [hpre_succ]
    exact hnxt_gt (φ n)
  let a' : ℕ → E := fun n ↦ |a (φ n)|
  have ha'0 : ∀ n, 0 ≤ a' n := fun n ↦ abs_nonneg _
  have ha'_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (a' m) (a' n) := fun m n hmn ↦
    VectorLattice.disjoint_abs_left.mpr (VectorLattice.disjoint_abs_right.mpr
      (ha_disj (φ m) (φ n) (hφ_strict.injective.ne hmn)))
  let g : ℕ → OrderedDual E := fun n ↦ g₀ (pre n)
  have hgB : ∀ n, g n ∈ B := fun n ↦ hg₀B (pre n)
  let f : ℕ → OrderedDual E := fun n ↦ OrderedDual.truncProj (a' n) (ha'0 n) |g n| (abs_nonneg _)
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ OrderedDual.truncProj_nonneg _ _ _ _
  have hfB : ∀ n, f n ∈ solidClosure B := fun n ↦ by
    refine ⟨g n, hgB n, ?_⟩
    rw [abs_of_nonneg (hf0 n)]
    exact OrderedDual.truncProj_le _ _ _ _
  have hf_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n) := fun m n hmn ↦
    OrderedDual.disjoint_truncProj_of_disjoint (ha'0 m) (ha'0 n) (ha'_disj m n hmn)
      |g m| |g n| (abs_nonneg _) (abs_nonneg _)
  have hf_big : ∀ n, ε ≤ OrderedDual.ofOrderedDual (f n) (a' n) := fun n ↦ by
    dsimp [f]
    rw [OrderedDual.truncProj_self]
    exact (hg₀_big (pre n)).trans (OrderedDual.abs_apply_le_abs_apply (g n) (a (φ n)))
  choose a_src ha_src ha_src_le using fun n ↦ haA (φ n)
  let hp : ℕ → OrderedDual E := fun n ↦
    OrderedDual.truncProj (a_src n)⁺ (posPart_nonneg _) (f n) (hf0 n)
  let hn : ℕ → OrderedDual E := fun n ↦
    OrderedDual.truncProj (a_src n)⁻ (negPart_nonneg _) (f n) (hf0 n)
  have hp0 : ∀ n, 0 ≤ hp n := fun n ↦ OrderedDual.truncProj_nonneg _ _ _ _
  have hn0 : ∀ n, 0 ≤ hn n := fun n ↦ OrderedDual.truncProj_nonneg _ _ _ _
  have hp_le_f : ∀ n, hp n ≤ f n := fun n ↦ OrderedDual.truncProj_le _ _ _ _
  have hn_le_f : ∀ n, hn n ≤ f n := fun n ↦ OrderedDual.truncProj_le _ _ _ _
  have hpB : ∀ n, hp n ∈ solidClosure B := fun n ↦
    isSolid_solidClosure B (hfB n) <| by
      rw [abs_of_nonneg (hp0 n), abs_of_nonneg (hf0 n)]; exact hp_le_f n
  have hnB : ∀ n, hn n ∈ solidClosure B := fun n ↦
    isSolid_solidClosure B (hfB n) <| by
      rw [abs_of_nonneg (hn0 n), abs_of_nonneg (hf0 n)]; exact hn_le_f n
  have hp_disj : ∀ j k, j ≠ k → VectorLattice.Disjoint (hp j) (hp k) := fun j k hjk ↦
    VectorLattice.disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (hp0 j), abs_of_nonneg (hf0 j)]; exact hp_le_f j)
      (VectorLattice.disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (hp0 k), abs_of_nonneg (hf0 k)]; exact hp_le_f k)
        (hf_disj j k hjk))
  have hn_disj : ∀ j k, j ≠ k → VectorLattice.Disjoint (hn j) (hn k) := fun j k hjk ↦
    VectorLattice.disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (hn0 j), abs_of_nonneg (hf0 j)]; exact hn_le_f j)
      (VectorLattice.disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (hn0 k), abs_of_nonneg (hf0 k)]; exact hn_le_f k)
        (hf_disj j k hjk))
  have hinf_nsmul : ∀ {x y : E}, 0 ≤ x → 0 ≤ y → x ⊓ y = 0 → ∀ k : ℕ, x ⊓ k • y = 0 := by
    intro x y hx hy hxy k
    induction k with
    | zero => simp [inf_eq_right.mpr hx]
    | succ k ih =>
      refine le_antisymm ?_ (le_inf hx (nsmul_nonneg hy (k + 1)))
      rw [succ_nsmul]
      have h1 : x ⊓ (k • y + y) ≤ x ⊓ k • y + x ⊓ y := by
        have h' := TauCeti.add_inf_le_inf_add_inf_of_nonneg (nsmul_nonneg hy k) hy hx
        rwa [inf_comm (k • y + y) x, inf_comm (k • y) x, inf_comm y x] at h'
      calc x ⊓ (k • y + y) ≤ x ⊓ k • y + x ⊓ y := h1
        _ = 0 := by rw [ih, hxy, add_zero]
  have hp_eval_neg : ∀ n, OrderedDual.ofOrderedDual (hp n) (a_src n)⁻ = 0 := fun n ↦ by
    dsimp [hp]
    rw [OrderedDual.truncProj_apply_of_nonneg _ _ _ _ (negPart_nonneg _)]
    refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
    · rintro _ ⟨k, rfl⟩
      have h0 : (a_src n)⁻ ⊓ k • (a_src n)⁺ = 0 := by
        have hdisj_pn := posPart_inf_negPart_eq_zero (a_src n)
        rw [inf_comm] at hdisj_pn
        exact hinf_nsmul (negPart_nonneg _) (posPart_nonneg _) hdisj_pn k
      change OrderedDual.ofOrderedDual (f n) ((a_src n)⁻ ⊓ k • (a_src n)⁺) ≤ 0
      rw [h0, map_zero]
    · have hle : OrderedDual.ofOrderedDual (f n) ((a_src n)⁻ ⊓ 0 • (a_src n)⁺) ≤
          sSup (range fun k : ℕ ↦ OrderedDual.ofOrderedDual (f n) ((a_src n)⁻ ⊓ k • (a_src n)⁺)) :=
        le_csSup ⟨OrderedDual.ofOrderedDual (f n) (a_src n)⁻, by
          rintro _ ⟨k, rfl⟩
          have h := OrderedDual.nonneg_iff.mp (hf0 n) _
            (sub_nonneg.mpr (inf_le_left : (a_src n)⁻ ⊓ k • (a_src n)⁺ ≤ (a_src n)⁻))
          rw [map_sub] at h; linarith⟩ ⟨0, rfl⟩
      simpa [inf_eq_right.mpr (negPart_nonneg _)] using hle
  have hn_eval_pos : ∀ n, OrderedDual.ofOrderedDual (hn n) (a_src n)⁺ = 0 := fun n ↦ by
    dsimp [hn]
    rw [OrderedDual.truncProj_apply_of_nonneg _ _ _ _ (posPart_nonneg _)]
    refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
    · rintro _ ⟨k, rfl⟩
      have h0 : (a_src n)⁺ ⊓ k • (a_src n)⁻ = 0 :=
        hinf_nsmul (posPart_nonneg _) (negPart_nonneg _) (posPart_inf_negPart_eq_zero (a_src n)) k
      change OrderedDual.ofOrderedDual (f n) ((a_src n)⁺ ⊓ k • (a_src n)⁻) ≤ 0
      rw [h0, map_zero]
    · have hle : OrderedDual.ofOrderedDual (f n) ((a_src n)⁺ ⊓ 0 • (a_src n)⁻) ≤
          sSup (range fun k : ℕ ↦ OrderedDual.ofOrderedDual (f n) ((a_src n)⁺ ⊓ k • (a_src n)⁻)) :=
        le_csSup ⟨OrderedDual.ofOrderedDual (f n) (a_src n)⁺, by
          rintro _ ⟨k, rfl⟩
          have h := OrderedDual.nonneg_iff.mp (hf0 n) _
            (sub_nonneg.mpr (inf_le_left : (a_src n)⁺ ⊓ k • (a_src n)⁻ ≤ (a_src n)⁺))
          rw [map_sub] at h; linarith⟩ ⟨0, rfl⟩
      simpa [inf_eq_right.mpr (posPart_nonneg _)] using hle
  have hsum_eval : ∀ n, ε ≤ |OrderedDual.ofOrderedDual (hp n) (a_src n)| +
      |OrderedDual.ofOrderedDual (hn n) (a_src n)| := fun n ↦ by
    have hp_val : OrderedDual.ofOrderedDual (hp n) (a_src n) =
        OrderedDual.ofOrderedDual (f n) (a_src n)⁺ := by
      have hdec : a_src n = (a_src n)⁺ - (a_src n)⁻ := (posPart_sub_negPart (a_src n)).symm
      calc OrderedDual.ofOrderedDual (hp n) (a_src n)
          = OrderedDual.ofOrderedDual (hp n) ((a_src n)⁺ - (a_src n)⁻) := congrArg _ hdec
        _ = OrderedDual.ofOrderedDual (hp n) (a_src n)⁺ -
              OrderedDual.ofOrderedDual (hp n) (a_src n)⁻ := map_sub _ _ _
        _ = OrderedDual.ofOrderedDual (f n) (a_src n)⁺ := by
            rw [hp_eval_neg n, sub_zero]
            exact OrderedDual.truncProj_self _ _ _ _
    have hn_val : OrderedDual.ofOrderedDual (hn n) (a_src n) =
        -OrderedDual.ofOrderedDual (f n) (a_src n)⁻ := by
      have hdec : a_src n = (a_src n)⁺ - (a_src n)⁻ := (posPart_sub_negPart (a_src n)).symm
      calc OrderedDual.ofOrderedDual (hn n) (a_src n)
          = OrderedDual.ofOrderedDual (hn n) ((a_src n)⁺ - (a_src n)⁻) := congrArg _ hdec
        _ = OrderedDual.ofOrderedDual (hn n) (a_src n)⁺ -
              OrderedDual.ofOrderedDual (hn n) (a_src n)⁻ := map_sub _ _ _
        _ = -OrderedDual.ofOrderedDual (f n) (a_src n)⁻ := by
            rw [hn_eval_pos n, zero_sub, OrderedDual.truncProj_self]
    have hle_abs : OrderedDual.ofOrderedDual (f n) (a' n) ≤
        OrderedDual.ofOrderedDual (f n) |a_src n| := by
      have ha'_le : a' n ≤ |a_src n| := by simpa [a', abs_abs] using ha_src_le n
      have h := OrderedDual.nonneg_iff.mp (hf0 n) _ (sub_nonneg.mpr ha'_le)
      rw [map_sub] at h; linarith
    have hf_abs : OrderedDual.ofOrderedDual (f n) |a_src n| =
        OrderedDual.ofOrderedDual (f n) (a_src n)⁺ +
          OrderedDual.ofOrderedDual (f n) (a_src n)⁻ := by
      rw [← posPart_add_negPart (a_src n), map_add]
    have hp_nonneg : 0 ≤ OrderedDual.ofOrderedDual (f n) (a_src n)⁺ :=
      hf0 n _ (posPart_nonneg _)
    have hn_nonneg : 0 ≤ OrderedDual.ofOrderedDual (f n) (a_src n)⁻ :=
      hf0 n _ (negPart_nonneg _)
    rw [hp_val, hn_val, abs_neg, abs_of_nonneg hp_nonneg, abs_of_nonneg hn_nonneg]
    linarith [hf_big n]
  obtain ⟨N₁, hN₁⟩ := hB_to_A hp hpB hp_disj (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hB_to_A hn hnB hn_disj (ε / 2) (half_pos hε)
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left _ _) (a_src N) (ha_src N)
  have h2 := hN₂ N (le_max_right _ _) (a_src N) (ha_src N)
  linarith [hsum_eval N]

/-- **Burkinshaw–Dodds Duality (`StrongDual ℝ E` version)**: for a real Banach lattice `E` and
nonempty bounded subsets `A ⊆ E` and `B ⊆ StrongDual ℝ E`, every disjoint sequence in
`solidClosure A` is uniformly null on `B` if and only if every disjoint sequence in
`solidClosure (OrderedDual.toOrderedDual '' B)` is uniformly null on `A`. -/
theorem burkinshaw_dodds_strongDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    {A : Set E} {B : Set (StrongDual ℝ E)}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) :
    (∀ a : ℕ → E, (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b ∈ B, |b (a n)| < ε) ↔
    (∀ b : ℕ → OrderedDual E,
      (∀ n, b n ∈ LatticeOrderedAddCommGroup.solidClosure (OrderedDual.toOrderedDual '' B)) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (b m) (b n)) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ a ∈ A, |OrderedDual.ofOrderedDual (b n) a| < ε) := by
  have hB'ne : (OrderedDual.toOrderedDual '' B).Nonempty := hBne.image _
  have hB'bdd : Bornology.IsBounded (OrderedDual.toOrderedDual '' B) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hBbdd
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨b, hbB, rfl⟩
    rw [OrderedDual.norm_toOrderedDual]
    exact hM b hbB
  have hbd := burkinshaw_dodds hAne hAbdd hB'ne hB'bdd
  refine ⟨fun h ↦ hbd.mp ?_, fun h ↦ ?_⟩
  · intro a ha hdisj ε hε
    obtain ⟨N, hN⟩ := h a ha hdisj ε hε
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    obtain ⟨b, hbB, rfl⟩ := hx
    exact hN n hn b hbB
  · intro a ha hdisj ε hε
    obtain ⟨N, hN⟩ := hbd.mpr h a ha hdisj ε hε
    exact ⟨N, fun n hn b hbB ↦ hN n hn (OrderedDual.toOrderedDual b) (mem_image_of_mem _ hbB)⟩

end BurkinshawDoddsDuality

end NormedSpace

/-! ### Section 3: Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

namespace NormedSpace
open _root_.NormedSpace

/-- Every bounded subset of `ℝ` (in particular `Metric.closedBall (0 : ℝ) 1`) is an `Lwc`-set. -/
private theorem isLwcSet_closedBall_real : IsLwcSet (Metric.closedBall (0 : ℝ) 1) := by
  have : HasOrderContinuousNorm ℝ := hasOrderContinuousNorm_of_forall_monotone_bddAbove
    fun x hx_mono _ hx_bdd ↦ ⟨⨆ n, x n, tendsto_atTop_ciSup hx_mono hx_bdd⟩
  exact isLwcSet_of_isCompact_closure_of_hasOrderContinuousNorm
    (by rw [isClosed_closedBall.closure_eq]; exact isCompact_closedBall 0 1)

/-- Any order interval in `ℓ²(ℕ, ℝ)` is an `Lwc`-set. -/
private theorem isLwcSet_Icc_lp_two (a b : lp (fun _ : ℕ ↦ ℝ) 2) : IsLwcSet (Icc a b) :=
  have : HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.hasOrderContinuousNorm_of_ne_top (by norm_num)
  isLwcSet_Icc_of_hasOrderContinuousNorm a b

/-- The closed unit ball of `ℓ²(ℕ, ℝ)` is NOT an `Lwc`-set (witnessed by the standard unit vector
sequence `(_root_.lp.single 2 n 1)`). -/
private theorem not_isLwcSet_closedBall_lp_two :
    ¬ IsLwcSet (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  intro hLwc
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ _root_.lp.single 2 n 1
  have he_mem : ∀ n, e n ∈ LatticeOrderedAddCommGroup.solidClosure
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := fun n ↦ by
    refine ⟨e n, ?_, le_rfl⟩
    rw [mem_closedBall_zero_iff, _root_.lp.norm_single (by norm_num), norm_one]
  have he_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (e m) (e n) := fun m n hmn ↦ by
    rw [VectorLattice.disjoint_iff]
    ext k
    change min |e m k| |e n k| = 0
    simp only [e, _root_.lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> simp_all
  have hlim := hLwc e he_mem he_disj
  have hnorm1 : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    dsimp [e]; rw [_root_.lp.norm_single (by norm_num), norm_one]
  simp_rw [hnorm1] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

end NormedSpace

namespace ContinuousLinearMap
open _root_.ContinuousLinearMap

/-- The zero operator on `ℓ²(ℕ, ℝ)` is an `Lwc`-operator. -/
private theorem isLwcOp_zero_lp_two :
    IsLwcOp (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
  isLwcOp_zero

/-- The identity operator on `ℓ²(ℕ, ℝ)` is NOT an `Lwc`-operator (separating `Lwc`-operators from
weakly compact operators, since `ℓ²` is reflexive so `id` is weakly compact). -/
private theorem not_isLwcOp_id_lp_two :
    ¬ IsLwcOp (_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [isLwcOp_iff]
  simpa using NormedSpace.not_isLwcSet_closedBall_lp_two

end ContinuousLinearMap

namespace SequenceSpace
open _root_.SequenceSpace

/-- The constant-one sequence `cConstOne ℝ` does NOT lie in `orderContinuousPart (ConvergentSeq ℝ)`,
witnessed by the standard unit basis vectors `(cSingle ℝ n 1)`. -/
private theorem cConstOne_not_mem_orderContinuousPart :
    cConstOne ℝ ∉ NormedSpace.orderContinuousPart (ConvergentSeq ℝ) := by
  intro hmem
  let d : ℕ → ConvergentSeq ℝ := fun n ↦ cSingle ℝ n 1
  have hd_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n) := fun m n hmn ↦ by
    rw [VectorLattice.disjoint_iff]
    ext k
    change min |(d m).val k| |(d n).val k| = 0
    simp only [d, cSingle_apply]
    split_ifs with h1 h2 <;> simp_all
  have hd_le : ∀ n, |d n| ≤ |cConstOne ℝ| := fun n k ↦ by
    change |(d n).val k| ≤ |(cConstOne ℝ).val k|
    simp only [d, cSingle_apply, cConstOne_apply, abs_one]
    split_ifs <;> norm_num
  have hlim := hmem d hd_disj hd_le
  have hnorm1 : ∀ n, ‖d n‖ = 1 := fun n ↦ by
    change ‖(cSingle ℝ n (1 : ℝ) : ConvergentSeq ℝ)‖ = 1
    rw [norm_cSingle, norm_one]
  simp_rw [hnorm1] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

end SequenceSpace

end ConcreteWitnesses

end PaperLib

end
