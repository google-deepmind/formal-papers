module

public import PaperLib.Analysis.Normed.L1Predual.DoubleDualOrder

/-!
# Vector Lattice Calculus, Components, and $M$-Projections on `DualAMSpace`

Given a Dedekind-complete AM-space structure `A : DualAMSpace E` on `StrongDual ℝ E`, this file
develops the vector lattice calculus on `StrongDual ℝ E`, the Boolean algebra `A.Comp` of
components of the order unit `A.unit`, and the band ($M$-)projections `A.mProj`.

## References

- J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964).
- P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Lecture Notes in Mathematics **1547**, Springer, 1993.
- H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer, 1974.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Metric

namespace PaperLib.Analysis.Normed.L1Predual

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section VectorLatticeCalculus

variable (A : DualAMSpace E)

lemma DualAMSpace.le_add_right {u v : StrongDual ℝ E} (h : A.le u v) (w : StrongDual ℝ E) :
    A.le (u + w) (v + w) := by
  simpa only [add_comm] using A.le_add_left h w

lemma DualAMSpace.le_add {u₁ u₂ v₁ v₂ : StrongDual ℝ E}
    (h1 : A.le u₁ v₁) (h2 : A.le u₂ v₂) : A.le (u₁ + u₂) (v₁ + v₂) :=
  A.le_trans (A.le_add_right h1 u₂) (A.le_add_left h2 v₁)

lemma DualAMSpace.le_neg {u v : StrongDual ℝ E} (h : A.le u v) : A.le (-v) (-u) := by
  have h1 := A.le_add_left h (-(u + v))
  have heq1 : -(u + v) + u = -v := by module
  have heq2 : -(u + v) + v = -u := by module
  rwa [heq1, heq2] at h1

lemma DualAMSpace.le_iff_sub_nonneg {u v : StrongDual ℝ E} : A.le u v ↔ A.le 0 (v - u) := by
  constructor
  · intro h
    have := A.le_add_right h (-u)
    simpa only [add_neg_cancel, sub_eq_add_neg] using this
  · intro h
    have := A.le_add_right h u
    simpa only [zero_add, sub_add_cancel] using this

lemma DualAMSpace.le_sub_iff {u v w : StrongDual ℝ E} :
    A.le u (v - w) ↔ A.le (u + w) v := by
  constructor
  · intro h
    have := A.le_add_right h w
    simpa only [sub_add_cancel] using this
  · intro h
    have := A.le_add_right h (-w)
    simpa only [add_neg_cancel_right, sub_eq_add_neg] using this

lemma DualAMSpace.sub_le_iff {u v w : StrongDual ℝ E} :
    A.le (u - v) w ↔ A.le u (w + v) := by
  constructor
  · intro h
    have := A.le_add_right h v
    simpa only [sub_add_cancel] using this
  · intro h
    have := A.le_add_right h (-v)
    simpa only [add_neg_cancel_right, sub_eq_add_neg] using this

lemma DualAMSpace.zero_le_unit : A.le 0 A.unit := by
  have h1 : ‖A.unit‖ ≤ 1 := A.norm_unit.le
  have h2 := (A.norm_le_iff A.unit zero_le_one).mp h1
  have h3 := A.le_add_left h2.1 A.unit
  have h4 : A.unit + (-1 : ℝ) • A.unit = 0 := by module
  have h5 : A.unit + A.unit = (2 : ℝ) • A.unit := by module
  rw [h4, h5] at h3
  have h6 := A.le_smul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) h3
  simpa [smul_smul] using h6

lemma DualAMSpace.sup_comm (u v : StrongDual ℝ E) : A.sup u v = A.sup v u :=
  A.le_antisymm (A.sup_le (A.le_sup_right v u) (A.le_sup_left v u))
    (A.sup_le (A.le_sup_right u v) (A.le_sup_left u v))

lemma DualAMSpace.inf_comm (u v : StrongDual ℝ E) : A.inf u v = A.inf v u :=
  A.le_antisymm (A.le_inf (A.inf_le_right u v) (A.inf_le_left u v))
    (A.le_inf (A.inf_le_right v u) (A.inf_le_left v u))

lemma DualAMSpace.sup_assoc (u v w : StrongDual ℝ E) :
    A.sup (A.sup u v) w = A.sup u (A.sup v w) :=
  A.le_antisymm
    (A.sup_le (A.sup_le (A.le_sup_left _ _) (A.le_trans (A.le_sup_left _ _) (A.le_sup_right _ _)))
      (A.le_trans (A.le_sup_right _ _) (A.le_sup_right _ _)))
    (A.sup_le (A.le_trans (A.le_sup_left _ _) (A.le_sup_left _ _))
      (A.sup_le (A.le_trans (A.le_sup_right _ _) (A.le_sup_left _ _)) (A.le_sup_right _ _)))

lemma DualAMSpace.inf_assoc (u v w : StrongDual ℝ E) :
    A.inf (A.inf u v) w = A.inf u (A.inf v w) :=
  A.le_antisymm
    (A.le_inf (A.le_trans (A.inf_le_left _ _) (A.inf_le_left _ _))
      (A.le_inf (A.le_trans (A.inf_le_left _ _) (A.inf_le_right _ _)) (A.inf_le_right _ _)))
    (A.le_inf (A.le_inf (A.inf_le_left _ _) (A.le_trans (A.inf_le_right _ _) (A.inf_le_left _ _)))
      (A.le_trans (A.inf_le_right _ _) (A.inf_le_right _ _)))

lemma DualAMSpace.sup_eq_left {u v : StrongDual ℝ E} (h : A.le v u) : A.sup u v = u :=
  A.le_antisymm (A.sup_le (A.le_refl u) h) (A.le_sup_left u v)

lemma DualAMSpace.sup_eq_right {u v : StrongDual ℝ E} (h : A.le u v) : A.sup u v = v := by
  rw [A.sup_comm, A.sup_eq_left h]

lemma DualAMSpace.inf_eq_left {u v : StrongDual ℝ E} (h : A.le u v) : A.inf u v = u :=
  A.le_antisymm (A.inf_le_left u v) (A.le_inf (A.le_refl u) h)

lemma DualAMSpace.inf_eq_right {u v : StrongDual ℝ E} (h : A.le v u) : A.inf u v = v := by
  rw [A.inf_comm, A.inf_eq_left h]

lemma DualAMSpace.sup_self (u : StrongDual ℝ E) : A.sup u u = u :=
  A.sup_eq_left (A.le_refl u)

lemma DualAMSpace.inf_self (u : StrongDual ℝ E) : A.inf u u = u :=
  A.inf_eq_left (A.le_refl u)

lemma DualAMSpace.sup_mono {u₁ u₂ v₁ v₂ : StrongDual ℝ E}
    (h1 : A.le u₁ v₁) (h2 : A.le u₂ v₂) : A.le (A.sup u₁ u₂) (A.sup v₁ v₂) :=
  A.sup_le (A.le_trans h1 (A.le_sup_left _ _)) (A.le_trans h2 (A.le_sup_right _ _))

lemma DualAMSpace.inf_mono {u₁ u₂ v₁ v₂ : StrongDual ℝ E}
    (h1 : A.le u₁ v₁) (h2 : A.le u₂ v₂) : A.le (A.inf u₁ u₂) (A.inf v₁ v₂) :=
  A.le_inf (A.le_trans (A.inf_le_left _ _) h1) (A.le_trans (A.inf_le_right _ _) h2)

lemma DualAMSpace.neg_sup (u v : StrongDual ℝ E) : -A.sup u v = A.inf (-u) (-v) :=
  A.le_antisymm
    (A.le_inf (A.le_neg (A.le_sup_left u v)) (A.le_neg (A.le_sup_right u v)))
    (by
      have h := A.le_neg (A.sup_le
        (by simpa only [neg_neg] using A.le_neg (A.inf_le_left (-u) (-v)))
        (by simpa only [neg_neg] using A.le_neg (A.inf_le_right (-u) (-v))))
      simpa only [neg_neg] using h)

lemma DualAMSpace.neg_inf (u v : StrongDual ℝ E) : -A.inf u v = A.sup (-u) (-v) := by
  have h := congrArg Neg.neg (A.neg_sup (-u) (-v))
  simpa only [neg_neg] using h.symm

lemma DualAMSpace.sup_add (u v w : StrongDual ℝ E) : A.sup (u + w) (v + w) = A.sup u v + w := by
  refine A.le_antisymm
    (A.sup_le (A.le_add_right (A.le_sup_left u v) w) (A.le_add_right (A.le_sup_right u v) w)) ?_
  have h1 : A.le u (A.sup (u + w) (v + w) - w) :=
    (A.le_sub_iff).mpr (A.le_sup_left (u + w) (v + w))
  have h2 : A.le v (A.sup (u + w) (v + w) - w) :=
    (A.le_sub_iff).mpr (A.le_sup_right (u + w) (v + w))
  exact (A.le_sub_iff).mp (A.sup_le h1 h2)

lemma DualAMSpace.add_sup (w u v : StrongDual ℝ E) : A.sup (w + u) (w + v) = w + A.sup u v := by
  simpa only [add_comm w] using A.sup_add u v w

lemma DualAMSpace.inf_add (u v w : StrongDual ℝ E) : A.inf (u + w) (v + w) = A.inf u v + w := by
  have h := congrArg Neg.neg (A.sup_add (-u) (-v) (-w))
  simpa only [A.neg_sup, neg_add, neg_neg] using h

lemma DualAMSpace.add_inf (w u v : StrongDual ℝ E) : A.inf (w + u) (w + v) = w + A.inf u v := by
  simpa only [add_comm w] using A.inf_add u v w

lemma DualAMSpace.sup_smul {c : ℝ} (hc : 0 ≤ c) (u v : StrongDual ℝ E) :
    A.sup (c • u) (c • v) = c • A.sup u v := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [A.sup_self]
  · refine A.le_antisymm
      (A.sup_le (A.le_smul hc (A.le_sup_left u v)) (A.le_smul hc (A.le_sup_right u v))) ?_
    have h1 : A.le u (c⁻¹ • A.sup (c • u) (c • v)) := by
      simpa only [inv_smul_smul₀ hcpos.ne'] using
        A.le_smul (inv_nonneg.mpr hc) (A.le_sup_left (c • u) (c • v))
    have h2 : A.le v (c⁻¹ • A.sup (c • u) (c • v)) := by
      simpa only [inv_smul_smul₀ hcpos.ne'] using
        A.le_smul (inv_nonneg.mpr hc) (A.le_sup_right (c • u) (c • v))
    have h3 := A.le_smul hc (A.sup_le h1 h2)
    simpa only [smul_inv_smul₀ hcpos.ne'] using h3

lemma DualAMSpace.inf_smul {c : ℝ} (hc : 0 ≤ c) (u v : StrongDual ℝ E) :
    A.inf (c • u) (c • v) = c • A.inf u v := by
  have h := congrArg Neg.neg (A.sup_smul hc (-u) (-v))
  rw [← smul_neg, A.neg_sup, A.neg_sup] at h
  simpa only [smul_neg, neg_neg] using h

lemma DualAMSpace.sup_add_inf (u v : StrongDual ℝ E) : A.sup u v + A.inf u v = u + v := by
  have h1 : A.inf (u + v - u) (u + v - v) = u + v - A.sup u v := by
    have hsub : u + v - A.sup u v = (u + v) + (-A.sup u v) := sub_eq_add_neg _ _
    rw [hsub, A.neg_sup, ← A.add_inf]
    simp only [sub_eq_add_neg]
  have h2 : u + v - u = v := by module
  have h3 : u + v - v = u := by module
  rw [h2, h3, A.inf_comm] at h1
  calc A.sup u v + A.inf u v
    _ = A.sup u v + (u + v - A.sup u v) := by rw [h1]
    _ = u + v := by module

lemma DualAMSpace.inf_add_le {u v w : StrongDual ℝ E}
    (hu : A.le 0 u) (hv : A.le 0 v) (hw : A.le 0 w) :
    A.le (A.inf (u + v) w) (A.inf u w + A.inf v w) := by
  have h1 : A.inf u w + A.inf v w =
      A.inf (A.inf (u + v) (u + w)) (A.inf (w + v) (w + w)) := by
    rw [← A.inf_add u w (A.inf v w), ← A.add_inf u v w, ← A.add_inf w v w]
  rw [h1]
  refine A.le_inf (A.le_inf (A.inf_le_left _ _) ?_) (A.le_inf ?_ ?_)
  · exact A.le_trans (A.inf_le_right _ _) (by simpa only [zero_add] using A.le_add_right hu w)
  · exact A.le_trans (A.inf_le_right _ _) (by simpa only [add_zero] using A.le_add_left hv w)
  · exact A.le_trans (A.inf_le_right _ _) (by simpa only [add_zero] using A.le_add_left hw w)

lemma DualAMSpace.inf_pos_neg_zero (w : StrongDual ℝ E) :
    A.inf (A.sup 0 w) (A.sup 0 (-w)) = 0 := by
  have hsum : A.sup 0 w + A.sup 0 (-w) = A.sup (A.sup 0 w) (A.sup 0 (-w)) := by
    rw [← A.sup_add 0 w (A.sup 0 (-w)), zero_add, ← A.add_sup w 0 (-w), add_zero, add_neg_cancel,
      A.sup_comm w 0, A.sup_comm]
  have h2 := A.sup_add_inf (A.sup 0 w) (A.sup 0 (-w))
  rw [hsum] at h2
  exact add_left_cancel (by simpa only [add_zero] using h2)

lemma DualAMSpace.inf_sup_distrib (a b c : StrongDual ℝ E) :
    A.inf a (A.sup b c) = A.sup (A.inf a b) (A.inf a c) := by
  set x := A.inf a (A.sup b c)
  set d := A.sup (A.inf a b) (A.inf a c)
  refine A.le_antisymm ?_
    (A.sup_le (A.inf_mono (A.le_refl a) (A.le_sup_left b c))
      (A.inf_mono (A.le_refl a) (A.le_sup_right b c)))
  have hxd : x - d = A.inf (x - A.inf a b) (x - A.inf a c) := by
    rw [sub_eq_add_neg, A.neg_sup, ← A.add_inf]
    simp only [sub_eq_add_neg]
  have hxb : A.le (x - A.inf a b) (A.sup 0 (c - b)) := by
    have heq : x - A.inf a b = A.sup (x - a) (x - b) := by
      rw [sub_eq_add_neg, A.neg_inf, ← A.add_sup]
      simp only [sub_eq_add_neg]
    rw [heq]
    refine A.sup_le ?_ ?_
    · exact A.le_trans (A.sub_le_iff.mpr (by simpa only [zero_add] using A.inf_le_left a _))
        (A.le_sup_left 0 (c - b))
    · have h1 : A.le (x - b) (A.sup b c - b) :=
        A.le_add_right (A.inf_le_right a (A.sup b c)) (-b)
      have h2 : A.sup b c - b = A.sup 0 (c - b) := by
        rw [sub_eq_add_neg, ← A.sup_add b c (-b), add_neg_cancel, ← sub_eq_add_neg]
      rwa [h2] at h1
  have hxc : A.le (x - A.inf a c) (A.sup 0 (-(c - b))) := by
    have heq : x - A.inf a c = A.sup (x - a) (x - c) := by
      rw [sub_eq_add_neg, A.neg_inf, ← A.add_sup]
      simp only [sub_eq_add_neg]
    rw [heq]
    refine A.sup_le ?_ ?_
    · exact A.le_trans (A.sub_le_iff.mpr (by simpa only [zero_add] using A.inf_le_left a _))
        (A.le_sup_left 0 (-(c - b)))
    · have h1 : A.le (x - c) (A.sup b c - c) :=
        A.le_add_right (A.inf_le_right a (A.sup b c)) (-c)
      have h2 : A.sup b c - c = A.sup 0 (-(c - b)) := by
        rw [sub_eq_add_neg, ← A.sup_add b c (-c), add_neg_cancel, A.sup_comm]
        congr 1; module
      rwa [h2] at h1
  have hle0 : A.le (x - d) 0 := by
    rw [hxd]
    exact A.le_trans (A.inf_mono hxb hxc)
      (by rw [A.inf_pos_neg_zero (c - b)]; exact A.le_refl 0)
  exact A.sub_le_iff.mp hle0 |> fun h ↦ by simpa only [zero_add] using h

/-- Positive part `u⁺ = sup u 0` in the dual AM-space `(StrongDual ℝ E, A)`. -/
@[expose] def DualAMSpace.posPart (u : StrongDual ℝ E) : StrongDual ℝ E := A.sup u 0

/-- Negative part `u⁻ = sup (-u) 0` in the dual AM-space `(StrongDual ℝ E, A)`. -/
@[expose] def DualAMSpace.negPart (u : StrongDual ℝ E) : StrongDual ℝ E := A.sup (-u) 0

/-- Lattice absolute value `|u| = sup u (-u)` in the dual AM-space `(StrongDual ℝ E, A)`. -/
@[expose] def DualAMSpace.abs (u : StrongDual ℝ E) : StrongDual ℝ E := A.sup u (-u)

lemma DualAMSpace.posPart_nonneg (u : StrongDual ℝ E) : A.le 0 (A.posPart u) :=
  A.le_sup_right u 0

lemma DualAMSpace.negPart_nonneg (u : StrongDual ℝ E) : A.le 0 (A.negPart u) :=
  A.le_sup_right (-u) 0

lemma DualAMSpace.posPart_sub_negPart (u : StrongDual ℝ E) : A.posPart u - A.negPart u = u := by
  have h1 : A.negPart u = A.sup 0 u - u := by
    dsimp only [DualAMSpace.negPart]
    rw [sub_eq_add_neg, ← A.sup_add 0 u (-u), zero_add, add_neg_cancel, A.sup_comm]
  rw [h1, DualAMSpace.posPart, A.sup_comm u 0]
  module

lemma DualAMSpace.posPart_inf_negPart (u : StrongDual ℝ E) :
    A.inf (A.posPart u) (A.negPart u) = 0 := by
  dsimp only [DualAMSpace.posPart, DualAMSpace.negPart]
  rw [A.sup_comm u 0, A.sup_comm (-u) 0]
  exact A.inf_pos_neg_zero u

lemma DualAMSpace.abs_eq_posPart_add_negPart (u : StrongDual ℝ E) :
    A.abs u = A.posPart u + A.negPart u := by
  have h1 := A.sup_add_inf (A.posPart u) (A.negPart u)
  rw [A.posPart_inf_negPart, add_zero] at h1
  rw [← h1]
  have habs_nn : A.le 0 (A.abs u) := by
    have h2 : A.le (u + -u) (A.abs u + A.abs u) :=
      A.le_add (A.le_sup_left u (-u)) (A.le_sup_right u (-u))
    rw [add_neg_cancel] at h2
    have h3 : A.abs u + A.abs u = (2 : ℝ) • A.abs u := by module
    rw [h3] at h2
    simpa [smul_smul] using A.le_smul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) h2
  refine A.le_antisymm ?_ ?_
  · refine A.sup_le ?_ ?_
    · exact A.le_trans (A.le_sup_left u 0) (A.le_sup_left _ _)
    · exact A.le_trans (A.le_sup_left (-u) 0) (A.le_sup_right _ _)
  · exact A.sup_le (A.sup_le (A.le_sup_left u (-u)) habs_nn)
      (A.sup_le (A.le_sup_right u (-u)) habs_nn)

lemma DualAMSpace.abs_nonneg (u : StrongDual ℝ E) : A.le 0 (A.abs u) := by
  rw [A.abs_eq_posPart_add_negPart]
  simpa only [zero_add] using A.le_add (A.posPart_nonneg u) (A.negPart_nonneg u)

lemma DualAMSpace.abs_of_nonneg {u : StrongDual ℝ E} (hu : A.le 0 u) : A.abs u = u := by
  refine A.sup_eq_left (A.le_trans ?_ hu)
  simpa only [neg_zero] using A.le_neg hu

lemma DualAMSpace.norm_le_iff_abs (u : StrongDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ A.le (A.abs u) (r • A.unit) := by
  rw [A.norm_le_iff u hr]
  constructor
  · rintro ⟨h1, h2⟩
    refine A.sup_le h2 ?_
    simpa only [neg_smul, neg_neg] using A.le_neg h1
  · intro h
    refine ⟨?_, A.le_trans (A.le_sup_left u (-u)) h⟩
    have hneg := A.le_neg (A.le_trans (A.le_sup_right u (-u)) h)
    simpa only [neg_neg, neg_smul] using hneg

lemma DualAMSpace.norm_le_iff_of_nonneg {u : StrongDual ℝ E} (hu : A.le 0 u) {r : ℝ} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ A.le u (r • A.unit) := by
  rw [A.norm_le_iff_abs u hr, A.abs_of_nonneg hu]

lemma DualAMSpace.norm_mono {u v : StrongDual ℝ E} (hu : A.le 0 u) (huv : A.le u v) :
    ‖u‖ ≤ ‖v‖ := by
  have hv : A.le 0 v := A.le_trans hu huv
  rw [A.norm_le_iff_of_nonneg hu (norm_nonneg v)]
  exact A.le_trans huv ((A.norm_le_iff_of_nonneg hv (norm_nonneg v)).mp le_rfl)

lemma DualAMSpace.norm_abs (u : StrongDual ℝ E) : ‖A.abs u‖ = ‖u‖ := by
  refine _root_.le_antisymm ?_ ?_
  · rw [A.norm_le_iff_of_nonneg (A.abs_nonneg u) (norm_nonneg u)]
    exact (A.norm_le_iff_abs u (norm_nonneg u)).mp le_rfl
  · rw [A.norm_le_iff_abs u (norm_nonneg (A.abs u))]
    exact (A.norm_le_iff_of_nonneg (A.abs_nonneg u) (norm_nonneg (A.abs u))).mp le_rfl

lemma DualAMSpace.norm_sup_of_nonneg {u v : StrongDual ℝ E} (hu : A.le 0 u) (hv : A.le 0 v) :
    ‖A.sup u v‖ = max ‖u‖ ‖v‖ := by
  have hsup0 : A.le 0 (A.sup u v) := A.le_trans hu (A.le_sup_left u v)
  refine _root_.le_antisymm ?_ (max_le (A.norm_mono hu (A.le_sup_left u v))
    (A.norm_mono hv (A.le_sup_right u v)))
  rw [A.norm_le_iff_of_nonneg hsup0 (le_max_of_le_left (norm_nonneg u))]
  refine A.sup_le ?_ ?_
  · exact (A.norm_le_iff_of_nonneg hu (le_max_of_le_left (norm_nonneg u))).mp (le_max_left _ _)
  · exact (A.norm_le_iff_of_nonneg hv (le_max_of_le_left (norm_nonneg u))).mp (le_max_right _ _)

lemma DualAMSpace.norm_add_of_disjoint {u v : StrongDual ℝ E}
    (hu : A.le 0 u) (hv : A.le 0 v) (hdisj : A.inf u v = 0) :
    ‖u + v‖ = max ‖u‖ ‖v‖ := by
  have heq : u + v = A.sup u v := by
    have h := A.sup_add_inf u v
    rw [hdisj, add_zero] at h
    exact h.symm
  rw [heq, A.norm_sup_of_nonneg hu hv]

lemma DualAMSpace.abs_sub_of_disjoint {u v : StrongDual ℝ E}
    (_hu : A.le 0 u) (_hv : A.le 0 v) (hdisj : A.inf u v = 0) :
    A.abs (u - v) = u + v := by
  have hpos : A.posPart (u - v) = u := by
    dsimp only [DualAMSpace.posPart]
    have h1 : A.sup (u - v) 0 = A.sup u v - v := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← A.sup_add u v (-v), add_neg_cancel]
    have h2 : A.sup u v = u + v := by
      have := A.sup_add_inf u v; rw [hdisj, add_zero] at this; exact this
    rw [h1, h2]; module
  have hneg : A.negPart (u - v) = v := by
    have h1 := A.posPart_sub_negPart (u - v)
    rw [hpos] at h1
    have h2 : A.negPart (u - v) = u - (u - v) := by
      calc A.negPart (u - v)
        _ = u - (u - A.negPart (u - v)) := by module
        _ = u - (u - v) := by rw [h1]
    rw [h2]; module
  rw [A.abs_eq_posPart_add_negPart, hpos, hneg]

lemma DualAMSpace.norm_sub_of_disjoint {u v : StrongDual ℝ E}
    (hu : A.le 0 u) (hv : A.le 0 v) (hdisj : A.inf u v = 0) :
    ‖u - v‖ = max ‖u‖ ‖v‖ := by
  rw [← A.norm_abs, A.abs_sub_of_disjoint hu hv hdisj, A.norm_add_of_disjoint hu hv hdisj]

lemma DualAMSpace.inf_nsmul_eq_zero {u v : StrongDual ℝ E}
    (hu : A.le 0 u) (hv : A.le 0 v) (hdisj : A.inf u v = 0) (n : ℕ) :
    A.inf u ((n : ℝ) • v) = 0 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_smul]
    exact A.inf_eq_right hu
  | succ n ih =>
    have hstep : ((n + 1 : ℕ) : ℝ) • v = (n : ℝ) • v + v := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hnv : A.le 0 ((n : ℝ) • v) := by
      simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) hv
    rw [hstep, A.inf_comm]
    refine A.le_antisymm ?_ (A.le_inf (by simpa only [add_zero] using A.le_add hnv hv) hu)
    have hle := A.inf_add_le hnv hv hu
    rw [A.inf_comm ((n : ℝ) • v) u, ih, A.inf_comm v u, hdisj, add_zero] at hle
    exact hle

lemma DualAMSpace.inf_smul_eq_zero {u v : StrongDual ℝ E}
    (hu : A.le 0 u) (hv : A.le 0 v) (hdisj : A.inf u v = 0) {c : ℝ} (hc : 0 ≤ c) :
    A.inf u (c • v) = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine A.le_antisymm ?_ (A.le_inf hu (by simpa only [smul_zero] using A.le_smul hc hv))
  have h1 : A.le (c • v) ((n : ℝ) • v) := by
    rw [A.le_iff_sub_nonneg, ← sub_smul]
    simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hn) hv
  exact A.le_trans (A.inf_mono (A.le_refl u) h1)
    (by rw [A.inf_nsmul_eq_zero hu hv hdisj n]; exact A.le_refl 0)

end VectorLatticeCalculus

section Components

variable (A : DualAMSpace E)

/-- A component (characteristic element) of the order unit `A.unit`: an element `p` with
`0 ≤ p ≤ A.unit` and `p ⊓ (A.unit - p) = 0`. -/
@[expose] def DualAMSpace.isComp (p : StrongDual ℝ E) : Prop :=
  A.le 0 p ∧ A.le p A.unit ∧ A.inf p (A.unit - p) = 0

/-- The Boolean algebra of components of `A.unit`. -/
abbrev DualAMSpace.Comp := { p : StrongDual ℝ E // A.isComp p }

lemma DualAMSpace.isComp_zero : A.isComp 0 :=
  ⟨A.le_refl 0, A.zero_le_unit, by rw [sub_zero]; exact A.inf_eq_left A.zero_le_unit⟩

lemma DualAMSpace.isComp_unit : A.isComp A.unit :=
  ⟨A.zero_le_unit, A.le_refl A.unit, by rw [sub_self]; exact A.inf_eq_right A.zero_le_unit⟩

lemma DualAMSpace.isComp_compl {p : StrongDual ℝ E} (hp : A.isComp p) :
    A.isComp (A.unit - p) := by
  refine ⟨A.le_iff_sub_nonneg.mp hp.2.1, ?_, ?_⟩
  · exact A.sub_le_iff.mpr (by simpa only [add_zero] using A.le_add_left hp.1 A.unit)
  · have hsub : A.unit - (A.unit - p) = p := by module
    rw [hsub, A.inf_comm]
    exact hp.2.2

lemma DualAMSpace.isComp_inf {p q : StrongDual ℝ E} (hp : A.isComp p) (hq : A.isComp q) :
    A.isComp (A.inf p q) := by
  refine ⟨A.le_inf hp.1 hq.1, A.le_trans (A.inf_le_left p q) hp.2.1, ?_⟩
  have hdeMorgan : A.unit - A.inf p q = A.sup (A.unit - p) (A.unit - q) := by
    rw [sub_eq_add_neg, A.neg_inf, ← A.add_sup]
    simp only [sub_eq_add_neg]
  rw [hdeMorgan, A.inf_sup_distrib]
  refine A.le_antisymm (A.sup_le ?_ ?_)
    (A.le_trans (A.le_inf (A.le_inf hp.1 hq.1) (A.le_iff_sub_nonneg.mp hp.2.1)) (A.le_sup_left _ _))
  · exact A.le_trans (A.inf_mono (A.inf_le_left p q) (A.le_refl _))
      (by rw [hp.2.2]; exact A.le_refl 0)
  · exact A.le_trans (A.inf_mono (A.inf_le_right p q) (A.le_refl _))
      (by rw [hq.2.2]; exact A.le_refl 0)

lemma DualAMSpace.isComp_sup {p q : StrongDual ℝ E} (hp : A.isComp p) (hq : A.isComp q) :
    A.isComp (A.sup p q) := by
  have heq : A.sup p q = A.unit - A.inf (A.unit - p) (A.unit - q) := by
    rw [sub_eq_add_neg, A.neg_inf, ← A.add_sup]
    have h1 : A.unit + -(A.unit - p) = p := by module
    have h2 : A.unit + -(A.unit - q) = q := by module
    rw [h1, h2]
  rw [heq]
  exact A.isComp_compl (A.isComp_inf (A.isComp_compl hp) (A.isComp_compl hq))

lemma DualAMSpace.isComp_sub {p q : StrongDual ℝ E} (hp : A.isComp p) (hq : A.isComp q)
    (hqp : A.le q p) : A.isComp (p - q) := by
  have heq : p - q = A.inf p (A.unit - q) := by
    have h1 : A.inf p (A.unit - q) + A.inf p q = p := by
      have hdisj : A.inf (A.inf p (A.unit - q)) (A.inf p q) = 0 := by
        refine A.le_antisymm ?_
          (A.le_inf (A.le_inf hp.1 (A.le_iff_sub_nonneg.mp hq.2.1)) (A.le_inf hp.1 hq.1))
        exact A.le_trans (A.inf_mono (A.inf_le_right _ _) (A.inf_le_right _ _))
          (by rw [A.inf_comm, hq.2.2]; exact A.le_refl 0)
      have hsum := A.sup_add_inf (A.inf p (A.unit - q)) (A.inf p q)
      rw [hdisj, add_zero] at hsum
      rw [← hsum, ← A.inf_sup_distrib]
      have hsup : A.sup (A.unit - q) q = A.unit := by
        have h := A.sup_add_inf (A.unit - q) q
        rw [A.inf_comm, hq.2.2, add_zero, sub_add_cancel] at h
        exact h
      rw [hsup]
      exact A.inf_eq_left hp.2.1
    rw [A.inf_eq_right hqp] at h1
    calc p - q
      _ = (A.inf p (A.unit - q) + q) - q := by rw [h1]
      _ = A.inf p (A.unit - q) := by module
  rw [heq]
  exact A.isComp_inf hp (A.isComp_compl hq)

/-- Zero element of the Boolean algebra of components `A.Comp`. -/
@[expose] def DualAMSpace.compZero : A.Comp := ⟨0, A.isComp_zero⟩

/-- Unit element `A.unit` of the Boolean algebra of components `A.Comp`. -/
@[expose] def DualAMSpace.compUnit : A.Comp := ⟨A.unit, A.isComp_unit⟩

/-- Boolean complement `A.unit - p` in `A.Comp`. -/
@[expose] def DualAMSpace.compCompl (p : A.Comp) : A.Comp :=
  ⟨A.unit - p.val, A.isComp_compl p.property⟩

/-- Boolean meet `inf p q` in `A.Comp`. -/
@[expose] def DualAMSpace.compInf (p q : A.Comp) : A.Comp :=
  ⟨A.inf p.val q.val, A.isComp_inf p.property q.property⟩

/-- Boolean join `sup p q` in `A.Comp`. -/
@[expose] def DualAMSpace.compSup (p q : A.Comp) : A.Comp :=
  ⟨A.sup p.val q.val, A.isComp_sup p.property q.property⟩

@[simp]
lemma DualAMSpace.compZero_val : (A.compZero).val = 0 := rfl

@[simp]
lemma DualAMSpace.compUnit_val : (A.compUnit).val = A.unit := rfl

lemma DualAMSpace.comp_norm_le_one (p : A.Comp) : ‖p.val‖ ≤ 1 := by
  rw [A.norm_le_iff_of_nonneg p.property.1 zero_le_one, one_smul]
  exact p.property.2.1

lemma DualAMSpace.comp_norm_eq_one {p : A.Comp} (hp : p.val ≠ 0) : ‖p.val‖ = 1 := by
  refine _root_.le_antisymm (A.comp_norm_le_one p) ?_
  by_contra hlt
  push Not at hlt
  set r := ‖p.val‖
  have hr_nn : 0 ≤ r := norm_nonneg p.val
  have h1mr : 0 < 1 - r := sub_pos.mpr hlt
  have hp_le_re : A.le p.val (r • A.unit) := (A.norm_le_iff_of_nonneg p.property.1 hr_nn).mp le_rfl
  have h1mr_e : A.le ((1 - r) • A.unit) (A.unit - p.val) := by
    have h1 := A.le_add_left (A.le_neg hp_le_re) A.unit
    have heq1 : A.unit + -(r • A.unit) = (1 - r) • A.unit := by module
    have heq2 : A.unit + -p.val = A.unit - p.val := by module
    rwa [heq1, heq2] at h1
  have h1mr_p : A.le ((1 - r) • p.val) (A.unit - p.val) :=
    A.le_trans (A.le_smul h1mr.le p.property.2.1) h1mr_e
  have h1mr_p_le : A.le ((1 - r) • p.val) p.val := by
    rw [A.le_iff_sub_nonneg]
    have heq : p.val - (1 - r) • p.val = r • p.val := by module
    rw [heq]
    simpa only [smul_zero] using A.le_smul hr_nn p.property.1
  have hzero : (1 - r) • p.val = 0 := by
    refine A.le_antisymm ?_ (by simpa only [smul_zero] using A.le_smul h1mr.le p.property.1)
    have := A.le_inf h1mr_p_le h1mr_p
    rwa [p.property.2.2] at this
  exact hp ((smul_eq_zero.mp hzero).resolve_left h1mr.ne')

end Components

section MProjections

variable (A : DualAMSpace E)

private lemma mProjPos_exists (p : A.Comp) (u : StrongDual ℝ E) :
    ∃ s : StrongDual ℝ E,
      (∀ n : ℕ, A.le (A.inf u ((n : ℝ) • p.val)) s) ∧
      ∀ v, (∀ n : ℕ, A.le (A.inf u ((n : ℝ) • p.val)) v) → A.le s v := by
  let S : Set (StrongDual ℝ E) := { w | ∃ n : ℕ, w = A.inf u ((n : ℝ) • p.val) }
  have h0 : A.inf u ((0 : ℕ) • p.val) ∈ S := ⟨0, by simp⟩
  have hub : ∀ w ∈ S, A.le w u := by rintro _ ⟨n, rfl⟩; exact A.inf_le_left _ _
  obtain ⟨s, hs1, hs2⟩ := A.exists_sSup h0 hub
  refine ⟨s, fun n ↦ hs1 _ ⟨n, rfl⟩, fun v hv ↦ hs2 v ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hv n

private noncomputable def mProjPos (p : A.Comp) (u : StrongDual ℝ E) : StrongDual ℝ E :=
  Classical.choose (mProjPos_exists A p u)

private lemma mProjPos_le_bound (p : A.Comp) (u : StrongDual ℝ E) (n : ℕ) :
    A.le (A.inf u ((n : ℝ) • p.val)) (mProjPos A p u) :=
  (Classical.choose_spec (mProjPos_exists A p u)).1 n

private lemma mProjPos_lub (p : A.Comp) {u v : StrongDual ℝ E}
    (hv : ∀ n : ℕ, A.le (A.inf u ((n : ℝ) • p.val)) v) : A.le (mProjPos A p u) v :=
  (Classical.choose_spec (mProjPos_exists A p u)).2 v hv

private lemma mProjPos_nonneg (p : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    A.le 0 (mProjPos A p u) := by
  have h := mProjPos_le_bound A p u 0
  simpa only [Nat.cast_zero, zero_smul, A.inf_eq_right hu] using h

private lemma mProjPos_le_self (p : A.Comp) (u : StrongDual ℝ E) :
    A.le (mProjPos A p u) u :=
  mProjPos_lub A p fun _ ↦ A.inf_le_left _ _

private lemma mProjPos_mono (p : A.Comp) {u v : StrongDual ℝ E}
    (huv : A.le u v) : A.le (mProjPos A p u) (mProjPos A p v) :=
  mProjPos_lub A p fun n ↦
    A.le_trans (A.inf_mono huv (A.le_refl _)) (mProjPos_le_bound A p v n)

private lemma mProjPos_add_compl (p : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    mProjPos A p u + mProjPos A (A.compCompl p) u = u := by
  have hcp0 : A.le 0 (A.unit - p.val) := (A.isComp_compl p.property).1
  have hpair : ∀ n : ℕ,
      A.inf u ((n : ℝ) • p.val) + A.inf u ((n : ℝ) • (A.unit - p.val)) =
        A.inf u ((n : ℝ) • A.unit) := by
    intro n
    have hdisj : A.inf ((n : ℝ) • p.val) ((n : ℝ) • (A.unit - p.val)) = 0 := by
      rw [A.inf_smul (Nat.cast_nonneg n) p.val (A.unit - p.val), p.property.2.2, smul_zero]
    have hdisj2 : A.inf (A.inf u ((n : ℝ) • p.val)) (A.inf u ((n : ℝ) • (A.unit - p.val))) = 0 := by
      refine A.le_antisymm ?_
        (A.le_inf (A.le_inf hu
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) p.property.1))
          (A.le_inf hu (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) hcp0)))
      exact A.le_trans (A.inf_mono (A.inf_le_right _ _) (A.inf_le_right _ _))
        (by rw [hdisj]; exact A.le_refl 0)
    have hsum := A.sup_add_inf (A.inf u ((n : ℝ) • p.val)) (A.inf u ((n : ℝ) • (A.unit - p.val)))
    rw [hdisj2, add_zero] at hsum
    rw [← hsum, ← A.inf_sup_distrib]
    have hsup : A.sup ((n : ℝ) • p.val) ((n : ℝ) • (A.unit - p.val)) = (n : ℝ) • A.unit := by
      have h := A.sup_add_inf ((n : ℝ) • p.val) ((n : ℝ) • (A.unit - p.val))
      rw [hdisj, add_zero, ← smul_add, add_sub_cancel] at h
      exact h
    rw [hsup]
  refine A.le_antisymm ?_ ?_
  · refine (A.le_sub_iff).mp (mProjPos_lub A p fun m ↦ ?_)
    refine (A.le_sub_iff).mpr ?_
    rw [add_comm]
    refine (A.le_sub_iff).mp (mProjPos_lub A (A.compCompl p) fun k ↦ ?_)
    refine (A.le_sub_iff).mpr ?_
    let N := max m k
    have hm : A.le ((m : ℝ) • p.val) ((N : ℝ) • p.val) := by
      rw [A.le_iff_sub_nonneg, ← sub_smul]
      have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left m k
      simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hle) p.property.1
    have hk : A.le ((k : ℝ) • (A.unit - p.val)) ((N : ℝ) • (A.unit - p.val)) := by
      rw [A.le_iff_sub_nonneg, ← sub_smul]
      have hle : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right m k
      simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hle) hcp0
    change A.le (A.inf u ((k : ℝ) • (A.unit - p.val)) + A.inf u ((m : ℝ) • p.val)) u
    rw [add_comm]
    exact A.le_trans (A.le_add (A.inf_mono (A.le_refl u) hm) (A.inf_mono (A.le_refl u) hk))
      (by rw [hpair N]; exact A.inf_le_left _ _)
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖u‖
    have huN : A.le u ((N : ℝ) • A.unit) :=
      (A.norm_le_iff_of_nonneg hu (Nat.cast_nonneg N)).mp hN
    have hEq : A.inf u ((N : ℝ) • A.unit) = u := A.inf_eq_left huN
    conv_lhs => rw [← hEq, ← hpair N]
    exact A.le_add (mProjPos_le_bound A p u N) (mProjPos_le_bound A (A.compCompl p) u N)

private lemma mProjPos_add (p : A.Comp) {u v : StrongDual ℝ E} (hu : A.le 0 u) (hv : A.le 0 v) :
    mProjPos A p (u + v) = mProjPos A p u + mProjPos A p v := by
  have huv : A.le 0 (u + v) := by simpa only [add_zero] using A.le_add hu hv
  have hsub : ∀ q : A.Comp, A.le (mProjPos A q (u + v)) (mProjPos A q u + mProjPos A q v) := by
    intro q
    refine mProjPos_lub A q fun n ↦ ?_
    have hq : A.le 0 ((n : ℝ) • q.val) := by
      simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) q.property.1
    exact A.le_trans (A.inf_add_le hu hv hq)
      (A.le_add (mProjPos_le_bound A q u n) (mProjPos_le_bound A q v n))
  have h1 := hsub p
  have h2 := hsub (A.compCompl p)
  have hsum :
      mProjPos A p (u + v) + mProjPos A (A.compCompl p) (u + v) =
        (mProjPos A p u + mProjPos A p v) +
          (mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v) := by
    rw [mProjPos_add_compl A p huv]
    have hp1 := mProjPos_add_compl A p hu
    have hp2 := mProjPos_add_compl A p hv
    calc u + v
      _ = (mProjPos A p u + mProjPos A (A.compCompl p) u) +
            (mProjPos A p v + mProjPos A (A.compCompl p) v) := by rw [hp1, hp2]
      _ = (mProjPos A p u + mProjPos A p v) +
            (mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v) := by module
  refine A.le_antisymm h1 ?_
  have hge := A.le_add_left h2 (mProjPos A p (u + v))
  rw [hsum] at hge
  have hge' := A.le_add_right hge (-(mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v))
  have heq1 :
      ((mProjPos A p u + mProjPos A p v) +
        (mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v)) +
        -(mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v) =
      mProjPos A p u + mProjPos A p v := by module
  have heq2 :
      (mProjPos A p (u + v) +
        (mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v)) +
        -(mProjPos A (A.compCompl p) u + mProjPos A (A.compCompl p) v) =
      mProjPos A p (u + v) := by module
  rwa [heq1, heq2] at hge'

private lemma mProjPos_smul (p : A.Comp) {c : ℝ} (hc : 0 ≤ c) {u : StrongDual ℝ E}
    (_hu : A.le 0 u) : mProjPos A p (c • u) = c • mProjPos A p u := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul]
    exact A.le_antisymm (mProjPos_le_self A p 0) (mProjPos_nonneg A p (A.le_refl 0))
  · refine A.le_antisymm ?_ ?_
    · refine mProjPos_lub A p fun n ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_ge ((n : ℝ) / c)
      have hnk : (n : ℝ) ≤ c * (k : ℝ) := (div_le_iff₀' hcpos).mp hk
      have hle : A.le ((n : ℝ) • p.val) (c • ((k : ℝ) • p.val)) := by
        rw [smul_smul, A.le_iff_sub_nonneg, ← sub_smul]
        simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hnk) p.property.1
      refine A.le_trans (A.inf_mono (A.le_refl _) hle) ?_
      rw [A.inf_smul hc]
      exact A.le_smul hc (mProjPos_le_bound A p u k)
    · have hinv : A.le (mProjPos A p u) (c⁻¹ • mProjPos A p (c • u)) := by
        refine mProjPos_lub A p fun n ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_ge (c * (n : ℝ))
        have hle : A.le ((c * (n : ℝ)) • p.val) ((k : ℝ) • p.val) := by
          rw [A.le_iff_sub_nonneg, ← sub_smul]
          simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hk) p.property.1
        have hstep : A.le (c • A.inf u ((n : ℝ) • p.val)) (mProjPos A p (c • u)) := by
          rw [← A.inf_smul hc, smul_smul]
          exact A.le_trans (A.inf_mono (A.le_refl _) hle) (mProjPos_le_bound A p (c • u) k)
        simpa only [inv_smul_smul₀ hcpos.ne'] using A.le_smul (inv_nonneg.mpr hc) hstep
      simpa only [smul_inv_smul₀ hcpos.ne'] using A.le_smul hc hinv

private lemma mProjPos_disjoint_compl (p : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    A.inf (mProjPos A p u) (mProjPos A (A.compCompl p) u) = 0 := by
  have hcp0 : A.le 0 (A.unit - p.val) := (A.isComp_compl p.property).1
  have h1 := mProjPos_nonneg A p hu
  have h2 := mProjPos_nonneg A (A.compCompl p) hu
  refine A.le_antisymm ?_ (A.le_inf h1 h2)
  set w := A.inf (mProjPos A p u) (mProjPos A (A.compCompl p) u)
  have hw0 : A.le 0 w := A.le_inf h1 h2
  have hwp : A.le w (mProjPos A p u) := A.inf_le_left _ _
  have hwq : A.le w (mProjPos A (A.compCompl p) u) := A.inf_le_right _ _
  have hstep : A.le (mProjPos A p u) (mProjPos A p u - w) := by
    refine mProjPos_lub A p fun n ↦ ?_
    refine A.le_sub_iff.mpr ?_
    have hdisj : A.inf (A.inf u ((n : ℝ) • p.val)) w = 0 := by
      refine A.le_antisymm ?_
        (A.le_inf (A.le_inf hu
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) p.property.1))
          hw0)
      have hwq_ub : A.le (A.inf (A.inf u ((n : ℝ) • p.val)) w)
          (A.inf ((n : ℝ) • p.val) (mProjPos A (A.compCompl p) u)) :=
        A.inf_mono (A.inf_le_right _ _) hwq
      obtain ⟨M, hM⟩ := exists_nat_ge ‖u‖
      have huM : A.le u ((M : ℝ) • A.unit) :=
        (A.norm_le_iff_of_nonneg hu (Nat.cast_nonneg M)).mp hM
      have hqM : A.le (mProjPos A (A.compCompl p) u) ((M : ℝ) • (A.unit - p.val)) := by
        refine mProjPos_lub A (A.compCompl p) fun k ↦ ?_
        change A.le (A.inf u ((k : ℝ) • (A.unit - p.val))) ((M : ℝ) • (A.unit - p.val))
        have hle1 : A.le (A.inf u ((k : ℝ) • (A.unit - p.val)))
            (A.inf ((M : ℝ) • A.unit) ((k : ℝ) • (A.unit - p.val))) :=
          A.inf_mono huM (A.le_refl _)
        have hdisj_p : A.inf ((M : ℝ) • p.val) ((k : ℝ) • (A.unit - p.val)) = 0 := by
          have h0 := A.inf_smul_eq_zero p.property.1 hcp0 p.property.2.2 (Nat.cast_nonneg k)
          rw [A.inf_comm] at h0 ⊢
          exact A.inf_smul_eq_zero
            (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg k) hcp0)
            p.property.1 h0 (Nat.cast_nonneg M)
        have hsplit : (M : ℝ) • A.unit = (M : ℝ) • p.val + (M : ℝ) • (A.unit - p.val) := by
          rw [← smul_add, add_sub_cancel]
        rw [hsplit] at hle1
        have hle2 := A.inf_add_le
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg M) p.property.1)
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg M) hcp0)
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg k) hcp0)
        rw [hdisj_p, zero_add] at hle2
        exact A.le_trans hle1 (A.le_trans hle2 (A.inf_le_left _ _))
      have hdisj_nm : A.inf ((n : ℝ) • p.val) ((M : ℝ) • (A.unit - p.val)) = 0 := by
        have h0 := A.inf_smul_eq_zero p.property.1 hcp0 p.property.2.2 (Nat.cast_nonneg M)
        rw [A.inf_comm] at h0 ⊢
        exact A.inf_smul_eq_zero
          (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg M) hcp0)
          p.property.1 h0 (Nat.cast_nonneg n)
      exact A.le_trans hwq_ub (A.le_trans (A.inf_mono (A.le_refl _) hqM)
        (by rw [hdisj_nm]; exact A.le_refl 0))
    have hsup := A.sup_add_inf (A.inf u ((n : ℝ) • p.val)) w
    rw [hdisj, add_zero] at hsup
    rw [← hsup]
    exact A.sup_le (mProjPos_le_bound A p u n) hwp
  have hneg := A.le_add_left hstep (-mProjPos A p u)
  have heq1 : -mProjPos A p u + mProjPos A p u = 0 := by module
  have heq2 : -mProjPos A p u + (mProjPos A p u - w) = -w := by module
  rw [heq1, heq2] at hneg
  simpa only [neg_neg, neg_zero] using A.le_neg hneg

private lemma mProjPos_le_smul_comp (p : A.Comp) {u : StrongDual ℝ E}
    {M : ℝ} (hM : 0 ≤ M) (huM : A.le u (M • A.unit)) :
    A.le (mProjPos A p u) (M • p.val) := by
  have hcp0 : A.le 0 (A.unit - p.val) := (A.isComp_compl p.property).1
  refine mProjPos_lub A p fun n ↦ ?_
  have hle1 : A.le (A.inf u ((n : ℝ) • p.val)) (A.inf (M • A.unit) ((n : ℝ) • p.val)) :=
    A.inf_mono huM (A.le_refl _)
  have hsplit : M • A.unit = M • p.val + M • (A.unit - p.val) := by rw [← smul_add, add_sub_cancel]
  rw [hsplit] at hle1
  have hdisj : A.inf (M • (A.unit - p.val)) ((n : ℝ) • p.val) = 0 := by
    have h0 := A.inf_smul_eq_zero hcp0 p.property.1 (by rw [A.inf_comm]; exact p.property.2.2)
      (Nat.cast_nonneg n)
    rw [A.inf_comm] at h0 ⊢
    exact A.inf_smul_eq_zero
      (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) p.property.1)
      hcp0 h0 hM
  have hle2 := A.inf_add_le
    (by simpa only [smul_zero] using A.le_smul hM p.property.1)
    (by simpa only [smul_zero] using A.le_smul hM hcp0)
    (by simpa only [smul_zero] using A.le_smul (Nat.cast_nonneg n) p.property.1)
  rw [hdisj, add_zero] at hle2
  exact A.le_trans hle1 (A.le_trans hle2 (A.inf_le_left _ _))

private lemma mProjPos_unit (p : A.Comp) : mProjPos A p A.unit = p.val := by
  refine A.le_antisymm (by
    simpa only [one_smul] using mProjPos_le_smul_comp A p zero_le_one
      (by rw [one_smul]; exact A.le_refl _)) ?_
  have h := mProjPos_le_bound A p A.unit 1
  simpa only [Nat.cast_one, one_smul, A.inf_eq_right p.property.2.1] using h

private lemma mProjPos_comp (p q : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    mProjPos A p (mProjPos A q u) = mProjPos A (A.compInf p q) u := by
  refine A.le_antisymm ?_ ?_
  · refine mProjPos_lub A p fun n ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_ge ‖u‖
    have huM : A.le u ((M : ℝ) • A.unit) :=
      (A.norm_le_iff_of_nonneg hu (Nat.cast_nonneg M)).mp hM
    have hqM : A.le (mProjPos A q u) ((M : ℝ) • q.val) :=
      mProjPos_le_smul_comp A q (Nat.cast_nonneg M) huM
    let N := max n M
    have hnN_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n M
    have hnN : A.le ((n : ℝ) • p.val) ((N : ℝ) • p.val) := by
      rw [A.le_iff_sub_nonneg, ← sub_smul]
      simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hnN_le) p.property.1
    have hMN_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right n M
    have hMN : A.le ((M : ℝ) • q.val) ((N : ℝ) • q.val) := by
      rw [A.le_iff_sub_nonneg, ← sub_smul]
      simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr hMN_le) q.property.1
    have h1 : A.le (A.inf (mProjPos A q u) ((n : ℝ) • p.val))
        (A.inf u ((N : ℝ) • A.inf p.val q.val)) := by
      rw [← A.inf_smul (Nat.cast_nonneg N)]
      refine A.le_inf (A.le_trans (A.inf_le_left _ _) (mProjPos_le_self A q u)) ?_
      exact A.le_inf (A.le_trans (A.inf_le_right _ _) hnN)
        (A.le_trans (A.inf_le_left _ _) (A.le_trans hqM hMN))
    exact A.le_trans h1 (mProjPos_le_bound A (A.compInf p q) u N)
  · refine mProjPos_lub A (A.compInf p q) fun n ↦ ?_
    have hle1 : A.le (A.inf u ((n : ℝ) • A.inf p.val q.val)) (mProjPos A q u) :=
      A.le_trans
        (A.inf_mono (A.le_refl u) (A.le_smul (Nat.cast_nonneg n) (A.inf_le_right p.val q.val)))
        (mProjPos_le_bound A q u n)
    have hle2 : A.le (A.inf u ((n : ℝ) • A.inf p.val q.val)) ((n : ℝ) • p.val) :=
      A.le_trans (A.inf_le_right _ _) (A.le_smul (Nat.cast_nonneg n) (A.inf_le_left p.val q.val))
    exact A.le_trans (A.le_inf hle1 hle2) (mProjPos_le_bound A p (mProjPos A q u) n)

private lemma mProjPos_eq_of_diff (p : A.Comp) {a b c d : StrongDual ℝ E}
    (ha : A.le 0 a) (hb : A.le 0 b) (hc : A.le 0 c) (hd : A.le 0 d)
    (heq : a - b = c - d) : mProjPos A p a - mProjPos A p b = mProjPos A p c - mProjPos A p d := by
  have h1 : a + d = c + b := by
    calc a + d
      _ = (a - b) + (b + d) := by module
      _ = (c - d) + (b + d) := by rw [heq]
      _ = c + b := by module
  have h2 := congrArg (mProjPos A p) h1
  rw [mProjPos_add A p ha hd, mProjPos_add A p hc hb] at h2
  calc mProjPos A p a - mProjPos A p b
    _ = (mProjPos A p a + mProjPos A p d) - (mProjPos A p b + mProjPos A p d) := by module
    _ = (mProjPos A p c + mProjPos A p b) - (mProjPos A p b + mProjPos A p d) := by rw [h2]
    _ = mProjPos A p c - mProjPos A p d := by module

private noncomputable def mProjFun (p : A.Comp) (u : StrongDual ℝ E) : StrongDual ℝ E :=
  mProjPos A p (A.posPart u) - mProjPos A p (A.negPart u)

private lemma mProjFun_of_nonneg (p : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    mProjFun A p u = mProjPos A p u := by
  have h1 := mProjPos_eq_of_diff A p (A.posPart_nonneg u) (A.negPart_nonneg u) hu (A.le_refl 0)
    (by rw [A.posPart_sub_negPart, sub_zero])
  have h0 : mProjPos A p 0 = 0 :=
    A.le_antisymm (mProjPos_le_self A p 0) (mProjPos_nonneg A p (A.le_refl 0))
  simpa only [mProjFun, h0, sub_zero] using h1

private lemma mProjFun_add (p : A.Comp) (u v : StrongDual ℝ E) :
    mProjFun A p (u + v) = mProjFun A p u + mProjFun A p v := by
  have hu1 := A.posPart_nonneg u
  have hu2 := A.negPart_nonneg u
  have hv1 := A.posPart_nonneg v
  have hv2 := A.negPart_nonneg v
  have hdiff : A.posPart (u + v) - A.negPart (u + v) =
      (A.posPart u + A.posPart v) - (A.negPart u + A.negPart v) := by
    rw [A.posPart_sub_negPart]
    have hpu := A.posPart_sub_negPart u
    have hpv := A.posPart_sub_negPart v
    calc u + v
      _ = (A.posPart u - A.negPart u) + (A.posPart v - A.negPart v) := by rw [hpu, hpv]
      _ = (A.posPart u + A.posPart v) - (A.negPart u + A.negPart v) := by module
  have h := mProjPos_eq_of_diff A p (A.posPart_nonneg (u + v)) (A.negPart_nonneg (u + v))
    (by simpa only [add_zero] using A.le_add hu1 hv1)
    (by simpa only [add_zero] using A.le_add hu2 hv2) hdiff
  rw [mProjPos_add A p hu1 hv1, mProjPos_add A p hu2 hv2] at h
  dsimp only [mProjFun]
  rw [h]; module

private lemma mProjFun_smul (p : A.Comp) (c : ℝ) (u : StrongDual ℝ E) :
    mProjFun A p (c • u) = c • mProjFun A p u := by
  rcases le_total 0 c with hc | hc
  · have h1 := mProjPos_eq_of_diff A p (A.posPart_nonneg (c • u)) (A.negPart_nonneg (c • u))
      (by simpa only [smul_zero] using A.le_smul hc (A.posPart_nonneg u))
      (by simpa only [smul_zero] using A.le_smul hc (A.negPart_nonneg u))
      (by rw [A.posPart_sub_negPart, ← smul_sub, A.posPart_sub_negPart])
    rw [mProjPos_smul A p hc (A.posPart_nonneg u), mProjPos_smul A p hc (A.negPart_nonneg u)] at h1
    dsimp only [mProjFun]
    rw [h1, smul_sub]
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    have h1 := mProjPos_eq_of_diff A p (A.posPart_nonneg (c • u)) (A.negPart_nonneg (c • u))
      (by simpa only [smul_zero] using A.le_smul hnc (A.negPart_nonneg u))
      (by simpa only [smul_zero] using A.le_smul hnc (A.posPart_nonneg u))
      (by
        rw [A.posPart_sub_negPart, ← smul_sub, neg_smul]
        have := A.posPart_sub_negPart u
        calc c • u
          _ = c • (A.posPart u - A.negPart u) := by rw [this]
          _ = -(c • (A.negPart u - A.posPart u)) := by module)
    rw [mProjPos_smul A p hnc (A.negPart_nonneg u),
      mProjPos_smul A p hnc (A.posPart_nonneg u)] at h1
    dsimp only [mProjFun]
    rw [h1]; module

private lemma mProjFun_abs (p : A.Comp) (u : StrongDual ℝ E) :
    A.abs (mProjFun A p u) = mProjPos A p (A.abs u) := by
  have h1 := mProjPos_nonneg A p (A.posPart_nonneg u)
  have h2 := mProjPos_nonneg A p (A.negPart_nonneg u)
  have hdisj : A.inf (mProjPos A p (A.posPart u)) (mProjPos A p (A.negPart u)) = 0 := by
    refine A.le_antisymm ?_ (A.le_inf h1 h2)
    have := A.inf_mono (mProjPos_le_self A p (A.posPart u)) (mProjPos_le_self A p (A.negPart u))
    rwa [A.posPart_inf_negPart] at this
  rw [mProjFun, A.abs_sub_of_disjoint h1 h2 hdisj, ← mProjPos_add A p (A.posPart_nonneg u)
    (A.negPart_nonneg u), ← A.abs_eq_posPart_add_negPart]

private lemma mProjFun_add_compl (p : A.Comp) (u : StrongDual ℝ E) :
    mProjFun A p u + mProjFun A (A.compCompl p) u = u := by
  dsimp only [mProjFun]
  calc (mProjPos A p (A.posPart u) - mProjPos A p (A.negPart u)) +
      (mProjPos A (A.compCompl p) (A.posPart u) - mProjPos A (A.compCompl p) (A.negPart u))
    _ = (mProjPos A p (A.posPart u) + mProjPos A (A.compCompl p) (A.posPart u)) -
        (mProjPos A p (A.negPart u) + mProjPos A (A.compCompl p) (A.negPart u)) := by module
    _ = A.posPart u - A.negPart u := by
      rw [mProjPos_add_compl A p (A.posPart_nonneg u),
        mProjPos_add_compl A p (A.negPart_nonneg u)]
    _ = u := A.posPart_sub_negPart u

private lemma mProjFun_norm_eq (p : A.Comp) (u : StrongDual ℝ E) :
    ‖u‖ = max ‖mProjFun A p u‖ ‖u - mProjFun A p u‖ := by
  have hsub : u - mProjFun A p u = mProjFun A (A.compCompl p) u := by
    have h := mProjFun_add_compl A p u
    calc u - mProjFun A p u
      _ = (mProjFun A p u + mProjFun A (A.compCompl p) u) - mProjFun A p u := by rw [h]
      _ = mProjFun A (A.compCompl p) u := by module
  rw [hsub, ← A.norm_abs u, ← A.norm_abs (mProjFun A p u),
    ← A.norm_abs (mProjFun A (A.compCompl p) u), mProjFun_abs, mProjFun_abs]
  have hsum := mProjPos_add_compl A p (A.abs_nonneg u)
  conv_lhs => rw [← hsum]
  exact A.norm_add_of_disjoint (mProjPos_nonneg A p (A.abs_nonneg u))
    (mProjPos_nonneg A (A.compCompl p) (A.abs_nonneg u))
    (mProjPos_disjoint_compl A p (A.abs_nonneg u))

/-- The $M$-projection on `StrongDual ℝ E` associated to a component `p : A.Comp` of `A.unit`. -/
noncomputable def DualAMSpace.mProj (p : A.Comp) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := mProjFun A p
      map_add' := mProjFun_add A p
      map_smul' := mProjFun_smul A p }
    1 fun u ↦ by
      rw [one_mul]
      change ‖mProjFun A p u‖ ≤ ‖u‖
      rw [mProjFun_norm_eq A p u]
      exact le_max_left _ _

lemma DualAMSpace.mProj_add_compl (p : A.Comp) (u : StrongDual ℝ E) :
    A.mProj p u + A.mProj (A.compCompl p) u = u :=
  mProjFun_add_compl A p u

lemma DualAMSpace.mProj_compl (p : A.Comp) (u : StrongDual ℝ E) :
    A.mProj (A.compCompl p) u = u - A.mProj p u := by
  have h := A.mProj_add_compl p u
  calc A.mProj (A.compCompl p) u
    _ = (A.mProj p u + A.mProj (A.compCompl p) u) - A.mProj p u := by module
    _ = u - A.mProj p u := by rw [h]

lemma DualAMSpace.mProj_norm_eq (p : A.Comp) (u : StrongDual ℝ E) :
    ‖u‖ = max ‖A.mProj p u‖ ‖u - A.mProj p u‖ :=
  mProjFun_norm_eq A p u

lemma DualAMSpace.mProj_norm_le (p : A.Comp) (u : StrongDual ℝ E) :
    ‖A.mProj p u‖ ≤ ‖u‖ := by
  rw [A.mProj_norm_eq p u]
  exact le_max_left _ _

lemma DualAMSpace.mProj_opNorm_le_one (p : A.Comp) : ‖A.mProj p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact A.mProj_norm_le p u

lemma DualAMSpace.mProj_nonneg (p : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    A.le 0 (A.mProj p u) := by
  change A.le 0 (mProjFun A p u)
  rw [mProjFun_of_nonneg A p hu]
  exact mProjPos_nonneg A p hu

lemma DualAMSpace.mProj_mono (p : A.Comp) {u v : StrongDual ℝ E} (huv : A.le u v) :
    A.le (A.mProj p u) (A.mProj p v) := by
  rw [A.le_iff_sub_nonneg, ← map_sub]
  exact A.mProj_nonneg p (A.le_iff_sub_nonneg.mp huv)

lemma DualAMSpace.mProj_le_of_nonneg (p : A.Comp) {u : StrongDual ℝ E} (hu : A.le 0 u) :
    A.le (A.mProj p u) u := by
  change A.le (mProjFun A p u) u
  rw [mProjFun_of_nonneg A p hu]
  exact mProjPos_le_self A p u

lemma DualAMSpace.mProj_eq_zero_of_inf_zero (p : A.Comp) {u : StrongDual ℝ E}
    (hu : A.le 0 u) (h : A.inf u p.val = 0) : A.mProj p u = 0 := by
  change mProjFun A p u = 0
  rw [mProjFun_of_nonneg A p hu]
  refine A.le_antisymm (mProjPos_lub A p fun n ↦ ?_) (mProjPos_nonneg A p hu)
  rw [A.inf_nsmul_eq_zero hu p.property.1 h n]
  exact A.le_refl 0

lemma DualAMSpace.mProj_unit (p : A.Comp) : A.mProj p A.unit = p.val := by
  change mProjFun A p A.unit = p.val
  rw [mProjFun_of_nonneg A p A.zero_le_unit, mProjPos_unit]

lemma DualAMSpace.mProj_comp (p q : A.Comp) (u : StrongDual ℝ E) :
    A.mProj p (A.mProj q u) = A.mProj (A.compInf p q) u := by
  have hpos : ∀ {v : StrongDual ℝ E}, A.le 0 v →
      A.mProj p (A.mProj q v) = A.mProj (A.compInf p q) v := fun {v} hv ↦ by
    change mProjFun A p (mProjFun A q v) = mProjFun A (A.compInf p q) v
    rw [mProjFun_of_nonneg A q hv, mProjFun_of_nonneg A p (mProjPos_nonneg A q hv),
      mProjFun_of_nonneg A (A.compInf p q) hv, mProjPos_comp A p q hv]
  rw [← A.posPart_sub_negPart u, map_sub, map_sub, map_sub,
    hpos (A.posPart_nonneg u), hpos (A.negPart_nonneg u)]

lemma DualAMSpace.mProj_idem (p : A.Comp) (u : StrongDual ℝ E) :
    A.mProj p (A.mProj p u) = A.mProj p u := by
  rw [A.mProj_comp]
  have hpp : A.compInf p p = p := Subtype.ext (A.inf_self p.val)
  rw [hpp]

lemma DualAMSpace.mProj_zero (u : StrongDual ℝ E) : A.mProj A.compZero u = 0 := by
  have hpos : ∀ {v : StrongDual ℝ E}, A.le 0 v → A.mProj A.compZero v = 0 := fun {v} hv ↦ by
    have hle := mProjPos_le_smul_comp A A.compZero (norm_nonneg v)
      ((A.norm_le_iff_of_nonneg hv (norm_nonneg v)).mp le_rfl)
    change mProjFun A A.compZero v = 0
    rw [mProjFun_of_nonneg A A.compZero hv]
    simp only [DualAMSpace.compZero, smul_zero] at hle
    exact A.le_antisymm hle (mProjPos_nonneg A A.compZero hv)
  rw [← A.posPart_sub_negPart u, map_sub, hpos (A.posPart_nonneg u), hpos (A.negPart_nonneg u),
    sub_self]

lemma DualAMSpace.mProj_unit_comp (u : StrongDual ℝ E) : A.mProj A.compUnit u = u := by
  have hcompl : A.compCompl A.compUnit = A.compZero := Subtype.ext (sub_self A.unit)
  have h := A.mProj_add_compl A.compUnit u
  rw [hcompl, A.mProj_zero, add_zero] at h
  exact h

lemma DualAMSpace.mProj_apply_comp (p q : A.Comp) : A.mProj p q.val = A.inf p.val q.val := by
  conv_lhs => rw [← A.mProj_unit q]
  rw [A.mProj_comp, A.mProj_unit]
  rfl

lemma DualAMSpace.mProj_of_disjoint {p q : A.Comp} (h : A.inf p.val q.val = 0)
    (u : StrongDual ℝ E) : A.mProj p (A.mProj q u) = 0 := by
  rw [A.mProj_comp]
  have h0 : A.compInf p q = A.compZero := Subtype.ext h
  rw [h0, A.mProj_zero]

lemma DualAMSpace.mProj_add_of_disjoint {p q : A.Comp} (h : A.inf p.val q.val = 0)
    (u : StrongDual ℝ E) :
    A.mProj (A.compSup p q) u = A.mProj p u + A.mProj q u := by
  have hle_p : A.le p.val (A.sup p.val q.val) := A.le_sup_left _ _
  have hle_q : A.le q.val (A.sup p.val q.val) := A.le_sup_right _ _
  have hsup_eq : A.sup p.val q.val = p.val + q.val := by
    have := A.sup_add_inf p.val q.val
    rw [h, add_zero] at this; exact this
  have hcompl_eq : A.compInf (A.compCompl p) (A.compSup p q) = q := by
    apply Subtype.ext
    change A.inf (A.unit - p.val) (A.sup p.val q.val) = q.val
    rw [A.inf_sup_distrib, A.inf_comm (A.unit - p.val) p.val, p.property.2.2]
    have hq_le : A.le q.val (A.unit - p.val) := by
      rw [A.le_sub_iff, add_comm, ← hsup_eq]
      exact (A.compSup p q).property.2.1
    rw [A.inf_eq_right hq_le, A.sup_eq_right q.property.1]
  have h1 := A.mProj_add_compl p (A.mProj (A.compSup p q) u)
  rw [A.mProj_comp, A.mProj_comp, hcompl_eq] at h1
  have h2 : A.compInf p (A.compSup p q) = p := Subtype.ext (A.inf_eq_left hle_p)
  rw [h2] at h1
  exact h1.symm

end MProjections

end PaperLib.Analysis.Normed.L1Predual
