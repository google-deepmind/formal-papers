/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.ConvolutionUltrapower
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder

/-!
# Banach Lattice Ultrapowers

This module equips the Banach ultrapower `BanachUltrapower U E` along an ultrafilter
`U : Ultrafilter ι` of a normed lattice-ordered group `E` (with solid norm) with its canonical
quotient lattice order, ordered additive group structure, real scalar monotonicity, solid norm, and
abstract `M`- and `L`-norm inheritance.

The lattice join `⊔` and meet `⊓` are lifted from `lp (fun _ : ι ↦ E) ∞` via `Quotient.map₂'`,
well-defined by the solid-norm Lipschitz bounds `norm_sup_sub_sup_le_add_norm` and
`norm_inf_sub_inf_le_add_norm`. The induced partial order `u ≤ v ↔ u = u ⊓ v` characterizes
nonnegativity in two equivalent ways: via existence of an everywhere nonnegative `ℓ^∞`
representative (`BanachUltrapower.nonneg_iff_exists_nonneg`) and via ultralimit vanishing of the
negative part (`BanachUltrapower.nonneg_ofLp_iff_tendsto_negPart`).

## Main declarations

* `BanachUltrapower.instLattice`, `BanachUltrapower.instIsOrderedAddMonoid`,
  `BanachUltrapower.instPosSMulMono`, `BanachUltrapower.instSMulPosMono`,
  `BanachUltrapower.instHasSolidNorm`: Banach lattice structure on `BanachUltrapower U E`.
* `BanachUltrapower.instHasAMNorm`, `BanachUltrapower.instHasALNorm`: preservation of abstract `M`-
  and `L`-norms under Banach ultrapowers.
* `BanachUltrapower.ofLp_sup`, `BanachUltrapower.ofLp_inf`, `BanachUltrapower.ofLp_abs`,
  `BanachUltrapower.ofLp_posPart`, `BanachUltrapower.ofLp_negPart`: quotient projection calculus.
* `BanachUltrapower.mk_sup`, `BanachUltrapower.mk_inf`, `BanachUltrapower.mk_abs`,
  `BanachUltrapower.mk_posPart`, `BanachUltrapower.mk_negPart`, `BanachUltrapower.const_sup`,
  `BanachUltrapower.const_inf`, `BanachUltrapower.const_abs`, `BanachUltrapower.const_le_const`:
  bounded-family and diagonal constant-embedding lattice calculus.
* `BanachUltrapower.nonneg_iff_exists_nonneg`, `BanachUltrapower.ofLp_nonneg_of_forall`,
  `BanachUltrapower.mk_nonneg_of_forall`, `BanachUltrapower.nonneg_ofLp_iff_tendsto_negPart`:
  representative and negative-part characterizations of positivity.

## References

* Stefano Ciaci, *Locally almost square Banach lattices*, arXiv:2210.13306 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Topology
open scoped ENNReal

namespace BanachUltrapower

section LatticeStructure

variable {ι E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] (U : Ultrafilter ι)

private lemma sup_quot_wd {x₁ x₂ y₁ y₂ : lp (fun _ : ι ↦ E) ∞}
    (hx : (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U E)) x₁ x₂)
    (hy : (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U E)) y₁ y₂) :
    (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U E)) (x₁ ⊔ y₁) (x₂ ⊔ y₂) := by
  rw [QuotientAddGroup.leftRel_apply, ← neg_mem_iff, neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg, mem_ultrapowerNullAddSubgroup_iff] at hx hy ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hx.add hy)
  change ‖(x₁ i ⊔ y₁ i) - (x₂ i ⊔ y₂ i)‖ ≤ ‖x₁ i - x₂ i‖ + ‖y₁ i - y₂ i‖
  exact norm_sup_sub_sup_le_add_norm (x₁ i) (y₁ i) (x₂ i) (y₂ i)

private lemma inf_quot_wd {x₁ x₂ y₁ y₂ : lp (fun _ : ι ↦ E) ∞}
    (hx : (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U E)) x₁ x₂)
    (hy : (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U E)) y₁ y₂) :
    (QuotientAddGroup.leftRel (ultrapowerNullAddSubgroup U E)) (x₁ ⊓ y₁) (x₂ ⊓ y₂) := by
  rw [QuotientAddGroup.leftRel_apply, ← neg_mem_iff, neg_add_rev, neg_neg, add_comm,
    ← sub_eq_add_neg, mem_ultrapowerNullAddSubgroup_iff] at hx hy ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hx.add hy)
  change ‖(x₁ i ⊓ y₁ i) - (x₂ i ⊓ y₂ i)‖ ≤ ‖x₁ i - x₂ i‖ + ‖y₁ i - y₂ i‖
  exact norm_inf_sub_inf_le_add_norm (x₁ i) (y₁ i) (x₂ i) (y₂ i)

/-- Quotient lattice structure on `BanachUltrapower U E`, lifting `⊔` and `⊓` from
`lp (fun _ : ι ↦ E) ∞` and defining `u ≤ v` by `u = u ⊓ v`. -/
noncomputable instance instLattice : Lattice (BanachUltrapower U E) :=
  let supFn : BanachUltrapower U E → BanachUltrapower U E → BanachUltrapower U E :=
    Quotient.map₂' (· ⊔ ·) (by intro _ _ hx _ _ hy; exact sup_quot_wd U hx hy)
  let infFn : BanachUltrapower U E → BanachUltrapower U E → BanachUltrapower U E :=
    Quotient.map₂' (· ⊓ ·) (by intro _ _ hx _ _ hy; exact inf_quot_wd U hx hy)
  have hinf_assoc : ∀ u v w, infFn (infFn u v) w = infFn u (infFn v w) := fun u v w ↦
    induction_on U u fun x ↦ induction_on U v fun y ↦ induction_on U w fun z ↦
      congrArg (ofLp U) (inf_assoc x y z)
  have hinf_comm : ∀ u v, infFn u v = infFn v u := fun u v ↦
    induction_on U u fun x ↦ induction_on U v fun y ↦
      congrArg (ofLp U) (inf_comm x y)
  have hsup_comm : ∀ u v, supFn u v = supFn v u := fun u v ↦
    induction_on U u fun x ↦ induction_on U v fun y ↦
      congrArg (ofLp U) (sup_comm x y)
  have hsup_assoc : ∀ u v w, supFn (supFn u v) w = supFn u (supFn v w) := fun u v w ↦
    induction_on U u fun x ↦ induction_on U v fun y ↦ induction_on U w fun z ↦
      congrArg (ofLp U) (sup_assoc x y z)
  have hsup_inf : ∀ u v, supFn u (infFn u v) = u := fun u v ↦
    induction_on U u fun x ↦ induction_on U v fun y ↦
      congrArg (ofLp U) (by exact sup_inf_self)
  have hinf_sup : ∀ u v, infFn u (supFn u v) = u := fun u v ↦
    induction_on U u fun x ↦ induction_on U v fun y ↦
      congrArg (ofLp U) (by exact inf_sup_self)
  { le := fun u v ↦ u = infFn u v
    sup := supFn
    inf := infFn
    le_refl := fun u ↦ induction_on U u fun x ↦ (congrArg (ofLp U) (inf_idem x)).symm
    le_trans := fun u v w huv hvw ↦ by
      calc u = infFn u v := huv
        _ = infFn u (infFn v w) := by rw [← hvw]
        _ = infFn (infFn u v) w := (hinf_assoc u v w).symm
        _ = infFn u w := by rw [← huv]
    le_antisymm := fun u v huv hvu ↦ by
      calc u = infFn u v := huv
        _ = infFn v u := hinf_comm u v
        _ = v := hvu.symm
    le_sup_left := fun u v ↦ (hinf_sup u v).symm
    le_sup_right := fun u v ↦ induction_on U u fun x ↦ induction_on U v fun y ↦ by
      change ofLp U y = ofLp U (y ⊓ (x ⊔ y))
      rw [sup_comm, inf_sup_self]
    sup_le := fun u v w huv hvw ↦ by
      have h1 : supFn u w = w := by
        calc supFn u w = supFn (infFn u w) w := by rw [← huv]
          _ = supFn w (infFn w u) := by rw [hinf_comm u w, hsup_comm]
          _ = w := hsup_inf w u
      have h2 : supFn v w = w := by
        calc supFn v w = supFn (infFn v w) w := by rw [← hvw]
          _ = supFn w (infFn w v) := by rw [hinf_comm v w, hsup_comm]
          _ = w := hsup_inf w v
      have h12 : supFn (supFn u v) w = w := by rw [hsup_assoc u v w, h2, h1]
      rw [← h12, hinf_sup (supFn u v) w]
    inf_le_left := fun u v ↦ induction_on U u fun x ↦ induction_on U v fun y ↦ by
      change ofLp U (x ⊓ y) = ofLp U ((x ⊓ y) ⊓ x)
      rw [inf_right_comm, inf_idem]
    inf_le_right := fun u v ↦ induction_on U u fun x ↦ induction_on U v fun y ↦ by
      change ofLp U (x ⊓ y) = ofLp U ((x ⊓ y) ⊓ y)
      rw [inf_assoc, inf_idem]
    le_inf := fun u v w huv huw ↦ by
      rw [← hinf_assoc u v w, ← huv, ← huw] }

/-- Defining characterization of `≤` in `BanachUltrapower U E`: `u ≤ v ↔ u = u ⊓ v`. -/
theorem le_iff_eq_inf (u v : BanachUltrapower U E) : u ≤ v ↔ u = u ⊓ v := left_eq_inf.symm

/-- The quotient projection `ofLp U` preserves binary suprema. -/
@[simp, grind =]
theorem ofLp_sup (x y : lp (fun _ : ι ↦ E) ∞) : ofLp U (x ⊔ y) = ofLp U x ⊔ ofLp U y := rfl

/-- The quotient projection `ofLp U` preserves binary infima. -/
@[simp, grind =]
theorem ofLp_inf (x y : lp (fun _ : ι ↦ E) ∞) : ofLp U (x ⊓ y) = ofLp U x ⊓ ofLp U y := rfl

/-- Translation-invariant ordered additive monoid structure on `BanachUltrapower U E`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BanachUltrapower U E) where
  add_le_add_left u v huv w := by
    induction u using induction_on U with | h x =>
    induction v using induction_on U with | h y =>
    induction w using induction_on U with | h z =>
    rw [← left_eq_inf] at huv ⊢
    have hdist : (ofLp U x ⊓ ofLp U y) + ofLp U z =
        (ofLp U x + ofLp U z) ⊓ (ofLp U y + ofLp U z) := by
      simp only [← ofLp_inf, ← map_add, inf_add]
    rw [← hdist, ← huv]

/-- The quotient projection `ofLp U` preserves lattice absolute values `|·|`. -/
@[simp, grind =]
theorem ofLp_abs (x : lp (fun _ : ι ↦ E) ∞) : ofLp U |x| = |ofLp U x| := by
  change ofLp U (x ⊔ -x) = ofLp U x ⊔ -ofLp U x
  rw [ofLp_sup, map_neg]

/-- The quotient projection `ofLp U` preserves positive parts `(·)⁺`. -/
@[simp, grind =]
theorem ofLp_posPart (x : lp (fun _ : ι ↦ E) ∞) : ofLp U x⁺ = (ofLp U x)⁺ := by
  rw [posPart_def, posPart_def, ofLp_sup, map_zero]

/-- The quotient projection `ofLp U` preserves negative parts `(·)⁻`. -/
@[simp, grind =]
theorem ofLp_negPart (x : lp (fun _ : ι ↦ E) ∞) : ofLp U x⁻ = (ofLp U x)⁻ := by
  rw [negPart_def, negPart_def, ofLp_sup, map_neg, map_zero]

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] in
private lemma isBounded_range_of_norm_le {f : ι → E} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) :
    Bornology.IsBounded (Set.range f) :=
  Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Metric.mem_closedBall] using hf i⟩

/-- Coordinatewise suprema of bounded families remain norm-bounded. -/
theorem isBounded_range_sup {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y)) :
    Bornology.IsBounded (Set.range fun i : ι ↦ x i ⊔ y i) := by
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy
  exact isBounded_range_of_norm_le fun i ↦ (norm_sup_le_add (x i) (y i)).trans
    (add_le_add (hCx (x i) ⟨i, rfl⟩) (hCy (y i) ⟨i, rfl⟩))

/-- Coordinatewise infima of bounded families remain norm-bounded. -/
theorem isBounded_range_inf {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y)) :
    Bornology.IsBounded (Set.range fun i : ι ↦ x i ⊓ y i) := by
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy
  exact isBounded_range_of_norm_le fun i ↦ (norm_inf_le_add (x i) (y i)).trans
    (add_le_add (hCx (x i) ⟨i, rfl⟩) (hCy (y i) ⟨i, rfl⟩))

/-- Coordinatewise absolute values of bounded families remain norm-bounded. -/
theorem isBounded_range_abs {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range fun i : ι ↦ |x i|) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx
  exact isBounded_range_of_norm_le fun i ↦ by rw [norm_abs_eq_norm]; exact hC (x i) ⟨i, rfl⟩

/-- Coordinatewise positive parts of bounded families remain norm-bounded. -/
theorem isBounded_range_posPart {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range fun i : ι ↦ (x i)⁺) :=
  isBounded_range_sup hx (isBounded_range_of_norm_le (C := 0) fun _ ↦ by simp)

/-- Coordinatewise negative parts of bounded families remain norm-bounded. -/
theorem isBounded_range_negPart {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range fun i : ι ↦ (x i)⁻) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx
  exact isBounded_range_of_norm_le fun i ↦
    (norm_sup_le_add (-x i) 0).trans <| by simpa using hC (x i) ⟨i, rfl⟩

/-- Bounded-family construction `mk U` commutes with binary suprema. -/
theorem mk_sup {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y))
    (hxy : Bornology.IsBounded (Set.range fun i : ι ↦ x i ⊔ y i) := isBounded_range_sup hx hy) :
    mk U (fun i : ι ↦ x i ⊔ y i) hxy = mk U x hx ⊔ mk U y hy := rfl

/-- Bounded-family construction `mk U` commutes with binary infima. -/
theorem mk_inf {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y))
    (hxy : Bornology.IsBounded (Set.range fun i : ι ↦ x i ⊓ y i) := isBounded_range_inf hx hy) :
    mk U (fun i : ι ↦ x i ⊓ y i) hxy = mk U x hx ⊓ mk U y hy := rfl

/-- Bounded-family construction `mk U` commutes with lattice absolute value `|·|`. -/
theorem mk_abs {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (habs : Bornology.IsBounded (Set.range fun i : ι ↦ |x i|) := isBounded_range_abs hx) :
    mk U (fun i : ι ↦ |x i|) habs = |mk U x hx| := by
  rw [mk_def, mk_def, ← ofLp_abs]
  exact congrArg (ofLp U) (lp.ext rfl)

/-- Bounded-family construction `mk U` commutes with positive parts `(·)⁺`. -/
theorem mk_posPart {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hpos : Bornology.IsBounded (Set.range fun i : ι ↦ (x i)⁺) := isBounded_range_posPart hx) :
    mk U (fun i : ι ↦ (x i)⁺) hpos = (mk U x hx)⁺ := by
  rw [mk_def, mk_def, ← ofLp_posPart]
  exact congrArg (ofLp U) (lp.ext rfl)

/-- Bounded-family construction `mk U` commutes with negative parts `(·)⁻`. -/
theorem mk_negPart {x : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hneg : Bornology.IsBounded (Set.range fun i : ι ↦ (x i)⁻) := isBounded_range_negPart hx) :
    mk U (fun i : ι ↦ (x i)⁻) hneg = (mk U x hx)⁻ := by
  rw [mk_def, mk_def, ← ofLp_negPart]
  exact congrArg (ofLp U) (lp.ext rfl)

/-- The diagonal embedding `const U` preserves binary suprema. -/
@[simp, grind =]
theorem const_sup (a b : E) : const U (a ⊔ b) = const U a ⊔ const U b := by
  rw [const_def, const_def, const_def, ← ofLp_sup]
  exact congrArg (ofLp U) (lp.ext rfl)

/-- The diagonal embedding `const U` preserves binary infima. -/
@[simp, grind =]
theorem const_inf (a b : E) : const U (a ⊓ b) = const U a ⊓ const U b := by
  rw [const_def, const_def, const_def, ← ofLp_inf]
  exact congrArg (ofLp U) (lp.ext rfl)

/-- The diagonal embedding `const U` preserves lattice absolute values `|·|`. -/
@[simp, grind =]
theorem const_abs (a : E) : const U |a| = |const U a| := by
  rw [const_def, const_def, ← ofLp_abs]
  exact congrArg (ofLp U) (lp.ext rfl)

/-- The diagonal embedding `const U` preserves positive parts `(·)⁺`. -/
@[simp, grind =]
theorem const_posPart (a : E) : const U a⁺ = (const U a)⁺ := by
  rw [posPart_def, posPart_def, const_sup, const_zero]

/-- The diagonal embedding `const U` preserves negative parts `(·)⁻`. -/
@[simp, grind =]
theorem const_negPart (a : E) : const U a⁻ = (const U a)⁻ := by
  rw [negPart_def, negPart_def, const_sup, const_neg, const_zero]

/-- The diagonal embedding `const U` is an order embedding: `const U a ≤ const U b ↔ a ≤ b`. -/
@[simp, grind =]
theorem const_le_const {a b : E} : const U a ≤ const U b ↔ a ≤ b := by
  rw [← left_eq_inf, ← left_eq_inf, ← const_inf, (const_injective U).eq_iff]

/-- If every coordinate of `x : lp (fun _ : ι ↦ E) ∞` is nonnegative, then `0 ≤ ofLp U x`. -/
theorem ofLp_nonneg_of_forall {x : lp (fun _ : ι ↦ E) ∞} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ofLp U x := by
  rw [← left_eq_inf]
  change ofLp U 0 = ofLp U 0 ⊓ ofLp U x
  rw [← ofLp_inf]
  congr 1
  ext i
  exact (inf_eq_left.mpr (hx i)).symm

/-- If every coordinate of a bounded family `x : ι → E` is nonnegative, then `0 ≤ mk U x hx`. -/
theorem mk_nonneg_of_forall {x : ι → E} (hbd : Bornology.IsBounded (Set.range x))
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ mk U x hbd :=
  ofLp_nonneg_of_forall U hx

/-- An element `u : BanachUltrapower U E` is nonnegative if and only if it has an everywhere
nonnegative representative in `lp (fun _ : ι ↦ E) ∞`. -/
theorem nonneg_iff_exists_nonneg {u : BanachUltrapower U E} :
    0 ≤ u ↔ ∃ x : lp (fun _ : ι ↦ E) ∞, (∀ i, 0 ≤ x i) ∧ u = ofLp U x := by
  constructor
  · intro hu
    induction u using induction_on U with | h x =>
    refine ⟨x⁺, fun i ↦ posPart_nonneg (x i), ?_⟩
    rw [ofLp_posPart, posPart_eq_self.mpr hu]
  · rintro ⟨x, hx, rfl⟩
    exact ofLp_nonneg_of_forall U hx

/-- `0 ≤ ofLp U x` holds if and only if the norms of the coordinatewise negative parts `(x i)⁻`
tend to `0` along `U`. -/
theorem nonneg_ofLp_iff_tendsto_negPart {x : lp (fun _ : ι ↦ E) ∞} :
    0 ≤ ofLp U x ↔ Tendsto (fun i : ι ↦ ‖(x i)⁻‖) (U : Filter ι) (𝓝 0) := by
  rw [← negPart_eq_zero, ← ofLp_negPart, ofLp_eq_zero_iff]
  rfl

/-- `0 ≤ mk U x hx` holds if and only if `‖(x i)⁻‖ → 0` along `U`. -/
theorem nonneg_mk_iff_tendsto_negPart {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    0 ≤ mk U x hx ↔ Tendsto (fun i : ι ↦ ‖(x i)⁻‖) (U : Filter ι) (𝓝 0) :=
  nonneg_ofLp_iff_tendsto_negPart U

/-- If `∀ᶠ i in U, 0 ≤ x i`, then `0 ≤ mk U x hx`. -/
theorem mk_nonneg_of_eventually {x : ι → E} (hbd : Bornology.IsBounded (Set.range x))
    (hx : ∀ᶠ i in (U : Filter ι), 0 ≤ x i) : 0 ≤ mk U x hbd := by
  rw [nonneg_mk_iff_tendsto_negPart]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx] with i hi
  rw [negPart_eq_zero.mpr hi, norm_zero]

/-- If `∀ i, x i ≤ y i`, then `ofLp U x ≤ ofLp U y`. -/
theorem ofLp_le_ofLp_of_forall {x y : lp (fun _ : ι ↦ E) ∞} (hxy : ∀ i, x i ≤ y i) :
    ofLp U x ≤ ofLp U y := by
  rw [← sub_nonneg, ← map_sub]
  exact ofLp_nonneg_of_forall U fun i ↦ sub_nonneg.mpr (hxy i)

/-- `ofLp U x ≤ ofLp U y` holds if and only if `‖(y i - x i)⁻‖ → 0` along `U`. -/
theorem ofLp_le_ofLp_iff_tendsto_negPart_sub {x y : lp (fun _ : ι ↦ E) ∞} :
    ofLp U x ≤ ofLp U y ↔ Tendsto (fun i : ι ↦ ‖(y i - x i)⁻‖) (U : Filter ι) (𝓝 0) := by
  rw [← sub_nonneg, ← map_sub, nonneg_ofLp_iff_tendsto_negPart]
  rfl

/-- If `∀ i, x i ≤ y i`, then `mk U x hx ≤ mk U y hy`. -/
theorem mk_le_mk_of_forall {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y)) (hxy : ∀ i, x i ≤ y i) :
    mk U x hx ≤ mk U y hy :=
  ofLp_le_ofLp_of_forall U hxy

/-- If `∀ᶠ i in U, x i ≤ y i`, then `mk U x hx ≤ mk U y hy`. -/
theorem mk_le_mk_of_eventually_le {x y : ι → E} (hx : Bornology.IsBounded (Set.range x))
    (hy : Bornology.IsBounded (Set.range y)) (hxy : ∀ᶠ i in (U : Filter ι), x i ≤ y i) :
    mk U x hx ≤ mk U y hy := by
  have hyx : Bornology.IsBounded (Set.range fun i : ι ↦ y i - x i) := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
    obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy
    exact isBounded_range_of_norm_le fun i ↦
      (norm_sub_le (y i) (x i)).trans (add_le_add (hCy (y i) ⟨i, rfl⟩) (hCx (x i) ⟨i, rfl⟩))
  rw [← sub_nonneg, ← mk_sub U hy hx hyx]
  exact mk_nonneg_of_eventually U hyx (hxy.mono fun _ hi ↦ sub_nonneg.mpr hi)

/-- `‖|u|‖ = ‖u‖` in `BanachUltrapower U E`. -/
theorem norm_abs (u : BanachUltrapower U E) : ‖|u|‖ = ‖u‖ :=
  induction_on U u fun x ↦ by
    rw [← ofLp_abs]
    refine tendsto_nhds_unique (tendsto_norm_ofLp U |x|) ?_
    simpa only [lp.abs_apply, norm_abs_eq_norm] using tendsto_norm_ofLp U x

/-- Solid norm instance on `BanachUltrapower U E`, making `BanachUltrapower U E` a normed
lattice-ordered group (and Banach lattice when `E` is complete). -/
instance instHasSolidNorm : HasSolidNorm (BanachUltrapower U E) where
  solid u v huv := by
    induction u using induction_on U with | h x =>
    induction v using induction_on U with | h y =>
    have hnonneg : 0 ≤ ofLp U (|y| - |x|) := by
      rw [map_sub, ofLp_abs, ofLp_abs, sub_nonneg]
      exact huv
    obtain ⟨z, hz, hz_eq⟩ := (nonneg_iff_exists_nonneg U).mp hnonneg
    have hy_eq : ofLp U |y| = ofLp U (|x| + z) := by
      rw [map_add, ← hz_eq, map_sub, add_sub_cancel]
    have hle_i : ∀ i : ι, ‖x i‖ ≤ ‖(|x| + z) i‖ := fun i ↦ by
      rw [← norm_abs_eq_norm (x i)]
      refine norm_le_norm_of_nonneg_of_le (abs_nonneg (x i)) ?_
      change |x i| ≤ |x i| + z i
      exact le_add_of_nonneg_right (hz i)
    have hnorm_le : ‖ofLp U x‖ ≤ ‖ofLp U (|x| + z)‖ :=
      le_of_tendsto_of_tendsto (tendsto_norm_ofLp U x) (tendsto_norm_ofLp U (|x| + z))
        (Filter.Eventually.of_forall hle_i)
    calc ‖ofLp U x‖ ≤ ‖ofLp U (|x| + z)‖ := hnorm_le
      _ = ‖ofLp U |y|‖ := by rw [hy_eq]
      _ = ‖|ofLp U y|‖ := by rw [ofLp_abs]
      _ = ‖ofLp U y‖ := norm_abs U (ofLp U y)

end LatticeStructure

section ScalarMonotonicity

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] (U : Ultrafilter ι)

/-- Nonnegative real scalar monotonicity (`PosSMulMono`) on `BanachUltrapower U E`. -/
instance instPosSMulMono [PosSMulMono ℝ E] : PosSMulMono ℝ (BanachUltrapower U E) where
  smul_le_smul_of_nonneg_left c hc u v huv := by
    rw [← sub_nonneg] at huv ⊢
    obtain ⟨z, hz, hz_eq⟩ := (nonneg_iff_exists_nonneg U).mp huv
    rw [← smul_sub, hz_eq, ← ofLp_smul]
    exact ofLp_nonneg_of_forall U fun i ↦ smul_nonneg hc (hz i)

/-- Real scalar monotonicity on nonnegative elements (`SMulPosMono`) on `BanachUltrapower U E`. -/
instance instSMulPosMono [SMulPosMono ℝ E] : SMulPosMono ℝ (BanachUltrapower U E) where
  smul_le_smul_of_nonneg_right u hu a b hab := by
    obtain ⟨z, hz, rfl⟩ := (nonneg_iff_exists_nonneg U).mp hu
    rw [← ofLp_smul, ← ofLp_smul]
    exact ofLp_le_ofLp_of_forall U fun i ↦ smul_le_smul_of_nonneg_right hab (hz i)

end ScalarMonotonicity

section AMALInheritance

variable {ι E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] (U : Ultrafilter ι)

/-- Banach ultrapowers preserve abstract `M`-norms (`HasAMNorm`). -/
instance instHasAMNorm [HasAMNorm E] : HasAMNorm (BanachUltrapower U E) where
  norm_sup_eq_max u v hu hv := by
    obtain ⟨x, hx, rfl⟩ := (nonneg_iff_exists_nonneg U).mp hu
    obtain ⟨y, hy, rfl⟩ := (nonneg_iff_exists_nonneg U).mp hv
    rw [← ofLp_sup]
    have hsup : Tendsto (fun i : ι ↦ max ‖x i‖ ‖y i‖) (U : Filter ι)
        (𝓝 (max ‖ofLp U x‖ ‖ofLp U y‖)) :=
      (tendsto_norm_ofLp U x).max (tendsto_norm_ofLp U y)
    have hcongr : Tendsto (fun i : ι ↦ ‖(x ⊔ y) i‖) (U : Filter ι)
        (𝓝 (max ‖ofLp U x‖ ‖ofLp U y‖)) :=
      hsup.congr fun i ↦ by
        rw [lp.sup_apply, HasAMNorm.norm_sup_eq_max (hx i) (hy i)]
    exact tendsto_nhds_unique (tendsto_norm_ofLp U (x ⊔ y)) hcongr

/-- Banach ultrapowers preserve abstract `L`-norms (`HasALNorm`). -/
instance instHasALNorm [HasALNorm E] : HasALNorm (BanachUltrapower U E) where
  norm_add_eq_add u v hu hv := by
    obtain ⟨x, hx, rfl⟩ := (nonneg_iff_exists_nonneg U).mp hu
    obtain ⟨y, hy, rfl⟩ := (nonneg_iff_exists_nonneg U).mp hv
    rw [← map_add]
    have hadd : Tendsto (fun i : ι ↦ ‖x i‖ + ‖y i‖) (U : Filter ι)
        (𝓝 (‖ofLp U x‖ + ‖ofLp U y‖)) :=
      (tendsto_norm_ofLp U x).add (tendsto_norm_ofLp U y)
    have hcongr : Tendsto (fun i : ι ↦ ‖(x + y) i‖) (U : Filter ι)
        (𝓝 (‖ofLp U x‖ + ‖ofLp U y‖)) :=
      hadd.congr fun i ↦ by
        rw [FunLike.coe_add, Pi.add_apply, HasALNorm.norm_add_eq_add (hx i) (hy i)]
    exact tendsto_nhds_unique (tendsto_norm_ofLp U (x + y)) hcongr

end AMALInheritance

end BanachUltrapower

end
