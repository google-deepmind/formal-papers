module

public import Mathlib.Topology.Homotopy.Equiv

import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Reverse and Double Mapping Telescopes

Given a family of topological spaces $X_i$ indexed by $i \in \mathbb{Z}$ and continuous maps
$f_i : X_i \to X_{i+1}$, the *double mapping telescope* `TauCeti.DoubleMappingTelescope f` is
obtained from the disjoint union $\bigsqcup_{i \in \mathbb{Z}} (X_i \times I)$ by gluing
$(i, x, 1) \sim (i + 1, f_i(x), 0)$ for every $i \in \mathbb{Z}$ and $x \in X_i$. For any
$n \in \mathbb{Z}$, the *tail* `TauCeti.DoubleMappingTelescope.tail f n` is the ordinary mapping
telescope formed by the cylinders $i > n$.

Similarly, given continuous maps $f_i : X_i \to X_{i+1}$ for $i < 0$, the *reverse mapping
telescope* `TauCeti.ReverseMappingTelescope f` is obtained from
$\bigl(\bigsqcup_{i < 0} (X_i \times I)\bigr) \sqcup X_0$ by gluing
$(i, x, 1) \sim (i + 1, f_i(x), 0)$ for $i + 1 < 0$ and $(-1, x, 1) \sim f_{-1}(x) \in X_0$, with
distinguished base subspace `TauCeti.ReverseMappingTelescope.base f` (the image of $X_0$).

We prove that every double mapping telescope strongly deformation retracts onto each tail
$i > n$ (`TauCeti.DoubleMappingTelescope.isStrongDeformationRetract_tail`), and every reverse
mapping telescope strongly deformation retracts onto its base $X_0$
(`TauCeti.ReverseMappingTelescope.isStrongDeformationRetract_base`). In both cases, points in
each cylinder $i \le n$ (respectively $i < 0$) slide forward linearly through finitely many
subsequent cylinders until reaching the target subspace at time $1$, while points already in the
target remain stationary. Continuity of the resulting homotopy on the quotient telescope follows
by currying into $C(I, -)$, descending along the universal property of the quotient topology, and
evaluating against the compact unit interval $I$.

## Main declarations

* `TauCeti.IsStrongDeformationRetract`: canonical strong deformation retract predicate for a
  subset `A : Set Y`, together with `TauCeti.isStrongDeformationRetract_def`,
  `TauCeti.isStrongDeformationRetract_iff_exists_homotopy`, and
  `TauCeti.IsStrongDeformationRetract.nonempty_homotopyEquiv`.
* `TauCeti.DoubleMappingTelescope`, `TauCeti.DoubleMappingTelescope.mk`,
  `TauCeti.DoubleMappingTelescope.mk_glue`, `TauCeti.DoubleMappingTelescope.tail`,
  `TauCeti.DoubleMappingTelescope.deformationHomotopy`,
  `TauCeti.DoubleMappingTelescope.isStrongDeformationRetract_tail`,
  `TauCeti.DoubleMappingTelescope.nonempty_tailHomotopyEquiv`: double mapping telescope and strong
  deformation retraction onto any tail `i > n`.
* `TauCeti.ReverseMappingTelescope`, `TauCeti.ReverseMappingTelescope.mk`,
  `TauCeti.ReverseMappingTelescope.baseIncl`, `TauCeti.ReverseMappingTelescope.base`,
  `TauCeti.ReverseMappingTelescope.deformationHomotopy`,
  `TauCeti.ReverseMappingTelescope.isStrongDeformationRetract_base`,
  `TauCeti.ReverseMappingTelescope.nonempty_baseHomotopyEquiv`: reverse mapping telescope and
  strong deformation retraction onto the base subspace `X 0`.
* `TauCeti.isStrongDeformationRetract_reverseTelescopeBase_bool` and
  `TauCeti.not_isStrongDeformationRetract_singleton_bool`: `[Nontrivial]` positive and negative
  witnesses for `TauCeti.IsStrongDeformationRetract`.
-/

public section

noncomputable section

open Set Topology unitInterval
open scoped ContinuousMap

namespace TauCeti

/-! ### Strong deformation retracts -/

/-- A subset `A` of a topological space `Y` is a *strong deformation retract* of `Y` if there is a
continuous retraction `r : C(Y, A)` fixing `A` pointwise together with a homotopy from
`ContinuousMap.id Y` to `(ContinuousMap.subtypeVal A).comp r` relative to `A`. -/
def IsStrongDeformationRetract {Y : Type*} [TopologicalSpace Y] (A : Set Y) : Prop :=
  ∃ r : C(Y, A), (∀ a : A, r a = a) ∧
    Nonempty ((ContinuousMap.id Y).HomotopyRel ((ContinuousMap.subtypeVal A).comp r) A)

/-- Defining formula for `TauCeti.IsStrongDeformationRetract`. -/
theorem isStrongDeformationRetract_def {Y : Type*} [TopologicalSpace Y] (A : Set Y) :
    IsStrongDeformationRetract A ↔
      ∃ r : C(Y, A), (∀ a : A, r a = a) ∧
        Nonempty ((ContinuousMap.id Y).HomotopyRel ((ContinuousMap.subtypeVal A).comp r) A) :=
  Iff.rfl

/-- Characterization of `TauCeti.IsStrongDeformationRetract` via a continuous deformation homotopy
`H : C(I × Y, Y)` starting at the identity, ending inside `A`, and fixing `A` at all times. -/
theorem isStrongDeformationRetract_iff_exists_homotopy {Y : Type*} [TopologicalSpace Y]
    (A : Set Y) :
    IsStrongDeformationRetract A ↔
      ∃ H : C(I × Y, Y),
        (∀ y : Y, H (0, y) = y) ∧
        (∀ y : Y, H (1, y) ∈ A) ∧
        (∀ (t : I), ∀ y ∈ A, H (t, y) = y) := by
  constructor
  · rintro ⟨r, _, ⟨H⟩⟩
    refine ⟨H.toContinuousMap, fun y ↦ H.map_zero_left y, fun y ↦ ?_, fun t y hy ↦ H.eq_fst t hy⟩
    have h1 : H.toContinuousMap (1, y) = (r y : Y) := H.map_one_left y
    rw [h1]
    exact (r y).property
  · rintro ⟨H, h0, h1, hfix⟩
    exact exists_strong_deformation_retraction_of_homotopy H.continuous h0 h1 hfix

/-- Every strong deformation retract inclusion `A ↪ Y` is a homotopy equivalence. -/
theorem IsStrongDeformationRetract.nonempty_homotopyEquiv {Y : Type*} [TopologicalSpace Y]
    {A : Set Y} (h : IsStrongDeformationRetract A) : Nonempty (A ≃ₕ Y) := by
  rcases h with ⟨r, hr, ⟨H⟩⟩
  exact ⟨ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (ContinuousMap.subtypeVal A) r hr ⟨H.toHomotopy.symm⟩⟩

/-! ### Auxiliary linear time reparametrization -/

private def telescopeTimeParam (K : ℕ) (t s : I) : ℝ :=
  (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * ((K : ℝ) + 1)

private theorem continuous_telescopeTimeParam (K : ℕ) {α : Type*} [TopologicalSpace α]
    {ft fs : α → I} (hft : Continuous ft) (hfs : Continuous fs) :
    Continuous (fun a ↦ telescopeTimeParam K (ft a) (fs a)) :=
  ((continuous_const.sub (continuous_subtypeVal.comp hfs)).mul
    (continuous_subtypeVal.comp hft)).add
    ((continuous_subtypeVal.comp hfs).mul continuous_const)

/-! ### Double mapping telescope -/

section DoubleTelescope

variable {X : ℤ → Type*} [∀ i, TopologicalSpace (X i)]

/-- The disjoint union of cylinders `X i × I` over all integers `i : ℤ`. -/
abbrev DoubleTelescopePre (X : ℤ → Type*) : Type _ :=
  Σ i : ℤ, X i × I

/-- The gluing equivalence relation for the double mapping telescope, identifying `(i, x, 1)` with
`(i + 1, f i x, 0)`. -/
def DoubleTelescopeSetoid (f : ∀ i : ℤ, C(X i, X (i + 1))) : Setoid (DoubleTelescopePre X) where
  r := Relation.EqvGen fun a b ↦
    ∃ (i : ℤ) (x : X i), a = ⟨i, (x, 1)⟩ ∧ b = ⟨i + 1, (f i x, 0)⟩
  iseqv := Relation.EqvGen.equivalence _

/-- The double mapping telescope of a bi-infinite sequence of continuous maps
`f i : C(X i, X (i + 1))` (`i : ℤ`). -/
def DoubleMappingTelescope (f : ∀ i : ℤ, C(X i, X (i + 1))) : Type _ :=
  Quotient (DoubleTelescopeSetoid f)

namespace DoubleMappingTelescope

/-- Quotient topology on `DoubleMappingTelescope f`. -/
@[no_expose] instance instTopologicalSpace (f : ∀ i : ℤ, C(X i, X (i + 1))) :
    TopologicalSpace (DoubleMappingTelescope f) :=
  inferInstanceAs (TopologicalSpace (Quotient (DoubleTelescopeSetoid f)))

/-- Canonical quotient map from the disjoint union of cylinders into `DoubleMappingTelescope f`. -/
def mk (f : ∀ i : ℤ, C(X i, X (i + 1))) : C(DoubleTelescopePre X, DoubleMappingTelescope f) :=
  ⟨Quotient.mk (DoubleTelescopeSetoid f), continuous_quot_mk⟩

/-- `DoubleMappingTelescope.mk f` is a quotient map. -/
theorem isQuotientMap_mk (f : ∀ i : ℤ, C(X i, X (i + 1))) : IsQuotientMap (mk f) :=
  isQuotientMap_quot_mk

/-- Surjectivity of `DoubleMappingTelescope.mk f`. -/
theorem mk_surjective (f : ∀ i : ℤ, C(X i, X (i + 1))) : Function.Surjective (mk f) :=
  Quotient.mk_surjective

/-- The cylinder gluing relation `(i, x, 1) ~ (i + 1, f i x, 0)` in `DoubleMappingTelescope f`. -/
theorem mk_glue (f : ∀ i : ℤ, C(X i, X (i + 1))) (i : ℤ) (x : X i) :
    mk f ⟨i, (x, 1)⟩ = mk f ⟨i + 1, (f i x, 0)⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, x, rfl, rfl⟩)

/-- The ordinary mapping telescope tail formed by the cylinders `i > n`. -/
def tail (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) : Set (DoubleMappingTelescope f) :=
  {z | ∃ (i : ℤ) (_ : n < i) (x : X i) (t : I), z = mk f ⟨i, (x, t)⟩}

/-- Membership characterization for `DoubleMappingTelescope.tail f n`. -/
@[simp, grind =]
theorem mem_tail_iff (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) (z : DoubleMappingTelescope f) :
    z ∈ tail f n ↔ ∃ (i : ℤ) (_ : n < i) (x : X i) (t : I), z = mk f ⟨i, (x, t)⟩ :=
  Iff.rfl

private def forwardPath (f : ∀ i : ℤ, C(X i, X (i + 1))) :
    ℕ → ∀ i : ℤ, X i → ℝ → DoubleMappingTelescope f
  | 0, i, x, r => mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
  | K + 1, i, x, r =>
      if r ≤ 1 then mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
      else forwardPath f K (i + 1) (f i x) (r - 1)

private theorem forwardPath_nonpos (f : ∀ i : ℤ, C(X i, X (i + 1))) (K : ℕ) (i : ℤ) (x : X i)
    {r : ℝ} (hr : r ≤ 0) :
    forwardPath f K i x r = mk f ⟨i, (x, 0)⟩ := by
  cases K with
  | zero =>
    simp only [forwardPath, projIcc_of_le_left zero_le_one hr]
    rfl
  | succ K =>
    simp only [forwardPath, ite_eq_left_of_eq_true _ _ (eq_true (by linarith : r ≤ 1)),
      projIcc_of_le_left zero_le_one hr]
    rfl

private theorem forwardPath_coe_unitInterval (f : ∀ i : ℤ, C(X i, X (i + 1))) (K : ℕ) (i : ℤ)
    (x : X i) (t : I) :
    forwardPath f K i x (t : ℝ) = mk f ⟨i, (x, t)⟩ := by
  cases K with
  | zero => simp only [forwardPath, projIcc_val]
  | succ K =>
    simp only [forwardPath, ite_eq_left_of_eq_true _ _ (eq_true t.property.2), projIcc_val]

private theorem continuous_forwardPath (f : ∀ i : ℤ, C(X i, X (i + 1))) (K : ℕ) (i : ℤ) :
    Continuous (fun p : X i × ℝ ↦ forwardPath f K i p.1 p.2) := by
  induction K generalizing i with
  | zero =>
    exact (mk f).continuous.comp
      (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  | succ K ih =>
    simp only [forwardPath]
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_
    · exact (mk f).continuous.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
    · exact (ih (i + 1)).comp
        (((f i).continuous.comp continuous_fst).prodMk (continuous_snd.sub continuous_const))
    · intro p hp
      rw [hp, sub_self, forwardPath_nonpos f K (i + 1) (f i p.1) le_rfl]
      have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
      rw [h1]
      exact mk_glue f i p.1

private theorem forwardPath_succ_add_one (f : ∀ i : ℤ, C(X i, X (i + 1))) (K : ℕ) (i : ℤ)
    (x : X i) {r : ℝ} (hr : 0 ≤ r) :
    forwardPath f (K + 1) i x (r + 1) = forwardPath f K (i + 1) (f i x) r := by
  simp only [forwardPath]
  split_ifs with h
  · have hr0 : r = 0 := by linarith
    subst hr0
    rw [zero_add, forwardPath_nonpos f K (i + 1) (f i x) le_rfl]
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
    rw [h1]
    exact mk_glue f i x
  · rw [add_sub_cancel_right]

private theorem forwardPath_at_succ_nat (f : ∀ i : ℤ, C(X i, X (i + 1))) (K : ℕ) (i j : ℤ)
    (hj : j = i + K) (x : X i) :
    ∃ y : X j, forwardPath f K i x ((K : ℝ) + 1) = mk f ⟨j, (y, 1)⟩ := by
  induction K generalizing i with
  | zero =>
    have hij : j = i := by omega
    subst hij
    refine ⟨x, ?_⟩
    simp only [forwardPath, Nat.cast_zero, zero_add]
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
    rw [h1]
  | succ K ih =>
    have hcast : ((K + 1 : ℕ) : ℝ) + 1 = ((K : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, forwardPath_succ_add_one f K i x (by positivity)]
    exact ih (i + 1) (by omega) (f i x)

private def cylinderHomotopy (f : ∀ i : ℤ, C(X i, X (i + 1))) (n i : ℤ) :
    C((X i × I) × I, DoubleMappingTelescope f) :=
  if _ : i ≤ n then
    let K := (n - i).toNat
    ⟨fun p ↦ forwardPath f K i p.1.1 (telescopeTimeParam K p.1.2 p.2),
      (continuous_forwardPath f K i).comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_telescopeTimeParam K (continuous_snd.comp continuous_fst) continuous_snd))⟩
  else
    ⟨fun p ↦ mk f ⟨i, p.1⟩,
      (mk f).continuous.comp (continuous_sigmaMk.comp continuous_fst)⟩

private def preHomotopyCurried (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) :
    C(DoubleTelescopePre X, C(I, DoubleMappingTelescope f)) where
  toFun p := (cylinderHomotopy f n p.1).curry p.2
  continuous_toFun := continuous_sigma fun i ↦ (cylinderHomotopy f n i).curry.continuous

private theorem preHomotopyCurried_respects_rel (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ)
    (a b : DoubleTelescopePre X) (hab : (DoubleTelescopeSetoid f).r a b) :
    preHomotopyCurried f n a = preHomotopyCurried f n b := by
  induction hab with
  | rel _ _ hxy =>
    rcases hxy with ⟨i, pt, rfl, rfl⟩
    ext s
    change cylinderHomotopy f n i ((pt, 1), s) = cylinderHomotopy f n (i + 1) ((f i pt, 0), s)
    simp only [cylinderHomotopy]
    by_cases hi : i < n
    · have hi_le : i ≤ n := by omega
      have hi1_le : i + 1 ≤ n := by omega
      rw [dite_eq_left_of_eq_true (eq_true hi_le),
        dite_eq_left_of_eq_true (eq_true hi1_le)]
      simp only [ContinuousMap.coe_mk, telescopeTimeParam, Icc.coe_one, mul_one,
        Icc.coe_zero, mul_zero, zero_add]
      set K1 := (n - (i + 1)).toNat
      have hK : (n - i).toNat = K1 + 1 := by omega
      rw [hK]
      have h_arith :
          (1 - (s : ℝ)) + (s : ℝ) * (((K1 + 1 : ℕ) : ℝ) + 1) = (s : ℝ) * ((K1 : ℝ) + 1) + 1 := by
        push_cast; ring
      rw [h_arith]
      exact forwardPath_succ_add_one f K1 i pt (mul_nonneg s.property.1 (by positivity))
    · by_cases h_eq : i = n
      · subst h_eq
        rw [dite_eq_left_of_eq_true (eq_true le_rfl),
          dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i + 1 ≤ i)))]
        simp only [sub_self, Int.toNat_zero, ContinuousMap.coe_mk, telescopeTimeParam,
          Icc.coe_one, mul_one, Nat.cast_zero, zero_add]
        have h1 : (1 - (s : ℝ)) + (s : ℝ) = ((1 : I) : ℝ) := by
          simp only [sub_add_cancel, Icc.coe_one]
        rw [h1, forwardPath_coe_unitInterval f 0 i pt 1]
        exact mk_glue f i pt
      · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i ≤ n))),
          dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i + 1 ≤ n)))]
        exact mk_glue f i pt
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def homotopyCurried (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) :
    C(DoubleMappingTelescope f, C(I, DoubleMappingTelescope f)) where
  toFun := Quotient.lift (preHomotopyCurried f n) (preHomotopyCurried_respects_rel f n)
  continuous_toFun :=
    (preHomotopyCurried f n).continuous.quotient_lift (preHomotopyCurried_respects_rel f n)

/-- Explicit continuous deformation homotopy `I × DoubleMappingTelescope f →
DoubleMappingTelescope f` pushing every cylinder `i ≤ n` into the tail `i > n` while fixing the
tail pointwise. -/
def deformationHomotopy (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) :
    C(I × DoubleMappingTelescope f, DoubleMappingTelescope f) where
  toFun p := homotopyCurried f n p.2 p.1
  continuous_toFun :=
    continuous_eval.comp (((homotopyCurried f n).continuous.comp continuous_snd).prodMk
      continuous_fst)

/-- At time `0`, the double mapping telescope deformation homotopy is the identity. -/
@[simp, grind =]
theorem deformationHomotopy_zero (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ)
    (z : DoubleMappingTelescope f) :
    deformationHomotopy f n (0, z) = z := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := mk_surjective f z
  change cylinderHomotopy f n i ((x, t), 0) = mk f ⟨i, (x, t)⟩
  simp only [cylinderHomotopy]
  split_ifs with hi
  · simp only [ContinuousMap.coe_mk, telescopeTimeParam, Icc.coe_zero, sub_zero, one_mul,
      zero_mul, add_zero]
    exact forwardPath_coe_unitInterval f (n - i).toNat i x t
  · rfl

/-- At time `1`, the deformation homotopy of a double mapping telescope lands in `tail f n`. -/
theorem deformationHomotopy_one_mem_tail (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ)
    (z : DoubleMappingTelescope f) :
    deformationHomotopy f n (1, z) ∈ tail f n := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := mk_surjective f z
  change cylinderHomotopy f n i ((x, t), 1) ∈ tail f n
  simp only [cylinderHomotopy]
  split_ifs with hi
  · simp only [ContinuousMap.coe_mk, telescopeTimeParam, Icc.coe_one, sub_self, zero_mul,
      one_mul, zero_add]
    obtain ⟨y, hy⟩ := forwardPath_at_succ_nat f (n - i).toNat i n (by omega) x
    rw [hy, mk_glue f n y]
    exact ⟨n + 1, by omega, f n y, 0, rfl⟩
  · exact ⟨i, by omega, x, t, rfl⟩

/-- The double mapping telescope deformation homotopy fixes every point of `tail f n` pointwise. -/
@[simp, grind =]
theorem deformationHomotopy_of_mem_tail (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ)
    (s : I) {z : DoubleMappingTelescope f} (hz : z ∈ tail f n) :
    deformationHomotopy f n (s, z) = z := by
  rcases hz with ⟨i, hi, x, t, rfl⟩
  change cylinderHomotopy f n i ((x, t), s) = mk f ⟨i, (x, t)⟩
  simp only [cylinderHomotopy, dite_eq_right_of_eq_false (eq_false (by omega : ¬ (i ≤ n)))]
  rfl

/-- Every double mapping telescope strongly deformation retracts onto each ordinary mapping
telescope tail `DoubleMappingTelescope.tail f n` (`i > n`). -/
theorem isStrongDeformationRetract_tail (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) :
    IsStrongDeformationRetract (tail f n) :=
  (isStrongDeformationRetract_iff_exists_homotopy _).2
    ⟨deformationHomotopy f n,
      deformationHomotopy_zero f n,
      deformationHomotopy_one_mem_tail f n,
      fun s _ hz ↦ deformationHomotopy_of_mem_tail f n s hz⟩

/-- Every double mapping telescope is homotopy equivalent to each of its tails `i > n`. -/
theorem nonempty_tailHomotopyEquiv (f : ∀ i : ℤ, C(X i, X (i + 1))) (n : ℤ) :
    Nonempty (tail f n ≃ₕ DoubleMappingTelescope f) :=
  (isStrongDeformationRetract_tail f n).nonempty_homotopyEquiv

end DoubleMappingTelescope

end DoubleTelescope

/-! ### Reverse mapping telescope -/

section ReverseTelescope

variable {X : ℤ → Type*} [∀ i, TopologicalSpace (X i)]

/-- The disjoint union of negative cylinders `X i × I` (`i < 0`) together with the base `X 0`. -/
abbrev ReverseTelescopePre (X : ℤ → Type*) : Type _ :=
  (Σ i : {i : ℤ // i < 0}, X i.val × I) ⊕ X 0

/-- The gluing equivalence relation for the reverse mapping telescope, identifying `(i, x, 1)` with
`(i + 1, f i x, 0)` for `i + 1 < 0` and `(-1, x, 1)` with `f (-1) x ∈ X 0`. -/
def ReverseTelescopeSetoid (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    Setoid (ReverseTelescopePre X) where
  r := Relation.EqvGen fun a b ↦
    (∃ (i : ℤ) (hi : i + 1 < 0) (x : X i),
      a = Sum.inl ⟨⟨i, by omega⟩, (x, 1)⟩ ∧
      b = Sum.inl ⟨⟨i + 1, hi⟩, (f i (by omega) x, 0)⟩) ∨
    (∃ (x : X (-1)),
      a = Sum.inl ⟨⟨-1, by omega⟩, (x, 1)⟩ ∧
      b = Sum.inr (cast (congrArg X (by omega : (-1 : ℤ) + 1 = 0)) (f (-1) (by omega) x)))
  iseqv := Relation.EqvGen.equivalence _

/-- The reverse mapping telescope obtained by gluing the mapping cylinders of
`f i : C(X i, X (i + 1))` (`i < 0`) onto the base space `X 0`. -/
def ReverseMappingTelescope (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) : Type _ :=
  Quotient (ReverseTelescopeSetoid f)

namespace ReverseMappingTelescope

/-- Quotient topology on `ReverseMappingTelescope f`. -/
@[no_expose] instance instTopologicalSpace (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    TopologicalSpace (ReverseMappingTelescope f) :=
  inferInstanceAs (TopologicalSpace (Quotient (ReverseTelescopeSetoid f)))

/-- Canonical quotient map into `ReverseMappingTelescope f`. -/
def mk (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    C(ReverseTelescopePre X, ReverseMappingTelescope f) :=
  ⟨Quotient.mk (ReverseTelescopeSetoid f), continuous_quot_mk⟩

/-- `ReverseMappingTelescope.mk f` is a quotient map. -/
theorem isQuotientMap_mk (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) : IsQuotientMap (mk f) :=
  isQuotientMap_quot_mk

/-- Surjectivity of `ReverseMappingTelescope.mk f`. -/
theorem mk_surjective (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) : Function.Surjective (mk f) :=
  Quotient.mk_surjective

/-- Gluing relation between consecutive negative cylinders `i` and `i + 1` (`i + 1 < 0`). -/
theorem mk_glue_neg (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1)))
    (i : ℤ) (hi : i + 1 < 0) (x : X i) :
    mk f (Sum.inl ⟨⟨i, by omega⟩, (x, 1)⟩) =
      mk f (Sum.inl ⟨⟨i + 1, hi⟩, (f i (by omega) x, 0)⟩) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨i, hi, x, rfl, rfl⟩))

/-- Gluing relation attaching the `-1`-cylinder to the base space `X 0`. -/
theorem mk_glue_base (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (x : X (-1)) :
    mk f (Sum.inl ⟨⟨-1, by omega⟩, (x, 1)⟩) =
      mk f (Sum.inr (cast (congrArg X (by omega : (-1 : ℤ) + 1 = 0)) (f (-1) (by omega) x))) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨x, rfl, rfl⟩))

/-- The canonical inclusion of the base space `X 0` into `ReverseMappingTelescope f`. -/
def baseIncl (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) : C(X 0, ReverseMappingTelescope f) :=
  (mk f).comp ⟨Sum.inr, continuous_inr⟩

/-- The image of `X 0` inside `ReverseMappingTelescope f`. -/
def base (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) : Set (ReverseMappingTelescope f) :=
  Set.range (baseIncl f)

/-- Membership characterization for `ReverseMappingTelescope.base f`. -/
@[simp, grind =]
theorem mem_base_iff (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (z : ReverseMappingTelescope f) :
    z ∈ base f ↔ ∃ x : X 0, mk f (Sum.inr x) = z :=
  Iff.rfl

private def forwardPath (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    ∀ (K : ℕ) (i : ℤ), i + K < 0 → X i → ℝ → ReverseMappingTelescope f
  | 0, i, hi, x, r =>
      mk f (Sum.inl ⟨⟨i, by omega⟩, (x, projIcc 0 1 zero_le_one r)⟩)
  | K + 1, i, hi, x, r =>
      if r ≤ 1 then
        mk f (Sum.inl ⟨⟨i, by omega⟩, (x, projIcc 0 1 zero_le_one r)⟩)
      else
        forwardPath f K (i + 1) (by omega) (f i (by omega) x) (r - 1)

private theorem forwardPath_nonpos (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (K : ℕ) (i : ℤ)
    (hi : i + K < 0) (x : X i) {r : ℝ} (hr : r ≤ 0) :
    forwardPath f K i hi x r = mk f (Sum.inl ⟨⟨i, by omega⟩, (x, 0)⟩) := by
  cases K with
  | zero =>
    simp only [forwardPath, projIcc_of_le_left zero_le_one hr]
    rfl
  | succ K =>
    simp only [forwardPath, ite_eq_left_of_eq_true _ _ (eq_true (by linarith : r ≤ 1)),
      projIcc_of_le_left zero_le_one hr]
    rfl

private theorem forwardPath_coe_unitInterval (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (K : ℕ)
    (i : ℤ) (hi : i + K < 0) (x : X i) (t : I) :
    forwardPath f K i hi x (t : ℝ) = mk f (Sum.inl ⟨⟨i, by omega⟩, (x, t)⟩) := by
  cases K with
  | zero => simp only [forwardPath, projIcc_val]
  | succ K =>
    simp only [forwardPath, ite_eq_left_of_eq_true _ _ (eq_true t.property.2), projIcc_val]

private theorem continuous_forwardPath (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (K : ℕ) (i : ℤ)
    (hi : i + K < 0) :
    Continuous (fun p : X i × ℝ ↦ forwardPath f K i hi p.1 p.2) := by
  induction K generalizing i with
  | zero =>
    exact (mk f).continuous.comp (continuous_inl.comp
      (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))))
  | succ K ih =>
    simp only [forwardPath]
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_
    · exact (mk f).continuous.comp (continuous_inl.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))))
    · exact (ih (i + 1) (by omega)).comp
        (((f i (by omega)).continuous.comp continuous_fst).prodMk
          (continuous_snd.sub continuous_const))
    · intro p hp
      rw [hp, sub_self, forwardPath_nonpos f K (i + 1) (by omega) (f i (by omega) p.1) le_rfl]
      have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
      rw [h1]
      exact mk_glue_neg f i (by omega) p.1

private theorem forwardPath_succ_add_one (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (K : ℕ) (i : ℤ)
    (hi : i + (K + 1) < 0) (x : X i) {r : ℝ} (hr : 0 ≤ r) :
    forwardPath f (K + 1) i hi x (r + 1) =
      forwardPath f K (i + 1) (by omega) (f i (by omega) x) r := by
  simp only [forwardPath]
  split_ifs with h
  · have hr0 : r = 0 := by linarith
    subst hr0
    rw [zero_add, forwardPath_nonpos f K (i + 1) (by omega) (f i (by omega) x) le_rfl]
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
    rw [h1]
    exact mk_glue_neg f i (by omega) x
  · rw [add_sub_cancel_right]

private theorem forwardPath_at_succ_nat (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (K : ℕ) (i j : ℤ)
    (hi : i + K < 0) (hj : j = i + K) (hj0 : j < 0) (x : X i) :
    ∃ y : X j, forwardPath f K i hi x ((K : ℝ) + 1) = mk f (Sum.inl ⟨⟨j, hj0⟩, (y, 1)⟩) := by
  induction K generalizing i with
  | zero =>
    have hij : j = i := by omega
    subst hij
    refine ⟨x, ?_⟩
    simp only [forwardPath, Nat.cast_zero, zero_add]
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
    rw [h1]
  | succ K ih =>
    have hcast : ((K + 1 : ℕ) : ℝ) + 1 = ((K : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, forwardPath_succ_add_one f K i hi x (by positivity)]
    exact ih (i + 1) (by omega) (by omega) (f i (by omega) x)

private def cylinderHomotopy (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) (i : {i : ℤ // i < 0}) :
    C((X i.val × I) × I, ReverseMappingTelescope f) :=
  let K := (-1 - i.val).toNat
  have hiK : i.val + K < 0 := by omega
  ⟨fun p ↦ forwardPath f K i.val hiK p.1.1 (telescopeTimeParam K p.1.2 p.2),
    (continuous_forwardPath f K i.val hiK).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_telescopeTimeParam K (continuous_snd.comp continuous_fst) continuous_snd))⟩

private def baseHomotopy (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    C(X 0 × I, ReverseMappingTelescope f) where
  toFun p := mk f (Sum.inr p.1)
  continuous_toFun := (mk f).continuous.comp (continuous_inr.comp continuous_fst)

private def preHomotopyCurried (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    C(ReverseTelescopePre X, C(I, ReverseMappingTelescope f)) where
  toFun := Sum.elim
    (fun p ↦ (cylinderHomotopy f p.1).curry p.2)
    (fun x ↦ (baseHomotopy f).curry x)
  continuous_toFun :=
    (continuous_sigma fun i ↦ (cylinderHomotopy f i).curry.continuous).sumElim
      (baseHomotopy f).curry.continuous

private theorem preHomotopyCurried_respects_rel (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1)))
    (a b : ReverseTelescopePre X) (hab : (ReverseTelescopeSetoid f).r a b) :
    preHomotopyCurried f a = preHomotopyCurried f b := by
  induction hab with
  | rel _ _ hxy =>
    rcases hxy with ⟨i, hi1, pt, rfl, rfl⟩ | ⟨pt, rfl, rfl⟩
    · ext s
      change cylinderHomotopy f ⟨i, by omega⟩ ((pt, 1), s) =
        cylinderHomotopy f ⟨i + 1, hi1⟩ ((f i (by omega) pt, 0), s)
      simp only [cylinderHomotopy, ContinuousMap.coe_mk, telescopeTimeParam,
        Icc.coe_one, mul_one, Icc.coe_zero, mul_zero, zero_add]
      set K1 := (-1 - (i + 1)).toNat
      have hK : (-1 - i).toNat = K1 + 1 := by omega
      have h_arith :
          (1 - (s : ℝ)) + (s : ℝ) * ((((-1 - i).toNat : ℕ) : ℝ) + 1) =
            (s : ℝ) * ((K1 : ℝ) + 1) + 1 := by
        rw [hK]; push_cast; ring
      rw [h_arith]
      have h_irrel :
          ∀ (M : ℕ) (_ : M = K1 + 1) (h1 : i + M < 0),
            forwardPath f M i h1 pt ((s : ℝ) * ((K1 : ℝ) + 1) + 1) =
              forwardPath f K1 (i + 1) (by omega) (f i (by omega) pt)
                ((s : ℝ) * ((K1 : ℝ) + 1)) := by
        rintro _ rfl h1
        exact forwardPath_succ_add_one f K1 i h1 pt (mul_nonneg s.property.1 (by positivity))
      exact h_irrel (-1 - i).toNat hK _
    · ext s
      change cylinderHomotopy f ⟨-1, by omega⟩ ((pt, 1), s) =
        mk f (Sum.inr (cast (congrArg X (by omega : (-1 : ℤ) + 1 = 0)) (f (-1) (by omega) pt)))
      simp only [cylinderHomotopy, ContinuousMap.coe_mk, telescopeTimeParam, Icc.coe_one, mul_one]
      have hK0 : (-1 - (-1 : ℤ)).toNat = 0 := by omega
      have h_irrel0 :
          ∀ (M : ℕ) (_ : M = 0) (h1 : (-1 : ℤ) + M < 0),
            forwardPath f M (-1) h1 pt ((1 - (s : ℝ)) + (s : ℝ) * ((M : ℝ) + 1)) =
              mk f (Sum.inr
                (cast (congrArg X (by omega : (-1 : ℤ) + 1 = 0)) (f (-1) (by omega) pt))) := by
        rintro _ rfl h1
        have h_one : (1 - (s : ℝ)) + (s : ℝ) * (((0 : ℕ) : ℝ) + 1) = ((1 : I) : ℝ) := by
          simp only [Nat.cast_zero, zero_add, mul_one, sub_add_cancel, Icc.coe_one]
        rw [h_one, forwardPath_coe_unitInterval f 0 (-1) h1 pt 1]
        exact mk_glue_base f pt
      exact h_irrel0 (-1 - (-1 : ℤ)).toNat hK0 _
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def homotopyCurried (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    C(ReverseMappingTelescope f, C(I, ReverseMappingTelescope f)) where
  toFun := Quotient.lift (preHomotopyCurried f) (preHomotopyCurried_respects_rel f)
  continuous_toFun :=
    (preHomotopyCurried f).continuous.quotient_lift (preHomotopyCurried_respects_rel f)

/-- Explicit continuous deformation homotopy `I × ReverseMappingTelescope f →
ReverseMappingTelescope f` pushing all negative cylinders into the base `X 0` while fixing the
base pointwise. -/
def deformationHomotopy (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    C(I × ReverseMappingTelescope f, ReverseMappingTelescope f) where
  toFun p := homotopyCurried f p.2 p.1
  continuous_toFun :=
    continuous_eval.comp (((homotopyCurried f).continuous.comp continuous_snd).prodMk
      continuous_fst)

/-- At time `0`, the reverse mapping telescope deformation homotopy is the identity. -/
@[simp, grind =]
theorem deformationHomotopy_zero (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1)))
    (z : ReverseMappingTelescope f) :
    deformationHomotopy f (0, z) = z := by
  obtain ⟨p, rfl⟩ := mk_surjective f z
  rcases p with ⟨⟨i, hi⟩, x, t⟩ | x₀
  · change cylinderHomotopy f ⟨i, hi⟩ ((x, t), 0) = mk f (Sum.inl ⟨⟨i, hi⟩, (x, t)⟩)
    simp only [cylinderHomotopy, ContinuousMap.coe_mk, telescopeTimeParam,
      Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact forwardPath_coe_unitInterval f (-1 - i).toNat i (by omega) x t
  · rfl

/-- At time `1`, the deformation homotopy of a reverse mapping telescope lands in `base f`. -/
theorem deformationHomotopy_one_mem_base (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1)))
    (z : ReverseMappingTelescope f) :
    deformationHomotopy f (1, z) ∈ base f := by
  obtain ⟨p, rfl⟩ := mk_surjective f z
  rcases p with ⟨⟨i, hi⟩, x, t⟩ | x₀
  · change cylinderHomotopy f ⟨i, hi⟩ ((x, t), 1) ∈ base f
    simp only [cylinderHomotopy, ContinuousMap.coe_mk, telescopeTimeParam,
      Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    obtain ⟨y, hy⟩ :=
      forwardPath_at_succ_nat f (-1 - i).toNat i (-1) (by omega) (by omega) (by omega) x
    rw [hy, mk_glue_base f y]
    exact ⟨_, rfl⟩
  · exact ⟨x₀, rfl⟩

/-- The reverse mapping telescope deformation homotopy fixes every point of `base f` pointwise. -/
@[simp, grind =]
theorem deformationHomotopy_of_mem_base (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1)))
    (s : I) {z : ReverseMappingTelescope f} (hz : z ∈ base f) :
    deformationHomotopy f (s, z) = z := by
  rcases hz with ⟨x₀, rfl⟩
  rfl

/-- Every reverse mapping telescope strongly deformation retracts onto its base subspace `X 0`. -/
theorem isStrongDeformationRetract_base (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    IsStrongDeformationRetract (base f) :=
  (isStrongDeformationRetract_iff_exists_homotopy _).2
    ⟨deformationHomotopy f,
      deformationHomotopy_zero f,
      deformationHomotopy_one_mem_base f,
      fun s _ hz ↦ deformationHomotopy_of_mem_base f s hz⟩

/-- Every reverse mapping telescope is homotopy equivalent to its base subspace `X 0`. -/
theorem nonempty_baseHomotopyEquiv (f : ∀ i : ℤ, i < 0 → C(X i, X (i + 1))) :
    Nonempty (base f ≃ₕ ReverseMappingTelescope f) :=
  (isStrongDeformationRetract_base f).nonempty_homotopyEquiv

end ReverseMappingTelescope

end ReverseTelescope

/-! ### Positive and negative witnesses -/

/-- `[Nontrivial]` positive witness: the reverse mapping telescope of constant identity maps on
`Bool` is nontrivial and strongly deformation retracts onto its base. -/
theorem isStrongDeformationRetract_reverseTelescopeBase_bool :
    let f : ∀ i : ℤ, i < 0 → C(Bool, Bool) := fun _ _ ↦ ContinuousMap.id Bool
    Nontrivial (ReverseMappingTelescope (X := fun _ ↦ Bool) f) ∧
      IsStrongDeformationRetract (ReverseMappingTelescope.base (X := fun _ ↦ Bool) f) := by
  intro f
  refine ⟨?_, ReverseMappingTelescope.isStrongDeformationRetract_base (X := fun _ ↦ Bool) f⟩
  let proj : ReverseTelescopePre (fun _ : ℤ ↦ Bool) → Bool :=
    Sum.elim (fun p ↦ p.2.1) id
  have hproj : ∀ a b, (ReverseTelescopeSetoid (X := fun _ ↦ Bool) f).r a b → proj a = proj b := by
    intro a b hab
    induction hab with
    | rel _ _ hxy =>
      rcases hxy with ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨ReverseMappingTelescope.mk (X := fun _ ↦ Bool) f (Sum.inr false),
    ReverseMappingTelescope.mk (X := fun _ ↦ Bool) f (Sum.inr true), fun h ↦ ?_⟩
  have hval := congrArg (Quotient.lift proj hproj) h
  exact Bool.false_ne_true hval

/-- `[Nontrivial]` negative witness: the singleton `{false}` is not a strong deformation retract
of the discrete two-point space `Bool`. -/
theorem not_isStrongDeformationRetract_singleton_bool :
    Nontrivial Bool ∧ ¬ IsStrongDeformationRetract ({false} : Set Bool) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  rw [isStrongDeformationRetract_iff_exists_homotopy] at h
  rcases h with ⟨H, h0, h1, _⟩
  let γ : C(I, Bool) := H.comp (ContinuousMap.id I |>.prodMk (ContinuousMap.const I true))
  have hconst : γ 0 = γ 1 :=
    (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
      ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
  have hγ0 : γ 0 = true := h0 true
  have hγ1 : γ 1 = false := Set.mem_singleton_iff.1 (h1 true)
  exact Bool.false_ne_true (hγ1.symm.trans (hconst.symm.trans hγ0))

end TauCeti
