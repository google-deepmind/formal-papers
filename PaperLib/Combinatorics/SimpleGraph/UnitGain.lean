module

public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.FinCases

/-!
# Complex Unit Gain Graphs, Zaslavsky's Switching Theorem, and Gain Laplacians

This module develops complex unit gain graphs `SimpleGraph.UnitGain` over simple graphs
`SimpleGraph V` (Zaslavsky 1982, 1989; Reff 2012): oriented `Circle`-valued edge gains with
pointwise group structure and negation, embedding of `ℤˣ`-signed graphs
(`SimpleGraph.UnitGain.ofEdgeLabeling`), functorial pullbacks (`SimpleGraph.UnitGain.pullback`),
multiplicative walk gains (`SimpleGraph.Walk.gain`), balance and anti-balance, potential switching,
Zaslavsky's characterization theorems on arbitrary simple graphs, Hermitian adjacency and positively
weighted gain Laplacians, the complex oriented incidence factorization `L = B * Bᴴ`, the
nullity-balance dichotomy on finite connected graphs, and concrete `[Nontrivial]` witnesses on `K_3`
and `K_2`.

## Main declarations

* `SimpleGraph.UnitGain`, `SimpleGraph.UnitGain.apply_symm`, `SimpleGraph.UnitGain.coe_apply_symm`,
  `SimpleGraph.UnitGain.ofEdgeLabeling`, `SimpleGraph.UnitGain.pullback`.
* `SimpleGraph.Walk.gain`, `SimpleGraph.UnitGain.IsBalanced`,
  `SimpleGraph.UnitGain.IsAntiBalanced`, `SimpleGraph.UnitGain.switch`,
  `SimpleGraph.UnitGain.IsSwitchingEquiv`.
* `SimpleGraph.UnitGain.isBalanced_iff_forall_closed_walk`,
  `SimpleGraph.UnitGain.isBalanced_iff_walk_gain_eq`,
  `SimpleGraph.UnitGain.isBalanced_iff_isSwitchingEquiv_one`,
  `SimpleGraph.UnitGain.isBalanced_iff_exists_potential`,
  `SimpleGraph.UnitGain.isAntiBalanced_iff_isSwitchingEquiv_neg_one`,
  `SimpleGraph.UnitGain.isAntiBalanced_iff_exists_potential`.
* `SimpleGraph.UnitGain.adjMatrix`, `SimpleGraph.UnitGain.weightedAdjMatrix`,
  `SimpleGraph.weightedDegMatrix`, `SimpleGraph.UnitGain.weightedLapMatrix`,
  `SimpleGraph.UnitGain.weightedIncMatrix`,
  `SimpleGraph.UnitGain.weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose`,
  `SimpleGraph.UnitGain.posSemidef_weightedLapMatrix`,
  `SimpleGraph.UnitGain.ker_weightedLapMatrix_eq_ker_conjTranspose_weightedIncMatrix`,
  `SimpleGraph.UnitGain.mem_ker_weightedLapMatrix_iff`.
* `SimpleGraph.Connected.finrank_ker_weightedLapMatrix_le_one`,
  `SimpleGraph.Connected.isBalanced_iff_finrank_ker_weightedLapMatrix_eq_one`,
  `SimpleGraph.Connected.not_isBalanced_iff_finrank_ker_weightedLapMatrix_eq_zero`,
  `SimpleGraph.Connected.isBalanced_iff_det_weightedLapMatrix_eq_zero`,
  `SimpleGraph.Connected.not_isBalanced_iff_posDef_weightedLapMatrix`.
* `SimpleGraph.k3CycleGain`,
  `SimpleGraph.isBalanced_one_top_fin_three`, `SimpleGraph.det_weightedLapMatrix_one_top_fin_three`,
  `SimpleGraph.finrank_ker_weightedLapMatrix_one_top_fin_three`,
  `SimpleGraph.not_isBalanced_k3CycleGain`, `SimpleGraph.det_weightedLapMatrix_k3CycleGain`,
  `SimpleGraph.finrank_ker_weightedLapMatrix_k3CycleGain`,
  `SimpleGraph.posDef_weightedLapMatrix_k3CycleGain`,
  `SimpleGraph.isAntiBalanced_neg_one_top_fin_three`,
  `SimpleGraph.not_isBalanced_neg_one_top_fin_three`,
  `SimpleGraph.isBalanced_neg_one_top_fin_two`.

## References

* Aniruddha Samanta, Deepshikha, *Spectral properties of distance Laplacian matrices of complex
  unit gain graphs*, arXiv:2507.21345 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped ComplexConjugate ComplexOrder Matrix

namespace SimpleGraph

/-! ### 1. Complex Unit Gain Graphs and Algebraic Structure -/

/-- A complex unit gain graph `(G, φ)` assigns to each oriented edge `u ~ v` of a simple graph `G`
a unit complex number `φ.toFun u v h ∈ Circle` satisfying skew-symmetry (conjugation / inversion)
under orientation reversal: `φ.toFun v u h.symm = (φ.toFun u v h)⁻¹`. -/
@[ext]
structure UnitGain {V : Type*} (G : SimpleGraph V) where
  /-- Oriented complex unit gain assigned to an adjacent pair `(u, v)`. -/
  toFun : ∀ u v : V, G.Adj u v → Circle
  /-- Reversing the orientation of an edge inverts (conjugates) the unit gain. -/
  symm' : ∀ ⦃u v : V⦄ (h : G.Adj u v), toFun v u h.symm = (toFun u v h)⁻¹

namespace UnitGain

section Core

variable {V : Type*} {G : SimpleGraph V}

/-- Pointwise extensionality characterization for `SimpleGraph.UnitGain`. -/
theorem ext_apply_iff {φ ψ : G.UnitGain} :
    φ = ψ ↔ ∀ u v (h : G.Adj u v), φ.toFun u v h = ψ.toFun u v h :=
  ⟨fun h _ _ _ ↦ by subst h; rfl,
    fun h ↦ UnitGain.ext (funext fun u ↦ funext fun v ↦ funext fun hadj ↦ h u v hadj)⟩

/-- Reversing the orientation of an edge inverts its unit gain. -/
theorem apply_symm (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    φ.toFun v u h.symm = (φ.toFun u v h)⁻¹ :=
  φ.symm' h

/-- Complex-valued reversal law: `(φ.toFun v u h.symm : ℂ) = starRingEnd ℂ (φ.toFun u v h)`. -/
@[grind =]
theorem coe_apply_symm (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    (φ.toFun v u h.symm : ℂ) = starRingEnd ℂ (φ.toFun u v h) := by
  rw [apply_symm, Circle.coe_inv_eq_conj]

/-- Complex product of gains in opposite orientations along an edge equals `1`. -/
theorem coe_apply_mul_symm (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    (φ.toFun u v h : ℂ) * (φ.toFun v u h.symm : ℂ) = 1 := by
  have hmul : φ.toFun u v h * φ.toFun v u h.symm = 1 := by rw [φ.apply_symm h, mul_inv_cancel]
  simpa [Circle.coe_mul] using congrArg (fun z : Circle ↦ (z : ℂ)) hmul

private lemma toFun_congr (φ : G.UnitGain) {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    φ.toFun u₁ v₁ h₁ = φ.toFun u₂ v₂ h₂ := by
  subst hu hv; rfl

/-- The trivial unit gain graph assigning `1` to every oriented edge. -/
noncomputable instance instOne : One G.UnitGain where
  one := ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ by simp⟩

theorem one_def : (1 : G.UnitGain) = ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ by simp⟩ := rfl
@[simp, grind =] theorem one_apply {u v : V} (h : G.Adj u v) :
    (1 : G.UnitGain).toFun u v h = 1 := rfl
@[grind =] theorem coe_one_apply {u v : V} (h : G.Adj u v) :
    ((1 : G.UnitGain).toFun u v h : ℂ) = 1 := rfl
noncomputable instance instInhabited : Inhabited G.UnitGain := ⟨1⟩

/-- Negating a unit gain graph multiplies every oriented edge gain by `-1`. -/
noncomputable instance instNeg : Neg G.UnitGain where
  neg φ := ⟨fun u v h ↦ -(φ.toFun u v h), fun _ _ h ↦ by
    rw [φ.apply_symm h]; apply Circle.ext; simp⟩

theorem neg_def (φ : G.UnitGain) :
    -φ = ⟨fun u v h ↦ -(φ.toFun u v h), (instNeg.neg φ).symm'⟩ := rfl
@[simp, grind =] theorem neg_apply (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    (-φ).toFun u v h = -(φ.toFun u v h) := rfl
@[grind =] theorem coe_neg_apply (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    ((-φ).toFun u v h : ℂ) = -(φ.toFun u v h : ℂ) := rfl

/-- Pointwise multiplication of two unit gain graphs on `G`. -/
noncomputable instance instMul : Mul G.UnitGain where
  mul φ ψ := ⟨fun u v h ↦ φ.toFun u v h * ψ.toFun u v h, fun _ _ h ↦ by
    rw [φ.apply_symm h, ψ.apply_symm h, mul_inv]⟩

theorem mul_def (φ ψ : G.UnitGain) :
    φ * ψ = ⟨fun u v h ↦ φ.toFun u v h * ψ.toFun u v h, (instMul.mul φ ψ).symm'⟩ := rfl
@[simp, grind =] theorem mul_apply (φ ψ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    (φ * ψ).toFun u v h = φ.toFun u v h * ψ.toFun u v h := rfl
@[grind =] theorem coe_mul_apply (φ ψ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    ((φ * ψ).toFun u v h : ℂ) = (φ.toFun u v h : ℂ) * (ψ.toFun u v h : ℂ) := rfl

/-- Pointwise inversion (orientation reversal) of a unit gain graph on `G`. -/
noncomputable instance instInv : Inv G.UnitGain where
  inv φ := ⟨fun u v h ↦ (φ.toFun u v h)⁻¹, fun _ _ h ↦ by rw [φ.apply_symm h]⟩

theorem inv_def (φ : G.UnitGain) :
    φ⁻¹ = ⟨fun u v h ↦ (φ.toFun u v h)⁻¹, (instInv.inv φ).symm'⟩ := rfl
@[simp, grind =] theorem inv_apply (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    φ⁻¹.toFun u v h = (φ.toFun u v h)⁻¹ := rfl

/-- Pointwise division of two unit gain graphs on `G`. -/
noncomputable instance instDiv : Div G.UnitGain where
  div φ ψ := ⟨fun u v h ↦ φ.toFun u v h / ψ.toFun u v h, fun _ _ h ↦ by
    rw [φ.apply_symm h, ψ.apply_symm h]; apply Circle.ext; simp [div_eq_mul_inv, mul_comm]⟩

@[simp, grind =] theorem div_apply (φ ψ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    (φ / ψ).toFun u v h = φ.toFun u v h / ψ.toFun u v h := rfl

/-- Pointwise commutative group structure on `G.UnitGain`. -/
noncomputable instance instCommGroup : CommGroup G.UnitGain where
  mul_assoc _ _ _ := by ext u v h; simp [mul_assoc]
  one_mul _ := by ext u v h; simp
  mul_one _ := by ext u v h; simp
  inv_mul_cancel _ := by ext u v h; simp
  mul_comm _ _ := by ext u v h; simp [mul_comm]
  div_eq_mul_inv _ _ := by ext u v h; simp [div_eq_mul_inv]
  npow n φ := ⟨fun u v h ↦ φ.toFun u v h ^ n, fun _ _ h ↦ by rw [φ.apply_symm h, inv_pow]⟩
  npow_zero φ := UnitGain.ext (funext fun u ↦ funext fun v ↦ funext fun h ↦ pow_zero _)
  npow_succ n φ := UnitGain.ext (funext fun u ↦ funext fun v ↦ funext fun h ↦ pow_succ _ n)
  zpow z φ := ⟨fun u v h ↦ φ.toFun u v h ^ z, fun _ _ h ↦ by rw [φ.apply_symm h, inv_zpow]⟩
  zpow_zero' φ := UnitGain.ext (funext fun u ↦ funext fun v ↦ funext fun h ↦ zpow_zero _)
  zpow_succ' n φ :=
    UnitGain.ext (funext fun u ↦ funext fun v ↦ funext fun h ↦ DivInvMonoid.zpow_succ' n _)
  zpow_neg' n φ := UnitGain.ext (funext fun u ↦ funext fun v ↦ funext fun h ↦ zpow_negSucc _ n)

@[simp, grind =] theorem pow_apply (φ : G.UnitGain) (n : ℕ) {u v : V} (h : G.Adj u v) :
    (φ ^ n).toFun u v h = φ.toFun u v h ^ n := rfl
@[simp, grind =] theorem zpow_apply (φ : G.UnitGain) (z : ℤ) {u v : V} (h : G.Adj u v) :
    (φ ^ z).toFun u v h = φ.toFun u v h ^ z := rfl

noncomputable instance instHasDistribNeg : HasDistribNeg G.UnitGain where
  neg_neg _ := by ext u v h; simp
  neg_mul _ _ := by ext u v h; simp [neg_mul]
  mul_neg _ _ := by ext u v h; simp [mul_neg]

/-- On any graph with at least one edge, `-1 ≠ 1` in `G.UnitGain`. -/
theorem neg_one_ne_one_of_ne_bot (hG : G ≠ ⊥) : (-1 : G.UnitGain) ≠ 1 := by
  have hadj : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    exact hG (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨hno u v, False.elim⟩))
  obtain ⟨u, v, huv⟩ := hadj
  intro heq
  have hval := congrArg (fun φ : G.UnitGain ↦ (φ.toFun u v huv : ℂ)) heq
  simp only [coe_neg_apply, coe_one_apply] at hval
  norm_num at hval

/-- Any graph with at least one edge has a nontrivial type of unit gains. -/
theorem nontrivial_of_ne_bot (hG : G ≠ ⊥) : Nontrivial G.UnitGain :=
  ⟨⟨-1, 1, neg_one_ne_one_of_ne_bot hG⟩⟩

/-! #### Conversion from signed edge labelings and functorial pullback -/

/-- Embed a signed simple graph `σ : G.EdgeLabeling ℤˣ` into `G.UnitGain` by mapping `±1 : ℤˣ`
to `±1 : Circle`. -/
noncomputable def ofEdgeLabeling (σ : G.EdgeLabeling ℤˣ) : G.UnitGain where
  toFun u v h := if σ.get u v h = 1 then 1 else -1
  symm' u v h := by
    rw [EdgeLabeling.get_comm]
    split_ifs <;> simp

theorem ofEdgeLabeling_def (σ : G.EdgeLabeling ℤˣ) :
    ofEdgeLabeling σ =
      ⟨fun u v h ↦ if σ.get u v h = 1 then 1 else -1, (ofEdgeLabeling σ).symm'⟩ := rfl
@[simp, grind =] theorem ofEdgeLabeling_apply (σ : G.EdgeLabeling ℤˣ) {u v : V} (h : G.Adj u v) :
    (ofEdgeLabeling σ).toFun u v h = if σ.get u v h = 1 then 1 else -1 := rfl
@[grind =] theorem coe_ofEdgeLabeling_apply (σ : G.EdgeLabeling ℤˣ) {u v : V} (h : G.Adj u v) :
    ((ofEdgeLabeling σ).toFun u v h : ℂ) = ((σ.get u v h : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or (σ.get u v h) with hs | hs <;> simp [ofEdgeLabeling, hs]

@[simp] theorem ofEdgeLabeling_const_one :
    ofEdgeLabeling ((fun _ : G.edgeSet ↦ (1 : ℤˣ)) : G.EdgeLabeling ℤˣ) = 1 := by
  refine ext_apply_iff.mpr fun u v h ↦ Circle.ext ?_
  let σ₀ : G.EdgeLabeling ℤˣ := fun _ ↦ 1
  have h0 := coe_ofEdgeLabeling_apply σ₀ h
  change ((ofEdgeLabeling σ₀).toFun u v h : ℂ) = 1
  rw [h0, EdgeLabeling.get_eq]; simp [σ₀]

theorem ofEdgeLabeling_mul (σ τ : G.EdgeLabeling ℤˣ) :
    ofEdgeLabeling ((fun e ↦ σ e * τ e) : G.EdgeLabeling ℤˣ) =
      ofEdgeLabeling σ * ofEdgeLabeling τ := by
  refine ext_apply_iff.mpr fun u v h ↦ Circle.ext ?_
  let στ : G.EdgeLabeling ℤˣ := fun e ↦ σ e * τ e
  have h1 := coe_ofEdgeLabeling_apply στ h
  have h2 := coe_ofEdgeLabeling_apply σ h
  have h3 := coe_ofEdgeLabeling_apply τ h
  change ((ofEdgeLabeling στ).toFun u v h : ℂ) =
    ((ofEdgeLabeling σ).toFun u v h : ℂ) * ((ofEdgeLabeling τ).toFun u v h : ℂ)
  rw [h1, h2, h3, EdgeLabeling.get_eq, EdgeLabeling.get_eq, EdgeLabeling.get_eq]
  simp [στ]

theorem ofEdgeLabeling_neg (σ : G.EdgeLabeling ℤˣ) :
    ofEdgeLabeling ((fun e ↦ -σ e) : G.EdgeLabeling ℤˣ) = -ofEdgeLabeling σ := by
  refine ext_apply_iff.mpr fun u v h ↦ Circle.ext ?_
  let σ' : G.EdgeLabeling ℤˣ := fun e ↦ -σ e
  have h1 := coe_ofEdgeLabeling_apply σ' h
  have h2 := coe_ofEdgeLabeling_apply σ h
  change ((ofEdgeLabeling σ').toFun u v h : ℂ) = -((ofEdgeLabeling σ).toFun u v h : ℂ)
  rw [h1, h2, EdgeLabeling.get_eq, EdgeLabeling.get_eq]
  simp [σ']

/-- Embedding signed edge labelings into `G.UnitGain` is injective. -/
theorem ofEdgeLabeling_injective : Function.Injective (ofEdgeLabeling (G := G)) := by
  intro σ τ h
  refine EdgeLabeling.ext_get fun u v hadj ↦ ?_
  have hc := congrArg (fun φ : G.UnitGain ↦ (φ.toFun u v hadj : ℂ)) h
  simp only [coe_ofEdgeLabeling_apply] at hc
  exact Units.ext (Int.cast_injective (α := ℂ) hc)

/-- Pull back a unit gain graph `φ : H.UnitGain` along a graph homomorphism `f : G →g H`. -/
noncomputable def pullback {W : Type*} {H : SimpleGraph W} (f : G →g H) (φ : H.UnitGain) :
    G.UnitGain where
  toFun u v h := φ.toFun (f u) (f v) (f.map_adj h)
  symm' _ _ h := φ.apply_symm (f.map_adj h)

theorem pullback_def {W : Type*} {H : SimpleGraph W} (f : G →g H) (φ : H.UnitGain) :
    φ.pullback f = ⟨fun u v h ↦ φ.toFun (f u) (f v) (f.map_adj h), (φ.pullback f).symm'⟩ := rfl

@[simp, grind =] theorem pullback_apply {W : Type*} {H : SimpleGraph W} (f : G →g H)
    (φ : H.UnitGain) {u v : V} (h : G.Adj u v) :
    (φ.pullback f).toFun u v h = φ.toFun (f u) (f v) (f.map_adj h) := rfl

@[simp] theorem pullback_id (φ : G.UnitGain) : φ.pullback Hom.id = φ := rfl
theorem pullback_comp {W X : Type*} {H : SimpleGraph W} {K : SimpleGraph X}
    (f : G →g H) (g : H →g K) (φ : K.UnitGain) :
    φ.pullback (g.comp f) = (φ.pullback g).pullback f := rfl
@[simp] theorem pullback_one {W : Type*} {H : SimpleGraph W} (f : G →g H) :
    (1 : H.UnitGain).pullback f = 1 := rfl
@[simp] theorem pullback_neg {W : Type*} {H : SimpleGraph W} (f : G →g H) (φ : H.UnitGain) :
    (-φ).pullback f = -(φ.pullback f) := rfl
@[simp] theorem pullback_mul {W : Type*} {H : SimpleGraph W} (f : G →g H) (φ ψ : H.UnitGain) :
    (φ * ψ).pullback f = φ.pullback f * ψ.pullback f := rfl
@[simp] theorem pullback_inv {W : Type*} {H : SimpleGraph W} (f : G →g H) (φ : H.UnitGain) :
    φ⁻¹.pullback f = (φ.pullback f)⁻¹ := rfl

end Core

end UnitGain

/-! ### 2. Walk Gains, Switching, Balance, and Anti-Balance -/

section WalkGain

variable {V : Type*} {G : SimpleGraph V}

/-- The multiplicative complex unit gain of a walk `w : G.Walk u v` in `(G, φ)`, defined as the
product of the oriented edge gains along `w`. -/
noncomputable def Walk.gain (φ : G.UnitGain) : ∀ {u v : V}, G.Walk u v → Circle
  | _, _, .nil => 1
  | u, _, .cons h p => φ.toFun u _ h * p.gain φ

@[simp, grind =] theorem Walk.gain_nil (φ : G.UnitGain) (u : V) :
    (Walk.nil : G.Walk u u).gain φ = 1 := rfl
@[simp, grind =] theorem Walk.gain_cons (φ : G.UnitGain) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : (Walk.cons h p).gain φ = φ.toFun u v h * p.gain φ := rfl
@[simp, grind =] theorem Walk.gain_append (φ : G.UnitGain) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : (p.append q).gain φ = p.gain φ * q.gain φ := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]
@[simp, grind =] theorem Walk.gain_concat (φ : G.UnitGain) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) : (p.concat h).gain φ = p.gain φ * φ.toFun v w h := by
  simp [Walk.concat_eq_append]
@[simp, grind =] theorem Walk.gain_reverse (φ : G.UnitGain) {u v : V} (p : G.Walk u v) :
    p.reverse.gain φ = (p.gain φ)⁻¹ := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [Walk.reverse_cons, Walk.gain_append, ih, Walk.gain_cons, Walk.gain_cons, Walk.gain_nil,
      mul_one, UnitGain.apply_symm, mul_inv_rev]
@[simp, grind =] theorem Walk.gain_copy (φ : G.UnitGain) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).gain φ = p.gain φ := by subst hu hv; rfl
@[simp, grind =] theorem Walk.gain_one {u v : V} (p : G.Walk u v) :
    p.gain (1 : G.UnitGain) = 1 := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem Walk.gain_neg (φ : G.UnitGain) {u v : V} (p : G.Walk u v) :
    p.gain (-φ) = (-1 : Circle) ^ p.length * p.gain φ := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [Walk.gain_cons, UnitGain.neg_apply, Walk.gain_cons, Walk.length_cons, ih,
      ← neg_one_mul (φ.toFun _ _ h), pow_succ']
    simp only [mul_assoc, mul_left_comm]
@[simp, grind =] theorem Walk.gain_mul (φ ψ : G.UnitGain) {u v : V} (p : G.Walk u v) :
    p.gain (φ * ψ) = p.gain φ * p.gain ψ := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [Walk.gain_cons, UnitGain.mul_apply, Walk.gain_cons, Walk.gain_cons, ih]
    simp only [mul_assoc, mul_left_comm]
@[simp, grind =] theorem Walk.gain_inv (φ : G.UnitGain) {u v : V} (p : G.Walk u v) :
    p.gain φ⁻¹ = (p.gain φ)⁻¹ := by
  induction p with
  | nil => simp
  | cons _ _ ih => rw [Walk.gain_cons, UnitGain.inv_apply, Walk.gain_cons, ih, mul_inv]
@[simp, grind =] theorem Walk.gain_pullback {W : Type*} {H : SimpleGraph W} (f : G →g H)
    (φ : H.UnitGain) {u v : V} (p : G.Walk u v) :
    p.gain (φ.pullback f) = (p.map f).gain φ := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

end WalkGain

namespace UnitGain

section BalanceAndSwitching

variable {V : Type*} {G : SimpleGraph V}

/-- A complex unit gain graph `(G, φ)` is *balanced* if every cycle of `G` has gain `1`. -/
def IsBalanced (φ : G.UnitGain) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.gain φ = 1

theorem isBalanced_def (φ : G.UnitGain) :
    φ.IsBalanced = ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.gain φ = 1 := rfl

@[simp, grind =] theorem isBalanced_iff (φ : G.UnitGain) :
    φ.IsBalanced ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.gain φ = 1 := Iff.rfl

theorem isBalanced_one : (1 : G.UnitGain).IsBalanced := fun _ c _ ↦ c.gain_one

/-- A complex unit gain graph `(G, φ)` is *anti-balanced* if `-φ` is balanced. -/
def IsAntiBalanced (φ : G.UnitGain) : Prop := (-φ).IsBalanced

theorem isAntiBalanced_def (φ : G.UnitGain) : φ.IsAntiBalanced = (-φ).IsBalanced := rfl

@[grind =] theorem isAntiBalanced_iff (φ : G.UnitGain) :
    φ.IsAntiBalanced ↔ (-φ).IsBalanced := Iff.rfl

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : Circle) ^ n * (-1 : Circle) ^ n = 1 := by
  rw [← mul_pow, show (-1 : Circle) * (-1 : Circle) = 1 from Circle.ext (by simp), one_pow]

/-- Cycle-gain characterization of `IsAntiBalanced`: every cycle `c` has gain `(-1) ^ c.length`. -/
theorem isAntiBalanced_iff_cycle (φ : G.UnitGain) :
    φ.IsAntiBalanced ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.gain φ = (-1 : Circle) ^ c.length := by
  simp only [isAntiBalanced_iff, isBalanced_iff, Walk.gain_neg]
  refine ⟨fun h u c hc ↦ ?_, fun h u c hc ↦ ?_⟩
  · simpa [← mul_assoc, neg_one_pow_mul_self] using congrArg ((-1 : Circle) ^ c.length * ·) (h c hc)
  · rw [h c hc, neg_one_pow_mul_self]

theorem isAntiBalanced_neg_one : (-1 : G.UnitGain).IsAntiBalanced := by
  rw [isAntiBalanced_iff, neg_neg]; exact isBalanced_one

/-- Vertex-potential switching of a unit gain graph `φ` by a potential `ζ : V → Circle`, sending
the gain on `u ~ v` to `(ζ u)⁻¹ * φ.toFun u v h * ζ v`. -/
noncomputable def switch (φ : G.UnitGain) (ζ : V → Circle) : G.UnitGain where
  toFun u v h := (ζ u)⁻¹ * φ.toFun u v h * ζ v
  symm' _ _ h := by
    rw [φ.apply_symm h]; apply Circle.ext; simp [Circle.coe_mul, Circle.coe_inv]; ring

theorem switch_def (φ : G.UnitGain) (ζ : V → Circle) :
    φ.switch ζ = ⟨fun u v h ↦ (ζ u)⁻¹ * φ.toFun u v h * ζ v, (φ.switch ζ).symm'⟩ := rfl
@[simp, grind =] theorem switch_apply (φ : G.UnitGain) (ζ : V → Circle) {u v : V}
    (h : G.Adj u v) : (φ.switch ζ).toFun u v h = (ζ u)⁻¹ * φ.toFun u v h * ζ v := rfl
@[simp, grind =] theorem switch_one_potential (φ : G.UnitGain) : φ.switch 1 = φ := by
  ext u v h; simp
theorem switch_switch (φ : G.UnitGain) (ζ₁ ζ₂ : V → Circle) :
    (φ.switch ζ₁).switch ζ₂ = φ.switch (ζ₁ * ζ₂) := by ext u v h; simp; ring
@[simp] theorem switch_neg (φ : G.UnitGain) (ζ : V → Circle) :
    (-φ).switch ζ = -(φ.switch ζ) := by ext u v h; simp

end BalanceAndSwitching
end UnitGain

/-- Telescoping law for walk gains under vertex-potential switching. -/
@[simp, grind =] theorem Walk.gain_switch {V : Type*} {G : SimpleGraph V}
    (φ : G.UnitGain) (ζ : V → Circle) {u v : V} (p : G.Walk u v) :
    p.gain (φ.switch ζ) = (ζ u)⁻¹ * p.gain φ * ζ v := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [Walk.gain_cons, UnitGain.switch_apply, Walk.gain_cons, ih]
    apply Circle.ext; simp only [Circle.coe_mul, Circle.coe_inv]; field_simp [Circle.coe_ne_zero]

/-- Switching preserves the gain of every closed walk. -/
@[grind =] theorem Walk.gain_switch_closed {V : Type*} {G : SimpleGraph V}
    (φ : G.UnitGain) (ζ : V → Circle) {u : V} (w : G.Walk u u) :
    w.gain (φ.switch ζ) = w.gain φ := by
  rw [Walk.gain_switch, mul_right_comm, inv_mul_cancel, one_mul]

namespace UnitGain
section SwitchingEquivAndZaslavsky
variable {V : Type*} {G : SimpleGraph V}

/-- Two unit gain graphs `φ` and `ψ` on `G` are *switching equivalent* if `ψ = φ.switch ζ` for
some vertex potential `ζ : V → Circle`. -/
def IsSwitchingEquiv (φ ψ : G.UnitGain) : Prop := ∃ ζ : V → Circle, φ.switch ζ = ψ

theorem isSwitchingEquiv_def (φ ψ : G.UnitGain) :
    φ.IsSwitchingEquiv ψ = ∃ ζ : V → Circle, φ.switch ζ = ψ := rfl
@[simp, grind =] theorem isSwitchingEquiv_iff (φ ψ : G.UnitGain) :
    φ.IsSwitchingEquiv ψ ↔ ∃ ζ : V → Circle, φ.switch ζ = ψ := Iff.rfl
@[refl] theorem IsSwitchingEquiv.refl (φ : G.UnitGain) : φ.IsSwitchingEquiv φ :=
  ⟨1, φ.switch_one_potential⟩
@[symm] theorem IsSwitchingEquiv.symm {φ ψ : G.UnitGain} (h : φ.IsSwitchingEquiv ψ) :
    ψ.IsSwitchingEquiv φ := by
  obtain ⟨ζ, rfl⟩ := h; exact ⟨ζ⁻¹, by rw [switch_switch, mul_inv_cancel, φ.switch_one_potential]⟩
@[trans] theorem IsSwitchingEquiv.trans {φ ψ χ : G.UnitGain}
    (h₁ : φ.IsSwitchingEquiv ψ) (h₂ : ψ.IsSwitchingEquiv χ) : φ.IsSwitchingEquiv χ := by
  obtain ⟨ζ₁, rfl⟩ := h₁; obtain ⟨ζ₂, rfl⟩ := h₂
  exact ⟨ζ₁ * ζ₂, (switch_switch φ ζ₁ ζ₂).symm⟩
theorem isSwitchingEquiv_equivalence : Equivalence (IsSwitchingEquiv (G := G)) :=
  ⟨IsSwitchingEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
theorem isBalanced_switch_iff (φ : G.UnitGain) (ζ : V → Circle) :
    (φ.switch ζ).IsBalanced ↔ φ.IsBalanced := by
  simp only [isBalanced_iff, Walk.gain_switch_closed]
theorem isAntiBalanced_switch_iff (φ : G.UnitGain) (ζ : V → Circle) :
    (φ.switch ζ).IsAntiBalanced ↔ φ.IsAntiBalanced := by
  simp only [isAntiBalanced_iff, ← switch_neg, isBalanced_switch_iff]
theorem IsSwitchingEquiv.isBalanced_iff {φ ψ : G.UnitGain} (h : φ.IsSwitchingEquiv ψ) :
    φ.IsBalanced ↔ ψ.IsBalanced := by
  obtain ⟨ζ, rfl⟩ := h; exact (φ.isBalanced_switch_iff ζ).symm
theorem IsSwitchingEquiv.isAntiBalanced_iff {φ ψ : G.UnitGain} (h : φ.IsSwitchingEquiv ψ) :
    φ.IsAntiBalanced ↔ ψ.IsAntiBalanced := by
  obtain ⟨ζ, rfl⟩ := h; exact (φ.isAntiBalanced_switch_iff ζ).symm

/-! ### 3. Zaslavsky's Characterization Theorem -/

private lemma gain_eq_one_of_isBalanced_aux (φ : G.UnitGain) (hbal : φ.IsBalanced) :
    ∀ n : ℕ, ∀ ⦃u : V⦄ (w : G.Walk u u), w.length = n → w.gain φ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hw_len
    cases w with
    | nil => simp
    | @cons _ v _ hadj p =>
      by_cases hp : p.IsPath
      · by_cases he : s(u, v) ∈ p.edges
        · have hpeq := hp.eq_adj_toWalk_of_mem_edges (Sym2.eq_swap (a := u) (b := v) ▸ he)
          rw [hpeq, Walk.gain_cons, Adj.toWalk, Walk.gain_cons, Walk.gain_nil, mul_one,
            φ.apply_symm hadj, mul_inv_cancel]
        · exact hbal (Walk.cons hadj p) ((Walk.cons_isCycle_iff p hadj).mpr ⟨hp, he⟩)
      · have hnot : ¬ ∀ (x : V) (q : G.Walk x x), q.IsSubwalk p → q.Nil := by
          rwa [← Walk.isPath_iff_isSubwalk_imp_nil]
        push Not at hnot
        obtain ⟨x, q, ⟨ru, rv, rfl⟩, hq_not_nil⟩ := hnot
        have hq_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hq_not_nil
        have hq_lt : q.length < n := by
          rw [← hw_len, Walk.length_cons, Walk.length_append, Walk.length_append]; omega
        let w' : G.Walk u u := Walk.cons hadj (ru.append rv)
        have hw'_lt : w'.length < n := by
          dsimp only [w']; rw [← hw_len]; simp only [Walk.length_cons, Walk.length_append]; omega
        have h1 : (q.gain φ : ℂ) = 1 := by rw [ih q.length hq_lt q rfl, Circle.coe_one]
        have h2 : (w'.gain φ : ℂ) = 1 := by rw [ih w'.length hw'_lt w' rfl, Circle.coe_one]
        apply Circle.ext
        simp only [w', Walk.gain_cons, Walk.gain_append, Circle.coe_mul] at h2 ⊢
        calc (φ.toFun u v hadj : ℂ) * ((ru.gain φ : ℂ) * (q.gain φ : ℂ) * (rv.gain φ : ℂ))
            = ((φ.toFun u v hadj : ℂ) * ((ru.gain φ : ℂ) * (rv.gain φ : ℂ))) *
                (q.gain φ : ℂ) := by ring
          _ = 1 := by rw [h2, h1, mul_one]

/-- A complex unit gain graph `(G, φ)` is balanced iff every closed walk in `G` has gain `1`. -/
theorem isBalanced_iff_forall_closed_walk (φ : G.UnitGain) :
    φ.IsBalanced ↔ ∀ ⦃u : V⦄ (w : G.Walk u u), w.gain φ = 1 :=
  ⟨fun h _ w ↦ gain_eq_one_of_isBalanced_aux φ h w.length w rfl, fun h _ c _ ↦ h c⟩

/-- A complex unit gain graph `(G, φ)` is balanced iff walk gains depend only on endpoints. -/
theorem isBalanced_iff_walk_gain_eq (φ : G.UnitGain) :
    φ.IsBalanced ↔ ∀ ⦃u v : V⦄ (p q : G.Walk u v), p.gain φ = q.gain φ := by
  rw [isBalanced_iff_forall_closed_walk]
  refine ⟨fun h u v p q ↦ ?_, fun h u w ↦ by simpa using h w Walk.nil⟩
  have hclosed := h (p.append q.reverse)
  rw [Walk.gain_append, Walk.gain_reverse] at hclosed
  exact mul_inv_eq_one.mp hclosed

/-- Explicit potential characterization of switching equivalence to `1`. -/
theorem isSwitchingEquiv_one_iff_exists_potential (φ : G.UnitGain) :
    φ.IsSwitchingEquiv 1 ↔
      ∃ ζ : V → Circle, ∀ u v (h : G.Adj u v), φ.toFun u v h = ζ u * (ζ v)⁻¹ := by
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ, fun u v h ↦ ?_⟩, fun ⟨ζ, hζ⟩ ↦ ⟨ζ, ?_⟩⟩
  · have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) ((ext_apply_iff.mp hζ) u v h)
    simp only [switch_apply, one_apply, Circle.coe_mul, Circle.coe_inv, Circle.coe_one] at hcoe
    apply Circle.ext
    simp only [Circle.coe_mul, Circle.coe_inv]
    have h0 : (ζ u : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have h1 : (ζ v : ℂ) ≠ 0 := Circle.coe_ne_zero _
    calc (φ.toFun u v h : ℂ)
        = (ζ u : ℂ) * ((ζ u : ℂ)⁻¹ * (φ.toFun u v h : ℂ) * (ζ v : ℂ)) * (ζ v : ℂ)⁻¹ := by
          field_simp
      _ = (ζ u : ℂ) * (ζ v : ℂ)⁻¹ := by rw [hcoe, mul_one]
  · ext u v h; simp [switch_apply, hζ u v h]

/-- **Zaslavsky's theorem** (switching form): `φ.IsBalanced ↔ φ.IsSwitchingEquiv 1` on any
simple graph `G`. -/
theorem isBalanced_iff_isSwitchingEquiv_one (φ : G.UnitGain) :
    φ.IsBalanced ↔ φ.IsSwitchingEquiv 1 := by
  refine ⟨fun hbal ↦ ?_, fun hsw ↦ hsw.isBalanced_iff.mpr isBalanced_one⟩
  have hwalk := (isBalanced_iff_walk_gain_eq φ).mp hbal
  let rep : V → V := fun v ↦ (G.connectedComponentMk v).out
  let chosen : ∀ v : V, G.Walk (rep v) v := fun v ↦
    Classical.choice (ConnectedComponent.eq.mp (G.connectedComponentMk v).out_eq)
  refine ⟨fun v ↦ ((chosen v).gain φ)⁻¹, ?_⟩
  ext u v h
  have hrep : rep u = rep v := congrArg (fun c : G.ConnectedComponent ↦ c.out)
    (ConnectedComponent.connectedComponentMk_eq_of_adj h)
  have hstep := hwalk ((chosen u).concat h) ((chosen v).copy hrep.symm rfl)
  rw [Walk.gain_concat, Walk.gain_copy] at hstep
  simp [switch_apply, hstep]

/-- **Zaslavsky's theorem** (potential form): `φ` is balanced iff there exists a vertex potential
`ζ : V → Circle` factoring `φ.toFun u v h = ζ u * (ζ v)⁻¹`. -/
theorem isBalanced_iff_exists_potential (φ : G.UnitGain) :
    φ.IsBalanced ↔ ∃ ζ : V → Circle, ∀ u v (h : G.Adj u v), φ.toFun u v h = ζ u * (ζ v)⁻¹ :=
  φ.isBalanced_iff_isSwitchingEquiv_one.trans φ.isSwitchingEquiv_one_iff_exists_potential

/-- **Zaslavsky's theorem for anti-balance** (switching form):
`φ.IsAntiBalanced ↔ φ.IsSwitchingEquiv (-1)`. -/
theorem isAntiBalanced_iff_isSwitchingEquiv_neg_one (φ : G.UnitGain) :
    φ.IsAntiBalanced ↔ φ.IsSwitchingEquiv (-1) := by
  rw [isAntiBalanced_iff, isBalanced_iff_isSwitchingEquiv_one]
  refine ⟨?_, ?_⟩ <;> rintro ⟨ζ, hζ⟩ <;> refine ⟨ζ, ?_⟩
  · ext u v h
    have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) ((ext_apply_iff.mp hζ) u v h)
    simp only [switch_apply, neg_apply, one_apply, Circle.coe_mul, Circle.coe_inv, Circle.coe_neg,
      Circle.coe_one] at hcoe ⊢
    linear_combination -hcoe
  · ext u v h
    have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) ((ext_apply_iff.mp hζ) u v h)
    simp only [switch_apply, neg_apply, one_apply, Circle.coe_mul, Circle.coe_inv, Circle.coe_neg,
      Circle.coe_one] at hcoe ⊢
    linear_combination -hcoe

/-- **Zaslavsky's theorem for anti-balance** (potential form): `φ` is anti-balanced iff there
exists a vertex potential `ζ : V → Circle` factoring `φ.toFun u v h = -(ζ u * (ζ v)⁻¹)`. -/
theorem isAntiBalanced_iff_exists_potential (φ : G.UnitGain) :
    φ.IsAntiBalanced ↔
      ∃ ζ : V → Circle, ∀ u v (h : G.Adj u v), φ.toFun u v h = -(ζ u * (ζ v)⁻¹) := by
  rw [isAntiBalanced_iff, isBalanced_iff_exists_potential]
  refine ⟨?_, ?_⟩ <;> rintro ⟨ζ, hζ⟩ <;> refine ⟨ζ, fun u v h ↦ ?_⟩
  · exact neg_eq_iff_eq_neg.mp (hζ u v h)
  · rw [neg_apply, hζ u v h, neg_neg]

/-- Pulling back a balanced unit gain along a graph homomorphism preserves balance. -/
theorem IsBalanced.pullback {W : Type*} {H : SimpleGraph W} (f : G →g H) {φ : H.UnitGain}
    (hbal : φ.IsBalanced) : (φ.pullback f).IsBalanced := by
  rw [isBalanced_iff_forall_closed_walk] at hbal ⊢
  intro u w; rw [Walk.gain_pullback]; exact hbal (w.map f)

/-- Pulling back a unit gain along a graph isomorphism preserves and reflects balance. -/
theorem isBalanced_pullback_iff {W : Type*} {H : SimpleGraph W} (φ : H.UnitGain) (e : G ≃g H) :
    (φ.pullback e.toHom).IsBalanced ↔ φ.IsBalanced := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback e.toHom⟩
  have hback := h.pullback e.symm.toHom
  rwa [show (φ.pullback e.toHom).pullback e.symm.toHom = φ by
    ext u v hadj; simp [pullback_apply]] at hback

/-- Pulling back unit gains along a graph isomorphism preserves and reflects switching. -/
theorem isSwitchingEquiv_pullback_iff {W : Type*} {H : SimpleGraph W} (φ ψ : H.UnitGain)
    (e : G ≃g H) :
    (φ.pullback e.toHom).IsSwitchingEquiv (ψ.pullback e.toHom) ↔ φ.IsSwitchingEquiv ψ := by
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ⟨fun w ↦ ζ (e.symm w), ?_⟩, fun ⟨ζ, hζ⟩ ↦ ⟨fun v ↦ ζ (e v), ?_⟩⟩
  · ext u v hadj
    have h := congrArg (fun z : Circle ↦ (z : ℂ))
      ((ext_apply_iff.mp hζ) (e.symm u) (e.symm v) (e.symm.toHom.map_adj hadj))
    simpa [switch_apply, pullback_apply] using h
  · ext u v hadj
    have h := congrArg (fun z : Circle ↦ (z : ℂ))
      ((ext_apply_iff.mp hζ) (e u) (e v) (e.toHom.map_adj hadj))
    simpa [switch_apply, pullback_apply] using h

end SwitchingEquivAndZaslavsky

end UnitGain

/-! ### 4. Hermitian Adjacency, Weighted Gain Laplacian, and Incidence Factorization -/

section WeightedDegMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex-valued weighted degree diagonal matrix of `G` with edge weights `w : Sym2 V → ℝ`. -/
def weightedDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    Matrix V V ℂ :=
  Matrix.diagonal fun i ↦ ∑ j : V, if G.Adj i j then (w s(i, j) : ℂ) else 0

theorem weightedDegMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    G.weightedDegMatrix w =
      Matrix.diagonal fun i ↦ ∑ j : V, if G.Adj i j then (w s(i, j) : ℂ) else 0 := rfl

@[simp, grind =] theorem weightedDegMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (i : V) :
    G.weightedDegMatrix w i i = ∑ j : V, if G.Adj i j then (w s(i, j) : ℂ) else 0 := by
  simp [weightedDegMatrix_def]

@[simp, grind =] theorem weightedDegMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {i j : V} (h : i ≠ j) : G.weightedDegMatrix w i j = 0 := by
  simp [weightedDegMatrix_def, h]

@[simp] theorem weightedDegMatrix_const_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weightedDegMatrix (fun _ ↦ 1) = G.degMatrix ℂ := by
  ext i j
  by_cases h : i = j
  · subst h; simp [weightedDegMatrix_apply_self, degMatrix, degree_eq_sum_if_adj]
  · simp [h, degMatrix]

theorem isHermitian_weightedDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    (G.weightedDegMatrix w).IsHermitian := by
  rw [weightedDegMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro i
  rw [isSelfAdjoint_iff, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

theorem weightedDegMatrix_apply_self_eq_sum_incidenceFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (i : V) :
    G.weightedDegMatrix w i i = ∑ e ∈ G.incidenceFinset i, (w e : ℂ) := by
  rw [weightedDegMatrix_apply_self, ← Finset.sum_filter,
    show Finset.univ.filter (fun j : V ↦ G.Adj i j) = G.neighborFinset i by ext j; simp]
  refine Finset.sum_bij (fun j _ ↦ s(i, j)) ?_ (fun _ _ _ _ hab ↦ Sym2.congr_right.mp hab) ?_
    (fun _ _ ↦ rfl)
  · intro j hj
    exact G.mem_incidenceFinset.mpr
      (G.mem_incidence_iff_neighbor.mpr ((G.mem_neighborFinset i j).mp hj))
  · intro e he
    obtain ⟨he_edge, hi_mem⟩ := G.mem_incidenceFinset.mp he
    refine ⟨Sym2.Mem.other hi_mem, (G.mem_neighborFinset i _).mpr ?_, Sym2.other_spec hi_mem⟩
    have hadj : e ∈ G.edgeSet := he_edge
    rwa [← Sym2.other_spec hi_mem, mem_edgeSet] at hadj

end WeightedDegMatrix

namespace UnitGain

section Matrices

variable {V : Type*} {G : SimpleGraph V}

/-- The complex Hermitian adjacency matrix `A(G, φ)` of a unit gain graph `(G, φ)`. -/
def adjMatrix [DecidableRel G.Adj] (φ : G.UnitGain) : Matrix V V ℂ :=
  Matrix.of fun i j ↦ if h : G.Adj i j then (φ.toFun i j h : ℂ) else 0

theorem adjMatrix_def [DecidableRel G.Adj] (φ : G.UnitGain) :
    φ.adjMatrix = Matrix.of fun i j ↦ if h : G.Adj i j then (φ.toFun i j h : ℂ) else 0 := rfl
@[simp, grind =] theorem adjMatrix_apply [DecidableRel G.Adj] (φ : G.UnitGain) (i j : V) :
    φ.adjMatrix i j = if h : G.Adj i j then (φ.toFun i j h : ℂ) else 0 := rfl
theorem adjMatrix_apply_of_adj [DecidableRel G.Adj] (φ : G.UnitGain) {i j : V} (h : G.Adj i j) :
    φ.adjMatrix i j = (φ.toFun i j h : ℂ) := by simp [adjMatrix_apply, h]
theorem adjMatrix_apply_of_not_adj [DecidableRel G.Adj] (φ : G.UnitGain) {i j : V}
    (h : ¬ G.Adj i j) : φ.adjMatrix i j = 0 := by simp [adjMatrix_apply, h]
@[simp] theorem adjMatrix_one [DecidableRel G.Adj] :
    (1 : G.UnitGain).adjMatrix = G.adjMatrix ℂ := by
  ext i j; simp only [adjMatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
@[simp] theorem adjMatrix_neg [DecidableRel G.Adj] (φ : G.UnitGain) :
    (-φ).adjMatrix = -φ.adjMatrix := by
  ext i j; simp only [adjMatrix_apply, Matrix.neg_apply]; split_ifs <;> simp

/-- The unit-gain adjacency matrix `φ.adjMatrix` is Hermitian. -/
theorem isHermitian_adjMatrix [DecidableRel G.Adj] (φ : G.UnitGain) :
    φ.adjMatrix.IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : G.Adj i j
  · rw [adjMatrix_apply_of_adj _ h.symm, adjMatrix_apply_of_adj _ h, Complex.star_def,
      ← φ.coe_apply_symm h.symm]
  · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
    rw [adjMatrix_apply_of_not_adj _ h', adjMatrix_apply_of_not_adj _ h, star_zero]

private lemma conjTranspose_diagonal_circle_mul_self [Fintype V] [DecidableEq V]
    (ζ : V → Circle) :
    (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * (Matrix.diagonal fun v ↦ (ζ v : ℂ)) = 1 := by
  ext i j
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with h
  · rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  · rfl

private lemma diagonal_circle_mul_conjTranspose_self [Fintype V] [DecidableEq V]
    (ζ : V → Circle) :
    (Matrix.diagonal fun v ↦ (ζ v : ℂ)) * (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ = 1 := by
  ext i j
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with h
  · rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  · rfl

private lemma isUnit_diagonal_circle [Fintype V] [DecidableEq V] (ζ : V → Circle) :
    IsUnit (Matrix.diagonal fun v ↦ (ζ v : ℂ)) :=
  ⟨⟨Matrix.diagonal fun v ↦ (ζ v : ℂ), (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ,
    diagonal_circle_mul_conjTranspose_self ζ, conjTranspose_diagonal_circle_mul_self ζ⟩, rfl⟩

/-- Unitary diagonal conjugation of the gain adjacency matrix under switching:
`(φ.switch ζ).adjMatrix = Uᴴ * φ.adjMatrix * U` for `U = Matrix.diagonal (fun v ↦ (ζ v : ℂ))`. -/
theorem adjMatrix_switch [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (ζ : V → Circle) :
    (φ.switch ζ).adjMatrix =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * φ.adjMatrix *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  ext i j
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    adjMatrix_apply, Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj]
  split_ifs <;> simp [switch_apply]

/-- The weighted complex gain adjacency matrix `A_w(G, φ)` with symmetric edge weights `w`. -/
def weightedAdjMatrix [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ) : Matrix V V ℂ :=
  Matrix.of fun i j ↦ if h : G.Adj i j then (w s(i, j) : ℂ) * (φ.toFun i j h : ℂ) else 0

theorem weightedAdjMatrix_def [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ) :
    φ.weightedAdjMatrix w =
      Matrix.of fun i j ↦ if h : G.Adj i j then (w s(i, j) : ℂ) * (φ.toFun i j h : ℂ) else 0 :=
  rfl
@[simp, grind =] theorem weightedAdjMatrix_apply [DecidableRel G.Adj] (φ : G.UnitGain)
    (w : Sym2 V → ℝ) (i j : V) :
    φ.weightedAdjMatrix w i j =
      if h : G.Adj i j then (w s(i, j) : ℂ) * (φ.toFun i j h : ℂ) else 0 := rfl
theorem weightedAdjMatrix_apply_of_adj [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ)
    {i j : V} (h : G.Adj i j) :
    φ.weightedAdjMatrix w i j = (w s(i, j) : ℂ) * (φ.toFun i j h : ℂ) := by
  simp [weightedAdjMatrix_apply, h]
theorem weightedAdjMatrix_apply_of_not_adj [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ)
    {i j : V} (h : ¬ G.Adj i j) : φ.weightedAdjMatrix w i j = 0 := by
  simp [weightedAdjMatrix_apply, h]
@[simp] theorem weightedAdjMatrix_const_one [DecidableRel G.Adj] (φ : G.UnitGain) :
    φ.weightedAdjMatrix (fun _ ↦ 1) = φ.adjMatrix := by
  ext i j; simp only [weightedAdjMatrix_apply, adjMatrix_apply]; split_ifs <;> simp
theorem weightedAdjMatrix_one [DecidableRel G.Adj] :
    (1 : G.UnitGain).weightedAdjMatrix (fun _ ↦ 1) = G.adjMatrix ℂ := by simp

/-- The weighted gain adjacency matrix `φ.weightedAdjMatrix w` is Hermitian for every `w`. -/
theorem isHermitian_weightedAdjMatrix [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ) :
    (φ.weightedAdjMatrix w).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : G.Adj i j
  · rw [weightedAdjMatrix_apply_of_adj _ _ h.symm, weightedAdjMatrix_apply_of_adj _ _ h,
      star_mul]
    simp_rw [Complex.star_def]
    rw [Complex.conj_ofReal, ← φ.coe_apply_symm h.symm, Sym2.eq_swap, mul_comm]
  · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
    rw [weightedAdjMatrix_apply_of_not_adj _ _ h', weightedAdjMatrix_apply_of_not_adj _ _ h,
      star_zero]

/-- Unitary diagonal conjugation of the weighted gain adjacency matrix under switching. -/
theorem weightedAdjMatrix_switch [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (w : Sym2 V → ℝ) (ζ : V → Circle) :
    (φ.switch ζ).weightedAdjMatrix w =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * φ.weightedAdjMatrix w *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  ext i j
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    weightedAdjMatrix_apply, Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj]
  split_ifs
  · simp only [switch_apply, Circle.coe_mul, Circle.coe_inv]; ring
  · simp

/-- The weighted complex gain Laplacian `L_w(G, φ) = D_w(G) - A_w(G, φ)`. -/
def weightedLapMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (w : Sym2 V → ℝ) : Matrix V V ℂ :=
  G.weightedDegMatrix w - φ.weightedAdjMatrix w

theorem weightedLapMatrix_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (w : Sym2 V → ℝ) :
    φ.weightedLapMatrix w = G.weightedDegMatrix w - φ.weightedAdjMatrix w := rfl
@[simp, grind =] theorem weightedLapMatrix_apply_self [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ) (i : V) :
    φ.weightedLapMatrix w i i = ∑ j : V, if G.Adj i j then (w s(i, j) : ℂ) else 0 := by
  simp [weightedLapMatrix_def]
@[simp, grind =] theorem weightedLapMatrix_apply_of_ne [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (w : Sym2 V → ℝ) {i j : V} (h : i ≠ j) :
    φ.weightedLapMatrix w i j =
      if hadj : G.Adj i j then -(w s(i, j) : ℂ) * (φ.toFun i j hadj : ℂ) else 0 := by
  simp only [weightedLapMatrix_def, Matrix.sub_apply, weightedDegMatrix_apply_of_ne G w h,
    zero_sub, weightedAdjMatrix_apply]
  split_ifs <;> simp [neg_mul]
@[simp] theorem weightedLapMatrix_one_const_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (1 : G.UnitGain).weightedLapMatrix (fun _ ↦ 1) = G.lapMatrix ℂ := by
  rw [weightedLapMatrix_def, weightedDegMatrix_const_one, weightedAdjMatrix_one, lapMatrix]
theorem isHermitian_weightedLapMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (w : Sym2 V → ℝ) : (φ.weightedLapMatrix w).IsHermitian :=
  (G.isHermitian_weightedDegMatrix w).sub (φ.isHermitian_weightedAdjMatrix w)

/-- Unitary diagonal conjugation of the weighted gain Laplacian under switching. -/
theorem weightedLapMatrix_switch [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (w : Sym2 V → ℝ) (ζ : V → Circle) :
    (φ.switch ζ).weightedLapMatrix w =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * φ.weightedLapMatrix w *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  have hdeg :
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * G.weightedDegMatrix w *
          (Matrix.diagonal fun v ↦ (ζ v : ℂ)) = G.weightedDegMatrix w := by
    rw [Matrix.diagonal_conjTranspose, weightedDegMatrix_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        mul_right_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    · simp [h]
  rw [weightedLapMatrix_def, weightedLapMatrix_def, Matrix.mul_sub, Matrix.sub_mul, hdeg,
    weightedAdjMatrix_switch]

end Matrices

end UnitGain

/-! #### Weighted Gain Incidence Matrix -/

namespace UnitGain

section IncidenceFactorization

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The weighted complex oriented incidence matrix `B(G, φ, w, ori) : Matrix V G.edgeFinset ℂ`
associated with an edge orientation `ori : G.EdgeOrientation`. -/
noncomputable def weightedIncMatrix (φ : G.UnitGain) (w : Sym2 V → ℝ) (ori : G.EdgeOrientation) :
    Matrix V G.edgeFinset ℂ :=
  Matrix.of fun i e ↦
    if i = ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩ then
      (φ.toFun (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
        (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
        (ori.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ) * (Real.sqrt (w e.val) : ℂ)
    else if i = ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩ then -(Real.sqrt (w e.val) : ℂ)
    else 0

theorem weightedIncMatrix_def (φ : G.UnitGain) (w : Sym2 V → ℝ) (ori : G.EdgeOrientation) :
    φ.weightedIncMatrix w ori =
      Matrix.of fun i e ↦
        if i = ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩ then
          (φ.toFun (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
            (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
            (ori.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ) * (Real.sqrt
                (w e.val) : ℂ)
        else if i = ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩ then -(Real.sqrt (w e.val) : ℂ)
        else 0 := rfl

@[simp, grind =] theorem weightedIncMatrix_apply_src (φ : G.UnitGain) (w : Sym2 V → ℝ)
    (ori : G.EdgeOrientation) (e : G.edgeFinset) :
    φ.weightedIncMatrix w ori (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩) e =
      (φ.toFun (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
        (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
        (ori.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ) * (Real.sqrt
            (w e.val) : ℂ) := by
  simp [weightedIncMatrix_def]

@[simp, grind =] theorem weightedIncMatrix_apply_dst (φ : G.UnitGain) (w : Sym2 V → ℝ)
    (ori : G.EdgeOrientation) (e : G.edgeFinset) :
    φ.weightedIncMatrix w ori (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) e =
      -(Real.sqrt (w e.val) : ℂ) := by
  have hne : ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩ ≠
      ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩ :=
    (ori.src_ne_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩).symm
  simp [weightedIncMatrix_def, hne]

theorem weightedIncMatrix_apply_of_notMem (φ : G.UnitGain) (w : Sym2 V → ℝ)
    (ori : G.EdgeOrientation) {i : V} {e : G.edgeFinset} (hi : i ∉ e.val) :
    φ.weightedIncMatrix w ori i e = 0 := by
  have h1 : i ≠ ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩ := fun h ↦
    hi (by rw [← ori.mk_eq ⟨e.val, G.mem_edgeFinset.mp e.property⟩, h]; exact Sym2.mem_mk_left _ _)
  have h2 : i ≠ ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩ := fun h ↦
    hi (by rw [← ori.mk_eq ⟨e.val, G.mem_edgeFinset.mp e.property⟩, h]; exact Sym2.mem_mk_right _ _)
  simp [weightedIncMatrix_def, h1, h2]

/-- Left unitary diagonal scaling of the weighted gain incidence matrix under switching. -/
theorem weightedIncMatrix_switch (φ : G.UnitGain) (w : Sym2 V → ℝ) (ori : G.EdgeOrientation)
    (ζ : V → Circle) :
    (φ.switch ζ).weightedIncMatrix w ori =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * φ.weightedIncMatrix w ori *
        Matrix.diagonal fun e : G.edgeFinset ↦
          (ζ (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ) := by
  ext i e
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    weightedIncMatrix_def, Matrix.of_apply, Pi.star_apply, Complex.star_def,
    ← Circle.coe_inv_eq_conj]
  by_cases h1 : i = ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩
  · subst h1; simp only [↓reduceIte, switch_apply, Circle.coe_mul, Circle.coe_inv]; ring
  · by_cases h2 : i = ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩
    · subst h2
      simp only [h1, ↓reduceIte, mul_neg, neg_mul, Circle.coe_inv]
      rw [mul_right_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    · simp [h1, h2]

private lemma sum_edgeFinset_mem_eq_sum_incidenceFinset (i : V) (f : Sym2 V → ℂ) :
    (∑ e : G.edgeFinset, if i ∈ e.val then f e.val else 0) =
      ∑ e ∈ G.incidenceFinset i, f e := by
  rw [Finset.sum_coe_sort G.edgeFinset (fun x ↦ if i ∈ x then f x else 0),
    ← Finset.sum_filter, ← G.incidenceFinset_eq_filter]

/-- **Incidence factorization of the weighted gain Laplacian**: for nonnegative edge weights `w` on
`G.edgeFinset` and any edge orientation `ori`, `φ.weightedLapMatrix w = B * Bᴴ`. -/
theorem weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (ori : G.EdgeOrientation) :
    φ.weightedLapMatrix w =
      φ.weightedIncMatrix w ori * (φ.weightedIncMatrix w ori)ᴴ := by
  have hsqrt : ∀ e : G.edgeFinset,
      (Real.sqrt (w e.val) : ℂ) * star (Real.sqrt (w e.val) : ℂ) = (w e.val : ℂ) := fun e ↦ by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hw e.val e.property)]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_self]
    have hdeg := G.weightedDegMatrix_apply_self_eq_sum_incidenceFinset w i
    rw [weightedDegMatrix_apply_self] at hdeg
    rw [hdeg, ← sum_edgeFinset_mem_eq_sum_incidenceFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    let es : G.edgeSet := ⟨e.val, G.mem_edgeFinset.mp e.property⟩
    rw [Matrix.conjTranspose_apply]
    by_cases h1 : i = ori.src es
    · have hmem : i ∈ e.val := by rw [← ori.mk_eq es, h1]; exact Sym2.mem_mk_left _ _
      simp only [hmem, ↓reduceIte]
      rw [h1, φ.weightedIncMatrix_apply_src w ori e]
      calc (w e.val : ℂ)
          = ((φ.toFun (ori.src es) (ori.dst es) (ori.adj_src_dst es) : ℂ) *
              (φ.toFun (ori.dst es) (ori.src es) (ori.adj_src_dst es).symm : ℂ)) *
              ((Real.sqrt (w e.val) : ℂ) * star (Real.sqrt (w e.val) : ℂ)) := by
            rw [φ.coe_apply_mul_symm, hsqrt e, one_mul]
        _ = _ := by
            rw [star_mul]; simp_rw [Complex.star_def]
            rw [← φ.coe_apply_symm (ori.adj_src_dst es)]; ring
    · by_cases h2 : i = ori.dst es
      · have hmem : i ∈ e.val := by rw [← ori.mk_eq es, h2]; exact Sym2.mem_mk_right _ _
        simp only [hmem, ↓reduceIte]
        rw [h2, φ.weightedIncMatrix_apply_dst w ori e, star_neg, neg_mul_neg]
        exact (hsqrt e).symm
      · have hnmem : i ∉ e.val := by rw [← ori.mk_eq es, Sym2.mem_iff]; exact not_or.mpr ⟨h1, h2⟩
        simp only [hnmem, ↓reduceIte]
        rw [φ.weightedIncMatrix_apply_of_notMem w ori hnmem, zero_mul]
  · rw [weightedLapMatrix_apply_of_ne φ w hij]
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceDIte]
      let e₀ : G.edgeFinset := ⟨s(i, j), G.mem_edgeFinset.mpr hadj⟩
      let es₀ : G.edgeSet := ⟨e₀.val, G.mem_edgeFinset.mp e₀.property⟩
      rw [Finset.sum_eq_single e₀]
      · rw [Matrix.conjTranspose_apply]
        rcases Sym2.eq_iff.mp (ori.mk_eq es₀) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hBi : φ.weightedIncMatrix w ori i e₀ =
              (φ.toFun i j hadj : ℂ) * (Real.sqrt (w e₀.val) : ℂ) := by
            calc φ.weightedIncMatrix w ori i e₀
                = φ.weightedIncMatrix w ori (ori.src es₀) e₀ := by rw [h1]
              _ = _ := φ.weightedIncMatrix_apply_src w ori e₀
              _ = _ := by rw [toFun_congr φ h1 h2 (ori.adj_src_dst es₀) hadj]
          have hBj : φ.weightedIncMatrix w ori j e₀ = -(Real.sqrt (w e₀.val) : ℂ) := by
            calc φ.weightedIncMatrix w ori j e₀
                = φ.weightedIncMatrix w ori (ori.dst es₀) e₀ := by rw [h2]
              _ = _ := φ.weightedIncMatrix_apply_dst w ori e₀
          rw [hBi, hBj, star_neg, mul_neg, mul_assoc, hsqrt e₀, show e₀.val = s(i, j) from rfl]
          ring
        · have hBi : φ.weightedIncMatrix w ori i e₀ = -(Real.sqrt (w e₀.val) : ℂ) := by
            calc φ.weightedIncMatrix w ori i e₀
                = φ.weightedIncMatrix w ori (ori.dst es₀) e₀ := by rw [h2]
              _ = _ := φ.weightedIncMatrix_apply_dst w ori e₀
          have hBj : φ.weightedIncMatrix w ori j e₀ =
              (φ.toFun (ori.src es₀) (ori.dst es₀) (ori.adj_src_dst es₀) : ℂ) *
                (Real.sqrt (w e₀.val) : ℂ) := by
            calc φ.weightedIncMatrix w ori j e₀
                = φ.weightedIncMatrix w ori (ori.src es₀) e₀ := by rw [h1]
              _ = _ := φ.weightedIncMatrix_apply_src w ori e₀
          calc -(w s(i, j) : ℂ) * (φ.toFun i j hadj : ℂ)
              = -((φ.toFun (ori.dst es₀) (ori.src es₀) (ori.adj_src_dst es₀).symm : ℂ) *
                  ((Real.sqrt (w e₀.val) : ℂ) * star (Real.sqrt (w e₀.val) : ℂ))) := by
                rw [toFun_congr φ h2 h1 (ori.adj_src_dst es₀).symm hadj, hsqrt e₀]; ring
            _ = _ := by
                rw [hBi, hBj, star_mul]
                simp_rw [Complex.star_def]
                rw [← φ.coe_apply_symm (ori.adj_src_dst es₀)]
                ring
      · intro e _ hne
        have hnot_both : ¬ (i ∈ e.val ∧ j ∈ e.val) := fun ⟨hi, hj⟩ ↦
          hne (Subtype.ext ((Sym2.mem_and_mem_iff hij).mp ⟨hi, hj⟩))
        rcases not_and_or.mp hnot_both with hi | hj
        · rw [φ.weightedIncMatrix_apply_of_notMem w ori hi, zero_mul]
        · rw [Matrix.conjTranspose_apply, φ.weightedIncMatrix_apply_of_notMem w ori hj,
            star_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
    · simp only [hadj, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot_both : ¬ (i ∈ e.val ∧ j ∈ e.val) := fun ⟨hi, hj⟩ ↦ by
        have heq : e.val = s(i, j) := (Sym2.mem_and_mem_iff hij).mp ⟨hi, hj⟩
        have hedge : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
        rw [heq, mem_edgeSet] at hedge
        exact hadj hedge
      rcases not_and_or.mp hnot_both with hi | hj
      · rw [φ.weightedIncMatrix_apply_of_notMem w ori hi, zero_mul]
      · rw [Matrix.conjTranspose_apply, φ.weightedIncMatrix_apply_of_notMem w ori hj,
          star_zero, mul_zero]

/-- **Positive semidefiniteness** of the weighted gain Laplacian for nonnegative edge weights. -/
theorem posSemidef_weightedLapMatrix (φ : G.UnitGain) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    (φ.weightedLapMatrix w).PosSemidef := by
  rw [φ.weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose hw G.defaultOrientation]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Entrywise action of `(φ.weightedIncMatrix w ori)ᴴ` on a vertex vector `x : V → ℂ`. -/
theorem conjTranspose_weightedIncMatrix_mulVec_apply (φ : G.UnitGain) (w : Sym2 V → ℝ)
    (ori : G.EdgeOrientation) (x : V → ℂ) (e : G.edgeFinset) :
    ((φ.weightedIncMatrix w ori)ᴴ *ᵥ x) e =
      (Real.sqrt (w e.val) : ℂ) *
        ((φ.toFun (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
            (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
            (ori.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ)⁻¹ *
          x (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩) -
          x (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)) := by
  let es : G.edgeSet := ⟨e.val, G.mem_edgeFinset.mp e.property⟩
  have huv : ori.src es ≠ ori.dst es := ori.src_ne_dst es
  have hsum :
      ((φ.weightedIncMatrix w ori)ᴴ *ᵥ x) e =
        ∑ i : V, star (φ.weightedIncMatrix w ori i e) * x i := rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (ori.src es)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ (ori.dst es)⟩),
    ← add_assoc]
  have hzero :
      (∑ i ∈ (Finset.univ.erase (ori.src es)).erase (ori.dst es),
        star (φ.weightedIncMatrix w ori i e) * x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi2 : i ≠ ori.dst es := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ ori.src es := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hnot : i ∉ e.val := by rw [← ori.mk_eq es, Sym2.mem_iff]; exact not_or.mpr ⟨hi1, hi2⟩
    rw [φ.weightedIncMatrix_apply_of_notMem w ori hnot, star_zero, zero_mul]
  rw [hzero, add_zero, φ.weightedIncMatrix_apply_src w ori e,
    φ.weightedIncMatrix_apply_dst w ori e, star_mul, star_neg]
  simp_rw [Complex.star_def]
  rw [Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  ring

/-- Quadratic-form identity for the weighted gain Laplacian with nonnegative edge weights. -/
theorem dotProduct_weightedLapMatrix_mulVec (φ : G.UnitGain) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (ori : G.EdgeOrientation) (x : V → ℂ) :
    star x ⬝ᵥ (φ.weightedLapMatrix w *ᵥ x) =
      ∑ e : G.edgeFinset,
        (w e.val : ℂ) *
          star ((φ.toFun (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
              (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
              (ori.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ)⁻¹ *
              x (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩) -
              x (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)) *
            ((φ.toFun (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
              (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)
              (ori.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩) : ℂ)⁻¹ *
              x (ori.src ⟨e.val, G.mem_edgeFinset.mp e.property⟩) -
              x (ori.dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩)) := by
  rw [φ.weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose hw ori, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (φ.weightedIncMatrix w ori),
    ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Pi.star_apply, conjTranspose_weightedIncMatrix_mulVec_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hsq : (Real.sqrt (w e.val) : ℂ) * (Real.sqrt (w e.val) : ℂ) = (w e.val : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw e.val e.property)]
  rw [mul_assoc _ (Real.sqrt (w e.val) : ℂ), ← mul_assoc (Real.sqrt (w e.val) : ℂ), hsq]
  ring

/-- Kernel identification between `φ.weightedLapMatrix w` and `(φ.weightedIncMatrix w ori)ᴴ`. -/
theorem ker_weightedLapMatrix_eq_ker_conjTranspose_weightedIncMatrix (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (ori : G.EdgeOrientation) :
    LinearMap.ker (φ.weightedLapMatrix w).mulVecLin =
      LinearMap.ker (φ.weightedIncMatrix w ori)ᴴ.mulVecLin := by
  have h := Matrix.ker_mulVecLin_conjTranspose_mul_self (φ.weightedIncMatrix w ori)ᴴ
  simpa [Matrix.conjTranspose_conjTranspose,
    ← φ.weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose hw ori] using h

/-- Kernel characterization of `φ.weightedLapMatrix w` for strictly positive edge weights:
`x ∈ ker L` iff `x u = (φ.toFun u v h : ℂ) * x v` for every adjacent pair `u ~ v`. -/
theorem mem_ker_weightedLapMatrix_iff (φ : G.UnitGain) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 < w e) (x : V → ℂ) :
    x ∈ LinearMap.ker (φ.weightedLapMatrix w).mulVecLin ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v), x u = (φ.toFun u v h : ℂ) * x v := by
  have hw0 : ∀ e ∈ G.edgeFinset, 0 ≤ w e := fun e he ↦ (hw e he).le
  rw [φ.ker_weightedLapMatrix_eq_ker_conjTranspose_weightedIncMatrix hw0 G.defaultOrientation,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hx u v huv ↦ ?_, fun hx ↦ ?_⟩
  · let e : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
    let es : G.edgeSet := ⟨e.val, G.mem_edgeFinset.mp e.property⟩
    have hxe := congr_fun hx e
    rw [Pi.zero_apply, conjTranspose_weightedIncMatrix_mulVec_apply] at hxe
    have hsqrt_ne : (Real.sqrt (w e.val) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw e.val e.property)).ne'
    have hdiff := sub_eq_zero.mp ((mul_eq_zero.mp hxe).resolve_left hsqrt_ne)
    have hpair := G.defaultOrientation.mk_eq es
    generalize hd : G.defaultOrientation.adj_src_dst es = hadj_e
    rcases Sym2.eq_iff.mp hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hφ : φ.toFun (G.defaultOrientation.src es) (G.defaultOrientation.dst es)
          hadj_e = φ.toFun u v huv := toFun_congr φ hu hv hadj_e huv
      change (φ.toFun (G.defaultOrientation.src es) (G.defaultOrientation.dst es) hadj_e : ℂ)⁻¹ *
          x (G.defaultOrientation.src es) = x (G.defaultOrientation.dst es) at hdiff
      rw [hφ, hu, hv] at hdiff
      rw [← hdiff, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    · have hφ : φ.toFun (G.defaultOrientation.src es) (G.defaultOrientation.dst es)
          hadj_e = φ.toFun v u huv.symm := toFun_congr φ hu hv hadj_e huv.symm
      change (φ.toFun (G.defaultOrientation.src es) (G.defaultOrientation.dst es) hadj_e : ℂ)⁻¹ *
          x (G.defaultOrientation.src es) = x (G.defaultOrientation.dst es) at hdiff
      rw [hφ, hu, hv, apply_symm, Circle.coe_inv, inv_inv] at hdiff
      exact hdiff.symm
  · ext e
    rw [Pi.zero_apply, conjTranspose_weightedIncMatrix_mulVec_apply,
      hx (G.defaultOrientation.adj_src_dst ⟨e.val, G.mem_edgeFinset.mp e.property⟩), ← mul_assoc,
      inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul, sub_self, mul_zero]

/-- Along any walk `p : G.Walk u v`, `x ∈ ker L` satisfies `x u = (p.gain φ : ℂ) * x v`. -/
theorem eq_walk_gain_mul_of_mem_ker_weightedLapMatrix (φ : G.UnitGain) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 < w e) {x : V → ℂ}
    (hx : x ∈ LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) {u v : V} (p : G.Walk u v) :
    x u = (p.gain φ : ℂ) * x v := by
  have hadj := (φ.mem_ker_weightedLapMatrix_iff hw x).mp hx
  induction p with
  | nil => simp
  | cons h _ ih => rw [Walk.gain_cons, Circle.coe_mul, mul_assoc, ← ih]; exact hadj h

/-! #### Switching and graph isomorphism invariance of gain Laplacians -/

theorem det_weightedLapMatrix_switch (φ : G.UnitGain) (w : Sym2 V → ℝ) (ζ : V → Circle) :
    ((φ.switch ζ).weightedLapMatrix w).det = (φ.weightedLapMatrix w).det := by
  rw [weightedLapMatrix_switch, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, conjTranspose_diagonal_circle_mul_self, Matrix.det_one, one_mul]

theorem finrank_ker_weightedLapMatrix_switch (φ : G.UnitGain) (w : Sym2 V → ℝ) (ζ : V → Circle) :
    Module.finrank ℂ (LinearMap.ker ((φ.switch ζ).weightedLapMatrix w).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) := by
  let U : Matrix V V ℂ := Matrix.diagonal fun v ↦ (ζ v : ℂ)
  have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp (isUnit_diagonal_circle ζ)
  have hU_conj : IsUnit Uᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact IsUnit.map (starRingEnd ℂ) hU
  have hrank : ((φ.switch ζ).weightedLapMatrix w).rank = (φ.weightedLapMatrix w).rank := by
    rw [weightedLapMatrix_switch]
    change (Uᴴ * φ.weightedLapMatrix w * U).rank = (φ.weightedLapMatrix w).rank
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U _ hU,
      Matrix.rank_mul_eq_right_of_isUnit_det Uᴴ _ hU_conj]
  have hnull₁ := ((φ.switch ζ).weightedLapMatrix w).mulVecLin.finrank_range_add_finrank_ker
  have hnull₂ := (φ.weightedLapMatrix w).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Module.finrank_pi] at hnull₁ hnull₂
  omega

theorem posSemidef_weightedLapMatrix_switch_iff (φ : G.UnitGain) (w : Sym2 V → ℝ) (ζ : V → Circle) :
    ((φ.switch ζ).weightedLapMatrix w).PosSemidef ↔ (φ.weightedLapMatrix w).PosSemidef := by
  rw [weightedLapMatrix_switch, ← Matrix.star_eq_conjTranspose]
  exact Matrix.IsUnit.posSemidef_star_left_conjugate_iff (isUnit_diagonal_circle ζ)

theorem posDef_weightedLapMatrix_switch_iff (φ : G.UnitGain) (w : Sym2 V → ℝ) (ζ : V → Circle) :
    ((φ.switch ζ).weightedLapMatrix w).PosDef ↔ (φ.weightedLapMatrix w).PosDef := by
  rw [weightedLapMatrix_switch, ← Matrix.star_eq_conjTranspose]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_diagonal_circle ζ)

end IncidenceFactorization

end UnitGain

section Isomorphism

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem Iso.reindex_adjMatrix_unitGain [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : H.UnitGain) :
    (φ.pullback e.toHom).adjMatrix = φ.adjMatrix.submatrix e e := by
  ext i j
  simp [UnitGain.adjMatrix_apply, Matrix.submatrix_apply, UnitGain.pullback_apply, e.map_rel_iff]

theorem Iso.reindex_weightedAdjMatrix_unitGain [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (φ : H.UnitGain) (w : Sym2 W → ℝ) :
    (φ.pullback e.toHom).weightedAdjMatrix (fun s ↦ w (s.map e)) =
      (φ.weightedAdjMatrix w).submatrix e e := by
  ext i j
  simp [UnitGain.weightedAdjMatrix_apply, Matrix.submatrix_apply, UnitGain.pullback_apply,
    Sym2.map_mk, e.map_rel_iff]

theorem Iso.reindex_weightedDegMatrix [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (w : Sym2 W → ℝ) :
    G.weightedDegMatrix (fun s ↦ w (s.map e)) = (H.weightedDegMatrix w).submatrix e e := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [weightedDegMatrix_apply_self, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by simp [e.map_rel_iff]
  · simp [hij, e.injective.ne hij]

theorem Iso.reindex_weightedLapMatrix_unitGain [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : H.UnitGain) (w : Sym2 W → ℝ) :
    (φ.pullback e.toHom).weightedLapMatrix (fun s ↦ w (s.map e)) =
      (φ.weightedLapMatrix w).submatrix e e := by
  ext i j
  simp [UnitGain.weightedLapMatrix_def, e.reindex_weightedDegMatrix w,
    e.reindex_weightedAdjMatrix_unitGain φ w]

theorem Iso.det_weightedLapMatrix_unitGain_eq [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : H.UnitGain) (w : Sym2 W → ℝ) :
    ((φ.pullback e.toHom).weightedLapMatrix (fun s ↦ w (s.map e))).det =
      (φ.weightedLapMatrix w).det := by
  rw [e.reindex_weightedLapMatrix_unitGain φ w]
  exact Matrix.det_submatrix_equiv_self e.toEquiv (φ.weightedLapMatrix w)

theorem Iso.finrank_ker_weightedLapMatrix_unitGain_eq [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : H.UnitGain) (w : Sym2 W → ℝ) :
    Module.finrank ℂ
        (LinearMap.ker ((φ.pullback e.toHom).weightedLapMatrix
          (fun s ↦ w (s.map e))).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) := by
  have hrank :
      ((φ.pullback e.toHom).weightedLapMatrix (fun s ↦ w (s.map e))).rank =
        (φ.weightedLapMatrix w).rank := by
    rw [e.reindex_weightedLapMatrix_unitGain φ w]
    exact Matrix.rank_submatrix (φ.weightedLapMatrix w) e.toEquiv e.toEquiv
  have hnull₁ :=
    ((φ.pullback e.toHom).weightedLapMatrix
      (fun s ↦ w (s.map e))).mulVecLin.finrank_range_add_finrank_ker
  have hnull₂ := (φ.weightedLapMatrix w).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Module.finrank_pi] at hnull₁ hnull₂
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  omega

end Isomorphism

/-! ### 5. Nullity and Balance Dichotomy on Connected Graphs -/

section NullityDichotomy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a finite connected graph with strictly positive edge weights, the kernel of
`φ.weightedLapMatrix w` has dimension at most `1`. -/
theorem Connected.finrank_ker_weightedLapMatrix_le_one (hG : G.Connected) (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) ≤ 1 := by
  obtain ⟨v₀⟩ := hG.nonempty
  let eval : LinearMap.ker (φ.weightedLapMatrix w).mulVecLin →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x.val v₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective eval := by
    intro x y hxy
    have hdiff : (x - y).val ∈ LinearMap.ker (φ.weightedLapMatrix w).mulVecLin := (x - y).property
    have hzero : (x - y).val v₀ = 0 := sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp <| Subtype.ext <| funext fun u ↦ by
      obtain ⟨p⟩ := hG.preconnected u v₀
      simpa [hzero] using UnitGain.eq_walk_gain_mul_of_mem_ker_weightedLapMatrix φ hw hdiff p
  calc Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin)
      ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self ℂ

/-- On a finite connected graph with strictly positive edge weights, the nullity of
`φ.weightedLapMatrix w` is either `0` or `1`. -/
theorem Connected.finrank_ker_weightedLapMatrix_eq_zero_or_one (hG : G.Connected) (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) = 0 ∨
      Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) = 1 := by
  have hle := hG.finrank_ker_weightedLapMatrix_le_one φ hw; omega

/-- **Nullity-balance equivalence** on a finite connected graph with strictly positive edge weights:
`φ.IsBalanced ↔ Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) = 1`. -/
theorem Connected.isBalanced_iff_finrank_ker_weightedLapMatrix_eq_one (hG : G.Connected)
    (φ : G.UnitGain) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    φ.IsBalanced ↔ Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) = 1 := by
  refine ⟨fun hbal ↦ ?_, fun hdim ↦ ?_⟩
  · obtain ⟨ζ, hζ⟩ := (UnitGain.isBalanced_iff_exists_potential φ).mp hbal
    let x : V → ℂ := fun v ↦ (ζ v : ℂ)
    have hx_mem : x ∈ LinearMap.ker (φ.weightedLapMatrix w).mulVecLin := by
      rw [UnitGain.mem_ker_weightedLapMatrix_iff φ hw]
      intro u v h
      simp only [x, hζ u v h, Circle.coe_mul, Circle.coe_inv]
      rw [mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero (ζ v)), mul_one]
    obtain ⟨v₀⟩ := hG.nonempty
    have hx_ne : (⟨x, hx_mem⟩ : LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) ≠ 0 := fun h0 ↦
      Circle.coe_ne_zero (ζ v₀)
        (congrArg (fun z : LinearMap.ker (φ.weightedLapMatrix w).mulVecLin ↦ z.val v₀) h0)
    have hpos : 0 < Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) :=
      @Module.finrank_pos_iff ℂ _ _ _ _ _ |>.mpr ⟨⟨⟨x, hx_mem⟩, 0, hx_ne⟩⟩
    have hle := hG.finrank_ker_weightedLapMatrix_le_one φ hw
    omega
  · have hne : LinearMap.ker (φ.weightedLapMatrix w).mulVecLin ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim; exact one_ne_zero hdim.symm
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [UnitGain.isBalanced_iff_forall_closed_walk]
    intro u c
    have hxu_ne : x u ≠ 0 := fun hxu ↦ hx_ne <| funext fun v ↦ by
      obtain ⟨p⟩ := hG.preconnected v u
      simpa [hxu] using UnitGain.eq_walk_gain_mul_of_mem_ker_weightedLapMatrix φ hw hx_mem p
    have hcycle := UnitGain.eq_walk_gain_mul_of_mem_ker_weightedLapMatrix φ hw hx_mem c
    exact Circle.coe_eq_one.mp (mul_right_cancel₀ hxu_ne (by rw [one_mul, ← hcycle]))

theorem Connected.not_isBalanced_iff_finrank_ker_weightedLapMatrix_eq_zero (hG : G.Connected)
    (φ : G.UnitGain) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    ¬ φ.IsBalanced ↔ Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) = 0 := by
  rw [hG.isBalanced_iff_finrank_ker_weightedLapMatrix_eq_one φ hw]
  rcases hG.finrank_ker_weightedLapMatrix_eq_zero_or_one φ hw with h0 | h0 <;> simp [h0]

/-- **Determinant-balance equivalence** on a finite connected graph with strictly positive edge
weights: `φ.IsBalanced ↔ (φ.weightedLapMatrix w).det = 0`. -/
theorem Connected.isBalanced_iff_det_weightedLapMatrix_eq_zero (hG : G.Connected) (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    φ.IsBalanced ↔ (φ.weightedLapMatrix w).det = 0 := by
  have hker_det :
      Module.finrank ℂ (LinearMap.ker (φ.weightedLapMatrix w).mulVecLin) = 0 ↔
        (φ.weightedLapMatrix w).det ≠ 0 := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, Matrix.coe_mulVecLin,
      Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [← not_iff_not, hG.not_isBalanced_iff_finrank_ker_weightedLapMatrix_eq_zero φ hw]
  exact hker_det

/-- **Positive-definiteness dichotomy** on a finite connected graph with strictly positive edge
weights: `¬ φ.IsBalanced ↔ (φ.weightedLapMatrix w).PosDef`. -/
theorem Connected.not_isBalanced_iff_posDef_weightedLapMatrix (hG : G.Connected) (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    ¬ φ.IsBalanced ↔ (φ.weightedLapMatrix w).PosDef := by
  have hpsd : (φ.weightedLapMatrix w).PosSemidef :=
    φ.posSemidef_weightedLapMatrix fun e he ↦ (hw e he).le
  rw [hpsd.posDef_iff_det_ne_zero, hG.isBalanced_iff_det_weightedLapMatrix_eq_zero φ hw]

end NullityDichotomy

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `K_3` and `K_2` -/

section Witnesses

/-- Constant-`i` 3-cycle unit gain on `K_3 = ⊤ : SimpleGraph (Fin 3)`, assigning `i` along
`0 → 1 → 2 → 0` and `-i` along the reverse orientations. -/
noncomputable def k3CycleGain : (⊤ : SimpleGraph (Fin 3)).UnitGain where
  toFun u v _ := if v = u + 1 then Circle.exp (Real.pi / 2) else (Circle.exp (Real.pi / 2))⁻¹
  symm' u v h := by fin_cases u <;> fin_cases v <;> simp at h ⊢

theorem k3CycleGain_def : k3CycleGain =
    ⟨fun u v _ ↦ if v = u + 1 then Circle.exp (Real.pi / 2) else (Circle.exp (Real.pi / 2))⁻¹,
      k3CycleGain.symm'⟩ := rfl
@[simp, grind =] theorem k3CycleGain_apply {u v : Fin 3} (h : (⊤ : SimpleGraph (Fin 3)).Adj u v) :
    k3CycleGain.toFun u v h =
      if v = u + 1 then Circle.exp (Real.pi / 2) else (Circle.exp (Real.pi / 2))⁻¹ := rfl

private lemma coe_exp_pi_div_two : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

/-- The trivial unit gain `1` on `K_3` is balanced. -/
theorem isBalanced_one_top_fin_three :
    (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).IsBalanced := UnitGain.isBalanced_one

/-- The unit-weight gain Laplacian of `(K_3, 1)` has determinant `0`. -/
theorem det_weightedLapMatrix_one_top_fin_three :
    ((1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).weightedLapMatrix (fun _ ↦ 1)).det = 0 :=
  (connected_top.isBalanced_iff_det_weightedLapMatrix_eq_zero 1
    (fun _ _ ↦ zero_lt_one)).mp isBalanced_one_top_fin_three

/-- The unit-weight gain Laplacian of `(K_3, 1)` has nullity `1`. -/
theorem finrank_ker_weightedLapMatrix_one_top_fin_three :
    Module.finrank ℂ (LinearMap.ker ((1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).weightedLapMatrix
      (fun _ ↦ 1)).mulVecLin) = 1 :=
  (connected_top.isBalanced_iff_finrank_ker_weightedLapMatrix_eq_one 1
    (fun _ _ ↦ zero_lt_one)).mp isBalanced_one_top_fin_three

/-- The constant-`i` cycle gain `k3CycleGain` on `K_3` is unbalanced (`i^3 = -i ≠ 1`). -/
theorem not_isBalanced_k3CycleGain : ¬ k3CycleGain.IsBalanced := by
  intro hbal
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 := Walk.cons (v := 1) (by decide)
    (Walk.cons (v := 2) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil))
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ))
    ((UnitGain.isBalanced_iff_forall_closed_walk k3CycleGain).mp hbal c)
  simp only [c, Walk.gain_cons, Walk.gain_nil, mul_one, k3CycleGain_apply, Circle.coe_mul,
    Circle.coe_one] at hcoe
  norm_num [coe_exp_pi_div_two] at hcoe
  have him := congrArg Complex.im hcoe
  norm_num at him

/-- Concrete evaluation: the unit-weight gain Laplacian of `k3CycleGain` on `K_3` has determinant
`2` (hence nonzero). -/
theorem det_weightedLapMatrix_k3CycleGain :
    (k3CycleGain.weightedLapMatrix (fun _ ↦ 1)).det = 2 := by
  rw [Matrix.det_fin_three]
  have hdiag : ∀ i : Fin 3, k3CycleGain.weightedLapMatrix (fun _ ↦ 1) i i = 2 := fun i ↦ by
    rw [UnitGain.weightedLapMatrix_apply_self]; fin_cases i <;> norm_num [Fin.sum_univ_three]
  have hoff : ∀ i j : Fin 3, i ≠ j → k3CycleGain.weightedLapMatrix (fun _ ↦ 1) i j =
        if j = i + 1 then -Complex.I else Complex.I := fun i j hij ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj i j := hij
    rw [UnitGain.weightedLapMatrix_apply_of_ne k3CycleGain _ hij]
    simp only [hadj, ↓reduceDIte, k3CycleGain_apply]
    fin_cases i <;> fin_cases j <;> simp_all [Circle.coe_inv]
  rw [hdiag 0, hdiag 1, hdiag 2, hoff 0 1 (by decide), hoff 1 2 (by decide),
    hoff 2 0 (by decide), hoff 1 0 (by decide), hoff 2 1 (by decide), hoff 0 2 (by decide)]
  norm_num; ring_nf; norm_num [Complex.I_sq]

/-- The unit-weight gain Laplacian of `k3CycleGain` on `K_3` has nonzero determinant. -/
theorem det_weightedLapMatrix_k3CycleGain_ne_zero :
    (k3CycleGain.weightedLapMatrix (fun _ ↦ 1)).det ≠ 0 := by
  rw [det_weightedLapMatrix_k3CycleGain]; norm_num

/-- The unit-weight gain Laplacian of `k3CycleGain` on `K_3` has nullity `0`. -/
theorem finrank_ker_weightedLapMatrix_k3CycleGain :
    Module.finrank ℂ
      (LinearMap.ker (k3CycleGain.weightedLapMatrix (fun _ ↦ 1)).mulVecLin) = 0 :=
  (connected_top.not_isBalanced_iff_finrank_ker_weightedLapMatrix_eq_zero k3CycleGain
    (fun _ _ ↦ zero_lt_one)).mp not_isBalanced_k3CycleGain

/-- The unit-weight gain Laplacian of `k3CycleGain` on `K_3` is positive definite. -/
theorem posDef_weightedLapMatrix_k3CycleGain : (k3CycleGain.weightedLapMatrix (fun _ ↦ 1)).PosDef :=
  (connected_top.not_isBalanced_iff_posDef_weightedLapMatrix k3CycleGain
    (fun _ _ ↦ zero_lt_one)).mp not_isBalanced_k3CycleGain

/-- The constant `-1` gain on `K_3` is anti-balanced. -/
theorem isAntiBalanced_neg_one_top_fin_three :
    (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).IsAntiBalanced := UnitGain.isAntiBalanced_neg_one

/-- The constant `-1` gain on `K_3` is not balanced. -/
theorem not_isBalanced_neg_one_top_fin_three :
    ¬ (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).IsBalanced := by
  intro hbal
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 := Walk.cons (v := 1) (by decide)
    (Walk.cons (v := 2) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil))
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ))
    ((UnitGain.isBalanced_iff_forall_closed_walk _).mp hbal c)
  simp only [c, Walk.gain_neg, Walk.gain_one, mul_one, Walk.length_cons, Walk.length_nil] at hcoe
  norm_num at hcoe

/-- The constant `-1` gain on `K_2` is balanced (with potential `![1, -1]`). -/
theorem isBalanced_neg_one_top_fin_two : (-1 : (⊤ : SimpleGraph (Fin 2)).UnitGain).IsBalanced := by
  rw [UnitGain.isBalanced_iff_exists_potential]
  refine ⟨fun v ↦ if v = 0 then 1 else -1, fun u v h ↦ ?_⟩
  apply Circle.ext
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · exact absurd (hu.trans hv.symm) h
  · simp [hu, hv]
  · simp [hu, hv]
  · exact absurd (by omega : u = v) h
end Witnesses
end SimpleGraph
