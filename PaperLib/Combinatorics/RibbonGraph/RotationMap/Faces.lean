module

public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Faces, Corner Discharging, and Facial Walk Geometry on Rotation Systems

Combinatorial map theory on `SimpleGraph.IsGraphRotation` and `SimpleGraph.rotationGenus`
(`PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus`):

1. **Faces, Euler's formula, and corner-based discharging**: `rotationFacePerm`, `RotationFace`
   (with computable `DecidableEq` and `Fintype`), `rotationFaceOf`, `rotationFaceDarts`,
   `rotationFaceDegree`, face-degree handshaking, connected Euler formula
   `|V| - |E| + |F| = 2 - 2g`, and exact corner-discharging conservation (`initialVertexCharge`,
   `initialFaceCharge`, `dischargedVertexCharge`, `dischargedFaceCharge`).
2. **Facial walk geometry, cyclic vertex order, and cyclic counting**: minimum degree `≥ 2`
   prevents facial backtracking and forces every face degree `≥ 3`; cyclic enumerations
   `faceCycleEquiv` and `vertexCycleEquiv`; simple boundary cycles for `3`-, `4`-, and `5`-faces;
   and cyclic `Fin n` counting inequalities.

## Main declarations

* `SimpleGraph.rotationFacePerm`, `SimpleGraph.RotationFace`, `SimpleGraph.rotationFaceOf`,
  `SimpleGraph.rotationFaceDarts`, `SimpleGraph.rotationFaceDegree`,
  `SimpleGraph.sum_rotationFaceDegree_eq_card_dart`,
  `SimpleGraph.sum_rotationFaceDegree_eq_two_mul_card_edges`,
  `SimpleGraph.euler_formula_of_isGraphRotation`.
* `SimpleGraph.initialVertexCharge`, `SimpleGraph.initialFaceCharge`,
  `SimpleGraph.sum_initialCharge_eq`, `SimpleGraph.dischargedVertexCharge`,
  `SimpleGraph.dischargedFaceCharge`, `SimpleGraph.sum_dischargedCharge_eq_sum_initialCharge`,
  `SimpleGraph.sum_dischargedCharge_le_zero_of_rotationGenus_le_one`.
* `SimpleGraph.rotationFacePerm_snd_ne_fst`, `SimpleGraph.three_le_rotationFaceDegree`,
  `SimpleGraph.faceCycleEquiv`, `SimpleGraph.faceCycleEquiv_add_one`,
  `SimpleGraph.threeFace_spec`, `SimpleGraph.fourFace_spec`, `SimpleGraph.fiveFace_spec`,
  `SimpleGraph.vertexCycleEquiv`, `SimpleGraph.vertexCycleEquiv_add_one`,
  `SimpleGraph.two_mul_card_sub_le_card_adj_cyclic`,
  `SimpleGraph.card_filter_le_div_two_of_no_adj_cyclic`.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Faces, Face Degrees, Euler's Formula, and Discharging -/

section Faces

variable {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)

/-- The **facial walk permutation** `ρ⁻¹ * dartSymmPerm G` on `G.Dart`, sending `d ↦ ρ⁻¹ d.symm`
so successive darts traverse an oriented face boundary head-to-tail. -/
def rotationFacePerm : Perm G.Dart := ρ⁻¹ * dartSymmPerm G

lemma rotationFacePerm_def : rotationFacePerm G ρ = ρ⁻¹ * dartSymmPerm G := rfl

@[simp, grind =] lemma rotationFacePerm_apply (d : G.Dart) :
    rotationFacePerm G ρ d = ρ⁻¹ d.symm := rfl

/-- Applying `rotationFacePerm G ρ` to `(ρ d).symm` recovers `d`. -/
theorem rotationFacePerm_rot_symm (d : G.Dart) :
    rotationFacePerm G ρ (ρ d).symm = d := by simp [rotationFacePerm_apply]

/-- Along a graph rotation system `ρ`, each facial step starts at the head of the previous dart. -/
theorem rotationFacePerm_fst {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (d : G.Dart) : (rotationFacePerm G ρ d).fst = d.snd := by
  rw [rotationFacePerm_apply, hρ.fst_inv_apply]; rfl

/-- `rotationFacePerm G ρ` and `dartSymmPerm G * ρ` are inverses, hence share the same cycle
count. -/
theorem orbitCount_rotationFacePerm [Finite V] :
    orbitCount (rotationFacePerm G ρ) = orbitCount (dartSymmPerm G * ρ) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hinv : (rotationFacePerm G ρ)⁻¹ = dartSymmPerm G * ρ := by
    rw [rotationFacePerm_def, mul_inv_rev, inv_inv,
      show (dartSymmPerm G)⁻¹ = dartSymmPerm G from
        inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun d ↦ by simp)]
  rw [← orbitCount_inv, hinv]

/-- The **faces** of a rotation system `ρ` on `G`: cycles of `rotationFacePerm G ρ`. -/
def RotationFace : Type _ := Quotient (SameCycle.setoid (rotationFacePerm G ρ))

/-- Computable `DecidableEq` on `SimpleGraph.RotationFace`. -/
instance instDecidableEqRotationFace [Fintype G.Dart] [DecidableEq G.Dart] :
    DecidableEq (RotationFace G ρ) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (SameCycle (rotationFacePerm G ρ))))

/-- Computable `Fintype` on `SimpleGraph.RotationFace`. -/
instance instFintypeRotationFace [Fintype G.Dart] [DecidableEq G.Dart] :
    Fintype (RotationFace G ρ) :=
  @Quotient.fintype _ _ (SameCycle.setoid (rotationFacePerm G ρ))
    (inferInstanceAs (DecidableRel (SameCycle (rotationFacePerm G ρ))))

/-- The face incident to a dart `d` under `ρ`. -/
def rotationFaceOf (d : G.Dart) : RotationFace G ρ :=
  Quotient.mk (SameCycle.setoid (rotationFacePerm G ρ)) d

lemma rotationFaceOf_def (d : G.Dart) :
    rotationFaceOf G ρ d = Quotient.mk (SameCycle.setoid (rotationFacePerm G ρ)) d := rfl

/-- Every face of `ρ` is represented by at least one dart. -/
theorem rotationFaceOf_surjective : Function.Surjective (rotationFaceOf G ρ) :=
  Quotient.mk_surjective

/-- Stepping along `rotationFacePerm G ρ` stays on the same face. -/
@[grind =] theorem rotationFaceOf_facePerm (d : G.Dart) :
    rotationFaceOf G ρ (rotationFacePerm G ρ d) = rotationFaceOf G ρ d :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl (rotationFacePerm G ρ) d))

@[simp] lemma rotationFaceOf_inv_symm (d : G.Dart) :
    rotationFaceOf G ρ (ρ.symm d.symm) = rotationFaceOf G ρ d :=
  rotationFaceOf_facePerm G ρ d

/-- Two darts bound the same face if and only if they lie in the same cycle of
`rotationFacePerm G ρ`. -/
theorem rotationFaceOf_eq_iff {d₁ d₂ : G.Dart} :
    rotationFaceOf G ρ d₁ = rotationFaceOf G ρ d₂ ↔ (rotationFacePerm G ρ).SameCycle d₁ d₂ :=
  ⟨Quotient.exact, @Quotient.sound _ (SameCycle.setoid (rotationFacePerm G ρ)) d₁ d₂⟩

@[simp] theorem rotationFaceOf_rot_symm (d : G.Dart) :
    rotationFaceOf G ρ (ρ d).symm = rotationFaceOf G ρ d := by
  rw [← rotationFaceOf_facePerm G ρ (ρ d).symm, rotationFacePerm_rot_symm]

/-- The finset of darts bounding a face `f`. -/
def rotationFaceDarts [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) :
    Finset G.Dart := Finset.univ.filter (fun d ↦ rotationFaceOf G ρ d = f)

lemma rotationFaceDarts_def [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) :
    rotationFaceDarts G ρ f = Finset.univ.filter (fun d ↦ rotationFaceOf G ρ d = f) := rfl

@[simp, grind =] lemma mem_rotationFaceDarts_iff [Fintype G.Dart] [DecidableEq G.Dart]
    {f : RotationFace G ρ} {d : G.Dart} :
    d ∈ rotationFaceDarts G ρ f ↔ rotationFaceOf G ρ d = f := by simp [rotationFaceDarts_def]

/-- The degree (facial boundary walk length) of a face `f`. -/
def rotationFaceDegree [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) : ℕ :=
  (rotationFaceDarts G ρ f).card

lemma rotationFaceDegree_def [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) :
    rotationFaceDegree G ρ f = (rotationFaceDarts G ρ f).card := rfl

/-- Every face has positive degree. -/
theorem rotationFaceDegree_pos [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) :
    0 < rotationFaceDegree G ρ f := by
  obtain ⟨d, hd⟩ := rotationFaceOf_surjective G ρ f
  exact Finset.card_pos.mpr ⟨d, (mem_rotationFaceDarts_iff G ρ).mpr hd⟩

/-- Every face degree is nonzero, enabling modular arithmetic on
`Fin (rotationFaceDegree G ρ f)`. -/
instance instNeZeroRotationFaceDegree [Fintype G.Dart] [DecidableEq G.Dart]
    (f : RotationFace G ρ) : NeZero (rotationFaceDegree G ρ f) :=
  ⟨(rotationFaceDegree_pos G ρ f).ne'⟩

/-- The sum of face degrees equals the total number of darts. -/
theorem sum_rotationFaceDegree_eq_card_dart [Fintype G.Dart] [DecidableEq G.Dart] :
    ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f = Fintype.card G.Dart := by
  simpa [rotationFaceDegree_def, rotationFaceDarts_def] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G.Dart)
      (Finset.univ : Finset (RotationFace G ρ)) (rotationFaceOf G ρ)

/-- The sum of face degrees equals twice the number of edges of `G`. -/
theorem sum_rotationFaceDegree_eq_two_mul_card_edges [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f = 2 * G.edgeFinset.card := by
  rw [sum_rotationFaceDegree_eq_card_dart, dart_card_eq_twice_card_edges]

end Faces

section EulerAndDischarging

private lemma dartFst_surjective_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hd : Nonempty G.Dart) :
    Function.Surjective (fun d : G.Dart ↦ d.fst) := fun v ↦ by
  obtain ⟨d₀⟩ := hd
  by_cases hv : v = d₀.fst
  · exact ⟨d₀, hv.symm⟩
  · obtain ⟨p⟩ := hconn.preconnected v d₀.fst
    cases p with
    | nil => exact (hv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨⟨(v, w), hvw⟩, rfl⟩

/-- **Connected Euler Formula** for a graph rotation system: if `G` is finite, connected, and has
at least one dart, then `|V| - |E| + |F| = 2 - 2 * rotationGenus G ρ`. -/
theorem euler_formula_of_isGraphRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hconn : G.Connected) (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ) :
    (Fintype.card V : ℤ) - G.edgeFinset.card + Fintype.card (RotationFace G ρ) =
      2 - 2 * (rotationGenus G ρ : ℤ) := by
  have horb_comp :
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one
      (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart _ _ hd
      (isPretransitive_closure_of_connected hconn hρ)
  have htwo := two_mul_rotationGenus G ρ
  rw [horb_comp, dartEulerChar_def] at htwo
  have hV : orbitCount ρ = Fintype.card V := by
    let φ : Quotient (SameCycle.setoid ρ) → V :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ h ↦ (hρ d₁ d₂).mp h
    have hbij : Function.Bijective φ :=
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
          Quotient.sound ((hρ d₁ d₂).mpr h)) h,
       fun v ↦ let ⟨d, hd⟩ := dartFst_surjective_of_connected hconn hd v; ⟨Quotient.mk _ d, hd⟩⟩
    rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]
  have hE : involutionEdgeCount (dartSymmPerm G) = G.edgeFinset.card := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G)
    rw [dart_card_eq_twice_card_edges] at h1; omega
  have hF : orbitCount (dartSymmPerm G * ρ) = Fintype.card (RotationFace G ρ) := by
    rw [← orbitCount_rotationFacePerm G ρ, orbitCount_def, ← Nat.card_eq_fintype_card]; rfl
  rw [hV, hE, hF] at htwo; omega

/-- Initial vertex charge `deg(v) - 4` in $\mathbb{Q}$ for balanced vertex-face discharging. -/
def initialVertexCharge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℚ := (G.degree v : ℚ) - 4

lemma initialVertexCharge_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : initialVertexCharge G v = (G.degree v : ℚ) - 4 := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initial face charge `deg(f) - 4` in $\mathbb{Q}$ for balanced vertex-face discharging. -/
def initialFaceCharge (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : ℚ := (rotationFaceDegree G ρ f : ℚ) - 4

lemma initialFaceCharge_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : initialFaceCharge G ρ f = (rotationFaceDegree G ρ f : ℚ) - 4 := rfl

/-- Total initial vertex-plus-face charge equals `8 * (rotationGenus G ρ - 1)`. -/
theorem sum_initialCharge_eq {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hconn : G.Connected) (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ) :
    ∑ v : V, initialVertexCharge G v + ∑ f : RotationFace G ρ, initialFaceCharge G ρ f =
      8 * ((rotationGenus G ρ : ℚ) - 1) := by
  have heulerQ : (Fintype.card V : ℚ) - G.edgeFinset.card + Fintype.card (RotationFace G ρ) =
      2 - 2 * (rotationGenus G ρ : ℚ) := by
    exact_mod_cast euler_formula_of_isGraphRotation hconn hd hρ
  have hdegV : (∑ v : V, (G.degree v : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdegF : (∑ f : RotationFace G ρ, (rotationFaceDegree G ρ f : ℚ)) =
      2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  simp only [initialVertexCharge_def, initialFaceCharge_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdegV, hdegF]; linarith

/-- Discharged vertex charge after vertex-to-vertex transfers `τVV` and incoming dart-corner
transfers `τD`. -/
def dischargedVertexCharge (G : SimpleGraph V) [DecidableRel G.Adj]
    (τVV : V → V → ℚ) (τD : G.Dart → ℚ) (v : V) : ℚ :=
  initialVertexCharge G v + ∑ u : V, (τVV u v - τVV v u) +
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), τD d

lemma dischargedVertexCharge_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (τVV : V → V → ℚ) (τD : G.Dart → ℚ) (v : V) :
    dischargedVertexCharge G τVV τD v = initialVertexCharge G v +
      ∑ u : V, (τVV u v - τVV v u) +
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), τD d := rfl

/-- Discharged face charge after outgoing dart-corner transfers `τD`. -/
def dischargedFaceCharge (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (τD : G.Dart → ℚ) (f : RotationFace G ρ) : ℚ :=
  initialFaceCharge G ρ f - ∑ d ∈ rotationFaceDarts G ρ f, τD d

lemma dischargedFaceCharge_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (τD : G.Dart → ℚ) (f : RotationFace G ρ) :
    dischargedFaceCharge G ρ τD f =
      initialFaceCharge G ρ f - ∑ d ∈ rotationFaceDarts G ρ f, τD d := rfl

/-- **Exact Corner-Discharging Conservation**: arbitrary vertex-to-vertex transfers `τVV` and
face-to-vertex corner transfers `τD` conserve total charge. -/
theorem sum_dischargedCharge_eq_sum_initialCharge (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Perm G.Dart) (τVV : V → V → ℚ) (τD : G.Dart → ℚ) :
    ∑ v : V, dischargedVertexCharge G τVV τD v +
        ∑ f : RotationFace G ρ, dischargedFaceCharge G ρ τD f =
      ∑ v : V, initialVertexCharge G v + ∑ f : RotationFace G ρ, initialFaceCharge G ρ f := by
  have hVV : ∑ v : V, ∑ u : V, τVV u v - ∑ v : V, ∑ u : V, τVV v u = 0 := by
    rw [Finset.sum_comm]; exact sub_self _
  have hDV : ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), τD d =
      ∑ d : G.Dart, τD d := by
    simpa using Finset.sum_fiberwise (s := (Finset.univ : Finset G.Dart))
      (g := fun d : G.Dart ↦ d.fst) (f := τD)
  have hDF : ∑ f : RotationFace G ρ, ∑ d ∈ rotationFaceDarts G ρ f, τD d =
      ∑ d : G.Dart, τD d := by
    simpa [rotationFaceDarts_def] using Finset.sum_fiberwise
      (s := (Finset.univ : Finset G.Dart)) (g := rotationFaceOf G ρ) (f := τD)
  simp only [dischargedVertexCharge_def, dischargedFaceCharge_def, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hDV, hDF]; linarith

/-- On any connected finite simple graph with `rotationGenus G ρ ≤ 1`, the total discharged charge
is nonpositive. -/
theorem sum_dischargedCharge_le_zero_of_rotationGenus_le_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hconn : G.Connected) (hd : Nonempty G.Dart)
    (hρ : IsGraphRotation G ρ) (hg : rotationGenus G ρ ≤ 1)
    (τVV : V → V → ℚ) (τD : G.Dart → ℚ) :
    ∑ v : V, dischargedVertexCharge G τVV τD v +
        ∑ f : RotationFace G ρ, dischargedFaceCharge G ρ τD f ≤ 0 := by
  rw [sum_dischargedCharge_eq_sum_initialCharge, sum_initialCharge_eq hconn hd hρ]
  have hgQ : (rotationGenus G ρ : ℚ) ≤ 1 := by exact_mod_cast hg
  linarith

end EulerAndDischarging

/-! ### 2. Facial Walk Geometry, Cyclic Vertex Neighborhoods, and Cyclic Counting -/

section FacialWalkGeometry

private def dartFstEquivNeighborSet' {V : Type*} (G : SimpleGraph V) (v : V) :
    {d : G.Dart // d.fst = v} ≃ G.neighborSet v where
  toFun d := ⟨d.val.snd, by have h := d.val.adj; rw [d.property] at h; exact h⟩
  invFun w := ⟨⟨(v, w.val), w.property⟩, rfl⟩
  left_inv d := Subtype.ext (Dart.ext _ _ (Prod.ext d.property.symm rfl))
  right_inv _ := rfl

private lemma natCard_dart_fst_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Nat.card {d : G.Dart // d.fst = v} = G.degree v := by
  rw [Nat.card_congr (dartFstEquivNeighborSet' G v), Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree]

/-- If `d.snd` has degree at least `2`, the facial walk does not backtrack along `d.symm`. -/
theorem rotationFacePerm_snd_ne_fst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {d : G.Dart}
    (hdeg : 2 ≤ G.degree d.snd) :
    (rotationFacePerm G ρ d).snd ≠ d.fst := by
  intro heq
  have hfix_inv : ρ⁻¹ d.symm = d.symm :=
    Dart.ext _ _ (Prod.ext (rotationFacePerm_fst hρ d) heq)
  have hfix : ρ d.symm = d.symm := by
    have := congrArg ρ hfix_inv; simpa using this.symm
  have hall : ∀ e : G.Dart, e.fst = d.snd → e = d.symm := fun e he ↦ by
    obtain ⟨k, hk⟩ := (hρ d.symm e).mpr he.symm
    have hpow : ∀ m : ℤ, (ρ ^ m) d.symm = d.symm := fun m ↦
      Int.induction_on m rfl
        (fun _ ih ↦ by rw [zpow_add, zpow_one, Perm.mul_apply, hfix, ih])
        (fun _ ih ↦ by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, hfix_inv, ih])
    exact ((hpow k).symm.trans hk).symm
  have hsub : Subsingleton (G.neighborSet d.snd) :=
    ⟨fun a b ↦ Subtype.ext (congrArg (fun x : G.Dart ↦ x.snd)
      ((hall ⟨(d.snd, a.val), a.property⟩ rfl).trans (hall ⟨(d.snd, b.val), b.property⟩ rfl).symm))⟩
  have hle : G.degree d.snd ≤ 1 := by
    rw [← card_neighborSet_eq_degree]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Every face of a rotation system on a graph of minimum degree at least `2` has degree `≥ 3`. -/
theorem three_le_rotationFaceDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) (f : RotationFace G ρ) :
    3 ≤ rotationFaceDegree G ρ f := by
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective G ρ f
  let φ := rotationFacePerm G ρ; let d₁ := φ d; let d₂ := φ d₁
  have h10 : d₁ ≠ d := fun h ↦ d.fst_ne_snd
    ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (rotationFacePerm_fst hρ d))
  have h21 : d₂ ≠ d₁ := fun h ↦ d₁.fst_ne_snd
    ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (rotationFacePerm_fst hρ d₁))
  have h20 : d₂ ≠ d := fun h ↦ rotationFacePerm_snd_ne_fst hρ (hmin d.snd)
    ((rotationFacePerm_fst hρ d₁).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h))
  have hsub : ({d, d₁, d₂} : Finset G.Dart) ⊆ rotationFaceDarts G ρ (rotationFaceOf G ρ d) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_rotationFaceDarts_iff]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact rotationFaceOf_facePerm G ρ d
    · exact (rotationFaceOf_facePerm G ρ d₁).trans (rotationFaceOf_facePerm G ρ d)
  have hcard : ({d, d₁, d₂} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h21.symm]
    · simp [h10.symm, h20.symm]
  rw [rotationFaceDegree_def, ← hcard]; exact Finset.card_le_card hsub

/-- The degree of the face incident to `d₀` equals the minimal period of `d₀` under
`rotationFacePerm G ρ`. -/
lemma rotationFaceDegree_eq_minimalPeriod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (d₀ : G.Dart) :
    rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) =
      Function.minimalPeriod (rotationFacePerm G ρ) d₀ := by
  rw [rotationFaceDegree_def, rotationFaceDarts_def, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun d ↦
      (rotationFaceOf_eq_iff G ρ).trans sameCycle_comm),
    ← Set.ncard_ofPred, (rotationFacePerm G ρ).ncard_setOf_sameCycle d₀]

/-- Cyclic enumeration of the darts around the face of `d₀`, sending `i` to
`(rotationFacePerm G ρ ^ i.val) d₀`. -/
noncomputable def faceCycleEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (d₀ : G.Dart) :
    Fin (rotationFaceDegree G ρ (rotationFaceOf G ρ d₀)) ≃
      {d : G.Dart // rotationFaceOf G ρ d = rotationFaceOf G ρ d₀} :=
  Equiv.ofBijective
    (fun i ↦ ⟨(rotationFacePerm G ρ ^ i.val) d₀,
      (rotationFaceOf_eq_iff G ρ).mpr
        ((SameCycle.refl _ d₀).trans ⟨(i.val : ℤ), by simp⟩).symm⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ by
        have hval : ((rotationFacePerm G ρ)^[i.val]) d₀ = ((rotationFacePerm G ρ)^[j.val]) d₀ := by
          simpa [Perm.coe_pow] using congrArg Subtype.val hij
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
          (by rw [← rotationFaceDegree_eq_minimalPeriod]; exact i.isLt)
          (by rw [← rotationFaceDegree_eq_minimalPeriod]; exact j.isLt) hval),
       by rw [Fintype.card_fin, rotationFaceDegree_def, rotationFaceDarts_def,
            ← Fintype.card_subtype]⟩)

@[simp]
lemma faceCycleEquiv_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (d₀ : G.Dart)
    (i : Fin (rotationFaceDegree G ρ (rotationFaceOf G ρ d₀))) :
    (faceCycleEquiv G ρ d₀ i).val = (rotationFacePerm G ρ ^ i.val) d₀ := rfl

/-- Advancing the cyclic index by `1` in `SimpleGraph.faceCycleEquiv` applies
`rotationFacePerm G ρ`. -/
theorem faceCycleEquiv_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (d₀ : G.Dart)
    (i : Fin (rotationFaceDegree G ρ (rotationFaceOf G ρ d₀))) :
    (faceCycleEquiv G ρ d₀ (i + 1)).val =
      rotationFacePerm G ρ (faceCycleEquiv G ρ d₀ i).val := by
  simp only [faceCycleEquiv_apply, Perm.coe_pow]
  have h1 : (i + 1).val = (i.val + 1) % Function.minimalPeriod (rotationFacePerm G ρ) d₀ := by
    rw [← rotationFaceDegree_eq_minimalPeriod, Fin.val_add, Fin.val_one']; simp
  rw [h1, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

private lemma facePerm_pow_eq_self_of_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart} {k : ℕ}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = k) :
    (rotationFacePerm G ρ ^ k) d = d := by
  rw [Perm.coe_pow, ← hdeg, rotationFaceDegree_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

private lemma rotationFaceDarts_eq_image_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart} {k : ℕ}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = k) :
    rotationFaceDarts G ρ (rotationFaceOf G ρ d) =
      Finset.univ.image (fun i : Fin k ↦ (rotationFacePerm G ρ ^ i.val) d) := by
  ext x; rw [mem_rotationFaceDarts_iff, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨Fin.cast hdeg ((faceCycleEquiv G ρ d).symm ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
    have hval := congrArg Subtype.val ((faceCycleEquiv G ρ d).apply_symm_apply ⟨x, hx⟩)
    rw [faceCycleEquiv_apply] at hval; exact hval
  · rintro ⟨i, -, rfl⟩
    simpa using (faceCycleEquiv G ρ d (Fin.cast hdeg.symm i)).property

/-- **3-face specification**: around a face of degree `3`, the facial walk closes in `3` steps on
`3` pairwise distinct, mutually adjacent vertices, and the face consists of those `3` darts. -/
theorem threeFace_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 3) :
    let d₁ := rotationFacePerm G ρ d
    let d₂ := rotationFacePerm G ρ d₁
    rotationFacePerm G ρ d₂ = d ∧
    d.fst ≠ d.snd ∧ d.fst ≠ d₁.snd ∧ d.snd ≠ d₁.snd ∧
    G.Adj d.fst d.snd ∧ G.Adj d.snd d₁.snd ∧ G.Adj d₁.snd d.fst ∧
    rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂} := by
  intro d₁ d₂
  have hclose : rotationFacePerm G ρ d₂ = d := by
    simpa [d₁, d₂, pow_succ, Perm.mul_apply] using facePerm_pow_eq_self_of_degree hdeg
  have h1f : d₁.fst = d.snd := rotationFacePerm_fst hρ d
  have h2f : d₂.fst = d₁.snd := rotationFacePerm_fst hρ d₁
  have h2s : d₂.snd = d.fst := by
    have := rotationFacePerm_fst hρ d₂; rw [hclose] at this; exact this.symm
  have hdarts : rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂} := by
    rw [rotationFaceDarts_eq_image_pow hdeg]
    ext x; simp [Fin.exists_fin_succ, d₁, d₂, pow_succ, Perm.mul_apply, eq_comm]
  exact ⟨hclose, d.fst_ne_snd, (h2f ▸ h2s ▸ d₂.fst_ne_snd).symm, h1f ▸ d₁.fst_ne_snd,
    d.adj, h1f ▸ d₁.adj, h2f ▸ h2s ▸ d₂.adj, hdarts⟩

/-- **4-face specification**: under minimum degree `≥ 2`, around a face of degree `4` the facial
walk closes in `4` steps on `4` pairwise distinct vertices, and the face consists of those `4`
darts. -/
theorem fourFace_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    let d₁ := rotationFacePerm G ρ d
    let d₂ := rotationFacePerm G ρ d₁
    let d₃ := rotationFacePerm G ρ d₂
    rotationFacePerm G ρ d₃ = d ∧
    d.snd = d₁.fst ∧ d₁.snd = d₂.fst ∧ d₂.snd = d₃.fst ∧ d₃.snd = d.fst ∧
    d.fst ≠ d₁.fst ∧ d.fst ≠ d₂.fst ∧ d.fst ≠ d₃.fst ∧
    d₁.fst ≠ d₂.fst ∧ d₁.fst ≠ d₃.fst ∧ d₂.fst ≠ d₃.fst ∧
    rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂, d₃} := by
  intro d₁ d₂ d₃
  have hclose : rotationFacePerm G ρ d₃ = d := by
    simpa [d₁, d₂, d₃, pow_succ, Perm.mul_apply] using facePerm_pow_eq_self_of_degree hdeg
  have h01 : d.snd = d₁.fst := (rotationFacePerm_fst hρ d).symm
  have h12 : d₁.snd = d₂.fst := (rotationFacePerm_fst hρ d₁).symm
  have h23 : d₂.snd = d₃.fst := (rotationFacePerm_fst hρ d₂).symm
  have h30 : d₃.snd = d.fst := by
    have := rotationFacePerm_fst hρ d₃; rw [hclose] at this; exact this.symm
  have hdarts : rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂, d₃} := by
    rw [rotationFaceDarts_eq_image_pow hdeg]
    ext x; simp [Fin.exists_fin_succ, d₁, d₂, d₃, pow_succ, Perm.mul_apply, eq_comm]
  exact ⟨hclose, h01, h12, h23, h30, h01 ▸ d.fst_ne_snd,
    (h12 ▸ rotationFacePerm_snd_ne_fst hρ (hmin d.snd)).symm, (h30 ▸ d₃.fst_ne_snd).symm,
    h12 ▸ d₁.fst_ne_snd, (h23 ▸ rotationFacePerm_snd_ne_fst hρ (hmin d₁.snd)).symm,
    h23 ▸ d₂.fst_ne_snd, hdarts⟩

/-- **5-face specification**: under minimum degree `≥ 2`, around a face of degree `5` the facial
walk closes in `5` steps on `5` pairwise distinct vertices, and the face consists of those `5`
darts. -/
theorem fiveFace_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 5) :
    let d₁ := rotationFacePerm G ρ d
    let d₂ := rotationFacePerm G ρ d₁
    let d₃ := rotationFacePerm G ρ d₂
    let d₄ := rotationFacePerm G ρ d₃
    rotationFacePerm G ρ d₄ = d ∧
    d.snd = d₁.fst ∧ d₁.snd = d₂.fst ∧ d₂.snd = d₃.fst ∧ d₃.snd = d₄.fst ∧ d₄.snd = d.fst ∧
    List.Nodup [d.fst, d₁.fst, d₂.fst, d₃.fst, d₄.fst] ∧
    rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂, d₃, d₄} := by
  intro d₁ d₂ d₃ d₄
  have hclose : rotationFacePerm G ρ d₄ = d := by
    simpa [d₁, d₂, d₃, d₄, pow_succ, Perm.mul_apply] using facePerm_pow_eq_self_of_degree hdeg
  have h01 : d.snd = d₁.fst := (rotationFacePerm_fst hρ d).symm
  have h12 : d₁.snd = d₂.fst := (rotationFacePerm_fst hρ d₁).symm
  have h23 : d₂.snd = d₃.fst := (rotationFacePerm_fst hρ d₂).symm
  have h34 : d₃.snd = d₄.fst := (rotationFacePerm_fst hρ d₃).symm
  have h40 : d₄.snd = d.fst := by
    have := rotationFacePerm_fst hρ d₄; rw [hclose] at this; exact this.symm
  have hnodup : List.Nodup [d.fst, d₁.fst, d₂.fst, d₃.fst, d₄.fst] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨h01 ▸ d.fst_ne_snd, (h12 ▸ rotationFacePerm_snd_ne_fst hρ (hmin d.snd)).symm,
        h40 ▸ rotationFacePerm_snd_ne_fst hρ (hmin d₃.snd), (h40 ▸ d₄.fst_ne_snd).symm⟩,
      ⟨h12 ▸ d₁.fst_ne_snd, (h23 ▸ rotationFacePerm_snd_ne_fst hρ (hmin d₁.snd)).symm, by
        have := rotationFacePerm_snd_ne_fst hρ (hmin d₄.snd)
        rw [show rotationFacePerm G ρ d₄ = d from hclose, h01] at this; exact this⟩,
      ⟨h23 ▸ d₂.fst_ne_snd, (h34 ▸ rotationFacePerm_snd_ne_fst hρ (hmin d₂.snd)).symm⟩,
      h34 ▸ d₃.fst_ne_snd⟩
  have hdarts : rotationFaceDarts G ρ (rotationFaceOf G ρ d) = {d, d₁, d₂, d₃, d₄} := by
    rw [rotationFaceDarts_eq_image_pow hdeg]
    ext x; simp [Fin.exists_fin_succ, d₁, d₂, d₃, d₄, pow_succ, Perm.mul_apply, eq_comm]
  exact ⟨hclose, h01, h12, h23, h34, h40, hnodup, hdarts⟩

/-- The degree of `v` equals the minimal period of any dart `d₀` leaving `v` under `ρ`. -/
lemma degree_eq_minimalPeriod_of_isGraphRotation {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V}
    (d₀ : G.Dart) (hd₀ : d₀.fst = v) :
    G.degree v = Function.minimalPeriod ρ d₀ := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  rw [← natCard_dart_fst_eq_degree G v,
    Nat.card_congr (Equiv.subtypeEquivRight fun d ↦
      show d.fst = v ↔ ρ.SameCycle d₀ d by rw [← hd₀, eq_comm]; exact (hρ d₀ d).symm),
    ← Set.ncard_ofPred, ρ.ncard_setOf_sameCycle d₀]

/-- Cyclic enumeration of the outgoing darts at a vertex `v` under a graph rotation system `ρ`,
sending `i : Fin (G.degree v)` to `(ρ ^ i.val) d₀`. -/
noncomputable def vertexCycleEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V}
    (d₀ : G.Dart) (hd₀ : d₀.fst = v) :
    Fin (G.degree v) ≃ {d : G.Dart // d.fst = v} :=
  Equiv.ofBijective
    (fun i ↦ ⟨(ρ ^ i.val) d₀,
      ((hρ _ d₀).mp ((SameCycle.refl ρ d₀).trans ⟨(i.val : ℤ), by simp⟩).symm).trans hd₀⟩)
    (by
      classical
      have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
          (by rw [← degree_eq_minimalPeriod_of_isGraphRotation hρ d₀ hd₀]; exact i.isLt)
          (by rw [← degree_eq_minimalPeriod_of_isGraphRotation hρ d₀ hd₀]; exact j.isLt)
          (by simpa [Perm.coe_pow] using congrArg Subtype.val hij)),
         by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_dart_fst_eq_degree]⟩)

@[simp]
lemma vertexCycleEquiv_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V}
    (d₀ : G.Dart) (hd₀ : d₀.fst = v) (i : Fin (G.degree v)) :
    (vertexCycleEquiv hρ d₀ hd₀ i).val = (ρ ^ i.val) d₀ := rfl

/-- Advancing the cyclic index by `1` in `SimpleGraph.vertexCycleEquiv` applies `ρ`. -/
theorem vertexCycleEquiv_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V}
    [NeZero (G.degree v)] (d₀ : G.Dart) (hd₀ : d₀.fst = v) (i : Fin (G.degree v)) :
    (vertexCycleEquiv hρ d₀ hd₀ (i + 1)).val = ρ (vertexCycleEquiv hρ d₀ hd₀ i).val := by
  simp only [vertexCycleEquiv_apply, Perm.coe_pow]
  have h1 : (i + 1).val = (i.val + 1) % Function.minimalPeriod ρ d₀ := by
    rw [← degree_eq_minimalPeriod_of_isGraphRotation hρ d₀ hd₀, Fin.val_add, Fin.val_one']; simp
  rw [h1, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

end FacialWalkGeometry

section CyclicCounting

/-- **Cyclic Pigeonhole Inequality**: for any predicate `P` on `Fin n` (`n ≠ 0`),
`2 * |{i | P i}| ≤ n + |{i | P i ∧ P (i + 1)}|`. -/
theorem two_mul_card_sub_le_card_adj_cyclic {n : ℕ} [NeZero n] (P : Fin n → Prop)
    [DecidablePred P] :
    2 * (Finset.univ.filter P).card ≤
      n + (Finset.univ.filter (fun i : Fin n ↦ P i ∧ P (i + 1))).card := by
  let A := Finset.univ.filter P; let B := Finset.univ.filter (fun i : Fin n ↦ P (i + 1))
  have hB : B.card = A.card := Finset.card_bij (fun i _ ↦ i + 1)
    (fun _ hi ↦ by simpa [A, B] using hi) (fun _ _ _ _ hij ↦ add_right_cancel hij)
    (fun j hj ↦ ⟨j - 1, by simpa [A, B] using hj, by simp⟩)
  have hcard := Finset.card_union_add_card_inter A B
  have hunion : (A ∪ B).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
  have hinter : A ∩ B = Finset.univ.filter (fun i : Fin n ↦ P i ∧ P (i + 1)) := by
    ext i; simp [A, B]
  change 2 * A.card ≤ _; rw [hB, hinter] at hcard; omega

/-- If no two cyclically adjacent elements of `Fin n` (`n ≠ 0`) both satisfy `P`, then at most
`n / 2` elements satisfy `P`. -/
theorem card_filter_le_div_two_of_no_adj_cyclic {n : ℕ} [NeZero n] (P : Fin n → Prop)
    [DecidablePred P] (hno : ∀ i : Fin n, ¬ (P i ∧ P (i + 1))) :
    (Finset.univ.filter P).card ≤ n / 2 := by
  have h := two_mul_card_sub_le_card_adj_cyclic P
  have hempty : (Finset.univ.filter (fun i : Fin n ↦ P i ∧ P (i + 1))).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ hno i)
  omega

end CyclicCounting

end SimpleGraph
