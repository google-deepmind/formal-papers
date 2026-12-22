module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Polyhedral and Compact Master Problem Attainment

Global minimizer existence for linear objectives over convex polyhedra, coupled polyhedral
master-cut sets, compact intersections with closed constraints, and Benders lower-cut and
budget-constrained cutting-plane master relaxations, with non-vacuity and sharpness witnesses.

All proofs use only standard Lean axioms.

## References

* Michael Lau, Filippo Pecci, Jesse D. Jenkins, *A Parallelized Cutting-Plane Algorithm for
  Computationally Efficient Modelling to Generate Alternatives*, arXiv:2510.26029 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    exact hEq ▸ (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_dotProduct_const {n : Type*} [Fintype n] (w : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ w ⬝ᵥ x) := by
  simpa only [dotProduct] using continuous_finset_sum_real Finset.univ
    (fun i (x : n → ℝ) ↦ w i * x i) fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  revert hf
  refine hs.cons_induction (fun a hf ↦ ?_) (fun a t _ ht ih hf ↦ ?_)
  · simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  · simpa only [Finset.sup'_cons ht] using
      (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma isConvexPolyhedron_halfspacePolyhedron
    {r m : Type*} [Finite r] [Fintype m] (D : Matrix r m ℝ) (e : r → ℝ) :
    TauCeti.IsConvexPolyhedron (D.halfspacePolyhedron e) := by
  let g : r → ((m → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj i ∘ₗ D.mulVecLin).toContinuousLinearMap).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (m → ℝ) (e i)
  have hEq : D.halfspacePolyhedron e = {x : m → ℝ | ∀ i : r, g i x ≤ 0} := by
    ext x; simp [g, Matrix.halfspacePolyhedron_def, Pi.le_def]
  exact hEq ▸ TauCeti.isConvexPolyhedron_setOf_forall g

private lemma exists_lowerCut_envelope {P n κ : Type*} [Fintype P] [Fintype n] [Finite κ]
    (c : n → ℝ) (period : κ → P) (hCov : ∀ p : P, ∃ k : κ, period k = p)
    (cut : κ → (n → ℝ) → ℝ) (hCont : ∀ k : κ, Continuous (cut k)) :
    ∃ φ : (n → ℝ) → P → ℝ,
      Continuous (fun x : n → ℝ ↦ c ⬝ᵥ x + ∑ p : P, φ x p) ∧
      (∀ (x : n → ℝ) (k : κ), cut k x ≤ φ x (period k)) ∧
      (∀ (x : n → ℝ) (θ : P → ℝ),
        (∀ k : κ, cut k x ≤ θ (period k)) → ∑ p : P, φ x p ≤ ∑ p : P, θ p) := by
  classical
  let _ := Fintype.ofFinite κ
  let Sp : P → Finset κ := fun p ↦ Finset.univ.filter fun k ↦ period k = p
  have hSp : ∀ p : P, (Sp p).Nonempty := fun p ↦
    let ⟨k, hk⟩ := hCov p; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  refine ⟨fun x p ↦ (Sp p).sup' (hSp p) fun k ↦ cut k x,
    (continuous_dotProduct_const c).add (continuous_finset_sum_real Finset.univ
      (fun p x ↦ (Sp p).sup' (hSp p) fun k ↦ cut k x)
      fun p _ ↦ continuous_finset_sup' (Sp p) (hSp p) cut fun k _ ↦ hCont k),
    fun x k ↦ Finset.le_sup' (s := Sp (period k)) (fun k' ↦ cut k' x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩),
    fun x θ hcut ↦ Finset.sum_le_sum fun p _ ↦ Finset.sup'_le _ _ fun k hk ↦ by
      simpa [(Finset.mem_filter.mp hk).2] using hcut k⟩

/-- A subset of `m → ℝ` is a convex polyhedron iff it is `D.halfspacePolyhedron e`. -/
theorem isConvexPolyhedron_iff_exists_halfspacePolyhedron
    {m : Type*} [Fintype m] {S : Set (m → ℝ)} :
    TauCeti.IsConvexPolyhedron S ↔
      ∃ (q : ℕ) (D : Matrix (Fin q) m ℝ) (e : Fin q → ℝ), S = D.halfspacePolyhedron e := by
  classical
  refine ⟨fun hS ↦ ?_, fun ⟨q, D, e, hEq⟩ ↦ hEq ▸ isConvexPolyhedron_halfspacePolyhedron D e⟩
  rcases TauCeti.isConvexPolyhedron_iff.mp hS with ⟨q, g, rfl⟩
  refine ⟨q, Matrix.of fun i j ↦ (g i).contLinear (Pi.single j 1), fun i ↦ -(g i 0), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Matrix.halfspacePolyhedron_def, Pi.le_def,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine forall_congr' fun i ↦ ?_
  have hLin : ∑ j : m, (g i).contLinear (Pi.single j 1) * x j = (g i).contLinear x := by
    have hx : x = ∑ j : m, x j • Pi.single (M := fun _ : m ↦ ℝ) j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hAff : g i x = (g i).contLinear x + g i 0 := by
    simpa only [vadd_eq_add, add_zero] using (g i).map_vadd (0 : m → ℝ) x
  rw [hLin, hAff]; constructor <;> intro h <;> linarith

/-- Every linear functional bounded below on a nonempty halfspace polyhedron attains its minimum. -/
theorem exists_isMinOn_dotProduct_halfspacePolyhedron
    {r m : Type*} [Finite r] [Fintype m] {D : Matrix r m ℝ} {e : r → ℝ} {d₀ : m → ℝ}
    (hNe : (D.halfspacePolyhedron e).Nonempty)
    (hBdd : BddBelow ((d₀ ⬝ᵥ ·) '' D.halfspacePolyhedron e)) :
    ∃ y ∈ D.halfspacePolyhedron e, IsMinOn (d₀ ⬝ᵥ ·) (D.halfspacePolyhedron e) y := by
  classical
  let _ := Fintype.ofFinite r
  have hMem : ∀ x : m → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-D) (-e) x ↔
        x ∈ D.halfspacePolyhedron e := fun x ↦ by
    simp only [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
      Matrix.halfspacePolyhedron_def, Set.mem_ofPred_eq, Pi.le_def,
      Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
  have hSet : {x : m → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-D) (-e) x} =
      D.halfspacePolyhedron e := Set.ext hMem
  rcases LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      (let ⟨x, hx⟩ := hNe; ⟨x, (hMem x).mpr hx⟩) (hSet.symm ▸ hBdd) with ⟨y, _, hyOpt, _⟩
  exact ⟨y, (hMem y).mp hyOpt.isUnrestrictedIneqPrimalFeasible,
    fun x hx ↦ hyOpt.le_dotProduct ((hMem x).mpr hx)⟩

/-- Every linear functional bounded below on a nonempty convex polyhedron attains its minimum. -/
theorem exists_isMinOn_dotProduct_of_isConvexPolyhedron
    {m : Type*} [Fintype m] {S : Set (m → ℝ)} (hS : TauCeti.IsConvexPolyhedron S)
    {d₀ : m → ℝ} (hNe : S.Nonempty) (hBdd : BddBelow ((d₀ ⬝ᵥ ·) '' S)) :
    ∃ y ∈ S, IsMinOn (d₀ ⬝ᵥ ·) S y := by
  rcases isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp hS with ⟨q, D, e, rfl⟩
  exact exists_isMinOn_dotProduct_halfspacePolyhedron hNe hBdd

/-- A linear objective bounded below on a nonempty polyhedral domain with linear cuts attains its
minimum. -/
theorem exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron
    {P n κ : Type*} [Fintype P] [Fintype n] [Finite κ]
    {X : Set (n → ℝ)} (hPolyX : TauCeti.IsConvexPolyhedron X)
    (a : κ → n → ℝ) (β : κ → P → ℝ) (rhs : κ → ℝ) (u : n → ℝ) (v : P → ℝ)
    (hNe : ({xθ : (n → ℝ) × (P → ℝ) |
        xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k}).Nonempty)
    (hBdd : BddBelow ((fun xθ : (n → ℝ) × (P → ℝ) ↦ u ⬝ᵥ xθ.1 + v ⬝ᵥ xθ.2) ''
        {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k})) :
    ∃ xθ ∈ {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k},
      IsMinOn (fun xθ : (n → ℝ) × (P → ℝ) ↦ u ⬝ᵥ xθ.1 + v ⬝ᵥ xθ.2)
        {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k} xθ := by
  rcases isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp hPolyX with ⟨q, D, d, rfl⟩
  let M : Matrix (Fin q ⊕ κ) (n ⊕ P) ℝ := Matrix.of fun row col ↦
    Sum.elim (fun i ↦ Sum.elim (D i) 0 col) (fun k ↦ Sum.elim (a k) (β k) col) row
  let b : Fin q ⊕ κ → ℝ := Sum.elim d rhs; let c : n ⊕ P → ℝ := Sum.elim u v
  have hDot : ∀ (f : n → ℝ) (g : P → ℝ) (z : n ⊕ P → ℝ),
      Sum.elim f g ⬝ᵥ z = f ⬝ᵥ (z ∘ Sum.inl) + g ⬝ᵥ (z ∘ Sum.inr) := fun _ _ _ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hMem : ∀ z : n ⊕ P → ℝ, z ∈ M.halfspacePolyhedron b ↔
      (z ∘ Sum.inl) ∈ D.halfspacePolyhedron d ∧
        ∀ k : κ, a k ⬝ᵥ (z ∘ Sum.inl) + β k ⬝ᵥ (z ∘ Sum.inr) ≤ rhs k := fun z ↦ by
    simp only [Matrix.halfspacePolyhedron_def, Set.mem_ofPred_eq, Pi.le_def, Sum.forall,
      Matrix.mulVec, M, b, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [hDot] using h1 i, fun k ↦ by simpa [hDot] using h2 k⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa [hDot] using h1 i, fun k ↦ by simpa [hDot] using h2 k⟩⟩
  rcases hNe with ⟨⟨x₀, θ₀⟩, hx₀, hcut₀⟩; rcases hBdd with ⟨L, hL⟩
  rcases exists_isMinOn_dotProduct_halfspacePolyhedron (D := M) (e := b) (d₀ := c)
      ⟨Sum.elim x₀ θ₀, (hMem _).mpr (by simpa [Function.comp_def] using ⟨hx₀, hcut₀⟩)⟩
      ⟨L, fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ by
        simpa [c, hDot] using hL ⟨(z ∘ Sum.inl, z ∘ Sum.inr), (hMem z).mp hz, rfl⟩⟩ with
    ⟨zStar, hzStar, hMin⟩
  refine ⟨(zStar ∘ Sum.inl, zStar ∘ Sum.inr), (hMem zStar).mp hzStar, fun ⟨x', θ'⟩ hx' ↦ ?_⟩
  simpa [c, hDot, Function.comp_def] using
    hMin ((hMem (Sum.elim x' θ')).mpr (by simpa [Function.comp_def] using hx'))

/-- A linear functional attains its minimum on a nonempty compact-closed intersection. -/
theorem exists_isMinOn_dotProduct_inter_isClosed_of_isCompact
    {n : Type*} [Fintype n] {X C : Set (n → ℝ)}
    (hX : IsCompact X) (hC : IsClosed C) (w : n → ℝ) (hNe : (X ∩ C).Nonempty) :
    ∃ x ∈ X ∩ C, IsMinOn (w ⬝ᵥ ·) (X ∩ C) x :=
  (hX.inter_right hC).exists_isMinOn hNe (continuous_dotProduct_const w).continuousOn

/-- Every linear functional attains its minimum on a nonempty bounded convex polyhedron. -/
theorem exists_isMinOn_dotProduct_of_isBounded_isConvexPolyhedron
    {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hPoly : TauCeti.IsConvexPolyhedron X) (hBdd : Bornology.IsBounded X)
    (w : n → ℝ) (hNe : X.Nonempty) :
    ∃ x ∈ X, IsMinOn (w ⬝ᵥ ·) X x :=
  (Metric.isCompact_of_isClosed_isBounded hPoly.isClosed hBdd).exists_isMinOn hNe
    (continuous_dotProduct_const w).continuousOn

/-- Every linear functional attains its minimum on a nonempty bounded polyhedron intersected with
a closed set. -/
theorem exists_isMinOn_dotProduct_inter_isClosed_of_isBounded_isConvexPolyhedron
    {n : Type*} [Fintype n] {X C : Set (n → ℝ)}
    (hPoly : TauCeti.IsConvexPolyhedron X) (hBdd : Bornology.IsBounded X)
    (hC : IsClosed C) (w : n → ℝ) (hNe : (X ∩ C).Nonempty) :
    ∃ x ∈ X ∩ C, IsMinOn (w ⬝ᵥ ·) (X ∩ C) x :=
  exists_isMinOn_dotProduct_inter_isClosed_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPoly.isClosed hBdd) hC w hNe

/-- A Benders lower-cut master problem over a nonempty compact domain `X` with finitely many
continuous lower cuts covering every period attains its minimum. -/
theorem exists_isMinOn_prod_dotProduct_lowerCut_of_isCompact
    {P n κ : Type*} [Fintype P] [Fintype n] [Finite κ]
    {X : Set (n → ℝ)} (hX : IsCompact X) (hNe : X.Nonempty) (c : n → ℝ) (period : κ → P)
    (hCov : ∀ p : P, ∃ k : κ, period k = p) (cut : κ → (n → ℝ) → ℝ)
    (hCont : ∀ k : κ, Continuous (cut k)) :
    ∃ xθ ∈ {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)},
      IsMinOn (fun xθ : (n → ℝ) × (P → ℝ) ↦ c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p)
        {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)} xθ := by
  rcases exists_lowerCut_envelope c period hCov cut hCont with ⟨φ, hContObj, hCutLe, hSumLe⟩
  rcases hX.exists_isMinOn hNe hContObj.continuousOn with ⟨xStar, hxStar, hMinX⟩
  refine ⟨(xStar, φ xStar), ⟨hxStar, fun k ↦ hCutLe xStar k⟩, fun ⟨x', θ'⟩ ⟨hx', hcut'⟩ ↦ ?_⟩
  have hSum := hSumLe x' θ' hcut'
  have hMin' : c ⬝ᵥ xStar + ∑ p : P, φ xStar p ≤ c ⬝ᵥ x' + ∑ p : P, φ x' p := hMinX hx'
  change c ⬝ᵥ xStar + ∑ p : P, φ xStar p ≤ c ⬝ᵥ x' + ∑ p : P, θ' p; linarith

/-- Bounded convex polyhedral corollary of `exists_isMinOn_prod_dotProduct_lowerCut_of_isCompact`.
-/
theorem exists_isMinOn_prod_dotProduct_lowerCut_of_isBounded_isConvexPolyhedron
    {P n κ : Type*} [Fintype P] [Fintype n] [Finite κ]
    {X : Set (n → ℝ)} (hPoly : TauCeti.IsConvexPolyhedron X) (hBdd : Bornology.IsBounded X)
    (hNe : X.Nonempty) (c : n → ℝ) (period : κ → P) (hCov : ∀ p : P, ∃ k : κ, period k = p)
    (cut : κ → (n → ℝ) → ℝ) (hCont : ∀ k : κ, Continuous (cut k)) :
    ∃ xθ ∈ {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)},
      IsMinOn (fun xθ : (n → ℝ) × (P → ℝ) ↦ c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p)
        {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)} xθ :=
  exists_isMinOn_prod_dotProduct_lowerCut_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPoly.isClosed hBdd) hNe c period hCov cut hCont

/-- A budget-constrained cutting-plane master problem minimizing `w ⬝ᵥ x` over a compact domain `X`
subject to `c ⬝ᵥ x + ∑ p, θ p ≤ ε` and finitely many continuous lower cuts attains its minimum
whenever feasible, without requiring every period to carry a cut. -/
theorem exists_isMinOn_prod_budget_cut_of_isCompact
    {P n κ : Type*} [Fintype P] [Fintype n] [Finite κ]
    {X : Set (n → ℝ)} (hX : IsCompact X) (c w : n → ℝ) (ε : ℝ) (period : κ → P)
    (cut : κ → (n → ℝ) → ℝ) (hCont : ∀ k : κ, Continuous (cut k))
    (hNe : ({xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
        ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)}).Nonempty) :
    ∃ xθ ∈ {xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
        ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)},
      IsMinOn (fun xθ : (n → ℝ) × (P → ℝ) ↦ w ⬝ᵥ xθ.1)
        {xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
          ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)} xθ := by
  classical
  let _ := Fintype.ofFinite κ
  by_cases hCov : ∀ p : P, ∃ k : κ, period k = p
  · rcases exists_lowerCut_envelope c period hCov cut hCont with ⟨φ, hContObj, hCutLe, hSumLe⟩
    rcases hNe with ⟨⟨x₀, θ₀⟩, hBudg₀, hx₀, hcut₀⟩
    have hS₀ := hSumLe x₀ θ₀ hcut₀
    rcases exists_isMinOn_dotProduct_inter_isClosed_of_isCompact hX
        (isClosed_le hContObj continuous_const) w
        ⟨x₀, hx₀, by change c ⬝ᵥ x₀ + ∑ p : P, φ x₀ p ≤ ε; dsimp at hBudg₀; linarith⟩ with
      ⟨xStar, ⟨hxStar, hxStarC⟩, hMinXC⟩
    refine ⟨(xStar, φ xStar), ⟨hxStarC, hxStar, fun k ↦ hCutLe xStar k⟩,
      fun ⟨x', θ'⟩ ⟨hBudg', hx', hcut'⟩ ↦ ?_⟩
    have hS := hSumLe x' θ' hcut'
    exact hMinXC ⟨hx', by change c ⬝ᵥ x' + ∑ p : P, φ x' p ≤ ε; dsimp at hBudg'; linarith⟩
  · push Not at hCov; rcases hCov with ⟨p₀, hp₀⟩; rcases hNe with ⟨⟨x₀, _⟩, _, hx₀, _⟩
    rcases hX.exists_isMinOn ⟨x₀, hx₀⟩ (continuous_dotProduct_const w).continuousOn with
      ⟨xStar, hxStar, hMinX⟩
    let M : ℝ := if hk : Nonempty κ then
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ cut k xStar else 0
    let θStar : P → ℝ := fun p ↦
      if p = p₀ then ε - c ⬝ᵥ xStar - ∑ _q ∈ Finset.univ.erase p₀, M else M
    have hSumθ : ∑ p : P, θStar p = ε - c ⬝ᵥ xStar := by
      have hEr : ∑ q ∈ Finset.univ.erase p₀, θStar q = ∑ _q ∈ Finset.univ.erase p₀, M :=
        Finset.sum_congr rfl fun q hq ↦ by simp [θStar, Finset.ne_of_mem_erase hq]
      rw [← Finset.add_sum_erase Finset.univ θStar (Finset.mem_univ p₀), hEr]; simp [θStar]
    refine ⟨(xStar, θStar), ⟨by dsimp; linarith, hxStar, fun k ↦ ?_⟩,
      fun ⟨x', _⟩ ⟨_, hx', _⟩ ↦ hMinX hx'⟩
    have hk : Nonempty κ := ⟨k⟩
    have hLe : cut k xStar ≤ M := by
      simpa only [M, hk, ↓reduceDIte] using
        Finset.le_sup' (fun k' ↦ cut k' xStar) (Finset.mem_univ k)
    simpa [θStar, hp₀ k] using hLe

/-- Bounded convex polyhedral corollary of `exists_isMinOn_prod_budget_cut_of_isCompact`. -/
theorem exists_isMinOn_prod_budget_cut_of_isBounded_isConvexPolyhedron
    {P n κ : Type*} [Fintype P] [Fintype n] [Finite κ]
    {X : Set (n → ℝ)} (hPoly : TauCeti.IsConvexPolyhedron X) (hBdd : Bornology.IsBounded X)
    (c w : n → ℝ) (ε : ℝ) (period : κ → P) (cut : κ → (n → ℝ) → ℝ)
    (hCont : ∀ k : κ, Continuous (cut k))
    (hNe : ({xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
        ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)}).Nonempty) :
    ∃ xθ ∈ {xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
        ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)},
      IsMinOn (fun xθ : (n → ℝ) × (P → ℝ) ↦ w ⬝ᵥ xθ.1)
        {xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
          ∀ k : κ, cut k xθ.1 ≤ xθ.2 (period k)} xθ :=
  exists_isMinOn_prod_budget_cut_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPoly.isClosed hBdd) c w ε period cut hCont hNe

/-- Two-dimensional witness on `[0, 1]²` demonstrating non-vacuous attainment for both the
Benders lower-cut master and the budget-constrained cutting-plane master. -/
theorem exists_nontrivial_compact_master_attainment_witness :
    let X : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) 1
    let c : Fin 2 → ℝ := ![0, 1]; let w : Fin 2 → ℝ := ![1, 1]
    let period : Fin 2 → Fin 1 := fun _ ↦ 0
    let cut : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k x ↦ if k = 0 then 1 - x 0 else x 0
    let M : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
      {xθ | xθ.1 ∈ X ∧ ∀ k : Fin 2, cut k xθ.1 ≤ xθ.2 (period k)}
    let B : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
      {xθ | c ⬝ᵥ xθ.1 + ∑ p : Fin 1, xθ.2 p ≤ (3 / 4 : ℝ) ∧ xθ ∈ M}
    TauCeti.IsConvexPolyhedron X ∧ Bornology.IsBounded X ∧ X.Nonempty ∧
      (∃ xθ ∈ M, IsMinOn (fun xθ ↦ c ⬝ᵥ xθ.1 + ∑ p : Fin 1, xθ.2 p) M xθ ∧
        c ⬝ᵥ xθ.1 + ∑ p : Fin 1, xθ.2 p = (1 / 2 : ℝ)) ∧
      (∃ xθ ∈ B, IsMinOn (fun xθ ↦ w ⬝ᵥ xθ.1) B xθ ∧ w ⬝ᵥ xθ.1 = (1 / 4 : ℝ)) := by
  intro X c w period cut M B
  have hPolyX : TauCeti.IsConvexPolyhedron X := by
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hEq : X = (Matrix.fromRows (-I) I).halfspacePolyhedron (Sum.elim 0 1) := by
      ext x; simp [X, I, Matrix.halfspacePolyhedron_def, Pi.le_def, Sum.forall,
        Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    exact hEq ▸ isConvexPolyhedron_halfspacePolyhedron _ _
  refine ⟨hPolyX, isCompact_Icc.isBounded, ⟨0, le_rfl, fun _ ↦ zero_le_one⟩, ?_, ?_⟩
  · refine ⟨(![(1 / 2 : ℝ), 0], ![1 / 2]),
      ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
        fun k ↦ by fin_cases k <;> norm_num [cut, period]⟩, fun ⟨x, θ⟩ ⟨⟨hx0, _⟩, hcut⟩ ↦ ?_,
      by simp [c, dotProduct, Fin.sum_univ_two]⟩
    have h0 : 1 - x 0 ≤ θ 0 := by simpa [cut, period] using hcut 0
    have h1 : x 0 ≤ θ 0 := by simpa [cut, period] using hcut 1
    have hG : (1 / 2 : ℝ) ≤ x 1 + θ 0 := by have hx1 : 0 ≤ x 1 := hx0 1; linarith
    simpa [c, dotProduct, Fin.sum_univ_two] using hG
  · refine ⟨(![(1 / 4 : ℝ), 0], ![3 / 4]),
      ⟨by simp [c, dotProduct, Fin.sum_univ_two],
        ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
        fun k ↦ by fin_cases k <;> norm_num [cut, period]⟩, fun ⟨x, θ⟩ ⟨hBudg, ⟨hx0, _⟩, hcut⟩ ↦ ?_,
      by simp [w, dotProduct, Fin.sum_univ_two]⟩
    have h0 : 1 - x 0 ≤ θ 0 := by simpa [cut, period] using hcut 0
    have hB : x 1 + θ 0 ≤ 3 / 4 := by simpa [c, dotProduct, Fin.sum_univ_two] using hBudg
    have hG : (1 / 4 : ℝ) ≤ x 0 + x 1 := by have hx1 : 0 ≤ x 1 := hx0 1; linarith
    simpa [w, dotProduct, Fin.sum_univ_two] using hG

/-- Sharpness witness: dropping boundedness below breaks linear attainment on an unbounded
nonempty convex polyhedron. -/
theorem exists_nontrivial_unbounded_no_attainment_witness :
    let X : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}; let d₀ : Fin 2 → ℝ := ![-1, 1]
    TauCeti.IsConvexPolyhedron X ∧ X.Nonempty ∧
      ¬ BddBelow ((d₀ ⬝ᵥ ·) '' X) ∧ ¬ ∃ y ∈ X, IsMinOn (d₀ ⬝ᵥ ·) X y := by
  intro X d₀
  have hPolyX : TauCeti.IsConvexPolyhedron X := by
    have hEq : X = (-1 : Matrix (Fin 2) (Fin 2) ℝ).halfspacePolyhedron 0 := by
      ext x; simp [X, Matrix.halfspacePolyhedron_def, Pi.le_def, Fin.forall_fin_two,
        Matrix.neg_mulVec, Matrix.one_mulVec]
    exact hEq ▸ isConvexPolyhedron_halfspacePolyhedron _ _
  have hNotBdd : ¬ BddBelow ((d₀ ⬝ᵥ ·) '' X) := fun ⟨L, hL⟩ ↦ by
    let t : ℝ := max 0 (1 - L)
    have hle : L ≤ d₀ ⬝ᵥ ![t, 0] := hL ⟨![t, 0], ⟨le_max_left 0 (1 - L), le_rfl⟩, rfl⟩
    have hval : d₀ ⬝ᵥ ![t, 0] = -t := by simp [d₀, dotProduct, Fin.sum_univ_two]
    have h1 : 1 - L ≤ t := le_max_right 0 (1 - L); linarith
  exact ⟨hPolyX, ⟨0, le_rfl, le_rfl⟩, hNotBdd,
    fun ⟨y, _, hyMin⟩ ↦ hNotBdd ⟨d₀ ⬝ᵥ y, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hyMin hx⟩⟩

end Optimization
