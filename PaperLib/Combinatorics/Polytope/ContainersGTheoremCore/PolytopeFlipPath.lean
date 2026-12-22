module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeHomotopy
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Simplex Base Case and Active-Wall Crossing for General-Position Simple Polytopes

This module builds the geometric and algebraic flip-wall machinery used in the McMullen (1993) /
Timorin (1999) necessity proof of the polytope $g$-theorem, strictly under standard Lean axioms.

## Main results

- `Convex.SimplePolytopeType.OffAllWalls`: support vector avoiding all $(n + 1)$-normal wall
  hyperplanes.
- `Convex.SimplePolytopeType.exists_simplex_hodgeRiemann_of_genPos`: existence of an $n$-simplex
  support vector in the same general-position normal family satisfying the Hodge--Riemann
  bilinear relations.
- `Convex.SimplePolytopeType.exists_activeType_of_no_degenerate_pt`: construction of the
  canonical active-facet `SimplePolytopeType` at any non-degenerate positive support vector.
- `Convex.SimplePolytopeType.satisfiesHodgeRiemann_iff_across_active_wall`: wall-crossing
  invariance of `SatisfiesHodgeRiemann` across a simple active $(n + 1)$-circuit wall.
-/

public section

open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace PaperLib.Convex
open PaperLib _root_.Convex

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Section 1: General-Position Linear Algebra, Circuits, and Compactness -/

/-- A support vector `h : Fin N → ℝ` is **off all walls** for an outer normal family `u` in `ℝⁿ`
if no `(n + 1)`-element subset of bounding hyperplanes meets at a common point. -/
@[expose] def OffAllWalls {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ) :
    Prop :=
  ∀ C : Finset (Fin N), C.card = n + 1 → ¬ ∃ x : EuclideanSpace ℝ (Fin n), ∀ i ∈ C, ⟪x, u i⟫ = h i

/-- Definitional unfolding lemma for `OffAllWalls`. -/
theorem offAllWalls_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ) :
    OffAllWalls u h =
      (∀ C : Finset (Fin N), C.card = n + 1 →
        ¬ ∃ x : EuclideanSpace ℝ (Fin n), ∀ i ∈ C, ⟪x, u i⟫ = h i) :=
  rfl

/-- Characterization of `OffAllWalls`. -/
theorem offAllWalls_iff {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) (h : Fin N → ℝ) :
    OffAllWalls u h ↔
      ∀ C : Finset (Fin N), C.card = n + 1 →
        ¬ ∃ x : EuclideanSpace ℝ (Fin n), ∀ i ∈ C, ⟪x, u i⟫ = h i :=
  Iff.rfl

private noncomputable def frameInnerEquiv {n N : ℕ} (hn : 1 ≤ n)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I.card = n)
    (hli : LinearIndependent ℝ (fun i : I ↦ u i.val)) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (I → ℝ) := by
  have : Nonempty I := Finset.card_pos.mp (by omega) |>.to_subtype
  let b : Module.Basis I ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_coe, hI, finrank_euclideanSpace_fin])
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i ↦ ⟪x, u i.val⟫
      map_add' := fun x y ↦ funext fun i ↦ inner_add_left x y (u i.val)
      map_smul' := fun c x ↦ funext fun i ↦ by simp [real_inner_smul_left] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hperp : ∀ i : I, ⟪x, b i⟫ = 0 := fun i ↦ by
      have hi := congr_fun (LinearMap.mem_ker.mp hx) i
      simpa [L, b] using hi
    have hxx : ⟪x, x⟫ = 0 := by
      conv_lhs => arg 2; rw [← b.sum_repr x]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_left, real_inner_comm, hperp i, mul_zero]
    exact inner_self_eq_zero.mp hxx
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ (I → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_coe, hI]
  exact LinearEquiv.ofBijective L
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Linear map assigning to a support vector `h` the unique point `x ∈ ℝⁿ` solving
`⟪x, u i⟫ = h i` on a linearly independent `n`-element frame `I`. -/
noncomputable def framePointLM {n N : ℕ} (hn : 1 ≤ n) (u : Fin N → EuclideanSpace ℝ (Fin n))
    {I : Finset (Fin N)} (hI : I.card = n) (hli : LinearIndependent ℝ (fun i : I ↦ u i.val)) :
    (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (frameInnerEquiv hn u hI hli).symm.toLinearMap.comp
    ({ toFun := fun h i ↦ h i.val
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin N → ℝ) →ₗ[ℝ] (I → ℝ))

/-- Defining inner-product equations for `framePointLM`. -/
@[simp]
theorem inner_framePointLM_eq {n N : ℕ} (hn : 1 ≤ n) (u : Fin N → EuclideanSpace ℝ (Fin n))
    {I : Finset (Fin N)} (hI : I.card = n) (hli : LinearIndependent ℝ (fun i : I ↦ u i.val))
    (h : Fin N → ℝ) {i : Fin N} (hi : i ∈ I) :
    ⟪framePointLM hn u hI hli h, u i⟫ = h i := by
  have hfe : ∀ x (j : I), frameInnerEquiv hn u hI hli x j = ⟪x, u j.val⟫ := fun _ _ ↦ rfl
  have h1 := congr_fun ((frameInnerEquiv hn u hI hli).apply_symm_apply
      (fun j : I ↦ h j.val)) ⟨i, hi⟩
  simpa [framePointLM, hfe] using h1

/-- Uniqueness characterization of `framePointLM`. -/
theorem eq_framePointLM_of_inner_eq {n N : ℕ} (hn : 1 ≤ n) (u : Fin N → EuclideanSpace ℝ (Fin n))
    {I : Finset (Fin N)} (hI : I.card = n) (hli : LinearIndependent ℝ (fun i : I ↦ u i.val))
    {h : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i ∈ I, ⟪x, u i⟫ = h i) :
    x = framePointLM hn u hI hli h := by
  apply (frameInnerEquiv hn u hI hli).injective
  ext ⟨i, hi⟩
  change ⟪x, u i⟫ = ⟪framePointLM hn u hI hli h, u i⟫
  rw [hx i hi, inner_framePointLM_eq hn u hI hli h hi]

/-- Every `(n + 1)`-element subset of a general-position normal family admits a linear dependence
supported strictly on the subset. -/
theorem exists_circuit_coeffs {n N : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin n)}
    (hgp : GenPosNormals u) {C : Finset (Fin N)} (hC : C.card = n + 1) :
    ∃ α : Fin N → ℝ, (∀ i ∈ C, α i ≠ 0) ∧ (∀ j ∉ C, α j = 0) ∧ ∑ i ∈ C, α i • u i = 0 := by
  classical
  have hdep : ¬ LinearIndependent ℝ (fun i : C ↦ u i.val) := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, finrank_euclideanSpace_fin, hC] at hle; omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hgsum, i₀, hi₀⟩ := hdep
  let α : Fin N → ℝ := fun i ↦ if hi : i ∈ C then g ⟨i, hi⟩ else 0
  have hα_in : ∀ (i : C), α i.val = g i := fun i ↦ by simp [α, i.property]
  have hα_out : ∀ j ∉ C, α j = 0 := fun j hj ↦ by simp [α, hj]
  have hα_sum : ∑ i ∈ C, α i • u i = 0 := by
    rw [← Finset.sum_attach C (fun i ↦ α i • u i)]
    simpa [α] using hgsum
  have hα_ne : ∀ i ∈ C, α i ≠ 0 := fun i hi h0 ↦ by
    have hli := hgp (C.erase i) (by rw [Finset.card_erase_of_mem hi, hC]; omega)
    have hsum' : ∑ j : (C.erase i), α j.val • u j.val = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (C.erase i) (fun j ↦ α j • u j)]
      have hsplit := Finset.add_sum_erase C (fun j ↦ α j • u j) hi
      rw [h0, zero_smul, zero_add] at hsplit; rw [hsplit, hα_sum]
    have hall := Fintype.linearIndependent_iff.mp hli (fun j ↦ α j.val) hsum'
    have hne : i₀.val ≠ i := fun heq ↦ hi₀ (by rw [← hα_in i₀, heq, h0])
    have hzero := hall ⟨i₀.val, Finset.mem_erase.mpr ⟨hne, i₀.property⟩⟩
    exact hi₀ (by rw [← hα_in i₀]; exact hzero)
  exact ⟨α, hα_ne, hα_out, hα_sum⟩

/-- Linear functional `h ↦ ∑ i, α i * h i` associated to a circuit coefficient vector `α`. -/
@[expose] def circuitLM {N : ℕ} (α : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∑ i : Fin N, α i * h i
  map_add' h₁ h₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `circuitLM α` agrees with `MvPolynomial.eval h (supportLinearFormN α)`. -/
theorem circuitLM_eq_eval_supportLinearFormN {N : ℕ} (α h : Fin N → ℝ) :
    circuitLM α h = MvPolynomial.eval h (supportLinearFormN α) := by
  simp [circuitLM, supportLinearFormN_def, map_sum, MvPolynomial.smul_eq_C_mul]

/-- Restriction of `circuitLM α h` to the support `C` of `α`. -/
theorem circuitLM_eq_sum_on_support {N : ℕ} {C : Finset (Fin N)} {α : Fin N → ℝ}
    (hα_out : ∀ j ∉ C, α j = 0) (h : Fin N → ℝ) :
    circuitLM α h = ∑ i ∈ C, α i * h i := by
  change ∑ i : Fin N, α i * h i = _
  symm
  exact Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ by rw [hα_out j hj, zero_mul]

/-- A circuit linear functional with nonempty support is nonzero. -/
theorem circuitLM_ne_zero {N : ℕ} {C : Finset (Fin N)} (hC : C.Nonempty) {α : Fin N → ℝ}
    (hα_ne : ∀ i ∈ C, α i ≠ 0) : circuitLM α ≠ 0 := by
  obtain ⟨i, hi⟩ := hC
  intro h0
  have hev := LinearMap.congr_fun h0 (Pi.single (M := fun _ ↦ ℝ) i 1)
  have h1 : circuitLM α (Pi.single (M := fun _ ↦ ℝ) i 1) = α i := by
    change ∑ j : Fin N, α j * Pi.single (M := fun _ ↦ ℝ) i 1 j = α i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1, LinearMap.zero_apply] at hev
  exact hα_ne i hi hev

/-- Vanishing of `circuitLM α h` characterizes existence of a common point on all `n + 1`
hyperplanes of the circuit `C`. -/
theorem circuitLM_eq_zero_iff {n N : ℕ} (hn : 1 ≤ n) {u : Fin N → EuclideanSpace ℝ (Fin n)}
    (hgp : GenPosNormals u) {C : Finset (Fin N)} (hC : C.card = n + 1) {α : Fin N → ℝ}
    (hα_ne : ∀ i ∈ C, α i ≠ 0) (hα_out : ∀ j ∉ C, α j = 0) (hdep : ∑ i ∈ C, α i • u i = 0)
    (h : Fin N → ℝ) :
    circuitLM α h = 0 ↔ ∃ x : EuclideanSpace ℝ (Fin n), ∀ i ∈ C, ⟪x, u i⟫ = h i := by
  rw [circuitLM_eq_sum_on_support hα_out]
  constructor
  · intro h0
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hIcard : (C.erase k).card = n := by rw [Finset.card_erase_of_mem hk, hC]; omega
    let x := framePointLM hn u hIcard (hgp _ hIcard) h
    refine ⟨x, fun i hi ↦ ?_⟩
    by_cases hik : i = k
    · subst hik
      have hinner0 : ⟪x, ∑ j ∈ C, α j • u j⟫ = 0 := by rw [hdep, inner_zero_right]
      rw [inner_sum] at hinner0
      have hsplit := Finset.add_sum_erase C (fun j ↦ ⟪x, α j • u j⟫) hi
      rw [hinner0] at hsplit
      have hsum_er : ∑ j ∈ C.erase i, ⟪x, α j • u j⟫ = ∑ j ∈ C.erase i, α j * h j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [real_inner_smul_right, inner_framePointLM_eq hn u hIcard (hgp _ hIcard) h hj]
      rw [real_inner_smul_right, hsum_er] at hsplit
      have hsplit2 := Finset.add_sum_erase C (fun j ↦ α j * h j) hi
      rw [h0] at hsplit2
      have hdiff : α i * (⟪x, u i⟫ - h i) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hα_ne i hi))
    · exact inner_framePointLM_eq hn u hIcard (hgp _ hIcard) h (Finset.mem_erase.mpr ⟨hik, hi⟩)
  · rintro ⟨x, hx⟩
    calc ∑ i ∈ C, α i * h i = ∑ i ∈ C, ⟪x, α i • u i⟫ :=
          Finset.sum_congr rfl fun i hi ↦ by rw [real_inner_smul_right, hx i hi]
      _ = ⟪x, ∑ i ∈ C, α i • u i⟫ := (inner_sum _ _ _).symm
      _ = 0 := by rw [hdep, inner_zero_right]

/-- Any nontrivial linear combination with nonzero first coefficient of two distinct equal-sized
circuit functionals is nonzero. -/
theorem circuitLM_pair_ne_zero {N : ℕ} {C₁ C₂ : Finset (Fin N)} (hcard : C₁.card = C₂.card)
    (hne : C₁ ≠ C₂) {α₁ α₂ : Fin N → ℝ} (h1_out : ∀ j ∉ C₁, α₁ j = 0)
    (h2_ne : ∀ i ∈ C₂, α₂ i ≠ 0) (h2_out : ∀ j ∉ C₂, α₂ j = 0) {a b : ℝ} (ha : a ≠ 0) :
    a • circuitLM α₂ - b • circuitLM α₁ ≠ 0 := by
  have hnot_sub : ¬ C₂ ⊆ C₁ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  obtain ⟨i₂, hi₂C₂, hi₂C₁⟩ := Finset.not_subset.mp hnot_sub
  intro h0
  have hev := LinearMap.congr_fun h0 (Pi.single (M := fun _ ↦ ℝ) i₂ 1)
  have he1 : circuitLM α₁ (Pi.single (M := fun _ ↦ ℝ) i₂ 1) = 0 := by
    rw [circuitLM_eq_sum_on_support h1_out]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hne' : j ≠ i₂ := fun heq ↦ hi₂C₁ (heq ▸ hj)
      rw [Pi.single_eq_of_ne hne', mul_zero]
  have he2 : circuitLM α₂ (Pi.single (M := fun _ ↦ ℝ) i₂ 1) = α₂ i₂ := by
    rw [circuitLM_eq_sum_on_support h2_out, Finset.sum_eq_single i₂]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h hi₂C₂).elim
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he1, he2, mul_zero, sub_zero,
    LinearMap.zero_apply] at hev
  exact mul_ne_zero ha (h2_ne i₂ hi₂C₂) hev

/-- If a halfspace polytope is compact for one strictly positive support vector `h₀`, then it is
compact for every support vector `h`. -/
theorem isCompact_halfspacePolytope_of_pos_compact {n N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin n)} {h₀ : Fin N → ℝ}
    (hh₀_pos : ∀ i : Fin N, 0 < h₀ i) (hcomp₀ : IsCompact (halfspacePolytope u h₀))
    (h : Fin N → ℝ) : IsCompact (halfspacePolytope u h) := by
  classical
  by_cases hN : N = 0
  · subst hN
    have h1 : halfspacePolytope u h₀ = halfspacePolytope u h := by
      ext x; simp [halfspacePolytope_def]
    rwa [← h1]
  · let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    let C : ℝ := max 1 (Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ fun i ↦ h i / h₀ i)
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsub : halfspacePolytope u h ⊆ C • halfspacePolytope u h₀ := by
      intro x hx
      refine ⟨C⁻¹ • x, fun i ↦ ?_, by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ hCpos.ne', one_smul]⟩
      rw [real_inner_smul_left]
      have hle : h i / h₀ i ≤ C :=
        (Finset.le_sup' (fun j ↦ h j / h₀ j) (Finset.mem_univ i)).trans (le_max_right _ _)
      have hhi : h i ≤ C * h₀ i := (div_le_iff₀ (hh₀_pos i)).mp hle
      have h1 : C⁻¹ * ⟪x, u i⟫ ≤ C⁻¹ * h i :=
        mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hCpos.le)
      have h2 : C⁻¹ * h i ≤ h₀ i := calc
        C⁻¹ * h i ≤ C⁻¹ * (C * h₀ i) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hCpos.le)
        _ = h₀ i := by rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
      exact h1.trans h2
    exact (hcomp₀.smul C).of_isClosed_subset (isClosed_halfspacePolytope u h) hsub

private lemma exists_pos_circuit_of_compact {n N : ℕ} (hn : 1 ≤ n)
    {u : Fin N → EuclideanSpace ℝ (Fin n)} (hN : n ≤ N) (hgp : GenPosNormals u) {h₀ : Fin N → ℝ}
    (hh₀_pos : ∀ i : Fin N, 0 < h₀ i) (hcomp₀ : IsCompact (halfspacePolytope u h₀)) :
    ∃ S : Finset (Fin N), S.card = n + 1 ∧
      ∃ c : Fin N → ℝ, (∀ i ∈ S, 0 < c i) ∧ ∑ i ∈ S, c i • u i = 0 := by
  classical
  have hNpos : 0 < N := lt_of_lt_of_le (by omega) hN
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (Set.range u) := by
    by_contra hnot
    have hcompK : IsCompact (convexHull ℝ (Set.range u)) :=
      (Set.finite_range u).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f, r, hr0, hrf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      hcompK.isClosed hnot
    let z : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
    have hfz : ∀ y, f y = ⟪z, y⟫ := fun y ↦ by simp [z, InnerProductSpace.toDual_symm_apply]
    have hrpos : 0 < r := by simpa using hr0
    have hzu : ∀ i : Fin N, r < ⟪z, u i⟫ := fun i ↦ by
      rw [← hfz]; exact hrf (u i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
    obtain ⟨R, hR⟩ := hcomp₀.isBounded.subset_closedBall 0
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      have := hzu ⟨0, hNpos⟩; rw [hz0, inner_zero_left] at this; linarith
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let t : ℝ := (max R 0 + 1) / ‖z‖
    have htpos : 0 < t := div_pos (by linarith [le_max_right R 0]) hnz
    have hmem : t • (-z) ∈ halfspacePolytope u h₀ := fun i ↦ by
      rw [real_inner_smul_left, inner_neg_left]
      have : 0 < ⟪z, u i⟫ := hrpos.trans (hzu i)
      nlinarith [hh₀_pos i]
    have hnorm : ‖t • (-z)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    rw [norm_smul, Real.norm_of_nonneg htpos.le, norm_neg, div_mul_cancel₀ _ hnz.ne'] at hnorm
    linarith [le_max_left R 0]
  have hrange : Set.range u = (Finset.univ.image u : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x; simp
  rw [hrange, Finset.convexHull_eq] at hzero_mem
  obtain ⟨w, hw0, hw1, hcm⟩ := hzero_mem
  rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hcm
  have hex : ∃ k : ℕ, ∃ S : Finset (Fin N), S.card = k ∧ S.Nonempty ∧
      ∃ c : Fin N → ℝ, (∀ i ∈ S, 0 < c i) ∧ ∑ i ∈ S, c i • u i = 0 := by
    let rep : EuclideanSpace ℝ (Fin n) → Fin N := fun y ↦
      if hy : y ∈ Finset.univ.image u then (Finset.mem_image.mp hy).choose else ⟨0, hNpos⟩
    let c₀ : Fin N → ℝ := fun i ↦
      ∑ y ∈ (Finset.univ.image u).filter (fun y ↦ rep y = i), w y
    have hc₀_nn : ∀ i, 0 ≤ c₀ i := fun i ↦
      Finset.sum_nonneg fun y hy ↦ hw0 y (Finset.mem_filter.mp hy).1
    have hc₀_sum1 : ∑ i : Fin N, c₀ i = 1 := by
      rw [← hw1]
      exact Finset.sum_fiberwise_of_maps_to (g := rep) (fun _ _ ↦ Finset.mem_univ _) w
    have hc₀_vec : ∑ i : Fin N, c₀ i • u i = 0 := by
      rw [← hcm]
      have h1 : ∀ i : Fin N, c₀ i • u i =
          ∑ y ∈ (Finset.univ.image u).filter (fun y ↦ rep y = i), w y • y := fun i ↦ by
        dsimp only [c₀]; rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        obtain ⟨hyimg, hyrep⟩ := Finset.mem_filter.mp hy
        have hurep : u (rep y) = y := by
          simp only [rep, hyimg, ↓reduceDIte]; exact (Finset.mem_image.mp hyimg).choose_spec.2
        rw [← hyrep, hurep]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (g := rep) (fun _ _ ↦ Finset.mem_univ _)
        (fun y ↦ w y • y)
    let S₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ 0 < c₀ i
    have hS₀_ne : S₀.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ i : Fin N, c₀ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hnot : i ∉ S₀ := by rw [hempty]; exact Finset.notMem_empty i
        have hle : c₀ i ≤ 0 := not_lt.mp fun hp ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        exact le_antisymm hle (hc₀_nn i)
      linarith
    refine ⟨S₀.card, S₀, rfl, hS₀_ne, c₀, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
    rw [← hc₀_vec]
    exact Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦ by
      have hle : c₀ i ≤ 0 := not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
      rw [le_antisymm hle (hc₀_nn i), zero_smul]
  let k_min := Nat.find hex
  obtain ⟨S, hScard, hSne, c, hcpos, hcsum⟩ := Nat.find_spec hex
  have hk_min : ∀ k < k_min, ¬ ∃ S' : Finset (Fin N), S'.card = k ∧ S'.Nonempty ∧
      ∃ c' : Fin N → ℝ, (∀ i ∈ S', 0 < c' i) ∧ ∑ i ∈ S', c' i • u i = 0 :=
    fun k hk ↦ Nat.find_min hex hk
  have hge : n + 1 ≤ S.card := by
    by_contra hlt; push Not at hlt
    have hle : S.card ≤ n := Nat.lt_succ_iff.mp hlt
    obtain ⟨I, hSI, hIcard⟩ := Finset.exists_superset_card_eq hle (by simpa using hN)
    have hli := hgp I hIcard
    let g : I → ℝ := fun i ↦ if i.val ∈ S then c i.val else 0
    have hsumI : ∑ i : I, g i • u i.val = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach I (fun i ↦ (if i ∈ S then c i else 0) • u i)]
      have heq : ∑ i ∈ I, (if i ∈ S then c i else 0) • u i = ∑ i ∈ S, c i • u i := by
        rw [← Finset.sum_subset hSI (fun i _ hi ↦ by simp [hi])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      rw [heq, hcsum]
    obtain ⟨i₀, hi₀⟩ := hSne
    have h0 := (Fintype.linearIndependent_iff.mp hli g hsumI) ⟨i₀, hSI hi₀⟩
    simp only [g, hi₀, ↓reduceIte] at h0
    exact (hcpos i₀ hi₀).ne' h0
  have hle : S.card ≤ n + 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq (le_of_lt hgt)
    obtain ⟨b, hb_ne, hb_out, hbsum⟩ := exists_circuit_coeffs hgp hIcard
    obtain ⟨i₀, hi₀I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    let b' : Fin N → ℝ := if 0 < b i₀ then b else -b
    have hb'_out : ∀ j ∉ I, b' j = 0 := fun j hj ↦ by
      dsimp only [b']; split_ifs <;> simp [hb_out j hj]
    have hb'_sum : ∑ i ∈ S, b' i • u i = 0 := by
      have h1 : ∑ i ∈ S, b' i • u i = ∑ i ∈ I, b' i • u i := by
        symm; exact Finset.sum_subset hIS fun j _ hj ↦ by rw [hb'_out j hj, zero_smul]
      rw [h1]; dsimp only [b']; split_ifs
      · exact hbsum
      · simp [hbsum]
    have hb'_pos_ex : ∃ i ∈ S, 0 < b' i := by
      refine ⟨i₀, hIS hi₀I, ?_⟩
      dsimp only [b']; split_ifs with h
      · exact h
      · simp only [Pi.neg_apply, Left.neg_pos_iff]
        exact lt_of_le_of_ne (not_lt.mp h) (hb_ne i₀ hi₀I)
    let P : Finset (Fin N) := S.filter fun i ↦ 0 < b' i
    have hPne : P.Nonempty := by
      obtain ⟨i, hiS, hbi⟩ := hb'_pos_ex; exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hbi⟩⟩
    obtain ⟨i₁, hi₁P, hi₁_min⟩ := P.exists_min_image (fun i ↦ c i / b' i) hPne
    let lam : ℝ := c i₁ / b' i₁
    have hlam_pos : 0 < lam :=
      div_pos (hcpos i₁ (Finset.mem_filter.mp hi₁P).1) (Finset.mem_filter.mp hi₁P).2
    let c' : Fin N → ℝ := fun i ↦ c i - lam * b' i
    have hc'_nn : ∀ i ∈ S, 0 ≤ c' i := fun i hiS ↦ by
      dsimp only [c']
      by_cases hbi : 0 < b' i
      · have := (le_div_iff₀ hbi).mp (hi₁_min i (Finset.mem_filter.mpr ⟨hiS, hbi⟩))
        linarith
      · push Not at hbi; linarith [mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hbi, hcpos i hiS]
    have hc'_i₁ : c' i₁ = 0 := by
      dsimp only [c', lam]; rw [div_mul_cancel₀ _ (Finset.mem_filter.mp hi₁P).2.ne', sub_self]
    have hc'_sum : ∑ i ∈ S, c' i • u i = 0 := by
      simp_rw [c', sub_smul, Finset.sum_sub_distrib, hcsum, zero_sub, neg_eq_zero, mul_smul,
        ← Finset.smul_sum, hb'_sum, smul_zero]
    let S' : Finset (Fin N) := S.filter fun i ↦ 0 < c' i
    have hS'_ssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
      have hi₁S' : i₁ ∈ S' := h ▸ (Finset.mem_filter.mp hi₁P).1
      linarith [(Finset.mem_filter.mp hi₁S').2, hc'_i₁]⟩
    have hS'_ne : S'.Nonempty := by
      have hdiff_ne : (S \ I).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIS]; omega)
      obtain ⟨j, hj⟩ := hdiff_ne
      obtain ⟨hjS, hjI⟩ := Finset.mem_sdiff.mp hj
      exact ⟨j, Finset.mem_filter.mpr ⟨hjS, by simp [c', hb'_out j hjI, hcpos j hjS]⟩⟩
    have hS'_sum : ∑ i ∈ S', c' i • u i = 0 := by
      rw [← hc'_sum]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hiS hiS' ↦ by
        have hle0 : c' i ≤ 0 := not_lt.mp fun hp ↦ hiS' (Finset.mem_filter.mpr ⟨hiS, hp⟩)
        rw [le_antisymm hle0 (hc'_nn i hiS), zero_smul]
    exact hk_min S'.card (by dsimp only [k_min]; rw [← hScard]; exact Finset.card_lt_card hS'_ssub)
      ⟨S', rfl, hS'_ne, c', fun i hi ↦ (Finset.mem_filter.mp hi).2, hS'_sum⟩
  exact ⟨S, le_antisymm hle hge, c, hcpos, hcsum⟩

/-! ### Section 2: Simplex Polytope Type and Hodge--Riemann Base Case -/

private lemma card_filter_lt_eq_one {m : ℕ} {f : Fin (m + 1) → ℝ} (hinj : Function.Injective f)
    {k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun r : Fin (m + 1) ↦
      (Finset.univ.filter fun s : Fin (m + 1) ↦ f s < f r).card = k).card = 1 := by
  classical
  let rk : Fin (m + 1) → ℕ := fun r ↦ (Finset.univ.filter fun s : Fin (m + 1) ↦ f s < f r).card
  have hrk_mono : ∀ r₁ r₂, f r₁ < f r₂ → rk r₁ < rk r₂ := fun r₁ r₂ hlt ↦
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.trans hlt⟩,
       fun heq ↦ by
        have hr1 : r₁ ∈ Finset.univ.filter fun s ↦ f s < f r₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hlt⟩
        rw [← heq] at hr1; exact lt_irrefl _ (Finset.mem_filter.mp hr1).2⟩
  have hrk_inj : Function.Injective rk := fun r₁ r₂ h ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (hinj.ne hne) with hlt | hgt
    · exact (hrk_mono r₁ r₂ hlt).ne h
    · exact (hrk_mono r₂ r₁ hgt).ne h.symm
  have hrk_lt : ∀ r : Fin (m + 1), rk r < m + 1 := fun r ↦ by
    have hss : (Finset.univ.filter fun s ↦ f s < f r) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
        have hr : r ∈ Finset.univ.filter fun s ↦ f s < f r := by rw [heq]; exact Finset.mem_univ r
        exact lt_irrefl _ (Finset.mem_filter.mp hr).2⟩
    simpa using Finset.card_lt_card hss
  let e : Fin (m + 1) → Fin (m + 1) := fun r ↦ ⟨rk r, hrk_lt r⟩
  have he_surj : Function.Surjective e :=
    Finite.injective_iff_surjective.mp fun r₁ r₂ h ↦ hrk_inj (congrArg Fin.val h)
  obtain ⟨r₀, hr₀⟩ := he_surj ⟨k, Nat.lt_succ_of_le hk⟩
  have hfilt : (Finset.univ.filter fun r : Fin (m + 1) ↦ rk r = k) = {r₀} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ hrk_inj (h.trans (congrArg Fin.val hr₀).symm),
      fun h ↦ h ▸ congrArg Fin.val hr₀⟩
  rw [hfilt, Finset.card_singleton]

/-- Given a compact simple `n`-polytope type (`2 ≤ n`) with outer normals in general position and
a strictly positive support vector `h₀ ∈ T.cone`, there exists an `n`-simplex type `T_s` using
`n + 1` of the normals of `T` and a strictly positive ambient support vector `h_s` realizing `T_s`
and satisfying the Hodge--Riemann bilinear relations. -/
theorem exists_simplex_hodgeRiemann_of_genPos {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h₀ : Fin N → ℝ} (hh₀ : h₀ ∈ T.cone) (hh₀_pos : ∀ i : Fin N, 0 < h₀ i)
    (hgp : GenPosNormals T.normals) :
    ∃ (T_s : SimplePolytopeType n (n + 1)) (ι_s : Fin (n + 1) → Fin N),
      Function.Injective ι_s ∧ (∀ r, T_s.normals r = T.normals (ι_s r)) ∧
      ∃ h_s : Fin N → ℝ, (∀ i, 0 < h_s i) ∧ (h_s ∘ ι_s) ∈ T_s.cone ∧
        (∀ I ∈ T_s.vertices, ∀ j : Fin N, j ∉ I.image ι_s →
          ⟪T_s.vertexPoint I (h_s ∘ ι_s), T.normals j⟫ < h_s j) ∧
        (SatisfiesHodgeRiemann T_s) (h_s ∘ ι_s) := by
  classical
  let u := T.normals
  have hu_norm : ∀ i, ‖u i‖ = 1 := T.norm_normals
  have hNge : n ≤ N := by
    obtain ⟨I, hI⟩ := T.vertices_nonempty
    calc n = I.card := (T.card_vertex I hI).symm
      _ ≤ N := by simpa using Finset.card_le_univ I
  obtain ⟨S, hS, c, hcpos, hcsum⟩ :=
    exists_pos_circuit_of_compact (by omega) hNge hgp hh₀_pos (T.isCompact_halfspacePolytope hh₀)
  let eS : Fin (n + 1) ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hS)).symm
  let ι_s : Fin (n + 1) → Fin N := fun r ↦ (eS r).val
  have hι_inj : Function.Injective ι_s := fun r₁ r₂ h ↦ eS.injective (Subtype.ext h)
  have hι_range : Set.range ι_s = (S : Set (Fin N)) := by
    ext i; simp only [Set.mem_range, Finset.mem_coe, ι_s]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eS r).property, fun hi ↦ ⟨eS.symm ⟨i, hi⟩, by simp⟩⟩
  have hT_li : ∀ I ∈ Finset.univ.image (fun r : Fin (n + 1) ↦ Finset.univ.erase r),
      LinearIndependent ℝ (fun i : I ↦ u (ι_s i.val)) := fun I hI ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hI
    have hcard : ((Finset.univ.erase r).image ι_s).card = n := by
      rw [Finset.card_image_of_injective _ hι_inj, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_fin]; omega
    have hli := hgp _ hcard
    let eI : (Finset.univ.erase r) ≃ ((Finset.univ.erase r).image ι_s) :=
      Equiv.ofBijective (fun i ↦ ⟨ι_s i.val, Finset.mem_image_of_mem ι_s i.property⟩)
        ⟨fun _ _ h ↦ Subtype.ext (hι_inj (Subtype.mk.inj h)), fun ⟨j, hj⟩ ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact ⟨⟨i, hi⟩, rfl⟩⟩
    exact (linearIndependent_equiv eI).mpr hli
  let T_s : SimplePolytopeType n (n + 1) :=
    { normals := fun r ↦ u (ι_s r)
      norm_normals := fun r ↦ hu_norm (ι_s r)
      vertices := Finset.univ.image (fun r : Fin (n + 1) ↦ Finset.univ.erase r)
      vertices_nonempty := ⟨Finset.univ.erase 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      card_vertex := fun I hI ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hI
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]; omega
      linIndep_vertex := hT_li
      incident_facet := fun r ↦ by
        let z : Fin n := ⟨0, by omega⟩
        have hne : r.succAbove z ≠ r := Fin.succAbove_ne r z
        exact ⟨Finset.univ.erase (r.succAbove z),
          Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r⟩⟩ }
  let c' : Fin (n + 1) → ℝ := fun r ↦ c (ι_s r)
  have hc'_pos : ∀ r, 0 < c' r := fun r ↦ hcpos (ι_s r) (eS r).property
  have hc'_sum : ∑ r : Fin (n + 1), c' r • T_s.normals r = 0 := by
    rw [← hcsum]
    refine Finset.sum_bij (fun r _ ↦ ι_s r) (fun r _ ↦ (eS r).property)
      (fun _ _ _ _ h ↦ hι_inj h) (fun i hi ↦ ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp [ι_s]⟩)
      (fun _ _ ↦ rfl)
  let Ctot : ℝ := ∑ r : Fin (n + 1), c' r
  have hCtot_pos : 0 < Ctot := Finset.sum_pos (fun r _ ↦ hc'_pos r) ⟨0, Finset.mem_univ 0⟩
  let ones : Fin (n + 1) → ℝ := fun _ ↦ 1
  have hv_mem : ∀ r : Fin (n + 1), Finset.univ.erase r ∈ T_s.vertices := fun r ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    fun r ↦ T_s.vertexPoint (Finset.univ.erase r) ones
  have hv_eq : ∀ r s : Fin (n + 1), s ≠ r → ⟪v r, T_s.normals s⟫ = 1 := fun r s hsr ↦
    T_s.inner_vertexPoint_eq (hv_mem r) ones (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
  have hv_self : ∀ r : Fin (n + 1), ⟪v r, T_s.normals r⟫ = -(Ctot - c' r) / c' r := fun r ↦ by
    have h0 : ⟪v r, ∑ s : Fin (n + 1), c' s • T_s.normals s⟫ = 0 := by
      rw [hc'_sum, inner_zero_right]
    rw [inner_sum] at h0
    have hsplit := Finset.add_sum_erase Finset.univ (fun s ↦ ⟪v r, c' s • T_s.normals s⟫)
      (Finset.mem_univ r)
    rw [h0, real_inner_smul_right] at hsplit
    have her : ∑ s ∈ Finset.univ.erase r, ⟪v r, c' s • T_s.normals s⟫ = Ctot - c' r := by
      have h1 : ∑ s ∈ Finset.univ.erase r, ⟪v r, c' s • T_s.normals s⟫ =
          ∑ s ∈ Finset.univ.erase r, c' s :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [real_inner_smul_right, hv_eq r s (Finset.mem_erase.mp hs).1, mul_one]
      rw [h1]; dsimp only [Ctot]
      rw [← Finset.sum_erase_add Finset.univ c' (Finset.mem_univ r)]; ring
    rw [her] at hsplit
    rw [eq_div_iff (hc'_pos r).ne']; linarith
  have hv_lt : ∀ r : Fin (n + 1), ⟪v r, T_s.normals r⟫ < 1 := fun r ↦ by
    rw [hv_self r, div_lt_iff₀ (hc'_pos r)]; linarith [hCtot_pos]
  have hones_cone : ones ∈ T_s.cone := by
    rw [mem_cone_iff, isInCone_iff]
    refine ⟨fun I hI j hj ↦ ?_, Set.Subset.antisymm ?_ ?_,
      ⟨0, T_s.mem_interior_halfspacePolytope_iff.mpr fun r ↦ by simp [ones]⟩⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hI
      have hjr : j = r := by
        by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      subst hjr; exact hv_lt j
    · intro x hx
      let w : Fin (n + 1) → ℝ := fun r ↦ c' r * (1 - ⟪x, T_s.normals r⟫) / Ctot
      have hw_nn : ∀ r, 0 ≤ w r := fun r ↦
        div_nonneg (mul_nonneg (hc'_pos r).le (sub_nonneg.mpr (hx r))) hCtot_pos.le
      have hw_sum : ∑ r : Fin (n + 1), w r = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div, div_eq_one_iff_eq hCtot_pos.ne']
        have hlin : ∑ r : Fin (n + 1), c' r * (1 - ⟪x, T_s.normals r⟫) =
            Ctot - ⟪x, ∑ r : Fin (n + 1), c' r • T_s.normals r⟫ := by
          rw [inner_sum]
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, real_inner_smul_right, Ctot]
        rw [hlin, hc'_sum, inner_zero_right, sub_zero]
      have hx_eq : x = ∑ r : Fin (n + 1), w r • v r := by
        have hinner : ∀ s : Fin (n + 1), ⟪∑ r : Fin (n + 1), w r • v r, T_s.normals s⟫ =
            ⟪x, T_s.normals s⟫ := fun s ↦ by
          rw [sum_inner]
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun r ↦ ⟪w r • v r, T_s.normals s⟫) (Finset.mem_univ s)
          rw [← hsplit, real_inner_smul_left, hv_self s]
          have her : ∑ r ∈ Finset.univ.erase s, ⟪w r • v r, T_s.normals s⟫ = 1 - w s := by
            have h1 : ∑ r ∈ Finset.univ.erase s, ⟪w r • v r, T_s.normals s⟫ =
                ∑ r ∈ Finset.univ.erase s, w r :=
              Finset.sum_congr rfl fun r hr ↦ by
                rw [real_inner_smul_left, hv_eq r s (Finset.mem_erase.mp hr).1.symm, mul_one]
            rw [h1, ← hw_sum, ← Finset.sum_erase_add Finset.univ w (Finset.mem_univ s)]; ring
          rw [her]; dsimp only [w]
          have hcs := (hc'_pos s).ne'
          have hCt := hCtot_pos.ne'
          field_simp; ring
        apply (T_s.vertexInnerEquiv (hv_mem 0)).injective
        ext s; rw [vertexInnerEquiv_apply, vertexInnerEquiv_apply, hinner s.val]
      rw [hx_eq]
      exact (convex_convexHull ℝ _).sum_mem (fun r _ ↦ hw_nn r) hw_sum fun r _ ↦
        subset_convexHull ℝ _ ⟨Finset.univ.erase r, hv_mem r, rfl⟩
    · refine convexHull_min ?_ (convex_halfspacePolytope _ _)
      rintro _ ⟨I, hI, rfl⟩ s
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hI
      by_cases hsr : s = r
      · subst hsr; exact (hv_lt s).le
      · exact (hv_eq r s hsr).le
  let R : ℝ := 1 + ∑ r : Fin (n + 1), ‖v r‖
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ r : Fin (n + 1), ‖v r‖ := Finset.sum_nonneg fun r _ ↦ norm_nonneg _
    linarith
  let h_s : Fin N → ℝ := fun i ↦ if i ∈ S then 1 else R
  have hh_s_comp : h_s ∘ ι_s = ones := funext fun r ↦ by simp [h_s, ι_s, (eS r).property, ones]
  have hh_s_pos : ∀ i, 0 < h_s i := fun i ↦ by dsimp only [h_s]; split_ifs <;> linarith
  have hslack_ext : ∀ I ∈ T_s.vertices, ∀ j : Fin N, j ∉ I.image ι_s →
      ⟪T_s.vertexPoint I (h_s ∘ ι_s), u j⟫ < h_s j := fun I hI j hj ↦ by
    rw [hh_s_comp]
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hI
    by_cases hjS : j ∈ S
    · have hjr : j ∈ Set.range ι_s := by rw [hι_range]; exact hjS
      obtain ⟨s, hs⟩ := hjr
      have hje : j = ι_s r := by
        by_cases hsr : s = r
        · exact hs.symm.trans (congrArg ι_s hsr)
        · exact (hj (Finset.mem_image.mpr
            ⟨s, Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩, hs⟩)).elim
      subst hje
      change ⟪v r, T_s.normals r⟫ < if ι_s r ∈ S then 1 else R
      simp only [ι_s, (eS r).property, ↓reduceIte]; exact hv_lt r
    · simp only [h_s, hjS, ↓reduceIte]
      have hle1 : ⟪v r, u j⟫ ≤ ‖v r‖ := calc
        ⟪v r, u j⟫ ≤ ‖v r‖ * ‖u j‖ := real_inner_le_norm _ _
        _ = ‖v r‖ := by rw [hu_norm j, mul_one]
      have hle2 : ‖v r‖ ≤ ∑ s : Fin (n + 1), ‖v s‖ :=
        Finset.single_le_sum (fun s _ ↦ norm_nonneg (v s)) (Finset.mem_univ r)
      dsimp only [R]; linarith
  have hHR_s : (SatisfiesHodgeRiemann T_s) (h_s ∘ ι_s) := by
    rw [hh_s_comp]
    refine (satisfiesHodgeRiemann_of_hilbertFun_eq_one T_s) (by omega) hones_cone fun k hk ↦ ?_
    obtain ⟨g, hg⟩ := (exists_isGenericFunctional T_s) hones_cone
    rw [(hilbertFun_polytopeAnnIdeal_eq_card_downFacets T_s) hn hones_cone hg k]
    have hdown_eq : ∀ r : Fin (n + 1),
        (downFacets T_s) g (hv_mem r) =
          Finset.univ.filter (fun s : Fin (n + 1) ↦ ⟪v s, g⟫ < ⟪v r, g⟫) := fun r ↦ by
      ext s; rw [mem_downFacets_iff, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      by_cases hsr : s = r
      · subst hsr; simp
      · have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩
        have hα : 0 < 1 - ⟪v s, T_s.normals s⟫ := sub_pos.mpr (hv_lt s)
        have hvec : v s - v r =
            (1 - ⟪v s, T_s.normals s⟫) •
              (T_s.vertexInnerEquiv (hv_mem r)).symm (Pi.single ⟨s, hs_mem⟩ (-1)) := by
          apply (T_s.vertexInnerEquiv (hv_mem r)).injective
          ext ⟨t, ht⟩
          rw [map_smul, LinearEquiv.apply_symm_apply, vertexInnerEquiv_apply, inner_sub_left,
            Pi.smul_apply, smul_eq_mul]
          by_cases hts : t = s
          · subst hts
            simp only [hv_eq r t (Finset.mem_erase.mp ht).1, Pi.single_eq_same]; ring
          · have hts' : (⟨t, ht⟩ : ↥(Finset.univ.erase r)) ≠ ⟨s, hs_mem⟩ :=
              fun h ↦ hts (congrArg Subtype.val h)
            rw [hv_eq s t hts, hv_eq r t (Finset.mem_erase.mp ht).1,
              Pi.single_eq_of_ne hts', mul_zero, sub_self]
        have hinner : ⟪v s, g⟫ - ⟪v r, g⟫ = (1 - ⟪v s, T_s.normals s⟫) *
            ⟪(T_s.vertexInnerEquiv (hv_mem r)).symm (Pi.single ⟨s, hs_mem⟩ (-1)), g⟫ := by
          rw [← inner_sub_left, hvec, real_inner_smul_left]
        refine ⟨fun ⟨_, hlt⟩ ↦ by nlinarith, fun hlt ↦ ⟨hs_mem, by nlinarith⟩⟩
    have hf_inj : Function.Injective (fun r : Fin (n + 1) ↦ ⟪v r, g⟫) := fun r₁ r₂ heq ↦ by
      by_contra hne
      have hI_ne : Finset.univ.erase r₁ ≠ Finset.univ.erase r₂ := fun h ↦ by
        have hmem : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩
        rw [← h] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
      exact ((isGenericFunctional_iff _ _ _).mp hg).1 _ (hv_mem r₁) _ (hv_mem r₂) hI_ne heq
    have hdown_congr : ∀ {I₁ I₂ : Finset (Fin (n + 1))} (h1 : I₁ ∈ T_s.vertices)
        (h2 : I₂ ∈ T_s.vertices), I₁ = I₂ → (downFacets T_s) g h1 = (downFacets T_s) g h2 := by
      rintro I₁ _ h1 h2 rfl; rfl
    trans (Finset.univ.filter fun r : Fin (n + 1) ↦
      (Finset.univ.filter fun s : Fin (n + 1) ↦ ⟪v s, g⟫ < ⟪v r, g⟫).card = k).card
    · refine Finset.card_bij (fun I _ ↦ (Finset.mem_image.mp I.property).choose) ?_ ?_ ?_
      · intro I hI
        have hspec := (Finset.mem_image.mp I.property).choose_spec
        set r := (Finset.mem_image.mp I.property).choose
        rw [Finset.mem_filter] at hI ⊢
        refine ⟨Finset.mem_univ r, ?_⟩
        rw [← hdown_eq r, ← hdown_congr I.property (hv_mem r) hspec.2.symm]; exact hI.2
      · intro I₁ _ I₂ _ heq
        have h1 := (Finset.mem_image.mp I₁.property).choose_spec.2
        have h2 := (Finset.mem_image.mp I₂.property).choose_spec.2
        exact Subtype.ext (h1.symm.trans ((congrArg Finset.univ.erase heq).trans h2))
      · intro r hr
        rw [Finset.mem_filter] at hr
        refine ⟨⟨Finset.univ.erase r, hv_mem r⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
        · rw [hdown_eq r]; exact hr.2
        · have hspec := (Finset.mem_image.mp (hv_mem r)).choose_spec.2
          by_contra hne
          have hmem : r ∈ Finset.univ.erase ((Finset.mem_image.mp (hv_mem r)).choose) :=
            Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ r⟩
          rw [hspec] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    · exact card_filter_lt_eq_one hf_inj hk
  exact ⟨T_s, ι_s, hι_inj, fun _ ↦ rfl, h_s, hh_s_pos, hh_s_comp ▸ hones_cone, hslack_ext, hHR_s⟩

/-! ### Section 3: Off-Wall Active Polytope Types and Reindexing Invariance -/

/-- The finite set of simple vertices (`n`-element active normal frames with strict slack on all
remaining halfspaces) of `halfspacePolytope u h`. -/
noncomputable def feasibleVerts {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n))
    (h : Fin N → ℝ) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter fun I : Finset (Fin N) ↦
    I.card = n ∧ ∃ x ∈ halfspacePolytope u h,
      (∀ i ∈ I, ⟪x, u i⟫ = h i) ∧ (∀ j : Fin N, j ∉ I → ⟪x, u j⟫ < h j)

/-- Membership characterization for `feasibleVerts`. -/
theorem mem_feasibleVerts_iff {n N : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin n)}
    {h : Fin N → ℝ} {I : Finset (Fin N)} :
    I ∈ feasibleVerts u h ↔ I.card = n ∧ ∃ x ∈ halfspacePolytope u h,
      (∀ i ∈ I, ⟪x, u i⟫ = h i) ∧ (∀ j : Fin N, j ∉ I → ⟪x, u j⟫ < h j) := by
  classical
  simp [feasibleVerts]

/-- At any strictly positive support vector `h` where `halfspacePolytope u h` is compact and no
point has more than `n` active bounding hyperplanes, restricting to the facets incident to at least
one vertex yields a compact simple `n`-polytope type with `h ∘ ι ∈ T.cone`. -/
theorem exists_activeType_of_no_degenerate_pt {n N : ℕ} (hn : 2 ≤ n)
    {u : Fin N → EuclideanSpace ℝ (Fin n)} (hu_norm : ∀ i, ‖u i‖ = 1) (hgp : GenPosNormals u)
    {h : Fin N → ℝ} (hh_pos : ∀ i, 0 < h i) (hcomp : IsCompact (halfspacePolytope u h))
    (hndeg : ∀ w ∈ halfspacePolytope u h,
      (Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = h i).card ≤ n) :
    ∃ (M : ℕ) (T : SimplePolytopeType n M) (ι : Fin M → Fin N),
      Function.Injective ι ∧ (∀ r, T.normals r = u (ι r)) ∧
      T.vertices.image (fun I ↦ I.image ι) = feasibleVerts u h ∧
      (h ∘ ι) ∈ T.cone ∧ halfspacePolytope (u ∘ ι) (h ∘ ι) = halfspacePolytope u h ∧
      (∀ I ∈ T.vertices, ∀ j : Fin N, j ∉ I.image ι → ⟪T.vertexPoint I (h ∘ ι), u j⟫ < h j) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let V := feasibleVerts u h
  have hextr_mem : ∀ w ∈ (halfspacePolytope u h).extremePoints ℝ,
      (Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = h i) ∈ V := fun w hw ↦ by
    let A := Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = h i
    have hAcard : A.card = n :=
      le_antisymm (hndeg w hw.1) (card_active_ge_of_mem_extremePoints hw)
    exact mem_feasibleVerts_iff.mpr ⟨hAcard, w, hw.1, fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun j hj ↦ lt_of_le_of_ne (hw.1 j) fun heq ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)⟩
  have hP_eq_hull : halfspacePolytope u h = convexHull ℝ
      ((V.image fun I ↦ if hI : I.card = n then framePointLM hn1 u hI (hgp I hI) h else 0 :
        Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_halfspacePolytope u h))
    · rw [← closure_convexHull_extremePoints hcomp (convex_halfspacePolytope u h)]
      refine closure_minimal (convexHull_mono fun w hw ↦ ?_)
        ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).isClosed
      let A := Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = h i
      have hAV : A ∈ V := hextr_mem w hw
      have hAc : A.card = n := (mem_feasibleVerts_iff.mp hAV).1
      have hw_eq : w = framePointLM hn1 u hAc (hgp A hAc) h :=
        eq_framePointLM_of_inner_eq hn1 u hAc (hgp A hAc) fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨A, hAV, by simp [hAc, hw_eq]⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨I, hIV, rfl⟩ := hx
      obtain ⟨hIc, y, hyP, hyI, _⟩ := mem_feasibleVerts_iff.mp hIV
      have hy_eq : y = framePointLM hn1 u hIc (hgp I hIc) h :=
        eq_framePointLM_of_inner_eq hn1 u hIc (hgp I hIc) hyI
      simp only [hIc, ↓reduceDIte, ← hy_eq]; exact hyP
  have hV_ne : V.Nonempty := by
    by_contra hve
    rw [Finset.not_nonempty_iff_eq_empty] at hve
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ halfspacePolytope u h := fun i ↦ by
      rw [inner_zero_left]; exact (hh_pos i).le
    rw [hP_eq_hull, hve] at h0; simp at h0
  let Act : Finset (Fin N) := V.biUnion id
  let M : ℕ := Act.card
  let eA : Fin M ≃ Act := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let ι : Fin M → Fin N := fun r ↦ (eA r).val
  have hι_inj : Function.Injective ι := fun a b hab ↦ eA.injective (Subtype.ext hab)
  have hI_sub_Act : ∀ I ∈ V, I ⊆ Act := fun I hI i hi ↦ Finset.mem_biUnion.mpr ⟨I, hI, hi⟩
  let preV : Finset (Fin N) → Finset (Fin M) := fun I ↦ Finset.univ.filter fun r ↦ ι r ∈ I
  have hpre_img : ∀ I ∈ V, (preV I).image ι = I := fun I hI ↦ by
    ext i; simp only [Finset.mem_image, preV, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr, hri⟩ ↦ hri ▸ hr, fun hi ↦
      ⟨eA.symm ⟨i, hI_sub_Act I hI hi⟩, by simp [ι, hi], by simp [ι]⟩⟩
  have hpre_card : ∀ I ∈ V, (preV I).card = n := fun I hI ↦ by
    rw [← Finset.card_image_of_injective _ hι_inj, hpre_img I hI]
    exact (mem_feasibleVerts_iff.mp hI).1
  let T : SimplePolytopeType n M :=
    { normals := fun r ↦ u (ι r)
      norm_normals := fun r ↦ hu_norm (ι r)
      vertices := V.image preV
      vertices_nonempty := hV_ne.image preV
      card_vertex := fun J hJ ↦ by
        obtain ⟨I, hIV, rfl⟩ := Finset.mem_image.mp hJ; exact hpre_card I hIV
      linIndep_vertex := fun J hJ ↦ by
        obtain ⟨I, hIV, rfl⟩ := Finset.mem_image.mp hJ
        have hli := hgp I (mem_feasibleVerts_iff.mp hIV).1
        let eJ : preV I ≃ I :=
          Equiv.ofBijective (fun r ↦ ⟨ι r.val, (Finset.mem_filter.mp r.property).2⟩)
            ⟨fun _ _ h ↦ Subtype.ext (hι_inj (Subtype.mk.inj h)),
             fun ⟨i, hi⟩ ↦ by
              have hmem : i ∈ (preV I).image ι := (hpre_img I hIV).symm ▸ hi
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨⟨r, hr⟩, rfl⟩⟩
        exact (linearIndependent_equiv eJ).mpr hli
      incident_facet := fun r ↦ by
        obtain ⟨I, hIV, hrI⟩ := Finset.mem_biUnion.mp (eA r).property
        exact ⟨preV I, Finset.mem_image_of_mem _ hIV,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrI⟩⟩ }
  have hT_verts : T.vertices = V.image preV := rfl
  have hverts_img : T.vertices.image (fun J ↦ J.image ι) = V := by
    ext I; rw [hT_verts]; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨I', hI'V, rfl⟩, rfl⟩; rwa [hpre_img I' hI'V],
      fun hIV ↦ ⟨preV I, ⟨I, hIV, rfl⟩, hpre_img I hIV⟩⟩
  have hvpt_eq : ∀ I ∈ V, ∀ (hI : I.card = n),
      T.vertexPoint (preV I) (h ∘ ι) = framePointLM hn1 u hI (hgp I hI) h := fun I hIV hI ↦
    (T.eq_vertexPoint_of_inner_eq (Finset.mem_image_of_mem _ hIV) fun r hr ↦
      inner_framePointLM_eq hn1 u hI (hgp I hI) h (Finset.mem_filter.mp hr).2).symm
  have hslack_all : ∀ J ∈ T.vertices, ∀ j : Fin N, j ∉ J.image ι →
      ⟪T.vertexPoint J (h ∘ ι), u j⟫ < h j := fun J hJ j hj ↦ by
    obtain ⟨I, hIV, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hIc, y, _, hyI, hy_out⟩ := mem_feasibleVerts_iff.mp hIV
    rw [hvpt_eq I hIV hIc, ← eq_framePointLM_of_inner_eq hn1 u hIc (hgp I hIc) hyI]
    exact hy_out j (by rwa [← hpre_img I hIV])
  have hhp_eq : halfspacePolytope (u ∘ ι) (h ∘ ι) = halfspacePolytope u h := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy r ↦ hy (ι r))
    by_contra hnot
    let B : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ h j < ⟪y, u j⟫
    have hBne : B.Nonempty := by
      by_contra hBe
      have hBemp := Finset.eq_empty_iff_forall_notMem.mp (Finset.not_nonempty_iff_eq_empty.mp hBe)
      apply hnot; intro j; by_contra hlt; push Not at hlt
      exact hBemp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    obtain ⟨j₀, hj₀B, hj₀_min⟩ := B.exists_min_image (fun j ↦ h j / ⟪y, u j⟫) hBne
    have hj₀_gt : h j₀ < ⟪y, u j₀⟫ := (Finset.mem_filter.mp hj₀B).2
    have hj₀_pos : 0 < ⟪y, u j₀⟫ := (hh_pos j₀).trans hj₀_gt
    let t : ℝ := h j₀ / ⟪y, u j₀⟫
    have ht_pos : 0 < t := div_pos (hh_pos j₀) hj₀_pos
    have ht_lt1 : t < 1 := (div_lt_one hj₀_pos).mpr hj₀_gt
    have hty_mem : t • y ∈ halfspacePolytope u h := fun j ↦ by
      rw [real_inner_smul_left]
      by_cases hjB : j ∈ B
      · have hjgt : h j < ⟪y, u j⟫ := (Finset.mem_filter.mp hjB).2
        exact (le_div_iff₀ ((hh_pos j).trans hjgt)).mp (hj₀_min j hjB)
      · have hjle : ⟪y, u j⟫ ≤ h j := not_lt.mp fun hgt ↦
          hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
        nlinarith [hh_pos j]
    have hty_eq : ⟪t • y, u j₀⟫ = h j₀ := by
      rw [real_inner_smul_left]; exact div_mul_cancel₀ _ hj₀_pos.ne'
    have hj₀_notAct : j₀ ∉ Act := fun hmem ↦ by
      have h1 := hy (eA.symm ⟨j₀, hmem⟩)
      simp only [Function.comp_apply, ι, Equiv.apply_symm_apply] at h1
      linarith
    rw [hP_eq_hull, Finset.convexHull_eq] at hty_mem
    obtain ⟨w, hw0, hw1, hcm⟩ := hty_mem
    set Sv := V.image fun I ↦ if hI : I.card = n then framePointLM hn1 u hI (hgp I hI) h else 0
    have hlt_all : ∀ z ∈ Sv, ⟪z, u j₀⟫ < h j₀ := fun z hz ↦ by
      obtain ⟨I, hIV, rfl⟩ := Finset.mem_image.mp hz
      have hIc : I.card = n := (mem_feasibleVerts_iff.mp hIV).1
      simp only [hIc, ↓reduceDIte, ← hvpt_eq I hIV hIc]
      exact hslack_all (preV I) (Finset.mem_image_of_mem _ hIV) j₀
        (by rw [hpre_img I hIV]; exact fun hjI ↦ hj₀_notAct (hI_sub_Act I hIV hjI))
    obtain ⟨z₀, hz₀, hwz₀⟩ : ∃ z ∈ Sv, 0 < w z := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_eq_zero fun z hz ↦ le_antisymm (hno z hz) (hw0 z hz)]
    have hsum_lt : ∑ z ∈ Sv, w z * ⟪z, u j₀⟫ < ∑ z ∈ Sv, w z * h j₀ :=
      Finset.sum_lt_sum (fun z hz ↦ mul_le_mul_of_nonneg_left (hlt_all z hz).le (hw0 z hz))
        ⟨z₀, hz₀, mul_lt_mul_of_pos_left (hlt_all z₀ hz₀) hwz₀⟩
    have hL : ⟪t • y, u j₀⟫ = ∑ z ∈ Sv, w z * ⟪z, u j₀⟫ := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner]
      exact Finset.sum_congr rfl fun z _ ↦ real_inner_smul_left _ _ _
    rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt; linarith
  have hcone : (h ∘ ι) ∈ T.cone := by
    rw [mem_cone_iff, isInCone_iff]
    refine ⟨fun J hJ r hr ↦ hslack_all J hJ (ι r) (fun hmem ↦ by
        obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hmem; exact hr (hι_inj heq ▸ hr')),
      ?_, ⟨0, T.mem_interior_halfspacePolytope_iff.mpr fun r ↦ by
        simpa using hh_pos (ι r)⟩⟩
    change halfspacePolytope (u ∘ ι) (h ∘ ι) = _
    rw [hhp_eq, hP_eq_hull]
    congr 1; ext x
    rw [hT_verts]; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨I, hIV, rfl⟩
      have hIc : I.card = n := (mem_feasibleVerts_iff.mp hIV).1
      exact ⟨preV I, ⟨I, hIV, rfl⟩, by simp only [hIc, ↓reduceDIte, hvpt_eq I hIV hIc]⟩
    · rintro ⟨_, ⟨I, hIV, rfl⟩, rfl⟩
      have hIc : I.card = n := (mem_feasibleVerts_iff.mp hIV).1
      exact ⟨I, hIV, by simp only [hIc, ↓reduceDIte, hvpt_eq I hIV hIc]⟩
  exact ⟨M, T, ι, hι_inj, fun _ ↦ rfl, hverts_img, hcone, hhp_eq, hslack_all⟩

/-- Two embedded simple `n`-polytope types (`2 ≤ n`) with identical ambient vertex sets satisfy
`SatisfiesHodgeRiemann` at the same ambient support vector equivalently. -/
theorem satisfiesHodgeRiemann_iff_of_same_image_vertices {n M₁ M₂ N : ℕ} (hn : 2 ≤ n)
    (T₁ : SimplePolytopeType n M₁) (T₂ : SimplePolytopeType n M₂)
    {u : Fin N → EuclideanSpace ℝ (Fin n)} {ι₁ : Fin M₁ → Fin N} {ι₂ : Fin M₂ → Fin N}
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
    (hu₁ : ∀ r, T₁.normals r = u (ι₁ r)) (hu₂ : ∀ r, T₂.normals r = u (ι₂ r))
    (hverts : T₁.vertices.image (fun I ↦ I.image ι₁) = T₂.vertices.image (fun I ↦ I.image ι₂))
    {h : Fin N → ℝ} (hh₁ : (h ∘ ι₁) ∈ T₁.cone) :
    (SatisfiesHodgeRiemann T₁) (h ∘ ι₁) ↔ (SatisfiesHodgeRiemann T₂) (h ∘ ι₂) := by
  classical
  have hrange_eq : Set.range ι₁ = Set.range ι₂ := by
    ext i; constructor
    · rintro ⟨r₁, rfl⟩
      obtain ⟨I₁, hI₁, hr₁⟩ := T₁.incident_facet r₁
      have hmem : I₁.image ι₁ ∈ T₂.vertices.image (fun I ↦ I.image ι₂) :=
        hverts ▸ Finset.mem_image_of_mem _ hI₁
      obtain ⟨I₂, _, hIeq⟩ := Finset.mem_image.mp hmem
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (hIeq.symm ▸ Finset.mem_image_of_mem ι₁ hr₁)
      exact ⟨r₂, hr₂⟩
    · rintro ⟨r₂, rfl⟩
      obtain ⟨I₂, hI₂, hr₂⟩ := T₂.incident_facet r₂
      have hmem : I₂.image ι₂ ∈ T₁.vertices.image (fun I ↦ I.image ι₁) :=
        hverts.symm ▸ Finset.mem_image_of_mem _ hI₂
      obtain ⟨I₁, _, hIeq⟩ := Finset.mem_image.mp hmem
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp (hIeq.symm ▸ Finset.mem_image_of_mem ι₂ hr₂)
      exact ⟨r₁, hr₁⟩
  have hmem2 : ∀ r₁ : Fin M₁, ∃ r₂ : Fin M₂, ι₂ r₂ = ι₁ r₁ := fun r₁ ↦ by
    have : ι₁ r₁ ∈ Set.range ι₂ := hrange_eq ▸ Set.mem_range_self r₁
    exact this
  let σf : Fin M₁ → Fin M₂ := fun r₁ ↦ (hmem2 r₁).choose
  have hισ : ∀ r₁, ι₂ (σf r₁) = ι₁ r₁ := fun r₁ ↦ (hmem2 r₁).choose_spec
  let σ : Fin M₁ ≃ Fin M₂ := Equiv.ofBijective σf
    ⟨fun a b hab ↦ hι₁ (by rw [← hισ a, ← hισ b, hab]),
     fun r₂ ↦ by
       have : ι₂ r₂ ∈ Set.range ι₁ := hrange_eq.symm ▸ Set.mem_range_self r₂
       obtain ⟨r₁, hr₁⟩ := this
       exact ⟨r₁, hι₂ ((hισ r₁).trans hr₁)⟩⟩
  refine satisfiesHodgeRiemann_of_equiv T₁ T₂ σ
    (fun r₁ ↦ by rw [hu₂, hu₁]; exact congrArg u (hισ r₁)) ?_
    (fun r₁ ↦ by exact congrArg h (hισ r₁)) hh₁ hn
  ext I₂; simp only [Finset.mem_image]
  constructor
  · intro hI₂
    have hmem : I₂.image ι₂ ∈ T₁.vertices.image (fun I : Finset (Fin M₁) ↦ I.image ι₁) :=
      hverts.symm ▸ Finset.mem_image_of_mem (fun I : Finset (Fin M₂) ↦ I.image ι₂) hI₂
    obtain ⟨I₁, hI₁, hIeq⟩ := Finset.mem_image.mp hmem
    refine ⟨I₁, hI₁, Finset.image_injective hι₂ ?_⟩
    rw [Finset.image_image, show ι₂ ∘ σ = ι₁ from funext hισ, hIeq]
  · rintro ⟨I₁, hI₁, rfl⟩
    have hmem : I₁.image ι₁ ∈ T₂.vertices.image (fun I : Finset (Fin M₂) ↦ I.image ι₂) :=
      hverts ▸ Finset.mem_image_of_mem (fun I : Finset (Fin M₁) ↦ I.image ι₁) hI₁
    obtain ⟨I₂, hI₂, hIeq⟩ := Finset.mem_image.mp hmem
    have heq : I₁.image σ = I₂ := Finset.image_injective hι₂ (by
      rw [Finset.image_image, show ι₂ ∘ σ = ι₁ from funext hισ, hIeq])
    rwa [heq]

/-! ### Section 4: Facet Cone Stability, Partial Derivatives, and Active-Wall Crossing -/

private lemma facet_vertex_lift {n M : ℕ} (T : SimplePolytopeType n M) (hn : 2 ≤ n)
    {h : Fin M → ℝ} (hh : h ∈ T.cone) (r : Fin M)
    {J : Finset (Fin (T.neighborCount r))} (hJ : J ∈ (T.facetType hn r).vertices) :
    insert r (J.image (T.neighborIdx r)) ∈ T.vertices ∧
      ∀ h' : Fin M → ℝ,
        T.facetEmbed hn r h' ((T.facetType hn r).vertexPoint J (T.facetHeightMap hn r h')) =
          T.vertexPoint (insert r (J.image (T.neighborIdx r))) h' := by
  classical
  let F := T.facetType hn r
  let hF := T.facetHeightMap hn r h
  have hhF : hF ∈ F.cone := T.facetHeightMap_mem_cone hn r hh
  let y := F.vertexPoint J hF
  let x := T.facetEmbed hn r h y
  have hxF : x ∈ facetSet T.normals h r := by
    rw [← T.facetEmbed_image_halfspacePolytope hn r hh]
    exact ⟨y, F.vertexPoint_mem_halfspacePolytope hhF hJ, rfl⟩
  let I₀ : Finset (Fin M) := insert r (J.image (T.neighborIdx r))
  have hr_not : r ∉ J.image (T.neighborIdx r) := fun hmem ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem; exact T.neighborIdx_ne r k hk
  have hI₀_card : I₀.card = n := by
    rw [Finset.card_insert_of_notMem hr_not,
      Finset.card_image_of_injective _ (T.neighborIdx_injective r),
      F.card_vertex J hJ]; omega
  have hx_eq : ∀ i ∈ I₀, ⟪x, T.normals i⟫ = h i := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with hir | hi'
    · rw [hir]; exact T.inner_facetEmbed_self hn r h y
    · obtain ⟨k, hkJ, rfl⟩ := Finset.mem_image.mp hi'
      have h0 := T.inner_facetEmbed_neighborIdx hn r h y k
      rw [F.inner_vertexPoint_eq hJ hF hkJ, sub_self, mul_zero] at h0; linarith
  have hI₀_vert : I₀ ∈ T.vertices := by
    have hx_hull : x ∈ convexHull ℝ ((T.vertices.image fun I ↦ T.vertexPoint I h :
        Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [Finset.coe_image, ← ((isInCone_iff T).mp ((mem_cone_iff T).mp hh)).2.1]; exact hxF.1
    rw [Finset.convexHull_eq] at hx_hull
    obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
    set Sv := T.vertices.image fun I ↦ T.vertexPoint I h
    obtain ⟨z₀, hz₀, hwz₀⟩ : ∃ z ∈ Sv, 0 < w z := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_eq_zero fun z hz ↦ le_antisymm (hno z hz) (hw0 z hz)]
    obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp hz₀
    have hsub : I₀ ⊆ I₁ := fun i hi ↦ by
      by_contra hiI₁
      have hsum_lt : ∑ z ∈ Sv, w z * ⟪z, T.normals i⟫ < ∑ z ∈ Sv, w z * h i :=
        Finset.sum_lt_sum (fun z hz ↦ by
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz
          exact mul_le_mul_of_nonneg_left (T.vertexPoint_mem_halfspacePolytope hh hI i) (hw0 _ hz))
          ⟨T.vertexPoint I₁ h, hz₀, mul_lt_mul_of_pos_left
            (((isInCone_iff T).mp ((mem_cone_iff T).mp hh)).1 I₁ hI₁ i hiI₁) hwz₀⟩
      have hL : ⟪x, T.normals i⟫ = ∑ z ∈ Sv, w z * ⟪z, T.normals i⟫ := by
        rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner]
        exact Finset.sum_congr rfl fun z _ ↦ real_inner_smul_left _ _ _
      rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt; linarith [hx_eq i hi]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [T.card_vertex I₁ hI₁, hI₀_card])) ▸ hI₁
  refine ⟨hI₀_vert, fun h' ↦ T.eq_vertexPoint_of_inner_eq hI₀_vert fun i hi ↦ ?_⟩
  rcases Finset.mem_insert.mp hi with hir | hi'
  · rw [hir]; exact T.inner_facetEmbed_self hn r h' _
  · obtain ⟨k, hkJ, rfl⟩ := Finset.mem_image.mp hi'
    have h0 := T.inner_facetEmbed_neighborIdx hn r h'
      (F.vertexPoint J (T.facetHeightMap hn r h')) k
    rw [F.inner_vertexPoint_eq hJ (T.facetHeightMap hn r h') hkJ, sub_self, mul_zero] at h0
    linarith

private lemma facetHeightMap_mem_cone_of_strictSlack_incident {n M : ℕ}
    (T : SimplePolytopeType n M) (hn : 2 ≤ n) (hne : T.cone.Nonempty) (r : Fin M)
    {h' : Fin M → ℝ}
    (hslack : ∀ I ∈ T.vertices, r ∈ I → ∀ j : Fin M, j ∉ I →
      ⟪T.vertexPoint I h', T.normals j⟫ < h' j) :
    T.facetHeightMap hn r h' ∈ (T.facetType hn r).cone := by
  obtain ⟨h₀, hh₀⟩ := hne
  let F := T.facetType hn r
  have hfan : F.IsCompleteNormalFan := F.normalFan_complete ⟨_, T.facetHeightMap_mem_cone hn r hh₀⟩
  refine F.isInCone_of_strictSlack hfan fun J hJ k hkJ ↦ ?_
  obtain ⟨hI₀_vert, hlift⟩ := facet_vertex_lift T hn hh₀ r hJ
  have hrI₀ : r ∈ insert r (J.image (T.neighborIdx r)) := Finset.mem_insert_self r _
  have hk_not : T.neighborIdx r k ∉ insert r (J.image (T.neighborIdx r)) := fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with heq | hmem'
    · exact T.neighborIdx_ne r k heq
    · obtain ⟨k', hk'J, heq⟩ := Finset.mem_image.mp hmem'
      exact hkJ (T.neighborIdx_injective r heq ▸ hk'J)
  have hlt := hslack _ hI₀_vert hrI₀ (T.neighborIdx r k) hk_not
  rw [← hlift h'] at hlt
  have h0 := T.inner_facetEmbed_neighborIdx hn r h' (F.vertexPoint J (T.facetHeightMap hn r h')) k
  have hpos := T.facetNormalScale_pos r k
  nlinarith

private lemma isometry_to_orth_equiv {n : ℕ} (hn : 2 ≤ n) {u₀ : EuclideanSpace ℝ (Fin n)}
    (hu₀ : ‖u₀‖ = 1) {c : ℝ} {f : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hf : Isometry f) (hinner : ∀ y, ⟪f y, u₀⟫ = c) :
    ∃ e : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ,
      ∀ y, f y = (e y : EuclideanSpace ℝ (Fin n)) + f 0 := by
  let g : EuclideanSpace ℝ (Fin (n - 1)) → (ℝ ∙ u₀)ᗮ := fun y ↦
    ⟨f y - f 0, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hinner y, hinner 0,
        sub_self]⟩
  have hg_dist : ∀ x y, ‖g x - g y‖ = ‖x - y‖ := fun x y ↦ by
    change ‖(f x - f 0) - (f y - f 0)‖ = ‖x - y‖
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
  have hg_norm : ∀ y, ‖g y‖ = ‖y‖ := fun y ↦ by simpa [g] using hg_dist y 0
  have hg_inner : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫ := fun x y ↦ by
    have h1 := norm_sub_sq_real (g x) (g y)
    have h2 := norm_sub_sq_real x y
    rw [hg_dist x y, hg_norm x, hg_norm y] at h1; linarith
  have hg_add : ∀ x y, g (x + y) = g x + g y := fun x y ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, hg_norm, hg_norm, hg_norm,
      hg_inner, hg_inner, hg_inner, norm_add_sq_real, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  have hg_smul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin (n - 1))), g (a • x) = a • g x := fun a x ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hg_norm, hg_norm,
      real_inner_smul_right, hg_inner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  let gL : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ :=
    { toFun := g, map_add' := hg_add, map_smul' := hg_smul, norm_map' := hg_norm }
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = Module.finrank ℝ (ℝ ∙ u₀)ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    rw [finrank_span_singleton hu₀_ne, finrank_euclideanSpace_fin] at h1
    rw [finrank_euclideanSpace_fin]; omega
  refine ⟨LinearIsometryEquiv.ofSurjective gL
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp gL.injective), fun y ↦ ?_⟩
  change f y = (f y - f 0) + f 0; abel

private lemma eval_aeval_eq {M N : ℕ} (h : Fin M → ℝ) (f : Fin N → MvPolynomial (Fin M) ℝ)
    (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval h (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval h (f k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p k ihp => simp [ihp]

private lemma pderiv_ambientVolumePoly_eq_of_same_facet {n Mm Mp N : ℕ} (hn : 3 ≤ n)
    (Tm : SimplePolytopeType n Mm) (Tp : SimplePolytopeType n Mp)
    (hnem : Tm.cone.Nonempty) (hnep : Tp.cone.Nonempty)
    {u : Fin N → EuclideanSpace ℝ (Fin n)} {ιm : Fin Mm → Fin N} {ιp : Fin Mp → Fin N}
    (hιm : Function.Injective ιm) (hιp : Function.Injective ιp)
    (hum : ∀ r, Tm.normals r = u (ιm r)) (hup : ∀ r, Tp.normals r = u (ιp r))
    {rm : Fin Mm} {rp : Fin Mp} (hj : ιm rm = ιp rp)
    (hnb : (Tm.neighborFinset rm).image ιm = (Tp.neighborFinset rp).image ιp)
    {h_star : Fin N → ℝ}
    (hcm : Tm.facetHeightMap (by omega) rm (h_star ∘ ιm) ∈ (Tm.facetType (by omega) rm).cone)
    (hcp : Tp.facetHeightMap (by omega) rp (h_star ∘ ιp) ∈ (Tp.facetType (by omega) rp).cone) :
    MvPolynomial.pderiv (ιm rm) ((ambientVolumePoly Tm) ιm) =
      MvPolynomial.pderiv (ιm rm) ((ambientVolumePoly Tp) ιp) := by
  have hn2 : 2 ≤ n := by omega
  let Fm := Tm.facetType hn2 rm
  let Fp := Tp.facetType hn2 rp
  let U : Set (Fin N → ℝ) :=
    {h | Tm.facetHeightMap hn2 rm (h ∘ ιm) ∈ Fm.cone ∧
      Tp.facetHeightMap hn2 rp (h ∘ ιp) ∈ Fp.cone}
  have hU_open : IsOpen U :=
    (Fm.isOpen_cone.preimage ((Tm.facetHeightMap hn2 rm).continuous_of_finiteDimensional.comp
      (continuous_pi fun r ↦ continuous_apply (ιm r)))).inter
    (Fp.isOpen_cone.preimage ((Tp.facetHeightMap hn2 rp).continuous_of_finiteDimensional.comp
      (continuous_pi fun r ↦ continuous_apply (ιp r))))
  refine mvPolynomial_eq_of_eval_eq_on_open hU_open ⟨h_star, hcm, hcp⟩ fun h ⟨hhm, hhp⟩ ↦ ?_
  have heval_m : MvPolynomial.eval h (MvPolynomial.pderiv (ιm rm) ((ambientVolumePoly Tm) ιm)) =
      volume.real (halfspacePolytope Fm.normals (Tm.facetHeightMap hn2 rm (h ∘ ιm))) := by
    rw [(pderiv_ambientVolumePoly_apply Tm) hιm rm, MvPolynomial.eval_rename,
      (pderiv_volumePoly Tm) hn2 hnem rm, eval_aeval_eq]
    have hcomp :
        (fun k ↦ MvPolynomial.eval (h ∘ ιm) (linearFormOfLM (Tm.facetHeightMap hn2 rm) k)) =
        Tm.facetHeightMap hn2 rm (h ∘ ιm) := funext fun k ↦ eval_linearFormOfLM _ k _
    rw [hcomp, (eval_volumePoly_eq_volume_real Fm) (by omega) hhm]
  have heval_p : MvPolynomial.eval h (MvPolynomial.pderiv (ιm rm) ((ambientVolumePoly Tp) ιp)) =
      volume.real (halfspacePolytope Fp.normals (Tp.facetHeightMap hn2 rp (h ∘ ιp))) := by
    rw [hj, (pderiv_ambientVolumePoly_apply Tp) hιp rp, MvPolynomial.eval_rename,
      (pderiv_volumePoly Tp) hn2 hnep rp, eval_aeval_eq]
    have hcomp :
        (fun k ↦ MvPolynomial.eval (h ∘ ιp) (linearFormOfLM (Tp.facetHeightMap hn2 rp) k)) =
        Tp.facetHeightMap hn2 rp (h ∘ ιp) := funext fun k ↦ eval_linearFormOfLM _ k _
    rw [hcomp, (eval_volumePoly_eq_volume_real Fp) (by omega) hhp]
  rw [heval_m, heval_p]
  let u₀ := u (ιm rm)
  have hu₀ : ‖u₀‖ = 1 := by dsimp only [u₀]; rw [← hum rm]; exact Tm.norm_normals rm
  obtain ⟨em, hem⟩ := isometry_to_orth_equiv hn2 hu₀ (Tm.isometry_facetEmbed hn2 rm (h ∘ ιm))
    (fun y ↦ by simpa [u₀, hum rm] using Tm.inner_facetEmbed_self hn2 rm (h ∘ ιm) y)
  obtain ⟨ep, hep⟩ := isometry_to_orth_equiv hn2 hu₀ (Tp.isometry_facetEmbed hn2 rp (h ∘ ιp))
    (fun y ↦ by simpa [u₀, hup rp, hj] using Tp.inner_facetEmbed_self hn2 rp (h ∘ ιp) y)
  let L : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) := em.trans ep.symm
  let b : EuclideanSpace ℝ (Fin (n - 1)) := ep.symm
    ⟨Tm.facetEmbed hn2 rm (h ∘ ιm) 0 - Tp.facetEmbed hn2 rp (h ∘ ιp) 0, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left]
      have h1 : ⟪Tm.facetEmbed hn2 rm (h ∘ ιm) 0, u₀⟫ = h (ιm rm) := by
        simpa [u₀, hum rm] using Tm.inner_facetEmbed_self hn2 rm (h ∘ ιm) 0
      have h2 : ⟪Tp.facetEmbed hn2 rp (h ∘ ιp) 0, u₀⟫ = h (ιm rm) := by
        simpa [u₀, hup rp, hj] using Tp.inner_facetEmbed_self hn2 rp (h ∘ ιp) 0
      linarith⟩
  let ψ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun y ↦ L y + b
  have hψ_emb : ∀ y, Tp.facetEmbed hn2 rp (h ∘ ιp) (ψ y) = Tm.facetEmbed hn2 rm (h ∘ ιm) y :=
    fun y ↦ by
      rw [hep (ψ y), hem y]
      have h1 : (ep (ψ y) : EuclideanSpace ℝ (Fin n)) = (em y : EuclideanSpace ℝ (Fin n)) +
          (Tm.facetEmbed hn2 rm (h ∘ ιm) 0 - Tp.facetEmbed hn2 rp (h ∘ ιp) 0) := by
        simp [ψ, L, b, map_add]
      rw [h1]; abel
  have hside_iff : ∀ {M : ℕ} (T : SimplePolytopeType n M) (ι : Fin M → Fin N)
      (hu : ∀ r, T.normals r = u (ι r)) (r : Fin M) (y : EuclideanSpace ℝ (Fin (n - 1))),
      y ∈ halfspacePolytope (T.facetType hn2 r).normals (T.facetHeightMap hn2 r (h ∘ ι)) ↔
        ∀ i ∈ (T.neighborFinset r).image ι, ⟪T.facetEmbed hn2 r (h ∘ ι) y, u i⟫ ≤ h i := by
    intro M T ι hu r y
    constructor
    · intro hy i hi
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hi
      let k := (T.neighborEquiv r).symm ⟨r', hr'⟩
      have h0 := T.inner_facetEmbed_neighborIdx hn2 r (h ∘ ι) y k
      rw [T.neighborIdx_symm_apply r ⟨r', hr'⟩, hu r', Function.comp_apply] at h0
      have := T.facetNormalScale_pos r k; have : ⟪y, (T.facetType hn2 r).normals k⟫ ≤ _ := hy k
      nlinarith
    · intro hall k
      have h0 := T.inner_facetEmbed_neighborIdx hn2 r (h ∘ ι) y k
      rw [hu, Function.comp_apply] at h0
      have := T.facetNormalScale_pos r k
      have := hall _ (Finset.mem_image_of_mem ι (T.neighborIdx_mem r k)); nlinarith
  have hpre : ψ ⁻¹' halfspacePolytope Fp.normals (Tp.facetHeightMap hn2 rp (h ∘ ιp)) =
      halfspacePolytope Fm.normals (Tm.facetHeightMap hn2 rm (h ∘ ιm)) := by
    ext y; change ψ y ∈ halfspacePolytope _ _ ↔ _
    rw [hside_iff Tp ιp hup rp (ψ y), hside_iff Tm ιm hum rm y, hnb]; simp_rw [hψ_emb]
  have hmp : MeasurePreserving ψ volume volume :=
    (measurePreserving_add_right volume b).comp L.measurePreserving
  rw [Measure.real_def, Measure.real_def, ← hpre,
    hmp.measure_preimage (isClosed_halfspacePolytope _ _).measurableSet.nullMeasurableSet]

private lemma prod_X_annihilates_of_no_vertex_contains {n M N : ℕ} (hn : 2 ≤ n)
    (T : SimplePolytopeType n M) (hne : T.cone.Nonempty)
    {ι : Fin M → Fin N} (hι : Function.Injective ι) {A : Finset (Fin N)}
    (hno : ¬ ∃ I ∈ T.vertices, A ⊆ I.image ι) :
    polyDiffOp (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ))
      ((ambientVolumePoly T) ι) = 0 := by
  classical
  by_cases hsub : ∀ i ∈ A, i ∈ Set.range ι
  · let A' : Finset (Fin M) := Finset.univ.filter fun r ↦ ι r ∈ A
    have hA'_img : A'.image ι = A := by
      ext i; simp only [Finset.mem_image, A', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr, hri⟩ ↦ hri ▸ hr, fun hi ↦ by
        obtain ⟨r, rfl⟩ := hsub i hi; exact ⟨r, hi, rfl⟩⟩
    have hno' : ¬ ∃ I ∈ T.vertices, A' ⊆ I := fun ⟨I, hI, hsub'⟩ ↦
      hno ⟨I, hI, hA'_img ▸ Finset.image_subset_image hsub'⟩
    have hann := (mem_polytopeAnnIdeal_iff T).mp
      ((prod_X_mem_polytopeAnnIdeal_of_not_face T) (by omega) hne hno')
    have hren : MvPolynomial.rename ι (∏ r ∈ A', (MvPolynomial.X r : MvPolynomial (Fin M) ℝ)) =
        ∏ i ∈ A, MvPolynomial.X i := by
      rw [map_prod, ← hA'_img, Finset.prod_image (fun a _ b _ h ↦ hι h)]
      exact Finset.prod_congr rfl fun r _ ↦ MvPolynomial.rename_X ι r
    rw [← hren, (ambientVolumePoly_def T)]
    have hcomm : ∀ P Q : MvPolynomial (Fin M) ℝ,
        polyDiffOp (MvPolynomial.rename ι P) (MvPolynomial.rename ι Q) =
          MvPolynomial.rename ι (polyDiffOp P Q) := by
      intro P; induction P using MvPolynomial.induction_on with
      | C a => intro Q; simp
      | add p q ihp ihq => intro Q; simp [map_add, ihp, ihq]
      | mul_X p r ihp =>
        intro Q
        rw [map_mul, MvPolynomial.rename_X, polyDiffOp_mul, polyDiffOp_mul,
          mul_apply_eq_comp, mul_apply_eq_comp, polyDiffOp_X, polyDiffOp_X]
        change polyDiffOp (MvPolynomial.rename ι p)
            (MvPolynomial.pderiv (ι r) (MvPolynomial.rename ι Q)) =
          MvPolynomial.rename ι (polyDiffOp p (MvPolynomial.pderiv r Q))
        have hp : MvPolynomial.pderiv (ι r) (MvPolynomial.rename ι Q) =
            MvPolynomial.rename ι (MvPolynomial.pderiv r Q) := by
          induction Q using MvPolynomial.induction_on with
          | C a => simp
          | add a b iha ihb => simp [iha, ihb]
          | mul_X a s iha =>
            rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, Derivation.leibniz]
            simp only [smul_eq_mul, map_add, map_mul, iha, MvPolynomial.rename_X,
              MvPolynomial.pderiv_X]
            by_cases hsr : s = r
            · subst hsr; simp
            · simp [hsr, hι.ne hsr]
        rw [hp, ihp]
    rw [hcomm, hann, map_zero]
  · push Not at hsub
    obtain ⟨i₀, hi₀A, hi₀_not⟩ := hsub
    rw [← Finset.mul_prod_erase A (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) hi₀A,
      mul_comm, polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X]
    change polyDiffOp _ (MvPolynomial.pderiv i₀ ((ambientVolumePoly T) ι)) = 0
    rw [(pderiv_ambientVolumePoly_of_notMem_range T) ι hi₀_not, map_zero]

/-- **Active Simple-Wall Crossing Theorem**: across a simple active wall defined by an
`(n + 1)`-circuit `C = C_+ ⊔ C_-` (`n ≥ 3`, `h_star > 0`), assuming Hodge--Riemann for all
`(n - 1)`-dimensional simple polytopes, `SatisfiesHodgeRiemann` holds on `Tm` at `hm ∘ ιm` if and
only if it holds on `Tp` at `hp_vec ∘ ιp`. -/
theorem satisfiesHodgeRiemann_iff_across_active_wall {n Mm Mp N : ℕ} (hn : 3 ≤ n)
    (Tm : SimplePolytopeType n Mm) (Tp : SimplePolytopeType n Mp)
    {u : Fin N → EuclideanSpace ℝ (Fin n)} (hgp : GenPosNormals u)
    {ιm : Fin Mm → Fin N} {ιp : Fin Mp → Fin N}
    (hιm : Function.Injective ιm) (hιp : Function.Injective ιp)
    (hum : ∀ r, Tm.normals r = u (ιm r)) (hup : ∀ r, Tp.normals r = u (ιp r))
    {C : Finset (Fin N)} (hCcard : C.card = n + 1) {α : Fin N → ℝ}
    (hα_ne : ∀ i ∈ C, α i ≠ 0) (hα_out : ∀ j ∉ C, α j = 0) (hα_dep : ∑ i ∈ C, α i • u i = 0)
    {hm h_star hp_vec : Fin N → ℝ} (hh_star_pos : ∀ i, 0 < h_star i)
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : ∀ i ∈ C, ⟪x_star, u i⟫ = h_star i) (hx_out : ∀ j ∉ C, ⟪x_star, u j⟫ < h_star j)
    (hα_m : 0 < circuitLM α hm) (hα_w : circuitLM α h_star = 0) (hα_p : circuitLM α hp_vec < 0)
    {Vext : Finset (Finset (Fin N))} (hVext_sub : Vext ⊆ feasibleVerts u h_star)
    (hvm : Tm.vertices.image (fun I ↦ I.image ιm) =
      Vext ∪ (C.filter fun i ↦ 0 < α i).image (fun k ↦ C.erase k))
    (hvp : Tp.vertices.image (fun I ↦ I.image ιp) =
      Vext ∪ (C.filter fun i ↦ α i < 0).image (fun k ↦ C.erase k))
    (hvm_feas : Tm.vertices.image (fun I ↦ I.image ιm) = feasibleVerts u hm)
    (hvp_feas : Tp.vertices.image (fun I ↦ I.image ιp) = feasibleVerts u hp_vec)
    (hcm : (hm ∘ ιm) ∈ Tm.cone) (hcp : (hp_vec ∘ ιp) ∈ Tp.cone)
    (hsegm : ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 - s) • hm + s • h_star) ∘ ιm ∈ Tm.cone)
    (hsegp : ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 - s) • hp_vec + s • h_star) ∘ ιp ∈ Tp.cone)
    (hIH : ∀ (M : ℕ) (S : SimplePolytopeType (n - 1) M) {g : Fin M → ℝ},
      g ∈ S.cone → (SatisfiesHodgeRiemann S) g) :
    (SatisfiesHodgeRiemann Tm) (hm ∘ ιm) ↔ (SatisfiesHodgeRiemann Tp) (hp_vec ∘ ιp) := by
  classical
  have hn2 : 2 ≤ n := by omega
  let Cplus : Finset (Fin N) := C.filter fun i ↦ 0 < α i
  let Cminus : Finset (Fin N) := C.filter fun i ↦ α i < 0
  have hdisj_pm : Disjoint Cplus Cminus :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion_pm : Cplus ∪ Cminus = C := by
    ext i; simp only [Cplus, Cminus, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
      (lt_or_gt_of_ne (hα_ne i hi)).elim (fun h ↦ Or.inr ⟨hi, h⟩) (fun h ↦ Or.inl ⟨hi, h⟩)⟩
  have hsum_pq : Cplus.card + Cminus.card = n + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_pm, hunion_pm, hCcard]
  have hp_pos : 1 ≤ Cplus.card := by
    by_contra h0; push Not at h0; have hemp : Cplus = ∅ := Finset.card_eq_zero.mp (by omega)
    have hlt : ∑ i ∈ C, α i * h_star i < 0 := Finset.sum_neg (fun i hi ↦ mul_neg_of_neg_of_pos
      (lt_of_le_of_ne (not_lt.mp fun hp ↦ Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr
        ⟨hi, hp⟩)) (hα_ne i hi)) (hh_star_pos i)) (Finset.card_pos.mp (by omega))
    rw [← circuitLM_eq_sum_on_support hα_out] at hlt; linarith
  have hq_pos : 1 ≤ Cminus.card := by
    by_contra h0; push Not at h0; have hemp : Cminus = ∅ := Finset.card_eq_zero.mp (by omega)
    have hgt : 0 < ∑ i ∈ C, α i * h_star i := Finset.sum_pos (fun i hi ↦ mul_pos
      (lt_of_le_of_ne (not_lt.mp fun hn' ↦ Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr
        ⟨hi, hn'⟩)) (hα_ne i hi).symm) (hh_star_pos i)) (Finset.card_pos.mp (by omega))
    rw [← circuitLM_eq_sum_on_support hα_out] at hgt; linarith
  have hno_Cplus_m : ¬ ∃ I ∈ Tm.vertices, Cplus ⊆ I.image ιm := fun ⟨I, hI, hsub⟩ ↦ by
    obtain ⟨_, x, hxP, hxI, _⟩ := mem_feasibleVerts_iff.mp (hvm_feas ▸ Finset.mem_image_of_mem _ hI)
    have h0 : ∑ i ∈ Cplus, ⟪x, α i • u i⟫ + ∑ i ∈ Cminus, ⟪x, α i • u i⟫ = 0 := by
      rw [← Finset.sum_union hdisj_pm, hunion_pm, ← inner_sum, hα_dep, inner_zero_right]
    have h1 : ∑ i ∈ Cplus, ⟪x, α i • u i⟫ = ∑ i ∈ Cplus, α i * hm i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [real_inner_smul_right, hxI i (hsub hi)]
    have h2 : ∑ i ∈ Cminus, α i * hm i ≤ ∑ i ∈ Cminus, ⟪x, α i • u i⟫ :=
      Finset.sum_le_sum fun i hi ↦ by
      rw [real_inner_smul_right]; exact mul_le_mul_of_nonpos_left (hxP i)
        (Finset.mem_filter.mp hi).2.le
    rw [circuitLM_eq_sum_on_support hα_out, ← hunion_pm,
      Finset.sum_union hdisj_pm] at hα_m; linarith
  have hno_Cminus_p : ¬ ∃ J ∈ Tp.vertices, Cminus ⊆ J.image ιp := fun ⟨J, hJ, hsub⟩ ↦ by
    obtain ⟨_, x, hxP, hxJ, _⟩ := mem_feasibleVerts_iff.mp (hvp_feas ▸ Finset.mem_image_of_mem _ hJ)
    have h0 : ∑ i ∈ Cplus, ⟪x, α i • u i⟫ + ∑ i ∈ Cminus, ⟪x, α i • u i⟫ = 0 := by
      rw [← Finset.sum_union hdisj_pm, hunion_pm, ← inner_sum, hα_dep, inner_zero_right]
    have h1 : ∑ i ∈ Cminus, ⟪x, α i • u i⟫ = ∑ i ∈ Cminus, α i * hp_vec i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [real_inner_smul_right, hxJ i (hsub hi)]
    have h2 : ∑ i ∈ Cplus, ⟪x, α i • u i⟫ ≤ ∑ i ∈ Cplus, α i * hp_vec i :=
      Finset.sum_le_sum fun i hi ↦ by
      rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hxP i)
        (Finset.mem_filter.mp hi).2.le
    rw [circuitLM_eq_sum_on_support hα_out, ← hunion_pm,
      Finset.sum_union hdisj_pm] at hα_p; linarith
  have hmem_Vext : ∀ {M : ℕ} {T : SimplePolytopeType n M} {ι : Fin M → Fin N}
      {Cside : Finset (Fin N)},
      T.vertices.image (fun I ↦ I.image ι) = Vext ∪ Cside.image (fun k ↦ C.erase k) →
      ∀ {I : Finset (Fin M)}, I ∈ T.vertices → ∀ {r : Fin M}, r ∈ I → ι r ∉ C →
      I.image ι ∈ Vext := by
    intro M T ι Cside hv I hI r hrI hrC
    exact (Finset.mem_union.mp (hv ▸ Finset.mem_image_of_mem _ hI)).resolve_right fun hmem ↦ by
      obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hmem
      exact hrC (Finset.mem_of_mem_erase (heq.symm ▸ Finset.mem_image_of_mem ι hrI))
  have hfac_cone : ∀ {M : ℕ} (T : SimplePolytopeType n M) (ι : Fin M → Fin N)
      (hι : Function.Injective ι) (hu : ∀ r, T.normals r = u (ι r))
      (hne : T.cone.Nonempty) (Cside : Finset (Fin N))
      (hv : T.vertices.image (fun I ↦ I.image ι) = Vext ∪ Cside.image (fun k ↦ C.erase k))
      (r : Fin M), ι r ∉ C →
      T.facetHeightMap hn2 r (h_star ∘ ι) ∈ (T.facetType hn2 r).cone :=
    fun T ι hι hu hne Cside hv r hrC ↦
      facetHeightMap_mem_cone_of_strictSlack_incident T hn2 hne r fun I hI hrI r' hr' ↦ by
        obtain ⟨_, x, _, hxI, hx_out'⟩ :=
          mem_feasibleVerts_iff.mp (hVext_sub (hmem_Vext hv hI hrI hrC))
        have hx_eq : x = T.vertexPoint I (h_star ∘ ι) :=
          T.eq_vertexPoint_of_inner_eq hI fun r'' hr'' ↦ by
            rw [hu r'']; exact hxI (ι r'') (Finset.mem_image_of_mem ι hr'')
        rw [← hx_eq, hu r']
        exact hx_out' (ι r') fun hmem ↦ by
          obtain ⟨r'', hr'', heq⟩ := Finset.mem_image.mp hmem; exact hr' (hι heq ▸ hr'')
  have hfac_m_cone := hfac_cone Tm ιm hιm hum ⟨_, hcm⟩ Cplus hvm
  have hfac_p_cone := hfac_cone Tp ιp hιp hup ⟨_, hcp⟩ Cminus hvp
  have hpd_out : ∀ j ∉ C, MvPolynomial.pderiv j ((ambientVolumePoly Tm) ιm) =
      MvPolynomial.pderiv j ((ambientVolumePoly Tp) ιp) := fun j hjC ↦ by
    have hrange_j : j ∈ Set.range ιm ↔ j ∈ Set.range ιp := by
      have h1 : ∀ {M : ℕ} (T : SimplePolytopeType n M) (ι : Fin M → Fin N) (Cside : Finset (Fin N)),
          T.vertices.image (fun I ↦ I.image ι) = Vext ∪ Cside.image (fun k ↦ C.erase k) →
          (j ∈ Set.range ι ↔ ∃ I ∈ Vext, j ∈ I) := fun T ι Cside hv ↦
        ⟨fun ⟨r, hr⟩ ↦ by
          obtain ⟨I, hI, hrI⟩ := T.incident_facet r
          exact ⟨I.image ι, hmem_Vext hv hI hrI (hr.symm ▸ hjC),
            hr ▸ Finset.mem_image_of_mem ι hrI⟩,
         fun ⟨I, hI, hjI⟩ ↦ by
          obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp (hv.symm ▸ Finset.mem_union_left _ hI)
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hjI; exact ⟨r, rfl⟩⟩
      exact (h1 Tm ιm Cplus hvm).trans (h1 Tp ιp Cminus hvp).symm
    by_cases hjm : j ∈ Set.range ιm
    · obtain ⟨rm, rfl⟩ := hjm
      obtain ⟨rp, hrp⟩ := hrange_j.mp ⟨rm, rfl⟩
      have hnb_sub : ∀ {M₁ M₂ : ℕ} (T₁ : SimplePolytopeType n M₁) (T₂ : SimplePolytopeType n M₂)
          (ι₁ : Fin M₁ → Fin N) (ι₂ : Fin M₂ → Fin N)
          (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
          (C₁ C₂ : Finset (Fin N))
          (hv₁ : T₁.vertices.image (fun I ↦ I.image ι₁) = Vext ∪ C₁.image (fun k ↦ C.erase k))
          (hv₂ : T₂.vertices.image (fun I ↦ I.image ι₂) = Vext ∪ C₂.image (fun k ↦ C.erase k))
          (r₁ : Fin M₁) (r₂ : Fin M₂) (heq : ι₂ r₂ = ι₁ r₁) (hC1 : ι₁ r₁ ∉ C),
          (T₁.neighborFinset r₁).image ι₁ ⊆ (T₂.neighborFinset r₂).image ι₂ :=
        fun T₁ T₂ ι₁ ι₂ hι₁ hι₂ _ _ hv₁ hv₂ r₁ r₂ heq hC1 i hi ↦ by
          obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨_, hne, I, hI, hr1I, hr'I⟩ := Finset.mem_filter.mp hr'
          obtain ⟨J, hJ, hJeq⟩ := Finset.mem_image.mp
            (hv₂.symm ▸ Finset.mem_union_left _ (hmem_Vext hv₁ hI hr1I hC1))
          have hr2J : r₂ ∈ J := by
            obtain ⟨r'', hr'', heq'⟩ := Finset.mem_image.mp
              (heq.symm ▸ hJeq.symm ▸ Finset.mem_image_of_mem ι₁ hr1I)
            exact hι₂ heq' ▸ hr''
          obtain ⟨r₂', hr₂'J, hr₂'eq⟩ := Finset.mem_image.mp
            (hJeq.symm ▸ Finset.mem_image_of_mem ι₁ hr'I)
          exact Finset.mem_image.mpr ⟨r₂', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ hne (hι₁ (hr₂'eq.symm.trans (h ▸ heq))), J, hJ, hr2J, hr₂'J⟩, hr₂'eq⟩
      have hnb : (Tm.neighborFinset rm).image ιm = (Tp.neighborFinset rp).image ιp :=
        Finset.Subset.antisymm
          (hnb_sub Tm Tp ιm ιp hιm hιp Cplus Cminus hvm hvp rm rp hrp hjC)
          (hnb_sub Tp Tm ιp ιm hιp hιm Cminus Cplus hvp hvm rp rm hrp.symm (hrp ▸ hjC))
      exact pderiv_ambientVolumePoly_eq_of_same_facet hn Tm Tp ⟨_, hcm⟩ ⟨_, hcp⟩
        hιm hιp hum hup hrp.symm hnb (hfac_m_cone rm hjC) (hfac_p_cone rp (hrp ▸ hjC))
    · rw [(pderiv_ambientVolumePoly_of_notMem_range Tm) ιm hjm,
        (pderiv_ambientVolumePoly_of_notMem_range Tp) ιp (fun h ↦ hjm (hrange_j.mpr h))]
  obtain ⟨k₀, hk₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < Cplus.card)
  obtain ⟨hk₀C, hk₀_pos⟩ := Finset.mem_filter.mp hk₀_mem
  obtain ⟨I₀, hI₀, hI₀_img⟩ := Finset.mem_image.mp
    (hvm.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk₀_mem))
  have hnot_plus : ¬ ∃ J ∈ Tp.vertices, C.erase k₀ ⊆ J.image ιp := fun ⟨J, hJ, hsub⟩ ↦
    hno_Cminus_p ⟨J, hJ, fun i hi ↦ hsub (Finset.mem_erase.mpr
      ⟨fun heq ↦ lt_asymm hk₀_pos (heq ▸ (Finset.mem_filter.mp hi).2),
        (Finset.mem_filter.mp hi).1⟩)⟩
  obtain ⟨c_S, hc_sign, hVdiff⟩ := ambientVolumePoly_sub_eq_C_mul_pow_of_wall Tm Tp hn2
    ⟨_, hcm⟩ ⟨_, hcp⟩ hιm hιp hum hup hCcard (fun I _ hIc ↦ hgp I hIc) hα_dep hα_ne hα_out
    hpd_out hk₀C hk₀_pos hI₀ hI₀_img hnot_plus
  let Pm : MvPolynomial (Fin N) ℝ := ∏ i ∈ Cplus, MvPolynomial.X i
  let Pp : MvPolynomial (Fin N) ℝ := ∏ i ∈ Cminus, MvPolynomial.X i
  have hprod_hom : ∀ A : Finset (Fin N),
      (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)).IsHomogeneous A.card := fun A ↦ by
    simpa using MvPolynomial.IsHomogeneous.prod A
      (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) (fun _ ↦ 1)
      (fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i)
  have hPm_hom : Pm.IsHomogeneous Cplus.card := hprod_hom Cplus
  have hPp_hom : Pp.IsHomogeneous Cminus.card := hprod_hom Cminus
  have hPm_eval : MvPolynomial.eval α Pm ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      rw [MvPolynomial.eval_X]; exact (Finset.mem_filter.mp hi).2.ne'
  have hPp_eval : MvPolynomial.eval α Pp ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      rw [MvPolynomial.eval_X]; exact (Finset.mem_filter.mp hi).2.ne
  have hPm_ann := prod_X_annihilates_of_no_vertex_contains hn2 Tm ⟨_, hcm⟩ hιm hno_Cplus_m
  have hPp_ann := prod_X_annihilates_of_no_vertex_contains hn2 Tp ⟨_, hcp⟩ hιp hno_Cminus_p
  have hHL : ∀ (M : ℕ) (T' : SimplePolytopeType n M) {h : Fin M → ℝ},
      h ∈ T'.cone → (SatisfiesHardLefschetz T') h := fun M T' h hh ↦
    (satisfiesHardLefschetz_of_facets_hodgeRiemann T') hn2 hh fun r ↦
      hIH _ (T'.facetType hn2 r) (T'.facetHeightMap_mem_cone hn2 r hh)
  exact satisfiesHodgeRiemann_iff_of_volumePoly_sub_pow Tm Tp hιm hιp hp_pos hq_pos hsum_pq
    hc_sign hVdiff hPm_hom hPm_ann hPm_eval hPp_hom hPp_ann hPp_eval hsegm hsegp
    (by rwa [← circuitLM_eq_eval_supportLinearFormN])
    (by rwa [← circuitLM_eq_eval_supportLinearFormN])
    (by rwa [← circuitLM_eq_eval_supportLinearFormN])
    (fun h hh ↦ hHL _ Tm hh) (fun h hh ↦ hHL _ Tp hh)
    (fun hpq k hk ↦ ker_lefschetzBilinForm_wall_eq_bot Tm hn2 ⟨_, hcm⟩ hιm hum hCcard
      (fun I _ hIc ↦ hgp I hIc) hα_dep hα_ne hα_out hpq hsum_pq hPm_hom hPm_ann hPm_eval
      hx_star hx_out (fun r hr ↦ hIH _ (Tm.facetType hn2 r) (hfac_m_cone r hr)) k hk)
    (fun hqp k hk ↦ ker_lefschetzBilinForm_wall_eq_bot Tp hn2 ⟨_, hcp⟩ hιp hup hCcard
      (fun I _ hIc ↦ hgp I hIc) hα_dep hα_ne hα_out hqp (by omega) hPp_hom hPp_ann hPp_eval
      hx_star hx_out (fun r hr ↦ hIH _ (Tp.facetType hn2 r) (hfac_p_cone r hr)) k hk)

/-! ### Section 5: Non-Degenerate Witness -/

/-- Concrete non-degenerate witness: in `ℝ²`, `(1, 1, 1)` is off all walls for
`e_0, e_1, -(e_0 + e_1)`. -/
theorem offAllWalls_witness_two :
    ∃ (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (h : Fin 3 → ℝ),
      (∀ i, 0 < h i) ∧ OffAllWalls u h := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => EuclideanSpace.single 0 1
    | 1 => EuclideanSpace.single 1 1
    | 2 => -(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  refine ⟨u, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun C hC ⟨x, hx⟩ ↦ ?_⟩
  have hCu : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hC)
  have h0 : ⟪x, u 0⟫ = 1 := hx 0 (hCu ▸ Finset.mem_univ 0)
  have h1 : ⟪x, u 1⟫ = 1 := hx 1 (hCu ▸ Finset.mem_univ 1)
  have h2 : ⟪x, u 2⟫ = 1 := hx 2 (hCu ▸ Finset.mem_univ 2)
  have : ⟪x, u 0⟫ + ⟪x, u 1⟫ + ⟪x, u 2⟫ = 0 := by
    rw [← inner_add_right, ← inner_add_right, show u 0 + u 1 + u 2 =
      0 by simp [u], inner_zero_right]
  linarith

end SimplePolytopeType

end PaperLib.Convex
