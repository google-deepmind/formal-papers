module

public import PaperLib.AlgebraicGeometry.Real.FilteredConeDuality

import Mathlib.Analysis.Convex.PathConnected

/-!
# Planar Lattice Polygons, Minkowski Sums, and Bivariate Laurent Sections

This module develops planar lattice-point geometry in `ℝ × ℝ`, the reduced connected-component
invariant and toric difference cohomology sum of pairs of planar subsets, bivariate Laurent
polynomial section spaces `AddMonoidAlgebra ℝ (ℤ × ℤ)` supported on planar regions together with
their bridge to `PaperLib.AlgebraicGeometry.Real.FilteredConeDuality`, and exact convexity,
boundedness, Minkowski-sum, and lattice-point counts for standard planar lattice polygon families.

## Main declarations

* `Convex.intPairToReal`, `Convex.latticePoints`, `Convex.interiorLatticePoints`,
  `Convex.latticeCard`, `Convex.interiorLatticeCard`: planar lattice points, interior lattice
  points, finiteness on bounded sets (`Convex.finite_latticePoints_of_isBounded`,
  `Convex.finite_interiorLatticePoints_of_isBounded`), and Minkowski sum/dilation inclusions
  (`Convex.add_mem_latticePoints_add`, `Convex.zsmul_mem_latticePoints_smul`).
* `Convex.reducedCompCount`, `Convex.card_connectedComponents_eq_two_of_union`,
  `Convex.reducedCompCount_eq_one_of_union`, `Convex.diffReducedCompSum`,
  `Convex.hasFiniteSupport_reducedCompCount_translate_sdiff`,
  `Convex.diffReducedCompSum_eq_zero_iff`: reduced connected-component count, exact two-component
  separation criterion, and finite-support toric difference sum.
* `Convex.laurentSectionSubmodule`, `Convex.laurentSectionSubmodule_mul_le`,
  `Convex.laurentSectionBasis`, `Convex.finiteDimensional_laurentSectionSubmodule`,
  `Convex.finrank_laurentSectionSubmodule`, `Convex.torusEval`,
  `Convex.eq_zero_of_forall_torusEval_eq_zero`, `Convex.gradedMonoid_laurentSectionSubmodule`,
  `Convex.laurentTorusEval`, `Convex.instIsMulEvalFamilyLaurentTorusEval`,
  `Convex.isTotallyRealSection_laurentTorusEval`: bivariate Laurent section spaces, torus
  evaluation, identity theorem, and `FilteredConeDuality` bridge.
* `Convex.stdSimplex2`, `Convex.latticeRect`, `Convex.lawrencePrism2` and their convexity,
  boundedness, Minkowski-sum, lattice-point, and interior-lattice-point formulas, plus concrete
  witnesses for `reducedCompCount` and `diffReducedCompSum`.
-/

@[expose] public section

open scoped Pointwise

namespace Convex

/-! ### Section 1: Planar lattice points, interior lattice points, and Minkowski arithmetic -/

section LatticePoints

/-- The canonical additive embedding `ℤ × ℤ →+ ℝ × ℝ` sending `(a, b)` to `((a : ℝ), (b : ℝ))`. -/
def intPairToReal : ℤ × ℤ →+ ℝ × ℝ where
  toFun u := ((u.1 : ℝ), (u.2 : ℝ))
  map_zero' := by simp
  map_add' u v := by simp

theorem intPairToReal_def (u : ℤ × ℤ) : intPairToReal u = ((u.1 : ℝ), (u.2 : ℝ)) := rfl

@[simp, grind =]
theorem intPairToReal_apply (a b : ℤ) : intPairToReal (a, b) = ((a : ℝ), (b : ℝ)) := rfl

/-- The canonical lattice embedding `intPairToReal : ℤ × ℤ →+ ℝ × ℝ` is injective. -/
theorem intPairToReal_injective : Function.Injective intPairToReal := by
  intro u v huv
  have h1 : (u.1 : ℝ) = (v.1 : ℝ) := congrArg Prod.fst huv
  have h2 : (u.2 : ℝ) = (v.2 : ℝ) := congrArg Prod.snd huv
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- The set of integer lattice points `ℤ × ℤ` lying in a planar subset `P ⊆ ℝ × ℝ`. -/
def latticePoints (P : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  intPairToReal ⁻¹' P

theorem latticePoints_def (P : Set (ℝ × ℝ)) : latticePoints P = intPairToReal ⁻¹' P := rfl

@[simp, grind =]
theorem mem_latticePoints_iff {P : Set (ℝ × ℝ)} {u : ℤ × ℤ} :
    u ∈ latticePoints P ↔ intPairToReal u ∈ P := Iff.rfl

/-- Inclusion monotonicity of planar lattice point sets. -/
theorem latticePoints_mono {P Q : Set (ℝ × ℝ)} (hPQ : P ⊆ Q) :
    latticePoints P ⊆ latticePoints Q :=
  fun _ hu ↦ hPQ hu

/-- The set of integer lattice points `ℤ × ℤ` lying in the topological interior of `P ⊆ ℝ × ℝ`. -/
def interiorLatticePoints (P : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  intPairToReal ⁻¹' interior P

theorem interiorLatticePoints_def (P : Set (ℝ × ℝ)) :
    interiorLatticePoints P = intPairToReal ⁻¹' interior P := rfl

@[simp, grind =]
theorem mem_interiorLatticePoints_iff {P : Set (ℝ × ℝ)} {u : ℤ × ℤ} :
    u ∈ interiorLatticePoints P ↔ intPairToReal u ∈ interior P := Iff.rfl

/-- Inclusion monotonicity of interior lattice point sets. -/
theorem interiorLatticePoints_mono {P Q : Set (ℝ × ℝ)} (hPQ : P ⊆ Q) :
    interiorLatticePoints P ⊆ interiorLatticePoints Q :=
  fun _ hu ↦ interior_mono hPQ hu

/-- Every interior lattice point of `P` is a lattice point of `P`. -/
theorem interiorLatticePoints_subset_latticePoints (P : Set (ℝ × ℝ)) :
    interiorLatticePoints P ⊆ latticePoints P :=
  fun _ hu ↦ interior_subset (s := P) hu

/-- Every bounded subset of `ℝ × ℝ` contains only finitely many integer lattice points. -/
theorem finite_latticePoints_of_isBounded {P : Set (ℝ × ℝ)} (hP : Bornology.IsBounded P) :
    (latticePoints P).Finite := by
  obtain ⟨C, hC⟩ := hP.subset_closedBall (0 : ℝ × ℝ)
  let M : ℤ := ⌈max C 0⌉
  have hsub : latticePoints P ⊆ Set.Icc (-M) M ×ˢ Set.Icc (-M) M := by
    intro u hu
    have hball : dist (intPairToReal u) (0 : ℝ × ℝ) ≤ C := hC hu
    have h1 : |(u.1 : ℝ)| ≤ C := by
      have := le_trans (le_max_left (dist (u.1 : ℝ) 0) (dist (u.2 : ℝ) 0)) hball
      simpa [Real.dist_eq] using this
    have h2 : |(u.2 : ℝ)| ≤ C := by
      have := le_trans (le_max_right (dist (u.1 : ℝ) 0) (dist (u.2 : ℝ) 0)) hball
      simpa [Real.dist_eq] using this
    have hCM : C ≤ (M : ℝ) := (le_max_left C 0).trans (Int.le_ceil _)
    have hb1 : |(u.1 : ℝ)| ≤ (M : ℝ) := h1.trans hCM
    have hb2 : |(u.2 : ℝ)| ≤ (M : ℝ) := h2.trans hCM
    rw [abs_le] at hb1 hb2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact_mod_cast hb1.1
    · exact_mod_cast hb1.2
    · exact_mod_cast hb2.1
    · exact_mod_cast hb2.2
  exact ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset hsub

/-- Every bounded subset of `ℝ × ℝ` contains only finitely many interior lattice points. -/
theorem finite_interiorLatticePoints_of_isBounded {P : Set (ℝ × ℝ)} (hP : Bornology.IsBounded P) :
    (interiorLatticePoints P).Finite :=
  (finite_latticePoints_of_isBounded hP).subset (interiorLatticePoints_subset_latticePoints P)

/-- The number of integer lattice points in `P ⊆ ℝ × ℝ` (equal to `0` when infinite). -/
noncomputable def latticeCard (P : Set (ℝ × ℝ)) : ℕ :=
  (latticePoints P).ncard

theorem latticeCard_def (P : Set (ℝ × ℝ)) : latticeCard P = (latticePoints P).ncard := rfl

/-- Monotonicity of `latticeCard` under inclusion into a bounded planar set. -/
theorem latticeCard_mono {P Q : Set (ℝ × ℝ)} (hPQ : P ⊆ Q) (hQ : Bornology.IsBounded Q) :
    latticeCard P ≤ latticeCard Q :=
  Set.ncard_le_ncard (latticePoints_mono hPQ) (finite_latticePoints_of_isBounded hQ)

/-- The number of interior integer lattice points in `P ⊆ ℝ × ℝ` (equal to `0` when infinite). -/
noncomputable def interiorLatticeCard (P : Set (ℝ × ℝ)) : ℕ :=
  (interiorLatticePoints P).ncard

theorem interiorLatticeCard_def (P : Set (ℝ × ℝ)) :
    interiorLatticeCard P = (interiorLatticePoints P).ncard := rfl

/-- Monotonicity of `interiorLatticeCard` under inclusion into a bounded planar set. -/
theorem interiorLatticeCard_mono {P Q : Set (ℝ × ℝ)} (hPQ : P ⊆ Q) (hQ : Bornology.IsBounded Q) :
    interiorLatticeCard P ≤ interiorLatticeCard Q :=
  Set.ncard_le_ncard (interiorLatticePoints_mono hPQ)
    (finite_interiorLatticePoints_of_isBounded hQ)

/-- For any bounded planar set `P`, `interiorLatticeCard P ≤ latticeCard P`. -/
theorem interiorLatticeCard_le_latticeCard {P : Set (ℝ × ℝ)} (hP : Bornology.IsBounded P) :
    interiorLatticeCard P ≤ latticeCard P :=
  Set.ncard_le_ncard (interiorLatticePoints_subset_latticePoints P)
    (finite_latticePoints_of_isBounded hP)

/-- Minkowski sum inclusion for planar lattice points:
`u ∈ latticePoints P` and `v ∈ latticePoints Q` imply `u + v ∈ latticePoints (P + Q)`. -/
theorem add_mem_latticePoints_add {P Q : Set (ℝ × ℝ)} {u v : ℤ × ℤ}
    (hu : u ∈ latticePoints P) (hv : v ∈ latticePoints Q) :
    u + v ∈ latticePoints (P + Q) := by
  rw [mem_latticePoints_iff, map_add]
  exact Set.add_mem_add hu hv

/-- Integral dilation inclusion for planar lattice points:
`u ∈ latticePoints P` implies `(k : ℤ) • u ∈ latticePoints ((k : ℝ) • P)` for every `k : ℕ`. -/
theorem zsmul_mem_latticePoints_smul {P : Set (ℝ × ℝ)} {u : ℤ × ℤ} (k : ℕ)
    (hu : u ∈ latticePoints P) :
    (k : ℤ) • u ∈ latticePoints ((k : ℝ) • P) := by
  rw [mem_latticePoints_iff]
  have hsmul : intPairToReal ((k : ℤ) • u) = (k : ℝ) • intPairToReal u := by
    apply Prod.ext <;> simp [intPairToReal_def]
  rw [hsmul]
  exact Set.smul_mem_smul_set hu

end LatticePoints

/-! ### Section 2: Reduced connected component count & toric difference cohomology invariant -/

section ReducedComponents

private lemma convex_translate_right {P : Set (ℝ × ℝ)} (hP : Convex ℝ P) (c : ℝ × ℝ) :
    Convex ℝ ((· + c) '' P) := by
  have heq : (· + c) '' P = (c + ·) '' P := by
    ext x
    simp [add_comm]
  rw [heq]
  exact hP.translate c

/-- The reduced connected-component count `b̃₀(S) := |π₀(S)| - 1` of a planar subset `S ⊆ ℝ × ℝ`
(in `ℕ`, equal to `0` when `S` is empty, connected, or has infinitely many components). -/
noncomputable def reducedCompCount (S : Set (ℝ × ℝ)) : ℕ :=
  Nat.card (ConnectedComponents S) - 1

theorem reducedCompCount_def (S : Set (ℝ × ℝ)) :
    reducedCompCount S = Nat.card (ConnectedComponents S) - 1 := rfl

/-- The empty subset of `ℝ × ℝ` has reduced connected-component count `0`. -/
@[simp]
theorem reducedCompCount_empty : reducedCompCount ∅ = 0 := by
  have : IsEmpty (ConnectedComponents (∅ : Set (ℝ × ℝ))) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr (Set.isEmpty_coe_sort.mpr rfl)
  simp [reducedCompCount_def]

/-- Every preconnected subset of `ℝ × ℝ` has reduced connected-component count `0`. -/
theorem reducedCompCount_of_isPreconnected {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) :
    reducedCompCount S = 0 := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  rw [reducedCompCount_def]
  rcases isEmpty_or_nonempty S with h | ⟨⟨x⟩⟩
  · have : IsEmpty (ConnectedComponents S) := ConnectedComponents.isEmpty_iff_isEmpty.mpr h
    simp
  · have : Unique (ConnectedComponents S) := uniqueOfSubsingleton (ConnectedComponents.mk x)
    simp

/-- Every connected subset of `ℝ × ℝ` has reduced connected-component count `0`. -/
theorem reducedCompCount_of_isConnected {S : Set (ℝ × ℝ)} (hS : IsConnected S) :
    reducedCompCount S = 0 :=
  reducedCompCount_of_isPreconnected hS.isPreconnected

/-- Every convex subset of `ℝ × ℝ` has reduced connected-component count `0`. -/
theorem reducedCompCount_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) :
    reducedCompCount S = 0 :=
  reducedCompCount_of_isPreconnected hS.isPreconnected

/-- If `A ⊆ B`, then `A \ B = ∅` has reduced connected-component count `0`. -/
theorem reducedCompCount_sdiff_eq_zero_of_subset {A B : Set (ℝ × ℝ)} (hAB : A ⊆ B) :
    reducedCompCount (A \ B) = 0 := by
  rw [Set.sdiff_eq_empty.mpr hAB, reducedCompCount_empty]

/-- Exact two-component criterion: if `S = U ∪ V` is the union of two connected sets `U, V ⊆ ℝ × ℝ`
that are topologically separated (`Disjoint U (closure V)` and `Disjoint (closure U) V`), then
`ConnectedComponents S` has cardinality `2`. -/
theorem card_connectedComponents_eq_two_of_union {S U V : Set (ℝ × ℝ)} (hS : S = U ∪ V)
    (hU : IsConnected U) (hV : IsConnected V)
    (hUV : Disjoint U (closure V)) (hVU : Disjoint (closure U) V) :
    Nat.card (ConnectedComponents S) = 2 := by
  subst hS
  let W : Bool → Set (U ∪ V : Set (ℝ × ℝ)) := fun b ↦ match b with
    | false => Subtype.val ⁻¹' U
    | true => Subtype.val ⁻¹' V
  have hdisjUV : Disjoint U V := hUV.mono_right subset_closure
  have hW_disj : Pairwise (Function.onFun Disjoint W) := by
    intro a b hab
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x ha hb
    cases a <;> cases b
    · exact hab rfl
    · exact Set.disjoint_left.mp hdisjUV ha hb
    · exact Set.disjoint_left.mp hdisjUV hb ha
    · exact hab rfl
  have hW_union : ⋃ b : Bool, W b = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x.property with hxU | hxV
    · exact ⟨false, hxU⟩
    · exact ⟨true, hxV⟩
  have hW_false_closed : IsClosed (W false) := by
    have heq : W false = Subtype.val ⁻¹' closure U := by
      ext x
      simp only [W, Set.mem_preimage]
      refine ⟨fun hx ↦ subset_closure hx, fun hx ↦ ?_⟩
      rcases x.property with hxU | hxV
      · exact hxU
      · exact False.elim (Set.disjoint_left.mp hVU hx hxV)
    rw [heq]
    exact isClosed_closure.preimage continuous_subtypeVal
  have hW_true_closed : IsClosed (W true) := by
    have heq : W true = Subtype.val ⁻¹' closure V := by
      ext x
      simp only [W, Set.mem_preimage]
      refine ⟨fun hx ↦ subset_closure hx, fun hx ↦ ?_⟩
      rcases x.property with hxU | hxV
      · exact False.elim (Set.disjoint_left.mp hUV hxU hx)
      · exact hxV
    rw [heq]
    exact isClosed_closure.preimage continuous_subtypeVal
  have hW_false_compl : (W false)ᶜ = W true := by
    ext x
    simp only [Set.mem_compl_iff, W, Set.mem_preimage]
    constructor
    · intro hnotU
      rcases x.property with hxU | hxV
      · exact False.elim (hnotU hxU)
      · exact hxV
    · intro hxV hxU
      exact Set.disjoint_left.mp hdisjUV hxU hxV
  have hW_true_compl : (W true)ᶜ = W false := by
    rw [← hW_false_compl, compl_compl]
  have hW_clopen : ∀ b : Bool, IsClopen (W b) := by
    intro b
    cases b
    · exact ⟨hW_false_closed, by rw [← hW_true_compl]; exact hW_true_closed.isOpen_compl⟩
    · exact ⟨hW_true_closed, by rw [← hW_false_compl]; exact hW_false_closed.isOpen_compl⟩
  have hW_conn : ∀ b : Bool, IsConnected (W b) := by
    intro b
    cases b
    · refine ⟨?_, ?_⟩
      · obtain ⟨u, hu⟩ := hU.nonempty
        exact ⟨⟨u, Or.inl hu⟩, hu⟩
      · refine (Topology.IsInducing.subtypeVal.isPreconnected_image).mp ?_
        rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr Set.subset_union_left]
        exact hU.isPreconnected
    · refine ⟨?_, ?_⟩
      · obtain ⟨v, hv⟩ := hV.nonempty
        exact ⟨⟨v, Or.inr hv⟩, hv⟩
      · refine (Topology.IsInducing.subtypeVal.isPreconnected_image).mp ?_
        rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr Set.subset_union_right]
        exact hV.isPreconnected
  have heq : ConnectedComponents (U ∪ V : Set (ℝ × ℝ)) ≃ Bool :=
    ConnectedComponents.equivOfIsClopenOfIsConnected hW_clopen hW_disj hW_union hW_conn
  rw [Nat.card_congr heq]
  simp

/-- Exact two-component criterion for `reducedCompCount`: a union of two connected, topologically
separated subsets of `ℝ × ℝ` has reduced connected-component count `1`. -/
theorem reducedCompCount_eq_one_of_union {S U V : Set (ℝ × ℝ)} (hS : S = U ∪ V)
    (hU : IsConnected U) (hV : IsConnected V)
    (hUV : Disjoint U (closure V)) (hVU : Disjoint (closure U) V) :
    reducedCompCount S = 1 := by
  rw [reducedCompCount_def, card_connectedComponents_eq_two_of_union hS hU hV hUV hVU]

/-- The toric difference reduced-component sum
`∑_{u ∈ ℤ × ℤ} b̃₀((P + u) \ Q)` associated to a pair of planar subsets `P, Q ⊆ ℝ × ℝ`. -/
noncomputable def diffReducedCompSum (P Q : Set (ℝ × ℝ)) : ℕ :=
  ∑' u : ℤ × ℤ, reducedCompCount (((· + intPairToReal u) '' P) \ Q)

theorem diffReducedCompSum_def (P Q : Set (ℝ × ℝ)) :
    diffReducedCompSum P Q = ∑' u : ℤ × ℤ, reducedCompCount (((· + intPairToReal u) '' P) \ Q) :=
  rfl

/-- If `P` is convex and a lattice translate `P + u` is disjoint from `Q`, then `(P + u) \ Q` equals
`P + u`, which is convex and contributes `0` to `diffReducedCompSum P Q`. -/
theorem reducedCompCount_translate_sdiff_eq_zero_of_disjoint {P Q : Set (ℝ × ℝ)} {u : ℤ × ℤ}
    (hP : Convex ℝ P) (hdisj : Disjoint ((· + intPairToReal u) '' P) Q) :
    reducedCompCount (((· + intPairToReal u) '' P) \ Q) = 0 := by
  rw [hdisj.sdiff_eq_left]
  exact reducedCompCount_of_convex (convex_translate_right hP (intPairToReal u))

/-- When `P` is convex and both `P, Q ⊆ ℝ × ℝ` are bounded, only finitely many lattice translates
`u ∈ ℤ × ℤ` give a nonzero reduced component count for `(P + u) \ Q`. -/
theorem hasFiniteSupport_reducedCompCount_translate_sdiff {P Q : Set (ℝ × ℝ)}
    (hP : Convex ℝ P) (hPb : Bornology.IsBounded P) (hQb : Bornology.IsBounded Q) :
    Function.HasFiniteSupport
      (fun u : ℤ × ℤ ↦ reducedCompCount (((· + intPairToReal u) '' P) \ Q)) := by
  have hQP : Bornology.IsBounded (Q - P) := by
    obtain ⟨CP, hCP⟩ := hPb.subset_closedBall (0 : ℝ × ℝ)
    obtain ⟨CQ, hCQ⟩ := hQb.subset_closedBall (0 : ℝ × ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨CQ + CP, ?_⟩
    rintro _ ⟨q, hq, p, hp, rfl⟩
    have hq' : ‖q‖ ≤ CQ := by simpa [dist_zero_right] using hCQ hq
    have hp' : ‖p‖ ≤ CP := by simpa [dist_zero_right] using hCP hp
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (norm_sub_le q p).trans (add_le_add hq' hp')
  refine (finite_latticePoints_of_isBounded hQP).subset ?_
  intro u hu
  have hndisj : ¬Disjoint ((· + intPairToReal u) '' P) Q := fun hdisj ↦
    hu (reducedCompCount_translate_sdiff_eq_zero_of_disjoint hP hdisj)
  rw [Set.not_disjoint_iff] at hndisj
  obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hndisj
  rw [mem_latticePoints_iff]
  exact ⟨p + intPairToReal u, hq, p, hp, add_sub_cancel_left p (intPairToReal u)⟩

/-- For bounded convex `P` and bounded `Q`, `diffReducedCompSum P Q` equals the finite sum over any
`Finset` `s ⊆ ℤ × ℤ` containing `latticePoints (Q - P)`. -/
theorem diffReducedCompSum_eq_sum_finset {P Q : Set (ℝ × ℝ)} {s : Finset (ℤ × ℤ)}
    (hP : Convex ℝ P) (hs : ∀ u ∈ latticePoints (Q - P), u ∈ s) :
    diffReducedCompSum P Q =
      ∑ u ∈ s, reducedCompCount (((· + intPairToReal u) '' P) \ Q) := by
  rw [diffReducedCompSum_def]
  refine tsum_eq_sum fun u hu ↦ ?_
  by_contra hne
  have hndisj : ¬Disjoint ((· + intPairToReal u) '' P) Q := fun hdisj ↦
    hne (reducedCompCount_translate_sdiff_eq_zero_of_disjoint hP hdisj)
  rw [Set.not_disjoint_iff] at hndisj
  obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hndisj
  have hmem : u ∈ latticePoints (Q - P) :=
    ⟨p + intPairToReal u, hq, p, hp, add_sub_cancel_left p (intPairToReal u)⟩
  exact hu (hs u hmem)

/-- For bounded convex `P` and bounded `Q`, `diffReducedCompSum P Q = 0` if and only if every
translate difference `(P + u) \ Q` has reduced connected-component count `0`. -/
theorem diffReducedCompSum_eq_zero_iff {P Q : Set (ℝ × ℝ)}
    (hP : Convex ℝ P) (hPb : Bornology.IsBounded P) (hQb : Bornology.IsBounded Q) :
    diffReducedCompSum P Q = 0 ↔
      ∀ u : ℤ × ℤ, reducedCompCount (((· + intPairToReal u) '' P) \ Q) = 0 := by
  have hfin := hasFiniteSupport_reducedCompCount_translate_sdiff hP hPb hQb
  constructor
  · intro hsum u
    rw [diffReducedCompSum_def, tsum_eq_sum (s := hfin.toFinset)
      (fun v hv ↦ by simpa [Set.Finite.mem_toFinset] using hv)] at hsum
    by_cases hu : u ∈ hfin.toFinset
    · exact Finset.sum_eq_zero_iff.mp hsum u hu
    · simpa [Set.Finite.mem_toFinset] using hu
  · intro hall
    simp only [diffReducedCompSum_def, hall, tsum_zero]

end ReducedComponents

/-! ### Section 3: Bivariate Laurent polynomial section spaces & `FilteredConeDuality` bridge -/

section LaurentSections

/-- The `ℝ`-submodule of bivariate Laurent polynomials `AddMonoidAlgebra ℝ (ℤ × ℤ)` whose monomial
support lies in `latticePoints P`. -/
noncomputable def laurentSectionSubmodule (P : Set (ℝ × ℝ)) :
    Submodule ℝ (AddMonoidAlgebra ℝ (ℤ × ℤ)) :=
  AddMonoidAlgebra.supported ℝ ℝ (latticePoints P)

theorem laurentSectionSubmodule_def (P : Set (ℝ × ℝ)) :
    laurentSectionSubmodule P = AddMonoidAlgebra.supported ℝ ℝ (latticePoints P) := rfl

@[simp, grind =]
theorem mem_laurentSectionSubmodule_iff {P : Set (ℝ × ℝ)} {f : AddMonoidAlgebra ℝ (ℤ × ℤ)} :
    f ∈ laurentSectionSubmodule P ↔ ∀ u ∈ f.coeff.support, intPairToReal u ∈ P := by
  rw [laurentSectionSubmodule_def, AddMonoidAlgebra.mem_supported, Set.subset_def]
  simp

/-- Inclusion monotonicity of bivariate Laurent section spaces. -/
theorem laurentSectionSubmodule_mono {P Q : Set (ℝ × ℝ)} (hPQ : P ⊆ Q) :
    laurentSectionSubmodule P ≤ laurentSectionSubmodule Q :=
  AddMonoidAlgebra.supported_mono (latticePoints_mono hPQ)

/-- Multiplication of bivariate Laurent sections maps `L(P) × L(Q)` into `L(P + Q)`. -/
theorem laurentSectionSubmodule_mul_le {P Q : Set (ℝ × ℝ)} {f g : AddMonoidAlgebra ℝ (ℤ × ℤ)}
    (hf : f ∈ laurentSectionSubmodule P) (hg : g ∈ laurentSectionSubmodule Q) :
    f * g ∈ laurentSectionSubmodule (P + Q) := by
  rw [mem_laurentSectionSubmodule_iff] at hf hg ⊢
  intro w hw
  have hsub := AddMonoidAlgebra.support_coeff_mul_subset f g hw
  rcases Finset.mem_add.mp hsub with ⟨u, hu, v, hv, rfl⟩
  exact add_mem_latticePoints_add (hf u hu) (hg v hv)

/-- The canonical monomial `ℝ`-basis of `laurentSectionSubmodule P` indexed by `latticePoints P`. -/
noncomputable def laurentSectionBasis (P : Set (ℝ × ℝ)) :
    Module.Basis (latticePoints P) ℝ (laurentSectionSubmodule P) :=
  Module.Basis.ofRepr (AddMonoidAlgebra.supportedEquivFinsupp (R := ℝ) (S := ℝ) (latticePoints P))

theorem laurentSectionBasis_def (P : Set (ℝ × ℝ)) :
    laurentSectionBasis P =
      Module.Basis.ofRepr
        (AddMonoidAlgebra.supportedEquivFinsupp (R := ℝ) (S := ℝ) (latticePoints P)) := rfl

@[simp]
theorem laurentSectionBasis_apply (P : Set (ℝ × ℝ)) (u : latticePoints P) :
    ((laurentSectionBasis P u : laurentSectionSubmodule P) : AddMonoidAlgebra ℝ (ℤ × ℤ)) =
      AddMonoidAlgebra.single u.val 1 := by
  have hmem : AddMonoidAlgebra.single u.val (1 : ℝ) ∈ laurentSectionSubmodule P := by
    rw [mem_laurentSectionSubmodule_iff]
    intro v hv
    have hvu : v = u.val := by simpa using Finsupp.support_single_subset hv
    exact hvu ▸ u.property
  refine congrArg Subtype.val
    (show laurentSectionBasis P u = ⟨AddMonoidAlgebra.single u.val 1, hmem⟩ from ?_)
  apply (laurentSectionBasis P).repr.injective
  rw [Module.Basis.repr_self]
  ext w
  change Finsupp.single u (1 : ℝ) w = Finsupp.single u.val (1 : ℝ) w.val
  simp [Finsupp.single_apply, Subtype.ext_iff]

/-- For every bounded planar set `P`, `laurentSectionSubmodule P` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_laurentSectionSubmodule {P : Set (ℝ × ℝ)} (hP : Bornology.IsBounded P) :
    FiniteDimensional ℝ (laurentSectionSubmodule P) := by
  have : Finite (latticePoints P) := (finite_latticePoints_of_isBounded hP).to_subtype
  exact Module.Finite.of_basis (laurentSectionBasis P)

/-- For every bounded planar set `P`, the real dimension of `laurentSectionSubmodule P` equals
`latticeCard P`. -/
theorem finrank_laurentSectionSubmodule {P : Set (ℝ × ℝ)} (hP : Bornology.IsBounded P) :
    Module.finrank ℝ (laurentSectionSubmodule P) = latticeCard P := by
  have hfin : (latticePoints P).Finite := finite_latticePoints_of_isBounded hP
  let _ : Fintype (latticePoints P) := hfin.fintype
  rw [Module.finrank_eq_card_basis (laurentSectionBasis P), latticeCard_def,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- Point evaluation of bivariate Laurent polynomials at a point `x ∈ ℝˣ × ℝˣ` of the real torus,
sending `single (a, b) r` to `r * ((x.1 : ℝ) ^ a * (x.2 : ℝ) ^ b)`. -/
noncomputable def torusEval (x : ℝˣ × ℝˣ) : AddMonoidAlgebra ℝ (ℤ × ℤ) →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ (ℤ × ℤ)
    { toFun := fun m ↦
        ((x.1 ^ (Multiplicative.toAdd m).1 * x.2 ^ (Multiplicative.toAdd m).2 : ℝˣ) : ℝ)
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]
        ring }

theorem torusEval_def (x : ℝˣ × ℝˣ) (f : AddMonoidAlgebra ℝ (ℤ × ℤ)) :
    torusEval x f = f.coeff.sum fun u r ↦ r * ((x.1 : ℝ) ^ u.1 * (x.2 : ℝ) ^ u.2) := by
  simp only [torusEval, AddMonoidAlgebra.lift_apply', Algebra.algebraMap_self, RingHom.id_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mul, Units.val_zpow_eq_zpow_val]

@[simp, grind =]
theorem torusEval_single (x : ℝˣ × ℝˣ) (u : ℤ × ℤ) (r : ℝ) :
    torusEval x (AddMonoidAlgebra.single u r) = r * ((x.1 : ℝ) ^ u.1 * (x.2 : ℝ) ^ u.2) := by
  simp [torusEval, smul_eq_mul]

/-- Multiplicativity of `torusEval x`. -/
theorem torusEval_mul (x : ℝˣ × ℝˣ) (f g : AddMonoidAlgebra ℝ (ℤ × ℤ)) :
    torusEval x (f * g) = torusEval x f * torusEval x g :=
  map_mul (torusEval x) f g

/-- `torusEval x` maps `1` to `1`. -/
theorem torusEval_one (x : ℝˣ × ℝˣ) : torusEval x 1 = 1 :=
  map_one (torusEval x)

private lemma polynomial_eq_zero_of_forall_units_eval_eq_zero (p : Polynomial ℝ)
    (hp : ∀ t : ℝˣ, p.eval (t : ℝ) = 0) : p = 0 := by
  by_contra hne
  have hfin : {r : ℝ | p.eval r = 0}.Finite :=
    (p.roots.toFinset.finite_toSet).subset fun r hr ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hr)
  have hinf : ({r : ℝ | r ≠ 0}).Infinite := by
    have heq : {r : ℝ | r ≠ 0} = Set.univ \ {0} := by ext r; simp
    rw [heq]
    exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))
  refine hinf (hfin.subset fun r hr ↦ ?_)
  exact hp (Units.mk0 r hr)

/-- **Bivariate Laurent identity theorem**: a bivariate Laurent polynomial over `ℝ` that vanishes at
every point of the real torus `ℝˣ × ℝˣ` is identically zero. -/
theorem eq_zero_of_forall_torusEval_eq_zero {f : AddMonoidAlgebra ℝ (ℤ × ℤ)}
    (hf : ∀ x : ℝˣ × ℝˣ, torusEval x f = 0) : f = 0 := by
  let m₁ : ℤ := ∑ u ∈ f.coeff.support, |u.1|
  let m₂ : ℤ := ∑ u ∈ f.coeff.support, |u.2|
  let g : AddMonoidAlgebra ℝ (ℤ × ℤ) := AddMonoidAlgebra.single (m₁, m₂) 1 * f
  have hg_eval : ∀ x : ℝˣ × ℝˣ, torusEval x g = 0 := fun x ↦ by
    rw [torusEval_mul, hf x, mul_zero]
  have hg_nonneg : ∀ v ∈ g.coeff.support, 0 ≤ v.1 ∧ 0 ≤ v.2 := by
    intro v hv
    have hsub := AddMonoidAlgebra.support_coeff_mul_subset (AddMonoidAlgebra.single (m₁, m₂) 1) f hv
    rcases Finset.mem_add.mp hsub with ⟨w, hw, u, hu, rfl⟩
    have hw_eq : w = (m₁, m₂) := by
      simpa using Finsupp.support_single_subset hw
    subst hw_eq
    have h1 : |u.1| ≤ m₁ := Finset.single_le_sum (fun a _ ↦ abs_nonneg a.1) hu
    have h2 : |u.2| ≤ m₂ := Finset.single_le_sum (fun a _ ↦ abs_nonneg a.2) hu
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith [neg_abs_le u.1], by linarith [neg_abs_le u.2]⟩
  have hg_zero : g = 0 := by
    ext v
    by_cases hv : v ∈ g.coeff.support
    · obtain ⟨hv1, hv2⟩ := hg_nonneg v hv
      have hp_zero : ∀ y : ℝˣ,
          (∑ w ∈ g.coeff.support,
            Polynomial.C (g.coeff w * (y : ℝ) ^ w.2) * Polynomial.X ^ w.1.toNat) = 0 := by
        intro y
        refine polynomial_eq_zero_of_forall_units_eval_eq_zero _ fun t ↦ ?_
        rw [← Polynomial.coe_evalRingHom, map_sum]
        have hsum :
            ∑ w ∈ g.coeff.support,
              Polynomial.evalRingHom (t : ℝ)
                (Polynomial.C (g.coeff w * (y : ℝ) ^ w.2) * Polynomial.X ^ w.1.toNat) =
              torusEval (t, y) g := by
          rw [torusEval_def, Finsupp.sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hw1 : 0 ≤ w.1 := (hg_nonneg w hw).1
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast, Int.toNat_of_nonneg hw1]
          ring
        rw [hsum, hg_eval (t, y)]
      let q : Polynomial ℝ :=
        ∑ w ∈ g.coeff.support.filter (fun w ↦ w.1.toNat = v.1.toNat),
          Polynomial.C (g.coeff w) * Polynomial.X ^ w.2.toNat
      have hq_zero : q = 0 := by
        refine polynomial_eq_zero_of_forall_units_eval_eq_zero q fun y ↦ ?_
        have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff v.1.toNat) (hp_zero y)
        rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero] at hcoeff
        rw [← Polynomial.coe_evalRingHom, map_sum]
        have hterm :
            ∑ w ∈ g.coeff.support.filter (fun w ↦ w.1.toNat = v.1.toNat),
              Polynomial.evalRingHom (y : ℝ)
                (Polynomial.C (g.coeff w) * Polynomial.X ^ w.2.toNat) =
              ∑ w ∈ g.coeff.support,
                if v.1.toNat = w.1.toNat then g.coeff w * (y : ℝ) ^ w.2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          by_cases h1 : w.1.toNat = v.1.toNat
          · have hw2 : 0 ≤ w.2 := (hg_nonneg w hw).2
            simp only [h1, ite_true, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast,
              Int.toNat_of_nonneg hw2]
          · rw [ite_eq_right (fun h ↦ False.elim (h1 h)),
              ite_eq_right (fun h ↦ False.elim (h1 h.symm))]
        rw [hterm, hcoeff]
      have hq_coeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff v.2.toNat) hq_zero
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hq_coeff
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero] at hq_coeff
      have hsingle :
          (∑ w ∈ g.coeff.support.filter (fun w ↦ w.1.toNat = v.1.toNat),
            if v.2.toNat = w.2.toNat then g.coeff w else 0) = g.coeff v := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro w hw hne
          rw [Finset.mem_filter] at hw
          refine ite_eq_right fun h2 ↦ False.elim (hne ?_)
          obtain ⟨hw1, hw2⟩ := hg_nonneg w hw.1
          apply Prod.ext <;> omega
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨hv, rfl⟩))
      rw [hsingle] at hq_coeff
      simpa using hq_coeff
    · simp [Finsupp.notMem_support_iff.mp hv]
  calc
    f = 1 * f := (one_mul f).symm
    _ = (AddMonoidAlgebra.single (-m₁, -m₂) 1 * AddMonoidAlgebra.single (m₁, m₂) 1) * f := by
          rw [AddMonoidAlgebra.single_mul_single]
          have hzero : (-m₁, -m₂) + (m₁, m₂) = (0 : ℤ × ℤ) := by ext <;> simp
          rw [hzero, show (1 : ℝ) * 1 = 1 from one_mul 1, ← AddMonoidAlgebra.one_def]
    _ = AddMonoidAlgebra.single (-m₁, -m₂) 1 * g := by rw [mul_assoc]
    _ = 0 := by rw [hg_zero, mul_zero]

/-- Any family of planar subsets `P : Λ → Set (ℝ × ℝ)` satisfying `0 ∈ P 0` and
`P D + P E ⊆ P (D + E)` makes `D ↦ laurentSectionSubmodule (P D)` a multiplicative graded monoid
of `ℝ`-submodules of `AddMonoidAlgebra ℝ (ℤ × ℤ)`. -/
theorem gradedMonoid_laurentSectionSubmodule {Λ : Type*} [AddCommMonoid Λ]
    (P : Λ → Set (ℝ × ℝ)) (h0 : (0 : ℝ × ℝ) ∈ P 0)
    (hadd : ∀ D E : Λ, P D + P E ⊆ P (D + E)) :
    SetLike.GradedMonoid (fun D ↦ laurentSectionSubmodule (P D)) where
  one_mem := by
    rw [mem_laurentSectionSubmodule_iff]
    intro u hu
    have hu0 : u = 0 := by simpa using AddMonoidAlgebra.support_coeff_one_subset hu
    simpa [hu0] using h0
  mul_mem D E _ _ hf hg :=
    laurentSectionSubmodule_mono (hadd D E) (laurentSectionSubmodule_mul_le hf hg)

/-- Torus evaluation restricted to each section space `laurentSectionSubmodule (P D)`, providing the
evaluation family required by `PaperLib.AlgebraicGeometry.Real.FilteredConeDuality`. -/
noncomputable def laurentTorusEval {Λ : Type*} (P : Λ → Set (ℝ × ℝ)) (x : ℝˣ × ℝˣ) (D : Λ) :
    laurentSectionSubmodule (P D) →ₗ[ℝ] ℝ :=
  (torusEval x).toLinearMap.domRestrict (laurentSectionSubmodule (P D))

theorem laurentTorusEval_def {Λ : Type*} (P : Λ → Set (ℝ × ℝ)) (x : ℝˣ × ℝˣ) (D : Λ) :
    laurentTorusEval P x D =
      (torusEval x).toLinearMap.domRestrict (laurentSectionSubmodule (P D)) := rfl

@[simp, grind =]
theorem laurentTorusEval_apply {Λ : Type*} (P : Λ → Set (ℝ × ℝ)) (x : ℝˣ × ℝˣ) (D : Λ)
    (f : laurentSectionSubmodule (P D)) :
    laurentTorusEval P x D f = torusEval x (f : AddMonoidAlgebra ℝ (ℤ × ℤ)) := rfl

/-- `laurentTorusEval P` is a multiplicative evaluation family on any graded monoid of Laurent
section spaces `D ↦ laurentSectionSubmodule (P D)`. -/
instance instIsMulEvalFamilyLaurentTorusEval {Λ : Type*} [AddCommMonoid Λ]
    (P : Λ → Set (ℝ × ℝ)) [SetLike.GradedMonoid (fun D ↦ laurentSectionSubmodule (P D))] :
    Submodule.IsMulEvalFamily (fun D ↦ laurentSectionSubmodule (P D)) (laurentTorusEval P) where
  eval_one x := by simp [torusEval_one]
  eval_mul x f g := by simp [torusEval_mul]

/-- Explicit `FilteredConeDuality` bridge: for any additive monoid family `P : Λ → Set (ℝ × ℝ)`
with `0 ∈ P 0` and `P D + P E ⊆ P (D + E)`, the Laurent section filtration with `laurentTorusEval`
forms a `Submodule.IsMulEvalFamily`. -/
theorem isMulEvalFamily_laurentTorusEval {Λ : Type*} [AddCommMonoid Λ]
    (P : Λ → Set (ℝ × ℝ)) (h0 : (0 : ℝ × ℝ) ∈ P 0)
    (hadd : ∀ D E : Λ, P D + P E ⊆ P (D + E)) :
    let _ := gradedMonoid_laurentSectionSubmodule P h0 hadd
    Submodule.IsMulEvalFamily (fun D ↦ laurentSectionSubmodule (P D)) (laurentTorusEval P) := by
  let _ := gradedMonoid_laurentSectionSubmodule P h0 hadd
  infer_instance

/-- Every bivariate Laurent section space `laurentSectionSubmodule (P D)` is totally real relative
to `laurentTorusEval P`. -/
theorem isTotallyRealSection_laurentTorusEval {Λ : Type*} (P : Λ → Set (ℝ × ℝ)) (D : Λ) :
    Submodule.IsTotallyRealSection (fun D ↦ laurentSectionSubmodule (P D))
      (laurentTorusEval P) D := fun _ hf ↦
  Subtype.ext (eq_zero_of_forall_torusEval_eq_zero hf)

end LaurentSections

/-! ### Section 4: Canonical 2D lattice polygon families and witnesses -/

section CanonicalPolygons

/-- The standard `d`-dilated 2-simplex `{(x, y) ∈ ℝ² | 0 ≤ x, 0 ≤ y, x + y ≤ d}`. -/
def stdSimplex2 (d : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ d}

theorem stdSimplex2_def (d : ℕ) :
    stdSimplex2 d = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ d} := rfl

@[simp, grind =]
theorem mem_stdSimplex2_iff (d : ℕ) (p : ℝ × ℝ) :
    p ∈ stdSimplex2 d ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ d := Iff.rfl

/-- `stdSimplex2 d` is convex for every `d : ℕ`. -/
theorem convex_stdSimplex2 (d : ℕ) : Convex ℝ (stdSimplex2 d) := by
  rintro ⟨x₁, x₂⟩ ⟨hx1, hx2, hx12⟩ ⟨y₁, y₂⟩ ⟨hy1, hy2, hy12⟩ a b ha hb hab
  dsimp only at hx1 hx2 hx12 hy1 hy2 hy12
  simp only [mem_stdSimplex2_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `stdSimplex2 d` is bounded for every `d : ℕ`. -/
theorem isBounded_stdSimplex2 (d : ℕ) : Bornology.IsBounded (stdSimplex2 d) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨d, fun p hp ↦ ?_⟩
  rcases hp with ⟨h1, h2, h12⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
  exact ⟨by rw [abs_of_nonneg h1]; linarith, by rw [abs_of_nonneg h2]; linarith⟩

/-- Minkowski additivity of standard 2-simplices:
`stdSimplex2 d₁ + stdSimplex2 d₂ = stdSimplex2 (d₁ + d₂)`. -/
theorem stdSimplex2_add (d₁ d₂ : ℕ) :
    stdSimplex2 d₁ + stdSimplex2 d₂ = stdSimplex2 (d₁ + d₂) := by
  ext p
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [mem_stdSimplex2_iff, Prod.fst_add, Prod.snd_add, Nat.cast_add] at hx hy ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hp
    simp only [mem_stdSimplex2_iff, Nat.cast_add] at hp
    by_cases hd : d₁ + d₂ = 0
    · have hd1 : d₁ = 0 := by omega
      have hd2 : d₂ = 0 := by omega
      subst hd1; subst hd2
      simp only [Nat.cast_zero, add_zero] at hp
      have hp0 : p = (0, 0) := Prod.ext (by linarith) (by linarith)
      refine ⟨(0, 0), by simp, (0, 0), by simp, by simp [hp0]⟩
    · have hpos : (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hd
      let t₁ : ℝ := (d₁ : ℝ) / ((d₁ : ℝ) + (d₂ : ℝ))
      let t₂ : ℝ := (d₂ : ℝ) / ((d₁ : ℝ) + (d₂ : ℝ))
      have ht1 : 0 ≤ t₁ := by positivity
      have ht2 : 0 ≤ t₂ := by positivity
      have ht12 : t₁ + t₂ = 1 := by
        dsimp only [t₁, t₂]
        field_simp
      refine ⟨t₁ • p, ?_, t₂ • p, ?_, ?_⟩
      · refine ⟨mul_nonneg ht1 hp.1, mul_nonneg ht1 hp.2.1, ?_⟩
        calc
          t₁ * p.1 + t₁ * p.2 = t₁ * (p.1 + p.2) := by ring
          _ ≤ t₁ * ((d₁ : ℝ) + (d₂ : ℝ)) := mul_le_mul_of_nonneg_left hp.2.2 ht1
          _ = (d₁ : ℝ) := by dsimp only [t₁]; field_simp
      · refine ⟨mul_nonneg ht2 hp.1, mul_nonneg ht2 hp.2.1, ?_⟩
        calc
          t₂ * p.1 + t₂ * p.2 = t₂ * (p.1 + p.2) := by ring
          _ ≤ t₂ * ((d₁ : ℝ) + (d₂ : ℝ)) := mul_le_mul_of_nonneg_left hp.2.2 ht2
          _ = (d₂ : ℝ) := by dsimp only [t₂]; field_simp
      · dsimp only
        rw [← add_smul, ht12, one_smul]

/-- The topological interior of `stdSimplex2 d` is `{(x, y) | 0 < x, 0 < y, x + y < d}`. -/
theorem interior_stdSimplex2 (d : ℕ) :
    interior (stdSimplex2 d) = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < d} := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hsub : Metric.ball p ε ⊆ stdSimplex2 d := hball.trans interior_subset
    have hm1 : (p.1 - ε / 2, p.2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp [abs_of_pos hε, hε]
    have hm2 : (p.1, p.2 - ε / 2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp [abs_of_pos hε, hε]
    have hp1 : (p.1 + ε / 2, p.2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp [abs_of_pos hε, hε]
    have h1 := (hsub hm1).1
    have h2 := (hsub hm2).2.1
    have h3 := (hsub hp1).2.2
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine interior_maximal (fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ?_
    have hopen1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have hopen2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hopen3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < (d : ℝ)} :=
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    exact hopen1.inter (hopen2.inter hopen3)

private lemma sum_range_sub_eq_triangular (d : ℕ) :
    ∑ a ∈ Finset.range (d + 1), (d + 1 - a) = (d + 1) * (d + 2) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hstep : ∑ k ∈ Finset.range (n + 1), (n + 1 + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (n + 1), (n + 1 - k) :=
      Finset.sum_congr rfl fun _ _ ↦ by omega
    rw [hstep, ih, show (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 2) by ring,
      Nat.add_mul_div_left _ _ (by positivity)]
    omega

/-- Exact lattice-point count of `stdSimplex2 d`: `(d + 1) * (d + 2) / 2`. -/
theorem latticeCard_stdSimplex2 (d : ℕ) :
    latticeCard (stdSimplex2 d) = (d + 1) * (d + 2) / 2 := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (d + 1)).sigma fun a ↦ Finset.range (d + 1 - a)
  let f : (Σ _ : ℕ, ℕ) → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : x.1 = y.1 := Int.ofNat.inj (congrArg Prod.fst hxy)
    have h2 : x.2 = y.2 := Int.ofNat.inj (congrArg Prod.snd hxy)
    cases x; cases y; simp_all
  have hset : latticePoints (stdSimplex2 d) = (S.image f : Set (ℤ × ℤ)) := by
    ext u
    simp only [mem_latticePoints_iff, mem_stdSimplex2_iff, intPairToReal_def, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_range, f]
    constructor
    · rintro ⟨h1, h2, h12⟩
      have hu1 : 0 ≤ u.1 := by exact_mod_cast h1
      have hu2 : 0 ≤ u.2 := by exact_mod_cast h2
      have hu12 : u.1 + u.2 ≤ d := by exact_mod_cast h12
      refine ⟨⟨u.1.toNat, u.2.toNat⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      exact Prod.ext (Int.toNat_of_nonneg hu1) (Int.toNat_of_nonneg hu2)
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      dsimp only at ha hb ⊢
      refine ⟨Nat.cast_nonneg a, Nat.cast_nonneg b, ?_⟩
      exact_mod_cast show a + b ≤ d by omega
  rw [latticeCard_def, hset, Set.ncard_coe_finset, Finset.card_image_of_injective S hf_inj,
    Finset.card_sigma]
  simp only [Finset.card_range]
  exact sum_range_sub_eq_triangular d

/-- Exact interior lattice-point count of `stdSimplex2 d`: `(d - 1) * (d - 2) / 2`. -/
theorem interiorLatticeCard_stdSimplex2 (d : ℕ) :
    interiorLatticeCard (stdSimplex2 d) = (d - 1) * (d - 2) / 2 := by
  by_cases hd : d < 3
  · have hempty : interiorLatticePoints (stdSimplex2 d) = ∅ := by
      ext u
      simp only [mem_interiorLatticePoints_iff, interior_stdSimplex2, Set.mem_ofPred_eq,
        intPairToReal_def, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro h1 h2
      have hu1 : (1 : ℤ) ≤ u.1 := by
        have : (0 : ℤ) < u.1 := by exact_mod_cast h1
        omega
      have hu2 : (1 : ℤ) ≤ u.2 := by
        have : (0 : ℤ) < u.2 := by exact_mod_cast h2
        omega
      have : (d : ℤ) ≤ u.1 + u.2 := by omega
      exact_mod_cast this
    rw [interiorLatticeCard_def, hempty, Set.ncard_empty]
    interval_cases d <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 3 := ⟨d - 3, by omega⟩
    have htrans : interiorLatticePoints (stdSimplex2 (k + 3)) =
        (fun u : ℤ × ℤ ↦ u + (1, 1)) '' latticePoints (stdSimplex2 k) := by
      ext u
      simp only [mem_interiorLatticePoints_iff, interior_stdSimplex2, Set.mem_ofPred_eq,
        intPairToReal_def, Set.mem_image, mem_latticePoints_iff, mem_stdSimplex2_iff]
      constructor
      · rintro ⟨h1, h2, h12⟩
        have hu1 : (1 : ℤ) ≤ u.1 := by
          have : (0 : ℤ) < u.1 := by exact_mod_cast h1
          omega
        have hu2 : (1 : ℤ) ≤ u.2 := by
          have : (0 : ℤ) < u.2 := by exact_mod_cast h2
          omega
        have hu12 : u.1 + u.2 < (k + 3 : ℤ) := by exact_mod_cast h12
        refine ⟨(u.1 - 1, u.2 - 1), ⟨?_, ?_, ?_⟩, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
        · exact_mod_cast show (0 : ℤ) ≤ u.1 - 1 by omega
        · exact_mod_cast show (0 : ℤ) ≤ u.2 - 1 by omega
        · exact_mod_cast show (u.1 - 1) + (u.2 - 1) ≤ (k : ℤ) by omega
      · rintro ⟨v, ⟨hv1, hv2, hv12⟩, rfl⟩
        have h1 : (0 : ℤ) ≤ v.1 := by exact_mod_cast hv1
        have h2 : (0 : ℤ) ≤ v.2 := by exact_mod_cast hv2
        have h12 : v.1 + v.2 ≤ (k : ℤ) := by exact_mod_cast hv12
        refine ⟨?_, ?_, ?_⟩
        · exact_mod_cast show (0 : ℤ) < v.1 + 1 by omega
        · exact_mod_cast show (0 : ℤ) < v.2 + 1 by omega
        · exact_mod_cast show (v.1 + 1) + (v.2 + 1) < ((k + 3 : ℕ) : ℤ) by omega
    rw [interiorLatticeCard_def, htrans,
      Set.ncard_image_of_injective _ (add_left_injective (1, 1)), ← latticeCard_def,
      latticeCard_stdSimplex2, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      mul_comm]

/-- The axis-aligned lattice rectangle `[0, a] × [0, b] ⊆ ℝ × ℝ`. -/
def latticeRect (a b : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) b

theorem latticeRect_def (a b : ℕ) :
    latticeRect a b = Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) b := rfl

@[simp, grind =]
theorem mem_latticeRect_iff (a b : ℕ) (p : ℝ × ℝ) :
    p ∈ latticeRect a b ↔ (0 ≤ p.1 ∧ p.1 ≤ a) ∧ (0 ≤ p.2 ∧ p.2 ≤ b) := Iff.rfl

/-- `latticeRect a b` is convex for all `a, b : ℕ`. -/
theorem convex_latticeRect (a b : ℕ) : Convex ℝ (latticeRect a b) :=
  (convex_Icc (0 : ℝ) a).prod (convex_Icc (0 : ℝ) b)

/-- `latticeRect a b` is bounded for all `a, b : ℕ`. -/
theorem isBounded_latticeRect (a b : ℕ) : Bornology.IsBounded (latticeRect a b) :=
  (Metric.isBounded_Icc (0 : ℝ) a).prod (Metric.isBounded_Icc (0 : ℝ) b)

private lemma icc_zero_add_icc_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Set.Icc (0 : ℝ) x + Set.Icc (0 : ℝ) y = Set.Icc (0 : ℝ) (x + y) := by
  ext z
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  · rintro ⟨hz0, hzxy⟩
    refine ⟨min z x, ⟨le_min hz0 hx, min_le_right z x⟩, z - min z x, ?_, by ring⟩
    constructor
    · linarith [min_le_left z x]
    · rcases le_total z x with hzx | hxz
      · rw [min_eq_left hzx]; linarith
      · rw [min_eq_right hxz]; linarith

/-- Minkowski additivity of axis-aligned lattice rectangles:
`latticeRect a₁ b₁ + latticeRect a₂ b₂ = latticeRect (a₁ + a₂) (b₁ + b₂)`. -/
theorem latticeRect_add (a₁ b₁ a₂ b₂ : ℕ) :
    latticeRect a₁ b₁ + latticeRect a₂ b₂ = latticeRect (a₁ + a₂) (b₁ + b₂) := by
  ext ⟨x, y⟩
  simp only [latticeRect_def, Set.mem_add, Set.mem_prod, Prod.exists, Prod.mk_add_mk,
    Prod.mk.injEq, Nat.cast_add]
  constructor
  · rintro ⟨x₁, y₁, ⟨hx1, hy1⟩, x₂, y₂, ⟨hx2, hy2⟩, rfl, rfl⟩
    exact ⟨⟨by linarith [hx1.1, hx2.1], by linarith [hx1.2, hx2.2]⟩,
      ⟨by linarith [hy1.1, hy2.1], by linarith [hy1.2, hy2.2]⟩⟩
  · rintro ⟨hx, hy⟩
    have hx' : x ∈ Set.Icc (0 : ℝ) a₁ + Set.Icc (0 : ℝ) a₂ := by
      rw [icc_zero_add_icc_zero (Nat.cast_nonneg a₁) (Nat.cast_nonneg a₂)]
      exact hx
    have hy' : y ∈ Set.Icc (0 : ℝ) b₁ + Set.Icc (0 : ℝ) b₂ := by
      rw [icc_zero_add_icc_zero (Nat.cast_nonneg b₁) (Nat.cast_nonneg b₂)]
      exact hy
    rcases hx' with ⟨x₁, hx1, x₂, hx2, hxeq⟩
    rcases hy' with ⟨y₁, hy1, y₂, hy2, hyeq⟩
    exact ⟨x₁, y₁, ⟨hx1, hy1⟩, x₂, y₂, ⟨hx2, hy2⟩, hxeq, hyeq⟩

/-- The topological interior of `latticeRect a b` is `(0, a) × (0, b)`. -/
theorem interior_latticeRect (a b : ℕ) :
    interior (latticeRect a b) = Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (0 : ℝ) b := by
  rw [latticeRect_def, interior_prod_eq, interior_Icc, interior_Icc]

/-- Exact lattice-point count of `latticeRect a b`: `(a + 1) * (b + 1)`. -/
theorem latticeCard_latticeRect (a b : ℕ) :
    latticeCard (latticeRect a b) = (a + 1) * (b + 1) := by
  have hset : latticePoints (latticeRect a b) =
      ((Finset.Icc (0 : ℤ) a ×ˢ Finset.Icc (0 : ℤ) b : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext u
    simp only [mem_latticePoints_iff, mem_latticeRect_iff, intPairToReal_def, Finset.mem_coe,
      Finset.mem_product, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩⟩
  rw [latticeCard_def, hset, Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have ha : ((a : ℤ) + 1 - 0).toNat = a + 1 := by omega
  have hb : ((b : ℤ) + 1 - 0).toNat = b + 1 := by omega
  rw [ha, hb]

/-- Exact interior lattice-point count of `latticeRect a b`: `(a - 1) * (b - 1)`. -/
theorem interiorLatticeCard_latticeRect (a b : ℕ) :
    interiorLatticeCard (latticeRect a b) = (a - 1) * (b - 1) := by
  have hset : interiorLatticePoints (latticeRect a b) =
      ((Finset.Ioo (0 : ℤ) a ×ˢ Finset.Ioo (0 : ℤ) b : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext u
    simp only [mem_interiorLatticePoints_iff, interior_latticeRect, Set.mem_prod, Set.mem_Ioo,
      intPairToReal_def, Finset.mem_coe, Finset.mem_product, Finset.mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩⟩
  rw [interiorLatticeCard_def, hset, Set.ncard_coe_finset, Finset.card_product,
    Int.card_Ioo, Int.card_Ioo]
  have ha : ((a : ℤ) - 0 - 1).toNat = a - 1 := by omega
  have hb : ((b : ℤ) - 0 - 1).toNat = b - 1 := by omega
  rw [ha, hb]

/-- The 2D Lawrence prism (Hirzebruch trapezoid) of column heights `h₁, h₂ : ℕ`:
`{(x, y) ∈ ℝ² | 0 ≤ x ≤ 1, 0 ≤ y ≤ (1 - x) h₁ + x h₂}`. -/
def lawrencePrism2 (h₁ h₂ : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 - p.1) * h₁ + p.1 * h₂}

theorem lawrencePrism2_def (h₁ h₂ : ℕ) :
    lawrencePrism2 h₁ h₂ =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 - p.1) * h₁ + p.1 * h₂} := rfl

@[simp, grind =]
theorem mem_lawrencePrism2_iff (h₁ h₂ : ℕ) (p : ℝ × ℝ) :
    p ∈ lawrencePrism2 h₁ h₂ ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 - p.1) * h₁ + p.1 * h₂ := Iff.rfl

/-- `lawrencePrism2 h₁ h₂` is convex for all `h₁, h₂ : ℕ`. -/
theorem convex_lawrencePrism2 (h₁ h₂ : ℕ) : Convex ℝ (lawrencePrism2 h₁ h₂) := by
  rintro ⟨x₁, x₂⟩ ⟨hx10, hx11, hx20, hx2u⟩ ⟨y₁, y₂⟩ ⟨hy10, hy11, hy20, hy2u⟩ a b ha hb hab
  dsimp only at hx10 hx11 hx20 hx2u hy10 hy11 hy20 hy2u
  simp only [mem_lawrencePrism2_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have hlin :
      (1 - (a * x₁ + b * y₁)) * (h₁ : ℝ) + (a * x₁ + b * y₁) * (h₂ : ℝ) =
        a * ((1 - x₁) * (h₁ : ℝ) + x₁ * (h₂ : ℝ)) +
          b * ((1 - y₁) * (h₁ : ℝ) + y₁ * (h₂ : ℝ)) := by
    have h1 : 1 - (a * x₁ + b * y₁) = a * (1 - x₁) + b * (1 - y₁) := by linarith
    rw [h1]
    ring
  rw [hlin]
  nlinarith

/-- `lawrencePrism2 h₁ h₂` is bounded for all `h₁, h₂ : ℕ`. -/
theorem isBounded_lawrencePrism2 (h₁ h₂ : ℕ) : Bornology.IsBounded (lawrencePrism2 h₁ h₂) := by
  refine (isBounded_latticeRect 1 (max h₁ h₂)).subset fun p hp ↦ ?_
  rcases hp with ⟨h0, h1, hy0, hyu⟩
  have hm1 : (h₁ : ℝ) ≤ ((max h₁ h₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left h₁ h₂
  have hm2 : (h₂ : ℝ) ≤ ((max h₁ h₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right h₁ h₂
  refine ⟨⟨h0, by simpa using h1⟩, ⟨hy0, ?_⟩⟩
  nlinarith

/-- Exact lattice-point count of `lawrencePrism2 h₁ h₂`: `h₁ + h₂ + 2`. -/
theorem latticeCard_lawrencePrism2 (h₁ h₂ : ℕ) :
    latticeCard (lawrencePrism2 h₁ h₂) = h₁ + h₂ + 2 := by
  let S₀ : Finset (ℤ × ℤ) := ({0} : Finset ℤ) ×ˢ Finset.Icc (0 : ℤ) h₁
  let S₁ : Finset (ℤ × ℤ) := ({1} : Finset ℤ) ×ˢ Finset.Icc (0 : ℤ) h₂
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    simp only [S₀, S₁, Finset.mem_product, Finset.mem_singleton] at hu0 hu1
    omega
  have hset : latticePoints (lawrencePrism2 h₁ h₂) =
      ((S₀ ∪ S₁ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [mem_latticePoints_iff, mem_lawrencePrism2_iff, intPairToReal_apply, Finset.mem_coe,
      Finset.mem_union, S₀, S₁, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨hx0, hx1, hy0, hyu⟩
      have hx0' : (0 : ℤ) ≤ x := by exact_mod_cast hx0
      have hx1' : x ≤ 1 := by exact_mod_cast hx1
      have hy0' : (0 : ℤ) ≤ y := by exact_mod_cast hy0
      have hcases : x = 0 ∨ x = 1 := by omega
      rcases hcases with rfl | rfl
      · left
        refine ⟨rfl, hy0', ?_⟩
        have : (y : ℝ) ≤ (h₁ : ℝ) := by simpa using hyu
        exact_mod_cast this
      · right
        refine ⟨rfl, hy0', ?_⟩
        have : (y : ℝ) ≤ (h₂ : ℝ) := by simpa using hyu
        exact_mod_cast this
    · rintro (⟨rfl, hy0, hy1⟩ | ⟨rfl, hy0, hy2⟩)
      · refine ⟨by simp, by simp, by exact_mod_cast hy0, ?_⟩
        simpa using (show (y : ℝ) ≤ (h₁ : ℝ) by exact_mod_cast hy1)
      · refine ⟨by simp, by simp, by exact_mod_cast hy0, ?_⟩
        simpa using (show (y : ℝ) ≤ (h₂ : ℝ) by exact_mod_cast hy2)
  rw [latticeCard_def, hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
    Int.card_Icc, Int.card_Icc]
  omega

/-- Every 2D Lawrence prism `lawrencePrism2 h₁ h₂` has no interior lattice points. -/
theorem interiorLatticeCard_lawrencePrism2 (h₁ h₂ : ℕ) :
    interiorLatticeCard (lawrencePrism2 h₁ h₂) = 0 := by
  have hempty : interiorLatticePoints (lawrencePrism2 h₁ h₂) = ∅ := by
    ext u
    simp only [mem_interiorLatticePoints_iff, Set.mem_empty_iff_false, iff_false]
    intro hu
    have hsub : lawrencePrism2 h₁ h₂ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := fun p hp ↦
      ⟨⟨hp.1, hp.2.1⟩, trivial⟩
    have hint : intPairToReal u ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ := by
      have := interior_mono hsub hu
      rwa [interior_prod_eq, interior_Icc, interior_univ] at this
    rw [intPairToReal_def] at hint
    have h1 : (0 : ℤ) < u.1 := by exact_mod_cast (show (0 : ℝ) < (u.1 : ℝ) from hint.1.1)
    have h2 : u.1 < 1 := by exact_mod_cast (show (u.1 : ℝ) < 1 from hint.1.2)
    omega
  rw [interiorLatticeCard_def, hempty, Set.ncard_empty]

/-- Concrete `SetLike.GradedMonoid` instance for the Laurent section filtration of `stdSimplex2`. -/
instance instGradedMonoidLaurentStdSimplex2 :
    SetLike.GradedMonoid (fun d : ℕ ↦ laurentSectionSubmodule (stdSimplex2 d)) :=
  gradedMonoid_laurentSectionSubmodule stdSimplex2 (by simp)
    (fun d₁ d₂ ↦ (stdSimplex2_add d₁ d₂).le)

/-- Positive connectedness witness: `reducedCompCount (stdSimplex2 1) = 0`. -/
theorem reducedCompCount_stdSimplex2_one : reducedCompCount (stdSimplex2 1) = 0 :=
  reducedCompCount_of_convex (convex_stdSimplex2 1)

/-- Negative connectedness / exact two-component witness:
`reducedCompCount ({(0, 0)} ∪ {(2, 0)}) = 1`. -/
theorem reducedCompCount_twoPoints :
    reducedCompCount ({((0 : ℝ), (0 : ℝ))} ∪ {((2 : ℝ), (0 : ℝ))}) = 1 := by
  refine reducedCompCount_eq_one_of_union rfl isConnected_singleton isConnected_singleton ?_ ?_
  · rw [closure_singleton, Set.disjoint_singleton]
    norm_num
  · rw [closure_singleton, Set.disjoint_singleton]
    norm_num

private lemma reducedCompCount_sdiff_eq_zero_of_eq_inter {A B H : Set (ℝ × ℝ)}
    (hA : Convex ℝ A) (hH : Convex ℝ H)
    (heq : ∀ r ∈ A, r ∉ B ↔ r ∈ H) : reducedCompCount (A \ B) = 0 := by
  have h : A \ B = A ∩ H := Set.ext fun r ↦
    ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, (heq r ha).mp hb⟩, fun ⟨ha, hh⟩ ↦ ⟨ha, (heq r ha).mpr hh⟩⟩
  rw [h]
  exact reducedCompCount_of_convex (hA.inter hH)

/-- Positive vanishing witness: `diffReducedCompSum (stdSimplex2 1) (stdSimplex2 1) = 0`. -/
theorem diffReducedCompSum_stdSimplex2_one :
    diffReducedCompSum (stdSimplex2 1) (stdSimplex2 1) = 0 := by
  rw [diffReducedCompSum_eq_zero_iff (convex_stdSimplex2 1) (isBounded_stdSimplex2 1)
    (isBounded_stdSimplex2 1)]
  intro ⟨a, b⟩
  by_cases hdisj : Disjoint ((· + intPairToReal (a, b)) '' stdSimplex2 1) (stdSimplex2 1)
  · exact reducedCompCount_translate_sdiff_eq_zero_of_disjoint (convex_stdSimplex2 1) hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hdisj
    simp only [mem_stdSimplex2_iff, Prod.fst_add, Prod.snd_add, intPairToReal_apply,
      Nat.cast_one] at hp hq
    have ha_ge : -1 ≤ a := by exact_mod_cast (show (-1 : ℝ) ≤ (a : ℝ) by linarith)
    have ha_le : a ≤ 1 := by exact_mod_cast (show (a : ℝ) ≤ 1 by linarith)
    have hb_ge : -1 ≤ b := by exact_mod_cast (show (-1 : ℝ) ≤ (b : ℝ) by linarith)
    have hb_le : b ≤ 1 := by exact_mod_cast (show (b : ℝ) ≤ 1 by linarith)
    have hab_ge : -1 ≤ a + b := by
      exact_mod_cast (show (-1 : ℝ) ≤ ((a + b : ℤ) : ℝ) by push_cast; linarith)
    have hab_le : a + b ≤ 1 := by
      exact_mod_cast (show ((a + b : ℤ) : ℝ) ≤ 1 by push_cast; linarith)
    have htr : Convex ℝ ((· + intPairToReal (a, b)) '' stdSimplex2 1) :=
      convex_translate_right (convex_stdSimplex2 1) (intPairToReal (a, b))
    have hgtAdd : Convex ℝ {r : ℝ × ℝ | 1 < r.1 + r.2} :=
      convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear 1
    have hltFst : Convex ℝ {r : ℝ × ℝ | r.1 < 0} :=
      convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have hltSnd : Convex ℝ {r : ℝ × ℝ | r.2 < 0} :=
      convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0
    have hcases :
        (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
        (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq : ((· + intPairToReal (0, 0)) '' stdSimplex2 1) \ stdSimplex2 1 = ∅ := by
        ext r; simp
      rw [heq, reducedCompCount_empty]
    · refine reducedCompCount_sdiff_eq_zero_of_eq_inter htr hgtAdd ?_
      rintro ⟨x, y⟩ ⟨⟨x0, y0⟩, ⟨hx0, hy0, hxy0⟩, hmk⟩
      simp only [intPairToReal_apply, Int.cast_one, Int.cast_zero, Prod.mk_add_mk, add_zero,
        Prod.mk.injEq, mem_stdSimplex2_iff, Nat.cast_one, Set.mem_ofPred_eq, not_and, not_le]
        at hmk ⊢
      rcases hmk with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ h (by linarith) (by linarith), fun h _ _ ↦ h⟩
    · refine reducedCompCount_sdiff_eq_zero_of_eq_inter htr hgtAdd ?_
      rintro ⟨x, y⟩ ⟨⟨x0, y0⟩, ⟨hx0, hy0, hxy0⟩, hmk⟩
      simp only [intPairToReal_apply, Int.cast_one, Int.cast_zero, Prod.mk_add_mk, add_zero,
        Prod.mk.injEq, mem_stdSimplex2_iff, Nat.cast_one, Set.mem_ofPred_eq, not_and, not_le]
        at hmk ⊢
      rcases hmk with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ h (by linarith) (by linarith), fun h _ _ ↦ h⟩
    · refine reducedCompCount_sdiff_eq_zero_of_eq_inter htr hltFst ?_
      rintro ⟨x, y⟩ ⟨⟨x0, y0⟩, ⟨hx0, hy0, hxy0⟩, hmk⟩
      dsimp only at hx0 hy0 hxy0; norm_num at hxy0
      simp only [intPairToReal_apply, Int.cast_neg, Int.cast_one, Int.cast_zero, Prod.mk_add_mk,
        add_zero, Prod.mk.injEq, mem_stdSimplex2_iff, Nat.cast_one, Set.mem_ofPred_eq, not_and,
        not_le] at hmk ⊢
      rcases hmk with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ by by_contra hge; linarith [h (by linarith) (by linarith)],
        fun h hge _ ↦ by linarith⟩
    · refine reducedCompCount_sdiff_eq_zero_of_eq_inter htr hltSnd ?_
      rintro ⟨x, y⟩ ⟨⟨x0, y0⟩, ⟨hx0, hy0, hxy0⟩, hmk⟩
      dsimp only at hx0 hy0 hxy0; norm_num at hxy0
      simp only [intPairToReal_apply, Int.cast_neg, Int.cast_one, Int.cast_zero, Prod.mk_add_mk,
        add_zero, Prod.mk.injEq, mem_stdSimplex2_iff, Nat.cast_one, Set.mem_ofPred_eq, not_and,
        not_le] at hmk ⊢
      rcases hmk with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ by by_contra hge; linarith [h (by linarith) (by linarith)],
        fun h _ hge ↦ by linarith⟩
    · refine reducedCompCount_sdiff_eq_zero_of_eq_inter htr hltSnd ?_
      rintro ⟨x, y⟩ ⟨⟨x0, y0⟩, ⟨hx0, hy0, hxy0⟩, hmk⟩
      dsimp only at hx0 hy0 hxy0; norm_num at hxy0
      simp only [intPairToReal_apply, Int.cast_neg, Int.cast_one, Prod.mk_add_mk, Prod.mk.injEq,
        mem_stdSimplex2_iff, Nat.cast_one, Set.mem_ofPred_eq, not_and, not_le] at hmk ⊢
      rcases hmk with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ by by_contra hge; linarith [h (by linarith) (by linarith)],
        fun h _ hge ↦ by linarith⟩
    · refine reducedCompCount_sdiff_eq_zero_of_eq_inter htr hltFst ?_
      rintro ⟨x, y⟩ ⟨⟨x0, y0⟩, ⟨hx0, hy0, hxy0⟩, hmk⟩
      dsimp only at hx0 hy0 hxy0; norm_num at hxy0
      simp only [intPairToReal_apply, Int.cast_neg, Int.cast_one, Prod.mk_add_mk, Prod.mk.injEq,
        mem_stdSimplex2_iff, Nat.cast_one, Set.mem_ofPred_eq, not_and, not_le] at hmk ⊢
      rcases hmk with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ by by_contra hge; linarith [h (by linarith) (by linarith)],
        fun h hge _ ↦ by linarith⟩

/-- Non-vanishing witness for `diffReducedCompSum`: removing the central box `[1/2, 3/2] × [-1, 1]`
splits `latticeRect 2 0` into two separated intervals, giving a strictly positive sum. -/
theorem diffReducedCompSum_ne_zero_witness :
    diffReducedCompSum (latticeRect 2 0)
      (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-1 : ℝ) 1) ≠ 0 := by
  let Q : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-1 : ℝ) 1
  have hQb : Bornology.IsBounded Q :=
    (Metric.isBounded_Icc (1 / 2 : ℝ) (3 / 2)).prod (Metric.isBounded_Icc (-1 : ℝ) 1)
  rw [ne_eq, diffReducedCompSum_eq_zero_iff (convex_latticeRect 2 0)
    (isBounded_latticeRect 2 0) hQb]
  intro hall
  have h0 := hall (0, 0)
  let U : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}
  let V : Set (ℝ × ℝ) := Set.Ioc (3 / 2 : ℝ) 2 ×ˢ {(0 : ℝ)}
  have heq : ((· + intPairToReal (0, 0)) '' latticeRect 2 0) \ Q = U ∪ V := by
    ext ⟨x, y⟩
    simp only [Set.mem_sdiff, Set.mem_image, mem_latticeRect_iff, intPairToReal_apply,
      Int.cast_zero, Nat.cast_ofNat, Nat.cast_zero, Prod.exists, Prod.mk_add_mk, add_zero,
      Prod.mk.injEq, Q, Set.mem_prod, Set.mem_Icc, Set.mem_union, U, V, Set.mem_Ico, Set.mem_Ioc,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x0, y0, ⟨⟨hx0, hx2⟩, ⟨hy0, hy0'⟩⟩, rfl, rfl⟩, hnot⟩
      have hy : y0 = 0 := le_antisymm hy0' hy0
      subst hy
      have hxout : ¬((1 / 2 : ℝ) ≤ x0 ∧ x0 ≤ 3 / 2) := fun hx ↦
        hnot ⟨hx, by norm_num⟩
      rcases lt_or_ge x0 (1 / 2 : ℝ) with hlt | hge
      · exact Or.inl ⟨⟨hx0, hlt⟩, rfl⟩
      · refine Or.inr ⟨⟨?_, hx2⟩, rfl⟩
        by_contra hle
        exact hxout ⟨hge, not_lt.mp hle⟩
    · rintro (⟨⟨hx0, hlt⟩, rfl⟩ | ⟨⟨hgt, hx2⟩, rfl⟩)
      · refine ⟨⟨x, 0, ⟨⟨hx0, by linarith⟩, ⟨le_rfl, le_rfl⟩⟩, rfl, rfl⟩, ?_⟩
        rintro ⟨⟨hge, _⟩, _⟩; linarith
      · refine ⟨⟨x, 0, ⟨⟨by linarith, hx2⟩, ⟨le_rfl, le_rfl⟩⟩, rfl, rfl⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩; linarith
  have hU : IsConnected U :=
    (isConnected_Ico (by norm_num : (0 : ℝ) < 1 / 2)).prod isConnected_singleton
  have hV : IsConnected V :=
    (isConnected_Ioc (by norm_num : (3 / 2 : ℝ) < 2)).prod isConnected_singleton
  have hclU : closure U = Set.Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)} := by
    rw [closure_prod_eq, closure_Ico (by norm_num : (0 : ℝ) ≠ 1 / 2), closure_singleton]
  have hclV : closure V = Set.Icc (3 / 2 : ℝ) 2 ×ˢ {(0 : ℝ)} := by
    rw [closure_prod_eq, closure_Ioc (by norm_num : (3 / 2 : ℝ) ≠ 2), closure_singleton]
  have hUV : Disjoint U (closure V) := by
    rw [hclV, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨_, hlt⟩, _⟩ ⟨⟨hge, _⟩, _⟩
    linarith
  have hVU : Disjoint (closure U) V := by
    rw [hclU, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨_, hle⟩, _⟩ ⟨⟨hgt, _⟩, _⟩
    linarith
  have h1 := reducedCompCount_eq_one_of_union heq hU hV hUV hVU
  omega

end CanonicalPolygons

end Convex
