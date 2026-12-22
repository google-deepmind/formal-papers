module

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CombinatorialMap
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.GraphMinor.GridForcing.PlanarHalfPlane
import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
import PaperLib.Combinatorics.RibbonGraph.Contraction
import PaperLib.Combinatorics.RibbonGraph.RotationMap.Planarity
import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FinCases

/-!
# Independent-Set-Preserving Planar Triangulations and Minimum-Degree-4 Light Edges

Develops vertex dart-degrees and triangulated finite combinatorial maps on canonical
`SimpleGraph.CombMap` carriers, converts finite connected topologically planar simple graphs into
planar combinatorial maps, proves that every such graph on at least three vertices with an
independent set `I` extends to a triangulated planar combinatorial map preserving the independence
of `I` (permitting parallel edges and self-loops on vertices outside `I`), and applies integer
discharging (following the classical method of Wernicke 1904, Franklin 1922, and Lebesgue 1940) to
prove the planar minimum-degree-4 light-edge theorem: every finite nonempty topologically planar
simple graph of minimum degree at least `4` contains an edge whose endpoints both have degree at
most `7`.

All declarations are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `SimpleGraph.CombMap.dartDeg`, `SimpleGraph.CombMap.dartDeg_def`,
  `SimpleGraph.CombMap.dartDeg_apply`, `SimpleGraph.CombMap.sum_dartDeg_eq_card`,
  `SimpleGraph.CombMap.sum_dartDeg_eq_two_mul_numEdges`: vertex dart-degrees in a combinatorial map
  and the dart handshaking identity.
* `SimpleGraph.CombMap.IsTriangulated`, `SimpleGraph.CombMap.isTriangulated_def`,
  `SimpleGraph.CombMap.isTriangulated_iff`, `SimpleGraph.CombMap.IsTriangulated.φ_cubed_eq`,
  `SimpleGraph.CombMap.IsTriangulated.three_mul_numFaces_eq_two_mul_numEdges`,
  `SimpleGraph.CombMap.IsTriangulated.numEdges_add_six_eq_three_mul_card_vert`:
  combinatorial map triangulations and Euler's `3n - 6` edge count.
* `SimpleGraph.exists_planar_combMap_of_isTopologicallyPlanar`: construction of a planar
  combinatorial map on `H.Dart` realizing a finite connected topologically planar simple graph `H`.
* `SimpleGraph.exists_triangulated_planar_combMap_preserving_indepSet`: independent-preserving
  planar multigraph triangulation on `CombMap V (Fin k)`.
* `SimpleGraph.IsTopologicallyPlanar.exists_adj_degree_le_seven_of_minDegree_four`: every finite
  nonempty topologically planar simple graph with minimum degree at least `4` contains an adjacent
  pair `(u, v)` with `H.degree u ≤ 7` and `H.degree v ≤ 7`.
* `SimpleGraph.exists_triangulated_planar_combMap_cycleGraph_four`,
  `SimpleGraph.isTopologicallyPlanar_octahedronGraph`,
  `SimpleGraph.exists_adj_degree_le_seven_octahedronGraph`,
  `SimpleGraph.not_exists_adj_degree_le_seven_completeGraph_fin9`: positive triangulation,
  planar `4`-regular octahedron attainment, and non-planar sharpness witnesses.

## References

* Ákos Dúcz, Anna Gujgiczer, *Domination and packing in graphs*, arXiv:2602.18402 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

/-! ### 1. Vertex Dart-Degrees and Triangulated Combinatorial Maps -/

namespace CombMap

section DartDegAndTriangulated

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-- The vertex dart-degree of `v : V` in a combinatorial map `M : CombMap V D`: the number of
darts `d : D` whose source vertex is `v`. -/
def dartDeg (M : CombMap V D) (v : V) : ℕ :=
  (Finset.univ.filter fun d : D ↦ M.src d = v).card

/-- Definitional expansion of `SimpleGraph.CombMap.dartDeg`. -/
theorem dartDeg_def (M : CombMap V D) :
    M.dartDeg = fun v : V ↦ (Finset.univ.filter fun d : D ↦ M.src d = v).card := by
  ext v; simp [dartDeg]

/-- Evaluation of `SimpleGraph.CombMap.dartDeg` at a vertex `v`. -/
@[simp]
theorem dartDeg_apply (M : CombMap V D) (v : V) :
    M.dartDeg v = (Finset.univ.filter fun d : D ↦ M.src d = v).card := by
  simp [dartDeg]

/-- The sum of vertex dart-degrees over all vertices equals the total number of darts. -/
theorem sum_dartDeg_eq_card (M : CombMap V D) :
    ∑ v : V, M.dartDeg v = Fintype.card D := by
  simpa [dartDeg] using (Finset.card_eq_sum_card_fiberwise (f := M.src)
    (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset V))
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Dart handshaking identity: the sum of vertex dart-degrees equals `2 * M.numEdges`. -/
theorem sum_dartDeg_eq_two_mul_numEdges (M : CombMap V D) :
    ∑ v : V, M.dartDeg v = 2 * M.numEdges :=
  M.sum_dartDeg_eq_card.trans M.two_mul_numEdges.symm

/-- A combinatorial map `M : CombMap V D` is triangulated if `D` is nonempty and every face
cycle of `M.φ` has minimal period `3`. -/
def IsTriangulated (M : CombMap V D) : Prop :=
  Nonempty D ∧ ∀ d : D, Function.minimalPeriod M.φ d = 3

/-- Definitional expansion of `SimpleGraph.CombMap.IsTriangulated`. -/
theorem isTriangulated_def (M : CombMap V D) :
    M.IsTriangulated = (Nonempty D ∧ ∀ d : D, Function.minimalPeriod M.φ d = 3) := by
  rfl

/-- Logical characterization of `SimpleGraph.CombMap.IsTriangulated`. -/
@[simp, grind =]
theorem isTriangulated_iff (M : CombMap V D) :
    M.IsTriangulated ↔ Nonempty D ∧ ∀ d : D, Function.minimalPeriod M.φ d = 3 := by
  rw [isTriangulated_def]

/-- In a triangulated combinatorial map `M`, applying `M.φ` three times fixes every dart. -/
theorem IsTriangulated.φ_cubed_eq {M : CombMap V D} (hT : M.IsTriangulated) (d : D) :
    M.φ (M.φ (M.φ d)) = d := by
  have hfix : (M.φ ^ Function.minimalPeriod M.φ d) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.φ) (x := d)
  rw [((isTriangulated_iff M).mp hT).2 d] at hfix
  simpa only [pow_succ, pow_zero, Perm.one_apply, Perm.mul_apply] using hfix

private lemma face_lower_bound_of_min_len (M : CombMap V D) (hiso : M.numIsolated = 0)
    (k : ℕ) (hlen : ∀ d : D, k ≤ Function.minimalPeriod M.φ d) :
    k * M.numFaces ≤ 2 * M.numEdges := by
  classical
  let _ : Finite M.Face := Finite.of_surjective M.faceOf Quotient.mk_surjective
  let _ : Fintype M.Face := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise (f := M.faceOf)
    (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset M.Face))
    (fun _ _ ↦ Finset.mem_univ _)
  have hle : ∑ _f : M.Face, k ≤
      ∑ f : M.Face, (Finset.univ.filter fun d : D ↦ M.faceOf d = f).card := by
    refine Finset.sum_le_sum fun f _ ↦ ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    set m := Function.minimalPeriod M.φ d
    have hinj : Function.Injective (fun i : Fin m ↦ (M.φ ^ i.val) d) := fun i j hij ↦
      Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
        (by simpa only [Perm.coe_pow] using hij))
    let img : Finset D := Finset.univ.image (fun i : Fin m ↦ (M.φ ^ i.val) d)
    have hsub : img ⊆ Finset.univ.filter fun x : D ↦ M.faceOf x = M.faceOf d := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Quotient.sound (Perm.SameCycle.symm ⟨i.val, by rw [zpow_natCast]⟩)⟩
    have hcard_img : img.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (hlen d).trans (by change m ≤ _; rw [← hcard_img]; exact Finset.card_le_card hsub)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← hsum, Finset.card_univ,
    ← M.two_mul_numEdges, ← M.numFaces_eq_card_face hiso] at hle
  exact hle

private lemma face_upper_bound_of_max_len (M : CombMap V D) (hiso : M.numIsolated = 0)
    (k : ℕ) (hlen : ∀ d : D, Function.minimalPeriod M.φ d ≤ k) :
    2 * M.numEdges ≤ k * M.numFaces := by
  classical
  let _ : Finite M.Face := Finite.of_surjective M.faceOf Quotient.mk_surjective
  let _ : Fintype M.Face := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise (f := M.faceOf)
    (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset M.Face))
    (fun _ _ ↦ Finset.mem_univ _)
  have hle : ∑ f : M.Face, (Finset.univ.filter fun d : D ↦ M.faceOf d = f).card ≤
      ∑ _f : M.Face, k := by
    refine Finset.sum_le_sum fun f _ ↦ ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    set m := Function.minimalPeriod M.φ d
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
      (M.φ.injective.mem_periodicPts d)
    let img : Finset D := (Finset.range m).image (fun i ↦ (M.φ ^ i) d)
    have hsub : (Finset.univ.filter fun x : D ↦ M.faceOf x = M.faceOf d) ⊆ img := by
      intro x hx
      obtain ⟨r, rfl⟩ :=
        (Perm.SameCycle.symm (Quotient.exact (Finset.mem_filter.mp hx).2)).exists_nat_pow_eq
      refine Finset.mem_image.mpr ⟨r % m, Finset.mem_range.mpr (Nat.mod_lt r hm_pos), ?_⟩
      simpa only [Perm.coe_pow] using
        Function.iterate_mod_minimalPeriod_eq (f := M.φ) (x := d) (n := r)
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]; exact hlen d))
  rw [← hsum, Finset.card_univ, ← M.two_mul_numEdges, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm _ k, ← M.numFaces_eq_card_face hiso] at hle
  exact hle

/-- In a triangulated combinatorial map `M` with no isolated vertices, `3 * M.numFaces =
2 * M.numEdges`. -/
theorem IsTriangulated.three_mul_numFaces_eq_two_mul_numEdges {M : CombMap V D}
    (hT : M.IsTriangulated) (hiso : M.numIsolated = 0) :
    3 * M.numFaces = 2 * M.numEdges := by
  have hT' := (isTriangulated_iff M).mp hT
  exact le_antisymm (face_lower_bound_of_min_len M hiso 3 fun d ↦ (hT'.2 d).symm.le)
    (face_upper_bound_of_max_len M hiso 3 fun d ↦ (hT'.2 d).le)

/-- In a connected planar triangulated combinatorial map `M` with no isolated vertices, Euler's
formula yields `M.numEdges + 6 = 3 * Fintype.card V`. -/
theorem IsTriangulated.numEdges_add_six_eq_three_mul_card_vert {M : CombMap V D}
    (hplan : M.IsPlanar) (hT : M.IsTriangulated) (hiso : M.numIsolated = 0)
    (hconn : M.toSimpleGraph.Connected) :
    M.numEdges + 6 = 3 * Fintype.card V := by
  have heu := hplan
  rw [M.isPlanar_iff, M.eulerChar_def, M.numComps_eq_one_of_connected hconn] at heu
  have h3F := hT.three_mul_numFaces_eq_two_mul_numEdges hiso
  omega

end DartDegAndTriangulated

end CombMap

/-! ### 2. Planar Combinatorial Maps from Topological Planarity -/

section PlanarCombMap

private lemma exists_adj_of_connected_two_le {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    ∃ w : V, H.Adj v w := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hvw _ => exact ⟨w, hvw⟩

private lemma exists_planar_combMap_exact_src {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hcard : 2 ≤ Fintype.card V) (hplan : H.IsTopologicallyPlanar) :
    ∃ M : CombMap V H.Dart, M.IsPlanar ∧ M.toSimpleGraph = H ∧ M.numIsolated = 0 ∧
      (∀ v : V, M.dartDeg v = H.degree v) ∧
      (∀ d : H.Dart, M.src d = d.fst ∧ M.tgt d = d.snd) := by
  have hadj : ∀ v : V, ∃ w : V, H.Adj v w := exists_adj_of_connected_two_le hconn hcard
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := hadj v₀
  have hneD : Nonempty H.Dart := ⟨⟨(v₀, w₀), hw₀⟩⟩
  obtain ⟨ρ, hρ, heul⟩ :=
    exists_planar_rotation_of_graphGenus_eq_zero hconn hneD hplan.graphGenus_eq_zero
  let M : CombMap V H.Dart :=
    { α := dartSymmPerm H
      α_invol := fun d ↦ by simp [dartSymmPerm_apply]
      α_ne := fun d ↦ dartSymmPerm_ne H d
      σ := ρ
      src := fun d ↦ d.fst
      src_σ := fun d ↦ hρ.fst_apply d
      σ_trans := fun d₁ d₂ h ↦ ((hρ d₁ d₂).mpr h).exists_nat_pow_eq }
  have hM_tgt : ∀ d : H.Dart, M.tgt d = d.snd := fun d ↦ by
    change M.src (M.α d) = d.snd; simp [M, dartSymmPerm_apply]
  have hM_graph : M.toSimpleGraph = H := by
    ext u v; rw [M.toSimpleGraph_adj]
    refine ⟨fun ⟨_, d, hu, hv⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ⟨(u, v), huv⟩, rfl, rfl⟩⟩
    rw [hM_tgt] at hv
    have hd := d.adj; rwa [show d.fst = u from hu, hv] at hd
  have hM_iso : M.numIsolated = 0 := M.numIsolated_eq_zero_of_forall fun v ↦ by
    obtain ⟨w, hw⟩ := hadj v; exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hM_deg : ∀ v : V, M.dartDeg v = H.degree v := fun v ↦ by
    rw [M.dartDeg_apply, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (H.mem_neighborFinset v d.snd).mpr
        ((show d.fst = v from (Finset.mem_filter.mp hd).2) ▸ d.adj))
      (fun d₁ hd₁ d₂ hd₂ h ↦ Dart.ext _ _
        (Prod.ext ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) h))
      (fun w hw ↦ ⟨⟨(v, w), (H.mem_neighborFinset v w).mp hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hM_conn : M.toSimpleGraph.Connected := by rwa [hM_graph]
  have hM_V : orbitCount ρ = Fintype.card V := by
    have hsc : ∀ d₁ d₂ : H.Dart, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := hρ
    let e : Quotient (SameCycle.setoid ρ) ≃ V :=
      { toFun := Quotient.lift (fun d : H.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
        invFun := fun v ↦ ⟦⟨(v, (hadj v).choose), (hadj v).choose_spec⟩⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
        right_inv := fun _ ↦ rfl }
    rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card]
  have hM_E : involutionEdgeCount (dartSymmPerm H) = M.numEdges := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm H)
    have h2 := M.two_mul_numEdges
    omega
  have hM_F : orbitCount (dartSymmPerm H * ρ) = M.numFaces := by
    classical
    let _ : Finite M.Face := Finite.of_surjective M.faceOf Quotient.mk_surjective
    let _ : Fintype M.Face := Fintype.ofFinite _
    rw [M.numFaces_eq_card_face hM_iso, orbitCount_mul_comm, orbitCount_def,
      ← Nat.card_eq_fintype_card (α := M.Face)]
    rfl
  have hM_plan : M.IsPlanar := by
    rw [M.isPlanar_iff, M.eulerChar_def, M.numComps_eq_one_of_connected hM_conn]
    rw [dartEulerChar_def, hM_V, hM_E, hM_F] at heul
    omega
  exact ⟨M, hM_plan, hM_graph, hM_iso, hM_deg, fun d ↦ ⟨rfl, hM_tgt d⟩⟩

/-- Every finite connected topologically planar simple graph `H` on at least two vertices admits a
planar combinatorial map `M : CombMap V H.Dart` with no isolated vertices, underlying simple graph
`H`, and vertex dart-degrees equal to `H.degree`. -/
theorem exists_planar_combMap_of_isTopologicallyPlanar {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected) (hcard : 2 ≤ Fintype.card V)
    (hplan : H.IsTopologicallyPlanar) :
    ∃ M : CombMap V H.Dart, M.IsPlanar ∧ M.toSimpleGraph = H ∧ M.numIsolated = 0 ∧
      ∀ v : V, M.dartDeg v = H.degree v := by
  obtain ⟨M, hp, hg, hi, hd, _⟩ := exists_planar_combMap_exact_src hconn hcard hplan
  exact ⟨M, hp, hg, hi, hd⟩

end PlanarCombMap

/-! ### 3. Independent-Set-Preserving Planar Triangulation -/

section IndependentTriangulation

private def spliceTwo {D : Type*} [DecidableEq D] (f : Perm D) {a₁ a₂ : D} (hne : a₁ ≠ a₂) :
    Perm (D ⊕ Bool) where
  toFun
    | .inl y => if y = a₁ then .inr true else if y = a₂ then .inr false else .inl (f y)
    | .inr true => .inl (f a₁)
    | .inr false => .inl (f a₂)
  invFun
    | .inl y => if y = f a₁ then .inr true else if y = f a₂ then .inr false else .inl (f.symm y)
    | .inr true => .inl a₁
    | .inr false => .inl a₂
  left_inv := by
    have hne' : f a₁ ≠ f a₂ := fun h ↦ hne (f.injective h)
    rintro (y | b)
    · by_cases h1 : y = a₁
      · subst h1; simp
      · by_cases h2 : y = a₂
        · subst h2; simp [hne.symm]
        · have hf1 : f y ≠ f a₁ := fun h ↦ h1 (f.injective h)
          have hf2 : f y ≠ f a₂ := fun h ↦ h2 (f.injective h)
          simp [h1, h2, hf1, hf2]
    · cases b
      · simp [hne'.symm]
      · simp
  right_inv := by
    have hne' : f a₁ ≠ f a₂ := fun h ↦ hne (f.injective h)
    rintro (y | b)
    · by_cases h1 : y = f a₁
      · subst h1; simp
      · by_cases h2 : y = f a₂
        · subst h2; simp [hne'.symm]
        · have hf1 : f.symm y ≠ a₁ := fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply])
          have hf2 : f.symm y ≠ a₂ := fun h ↦ h2 (by rw [← h, Equiv.apply_symm_apply])
          simp [h1, h2, hf1, hf2]
    · cases b
      · simp [hne.symm]
      · simp

private lemma spliceTwo_sameCycle {D : Type*} [DecidableEq D] (f : Perm D) {a₁ a₂ : D}
    (hne : a₁ ≠ a₂) :
    (∀ x y : D, f.SameCycle x y → (spliceTwo f hne).SameCycle (.inl x) (.inl y)) ∧
    (spliceTwo f hne).SameCycle (.inl a₁) (.inr true) ∧
    (spliceTwo f hne).SameCycle (.inl a₂) (.inr false) := by
  let g := spliceTwo f hne
  have hstep : ∀ x : D, g.SameCycle (.inl x) (.inl (f x)) := fun x ↦ by
    by_cases h1 : x = a₁
    · subst x; refine ⟨2, ?_⟩; change g (g (.inl a₁)) = .inl (f a₁); simp [g, spliceTwo]
    · by_cases h2 : x = a₂
      · subst x; refine ⟨2, ?_⟩
        change g (g (.inl a₂)) = .inl (f a₂); simp [g, spliceTwo, hne.symm]
      · refine ⟨1, ?_⟩; change g (.inl x) = .inl (f x); simp [g, spliceTwo, h1, h2]
  have hpow : ∀ (x : D) (k : ℤ), g.SameCycle (.inl x) (.inl ((f ^ k) x)) := fun x k ↦ by
    induction k using Int.induction_on with
    | zero => exact Perm.SameCycle.rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact ih.trans (hstep _)
    | pred n ih =>
      have h1 := hstep ((f ^ (-((n : ℤ) + 1))) x)
      have h2 : f ((f ^ (-((n : ℤ) + 1))) x) = (f ^ (-(n : ℤ))) x := by
        change (f ^ (1 : ℤ) * f ^ (-((n : ℤ) + 1))) x = (f ^ (-(n : ℤ))) x
        rw [← zpow_add]; congr 2; omega
      rw [h2] at h1
      rw [show -(n : ℤ) - 1 = -((n : ℤ) + 1) by omega]
      exact ih.trans h1.symm
  exact ⟨fun x y ⟨k, hk⟩ ↦ hk ▸ hpow x k,
    ⟨1, by change g (.inl a₁) = .inr true; simp [g, spliceTwo]⟩,
    ⟨1, by change g (.inl a₂) = .inr false; simp [g, spliceTwo, hne.symm]⟩⟩

private def chordSwapAlpha {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (M : CombMap V D) : Perm (D ⊕ Bool) where
  toFun
    | .inl d => .inl (M.α d)
    | .inr b => .inr (!b)
  invFun
    | .inl d => .inl (M.α d)
    | .inr b => .inr (!b)
  left_inv := by rintro (d | (_ | _)) <;> simp [M.α_invol]
  right_inv := by rintro (d | (_ | _)) <;> simp [M.α_invol]

private lemma chordSwapAlpha_invol {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    [DecidableEq D] (M : CombMap V D) (x : D ⊕ Bool) :
    chordSwapAlpha M (chordSwapAlpha M x) = x := by
  rcases x with d | (_ | _) <;> simp [chordSwapAlpha, M.α_invol]

private lemma chordSwapAlpha_ne {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    [DecidableEq D] (M : CombMap V D) (x : D ⊕ Bool) :
    chordSwapAlpha M x ≠ x := by
  rcases x with d | (_ | _) <;> simp [chordSwapAlpha, M.α_ne]

private lemma φ_iterate_inj_of_lt_minimalPeriod {D : Type*} (φ : Perm D) (d : D) {i j : ℕ}
    (hi : i < Function.minimalPeriod φ d) (hj : j < Function.minimalPeriod φ d)
    (h : (φ ^ i) d = (φ ^ j) d) : i = j :=
  Function.iterate_injOn_Iio_minimalPeriod hi hj (by simpa only [Perm.coe_pow] using h)

private lemma φ_last_apply {D : Type*} (φ : Perm D) (d : D)
    (hm : 1 ≤ Function.minimalPeriod φ d) :
    φ ((φ ^ (Function.minimalPeriod φ d - 1)) d) = d := by
  have h1 : φ ((φ ^ (Function.minimalPeriod φ d - 1)) d) =
      (φ ^ (Function.minimalPeriod φ d - 1 + 1)) d := by rw [pow_succ', Perm.mul_apply]
  rw [h1, Nat.sub_add_cancel hm]
  simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := φ) (x := d)

private lemma three_le_minimalPeriod_of_simple {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [Fintype H.Dart] (hconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    (M : CombMap V H.Dart)
    (hsrc : ∀ d : H.Dart, M.src d = d.fst) (htgt : ∀ d : H.Dart, M.tgt d = d.snd)
    (d : H.Dart) :
    3 ≤ Function.minimalPeriod M.φ d := by
  have h1 : Function.minimalPeriod M.φ d ≠ 1 := fun hp1 ↦ by
    have hfix : (M.φ ^ Function.minimalPeriod M.φ d) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.φ) (x := d)
    rw [hp1, pow_one] at hfix
    have hs := congrArg M.src hfix
    rw [M.src_φ, hsrc, htgt] at hs
    exact d.adj.ne hs.symm
  have h2 : Function.minimalPeriod M.φ d ≠ 2 := fun hp2 ↦ by
    have hfix : (M.φ ^ Function.minimalPeriod M.φ d) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.φ) (x := d)
    rw [hp2, pow_two, Perm.mul_apply] at hfix
    set d₁ := M.φ d
    have hfst1 : d₁.fst = d.snd := by rw [← hsrc d₁, M.src_φ, htgt]
    have hsnd1 : d₁.snd = d.fst := by rw [← htgt d₁, ← M.src_φ, hfix, hsrc]
    have hd1_eq : d₁ = d.symm := Dart.ext _ _ (Prod.ext hfst1 hsnd1)
    have hd_symm_eq : M.α d = d.symm := Dart.ext _ _ (Prod.ext
      (by change (M.α d).fst = d.snd; rw [← hsrc, M.src_α, htgt])
      (by change (M.α d).snd = d.fst; rw [← htgt, M.tgt_α, hsrc]))
    have hσ_fix_symm : M.σ d.symm = d.symm := by
      calc M.σ d.symm = M.σ (M.α d) := by rw [hd_symm_eq]
        _ = M.φ d := rfl
        _ = d.symm := hd1_eq
    have hσ_fix_d : M.σ d = d := by
      calc M.σ d = M.φ (M.α d) := (M.φ_α d).symm
        _ = M.φ d₁ := by rw [hd_symm_eq, ← hd1_eq]
        _ = d := hfix
    have hN1 : ∀ w : V, H.Adj d.fst w → w = d.snd := fun w hw ↦
      congrArg (fun z : H.Dart ↦ z.snd)
        ((M.sameCycle_σ_iff.mpr ((hsrc ⟨(d.fst, w), hw⟩).trans (hsrc d).symm)).eq_of_right
          hσ_fix_d)
    have hN2 : ∀ w : V, H.Adj d.snd w → w = d.fst := fun w hw ↦
      congrArg (fun z : H.Dart ↦ z.snd)
        ((M.sameCycle_σ_iff.mpr ((hsrc ⟨(d.snd, w), hw⟩).trans (hsrc d.symm).symm)).eq_of_right
          hσ_fix_symm)
    have hV_sub : ∀ v : V, v = d.fst ∨ v = d.snd := fun v ↦ by
      obtain ⟨p⟩ := hconn.preconnected d.fst v
      have hwalk : ∀ (u w : V) (_ : H.Walk u w), (u = d.fst ∨ u = d.snd) →
          w = d.fst ∨ w = d.snd := fun u w p hu ↦ by
        induction p with
        | nil => exact hu
        | @cons x y _ hxy _ ih' =>
          exact ih' (hu.elim (fun hx ↦ Or.inr (hN1 y (hx ▸ hxy)))
            (fun hx ↦ Or.inl (hN2 y (hx ▸ hxy))))
      exact hwalk d.fst v p (Or.inl rfl)
    have hsub : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := fun v _ ↦ by
      rcases hV_sub v with rfl | rfl <;> simp
    have hcard_le : Fintype.card V ≤ 2 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hm_pos : 0 < Function.minimalPeriod M.φ d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (M.φ.injective.mem_periodicPts d)
  omega

private lemma exists_non_indep_chord_in_face {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D) (I : Set V)
    (hnoI : ∀ d : D, ¬ (M.src d ∈ I ∧ M.tgt d ∈ I))
    {d : D} (hd : 4 ≤ Function.minimalPeriod M.φ d) :
    ∃ d₀ : D, M.φ.SameCycle d d₀ ∧ 4 ≤ Function.minimalPeriod M.φ d₀ ∧
      M.src d₀ ∉ I ∧ M.src (M.φ (M.φ d₀)) ∉ I := by
  by_cases hall : ∀ x : D, M.φ.SameCycle d x → M.src x ∉ I
  · exact ⟨d, Perm.SameCycle.rfl, hd, hall d Perm.SameCycle.rfl,
      hall _ (Perm.SameCycle.rfl.apply_right.apply_right)⟩
  · push Not at hall
    obtain ⟨x, hdx, hxI⟩ := hall
    let d₀ := M.φ⁻¹ x
    have hxd₀ : M.φ d₀ = x := M.φ.apply_symm_apply x
    have hdd₀ : M.φ.SameCycle d d₀ := hdx.trans (Perm.SameCycle.symm ⟨1, hxd₀⟩)
    refine ⟨d₀, hdd₀, by rwa [← hdd₀.minimalPeriod_eq], fun h0 ↦ ?_, fun h2 ↦ ?_⟩
    · exact hnoI d₀ ⟨h0, by rwa [← M.src_φ, hxd₀]⟩
    · rw [hxd₀, M.src_φ] at h2; exact hnoI x ⟨hxI, h2⟩

private lemma minimalPeriod_eq_three_of_cycle {α : Type*} {σ : Perm α} {x y z : α}
    (hxy : σ x = y) (hyz : σ y = z) (hzx : σ z = x) (hne : x ≠ y) :
    Function.minimalPeriod σ x = 3 := by
  have hper : Function.IsPeriodicPt σ 3 x := by change σ (σ (σ x)) = x; rw [hxy, hyz, hzx]
  have hdvd : Function.minimalPeriod σ x ∣ 3 := hper.minimalPeriod_dvd
  have hne1 : Function.minimalPeriod σ x ≠ 1 := fun h1 ↦ by
    have hfix : (σ ^ Function.minimalPeriod σ x) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    rw [h1, pow_one] at hfix
    exact hne (hfix.symm.trans hxy)
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hle : Function.minimalPeriod σ x ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Function.minimalPeriod σ x = 2 ∨ Function.minimalPeriod σ x = 3) with h2 | h3
  · exfalso; rw [h2] at hdvd; omega
  · exact h3

private noncomputable def insertFaceChord {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    [DecidableEq D] (M : CombMap V D) (d₀ : D) (hd : 4 ≤ Function.minimalPeriod M.φ d₀) :
    CombMap V (D ⊕ Bool) :=
  let d₁ := M.φ d₀
  let d_last := (M.φ ^ (Function.minimalPeriod M.φ d₀ - 1)) d₀
  let x₁ := M.α d₁
  let x₂ := M.α d_last
  let hne_d : d₁ ≠ d_last := fun h ↦ by
    have h1 : (M.φ ^ 1) d₀ = d₁ := by rw [pow_one]
    have heq := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (by omega) (by omega) (h1.trans h)
    omega
  let hne_x : x₁ ≠ x₂ := fun h ↦ hne_d (M.α.injective h)
  { α := chordSwapAlpha M
    α_invol := chordSwapAlpha_invol M
    α_ne := chordSwapAlpha_ne M
    σ := spliceTwo M.σ hne_x
    src := Sum.elim M.src fun b ↦ if b then M.src (M.φ (M.φ d₀)) else M.src d₀
    src_σ := by
      have hsrc_x1 : M.src (M.φ (M.φ d₀)) = M.src x₁ := by
        rw [M.src_φ, ← M.src_α]
      have hsrc_x2 : M.src d₀ = M.src x₂ := by
        rw [← φ_last_apply M.φ d₀ (by omega), M.src_φ, ← M.src_α]
      rintro (y | b)
      · by_cases hy1 : y = x₁
        · subst hy1; simp [spliceTwo, hsrc_x1]
        · by_cases hy2 : y = x₂
          · subst hy2; simp [spliceTwo, hne_x.symm, hsrc_x2]
          · simp [spliceTwo, hy1, hy2, M.src_σ]
      · cases b
        · change M.src (M.σ x₂) = M.src d₀
          rw [M.src_σ, hsrc_x2]
        · change M.src (M.σ x₁) = M.src (M.φ (M.φ d₀))
          rw [M.src_σ, hsrc_x1]
    σ_trans := by
      let g := spliceTwo M.σ hne_x
      have hsc_all := spliceTwo_sameCycle M.σ hne_x
      have hsrc_true : M.src (M.φ (M.φ d₀)) = M.src x₁ := by rw [M.src_φ, ← M.src_α]
      have hsrc_false : M.src d₀ = M.src x₂ := by
        rw [← φ_last_apply M.φ d₀ (by omega), M.src_φ, ← M.src_α]
      intro a b hab
      have hs : g.SameCycle a b := by
        rcases a with y₁ | b₁ <;> rcases b with y₂ | b₂
        · exact hsc_all.1 y₁ y₂ (M.sameCycle_σ_iff.mpr hab)
        · cases b₂
          · have hy : M.src y₁ = M.src x₂ := hab.trans hsrc_false
            exact (hsc_all.1 y₁ x₂ (M.sameCycle_σ_iff.mpr hy)).trans hsc_all.2.2
          · have hy : M.src y₁ = M.src x₁ := hab.trans hsrc_true
            exact (hsc_all.1 y₁ x₁ (M.sameCycle_σ_iff.mpr hy)).trans hsc_all.2.1
        · cases b₁
          · have hy : M.src x₂ = M.src y₂ := hsrc_false.symm.trans hab
            exact hsc_all.2.2.symm.trans (hsc_all.1 x₂ y₂ (M.sameCycle_σ_iff.mpr hy))
          · have hy : M.src x₁ = M.src y₂ := hsrc_true.symm.trans hab
            exact hsc_all.2.1.symm.trans (hsc_all.1 x₁ y₂ (M.sameCycle_σ_iff.mpr hy))
        · cases b₁ <;> cases b₂
          · exact Perm.SameCycle.rfl
          · have hy : M.src x₂ = M.src x₁ := hsrc_false.symm.trans (hab.trans hsrc_true)
            exact hsc_all.2.2.symm.trans
              ((hsc_all.1 x₂ x₁ (M.sameCycle_σ_iff.mpr hy)).trans hsc_all.2.1)
          · have hy : M.src x₁ = M.src x₂ := hsrc_true.symm.trans (hab.trans hsrc_false)
            exact hsc_all.2.1.symm.trans
              ((hsc_all.1 x₁ x₂ (M.sameCycle_σ_iff.mpr hy)).trans hsc_all.2.2)
          · exact Perm.SameCycle.rfl
      exact hs.exists_nat_pow_eq }

private lemma insertFaceChord_φ_apply {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    [DecidableEq D] (M : CombMap V D) (d₀ : D) (hd : 4 ≤ Function.minimalPeriod M.φ d₀) :
    let d₁ := M.φ d₀
    let d_last := (M.φ ^ (Function.minimalPeriod M.φ d₀ - 1)) d₀
    let M' := insertFaceChord M d₀ hd
    M'.φ (.inl d₁) = .inr true ∧
      M'.φ (.inr true) = .inl d₀ ∧
      M'.φ (.inl d_last) = .inr false ∧
      M'.φ (.inr false) = .inl (M.φ (M.φ d₀)) ∧
      (∀ d : D, d ≠ d₁ → d ≠ d_last → M'.φ (.inl d) = .inl (M.φ d)) := by
  dsimp only
  set d₁ := M.φ d₀
  set d_last := (M.φ ^ (Function.minimalPeriod M.φ d₀ - 1)) d₀
  set M' := insertFaceChord M d₀ hd
  have hne_d : d₁ ≠ d_last := fun h ↦ by
    have h1 : (M.φ ^ 1) d₀ = d₁ := by rw [pow_one]
    have heq := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (by omega) (by omega) (h1.trans h)
    omega
  have hne_x : M.α d₁ ≠ M.α d_last := fun h ↦ hne_d (M.α.injective h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change spliceTwo M.σ hne_x (.inl (M.α d₁)) = .inr true; simp [spliceTwo]
  · change spliceTwo M.σ hne_x (.inr false) = .inl d₀
    simp only [spliceTwo, Equiv.coe_fn_mk]
    rw [← M.φ_apply, φ_last_apply M.φ d₀ (by omega)]
  · change spliceTwo M.σ hne_x (.inl (M.α d_last)) = .inr false
    simp [spliceTwo, hne_x.symm]
  · change spliceTwo M.σ hne_x (.inr true) = .inl (M.φ (M.φ d₀))
    simp only [spliceTwo, Equiv.coe_fn_mk, ← M.φ_apply, d₁]
  · intro d hd1 hdl
    have hnx1 : M.α d ≠ M.α d₁ := fun h ↦ hd1 (M.α.injective h)
    have hnx2 : M.α d ≠ M.α d_last := fun h ↦ hdl (M.α.injective h)
    change spliceTwo M.σ hne_x (.inl (M.α d)) = .inl (M.φ d)
    simp [spliceTwo, hnx1, hnx2, M.φ_apply]

private lemma insertFaceChord_step {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D) (d₀ : D)
    (hd : 4 ≤ Function.minimalPeriod M.φ d₀) (hlen : ∀ d : D, 3 ≤ Function.minimalPeriod M.φ d)
    (hiso : M.numIsolated = 0) :
    let M' := insertFaceChord M d₀ hd
    M'.numIsolated = 0 ∧
      M'.numEdges = M.numEdges + 1 ∧
      M'.numFaces = M.numFaces + 1 ∧
      (∀ x : D ⊕ Bool, 3 ≤ Function.minimalPeriod M'.φ x) := by
  dsimp only
  set m := Function.minimalPeriod M.φ d₀
  set d₁ := M.φ d₀
  set d_last := (M.φ ^ (m - 1)) d₀
  set M' := insertFaceChord M d₀ hd
  obtain ⟨hφ_d1, hφ_t, hφ_last, hφ_f, hφ_other⟩ := insertFaceChord_φ_apply M d₀ hd
  have hne01 : d₀ ≠ d₁ := fun h ↦ by
    have h0 : (M.φ ^ 0) d₀ = d₀ := rfl
    have h1 : (M.φ ^ 1) d₀ = d₁ := by rw [pow_one]
    have := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (i := 0) (j := 1) (by omega) (by omega)
      (h0.trans (h.trans h1.symm))
    omega
  have hne0last : d₀ ≠ d_last := fun h ↦ by
    have h0 : (M.φ ^ 0) d₀ = d₀ := rfl
    have := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (i := 0) (j := m - 1) (by omega) (by omega)
      (h0.trans h)
    omega
  have hφ_d0 : M'.φ (.inl d₀) = .inl d₁ := hφ_other d₀ hne01 hne0last
  have hiso' : M'.numIsolated = 0 := M'.numIsolated_eq_zero_of_forall fun v ↦ by
    have hne_iso : ¬ ∀ d : D, M.src d ≠ v := fun hall ↦ by
      have hpos : 0 < M.numIsolated :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
      omega
    push Not at hne_iso; obtain ⟨d, rfl⟩ := hne_iso; exact ⟨.inl d, rfl⟩
  have hE' : M'.numEdges = M.numEdges + 1 := by
    have h1 := M'.two_mul_numEdges; have h2 := M.two_mul_numEdges
    rw [Fintype.card_sum, Fintype.card_bool] at h1; omega
  have hper_true : Function.minimalPeriod M'.φ (.inr true) = 3 :=
    minimalPeriod_eq_three_of_cycle hφ_t hφ_d0 hφ_d1 Sum.inr_ne_inl
  have hper_d0 : Function.minimalPeriod M'.φ (.inl d₀) = 3 :=
    minimalPeriod_eq_three_of_cycle hφ_d0 hφ_d1 hφ_t (Sum.inl_injective.ne hne01)
  have hper_d1 : Function.minimalPeriod M'.φ (.inl d₁) = 3 :=
    minimalPeriod_eq_three_of_cycle hφ_d1 hφ_t hφ_d0 Sum.inl_ne_inr
  have hpow_arc : ∀ k : ℕ, 2 + k ≤ m - 1 →
      (M'.φ ^ (k + 1)) (.inr false) = .inl ((M.φ ^ (2 + k)) d₀) := fun k hk ↦ by
    induction k with
    | zero => rw [zero_add, pow_one, add_zero, hφ_f, pow_two, Perm.mul_apply]
    | succ k ih =>
      have hk' : 2 + k < m := by omega
      have hne1 : (M.φ ^ (2 + k)) d₀ ≠ d₁ := fun h ↦ by
        have h1' : (M.φ ^ 1) d₀ = d₁ := by rw [pow_one]
        have := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (i := 2 + k) (j := 1) hk' (by omega)
          (h.trans h1'.symm)
        omega
      have hne2 : (M.φ ^ (2 + k)) d₀ ≠ d_last := fun h ↦ by
        have hlast_eq : (M.φ ^ (m - 1)) d₀ = d_last := rfl
        have heq := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (i := 2 + k) (j := m - 1) hk'
          (by omega) (h.trans hlast_eq.symm)
        omega
      rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ', Perm.mul_apply, ih (by omega),
        hφ_other _ hne1 hne2, ← Perm.mul_apply, ← pow_succ', show 2 + k + 1 = 2 + (k + 1) by omega]
  have hpow_last : (M'.φ ^ (m - 2)) (.inr false) = .inl d_last := by
    rw [show m - 2 = (m - 3) + 1 by omega]
    have ha := hpow_arc (m - 3) (by omega)
    rwa [show 2 + (m - 3) = m - 1 by omega] at ha
  have hper_false_pt : Function.IsPeriodicPt M'.φ (m - 1) (.inr false) := by
    change (M'.φ ^ (m - 1)) (.inr false) = .inr false
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ', Perm.mul_apply, hpow_last, hφ_last]
  have hper_false : Function.minimalPeriod M'.φ (.inr false) = m - 1 := by
    have hm1_pos : 0 < m - 1 := by omega
    refine Nat.dvd_antisymm hper_false_pt.minimalPeriod_dvd ?_
    by_contra hndvd
    set p := Function.minimalPeriod M'.φ (.inr false)
    have hp_pos : 0 < p :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨m - 1, hm1_pos, hper_false_pt⟩
    have hp_lt : p < m - 1 := lt_of_le_of_ne (Nat.le_of_dvd hm1_pos hper_false_pt.minimalPeriod_dvd)
      (fun hpeq ↦ hndvd (hpeq ▸ dvd_rfl))
    have hp_fix : (M'.φ ^ p) (.inr false) = .inr false := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M'.φ) (x := .inr false)
    rcases Nat.eq_zero_or_pos (p - 1) with hp1 | hp1
    · rw [show p = 1 by omega, pow_one, hφ_f] at hp_fix
      exact Sum.inl_ne_inr hp_fix
    · have hp_arc := hpow_arc (p - 1) (by omega)
      rw [show p - 1 + 1 = p by omega, hp_fix] at hp_arc
      exact Sum.inr_ne_inl hp_arc
  have hpow_other : ∀ {d : D}, ¬ M.φ.SameCycle d₀ d →
      ∀ n : ℕ, (M'.φ ^ n) (.inl d) = .inl ((M.φ ^ n) d) := by
    intro d hnot n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : (M.φ ^ n) d ≠ d₁ := fun heq ↦ by
        have hsc1 : M.φ.SameCycle d d₁ := ⟨n, by rw [zpow_natCast]; exact heq⟩
        have hsc0 : M.φ.SameCycle d₀ d₁ := ⟨1, rfl⟩
        exact hnot (hsc0.trans hsc1.symm)
      have h2 : (M.φ ^ n) d ≠ d_last := fun heq ↦ by
        have hsc1 : M.φ.SameCycle d d_last := ⟨n, by rw [zpow_natCast]; exact heq⟩
        have hsc0 : M.φ.SameCycle d₀ d_last := ⟨(m - 1 : ℕ), by rw [zpow_natCast]⟩
        exact hnot (hsc0.trans hsc1.symm)
      rw [pow_succ', Perm.mul_apply, ih, hφ_other _ h1 h2, ← Perm.mul_apply, ← pow_succ']
  have hper_all : ∀ x : D ⊕ Bool, 3 ≤ Function.minimalPeriod M'.φ x := by
    rintro (d | b)
    · by_cases hsc : M.φ.SameCycle d₀ d
      · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
        have hd_eq : d = (M.φ ^ (k % m)) d₀ := by
          rw [← hk]
          simpa only [Perm.coe_pow] using
            (Function.iterate_mod_minimalPeriod_eq (f := M.φ) (x := d₀) (n := k)).symm
        have hlt : k % m < m := Nat.mod_lt k (by omega)
        rcases Nat.eq_zero_or_pos (k % m) with hk0 | _
        · rw [hd_eq, hk0, pow_zero, Perm.one_apply, hper_d0]
        · by_cases hk1 : k % m = 1
          · rw [hd_eq, hk1, pow_one]; change 3 ≤ Function.minimalPeriod M'.φ (.inl d₁); omega
          · have hmem : (M'.φ ^ (k % m - 1)) (.inr false) = .inl d := by
              rw [show k % m - 1 = (k % m - 2) + 1 by omega]
              have ha := hpow_arc (k % m - 2) (by omega)
              rwa [show 2 + (k % m - 2) = k % m by omega, ← hd_eq] at ha
            have hsc' : M'.φ.SameCycle (.inr false) (.inl d) :=
              ⟨(k % m - 1 : ℕ), by rw [zpow_natCast]; exact hmem⟩
            rw [← hsc'.minimalPeriod_eq, hper_false]; omega
      · have hper_eq : Function.minimalPeriod M'.φ (.inl d) = Function.minimalPeriod M.φ d := by
          rw [Function.minimalPeriod_eq_minimalPeriod_iff]
          intro n
          simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow,
            hpow_other hsc n, Sum.inl.injEq]
        rw [hper_eq]; exact hlen d
    · cases b <;> omega
  -- Orbit count via `deleteEdge (.inr false)`
  have hnsc_chord : ¬ M'.φ.SameCycle (.inr false) (M'.α (.inr false)) := by
    change ¬ M'.φ.SameCycle (.inr false) (.inr true)
    intro hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hlt : n % (m - 1) < m - 1 := Nat.mod_lt n (by omega)
    have hmod : (M'.φ ^ (n % (m - 1))) (.inr false) = .inr true := by
      rw [← hn]
      have hm_eq := Function.iterate_mod_minimalPeriod_eq (f := M'.φ) (x := .inr false) (n := n)
      rw [hper_false] at hm_eq
      simpa only [Perm.coe_pow] using hm_eq
    rcases Nat.eq_zero_or_pos (n % (m - 1)) with h0 | hpos
    · rw [h0, pow_zero, Perm.one_apply] at hmod
      exact Bool.false_ne_true (Sum.inr.inj hmod)
    · have ha := hpow_arc (n % (m - 1) - 1) (by omega)
      rw [show n % (m - 1) - 1 + 1 = n % (m - 1) by omega, hmod] at ha
      exact Sum.inr_ne_inl ha
  have hdel_F := M'.numFaces_deleteEdge_of_not_sameCycle hnsc_chord
  let e_del : D ≃ {x : D ⊕ Bool // x ≠ .inr false ∧ x ≠ M'.α (.inr false)} :=
    { toFun := fun d ↦ ⟨.inl d, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
      invFun := fun x ↦ match x with
        | ⟨.inl d, _⟩ => d
        | ⟨.inr false, h⟩ => (h.1 rfl).elim
        | ⟨.inr true, h⟩ => (h.2 rfl).elim
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨d | (_ | _), h⟩
        · rfl
        · exact (h.1 rfl).elim
        · exact (h.2 rfl).elim }
  have hdel_iso : (M'.deleteEdge (.inr false)).numIsolated = 0 :=
    (M'.deleteEdge (.inr false)).numIsolated_eq_zero_of_forall fun v ↦ by
      have hne_iso : ¬ ∀ d : D, M.src d ≠ v := fun hall ↦ by
        have hpos : 0 < M.numIsolated :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
        omega
      push Not at hne_iso; obtain ⟨d, rfl⟩ := hne_iso; exact ⟨e_del d, rfl⟩
  have hdel_φ : ∀ d : D, e_del (M.φ d) = (M'.deleteEdge (.inr false)).φ (e_del d) := fun d ↦ by
    apply Subtype.ext
    change Sum.inl (M.φ d) = skipTwo M'.σ (.inr false) (.inr true) (M'.α (.inl d))
    have hα : M'.α (.inl d) = .inl (M.α d) := rfl
    rw [hα]
    have hne_d : d₁ ≠ d_last := fun h ↦ by
      have h1 : (M.φ ^ 1) d₀ = d₁ := by rw [pow_one]
      have heq := φ_iterate_inj_of_lt_minimalPeriod M.φ d₀ (by omega) (by omega) (h1.trans h)
      omega
    have hne_x : M.α d₁ ≠ M.α d_last := fun h ↦ hne_d (M.α.injective h)
    have hσ_eq : M'.σ = spliceTwo M.σ hne_x := rfl
    rw [hσ_eq]
    by_cases hd1 : d = d₁
    · subst hd1
      change Sum.inl (M.φ d₁) =
        skipPt (skipPt (spliceTwo M.σ hne_x) (.inr false)) (.inr true) (.inl (M.α d₁))
      rw [skipPt_apply_of_ne _ Sum.inl_ne_inr]
      have hs1 : skipPt (spliceTwo M.σ hne_x) (.inr false) (.inl (M.α d₁)) = .inr true := by
        rw [skipPt_apply_of_ne _ Sum.inl_ne_inr]
        simp [spliceTwo]
      have htf : (.inr true : D ⊕ Bool) ≠ .inr false := fun h ↦ Bool.noConfusion (Sum.inr.inj h)
      rw [hs1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [skipPt_apply_of_ne _ htf]
      have hs2 : spliceTwo M.σ hne_x (.inr true) = .inl (M.σ (M.α d₁)) := rfl
      rw [hs2, ite_eq_right_iff.mpr fun h ↦ (Sum.inl_ne_inr h).elim, M.φ_apply]
    · by_cases hdl : d = d_last
      · subst hdl
        change Sum.inl (M.φ d_last) =
          skipPt (skipPt (spliceTwo M.σ hne_x) (.inr false)) (.inr true) (.inl (M.α d_last))
        rw [skipPt_apply_of_ne _ Sum.inl_ne_inr]
        have hs1 : skipPt (spliceTwo M.σ hne_x) (.inr false) (.inl (M.α d_last)) =
            .inl (M.σ (M.α d_last)) := by
          rw [skipPt_apply_of_ne _ Sum.inl_ne_inr]
          simp [spliceTwo, hne_x.symm]
        rw [hs1, ite_eq_right_iff.mpr fun h ↦ (Sum.inl_ne_inr h).elim, M.φ_apply]
      · have hnx1 : M.α d ≠ M.α d₁ := fun h ↦ hd1 (M.α.injective h)
        have hnx2 : M.α d ≠ M.α d_last := fun h ↦ hdl (M.α.injective h)
        change Sum.inl (M.φ d) =
          skipPt (skipPt (spliceTwo M.σ hne_x) (.inr false)) (.inr true) (.inl (M.α d))
        rw [skipPt_apply_of_ne _ Sum.inl_ne_inr]
        have hs1 : skipPt (spliceTwo M.σ hne_x) (.inr false) (.inl (M.α d)) =
            .inl (M.σ (M.α d)) := by
          rw [skipPt_apply_of_ne _ Sum.inl_ne_inr]
          simp [spliceTwo, hnx1, hnx2]
        rw [hs1, ite_eq_right_iff.mpr fun h ↦ (Sum.inl_ne_inr h).elim, M.φ_apply]
  have hdel_F_eq : (M'.deleteEdge (.inr false)).numFaces = M.numFaces := by
    have horb := cmPermOrb_congr e_del M.φ (M'.deleteEdge (.inr false)).φ hdel_φ
    have hnf1 : (M'.deleteEdge (.inr false)).numFaces =
        cmPermOrb (M'.deleteEdge (.inr false)).φ + (M'.deleteEdge (.inr false)).numIsolated := rfl
    have hnf2 : M.numFaces = cmPermOrb M.φ + M.numIsolated := rfl
    rw [hnf1, hnf2, hdel_iso, hiso, horb]
  exact ⟨hiso', hE', by omega, hper_all⟩

private def reindexCombMapDarts {V D D' : Type*} [Fintype V] [Fintype D] [Fintype D']
    [DecidableEq V] [DecidableEq D] [DecidableEq D'] (M : CombMap V D) (e : D ≃ D') :
    CombMap V D' where
  α := e.permCongr M.α
  α_invol := fun x ↦ by simp [Equiv.permCongr_apply, M.α_invol]
  α_ne := fun x h ↦ M.α_ne (e.symm x) (by simpa [Equiv.permCongr_apply] using congrArg e.symm h)
  σ := e.permCongr M.σ
  src := fun x ↦ M.src (e.symm x)
  src_σ := fun x ↦ by simp [Equiv.permCongr_apply, M.src_σ]
  σ_trans := fun x₁ x₂ h ↦ by
    obtain ⟨n, hn⟩ := M.σ_trans (e.symm x₁) (e.symm x₂) h
    refine ⟨n, ?_⟩
    have hpow : (e.permCongr M.σ) ^ n = e.permCongr (M.σ ^ n) :=
      (map_pow e.permCongrHom M.σ n).symm
    rw [hpow, Equiv.permCongr_apply, hn, e.apply_symm_apply]

private lemma reindexCombMapDarts_minimalPeriod {V D D' : Type*} [Fintype V] [Fintype D]
    [Fintype D'] [DecidableEq V] [DecidableEq D] [DecidableEq D'] (M : CombMap V D)
    (e : D ≃ D') (x : D') :
    Function.minimalPeriod (reindexCombMapDarts M e).φ x =
      Function.minimalPeriod M.φ (e.symm x) := by
  have hφ : (reindexCombMapDarts M e).φ = e.permCongr M.φ :=
    (map_mul e.permCongrHom M.σ M.α).symm
  rw [hφ, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hpow : (e.permCongr M.φ) ^ n = e.permCongr (M.φ ^ n) :=
    (map_pow e.permCongrHom M.φ n).symm
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hpow,
    Equiv.permCongr_apply]
  exact ⟨fun h1 ↦ by
      have h2 := congrArg e.symm h1
      rwa [e.symm_apply_apply] at h2,
    fun h1 ↦ by rw [h1, e.apply_symm_apply]⟩

private lemma reindexCombMapDarts_props {V D D' : Type*} [Fintype V] [Fintype D] [Fintype D']
    [DecidableEq V] [DecidableEq D] [DecidableEq D'] (M : CombMap V D) (e : D ≃ D') :
    let M' := reindexCombMapDarts M e
    (M'.IsPlanar ↔ M.IsPlanar) ∧
      M'.numIsolated = M.numIsolated ∧
      M'.toSimpleGraph = M.toSimpleGraph ∧
      (∀ v : V, M'.dartDeg v = M.dartDeg v) ∧
      (∀ x : D', M'.src x = M.src (e.symm x) ∧ M'.tgt x = M.tgt (e.symm x)) := by
  dsimp only
  set M' := reindexCombMapDarts M e
  have hφ : M'.φ = e.permCongr M.φ := (map_mul e.permCongrHom M.σ M.α).symm
  have htgt : ∀ x : D', M'.tgt x = M.tgt (e.symm x) := fun x ↦ by
    change M.src (e.symm (e (M.α (e.symm x)))) = M.src (M.α (e.symm x))
    rw [e.symm_apply_apply]
  have hgraph : M'.toSimpleGraph = M.toSimpleGraph := by
    ext u v; simp only [CombMap.toSimpleGraph_adj]
    refine ⟨fun ⟨hne, x, hx1, hx2⟩ ↦ ⟨hne, e.symm x, hx1, (htgt x).symm.trans hx2⟩,
      fun ⟨hne, d, hd1, hd2⟩ ↦ ⟨hne, e d, ?_, ?_⟩⟩
    · simp [M', reindexCombMapDarts, hd1]
    · rw [htgt, e.symm_apply_apply]; exact hd2
  have hiso : M'.numIsolated = M.numIsolated := by
    change (Finset.univ.filter fun v : V ↦ ∀ x : D', M.src (e.symm x) ≠ v).card =
      (Finset.univ.filter fun v : V ↦ ∀ d : D, M.src d ≠ v).card
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h d ↦ by simpa using h (e d), fun h x ↦ h (e.symm x)⟩
  have hdeg : ∀ v : V, M'.dartDeg v = M.dartDeg v := fun v ↦ by
    rw [M'.dartDeg_apply, M.dartDeg_apply]
    refine Finset.card_bij (fun x _ ↦ e.symm x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun d hd ↦ ⟨e d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [M', reindexCombMapDarts] using (Finset.mem_filter.mp hd).2⟩,
        e.symm_apply_apply d⟩)
  have hplan : M'.IsPlanar ↔ M.IsPlanar := by
    have hE : M'.numEdges = M.numEdges := by
      have h1 := M'.two_mul_numEdges; have h2 := M.two_mul_numEdges
      rw [Fintype.card_congr e.symm] at h1; omega
    have hF : M'.numFaces = M.numFaces := by
      have horb : cmPermOrb M'.φ = cmPermOrb M.φ := by
        rw [hφ]
        exact (cmPermOrb_congr e M.φ (e.permCongr M.φ) fun d ↦ by
          simp [Equiv.permCongr_apply]).symm
      have hnf' : M'.numFaces = cmPermOrb M'.φ + M'.numIsolated := rfl
      have hnf : M.numFaces = cmPermOrb M.φ + M.numIsolated := rfl
      rw [hnf', hnf, horb, hiso]
    have hC : M'.numComps = M.numComps := by
      change Nat.card M'.toSimpleGraph.ConnectedComponent =
        Nat.card M.toSimpleGraph.ConnectedComponent
      rw [hgraph]
    simp only [CombMap.isPlanar_iff, CombMap.eulerChar_def, hE, hF, hC]
  exact ⟨hplan, hiso, hgraph, hdeg, fun x ↦ ⟨rfl, htgt x⟩⟩

private lemma insertFaceChord_graph_le {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    [DecidableEq D] (M : CombMap V D) (d₀ : D) (hd : 4 ≤ Function.minimalPeriod M.φ d₀) :
    M.toSimpleGraph ≤ (insertFaceChord M d₀ hd).toSimpleGraph := fun _ _ h ↦ by
  rw [CombMap.toSimpleGraph_adj] at h ⊢
  obtain ⟨hne, d, rfl, rfl⟩ := h
  exact ⟨hne, .inl d, rfl, rfl⟩

private lemma insertFaceChord_dartDeg_le {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    [DecidableEq D] (M : CombMap V D) (d₀ : D) (hd : 4 ≤ Function.minimalPeriod M.φ d₀)
    (v : V) :
    M.dartDeg v ≤ (insertFaceChord M d₀ hd).dartDeg v := by
  rw [M.dartDeg_apply, (insertFaceChord M d₀ hd).dartDeg_apply]
  exact Finset.card_le_card_of_injOn Sum.inl
    (fun d hmem ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h)

private lemma triangulate_step_ind {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (I : Set V) :
    ∀ (gap : ℕ) (k : ℕ) (M : CombMap V (Fin k)),
      M.IsPlanar → M.numIsolated = 0 → M.toSimpleGraph.Connected → H ≤ M.toSimpleGraph →
      (∀ v : V, H.degree v ≤ M.dartDeg v) →
      (∀ d : Fin k, ¬ (M.src d ∈ I ∧ M.tgt d ∈ I)) →
      Nonempty (Fin k) →
      (∀ d : Fin k, 3 ≤ Function.minimalPeriod M.φ d) →
      3 * Fintype.card V - 6 - M.numEdges ≤ gap →
      ∃ (k' : ℕ) (M' : CombMap V (Fin k')), M'.IsPlanar ∧ M'.IsTriangulated ∧
        M'.numIsolated = 0 ∧ H ≤ M'.toSimpleGraph ∧ (∀ v : V, H.degree v ≤ M'.dartDeg v) ∧
        ∀ d : Fin k', ¬ (M'.src d ∈ I ∧ M'.tgt d ∈ I) := by
  intro gap
  induction gap with
  | zero =>
    intro k M hplan hiso hconn hle hdeg hnoI hne hlen hgap
    have heu := hplan
    rw [M.isPlanar_iff, M.eulerChar_def, M.numComps_eq_one_of_connected hconn] at heu
    have hper3 : ∀ d : Fin k, Function.minimalPeriod M.φ d = 3 := fun d ↦ by
      by_contra hne3
      have hd4 : 4 ≤ Function.minimalPeriod M.φ d := by have := hlen d; omega
      let M' := insertFaceChord M d hd4
      have hstep := insertFaceChord_step M d hd4 hlen hiso
      have hM'_3F := CombMap.face_lower_bound_of_min_len M' hstep.1 3 hstep.2.2.2
      rw [hstep.2.1, hstep.2.2.1] at hM'_3F
      omega
    exact ⟨k, M, hplan, (M.isTriangulated_iff).mpr ⟨hne, hper3⟩, hiso, hle, hdeg, hnoI⟩
  | succ gap ih =>
    intro k M hplan hiso hconn hle hdeg hnoI hne hlen hgap
    by_cases htri : ∀ d : Fin k, Function.minimalPeriod M.φ d = 3
    · exact ⟨k, M, hplan, (M.isTriangulated_iff).mpr ⟨hne, htri⟩, hiso, hle, hdeg, hnoI⟩
    · push Not at htri
      obtain ⟨d, hd_ne⟩ := htri
      have hd4 : 4 ≤ Function.minimalPeriod M.φ d := by have := hlen d; omega
      obtain ⟨d₀, _, hd₀4, hsrc0, hsrc2⟩ := exists_non_indep_chord_in_face M I hnoI hd4
      let M₁ := insertFaceChord M d₀ hd₀4
      have hstep := insertFaceChord_step M d₀ hd₀4 hlen hiso
      have hM₁_conn : M₁.toSimpleGraph.Connected :=
        hconn.mono (insertFaceChord_graph_le M d₀ hd₀4)
      have heu := hplan
      rw [M.isPlanar_iff, M.eulerChar_def, M.numComps_eq_one_of_connected hconn] at heu
      have hM₁_plan : M₁.IsPlanar := by
        rw [M₁.isPlanar_iff, M₁.eulerChar_def, M₁.numComps_eq_one_of_connected hM₁_conn,
          hstep.2.1, hstep.2.2.1]
        omega
      have hM₁_noI : ∀ x : Fin k ⊕ Bool, ¬ (M₁.src x ∈ I ∧ M₁.tgt x ∈ I) := by
        rintro (d' | (_ | _))
        · exact hnoI d'
        · exact fun ⟨h1, _⟩ ↦ hsrc0 h1
        · exact fun ⟨h1, _⟩ ↦ hsrc2 h1
      have hM₁_3F := CombMap.face_lower_bound_of_min_len M₁ hstep.1 3 hstep.2.2.2
      rw [hstep.2.1, hstep.2.2.1] at hM₁_3F
      let e := Fintype.equivFin (Fin k ⊕ Bool)
      let M₂ := reindexCombMapDarts M₁ e
      have hr := reindexCombMapDarts_props M₁ e
      have hM₂_E : M₂.numEdges = M₁.numEdges := by
        have h1 := M₂.two_mul_numEdges; have h2 := M₁.two_mul_numEdges
        rw [Fintype.card_congr e.symm] at h1; omega
      refine ih (Fintype.card (Fin k ⊕ Bool)) M₂ (hr.1.mpr hM₁_plan) (hr.2.1.trans hstep.1)
        (by rwa [hr.2.2.1]) (by rw [hr.2.2.1]; exact hle.trans (insertFaceChord_graph_le M d₀ hd₀4))
        (fun v ↦ by
          rw [hr.2.2.2.1 v]
          exact (hdeg v).trans (insertFaceChord_dartDeg_le M d₀ hd₀4 v))
        (fun x ↦ by rw [(hr.2.2.2.2 x).1, (hr.2.2.2.2 x).2]; exact hM₁_noI (e.symm x))
        ⟨e (.inr false)⟩
        (fun x ↦ by rw [reindexCombMapDarts_minimalPeriod]; exact hstep.2.2.2 (e.symm x))
        (by rw [hM₂_E, hstep.2.1]; omega)

/-- Every finite connected topologically planar simple graph `H` on at least `3` vertices with
an independent set `I : Set V` embeds into a triangulated planar combinatorial map `M : CombMap V
(Fin k)` with no isolated vertices (`H ≤ M.toSimpleGraph`, `∀ v, H.degree v ≤ M.dartDeg v`)
such that no dart has both endpoints in `I`. -/
theorem exists_triangulated_planar_combMap_preserving_indepSet {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {I : Set V}
    (hconn : H.Connected) (hcard : 3 ≤ Fintype.card V) (hplan : H.IsTopologicallyPlanar)
    (hI : H.IsIndepSet I) :
    ∃ (k : ℕ) (M : CombMap V (Fin k)), M.IsPlanar ∧ M.IsTriangulated ∧ M.numIsolated = 0 ∧
      H ≤ M.toSimpleGraph ∧ (∀ v : V, H.degree v ≤ M.dartDeg v) ∧
      ∀ d : Fin k, ¬ (M.src d ∈ I ∧ M.tgt d ∈ I) := by
  obtain ⟨M₀, hM₀_plan, hM₀_graph, hM₀_iso, hM₀_deg, hM₀_st⟩ :=
    exists_planar_combMap_exact_src hconn (by omega : 2 ≤ Fintype.card V) hplan
  have hlen₀ : ∀ d : H.Dart, 3 ≤ Function.minimalPeriod M₀.φ d :=
    three_le_minimalPeriod_of_simple hconn hcard M₀ (fun d ↦ (hM₀_st d).1)
      (fun d ↦ (hM₀_st d).2)
  have hnoI₀ : ∀ d : H.Dart, ¬ (M₀.src d ∈ I ∧ M₀.tgt d ∈ I) := fun d ⟨hs, ht⟩ ↦ by
    rw [(hM₀_st d).1] at hs; rw [(hM₀_st d).2] at ht
    exact hI hs ht d.adj.ne d.adj
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := exists_adj_of_connected_two_le hconn (by omega : 2 ≤ Fintype.card V) v₀
  let e := Fintype.equivFin H.Dart
  let M₁ := reindexCombMapDarts M₀ e
  have hr := reindexCombMapDarts_props M₀ e
  exact triangulate_step_ind H I (3 * Fintype.card V - 6 - M₁.numEdges)
    (Fintype.card H.Dart) M₁ (hr.1.mpr hM₀_plan) (hr.2.1.trans hM₀_iso)
    (by rwa [hr.2.2.1, hM₀_graph]) (by rw [hr.2.2.1, hM₀_graph])
    (fun v ↦ by rw [hr.2.2.2.1 v, hM₀_deg v])
    (fun x ↦ by rw [(hr.2.2.2.2 x).1, (hr.2.2.2.2 x).2]; exact hnoI₀ (e.symm x))
    ⟨e ⟨(v₀, w₀), hw₀⟩⟩
    (fun x ↦ by rw [reindexCombMapDarts_minimalPeriod]; exact hlen₀ (e.symm x))
    le_rfl

end IndependentTriangulation

/-! ### 4. Minimum-Degree-4 Planar Light-Edge Discharging Theorem -/

section LightEdgeDischarging

/-- Every finite nonempty topologically planar simple graph `H` of minimum degree at least `4`
contains an edge whose endpoints both have degree at most `7` (Wernicke 1904; Lebesgue 1940). -/
theorem IsTopologicallyPlanar.exists_adj_degree_le_seven_of_minDegree_four {V : Type*}
    [Fintype V] [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hplan : H.IsTopologicallyPlanar) (hmin : ∀ v : V, 4 ≤ H.degree v) :
    ∃ u v : V, H.Adj u v ∧ H.degree u ≤ 7 ∧ H.degree v ≤ 7 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C := H.connectedComponentMk v₀
  have hC_conn : (H.induce C.supp).Connected :=
    (ConnectedComponent.maximal_connected_induce_supp C).prop
  have hC_plan : (H.induce C.supp).IsTopologicallyPlanar := hplan.induce C.supp
  let H' := H.induce C.supp
  have hdeg_eq : ∀ x : C.supp, H'.degree x = H.degree x.val := fun x ↦ by
    rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.val)
      (fun y hy ↦ (H.mem_neighborFinset x.val y.val).mpr ((H'.mem_neighborFinset x y).mp hy))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    have hadj : H.Adj x.val w := (H.mem_neighborFinset x.val w).mp hw
    have hwC : w ∈ C.supp := by
      change H.connectedComponentMk w = C
      exact (ConnectedComponent.eq.mpr (Reachable.symm hadj.reachable)).trans x.property
    exact ⟨⟨w, hwC⟩, (H'.mem_neighborFinset x ⟨w, hwC⟩).mpr hadj, rfl⟩
  have hmin' : ∀ x : C.supp, 4 ≤ H'.degree x := fun x ↦ (hdeg_eq x).symm ▸ hmin x.val
  have hcardC : 3 ≤ Fintype.card C.supp := by
    have hx0 : v₀ ∈ C.supp := rfl
    have hd := H'.degree_lt_card_verts ⟨v₀, hx0⟩
    have hm := hmin' ⟨v₀, hx0⟩
    omega
  let I : Set C.supp := {x : C.supp | H'.degree x ≤ 7}
  have hI : H'.IsIndepSet I := fun x hx y hy _ hadj ↦ by
    have h7 := hno x.val y.val hadj ((hdeg_eq x) ▸ hx)
    have hy' : H.degree y.val ≤ 7 := (hdeg_eq y) ▸ hy
    omega
  obtain ⟨k, M, hM_plan, hM_tri, hM_iso, hM_le, hM_deg, hM_noI⟩ :=
    exists_triangulated_planar_combMap_preserving_indepSet hC_conn hcardC hC_plan hI
  have hM_conn : M.toSimpleGraph.Connected := hC_conn.mono hM_le
  have hEuler := hM_tri.numEdges_add_six_eq_three_mul_card_vert hM_plan hM_iso hM_conn
  have hsum_deg := M.sum_dartDeg_eq_two_mul_numEdges
  let ch₀ : C.supp → ℤ := fun x ↦ 2 * (M.dartDeg x : ℤ) - 12
  have hsum_ch₀ : ∑ x : C.supp, ch₀ x = -24 := by
    have hsum_z : ∑ x : C.supp, (M.dartDeg x : ℤ) = 2 * (M.numEdges : ℤ) := by
      exact_mod_cast hsum_deg
    have hsplit : ∑ x : C.supp, ch₀ x =
        2 * (∑ x : C.supp, (M.dartDeg x : ℤ)) - ∑ _x : C.supp, (12 : ℤ) := by
      simp only [ch₀, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hsum_z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    omega
  let τ : Fin k → ℤ := fun d ↦ if M.src d ∉ I ∧ M.tgt d ∈ I then 1 else 0
  let outFlow : C.supp → ℤ := fun x ↦
    ∑ d ∈ Finset.univ.filter (fun d : Fin k ↦ M.src d = x), τ d
  let inFlow : C.supp → ℤ := fun x ↦
    ∑ d ∈ Finset.univ.filter (fun d : Fin k ↦ M.tgt d = x), τ d
  let ch₁ : C.supp → ℤ := fun x ↦ ch₀ x - outFlow x + inFlow x
  have hsum_out : ∑ x : C.supp, outFlow x = ∑ d : Fin k, τ d :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) τ
  have hsum_in : ∑ x : C.supp, inFlow x = ∑ d : Fin k, τ d :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) τ
  have hsum_ch₁ : ∑ x : C.supp, ch₁ x = -24 := by
    have hexp : ∑ x : C.supp, ch₁ x =
        (∑ x : C.supp, ch₀ x) - (∑ x : C.supp, outFlow x) + (∑ x : C.supp, inFlow x) := by
      simp only [ch₁, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hexp, hsum_ch₀, hsum_out, hsum_in]; omega
  have hch₁_nonneg : ∀ x : C.supp, 0 ≤ ch₁ x := fun x ↦ by
    by_cases hxI : x ∈ I
    · have hout : outFlow x = 0 := Finset.sum_eq_zero fun d hd ↦ by
        have hs : M.src d = x := (Finset.mem_filter.mp hd).2
        simp [τ, hs, hxI]
      have hin : inFlow x = (M.dartDeg x : ℤ) := by
        have hτ1 : ∀ d ∈ Finset.univ.filter (fun d : Fin k ↦ M.tgt d = x), τ d = 1 :=
          fun d hd ↦ by
            have ht : M.tgt d = x := (Finset.mem_filter.mp hd).2
            have hs : M.src d ∉ I := fun hsI ↦ hM_noI d ⟨hsI, ht ▸ hxI⟩
            simp [τ, hs, ht, hxI]
        rw [show inFlow x = ∑ d ∈ Finset.univ.filter (fun d : Fin k ↦ M.tgt d = x), τ d from rfl,
          Finset.sum_congr rfl hτ1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_tgt : (Finset.univ.filter fun d : Fin k ↦ M.tgt d = x).card = M.dartDeg x := by
          rw [M.dartDeg_apply]
          refine Finset.card_bij (fun d _ ↦ M.α d)
            (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [M.src_α]; exact (Finset.mem_filter.mp hd).2⟩)
            (fun _ _ _ _ h ↦ M.α.injective h)
            (fun d hd ↦ ⟨M.α d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [M.tgt_α]; exact (Finset.mem_filter.mp hd).2⟩, M.α_invol d⟩)
        exact_mod_cast hcard_tgt
      have hdeg4 : 4 ≤ M.dartDeg x := (hmin' x).trans (hM_deg x)
      change 0 ≤ ch₀ x - outFlow x + inFlow x
      rw [hout, hin]; dsimp only [ch₀]; omega
    · have hin : inFlow x = 0 := Finset.sum_eq_zero fun d hd ↦ by
        have ht : M.tgt d = x := (Finset.mem_filter.mp hd).2
        simp [τ, ht, hxI]
      let Sx := Finset.univ.filter fun d : Fin k ↦ M.src d = x ∧ M.tgt d ∈ I
      have hout : outFlow x = (Sx.card : ℤ) := by
        have hsub : Sx ⊆ Finset.univ.filter (fun d : Fin k ↦ M.src d = x) := fun d hd ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩
        rw [show outFlow x = ∑ d ∈ Finset.univ.filter (fun d : Fin k ↦ M.src d = x), τ d from rfl,
          ← Finset.sum_subset hsub]
        · have hτ1 : ∀ d ∈ Sx, τ d = 1 := fun d hd ↦ by
            obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hd).2
            simp [τ, hs, hxI, ht]
          rw [Finset.sum_congr rfl hτ1, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro d hd hnot
          have hs : M.src d = x := (Finset.mem_filter.mp hd).2
          have ht : M.tgt d ∉ I := fun htI ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, htI⟩)
          simp [τ, ht]
      -- Consecutive darts around `x` cannot both lie in `Sx` because `M` is triangulated
      have hσ_not_mem : ∀ d ∈ Sx, M.σ d ∉ Sx := fun d hd hσd ↦ by
        have ht_d : M.tgt d ∈ I := (Finset.mem_filter.mp hd).2.2
        have ht_σd : M.tgt (M.σ d) ∈ I := (Finset.mem_filter.mp hσd).2.2
        let dc := M.φ (M.σ d)
        have hdc_src : M.src dc = M.tgt (M.σ d) := M.src_φ (M.σ d)
        have hdc_tgt : M.tgt dc = M.tgt d := by
          rw [← M.src_φ dc]
          have hcub := hM_tri.φ_cubed_eq (M.α d)
          rw [M.φ_α d] at hcub
          change M.src (M.φ (M.φ (M.σ d))) = M.tgt d
          rw [hcub, M.src_α]
        exact hM_noI dc ⟨hdc_src ▸ ht_σd, hdc_tgt ▸ ht_d⟩
      let Tx := Sx.image M.σ
      have hdisj : Disjoint Sx Tx := Finset.disjoint_left.mpr fun y hyS hyT ↦ by
        rcases Finset.mem_image.mp hyT with ⟨d, hdS, rfl⟩
        exact hσ_not_mem d hdS hyS
      have hsub_all : Sx ∪ Tx ⊆ Finset.univ.filter (fun d : Fin k ↦ M.src d = x) := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyS | hyT
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyS).2.1⟩
        · rcases Finset.mem_image.mp hyT with ⟨d, hdS, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (M.src_σ d).trans (Finset.mem_filter.mp hdS).2.1⟩
      have h2Sx : 2 * Sx.card ≤ M.dartDeg x := by
        have hc := Finset.card_le_card hsub_all
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ M.σ.injective, ← M.dartDeg_apply] at hc
        omega
      have hdeg8 : 8 ≤ M.dartDeg x := by
        have hgt7 : ¬ H'.degree x ≤ 7 := hxI
        have hm := hM_deg x
        convert (by omega : 8 ≤ H'.degree x).trans hm using 1
      change 0 ≤ ch₀ x - outFlow x + inFlow x
      rw [hout, hin]; dsimp only [ch₀]; omega
  have hsum_nonneg : (0 : ℤ) ≤ ∑ x : C.supp, ch₁ x :=
    Finset.sum_nonneg fun x _ ↦ hch₁_nonneg x
  omega

end LightEdgeDischarging

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive triangulation witness: the planar `4`-cycle `cycleGraph 4` with opposite-vertex
independent set `{(0 : Fin 4), 2}` extends to a triangulated planar combinatorial map preserving
the independence of `{0, 2}`. -/
theorem exists_triangulated_planar_combMap_cycleGraph_four :
    ∃ (k : ℕ) (M : CombMap (Fin 4) (Fin k)),
      M.IsPlanar ∧ M.IsTriangulated ∧ M.numIsolated = 0 ∧
      cycleGraph 4 ≤ M.toSimpleGraph ∧
      ∀ d : Fin k, ¬ (M.src d ∈ ({(0 : Fin 4), 2} : Set (Fin 4)) ∧
        M.tgt d ∈ ({(0 : Fin 4), 2} : Set (Fin 4))) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hcard : 3 ≤ Fintype.card (Fin 4) := by decide
  have hplan : (cycleGraph 4).IsTopologicallyPlanar := isTopologicallyPlanar_cycleGraph 4
  have hI : (cycleGraph 4).IsIndepSet ({(0 : Fin 4), 2} : Set (Fin 4)) := by
    intro u hu v hv huv hadj
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact absurd hadj (by decide)
    · exact absurd hadj (by decide)
    · exact huv rfl
  obtain ⟨k, M, hp, ht, hi, hle, _, hno⟩ :=
    exists_triangulated_planar_combMap_preserving_indepSet hconn hcard hplan hI
  exact ⟨k, M, hp, ht, hi, hle, hno⟩

private def octNext (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 1 => 2 | 0, 2 => 4 | 0, 4 => 3 | 0, 3 => 1
  | 5, 1 => 3 | 5, 3 => 4 | 5, 4 => 2 | 5, 2 => 1
  | 1, 0 => 3 | 1, 3 => 5 | 1, 5 => 2 | 1, 2 => 0
  | 4, 0 => 2 | 4, 2 => 5 | 4, 5 => 3 | 4, 3 => 0
  | 2, 0 => 1 | 2, 1 => 5 | 2, 5 => 4 | 2, 4 => 0
  | 3, 0 => 4 | 3, 4 => 5 | 3, 5 => 1 | 3, 1 => 0
  | _, _ => v

private lemma octNext_adj :
    ∀ u v : Fin 6, octahedronGraph.Adj u v → octahedronGraph.Adj u (octNext u v) := by
  decide

private lemma octNext_four :
    ∀ u v : Fin 6, octahedronGraph.Adj u v →
      octNext u (octNext u (octNext u (octNext u v))) = v := by
  decide

private lemma octNext_reach :
    ∀ u v w : Fin 6, octahedronGraph.Adj u v → octahedronGraph.Adj u w →
      w = v ∨ w = octNext u v ∨ w = octNext u (octNext u v) ∨
        w = octNext u (octNext u (octNext u v)) := by
  decide

private def octRotPerm : Perm octahedronGraph.Dart where
  toFun d := ⟨(d.fst, octNext d.fst d.snd), octNext_adj d.fst d.snd d.adj⟩
  invFun d :=
    ⟨(d.fst, octNext d.fst (octNext d.fst (octNext d.fst d.snd))),
      octNext_adj _ _ (octNext_adj _ _ (octNext_adj _ _ d.adj))⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (octNext_four d.fst d.snd d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (octNext_four d.fst d.snd d.adj))

private lemma octFace_cubed :
    ∀ d : octahedronGraph.Dart,
      ((dartSymmPerm octahedronGraph * octRotPerm) ^ 3) d = d := by
  decide

private lemma octFace_ne :
    ∀ d : octahedronGraph.Dart,
      (dartSymmPerm octahedronGraph * octRotPerm) d ≠ d := by
  decide

/-- The `4`-regular octahedron graph `SimpleGraph.octahedronGraph` (`K_{2,2,2}` on `Fin 6`) is
topologically planar. -/
theorem isTopologicallyPlanar_octahedronGraph :
    octahedronGraph.IsTopologicallyPlanar := by
  have hne : Nonempty octahedronGraph.Dart := ⟨⟨(0, 1), by decide⟩⟩
  have hrot : ∀ d₁ d₂ : octahedronGraph.Dart,
      octRotPerm.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
    intro d₁ d₂
    constructor
    · rintro ⟨k, hk⟩
      have hfst : ∀ (n : ℤ) (d : octahedronGraph.Dart), ((octRotPerm ^ n) d).fst = d.fst := by
        intro n d
        induction n using Int.induction_on with
        | zero => rfl
        | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact ih
        | pred m ih =>
          rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
          exact ih
      rw [← hk]; exact (hfst k d₁).symm
    · intro hfst
      have hadj2 : octahedronGraph.Adj d₁.fst d₂.snd := hfst ▸ d₂.adj
      rcases octNext_reach d₁.fst d₁.snd d₂.snd d₁.adj hadj2 with h0 | h1 | h2 | h3
      · exact ⟨0, Dart.ext _ _ (Prod.ext hfst h0.symm)⟩
      · exact ⟨1, Dart.ext _ _ (Prod.ext hfst h1.symm)⟩
      · exact ⟨2, Dart.ext _ _ (Prod.ext hfst h2.symm)⟩
      · exact ⟨3, Dart.ext _ _ (Prod.ext hfst h3.symm)⟩
  have hV : orbitCount octRotPerm = 6 := by
    let e : Quotient (SameCycle.setoid octRotPerm) ≃ Fin 6 :=
      { toFun := Quotient.lift (fun d : octahedronGraph.Dart ↦ d.fst) fun _ _ h ↦
          (hrot _ _).mp h
        invFun := fun u ↦ ⟦⟨(u, if u = 0 ∨ u = 5 then 1 else 0), by
          fin_cases u <;> decide⟩⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hrot _ _).mpr rfl)
        right_inv := fun _ ↦ rfl }
    rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcardD : Fintype.card octahedronGraph.Dart = 24 := by decide
  have hE : involutionEdgeCount (dartSymmPerm octahedronGraph) = 12 := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching
      (isPerfectMatching_dartSymmPerm octahedronGraph)
    omega
  have hF : orbitCount (dartSymmPerm octahedronGraph * octRotPerm) = 8 := by
    let φ := dartSymmPerm octahedronGraph * octRotPerm
    have hper3 : ∀ d : octahedronGraph.Dart, Function.minimalPeriod φ d = 3 := fun d ↦ by
      have hp : Function.IsPeriodicPt φ 3 d := octFace_cubed d
      have hdvd : Function.minimalPeriod φ d ∣ 3 := hp.minimalPeriod_dvd
      have hpos : 0 < Function.minimalPeriod φ d :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hp⟩
      have hle : Function.minimalPeriod φ d ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      have hne1 : Function.minimalPeriod φ d ≠ 1 := fun h1 ↦ by
        have hfix : (φ ^ Function.minimalPeriod φ d) d = d := by
          simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := φ) (x := d)
        rw [h1, pow_one] at hfix
        exact octFace_ne d hfix
      rcases (by omega : Function.minimalPeriod φ d = 2 ∨ Function.minimalPeriod φ d = 3) with
          h2 | h3
      · exfalso; rw [h2] at hdvd; omega
      · exact h3
    let M_oct : CombMap (Fin 6) octahedronGraph.Dart :=
      { α := dartSymmPerm octahedronGraph
        α_invol := fun d ↦ by simp [dartSymmPerm_apply]
        α_ne := fun d ↦ dartSymmPerm_ne octahedronGraph d
        σ := octRotPerm
        src := fun d ↦ d.fst
        src_σ := fun _ ↦ rfl
        σ_trans := fun d₁ d₂ h ↦ ((hrot d₁ d₂).mpr h).exists_nat_pow_eq }
    have hiso : M_oct.numIsolated = 0 := M_oct.numIsolated_eq_zero_of_forall fun u ↦
      ⟨⟨(u, if u = 0 ∨ u = 5 then 1 else 0), by fin_cases u <;> decide⟩, rfl⟩
    have hT : M_oct.IsTriangulated := (M_oct.isTriangulated_iff).mpr ⟨hne, fun d ↦ by
      have hconj_eq : M_oct.φ = (dartSymmPerm octahedronGraph).permCongr φ := by
        apply Equiv.ext
        intro x
        change octRotPerm (dartSymmPerm octahedronGraph x) =
          dartSymmPerm octahedronGraph
            (dartSymmPerm octahedronGraph (octRotPerm ((dartSymmPerm octahedronGraph).symm x)))
        have hinv : (dartSymmPerm octahedronGraph).symm x = dartSymmPerm octahedronGraph x :=
          Dart.ext _ _ (Prod.ext rfl rfl)
        rw [hinv]
        have hsq : ∀ y : octahedronGraph.Dart,
            dartSymmPerm octahedronGraph (dartSymmPerm octahedronGraph y) = y := fun y ↦ by
          simp [dartSymmPerm_apply]
        rw [hsq]
      rw [hconj_eq]
      have h3 := hper3 ((dartSymmPerm octahedronGraph).symm d)
      rw [← h3, Function.minimalPeriod_eq_minimalPeriod_iff]
      intro n
      have hpow : ((dartSymmPerm octahedronGraph).permCongr φ) ^ n =
          (dartSymmPerm octahedronGraph).permCongr (φ ^ n) :=
        (map_pow (dartSymmPerm octahedronGraph).permCongrHom φ n).symm
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hpow,
        Equiv.permCongr_apply]
      exact ⟨fun h1 ↦ by
          have h2 := congrArg (dartSymmPerm octahedronGraph).symm h1
          rwa [Equiv.symm_apply_apply] at h2,
        fun h1 ↦ by rw [h1, Equiv.apply_symm_apply]⟩⟩
    have h3F := hT.three_mul_numFaces_eq_two_mul_numEdges hiso
    have h2E := M_oct.two_mul_numEdges
    have hnf : M_oct.numFaces = cmPermOrb M_oct.φ + M_oct.numIsolated := rfl
    have hcomm : orbitCount (dartSymmPerm octahedronGraph * octRotPerm) =
        orbitCount (octRotPerm * dartSymmPerm octahedronGraph) :=
      orbitCount_mul_comm (dartSymmPerm octahedronGraph) octRotPerm
    have hcm : cmPermOrb M_oct.φ = orbitCount (octRotPerm * dartSymmPerm octahedronGraph) := by
      rw [orbitCount_def]; rfl
    rw [hcomm, ← hcm]
    omega
  have heul : dartEulerChar octRotPerm (dartSymmPerm octahedronGraph) = 2 := by
    rw [dartEulerChar_def, hV, hE, hF]; norm_num
  exact isTopologicallyPlanar_of_dartEulerChar_eq_two
    connected_octahedronGraph hne octRotPerm (dartSymmPerm octahedronGraph)
    (fun _ ↦ rfl) hrot heul

/-- Attainment witness for `exists_adj_degree_le_seven_of_minDegree_four`: the `4`-regular planar
octahedron graph satisfies all hypotheses and therefore possesses an adjacent pair of vertices of
degree at most `7`. -/
theorem exists_adj_degree_le_seven_octahedronGraph :
    ∃ u v : Fin 6, octahedronGraph.Adj u v ∧
      octahedronGraph.degree u ≤ 7 ∧ octahedronGraph.degree v ≤ 7 :=
  isTopologicallyPlanar_octahedronGraph.exists_adj_degree_le_seven_of_minDegree_four fun v ↦ by
    have h4 : octahedronGraph.degree v = 4 := isRegularOfDegree_octahedronGraph v
    omega

/-- Non-planar sharpness witness: the `8`-regular complete graph `completeGraph (Fin 9)` satisfies
the minimum-degree-`4` bound (`∀ v, 4 ≤ degree v`) yet contains no edge with both endpoints of
degree at most `7`, showing that topological planarity cannot be omitted. -/
theorem not_exists_adj_degree_le_seven_completeGraph_fin9 :
    (∀ v : Fin 9, 4 ≤ (completeGraph (Fin 9)).degree v) ∧
      ¬ ∃ u v : Fin 9, (completeGraph (Fin 9)).Adj u v ∧
          (completeGraph (Fin 9)).degree u ≤ 7 ∧ (completeGraph (Fin 9)).degree v ≤ 7 := by
  refine ⟨fun v ↦ by simp, ?_⟩
  rintro ⟨u, _, _, hu, _⟩
  simp at hu

end Witnesses

end SimpleGraph
