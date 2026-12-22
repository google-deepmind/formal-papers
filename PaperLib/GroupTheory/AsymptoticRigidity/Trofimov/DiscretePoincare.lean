module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.Unimodularity
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Geodesic Lists and Discrete $(2, 2)$-Poincaré Inequality

Under standard Lean axioms, geodesic averaging and discrete $(2, 2)$-Poincaré inequality on metric
balls of
unimodular vertex-transitive graphs, built on top of
`PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.Unimodularity`.

## Main declarations

* `SimpleGraph.IsGeodesicList`, `SimpleGraph.geoFinset`: finite nonempty `H`-equivariant family
  of all geodesic vertex lists between two vertices of a connected bounded-degree graph.
* `SimpleGraph.poincare_vertexMetricBall_of_isUnimodular`: uniform discrete $(2, 2)$-Poincaré
  inequality on closed metric balls `B(x₀, R)` with edge energy supported strictly inside
  `B(x₀, 2R)`.
-/

@[expose] public section

open Set Finset BigOperators

namespace SimpleGraph

section DiscretePoincare

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex list `p : List V` is a **geodesic list** from `x` to `y` in `G` if it has length
`G.dist x y + 1`, starts at `x`, ends at `y`, and consecutive entries are adjacent in `G`. -/
def IsGeodesicList (G : SimpleGraph V) (x y : V) (p : List V) : Prop :=
  p.length = G.dist x y + 1 ∧ p.head? = some x ∧ p.getLast? = some y ∧
    ∀ (i : ℕ) (h : i + 1 < p.length), G.Adj p[i] p[i + 1]

private lemma walk_support_getLast? {x y : V} (w : G.Walk x y) :
    w.support.getLast? = some y := by
  induction w with
  | nil => simp [Walk.support]
  | cons _ w ih =>
    simp only [Walk.support_cons]
    rw [List.getLast?_cons_of_ne_nil (Walk.support_ne_nil w)]
    exact ih

private lemma walk_support_adj {x y : V} (w : G.Walk x y) :
    ∀ (i : ℕ) (h : i + 1 < w.support.length), G.Adj w.support[i] w.support[i + 1] := by
  induction w with
  | nil => intro i h; simp [Walk.support] at h
  | cons hadj w ih =>
    intro i hi
    cases i with
    | zero =>
      cases w with
      | nil => exact hadj
      | cons _ _ => exact hadj
    | succ i =>
      exact ih i (by simpa [Walk.support_cons] using hi)

private lemma isGeodesicList_of_walk_support {x y : V} (w : G.Walk x y)
    (hlen : w.length = G.dist x y) : IsGeodesicList G x y w.support :=
  ⟨by rw [Walk.length_support, hlen], by cases w <;> simp [Walk.support],
    walk_support_getLast? w, walk_support_adj w⟩

theorem exists_isGeodesicList (hconn : G.Connected) (x y : V) :
    ∃ p : List V, IsGeodesicList G x y p := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  exact ⟨w.support, isGeodesicList_of_walk_support w hw⟩

theorem isGeodesicList_dist_getElem (hconn : G.Connected) {x y : V} {p : List V}
    (hp : IsGeodesicList G x y p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    G.dist p[i] p[j] ≤ j - i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : i + k + 1 < p.length := by omega
    have hadj : G.Adj p[i + k] p[i + k + 1] := hp.2.2.2 (i + k) hlt
    have h1 : G.dist p[i + k] p[i + k + 1] ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
    calc G.dist p[i] p[i + (k + 1)]
        ≤ G.dist p[i] p[i + k] + G.dist p[i + k] p[i + k + 1] := hconn.dist_triangle
      _ ≤ k + 1 := add_le_add (ih (by omega) (by omega)) h1

theorem isGeodesicList_dist_left (hconn : G.Connected) {x y : V} {p : List V}
    (hp : IsGeodesicList G x y p) {i : ℕ} (hi : i < p.length) : G.dist x p[i] = i := by
  have hlen : p.length = G.dist x y + 1 := hp.1
  have hx0 : p[0]'(by omega) = x := by
    have hhead := hp.2.1
    cases p with
    | nil => simp at hhead
    | cons a l => simpa using hhead
  have hyLast : p[p.length - 1]'(by omega) = y := by
    have hlast := hp.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have h1 : G.dist x p[i] ≤ i := by
    rw [← hx0]
    simpa using isGeodesicList_dist_getElem hconn hp (Nat.zero_le i) hi
  have h2 : G.dist p[i] y ≤ G.dist x y - i := by
    have hstep := isGeodesicList_dist_getElem hconn hp (i := i) (j := p.length - 1)
      (by omega) (by omega)
    rw [hyLast] at hstep
    omega
  have htri : G.dist x y ≤ G.dist x p[i] + G.dist p[i] y := hconn.dist_triangle
  omega

theorem isGeodesicList_nodup (hconn : G.Connected) {x y : V} {p : List V}
    (hp : IsGeodesicList G x y p) : p.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  have hi' := isGeodesicList_dist_left hconn hp hi
  have hj' := isGeodesicList_dist_left hconn hp hj
  change p[i] = p[j] at heq
  rw [heq] at hi'
  exact hi'.symm.trans hj'

theorem isGeodesicList_mem_ball {x y : V} {p : List V} (hp : IsGeodesicList G x y p)
    (hconn : G.Connected) {u : V} (hu : u ∈ p) : u ∈ G.vertexMetricBall (G.dist x y) x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hlen : p.length = G.dist x y + 1 := hp.1
  rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x p[i]).coe_dist_eq_edist,
    isGeodesicList_dist_left hconn hp hi]
  exact Nat.cast_le.mpr (by omega)

theorem isGeodesicList_mem_ball_two_mul {x₀ x y : V} {R : ℕ} (hconn : G.Connected)
    (hx : x ∈ G.vertexMetricBall R x₀) (hy : y ∈ G.vertexMetricBall R x₀)
    {p : List V} (hp : IsGeodesicList G x y p) {u : V} (hu : u ∈ p) :
    u ∈ G.vertexMetricBall (2 * R) x₀ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hlen : p.length = G.dist x y + 1 := hp.1
  have hdx : G.dist x₀ x ≤ R := by
    rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ x).coe_dist_eq_edist] at hx
    exact_mod_cast hx
  have hdy : G.dist x₀ y ≤ R := by
    rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ y).coe_dist_eq_edist] at hy
    exact_mod_cast hy
  have hdxy : G.dist x y ≤ 2 * R := by
    calc G.dist x y ≤ G.dist x x₀ + G.dist x₀ y := hconn.dist_triangle
      _ = G.dist x₀ x + G.dist x₀ y := by rw [G.dist_comm (u := x) (v := x₀)]
      _ ≤ R + R := add_le_add hdx hdy
      _ = 2 * R := by omega
  have hdux : G.dist x p[i] = i := isGeodesicList_dist_left hconn hp hi
  have hduy : G.dist p[i] y ≤ G.dist x y - i := by
    have hyLast : p[p.length - 1]'(by omega) = y := by
      have hlast := hp.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    have hstep := isGeodesicList_dist_getElem hconn hp (i := i) (j := p.length - 1)
      (by omega) (by omega)
    rw [hyLast] at hstep
    omega
  rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ p[i]).coe_dist_eq_edist]
  refine Nat.cast_le.mpr ?_
  by_cases hle : i ≤ R
  · calc G.dist x₀ p[i] ≤ G.dist x₀ x + G.dist x p[i] := hconn.dist_triangle
      _ ≤ R + R := by omega
      _ = 2 * R := by omega
  · calc G.dist x₀ p[i] ≤ G.dist x₀ y + G.dist y p[i] := hconn.dist_triangle
      _ = G.dist x₀ y + G.dist p[i] y := by rw [G.dist_comm (u := y) (v := p[i])]
      _ ≤ R + R := by omega
      _ = 2 * R := by omega

theorem isGeodesicList_map_smul (H : Subgroup (G ≃g G)) (h : H) (x y : V) (p : List V) :
    IsGeodesicList G (h • x) (h • y) (p.map fun v ↦ h • v) ↔ IsGeodesicList G x y p := by
  have hdist : G.dist (h • x) (h • y) = G.dist x y := h.val.dist_eq x y
  have hhead : Option.map (fun v ↦ h • v) p.head? = some (h • x) ↔ p.head? = some x := by
    cases p.head? <;> simp [(MulAction.injective h).eq_iff]
  have hlast : Option.map (fun v ↦ h • v) p.getLast? = some (h • y) ↔ p.getLast? = some y := by
    cases p.getLast? <;> simp [(MulAction.injective h).eq_iff]
  constructor
  · rintro ⟨hlen, hh, hl, hadj⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [List.length_map, hdist] using hlen
    · rw [List.head?_map] at hh; exact hhead.mp hh
    · rw [List.getLast?_map] at hl; exact hlast.mp hl
    · intro i hi
      have h1 := hadj i (by simpa [List.length_map] using hi)
      simp only [List.getElem_map] at h1
      exact h.val.map_rel_iff.mp h1
  · rintro ⟨hlen, hh, hl, hadj⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [List.length_map, hdist, hlen]
    · rw [List.head?_map]; exact hhead.mpr hh
    · rw [List.getLast?_map]; exact hlast.mpr hl
    · intro i hi
      have hi' : i + 1 < p.length := by simpa [List.length_map] using hi
      simp only [List.getElem_map]
      exact h.val.map_rel_iff.mpr (hadj i hi')

theorem finite_isGeodesicList {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (x y : V) : {p : List V | IsGeodesicList G x y p}.Finite := by
  let B := ballFinset hΔ (G.dist x y) x
  let f : {p : List V // IsGeodesicList G x y p} → (Fin (G.dist x y + 1) → B) :=
    fun p i ↦ ⟨p.val[i.val]'(by rw [p.property.1]; exact i.isLt),
      (mem_ballFinset hΔ).mpr (isGeodesicList_mem_ball p.property hconn (List.getElem_mem _))⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    refine List.ext_getElem (by rw [p.property.1, q.property.1]) fun i hi1 _ ↦ ?_
    have hi : i < G.dist x y + 1 := by rw [← p.property.1]; exact hi1
    exact congrArg Subtype.val (congrFun hpq ⟨i, hi⟩)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

/-- Finite nonempty `Finset` of all geodesic vertex lists from `x` to `y`. -/
noncomputable def geoFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (x y : V) : Finset (List V) :=
  (finite_isGeodesicList hΔ hconn x y).toFinset

@[simp] theorem mem_geoFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {x y : V} {p : List V} : p ∈ geoFinset hΔ hconn x y ↔ IsGeodesicList G x y p :=
  Set.Finite.mem_toFinset _

theorem geoFinset_nonempty {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (x y : V) : (geoFinset hΔ hconn x y).Nonempty := by
  obtain ⟨p, hp⟩ := exists_isGeodesicList hconn x y
  exact ⟨p, (mem_geoFinset hΔ hconn).mpr hp⟩

private lemma card_geoFinset_smul {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (h : H) (x y : V) :
    (geoFinset hΔ hconn (h • x) (h • y)).card = (geoFinset hΔ hconn x y).card := by
  refine Finset.card_bij (fun p _ ↦ p.map fun v ↦ h⁻¹ • v) ?_ ?_ ?_
  · intro p hp
    rw [mem_geoFinset] at hp ⊢
    have := (isGeodesicList_map_smul H h⁻¹ (h • x) (h • y) p).mpr hp
    simpa [inv_smul_smul] using this
  · intro p₁ _ p₂ _ heq
    have hmap := congrArg (List.map fun v ↦ h • v) heq
    simpa [List.map_map, Function.comp_def, smul_inv_smul] using hmap
  · intro p hp
    rw [mem_geoFinset] at hp
    refine ⟨p.map fun v ↦ h • v, (mem_geoFinset hΔ hconn).mpr
      ((isGeodesicList_map_smul H h x y p).mpr hp), ?_⟩
    simp [List.map_map, Function.comp_def, inv_smul_smul]

private lemma card_geoFinset_filter_mem_smul {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (H : Subgroup (G ≃g G)) (h : H) (u x y : V) [DecidableEq V] :
    ((geoFinset hΔ hconn (h • x) (h • y)).filter (fun p ↦ (h • u) ∈ p)).card =
      ((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card := by
  refine Finset.card_bij (fun p _ ↦ p.map fun v ↦ h⁻¹ • v) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_geoFinset] at hp ⊢
    refine ⟨?_, ?_⟩
    · have := (isGeodesicList_map_smul H h⁻¹ (h • x) (h • y) p).mpr hp.1
      simpa [inv_smul_smul] using this
    · exact List.mem_map.mpr ⟨h • u, hp.2, inv_smul_smul h u⟩
  · intro p₁ _ p₂ _ heq
    have hmap := congrArg (List.map fun v ↦ h • v) heq
    simpa [List.map_map, Function.comp_def, smul_inv_smul] using hmap
  · intro p hp
    rw [Finset.mem_filter, mem_geoFinset] at hp
    refine ⟨p.map fun v ↦ h • v, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_geoFinset]
      exact ⟨(isGeodesicList_map_smul H h x y p).mpr hp.1, List.mem_map.mpr ⟨u, hp.2, rfl⟩⟩
    · simp [List.map_map, Function.comp_def, inv_smul_smul]

/-- **Discrete $(2, 2)$-Poincaré inequality on metric balls** for unimodular vertex-transitive
graphs: `∑_{x, y ∈ B(x₀, R)} (f x - f y)^2` is bounded by
`2 R (2 R + 1) |B(x₀, 2R)| ∑_{u, v ∈ B(x₀, 2R), u ~ v} (f u - f v)^2`. -/
theorem poincare_vertexMetricBall_of_isUnimodular {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hunim : IsUnimodularAction H) [DecidableRel G.Adj] (x₀ : V) (R : ℕ) (f : V → ℝ) :
    ∑ x ∈ ballFinset hΔ R x₀, ∑ y ∈ ballFinset hΔ R x₀, (f x - f y) ^ 2 ≤
      (2 * R * (2 * R + 1) * (ballFinset hΔ (2 * R) x₀).card : ℝ) *
        ∑ u ∈ ballFinset hΔ (2 * R) x₀,
          ∑ v ∈ (ballFinset hΔ (2 * R) x₀).filter (G.Adj u), (f u - f v) ^ 2 := by
  classical
  let BR := ballFinset hΔ R x₀
  let B2R := ballFinset hΔ (2 * R) x₀
  let E : V → ℝ := fun u ↦ ∑ v ∈ B2R.filter (G.Adj u), (f u - f v) ^ 2
  have hE_nonneg : ∀ u : V, 0 ≤ E u := fun u ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgeo_bound : ∀ x ∈ BR, ∀ y ∈ BR, ∀ p ∈ geoFinset hΔ hconn x y,
      (f x - f y) ^ 2 ≤ (2 * R : ℝ) * ∑ u ∈ B2R, if u ∈ p then E u else 0 := by
    intro x hx y hy p hp
    rw [mem_geoFinset] at hp
    rw [mem_ballFinset] at hx hy
    have hlen : p.length = G.dist x y + 1 := hp.1
    let m : ℕ := G.dist x y
    have hm_le : m ≤ 2 * R := by
      have hdx : G.dist x₀ x ≤ R := by
        rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ x).coe_dist_eq_edist] at hx
        exact_mod_cast hx
      have hdy : G.dist x₀ y ≤ R := by
        rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ y).coe_dist_eq_edist] at hy
        exact_mod_cast hy
      calc G.dist x y ≤ G.dist x x₀ + G.dist x₀ y := hconn.dist_triangle
        _ = G.dist x₀ x + G.dist x₀ y := by rw [G.dist_comm (u := x) (v := x₀)]
        _ ≤ R + R := add_le_add hdx hdy
        _ = 2 * R := by omega
    have htele : f y - f x =
        ∑ i : Fin m, (f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1)) -
          f (p[i.val]'(by rw [hlen]; omega))) := by
      have hsub : ∀ k (hk : k < p.length),
          f (p[k]'hk) - f (p[0]'(by omega)) =
            ∑ i : Fin k, (f (p[i.val + 1]'(by omega)) - f (p[i.val]'(by omega))) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (by omega)]
          ring
      have hx0 : p[0]'(by omega) = x := by
        have hhead := hp.2.1
        cases p with
        | nil => simp at hhead
        | cons a l => simpa using hhead
      have hym : p[m]'(by rw [hlen]; omega) = y := by
        have hlast := hp.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        have hidx : p.length - 1 = m := by omega
        simpa [hidx] using Option.some.inj hlast
      have hsubm := hsub m (by rw [hlen]; omega)
      rwa [hx0, hym] at hsubm
    have hcs : (f x - f y) ^ 2 ≤ (m : ℝ) *
        ∑ i : Fin m, (f (p[i.val]'(by rw [hlen]; omega)) -
          f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1))) ^ 2 := by
      have hsq : (f x - f y) ^ 2 = (f y - f x) ^ 2 := by ring
      rw [hsq, htele]
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun i : Fin m ↦ f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1)) -
          f (p[i.val]'(by rw [hlen]; omega)))
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_step :
        ∑ i : Fin m, (f (p[i.val]'(by rw [hlen]; omega)) -
          f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1))) ^ 2 ≤
        ∑ u ∈ B2R, if u ∈ p then E u else 0 := by
      let emb : Fin m → V := fun i ↦ p[i.val]'(by rw [hlen]; omega)
      have hinj : Function.Injective emb := by
        intro i j hij
        apply Fin.ext
        have hi := isGeodesicList_dist_left hconn hp (i := i.val) (by rw [hlen]; omega)
        have hj := isGeodesicList_dist_left hconn hp (i := j.val) (by rw [hlen]; omega)
        have h' : p[i.val]'(by rw [hlen]; omega) = p[j.val]'(by rw [hlen]; omega) := hij
        rw [h'] at hi
        exact hi.symm.trans hj
      have hterm : ∀ i : Fin m,
          (f (p[i.val]'(by rw [hlen]; omega)) -
            f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1))) ^ 2 ≤
          if emb i ∈ p then E (emb i) else 0 := by
        intro i
        have hmem : emb i ∈ p := List.getElem_mem _
        simp only [hmem, ↓reduceIte]
        have hv_mem : p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1) ∈
            B2R.filter (G.Adj (emb i)) := by
          rw [Finset.mem_filter, mem_ballFinset]
          exact ⟨isGeodesicList_mem_ball_two_mul hconn hx hy hp (List.getElem_mem _),
            hp.2.2.2 i.val (by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1)⟩
        exact Finset.single_le_sum (f := fun v ↦ (f (emb i) - f v) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hv_mem
      have hsub : (Finset.univ : Finset (Fin m)).image emb ⊆ B2R := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact (mem_ballFinset hΔ).mpr
          (isGeodesicList_mem_ball_two_mul hconn hx hy hp (List.getElem_mem _))
      calc ∑ i : Fin m, (f (p[i.val]'(by rw [hlen]; omega)) -
              f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1))) ^ 2
          ≤ ∑ i : Fin m, if emb i ∈ p then E (emb i) else 0 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ∑ u ∈ (Finset.univ : Finset (Fin m)).image emb, if u ∈ p then E u else 0 := by
            rw [Finset.sum_image (fun i _ j _ h ↦ hinj h)]
        _ ≤ ∑ u ∈ B2R, if u ∈ p then E u else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ ?_
            split_ifs
            · exact hE_nonneg u
            · exact le_rfl
    have hmR : (m : ℝ) ≤ (2 * R : ℝ) := by exact_mod_cast hm_le
    calc (f x - f y) ^ 2
        ≤ (m : ℝ) * ∑ i : Fin m, (f (p[i.val]'(by rw [hlen]; omega)) -
            f (p[i.val + 1]'(by rw [hlen]; exact Nat.add_lt_add_right i.isLt 1))) ^ 2 := hcs
      _ ≤ (2 * R : ℝ) * ∑ u ∈ B2R, if u ∈ p then E u else 0 :=
          mul_le_mul hmR hsum_step
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have havg : ∀ x ∈ BR, ∀ y ∈ BR,
      (f x - f y) ^ 2 ≤ (2 * R : ℝ) * ∑ u ∈ B2R,
        (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
          ((geoFinset hΔ hconn x y).card : ℝ) * E u := by
    intro x hx y hy
    let W := geoFinset hΔ hconn x y
    have hWpos : (0 : ℝ) < (W.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (geoFinset_nonempty hΔ hconn x y))
    have hsumW : (W.card : ℝ) * (f x - f y) ^ 2 ≤
        (2 * R : ℝ) * ∑ u ∈ B2R, ((W.filter (fun p ↦ u ∈ p)).card : ℝ) * E u := by
      calc (W.card : ℝ) * (f x - f y) ^ 2
          = ∑ _ ∈ W, (f x - f y) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ W, (2 * R : ℝ) * ∑ u ∈ B2R, if u ∈ p then E u else 0 :=
            Finset.sum_le_sum fun p hp ↦ hgeo_bound x hx y hy p hp
        _ = (2 * R : ℝ) * ∑ p ∈ W, ∑ u ∈ B2R, if u ∈ p then E u else 0 :=
            (Finset.mul_sum W _ _).symm
        _ = (2 * R : ℝ) * ∑ u ∈ B2R, ∑ p ∈ W, if u ∈ p then E u else 0 := by
            rw [Finset.sum_comm]
        _ = (2 * R : ℝ) * ∑ u ∈ B2R, ((W.filter (fun p ↦ u ∈ p)).card : ℝ) * E u := by
            congr 1
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdiv := (le_div_iff₀' hWpos).mpr hsumW
    refine hdiv.trans (le_of_eq ?_)
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  let F : V → V → ℝ := fun u x ↦
    ∑ y ∈ ballFinset hΔ (2 * R) x,
      (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
        ((geoFinset hΔ hconn x y).card : ℝ)
  have hFinv : ∀ (h : H) (u x : V), F (h • u) (h • x) = F u x := by
    intro h u x
    dsimp only [F]
    rw [← image_smul_ballFinset hΔ H h (2 * R) x,
      Finset.sum_image (fun y₁ _ y₂ _ heq ↦ MulAction.injective h heq)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [card_geoFinset_filter_mem_smul hΔ hconn H h u x y,
      card_geoFinset_smul hΔ hconn H h x y]
  have hcong : ∀ u ∈ B2R,
      (∑ x ∈ BR, ∑ y ∈ BR,
        (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
          ((geoFinset hΔ hconn x y).card : ℝ)) ≤
        ((2 * R + 1) * (ballFinset hΔ (2 * R) x₀).card : ℝ) := by
    intro u _
    have hterm_zero : ∀ x ∈ BR, ∀ y ∈ BR, x ∉ ballFinset hΔ (2 * R) u →
        ((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card = 0 := by
      intro x hx y hy hxn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hup
      rw [mem_geoFinset] at hp
      rw [mem_ballFinset] at hx hy hxn
      apply hxn
      have h1 := isGeodesicList_mem_ball hp hconn hup
      rw [mem_vertexMetricBall] at hx hy h1 ⊢
      have hdxy : G.dist x y ≤ 2 * R := by
        have hdx : G.dist x₀ x ≤ R := by
          rw [G.edist_comm, ← (hconn x₀ x).coe_dist_eq_edist] at hx; exact_mod_cast hx
        have hdy : G.dist x₀ y ≤ R := by
          rw [G.edist_comm, ← (hconn x₀ y).coe_dist_eq_edist] at hy; exact_mod_cast hy
        calc G.dist x y ≤ G.dist x x₀ + G.dist x₀ y := hconn.dist_triangle
          _ = G.dist x₀ x + G.dist x₀ y := by rw [G.dist_comm (u := x) (v := x₀)]
          _ ≤ R + R := add_le_add hdx hdy
          _ = 2 * R := by omega
      rw [G.edist_comm]
      exact h1.trans (Nat.cast_le.mpr hdxy)
    have hBR_sub : ∀ x ∈ BR, BR ⊆ ballFinset hΔ (2 * R) x := by
      intro x hx y hy
      rw [mem_ballFinset, mem_vertexMetricBall] at hx hy ⊢
      have hdx : G.dist x₀ x ≤ R := by
        rw [G.edist_comm, ← (hconn x₀ x).coe_dist_eq_edist] at hx; exact_mod_cast hx
      have hdy : G.dist x₀ y ≤ R := by
        rw [G.edist_comm, ← (hconn x₀ y).coe_dist_eq_edist] at hy; exact_mod_cast hy
      rw [← (hconn y x).coe_dist_eq_edist]
      refine Nat.cast_le.mpr ?_
      calc G.dist y x ≤ G.dist y x₀ + G.dist x₀ x := hconn.dist_triangle
        _ = G.dist x₀ y + G.dist x₀ x := by rw [G.dist_comm (u := y) (v := x₀)]
        _ ≤ R + R := add_le_add hdy hdx
        _ = 2 * R := by omega
    have hle_MT : (∑ x ∈ BR, ∑ y ∈ BR,
          (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
            ((geoFinset hΔ hconn x y).card : ℝ)) ≤
        ∑ x ∈ ballFinset hΔ (2 * R) u, F u x := by
      calc ∑ x ∈ BR, ∑ y ∈ BR,
              (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
                ((geoFinset hΔ hconn x y).card : ℝ)
          = ∑ x ∈ BR.filter (fun x ↦ x ∈ ballFinset hΔ (2 * R) u), ∑ y ∈ BR,
              (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
                ((geoFinset hΔ hconn x y).card : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            by_cases hxu : x ∈ ballFinset hΔ (2 * R) u
            · simp [hxu]
            · simp only [hxu, ↓reduceIte]
              refine Finset.sum_eq_zero fun y hy ↦ ?_
              rw [hterm_zero x hx y hy hxu, Nat.cast_zero, zero_div]
        _ ≤ ∑ x ∈ BR.filter (fun x ↦ x ∈ ballFinset hΔ (2 * R) u), F u x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (hBR_sub x (Finset.mem_filter.mp hx).1)
              fun _ _ _ ↦ by positivity
        _ ≤ ∑ x ∈ ballFinset hΔ (2 * R) u, F u x :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
              fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [massTransport_eq_of_isUnimodular hΔ hconn hpre hunim (2 * R) u F hFinv] at hle_MT
    have hMT_le : ∑ x ∈ ballFinset hΔ (2 * R) u, F x u ≤
        ((2 * R + 1) * (ballFinset hΔ (2 * R) u).card : ℝ) := by
      dsimp only [F]
      rw [Finset.sum_comm]
      have hy_le : ∀ y ∈ ballFinset hΔ (2 * R) u,
          (∑ x ∈ ballFinset hΔ (2 * R) u,
            (((geoFinset hΔ hconn u y).filter (fun p ↦ x ∈ p)).card : ℝ) /
              ((geoFinset hΔ hconn u y).card : ℝ)) ≤ (2 * R + 1 : ℝ) := by
        intro y hy
        let W := geoFinset hΔ hconn u y
        have hWpos : (0 : ℝ) < (W.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (geoFinset_nonempty hΔ hconn u y))
        rw [← Finset.sum_div, div_le_iff₀ hWpos]
        have hswap : ∑ x ∈ ballFinset hΔ (2 * R) u, ((W.filter (fun p ↦ x ∈ p)).card : ℝ) =
            ∑ p ∈ W, (((ballFinset hΔ (2 * R) u).filter (fun x ↦ x ∈ p)).card : ℝ) := by
          have h1 : ∀ x, ((W.filter (fun p ↦ x ∈ p)).card : ℝ) =
              ∑ p ∈ W, if x ∈ p then (1 : ℝ) else 0 := fun x ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h2 : ∀ p : List V,
              (((ballFinset hΔ (2 * R) u).filter (fun x ↦ x ∈ p)).card : ℝ) =
              ∑ x ∈ ballFinset hΔ (2 * R) u, if x ∈ p then (1 : ℝ) else 0 := fun p ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          simp_rw [h1, h2]
          exact Finset.sum_comm
        rw [hswap]
        have hp_le : ∀ p ∈ W,
            (((ballFinset hΔ (2 * R) u).filter (fun x ↦ x ∈ p)).card : ℝ) ≤ (2 * R + 1 : ℝ) := by
          intro p hp
          rw [mem_geoFinset] at hp
          rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
            ← (hconn u y).coe_dist_eq_edist] at hy
          have hduy : G.dist u y ≤ 2 * R := by exact_mod_cast hy
          have hsub : (ballFinset hΔ (2 * R) u).filter (fun x ↦ x ∈ p) ⊆ p.toFinset := by
            intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
          have hcard : ((ballFinset hΔ (2 * R) u).filter (fun x ↦ x ∈ p)).card ≤ 2 * R + 1 :=
            (Finset.card_le_card hsub).trans ((List.toFinset_card_le p).trans (by rw [hp.1]; omega))
          exact_mod_cast hcard
        calc ∑ p ∈ W, (((ballFinset hΔ (2 * R) u).filter (fun x ↦ x ∈ p)).card : ℝ)
            ≤ ∑ _ ∈ W, (2 * R + 1 : ℝ) := Finset.sum_le_sum hp_le
          _ = (2 * R + 1 : ℝ) * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      calc ∑ y ∈ ballFinset hΔ (2 * R) u, ∑ x ∈ ballFinset hΔ (2 * R) u,
              (((geoFinset hΔ hconn u y).filter (fun p ↦ x ∈ p)).card : ℝ) /
                ((geoFinset hΔ hconn u y).card : ℝ)
          ≤ ∑ _ ∈ ballFinset hΔ (2 * R) u, (2 * R + 1 : ℝ) := Finset.sum_le_sum hy_le
        _ = ((2 * R + 1) * (ballFinset hΔ (2 * R) u).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_ball : (ballFinset hΔ (2 * R) u).card = (ballFinset hΔ (2 * R) x₀).card := by
      obtain ⟨h, hh⟩ := hpre.exists_smul_eq x₀ u
      rw [← hh, ← image_smul_ballFinset hΔ H h (2 * R) x₀,
        Finset.card_image_of_injective _ (MulAction.injective h)]
    rw [hcard_ball] at hMT_le
    exact hle_MT.trans hMT_le
  calc ∑ x ∈ BR, ∑ y ∈ BR, (f x - f y) ^ 2
      ≤ ∑ x ∈ BR, ∑ y ∈ BR, (2 * R : ℝ) * ∑ u ∈ B2R,
          (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
            ((geoFinset hΔ hconn x y).card : ℝ) * E u :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ havg x hx y hy
    _ = (2 * R : ℝ) * ∑ u ∈ B2R,
          (∑ x ∈ BR, ∑ y ∈ BR,
            (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
              ((geoFinset hΔ hconn x y).card : ℝ)) * E u := by
        simp_rw [← Finset.mul_sum]
        congr 1
        calc ∑ x ∈ BR, ∑ y ∈ BR, ∑ u ∈ B2R,
                (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
                  ((geoFinset hΔ hconn x y).card : ℝ) * E u
            = ∑ x ∈ BR, ∑ u ∈ B2R, ∑ y ∈ BR,
                (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
                  ((geoFinset hΔ hconn x y).card : ℝ) * E u :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u ∈ B2R, ∑ x ∈ BR, ∑ y ∈ BR,
                (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
                  ((geoFinset hΔ hconn x y).card : ℝ) * E u := Finset.sum_comm
          _ = ∑ u ∈ B2R, (∑ x ∈ BR, ∑ y ∈ BR,
                (((geoFinset hΔ hconn x y).filter (fun p ↦ u ∈ p)).card : ℝ) /
                  ((geoFinset hΔ hconn x y).card : ℝ)) * E u := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              simp_rw [← Finset.sum_mul]
    _ ≤ (2 * R : ℝ) * ∑ u ∈ B2R,
          ((2 * R + 1) * (ballFinset hΔ (2 * R) x₀).card : ℝ) * E u := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦
          mul_le_mul_of_nonneg_right (hcong u hu) (hE_nonneg u)) (by positivity)
    _ = (2 * R * (2 * R + 1) * (ballFinset hΔ (2 * R) x₀).card : ℝ) * ∑ u ∈ B2R, E u := by
        rw [← Finset.mul_sum]; ring

end DiscretePoincare

end SimpleGraph
