module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarExponent
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangle

/-!
# Path Weights, Beta-Weights, Maximizers, and Lift Helpers

This module provides the weight infrastructure and reusable graph-lift / path-gluing helpers
used in the simultaneous induction for the Chen--Yu (2002) planar circumference theorem:

* `pathWeight w p`: sum of `w x` over internal vertices `p.support.tail.dropLast` of a walk `p`.
* `betaWeight w S`: sum of `(w x) ^ logb 2 3` over a finite set `S : Set V`.
* `exists_max_pathWeight`: existence of a maximum-weight simple path in any nonempty family.
* Lift helpers for `addEdge (G.induce L) a b`, `G.induce L`, and `starVertexGraph` blocks.
* Algebraic inequality wrappers around `PlanarExponent` bounds.
-/

@[expose] public section

namespace ChenYuPlanar

open SimpleGraph Set Real

/-! ### 1. Internal path weights -/

section PathWeights

variable {V : Type*}

/-- Sum of vertex weights `w` over the internal vertices `p.support.tail.dropLast` of a walk `p`.
For a simple path `p : G.Walk u v` (`u ≠ v`), this equals the sum of `w x` over
`x ∈ p.support \ {u, v}`. -/
def pathWeight {G : SimpleGraph V} (w : V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.support.tail.dropLast.map w).sum

lemma mem_tail_dropLast_iff {L : List V} (hnd : L.Nodup) (hne : L ≠ [])
    (h2 : 2 ≤ L.length) (x : V) :
    x ∈ L.tail.dropLast ↔ x ∈ L ∧ x ≠ L.head hne ∧ x ≠ L.getLast hne := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    have hrest_ne : rest ≠ [] := by
      intro h0; subst h0; simp at h2
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_rest, hrest_nd⟩ := hnd
    have hrest_eq : rest = rest.dropLast ++ [rest.getLast hrest_ne] :=
      (List.dropLast_append_getLast hrest_ne).symm
    have hdl_nd : (rest.dropLast ++ [rest.getLast hrest_ne]).Nodup := hrest_eq ▸ hrest_nd
    rw [List.nodup_append] at hdl_nd
    simp only [List.tail_cons, List.head_cons, List.getLast_cons hrest_ne]
    constructor
    · intro hx
      have hx_rest : x ∈ rest := by
        rw [hrest_eq, List.mem_append]; exact Or.inl hx
      refine ⟨List.mem_cons_of_mem a hx_rest, fun hEq ↦ ha_rest (hEq ▸ hx_rest), fun hEq ↦ ?_⟩
      exact hdl_nd.2.2 x hx (rest.getLast hrest_ne) (List.mem_singleton_self _) hEq
    · rintro ⟨hxL, hxa, hxl⟩
      rcases List.mem_cons.mp hxL with rfl | hx_rest
      · exact (hxa rfl).elim
      · rw [hrest_eq, List.mem_append, List.mem_singleton] at hx_rest
        exact hx_rest.resolve_right hxl

lemma nodup_tail_dropLast {L : List V} (hnd : L.Nodup) : L.tail.dropLast.Nodup :=
  (hnd.sublist (List.tail_sublist L)).sublist (List.dropLast_sublist _)

lemma mem_support_tail_dropLast_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v) (x : V) :
    x ∈ p.support.tail.dropLast ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  have hlen : 2 ≤ p.support.length := by
    rw [Walk.length_support]
    cases p with
    | nil => exact (huv rfl).elim
    | cons _ _ => simp
  have h := mem_tail_dropLast_iff hp.support_nodup (Walk.support_ne_nil p) hlen x
  rwa [Walk.head_support, Walk.getLast_support] at h

lemma not_nil_of_ne {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (huv : u ≠ v) : ¬ p.Nil := by
  intro hn
  cases hn
  exact huv rfl

lemma pathWeight_nonneg {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {u v : V} (p : G.Walk u v) : 0 ≤ pathWeight w p := by
  unfold pathWeight
  exact List.sum_nonneg fun r hr ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    exact hw x

lemma pathWeight_nil {G : SimpleGraph V} (w : V → ℝ) (u : V) :
    pathWeight w (Walk.nil : G.Walk u u) = 0 := by
  simp [pathWeight]

lemma pathWeight_cons_nil {G : SimpleGraph V} (w : V → ℝ) {u v : V} (h : G.Adj u v) :
    pathWeight w (Walk.cons h Walk.nil) = 0 := by
  simp [pathWeight]

lemma pathWeight_copy {G : SimpleGraph V} (w : V → ℝ) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : pathWeight w (p.copy hu hv) = pathWeight w p := by
  simp [pathWeight, Walk.support_copy]

private lemma list_tail_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

private lemma list_dropLast_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).dropLast = l.dropLast.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' => simp

lemma pathWeight_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (w : W → ℝ) {u v : V} (p : G.Walk u v) :
    pathWeight w (p.map f) = pathWeight (w ∘ f) p := by
  unfold pathWeight
  rw [Walk.support_map, list_tail_map, list_dropLast_map, List.map_map]

lemma pathWeight_reverse {G : SimpleGraph V} (w : V → ℝ) {u v : V} (p : G.Walk u v) :
    pathWeight w p.reverse = pathWeight w p := by
  unfold pathWeight
  rw [Walk.support_reverse]
  have hrev_tail : ∀ l : List V, l.reverse.tail = l.dropLast.reverse := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x => simp
  have hrev_dl : ∀ l : List V, l.reverse.dropLast = l.tail.reverse := by
    intro l
    cases l with
    | nil => simp
    | cons x l => simp
  have hdl_tail : ∀ l : List V, l.dropLast.tail = l.tail.dropLast := by
    intro l
    cases l with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b rest' => simp
  rw [hrev_tail, hrev_dl, hdl_tail, List.map_reverse, List.sum_reverse]

lemma pathWeight_cons_of_not_nil {G : SimpleGraph V} (w : V → ℝ) {u b v : V}
    (h : G.Adj u b) (p : G.Walk b v) (hp : ¬ p.Nil) :
    pathWeight w (Walk.cons h p) = w b + pathWeight w p := by
  cases p with
  | nil => exact (hp Walk.Nil.nil).elim
  | cons h' p' =>
    unfold pathWeight
    simp only [Walk.support_cons, List.tail_cons]
    rw [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'), List.map_cons, List.sum_cons]

lemma pathWeight_append {G : SimpleGraph V} (w : V → ℝ) {u m v : V}
    (p1 : G.Walk u m) (p2 : G.Walk m v) (hp1 : ¬ p1.Nil) (hp2 : ¬ p2.Nil) :
    pathWeight w (p1.append p2) = pathWeight w p1 + w m + pathWeight w p2 := by
  cases p1 with
  | nil => exact (hp1 Walk.Nil.nil).elim
  | @cons _ b _ h1 q1 =>
    cases q1 with
    | nil =>
      rw [Walk.cons_append, Walk.nil_append, pathWeight_cons_nil, zero_add]
      exact pathWeight_cons_of_not_nil w h1 p2 hp2
    | @cons _ c _ h2 q1' =>
      have hne_q1 : ¬ (Walk.cons h2 q1').Nil := by intro hn; cases hn
      have hne_app : ¬ ((Walk.cons h2 q1').append p2).Nil := by
        rw [Walk.cons_append]; intro hn; cases hn
      rw [Walk.cons_append, pathWeight_cons_of_not_nil w h1 _ hne_app,
        pathWeight_cons_of_not_nil w h1 _ hne_q1,
        pathWeight_append w (Walk.cons h2 q1') p2 hne_q1 hp2]
      ring

lemma pathWeight_concat {G : SimpleGraph V} (w : V → ℝ) {u m v : V}
    (p : G.Walk u m) (hp : ¬ p.Nil) (h : G.Adj m v) :
    pathWeight w (p.concat h) = pathWeight w p + w m := by
  rw [Walk.concat_eq_append,
    pathWeight_append w p (Walk.cons h Walk.nil) hp (by intro hn; cases hn),
    pathWeight_cons_nil, add_zero]

lemma pathWeight_eq_sum_toFinset {G : SimpleGraph V} [DecidableEq V] (w : V → ℝ)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    pathWeight w p = ∑ x ∈ p.support.tail.dropLast.toFinset, w x := by
  unfold pathWeight
  exact (List.sum_toFinset _ (nodup_tail_dropLast hp.support_nodup)).symm

lemma pathWeight_congr {G : SimpleGraph V} {w₁ w₂ : V → ℝ} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v)
    (h : ∀ x ∈ p.support, x ≠ u → x ≠ v → w₁ x = w₂ x) :
    pathWeight w₁ p = pathWeight w₂ p := by
  unfold pathWeight
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨hxp, hxu, hxv⟩ := (mem_support_tail_dropLast_iff hp huv x).mp hx
  exact h x hxp hxu hxv

lemma pathWeight_ones {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : ¬ p.Nil) :
    pathWeight (fun _ ↦ (1 : ℝ)) p = ((p.length - 1 : ℕ) : ℝ) := by
  unfold pathWeight
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    List.length_dropLast, List.length_tail, Walk.length_support]
  cases p with
  | nil => exact (hp Walk.Nil.nil).elim
  | cons _ q => simp

/-- Transfers `pathWeight` from `p` to `q` along an injection `f` on internal vertices,
allowing additional zero-weight internal vertices in `q`. -/
lemma pathWeight_eq_of_inj {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {wG : V → ℝ} {wH : W → ℝ} {u v : V} {a b : W} {p : G.Walk u v} {q : H.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (huv : u ≠ v) (hab : a ≠ b)
    (f : V → W)
    (hf_inj : ∀ x ∈ p.support, x ≠ u → x ≠ v → ∀ y ∈ p.support, y ≠ u → y ≠ v →
      f x = f y → x = y)
    (hf_mem : ∀ x ∈ p.support, x ≠ u → x ≠ v → f x ∈ q.support ∧ f x ≠ a ∧ f x ≠ b)
    (hf_zero : ∀ z ∈ q.support, z ≠ a → z ≠ b →
      (∀ x ∈ p.support, x ≠ u → x ≠ v → f x ≠ z) → wH z = 0)
    (hw : ∀ x ∈ p.support, x ≠ u → x ≠ v → wH (f x) = wG x) :
    pathWeight wG p = pathWeight wH q := by
  classical
  rw [pathWeight_eq_sum_toFinset wG hp, pathWeight_eq_sum_toFinset wH hq]
  set S : Finset V := p.support.tail.dropLast.toFinset
  set T : Finset W := q.support.tail.dropLast.toFinset
  have hS_iff : ∀ x, x ∈ S ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := fun x ↦ by
    simp only [S, List.mem_toFinset, mem_support_tail_dropLast_iff hp huv]
  have hT_iff : ∀ z, z ∈ T ↔ z ∈ q.support ∧ z ≠ a ∧ z ≠ b := fun z ↦ by
    simp only [T, List.mem_toFinset, mem_support_tail_dropLast_iff hq hab]
  have himg_sub : S.image f ⊆ T := by
    intro z hz
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
    exact (hT_iff _).mpr (hf_mem x hxp hxu hxv)
  have hsum_img : ∑ z ∈ S.image f, wH z = ∑ x ∈ S, wG x := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hxS ↦ ?_
      obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
      exact hw x hxp hxu hxv
    · intro x hxS y hyS hxy
      obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
      obtain ⟨hyp, hyu, hyv⟩ := (hS_iff y).mp hyS
      exact hf_inj x hxp hxu hxv y hyp hyu hyv hxy
  rw [← hsum_img]
  refine Finset.sum_subset himg_sub fun z hzT hznot ↦ ?_
  obtain ⟨hzq, hza, hzb⟩ := (hT_iff z).mp hzT
  refine hf_zero z hzq hza hzb fun x hxp hxu hxv hfx ↦ hznot ?_
  exact Finset.mem_image.mpr ⟨x, (hS_iff x).mpr ⟨hxp, hxu, hxv⟩, hfx⟩

/-- Transfers `pathWeight` from `p` to `q` along an injection `f` on internal vertices when `q`
contains one extra internal vertex `z₀` (e.g. `.zL`) of arbitrary weight and all other extra
internal vertices have weight `0`. -/
lemma pathWeight_eq_add_of_inj {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {wG : V → ℝ} {wH : W → ℝ} {u v : V} {a b : W} {p : G.Walk u v} {q : H.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (huv : u ≠ v) (hab : a ≠ b)
    (f : V → W) (z₀ : W) (hz₀_mem : z₀ ∈ q.support) (hz₀_a : z₀ ≠ a) (hz₀_b : z₀ ≠ b)
    (hf_ne : ∀ x ∈ p.support, x ≠ u → x ≠ v → f x ≠ z₀)
    (hf_inj : ∀ x ∈ p.support, x ≠ u → x ≠ v → ∀ y ∈ p.support, y ≠ u → y ≠ v →
      f x = f y → x = y)
    (hf_mem : ∀ x ∈ p.support, x ≠ u → x ≠ v → f x ∈ q.support ∧ f x ≠ a ∧ f x ≠ b)
    (hf_zero : ∀ z ∈ q.support, z ≠ a → z ≠ b → z ≠ z₀ →
      (∀ x ∈ p.support, x ≠ u → x ≠ v → f x ≠ z) → wH z = 0)
    (hw : ∀ x ∈ p.support, x ≠ u → x ≠ v → wH (f x) = wG x) :
    pathWeight wH q = pathWeight wG p + wH z₀ := by
  classical
  rw [pathWeight_eq_sum_toFinset wG hp, pathWeight_eq_sum_toFinset wH hq]
  set S : Finset V := p.support.tail.dropLast.toFinset
  set T : Finset W := q.support.tail.dropLast.toFinset
  have hS_iff : ∀ x, x ∈ S ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := fun x ↦ by
    simp only [S, List.mem_toFinset, mem_support_tail_dropLast_iff hp huv]
  have hT_iff : ∀ z, z ∈ T ↔ z ∈ q.support ∧ z ≠ a ∧ z ≠ b := fun z ↦ by
    simp only [T, List.mem_toFinset, mem_support_tail_dropLast_iff hq hab]
  have hz₀_not : z₀ ∉ S.image f := by
    intro hm
    obtain ⟨x, hxS, hfx⟩ := Finset.mem_image.mp hm
    obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
    exact hf_ne x hxp hxu hxv hfx
  have hins_sub : insert z₀ (S.image f) ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (hT_iff z).mpr ⟨hz₀_mem, hz₀_a, hz₀_b⟩
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
      exact (hT_iff _).mpr (hf_mem x hxp hxu hxv)
  have hsum_eq : ∑ z ∈ insert z₀ (S.image f), wH z = ∑ z ∈ T, wH z := by
    refine Finset.sum_subset hins_sub fun z hzT hznot ↦ ?_
    obtain ⟨hzq, hza, hzb⟩ := (hT_iff z).mp hzT
    have hzne : z ≠ z₀ := fun hEq ↦ hznot (Finset.mem_insert.mpr (Or.inl hEq))
    refine hf_zero z hzq hza hzb hzne fun x hxp hxu hxv hfx ↦ hznot ?_
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, (hS_iff x).mpr ⟨hxp, hxu, hxv⟩, hfx⟩)
  rw [← hsum_eq, Finset.sum_insert hz₀_not, Finset.sum_image]
  · rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hxS ↦ ?_
    obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
    exact hw x hxp hxu hxv
  · intro x hxS y hyS hxy
    obtain ⟨hxp, hxu, hxv⟩ := (hS_iff x).mp hxS
    obtain ⟨hyp, hyu, hyv⟩ := (hS_iff y).mp hyS
    exact hf_inj x hxp hxu hxv y hyp hyu hyv hxy

/-- Any nonempty family of simple paths between `u` and `v` in a finite graph attains its maximum
`pathWeight`. -/
theorem exists_max_pathWeight [Finite V] {G : SimpleGraph V} {u v : V} (w : V → ℝ)
    (Φ : G.Walk u v → Prop) (hne : ∃ p, Φ p) (hpath : ∀ p, Φ p → p.IsPath) :
    ∃ pMax : G.Walk u v, Φ pMax ∧ ∀ p, Φ p → pathWeight w p ≤ pathWeight w pMax := by
  classical
  have hfin_finset : Finite (Finset V) :=
    Finite.of_injective (fun s : Finset V ↦ (s : Set V)) Finset.coe_injective
  let K : Set ℝ := {r : ℝ | ∃ p : G.Walk u v, Φ p ∧ pathWeight w p = r}
  have hK_sub : K ⊆ Set.range (fun S : Finset V ↦ ∑ x ∈ S, w x) := by
    rintro r ⟨p, hpΦ, rfl⟩
    exact ⟨p.support.tail.dropLast.toFinset, (pathWeight_eq_sum_toFinset w (hpath p hpΦ)).symm⟩
  have hK_fin : K.Finite := (Set.finite_range _).subset hK_sub
  obtain ⟨p₀, hp₀⟩ := hne
  have hK_ne : hK_fin.toFinset.Nonempty := ⟨pathWeight w p₀, hK_fin.mem_toFinset.mpr ⟨p₀, hp₀, rfl⟩⟩
  obtain ⟨rMax, hrMax_mem, hrMax_ge⟩ := Finset.exists_max_image hK_fin.toFinset id hK_ne
  obtain ⟨pMax, hpMaxΦ, hpMax_eq⟩ := hK_fin.mem_toFinset.mp hrMax_mem
  refine ⟨pMax, hpMaxΦ, fun p hpΦ ↦ ?_⟩
  rw [hpMax_eq]
  exact hrMax_ge (pathWeight w p) (hK_fin.mem_toFinset.mpr ⟨p, hpΦ, rfl⟩)

end PathWeights

/-! ### 2. Beta-weights over finite vertex sets -/

section BetaWeights

variable {V : Type*}

/-- Weighted $\beta$-sum $\sum_{x \in S} w(x)^{\log_2 3}$ over a set `S` in a finite type. -/
noncomputable def betaWeight [Finite V] (w : V → ℝ) (S : Set V) : ℝ :=
  ∑ x ∈ (Set.toFinite S).toFinset, (w x) ^ logb 2 3

lemma betaWeight_nonneg [Finite V] {w : V → ℝ} {S : Set V} (hw : ∀ x ∈ S, 0 ≤ w x) :
    0 ≤ betaWeight w S := by
  unfold betaWeight
  exact Finset.sum_nonneg fun x hx ↦ rpow_nonneg (hw x ((Set.toFinite S).mem_toFinset.mp hx)) _

lemma betaWeight_empty [Finite V] (w : V → ℝ) : betaWeight w ∅ = 0 := by
  simp [betaWeight]

lemma betaWeight_singleton [Finite V] (w : V → ℝ) (x : V) :
    betaWeight w {x} = (w x) ^ logb 2 3 := by
  simp [betaWeight]

lemma betaWeight_congr [Finite V] {w₁ w₂ : V → ℝ} {S : Set V} (h : ∀ x ∈ S, w₁ x = w₂ x) :
    betaWeight w₁ S = betaWeight w₂ S := by
  unfold betaWeight
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [h x ((Set.toFinite S).mem_toFinset.mp hx)]

lemma betaWeight_union [Finite V] (w : V → ℝ) {S T : Set V} (h : Disjoint S T) :
    betaWeight w (S ∪ T) = betaWeight w S + betaWeight w T := by
  classical
  unfold betaWeight
  have heq : (Set.toFinite (S ∪ T)).toFinset =
      (Set.toFinite S).toFinset ∪ (Set.toFinite T).toFinset := by
    ext x; simp
  have hdisj : Disjoint (Set.toFinite S).toFinset (Set.toFinite T).toFinset :=
    Finset.disjoint_left.mpr fun x hxS hxT ↦
      Set.disjoint_left.mp h ((Set.toFinite S).mem_toFinset.mp hxS)
        ((Set.toFinite T).mem_toFinset.mp hxT)
  rw [heq, Finset.sum_union hdisj]

lemma betaWeight_insert [Finite V] (w : V → ℝ) {x : V} {S : Set V} (hx : x ∉ S) :
    betaWeight w (insert x S) = (w x) ^ logb 2 3 + betaWeight w S := by
  rw [← Set.singleton_union, betaWeight_union w (Set.disjoint_singleton_left.mpr hx),
    betaWeight_singleton]

lemma betaWeight_diff_singleton [Finite V] (w : V → ℝ) {x : V} {S : Set V} (hx : x ∈ S) :
    betaWeight w (S \ {x}) = betaWeight w S - (w x) ^ logb 2 3 := by
  have hunion : insert x (S \ {x}) = S :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hx)
  have h := betaWeight_insert w (x := x) (S := S \ {x}) (by simp)
  rw [hunion] at h
  linarith

lemma betaWeight_mono [Finite V] {w : V → ℝ} {S T : Set V}
    (hw : ∀ x ∈ T, 0 ≤ w x) (hsub : S ⊆ T) :
    betaWeight w S ≤ betaWeight w T := by
  unfold betaWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x hx _ ↦ ?_)
  · exact (Set.toFinite T).mem_toFinset.mpr (hsub ((Set.toFinite S).mem_toFinset.mp hx))
  · exact rpow_nonneg (hw x ((Set.toFinite T).mem_toFinset.mp hx)) _

lemma betaWeight_le_of_mem [Finite V] {w : V → ℝ} {S : Set V}
    (hw : ∀ y ∈ S, 0 ≤ w y) {x : V} (hx : x ∈ S) :
    (w x) ^ logb 2 3 ≤ betaWeight w S := by
  rw [← betaWeight_singleton]
  exact betaWeight_mono hw (Set.singleton_subset_iff.mpr hx)

lemma betaWeight_image {W : Type*} [Finite V] [Finite W] (w : W → ℝ) {f : V → W}
    (hf : Function.Injective f) (S : Set V) :
    betaWeight w (f '' S) = betaWeight (w ∘ f) S := by
  classical
  unfold betaWeight
  have heq : (Set.toFinite (f '' S)).toFinset = (Set.toFinite S).toFinset.image f := by
    ext z; simp
  rw [heq, Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  rfl

lemma betaWeight_ones [Finite V] (S : Set V) :
    betaWeight (fun _ ↦ (1 : ℝ)) S = (S.ncard : ℝ) := by
  unfold betaWeight
  simp only [one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)]

lemma betaWeight_ones_compl_pair [Finite V] {u v : V} (huv : u ≠ v) :
    betaWeight (fun _ ↦ (1 : ℝ)) (univ \ {u, v}) = ((Nat.card V - 2 : ℕ) : ℝ) := by
  rw [betaWeight_ones]
  have hunion : (univ \ ({u, v} : Set V)) ∪ {u, v} = univ :=
    Set.sdiff_union_of_subset (subset_univ _)
  have hdisj : Disjoint (univ \ ({u, v} : Set V)) {u, v} := disjoint_sdiff_self_left
  have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hunion, Set.ncard_univ, Set.ncard_pair huv] at hadd
  have hdiff : (univ \ ({u, v} : Set V)).ncard = Nat.card V - 2 := by omega
  rw [hdiff]

end BetaWeights

/-! ### 3. Algebraic inequality wrappers -/

section AlgebraicWrappers

private lemma rpow_beta_rpow_alpha_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ logb 2 3) ^ logb 3 2 = x := by
  rw [← rpow_mul hx, mul_comm, ← inv_logb 2 3, inv_mul_cancel₀ (ne_of_gt beta_pos), rpow_one]

lemma two_rpow_neg_alpha_nonneg : 0 ≤ (2 : ℝ) ^ (-logb 3 2) :=
  (rpow_pos_of_pos (by norm_num) _).le

lemma add_rpow_alpha_sub_ge {x W : ℝ} (hx : 0 ≤ x) (hW : x ^ logb 2 3 ≤ W) :
    W ^ logb 3 2 ≤ x + (W - x ^ logb 2 3) ^ logb 3 2 := by
  have h1 : 0 ≤ x ^ logb 2 3 := rpow_nonneg hx _
  have h2 : 0 ≤ W - x ^ logb 2 3 := sub_nonneg.mpr hW
  have hsub := add_rpow_alpha_le h1 h2
  rw [add_sub_cancel, rpow_beta_rpow_alpha_eq hx] at hsub
  exact hsub

lemma add_two_rpow_neg_alpha_sub_ge {x W : ℝ} (hx : 0 ≤ x) (hW : x ^ logb 2 3 ≤ W) :
    (2 : ℝ) ^ (-logb 3 2) * W ^ logb 3 2 ≤
      x + (2 : ℝ) ^ (-logb 3 2) * (W - x ^ logb 2 3) ^ logb 3 2 := by
  have hle1 : (2 : ℝ) ^ (-logb 3 2) ≤ 1 := by
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (one_le_rpow (by norm_num) alpha_pos.le)
  have hsub := add_rpow_alpha_sub_ge hx hW
  have hmul := mul_le_mul_of_nonneg_left hsub two_rpow_neg_alpha_nonneg
  rw [mul_add] at hmul
  have hxmul : (2 : ℝ) ^ (-logb 3 2) * x ≤ x := by nlinarith
  linarith

lemma add_three_rpow_alpha_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b ^ logb 2 3 + c) ^ logb 3 2 ≤ a ^ logb 3 2 + b + c ^ logb 3 2 := by
  have hb_beta : 0 ≤ b ^ logb 2 3 := rpow_nonneg hb _
  have h1 := add_rpow_alpha_le (add_nonneg ha hb_beta) hc
  have h2 := add_rpow_alpha_le ha hb_beta
  rw [rpow_beta_rpow_alpha_eq hb] at h2
  linarith

lemma max_rpow_alpha_ge_two_neg_alpha {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ (-logb 3 2) * (a + b) ^ logb 3 2 ≤ max (a ^ logb 3 2) (b ^ logb 3 2) := by
  have hhalf : (1 / 2 : ℝ) * (a + b) ≤ max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hpow := rpow_le_rpow (by positivity) hhalf alpha_pos.le
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg ha hb), one_div,
    inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  rcases le_total a b with h | h
  · rw [max_eq_right h] at hpow
    exact hpow.trans (le_max_right _ _)
  · rw [max_eq_left h] at hpow
    exact hpow.trans (le_max_left _ _)

end AlgebraicWrappers

/-! ### 4. Path gluing and graph-lift helpers -/

section PathGluingAndLifts

variable {V : Type*}

/-- A simple path of length at least $2$ between `u` and `v` cannot traverse the direct edge
`s(u, v)`. -/
lemma notMem_edges_of_isPath_two_le {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (h2 : 2 ≤ p.length) : s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at h2
  | @cons _ b _ h1 q =>
    cases q with
    | nil => simp at h2
    | @cons _ c _ h2' q' =>
      intro hm
      rw [Walk.edges_cons, List.mem_cons] at hm
      rcases hm with hEq | hm'
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨-, hbv⟩ | ⟨hbu, -⟩
        · subst hbv
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
          exact hnd.2.1 q'.end_mem_support
        · exact h1.ne hbu
      · have hu_mem : u ∈ (Walk.cons h2' q').support :=
          Walk.fst_mem_support_of_mem_edges _ hm'
        have hnd := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hu_mem

lemma isPath_concat_of_notMem {G : SimpleGraph V} {u m v : V} {p : G.Walk u m}
    (hp : p.IsPath) (h : G.Adj m v) (hv : v ∉ p.support) : (p.concat h).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
  refine ⟨hp.support_nodup, List.nodup_singleton v, fun a ha b hb hEq ↦ ?_⟩
  rw [List.mem_singleton.mp hb] at hEq
  exact hv (hEq ▸ ha)

lemma isPath_append_of_inter_eq_singleton {G : SimpleGraph V} {u m v : V}
    {p1 : G.Walk u m} {p2 : G.Walk m v} (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hinter : ∀ x, x ∈ p1.support → x ∈ p2.support → x = m) :
    (p1.append p2).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp1.support_nodup, hp2.support_nodup.sublist (List.tail_sublist _),
    fun a ha b hb hEq ↦ ?_⟩
  subst hEq
  cases h2 : p2 with
  | nil => simp [h2] at hb
  | cons _ r =>
    rw [h2, Walk.support_cons, List.tail_cons] at hb
    have hbm : a = m := hinter a ha (by rw [h2, Walk.support_cons]; exact List.mem_cons_of_mem _ hb)
    subst hbm
    have hnd := hp2.support_nodup
    rw [h2, Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hb

/-- Any simple cycle `C` containing edge `s(u, v)` yields a simple path from `u` to `v` inside `C`
avoiding `s(u, v)`. -/
lemma exists_cycle_path_avoiding_edge {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {u v : V} (huv : s(u, v) ∈ cycleEdgeSet C) :
    ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧ ∀ x ∈ p.support, x ∈ C := by
  have hne : u ≠ v := (hC.adj_of_mem_cycleEdgeSet huv).ne
  have huC : u ∈ C := (mem_of_mem_cycleEdgeSet huv).1
  have hvC : v ∈ C := (mem_of_mem_cycleEdgeSet huv).2
  obtain ⟨P₁, P₂, hP1, hP2, -, hverts, hedges, hdisjE⟩ := hC.split_at huC hvC hne
  by_cases h1 : s(u, v) ∈ P₁.edges
  · refine ⟨P₂, hP2, hdisjE _ h1, fun x hx ↦ (hverts x).mpr (Or.inr hx)⟩
  · refine ⟨P₁, hP1, h1, fun x hx ↦ (hverts x).mpr (Or.inl hx)⟩

/-- Lift a walk in `addEdge (G.induce L) a b` avoiding the added edge `s(a, b)` to a walk in `G`
staying inside `L` with identical `support.map Subtype.val`, `length`, and `pathWeight`. -/
lemma lift_addEdge_avoiding {G : SimpleGraph V} {L : Set V} {a b : L}
    {x y : L} (p : (addEdge (G.induce L) a b).Walk x y)
    (hno : s(a, b) ∉ p.edges) :
    ∃ q : G.Walk x.val y.val,
      (p.IsPath → q.IsPath) ∧
      q.length = p.length ∧
      q.support = p.support.map Subtype.val ∧
      (∀ z ∈ q.support, z ∈ L) ∧
      s(a.val, b.val) ∉ q.edges ∧
      ∀ w : V → ℝ, pathWeight w q = pathWeight (w ∘ Subtype.val) p := by
  induction p with
  | @nil x0 =>
    exact ⟨Walk.nil, fun _ ↦ Walk.IsPath.nil, rfl, rfl,
      fun z hz ↦ (List.mem_singleton.mp hz) ▸ x0.property, by simp, fun _ ↦ rfl⟩
  | @cons x0 y0 z0 hadj p' ih =>
    have hne_e : s(x0, y0) ≠ s(a, b) := fun hEq ↦
      hno (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl hEq.symm)
    have hno' : s(a, b) ∉ p'.edges := fun hm ↦
      hno (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr hm)
    have hadjG : G.Adj x0.val y0.val := by
      rcases hadj with hG | ⟨hEq, -⟩
      · exact hG
      · exact (hne_e hEq).elim
    obtain ⟨q', hq'p, hq'len, hq'supp, hq'L, hq'no, hq'w⟩ := ih hno'
    refine ⟨Walk.cons hadjG q', fun hp ↦ ?_, by simp [hq'len], by simp [hq'supp],
      fun z hz ↦ ?_, fun hm ↦ ?_, fun w ↦ ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, hq'supp]
      have hnd := hp.support_nodup
      rw [Walk.support_cons] at hnd
      have hmap : (x0 :: p'.support).map Subtype.val = x0.val :: p'.support.map Subtype.val := rfl
      rw [← hmap]
      exact hnd.map Subtype.val_injective
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact x0.property
      · exact hq'L z hz'
    · rw [Walk.edges_cons, List.mem_cons] at hm
      rcases hm with hEq | hm'
      · apply hne_e
        exact Sym2.map.injective Subtype.val_injective hEq.symm
      · exact hq'no hm'
    · unfold pathWeight
      rw [Walk.support_cons, hq'supp, ← List.map_cons (f := Subtype.val),
        ← Walk.support_cons, list_tail_map, list_dropLast_map, List.map_map]

private lemma walk_exists_cons_of_ne {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : u ≠ v) :
    ∃ (b : V) (hadj : G.Adj u b) (q : G.Walk b v), p = Walk.cons hadj q := by
  cases p with
  | nil => exact (h rfl).elim
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

private lemma pathWeight_cons_eq_zero_of_length_zero {G : SimpleGraph V} (w : V → ℝ)
    {u b v : V} (h : G.Adj u b) {p : G.Walk b v} (h0 : p.length = 0) :
    pathWeight w (Walk.cons h p) = 0 := by
  have hlen : p.support.length = 1 := by rw [Walk.length_support, h0]
  unfold pathWeight
  rw [Walk.support_cons, List.tail_cons]
  have hdl : p.support.dropLast = [] := by
    cases hsup : p.support with
    | nil => simp [hsup] at hlen
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons c rest' => simp [hsup] at hlen
  simp [hdl]

/-- Lift a simple path in the star-block circuit graph `Hstar = (starVertexGraph H S).induce Va`
from `none` to `some a'` avoiding `s(none, some a')` into a genuine path `P_R : G.Walk r a` staying
in `L \ {v}` together with an exterior neighbor `x_ext ∉ B` of `r` and exact weight equality. -/
theorem lift_starBlock_avoiding {G : SimpleGraph V} {B L : Set V} {a v : V}
    (haL : a ∈ L) (hvL : v ∈ L) (hav : a ≠ v) :
    let H : SimpleGraph L := addEdge (G.induce L) ⟨a, haL⟩ ⟨v, hvL⟩
    let S : Set L := {x : L | x = ⟨a, haL⟩ ∨ x = ⟨v, hvL⟩ ∨ ∃ y : V, y ∉ B ∧ G.Adj x.val y}
    let Va : Set (Option L) := {w : Option L | w ≠ some ⟨v, hvL⟩}
    let Hstar : SimpleGraph Va := (starVertexGraph H S).induce Va
    let apex : Va := ⟨none, fun h ↦ by cases h⟩
    let aStar : Va := ⟨some ⟨a, haL⟩, fun hEq ↦ hav (congrArg Subtype.val (Option.some.inj hEq))⟩
    ∀ (Q : Hstar.Walk apex aStar),
      Q.IsPath → s(apex, aStar) ∉ Q.edges →
      ∃ (r xExt : V) (P_R : G.Walk r a),
        r ∈ L ∧ r ≠ a ∧ r ≠ v ∧ xExt ∉ B ∧ G.Adj r xExt ∧
        P_R.IsPath ∧
        (∀ z ∈ P_R.support, z ∈ L ∧ z ≠ v) ∧
        ∀ (w : V → ℝ) (wStar : Va → ℝ),
          (∀ x : Va, ∀ y : L, x.val = some y → wStar x = w y.val) →
          w r + pathWeight w P_R = pathWeight wStar Q := by
  intro H S Va Hstar apex aStar Q hQ hnoE
  have hapex_ne : apex ≠ aStar := fun hEq ↦ by
    have hv : (none : Option L) = some ⟨a, haL⟩ := congrArg Subtype.val hEq
    cases hv
  obtain ⟨b, hfirst, Qrest, rfl⟩ := walk_exists_cons_of_ne Q hapex_ne
  obtain ⟨hQrest_path, hapex_not⟩ := (Walk.cons_isPath_iff hfirst Qrest).mp hQ
  have hb_ne_aStar : b ≠ aStar := fun hEq ↦ by
    apply hnoE
    rw [Walk.edges_cons, List.mem_cons]
    exact Or.inl (by rw [hEq])
  cases hb_val : b.val with
  | none =>
    exact (hfirst.ne (Subtype.ext hb_val.symm)).elim
  | some r' =>
    have hr'_ne_v : r'.val ≠ v := fun hEq ↦
      b.property (by rw [hb_val]; exact congrArg some (Subtype.ext hEq))
    have hr'_ne_a : r'.val ≠ a := fun hEq ↦ hb_ne_aStar (Subtype.ext (by
      rw [hb_val]; exact congrArg some (Subtype.ext hEq)))
    have hr'_S : r' ∈ S := by
      have hstep : (starVertexGraph H S).Adj none (some r') := by
        have : (starVertexGraph H S).Adj apex.val b.val := hfirst
        rwa [hb_val] at this
      exact hstep
    have hex_ext : ∃ xExt : V, xExt ∉ B ∧ G.Adj r'.val xExt := by
      rcases hr'_S with h1 | h2 | h3
      · exact (hr'_ne_a (congrArg Subtype.val h1)).elim
      · exact (hr'_ne_v (congrArg Subtype.val h2)).elim
      · exact h3
    obtain ⟨xExt, hxExt_B, hr_xExt⟩ := hex_ext
    have hproj : ∀ {x y : Va} (q : Hstar.Walk x y) (hx : x.val ≠ none) (hy : y.val ≠ none),
        apex ∉ q.support →
        ∃ (xL yL : L), x.val = some xL ∧ y.val = some yL ∧
          ∃ p : G.Walk xL.val yL.val,
            p.length = q.length ∧
            (∀ z : V, z ∈ p.support ↔ ∃ t ∈ q.support, ∃ tL : L, t.val = some tL ∧ tL.val = z) ∧
            (q.IsPath → p.IsPath) ∧
            (∀ z ∈ p.support, z ∈ L ∧ z ≠ v) ∧
            ∀ (w : V → ℝ) (wStar : Va → ℝ),
              (∀ t : Va, ∀ uL : L, t.val = some uL → wStar t = w uL.val) →
              pathWeight w p = pathWeight wStar q := by
      intro x y q
      induction q with
      | @nil x0 =>
        intro hx0 _ _
        cases hx0_val : x0.val with
        | none => exact (hx0 hx0_val).elim
        | some xL =>
          have hxL_v : xL.val ≠ v := fun hEq ↦
            x0.property (by rw [hx0_val]; exact congrArg some (Subtype.ext hEq))
          refine ⟨xL, xL, rfl, rfl, Walk.nil, rfl, fun z ↦ ?_, fun _ ↦ Walk.IsPath.nil,
            fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ⟨xL.property, hxL_v⟩,
            fun _ _ _ ↦ by simp [pathWeight]⟩
          simp only [Walk.support_nil, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨x0, rfl, xL, hx0_val, rfl⟩
          · rintro ⟨t, rfl, tL, htL, rfl⟩
            exact congrArg Subtype.val (Option.some.inj (htL.symm.trans hx0_val))
      | @cons x0 y0 z0 hstep q' ih =>
        intro hx0 hz0 hno_apex
        have hy0_ne : y0.val ≠ none := fun hy0_eq ↦
          hno_apex (by
            rw [Walk.support_cons, List.mem_cons]
            have : y0 = apex := Subtype.ext hy0_eq
            exact Or.inr (this ▸ q'.start_mem_support))
        have hno_apex' : apex ∉ q'.support := fun hm ↦
          hno_apex (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
        obtain ⟨yL, zL, hy0_val, hz0_val, p', hp'len, hp'supp, hp'p, hp'sub, hp'w⟩ :=
          ih hy0_ne hz0 hno_apex'
        cases hx0_val : x0.val with
        | none => exact (hx0 hx0_val).elim
        | some xL =>
          have hxL_v : xL.val ≠ v := fun hEq ↦
            x0.property (by rw [hx0_val]; exact congrArg some (Subtype.ext hEq))
          have hyL_v : yL.val ≠ v := fun hEq ↦
            y0.property (by rw [hy0_val]; exact congrArg some (Subtype.ext hEq))
          have hstepH : H.Adj xL yL := by
            have hst : (starVertexGraph H S).Adj x0.val y0.val := hstep
            rw [hx0_val, hy0_val] at hst
            exact hst
          have hstepG : G.Adj xL.val yL.val := by
            rcases hstepH with hG | ⟨hEq, -⟩
            · exact hG
            · have hEq' : s(xL, yL) = s(⟨a, haL⟩, ⟨v, hvL⟩) := hEq
              rw [Sym2.eq_iff] at hEq'
              rcases hEq' with ⟨-, h⟩ | ⟨h, -⟩
              · exact (hyL_v (congrArg Subtype.val h)).elim
              · exact (hxL_v (congrArg Subtype.val h)).elim
          refine ⟨xL, zL, rfl, hz0_val, Walk.cons hstepG p', by simp [hp'len], fun z ↦ ?_,
            fun hqpath ↦ ?_, fun z hz ↦ ?_, fun w wStar hw ↦ ?_⟩
          · simp only [Walk.support_cons, List.mem_cons]
            constructor
            · rintro (rfl | hz')
              · exact ⟨x0, Or.inl rfl, xL, hx0_val, rfl⟩
              · obtain ⟨t, htq', tL, htL, rfl⟩ := (hp'supp z).mp hz'
                exact ⟨t, Or.inr htq', tL, htL, rfl⟩
            · rintro ⟨t, rfl | htq', tL, htL, rfl⟩
              · exact Or.inl (congrArg Subtype.val (Option.some.inj (htL.symm.trans hx0_val)))
              · exact Or.inr ((hp'supp tL.val).mpr ⟨t, htq', tL, htL, rfl⟩)
          · obtain ⟨hq'path, hx0_not⟩ := (Walk.cons_isPath_iff hstep q').mp hqpath
            refine (Walk.cons_isPath_iff hstepG p').mpr ⟨hp'p hq'path, fun hm ↦ ?_⟩
            obtain ⟨t, htq', tL, htL, htL_eq⟩ := (hp'supp xL.val).mp hm
            have htx : t = x0 := Subtype.ext (by
              rw [htL, hx0_val]; exact congrArg some (Subtype.ext htL_eq))
            exact hx0_not (htx ▸ htq')
          · rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact ⟨xL.property, hxL_v⟩
            · exact hp'sub z hz'
          · cases q' with
            | nil =>
              rw [pathWeight_cons_nil, pathWeight_cons_eq_zero_of_length_zero w hstepG hp'len]
            | cons hstep2 q'' =>
              have hq'_nn : ¬ (Walk.cons hstep2 q'').Nil := by intro hn; cases hn
              have hp'_nn : ¬ p'.Nil := by
                rw [← Walk.length_eq_zero_iff]
                simp [hp'len]
              rw [pathWeight_cons_of_not_nil w hstepG p' hp'_nn,
                pathWeight_cons_of_not_nil wStar hstep _ hq'_nn,
                hw y0 yL hy0_val, hp'w w wStar hw]
    obtain ⟨xL, yL, hxL_eq, hyL_eq, p, -, -, hppath, hpsub, hpw⟩ :=
      hproj Qrest (by rw [hb_val]; exact Option.some_ne_none _)
        (by simp [aStar]) hapex_not
    have hxL_r : xL.val = r'.val :=
        congrArg Subtype.val (Option.some.inj (hxL_eq.symm.trans hb_val))
    have hyL_a : yL.val = a := congrArg Subtype.val (Option.some.inj hyL_eq.symm)
    let P_R : G.Walk r'.val a := p.copy hxL_r hyL_a
    refine ⟨r'.val, xExt, P_R, r'.property, hr'_ne_a, hr'_ne_v, hxExt_B, hr_xExt,
      (Walk.isPath_copy _ _ _).mpr (hppath hQrest_path),
      fun z hz ↦ hpsub z (by rwa [Walk.support_copy] at hz), fun w wStar hw ↦ ?_⟩
    have hQrest_nn : ¬ Qrest.Nil := not_nil_of_ne Qrest hb_ne_aStar
    rw [pathWeight_cons_of_not_nil wStar hfirst Qrest hQrest_nn,
      hw b r' hb_val, pathWeight_copy, hpw w wStar hw]

end PathGluingAndLifts

end ChenYuPlanar
