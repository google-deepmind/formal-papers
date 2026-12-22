module

public import PaperLib.Combinatorics.GraphMinor.ThomassenMenger
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Thick-End Ray Packing, Infinite 3-Uniform Ramsey, and Tree Betweenness

This module provides the first half of the infinite combinatorial backbone for Thomassen's (1992)
quasi-4-connected planar / $K_\infty$-minor dichotomy:

1. **Component and ray helpers** for `SimpleGraph.ComponentCompl`, `SimpleGraph.GraphEnd`,
   `SimpleGraph.Ray`, and positive-length walk-sequence concatenation.
2. **Locally-Finite Halin's Ray Theorem** (`SimpleGraph.exists_pairwise_disjoint_rays_of_isThick`):
   in a connected locally finite graph $G$, every thick end $\omega$ contains countably many
   pairwise vertex-disjoint rays.
3. **Infinite 3-Uniform Ramsey, Diagonalization, and Tree Betweenness**: finite-color 2- and
   3-uniform infinite Ramsey theorems, prefix diagonalization on $\mathbb{N}^3$, and path-splitting
   identities in `SimpleGraph.IsTree`.

## Main declarations

* `SimpleGraph.exists_walk_avoiding_of_mem_componentCompl`
* `SimpleGraph.GraphEnd.endComponent_subset_of_subset`
* `SimpleGraph.Ray.walkOfLe`, `SimpleGraph.Ray.connected_induce_Icc`
* `SimpleGraph.exists_pairwise_disjoint_rays_of_isThick`
* `SimpleGraph.ramsey_three`, `SimpleGraph.diagonalize_triples`
* `SimpleGraph.isTree_path_symm`, `SimpleGraph.isTree_path_takeUntil`,
  `SimpleGraph.isTree_path_dropUntil`, `SimpleGraph.isTree_not_mem_path_of_between`,
  `SimpleGraph.isTree_eq_of_mem_both_branches`
-/

@[expose] public section

namespace SimpleGraph

universe u

section ComponentAndRayHelpers

variable {V : Type u} {G : SimpleGraph V}

/-- Two vertices in the same `ComponentCompl K` are connected by a walk avoiding `K`. -/
theorem exists_walk_avoiding_of_mem_componentCompl {K : Set V} {C : G.ComponentCompl K}
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∉ K := by
  obtain ⟨huK, huC⟩ := hu
  obtain ⟨hvK, hvC⟩ := hv
  have hreach : (G.induce Kᶜ).Reachable ⟨u, huK⟩ ⟨v, hvK⟩ :=
    ConnectedComponent.exact (huC.trans hvC.symm)
  obtain ⟨q⟩ := hreach
  let ι : G.induce Kᶜ →g G := { toFun := Subtype.val, map_rel' := id }
  refine ⟨q.map ι, fun z hz ↦ ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
  exact x.property

/-- If a walk avoids `K` and one endpoint lies in `C : ComponentCompl K`, the other does too. -/
theorem mem_componentCompl_of_walk_avoiding {K : Set V} {C : G.ComponentCompl K}
    {u v : V} (hu : u ∈ C) (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∉ K) : v ∈ C := by
  induction p with
  | nil => exact hu
  | @cons a b c hadj rest ih =>
    have hbK : b ∉ K := hp b (List.mem_cons_of_mem a rest.start_mem_support)
    have hbC : b ∈ C := ComponentCompl.mem_of_adj a b hu hbK hadj
    exact ih hbC (fun z hz ↦ hp z (List.mem_cons_of_mem a hz))

/-- A walk ending in `C : ComponentCompl K` either stays inside `C` or has a suffix entering `C`
through an edge from `K`. -/
theorem exists_entry_into_componentCompl {K : Set V} {C : G.ComponentCompl K}
    {u v : V} (hv : v ∈ C) (p : G.Walk u v) :
    (∀ z ∈ p.support, z ∈ C) ∨
      ∃ (k z' : V) (q : G.Walk z' v),
        k ∈ K ∧ z' ∈ C ∧ G.Adj k z' ∧ (∀ w ∈ q.support, w ∈ C) ∧
        (∀ w ∈ q.support, w ∈ p.support) := by
  induction p with
  | nil =>
    left
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hv
  | @cons a b c hadj rest ih =>
    rcases ih hv with hrest | ⟨k, z', q, hk, hz', hadj', hqC, hqsub⟩
    · by_cases haC : a ∈ C
      · left
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact haC
        · exact hrest z hz
      · right
        have hbC : b ∈ C := hrest b rest.start_mem_support
        have haK : a ∈ K := by
          by_contra haK
          exact haC (ComponentCompl.mem_of_adj b a hbC haK hadj.symm)
        exact ⟨a, b, rest, haK, hbC, hadj, hrest, fun w hw ↦ List.mem_cons_of_mem a hw⟩
    · right
      exact ⟨k, z', q, hk, hz', hadj', hqC, fun w hw ↦ List.mem_cons_of_mem a (hqsub w hw)⟩

/-- Monotonicity of `GraphEnd.endComponent`: enlarging the finite cut shrinks the end-component. -/
theorem GraphEnd.endComponent_subset_of_subset (ω : G.GraphEnd) {K₁ K₂ : Set V}
    (hK₁ : K₁.Finite) (hK₂ : K₂.Finite) (hsub : K₁ ⊆ K₂) :
    (ω.endComponent hK₂ : Set V) ⊆ (ω.endComponent hK₁ : Set V) := by
  induction ω using GraphEnd.ind with
  | h r =>
    intro v hv
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hK₁
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK₂
    let N := max N₁ N₂
    have hr1 : r.val N ∈ r.endComponent hK₁ := hN₁ N (le_max_left _ _)
    have hr2 : r.val N ∈ r.endComponent hK₂ := hN₂ N (le_max_right _ _)
    obtain ⟨p, hp⟩ := exists_walk_avoiding_of_mem_componentCompl hr2 hv
    exact mem_componentCompl_of_walk_avoiding hr1 p (fun z hz hK ↦ hp z hz (hsub hK))

/-- Ray walk of `d` consecutive steps starting at index `a`. -/
def Ray.walkAdd (r : G.Ray) (a : ℕ) : ∀ d : ℕ, G.Walk (r.val a) (r.val (a + d))
  | 0 => Walk.nil
  | d + 1 => (r.walkAdd a d).concat (r.adj (a + d))

/-- A ray walk segment from index `a` to index `b` (`a ≤ b`). -/
def Ray.walkOfLe (r : G.Ray) {a b : ℕ} (h : a ≤ b) : G.Walk (r.val a) (r.val b) :=
  (r.walkAdd a (b - a)).copy rfl (congrArg r.val (Nat.add_sub_of_le h))

lemma Ray.support_walkAdd_subset (r : G.Ray) (a d : ℕ) :
    ∀ z ∈ (r.walkAdd a d).support, ∃ t, a ≤ t ∧ t ≤ a + d ∧ r.val t = z := by
  induction d with
  | zero =>
    intro z hz
    rw [Ray.walkAdd, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, le_rfl, le_rfl, hz.symm⟩
  | succ d ih =>
    intro z hz
    rw [Ray.walkAdd, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨t, ht1, ht2, rfl⟩ := ih z hz
      exact ⟨t, ht1, by omega, rfl⟩
    · exact ⟨a + (d + 1), by omega, le_rfl, rfl⟩

theorem Ray.support_walkOfLe_subset (r : G.Ray) {a b : ℕ} (h : a ≤ b) :
    ∀ z ∈ (r.walkOfLe h).support, ∃ t, a ≤ t ∧ t ≤ b ∧ r.val t = z := by
  intro z hz
  rw [Ray.walkOfLe, Walk.support_copy] at hz
  obtain ⟨t, ht1, ht2, rfl⟩ := r.support_walkAdd_subset a (b - a) z hz
  exact ⟨t, ht1, by omega, rfl⟩

theorem Ray.connected_induce_Icc (r : G.Ray) {a b : ℕ} (hab : a ≤ b) :
    (G.induce (r.val '' Set.Icc a b)).Connected := by
  refine (connected_iff _).mpr ⟨?_, ⟨⟨r.val a, a, ⟨le_rfl, hab⟩, rfl⟩⟩⟩
  have hreach : ∀ d (hd : a + d ≤ b),
      (G.induce (r.val '' Set.Icc a b)).Reachable
        ⟨r.val a, a, ⟨le_rfl, hab⟩, rfl⟩
        ⟨r.val (a + d), a + d, ⟨Nat.le_add_right a d, hd⟩, rfl⟩ := by
    intro d
    induction d with
    | zero => intro _; exact .refl _
    | succ d ih =>
      intro hd
      have h1 : a + d ≤ b := by omega
      have hstep : (G.induce (r.val '' Set.Icc a b)).Adj
          ⟨r.val (a + d), a + d, ⟨Nat.le_add_right a d, h1⟩, rfl⟩
          ⟨r.val (a + (d + 1)), a + (d + 1),
            ⟨Nat.le_add_right a (d + 1), hd⟩, rfl⟩ := r.adj (a + d)
      exact (ih h1).trans hstep.reachable
  rintro ⟨_, t₁, ⟨ht₁a, ht₁b⟩, rfl⟩ ⟨_, t₂, ⟨ht₂a, ht₂b⟩, rfl⟩
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le ht₁a
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le ht₂a
  exact (hreach d₁ ht₁b).symm.trans (hreach d₂ ht₂b)

theorem Ray.mem_range_of_mem_support_walkOfLe (r : G.Ray) {a b : ℕ} (h : a ≤ b)
    {z : V} (hz : z ∈ (r.walkOfLe h).support) : z ∈ Set.range r.val := by
  obtain ⟨t, -, -, rfl⟩ := r.support_walkOfLe_subset h z hz
  exact ⟨t, rfl⟩

lemma Walk.IsPath.getVert_ne_endpoints {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) :
    p.getVert i ≠ u ∧ p.getVert i ≠ v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hp.getVert_eq_start_iff (le_of_lt hil)] at h; omega
  · rw [hp.getVert_eq_end_iff (le_of_lt hil)] at h; omega

/-- Concatenating an infinite sequence of walks `p j : G.Walk (v j) (v (j + 1))` of positive length
into a vertex sequence `ℕ → V`. -/
private noncomputable def concatWalkSeq {v : ℕ → V} (p : ∀ j, G.Walk (v j) (v (j + 1)))
    (hlen : ∀ j, 1 ≤ (p j).length) : ℕ → V :=
  let cum : ℕ → ℕ := Nat.rec 0 (fun j c ↦ c + (p j).length)
  fun t ↦
    have hex : ∃ j, t < cum (j + 1) := by
      have hge : ∀ j, j ≤ cum j := fun j ↦ by
        induction j with
        | zero => exact le_rfl
        | succ j ih =>
          have := hlen j
          change j + 1 ≤ cum j + (p j).length
          omega
      exact ⟨t, by have := hge (t + 1); omega⟩
    let j := Nat.find hex
    (p j).getVert (t - cum j)

private lemma concatWalkSeq_spec {v : ℕ → V} (p : ∀ j, G.Walk (v j) (v (j + 1)))
    (hlen : ∀ j, 1 ≤ (p j).length) :
    let cum : ℕ → ℕ := Nat.rec 0 (fun j c ↦ c + (p j).length)
    (∀ j, cum j < cum (j + 1)) ∧
    (∀ t, ∃ j r, r < (p j).length ∧ t = cum j + r ∧
      concatWalkSeq p hlen t = (p j).getVert r) ∧
    (∀ t, G.Adj (concatWalkSeq p hlen t) (concatWalkSeq p hlen (t + 1))) := by
  classical
  let cum : ℕ → ℕ := Nat.rec 0 (fun j c ↦ c + (p j).length)
  have hcum_succ : ∀ j, cum (j + 1) = cum j + (p j).length := fun _ ↦ rfl
  have hcum_lt : ∀ j, cum j < cum (j + 1) := fun j ↦ by
    rw [hcum_succ]; have := hlen j; omega
  have hcum_mono : StrictMono cum := strictMono_nat_of_lt_succ hcum_lt
  have hge : ∀ j, j ≤ cum j := fun j ↦ by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [hcum_succ]; have := hlen j; omega
  have hfind_eq : ∀ t j, cum j ≤ t → t < cum (j + 1) →
      concatWalkSeq p hlen t = (p j).getVert (t - cum j) := by
    intro t j h1 h2
    have hex : ∃ k, t < cum (k + 1) := ⟨t, by have := hge (t + 1); omega⟩
    change (p (Nat.find hex)).getVert (t - cum (Nat.find hex)) = (p j).getVert (t - cum j)
    have hidx : Nat.find hex = j := by
      apply le_antisymm
      · exact Nat.find_min' hex h2
      · by_contra hlt
        push Not at hlt
        have hlt2 := Nat.find_spec hex
        have hle := hcum_mono.monotone (show Nat.find hex + 1 ≤ j by omega)
        omega
    rw [hidx]
  have hdecomp : ∀ t, ∃ j r, r < (p j).length ∧ t = cum j + r ∧
      concatWalkSeq p hlen t = (p j).getVert r := by
    intro t
    have hex : ∃ k, t < cum (k + 1) := ⟨t, by have := hge (t + 1); omega⟩
    have hj_lt : t < cum (Nat.find hex + 1) := Nat.find_spec hex
    have hj_le : cum (Nat.find hex) ≤ t := by
      cases hfj : Nat.find hex with
      | zero => exact Nat.zero_le t
      | succ j' =>
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex (m := j') (by omega) hlt
    refine ⟨Nat.find hex, t - cum (Nat.find hex), ?_, ?_,
      hfind_eq t (Nat.find hex) hj_le hj_lt⟩
    · rw [hcum_succ] at hj_lt; omega
    · omega
  refine ⟨hcum_lt, hdecomp, fun t ↦ ?_⟩
  obtain ⟨j, r, hr, ht, heq⟩ := hdecomp t
  rw [heq]
  by_cases hlast : r + 1 < (p j).length
  · have h1 : cum j ≤ t + 1 := by omega
    have h2 : t + 1 < cum (j + 1) := by rw [hcum_succ]; omega
    rw [hfind_eq (t + 1) j h1 h2, show t + 1 - cum j = r + 1 by omega]
    exact (p j).adj_getVert_succ hr
  · have hreq : r + 1 = (p j).length := by omega
    have ht1 : t + 1 = cum (j + 1) := by rw [hcum_succ]; omega
    have h1 : cum (j + 1) ≤ t + 1 := by omega
    have h2 : t + 1 < cum (j + 2) := by rw [ht1]; exact hcum_lt (j + 1)
    rw [hfind_eq (t + 1) (j + 1) h1 h2, show t + 1 - cum (j + 1) = 0 by omega, Walk.getVert_zero]
    have hadj := (p j).adj_getVert_succ hr
    rwa [hreq, Walk.getVert_length] at hadj

end ComponentAndRayHelpers

/-! ### 1. Locally-Finite Halin's Ray Theorem -/

section LocallyFiniteHalin

variable {V : Type u} (G : SimpleGraph V)

/-- Vertex-set separation predicate for walks from `A` to `B`. -/
private def Separates (A B : Set V) (S : Finset V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ S

/-- Walk-ball of radius `r` around a basepoint `v₀`. -/
private def walkBall (v₀ : V) (r : ℕ) : Set V :=
  {v : V | ∃ p : G.Walk v₀ v, p.length ≤ r}

private lemma walkBall_finite [G.LocallyFinite] (v₀ : V) (r : ℕ) :
    (walkBall G v₀ r).Finite := by
  have h := finite_walk_ball_of_locallyFinite G (Set.finite_singleton v₀) r
  exact h.subset (fun v ⟨p, hp⟩ ↦ ⟨v₀, rfl, p, hp⟩)

private lemma walkBall_mono {v₀ : V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    walkBall G v₀ r₁ ⊆ walkBall G v₀ r₂ :=
  fun _ ⟨p, hp⟩ ↦ ⟨p, hp.trans h⟩

private lemma walkBall_adj {v₀ u v : V} {r : ℕ}
    (hu : u ∈ walkBall G v₀ r) (huv : G.Adj u v) : v ∈ walkBall G v₀ (r + 1) :=
  let ⟨p, hp⟩ := hu; ⟨p.concat huv, by rw [Walk.length_concat]; omega⟩

private lemma walkBall_exhaust (hconn : G.Connected) (v₀ : V) (F : Finset V) :
    ∃ r, (F : Set V) ⊆ walkBall G v₀ r := by
  classical
  have hreach : ∀ v ∈ F, ∃ r, v ∈ walkBall G v₀ r := fun v _ ↦ by
    obtain ⟨p⟩ := hconn v₀ v
    exact ⟨p.length, p, le_rfl⟩
  choose rad hrad using hreach
  refine ⟨F.attach.sup (fun x ↦ rad x.val x.property), fun v hv ↦ ?_⟩
  exact walkBall_mono G (Finset.le_sup (f := fun x : {x // x ∈ F} ↦ rad x.val x.property)
    (Finset.mem_attach F ⟨v, hv⟩)) (hrad v hv)

/-- Extract `k` pairwise disjoint rays in a thick end `ω`. -/
private lemma exists_fin_disjoint_rays_of_isThick {ω : G.GraphEnd}
    (hthick : ω.IsThick) (k : ℕ) :
    ∃ f : Fin k → G.Ray, (∀ i, (f i).toEnd = ω) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (f i).val) (Set.range (f j).val)) := by
  classical
  have hnot : ¬ ω.endSize ≤ (k : ℕ∞) := by
    rw [hthick]; simp
  rw [GraphEnd.endSize_le_iff] at hnot
  push Not at hnot
  obtain ⟨R, hRmem, hRdisj, hRcard⟩ := hnot
  have hle : (k : ℕ∞) ≤ R.encard := le_of_lt hRcard
  obtain ⟨F, hFR, hFcard⟩ : ∃ F : Finset G.Ray, (F : Set G.Ray) ⊆ R ∧ F.card = k := by
    rcases R.finite_or_infinite with hfin | hinf
    · have hle' : k ≤ hfin.toFinset.card := by
        have h1 : (hfin.toFinset.card : ℕ∞) = R.encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
        rw [← h1] at hle
        exact_mod_cast hle
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hle'
      exact ⟨F, fun x hx ↦ hfin.mem_toFinset.mp (hFsub hx), hFcard⟩
    · exact hinf.exists_subset_card_eq k
  let e : Fin k ≃ {x // x ∈ F} := (Fintype.equivFinOfCardEq (by simp [hFcard])).symm
  refine ⟨fun i ↦ (e i).val, fun i ↦ hRmem _ (hFR (e i).property), fun i j hij ↦ ?_⟩
  have hne : (e i).val ≠ (e j).val := fun h ↦ hij (e.injective (Subtype.ext h))
  exact hRdisj (hFR (e i).property) (hFR (e j).property) hne

/-- A minimal separator layer for a locally finite graph with thick end `ω`. -/
private structure HalinLayer [G.LocallyFinite] (v₀ : V) (ω : G.GraphEnd) where
  m : ℕ
  R : ℕ
  S : Finset V
  hm_pos : 1 ≤ m
  hm_lt_R : m + 1 ≤ R
  hsep : Separates G (walkBall G v₀ m) (ω.endComponent (walkBall_finite G v₀ R) : Set V) S
  hmin : ∀ r ≥ R, ∀ T : Finset V,
    Separates G (S : Set V) (ω.endComponent (walkBall_finite G v₀ r) : Set V) T →
      S.card ≤ T.card
  hsub : ∀ (K : Set V) (hK : K.Finite), K ⊆ walkBall G v₀ (m - 1) →
    (S : Set V) ⊆ (ω.endComponent hK : Set V) ∧
    (ω.endComponent (S : Set V).toFinite : Set V) ⊆ (ω.endComponent hK : Set V)

private lemma exists_halinLayer_step [G.LocallyFinite] (hconn : G.Connected) (v₀ : V)
    {ω : G.GraphEnd} (hthick : ω.IsThick) (k m₀ : ℕ) :
    ∃ L : HalinLayer G v₀ ω, m₀ ≤ L.m ∧ k ≤ L.S.card := by
  classical
  let B := walkBall G v₀
  have hB_fin := walkBall_finite G v₀
  let C : ℕ → Set V := fun r ↦ (ω.endComponent (hB_fin r) : Set V)
  have hC_anti : ∀ {r₁ r₂}, r₁ ≤ r₂ → C r₂ ⊆ C r₁ :=
    fun h ↦ ω.endComponent_subset_of_subset (hB_fin _) (hB_fin _) (walkBall_mono G h)
  obtain ⟨f, hfω, hfdisj⟩ := exists_fin_disjoint_rays_of_isThick G hthick k
  let starts : Finset V := Finset.univ.image (fun i : Fin k ↦ (f i).val 0)
  obtain ⟨m₁, hm₁⟩ := walkBall_exhaust G hconn v₀ starts
  let m := max (max m₀ 1) m₁
  have hm_ge : m₀ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm_pos : 1 ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hlb : ∀ r (S : Finset V), Separates G (B m) (C r) S → k ≤ S.card := by
    intro r S hsep
    have hhit : ∀ i : Fin k, ∃ z ∈ S, z ∈ Set.range (f i).val := by
      intro i
      have hstart : (f i).val 0 ∈ B m := walkBall_mono G (le_max_right _ _)
        (hm₁ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      obtain ⟨N, hN⟩ := (f i).eventually_mem_endComponent (hB_fin r)
      have hend : (f i).val N ∈ C r := by
        change (f i).val N ∈ ω.endComponent (hB_fin r)
        have hcomp : (f i).endComponent (hB_fin r) = ω.endComponent (hB_fin r) := by
          rw [← hfω i]; rfl
        rw [← hcomp]; exact hN N le_rfl
      obtain ⟨z, hz, hzS⟩ := hsep hstart hend ((f i).walkOfLe (Nat.zero_le N))
      exact ⟨z, hzS, (f i).mem_range_of_mem_support_walkOfLe (Nat.zero_le N) hz⟩
    choose g hgS hgr using hhit
    have hginj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hfdisj hne) (hgr i) (hij ▸ hgr j)
    have hsub : Finset.univ.image g ⊆ S := by
      intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hgS i
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hexD : ∃ d : ℕ, ∃ r ≥ m + 1,
      ∃ S : Finset V, S.card = d ∧ Separates G (B m) (C r) S := by
    let S₀ := (hB_fin (m + 1)).toFinset
    refine ⟨S₀.card, m + 1, le_rfl, S₀, rfl, fun a _ ha _ p ↦ ?_⟩
    exact ⟨a, p.start_mem_support,
      (Set.Finite.mem_toFinset _).mpr (walkBall_mono G (by omega) ha)⟩
  let d := Nat.find hexD
  obtain ⟨R, hR, S, hScard, hSsep⟩ := Nat.find_spec hexD
  have hd_min : ∀ r ≥ m + 1, ∀ T : Finset V, Separates G (B m) (C r) T → d ≤ T.card :=
    fun r hr T hT ↦ Nat.find_min' hexD ⟨r, hr, T, rfl, hT⟩
  refine ⟨{
    m := m
    R := R
    S := S
    hm_pos := hm_pos
    hm_lt_R := hR
    hsep := hSsep
    hmin := fun r hr T hT ↦ by
      rw [hScard]
      apply hd_min r (hR.trans hr) T
      intro a b ha hb p
      obtain ⟨s, hs, hsS⟩ := hSsep ha (hC_anti hr hb) p
      obtain ⟨t, ht, htT⟩ := hT hsS hb (p.dropUntil s hs)
      exact ⟨t, Walk.support_dropUntil_subset_support p hs ht, htT⟩
    hsub := fun K hK hKB ↦ by
      let UK := ω.endComponent hK
      have hCR_UK : C R ⊆ (UK : Set V) :=
        ω.endComponent_subset_of_subset hK (hB_fin R) (hKB.trans (walkBall_mono G (by omega)))
      have hS_sub : (S : Set V) ⊆ (UK : Set V) := by
        let S' : Finset V := S.filter (fun v ↦ v ∈ (UK : Set V))
        have hS'sep : Separates G (B m) (C R) S' := by
          intro a b ha hb p
          rcases exists_entry_into_componentCompl (hCR_UK hb) p with
            hall | ⟨z, z', q, hzK, _, hadj, hqU, hqsub⟩
          · obtain ⟨s, hs, hsS⟩ := hSsep ha hb p
            exact ⟨s, hs, Finset.mem_filter.mpr ⟨hsS, hall s hs⟩⟩
          · have hz'Bm : z' ∈ B m := by
              have h1 := walkBall_adj G (hKB hzK) hadj
              rwa [show m - 1 + 1 = m by omega] at h1
            obtain ⟨s, hs, hsS⟩ := hSsep hz'Bm hb q
            exact ⟨s, hqsub s hs, Finset.mem_filter.mpr ⟨hsS, hqU s hs⟩⟩
        have hcard_le : S.card ≤ S'.card := by
          rw [hScard]; exact hd_min R hR S' hS'sep
        have hS'_eq : S' = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) hcard_le
        intro s hs
        exact (Finset.mem_filter.mp (hS'_eq.symm ▸ Finset.mem_coe.mp hs)).2
      refine ⟨hS_sub, fun v hv ↦ ?_⟩
      obtain ⟨r₀, hr₀⟩ := walkBall_exhaust G hconn v₀ S
      let rstar := max R r₀
      have hCrstar_US : C rstar ⊆ (ω.endComponent (S : Set V).toFinite : Set V) :=
        ω.endComponent_subset_of_subset (S : Set V).toFinite (hB_fin rstar)
          (hr₀.trans (walkBall_mono G (le_max_right _ _)))
      have hCrstar_UK : C rstar ⊆ (UK : Set V) := (hC_anti (le_max_left _ _)).trans hCR_UK
      obtain ⟨b, hb⟩ := (ω.endComponent (hB_fin rstar)).nonempty
      obtain ⟨p, hp⟩ := exists_walk_avoiding_of_mem_componentCompl hv (hCrstar_US hb)
      rcases exists_entry_into_componentCompl (hCrstar_UK hb) p with
        hall | ⟨z, z', q, hzK, _, hadj, _, hqsub⟩
      · exact hall v p.start_mem_support
      · exfalso
        have hz'Bm : z' ∈ B m := by
          have h1 := walkBall_adj G (hKB hzK) hadj
          rwa [show m - 1 + 1 = m by omega] at h1
        obtain ⟨s, hs, hsS⟩ := hSsep hz'Bm (hC_anti (le_max_left _ _) hb) q
        exact hp s (hqsub s hs) (Finset.mem_coe.mpr hsS)
  }, hm_ge, hlb R S hSsep⟩

/-- Recursive sequence of nested `HalinLayer`s (defined top-level to keep `whnf` fast). -/
private noncomputable def halinLayerSeq [G.LocallyFinite] (hconn : G.Connected) (v₀ : V)
    {ω : G.GraphEnd} (hthick : ω.IsThick) : ℕ → HalinLayer G v₀ ω
  | 0 => (exists_halinLayer_step G hconn v₀ hthick 1 1).choose
  | n + 1 =>
    let L := halinLayerSeq hconn v₀ hthick n
    let rS := (walkBall_exhaust G hconn v₀ L.S).choose
    (exists_halinLayer_step G hconn v₀ hthick (L.S.card + 1)
      (max (rS + 1) (max (L.R + 1) (L.m + 1)))).choose

private lemma halinLayerSeq_step [G.LocallyFinite] (hconn : G.Connected) (v₀ : V)
    {ω : G.GraphEnd} (hthick : ω.IsThick) (n : ℕ) :
    let L₁ := halinLayerSeq G hconn v₀ hthick n
    let L₂ := halinLayerSeq G hconn v₀ hthick (n + 1)
    (L₁.S : Set V) ⊆ walkBall G v₀ (L₂.m - 1) ∧
    L₁.R < L₂.m ∧ L₁.m < L₂.m ∧ L₁.S.card + 1 ≤ L₂.S.card := by
  let L₁ := halinLayerSeq G hconn v₀ hthick n
  let rS := (walkBall_exhaust G hconn v₀ L₁.S).choose
  have hrS : (L₁.S : Set V) ⊆ walkBall G v₀ rS :=
    (walkBall_exhaust G hconn v₀ L₁.S).choose_spec
  have hsp := (exists_halinLayer_step G hconn v₀ hthick (L₁.S.card + 1)
    (max (rS + 1) (max (L₁.R + 1) (L₁.m + 1)))).choose_spec
  have hdef : halinLayerSeq G hconn v₀ hthick (n + 1) =
      (exists_halinLayer_step G hconn v₀ hthick (L₁.S.card + 1)
        (max (rS + 1) (max (L₁.R + 1) (L₁.m + 1)))).choose := rfl
  change (L₁.S : Set V) ⊆ walkBall G v₀ ((halinLayerSeq G hconn v₀ hthick (n + 1)).m - 1) ∧
    L₁.R < (halinLayerSeq G hconn v₀ hthick (n + 1)).m ∧
    L₁.m < (halinLayerSeq G hconn v₀ hthick (n + 1)).m ∧
    L₁.S.card + 1 ≤ (halinLayerSeq G hconn v₀ hthick (n + 1)).S.card
  rw [hdef]
  have hm_ge := hsp.1
  exact ⟨hrS.trans (walkBall_mono G (by omega)), by omega, by omega, hsp.2⟩

/-- Menger linking between two consecutive `HalinLayer`s. -/
private lemma exists_halinLayer_paths [G.LocallyFinite] (hconn : G.Connected) (v₀ : V)
    {ω : G.GraphEnd} (L₁ L₂ : HalinLayer G v₀ ω)
    (hS1_ball : (L₁.S : Set V) ⊆ walkBall G v₀ (L₂.m - 1))
    (hR_lt : L₁.R < L₂.m) :
    let U₁ : Set V := (ω.endComponent (L₁.S : Set V).toFinite : Set V)
    let U₂ : Set V := (ω.endComponent (L₂.S : Set V).toFinite : Set V)
    ∃ (nxt : {x // x ∈ L₁.S} → {y // y ∈ L₂.S})
      (P : ∀ x : {x // x ∈ L₁.S}, G.Walk x.val (nxt x).val),
      Function.Injective nxt ∧
      (∀ x, (P x).IsPath) ∧
      (∀ x, 1 ≤ (P x).length) ∧
      (∀ x z, z ∈ (P x).support → z ≠ x.val → z ≠ (nxt x).val →
        z ∈ U₁ \ ((L₂.S : Set V) ∪ U₂)) ∧
      Pairwise (fun x₁ x₂ ↦ (P x₁).support.Disjoint (P x₂).support) := by
  classical
  let U₁ : Set V := (ω.endComponent (L₁.S : Set V).toFinite : Set V)
  let U₂ : Set V := (ω.endComponent (L₂.S : Set V).toFinite : Set V)
  have hstep : (L₂.S : Set V) ⊆ U₁ ∧ U₂ ⊆ U₁ :=
    L₂.hsub (L₁.S : Set V) (L₁.S : Set V).toFinite hS1_ball
  have hSU₁ : Disjoint (L₁.S : Set V) U₁ :=
    ComponentCompl.disjoint_right (ω.endComponent (L₁.S : Set V).toFinite)
  have hno_small : ¬ ∃ T : Finset V, T.card < L₁.S.card ∧
      Separates G (L₁.S : Set V) (L₂.S : Set V) T := by
    rintro ⟨T, hTcard, hTsep⟩
    obtain ⟨r₀, hr₀⟩ := walkBall_exhaust G hconn v₀ L₂.S
    let rstar := max L₂.R r₀
    have hR1_le : L₁.R ≤ rstar := by have := L₂.hm_lt_R; omega
    have hTsepC : Separates G (L₁.S : Set V)
        (ω.endComponent (walkBall_finite G v₀ rstar) : Set V) T := by
      intro a b ha hb p
      have haBm : a ∈ walkBall G v₀ L₂.m := walkBall_mono G (by omega) (hS1_ball ha)
      have hbCR : b ∈ (ω.endComponent (walkBall_finite G v₀ L₂.R) : Set V) :=
        ω.endComponent_subset_of_subset (walkBall_finite G v₀ L₂.R)
          (walkBall_finite G v₀ rstar) (walkBall_mono G (le_max_left _ _)) hb
      obtain ⟨t, ht, htS2⟩ := L₂.hsep haBm hbCR p
      obtain ⟨z, hz, hzT⟩ := hTsep ha htS2 (p.takeUntil t ht)
      exact ⟨z, Walk.support_takeUntil_subset_support p ht hz, hzT⟩
    have hge := L₁.hmin rstar hR1_le T hTsepC
    omega
  rcases exists_disjoint_paths_or_separator_lt G (L₁.S : Set V) (L₂.S : Set V) L₁.S.card with
    ⟨a, b, Q, ha, hb, hQpath, hQint, hQdisj⟩ | ⟨T, hTcard, hTsep⟩
  · have hainj : Function.Injective a := fun i j hij ↦ by
      by_contra hne
      have hmem : a i ∈ (Q j).support := by rw [hij]; exact (Q j).start_mem_support
      exact List.disjoint_left.mp (hQdisj hne) (Q i).start_mem_support hmem
    have ha_surj : ∀ x : {x // x ∈ L₁.S}, ∃ i : Fin L₁.S.card, a i = x.val := by
      have himg : Finset.univ.image a = L₁.S := Finset.eq_of_subset_of_card_le
        (fun v hv ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_coe.mp (ha i))
        (by rw [Finset.card_image_of_injective _ hainj, Finset.card_fin])
      intro x
      have hximg : x.val ∈ Finset.univ.image a := by rw [himg]; exact x.property
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hximg
      exact ⟨i, hi⟩
    choose idx hidx using ha_surj
    have hidx_inj : Function.Injective idx := fun x₁ x₂ h ↦ Subtype.ext (by
      rw [← hidx x₁, ← hidx x₂, h])
    let nxt : {x // x ∈ L₁.S} → {y // y ∈ L₂.S} :=
      fun x ↦ ⟨b (idx x), Finset.mem_coe.mp (hb (idx x))⟩
    let P : ∀ x : {x // x ∈ L₁.S}, G.Walk x.val (nxt x).val :=
      fun x ↦ (Q (idx x)).copy (hidx x) rfl
    have hP_isPath : ∀ x, (P x).IsPath :=
      fun x ↦ (Walk.isPath_copy (Q (idx x)) (hidx x) rfl).mpr (hQpath (idx x))
    refine ⟨nxt, P, ?_, hP_isPath, ?_, ?_, ?_⟩
    · intro x₁ x₂ h
      by_contra hne
      have hidx_ne : idx x₁ ≠ idx x₂ := fun heq ↦ hne (hidx_inj heq)
      have hbeq : b (idx x₁) = b (idx x₂) := congrArg Subtype.val h
      have hmem : b (idx x₁) ∈ (Q (idx x₂)).support := by
        rw [hbeq]; exact (Q (idx x₂)).end_mem_support
      exact List.disjoint_left.mp (hQdisj hidx_ne) (Q (idx x₁)).end_mem_support hmem
    · intro x
      have hne : x.val ≠ (nxt x).val := fun heq ↦
        Set.disjoint_left.mp hSU₁ x.property (hstep.1 (heq ▸ (nxt x).property))
      have hlen_of_ne : ∀ {u v : V} (p : G.Walk u v), u ≠ v → 1 ≤ p.length := by
        rintro u v (_ | _) huv
        · exact (huv rfl).elim
        · simp
      exact hlen_of_ne (P x) hne
    · intro x z hz hzx hznxt
      have hzQ : z ∈ (Q (idx x)).support := by simpa [P] using hz
      have hnotU := hQint (idx x) z hzQ (by rw [hidx x]; exact hzx) hznxt
      have hz_not_S2 : z ∉ (L₂.S : Set V) := hnotU.2
      have hz_in_U1 : z ∈ U₁ := by
        let suf := (P x).dropUntil z hz
        have hsuf_avoid : ∀ w ∈ suf.support, w ∉ (L₁.S : Set V) := by
          intro w hw hwS1
          have hwP : w ∈ (P x).support := Walk.support_dropUntil_subset_support (P x) hz hw
          have hwx : w ≠ x.val := by
            intro hweq
            have hnodup : (P x).support.Nodup := (hP_isPath x).support_nodup
            have hspec := Walk.take_spec (P x) hz
            have hsupp : (P x).support =
                ((P x).takeUntil z hz).support ++ suf.support.tail := by
              rw [← Walk.support_append, hspec]
            rw [hsupp, List.nodup_append] at hnodup
            have hx_left : x.val ∈ ((P x).takeUntil z hz).support :=
              Walk.start_mem_support _
            have hx_tail : x.val ∈ suf.support.tail := by
              have hx_suf : x.val ∈ suf.support := by rw [← hweq]; exact hw
              cases hsuf : suf.support with
              | nil => exact absurd hsuf suf.support_ne_nil
              | cons a l =>
                have ha_eq : a = z := by
                  have := Walk.head_support suf
                  simp only [hsuf, List.head_cons] at this
                  exact this
                rw [hsuf, List.mem_cons] at hx_suf
                rcases hx_suf with hxz | hmem
                · exact (hzx (hxz.trans ha_eq).symm).elim
                · exact hmem
            exact hnodup.2.2 x.val hx_left x.val hx_tail rfl
          have hwnxt : w ≠ (nxt x).val := fun hweq ↦
            Set.disjoint_left.mp hSU₁ hwS1 (hstep.1 (hweq ▸ (nxt x).property))
          exact (hQint (idx x) w (by simpa [P] using hwP)
            (by rw [hidx x]; exact hwx) hwnxt).1 hwS1
        exact mem_componentCompl_of_walk_avoiding (hstep.1 (nxt x).property) suf.reverse (fun w hw ↦
          hsuf_avoid w (by rw [Walk.support_reverse, List.mem_reverse] at hw; exact hw))
      have hz_not_U2 : z ∉ U₂ := by
        intro hzU2
        have hpre_avoid : ∀ w ∈ ((P x).takeUntil z hz).support, w ∉ (L₂.S : Set V) := by
          intro w hw hwS2
          have hwP : w ∈ (P x).support := Walk.support_takeUntil_subset_support (P x) hz hw
          have hwnxt : w ≠ (nxt x).val := fun hweq ↦
            Walk.endpoint_notMem_support_takeUntil (hP_isPath x) hz hznxt.symm (hweq ▸ hw)
          have hwx : w ≠ x.val := fun hweq ↦
            Set.disjoint_left.mp hSU₁ (hweq ▸ x.property) (hstep.1 hwS2)
          exact (hQint (idx x) w (by simpa [P] using hwP)
            (by rw [hidx x]; exact hwx) hwnxt).2 hwS2
        obtain ⟨r₀, hr₀⟩ := walkBall_exhaust G hconn v₀ L₂.S
        let rstar := max L₂.R r₀
        have hCrstar_U2 : (ω.endComponent (walkBall_finite G v₀ rstar) : Set V) ⊆ U₂ :=
          ω.endComponent_subset_of_subset (L₂.S : Set V).toFinite (walkBall_finite G v₀ rstar)
            (hr₀.trans (walkBall_mono G (le_max_right _ _)))
        obtain ⟨c, hc⟩ := (ω.endComponent (walkBall_finite G v₀ rstar)).nonempty
        obtain ⟨q, hq⟩ := exists_walk_avoiding_of_mem_componentCompl hzU2 (hCrstar_U2 hc)
        have hxBm : x.val ∈ walkBall G v₀ L₂.m := walkBall_mono G (by omega) (hS1_ball x.property)
        have hcCR : c ∈ (ω.endComponent (walkBall_finite G v₀ L₂.R) : Set V) :=
          ω.endComponent_subset_of_subset (walkBall_finite G v₀ L₂.R)
            (walkBall_finite G v₀ rstar) (walkBall_mono G (le_max_left _ _)) hc
        obtain ⟨s, hs, hsS2⟩ := L₂.hsep hxBm hcCR (((P x).takeUntil z hz).append q)
        rw [Walk.support_append, List.mem_append] at hs
        rcases hs with h1 | h2
        · exact hpre_avoid s h1 (Finset.mem_coe.mpr hsS2)
        · exact hq s (List.mem_of_mem_tail h2) (Finset.mem_coe.mpr hsS2)
      exact ⟨hz_in_U1, fun h ↦ h.elim hz_not_S2 hz_not_U2⟩
    · intro x₁ x₂ hne
      simpa [P] using hQdisj (fun heq ↦ hne (hidx_inj heq))
  · exact (hno_small ⟨T, hTcard, fun a b ha hb p ↦ hTsep ha hb p⟩).elim

/-- **Locally-Finite Halin's Ray Theorem**: in any connected locally finite graph $G$, every thick
end $\omega$ contains countably many pairwise vertex-disjoint rays. -/
theorem exists_pairwise_disjoint_rays_of_isThick [G.LocallyFinite] (hconn : G.Connected)
    {ω : G.GraphEnd} (hthick : ω.IsThick) :
    ∃ R : ℕ → G.Ray, (∀ i, (R i).toEnd = ω) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (R i).val) (Set.range (R j).val)) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let lay : ℕ → HalinLayer G v₀ ω := halinLayerSeq G hconn v₀ hthick
  let S : ℕ → Finset V := fun n ↦ (lay n).S
  let U : ℕ → Set V := fun n ↦ (ω.endComponent (S n : Set V).toFinite : Set V)
  let W : ℕ → Set V := fun n ↦ U n \ ((S (n + 1) : Set V) ∪ U (n + 1))
  have hS0_pos : 1 ≤ (S 0).card :=
    (exists_halinLayer_step G hconn v₀ hthick 1 1).choose_spec.2
  have hnext_spec : ∀ n,
      (S n : Set V) ⊆ walkBall G v₀ ((lay (n + 1)).m - 1) ∧
      (lay n).R < (lay (n + 1)).m ∧ (lay n).m < (lay (n + 1)).m ∧
      (S n).card + 1 ≤ (S (n + 1)).card :=
    fun n ↦ halinLayerSeq_step G hconn v₀ hthick n
  have hm_mono : StrictMono (fun n ↦ (lay n).m) :=
    strictMono_nat_of_lt_succ (fun n ↦ (hnext_spec n).2.2.1)
  have hU_step : ∀ n, (S (n + 1) : Set V) ⊆ U n ∧ U (n + 1) ⊆ U n :=
    fun n ↦ (lay (n + 1)).hsub (S n : Set V) (S n : Set V).toFinite (hnext_spec n).1
  have hU_anti : ∀ {a b}, a ≤ b → U b ⊆ U a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact (hU_step (a + d)).2.trans ih
  have hS_in_U : ∀ {a b}, a < b → (S b : Set V) ⊆ U a := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    exact (hU_step (a + k)).1.trans (hU_anti (Nat.le_add_right a k))
  have hSU_disj : ∀ n, Disjoint (S n : Set V) (U n) :=
    fun n ↦ ComponentCompl.disjoint_right (ω.endComponent (S n : Set V).toFinite)
  have hReg_disj :
      Pairwise (fun a b ↦ Disjoint ((S a : Set V) ∪ W a) ((S b : Set V) ∪ W b)) := by
    have hlt : ∀ {a b}, a < b → Disjoint ((S a : Set V) ∪ W a) ((S b : Set V) ∪ W b) := by
      intro a b hab
      have hSUb : (S b : Set V) ∪ W b ⊆ (S (a + 1) : Set V) ∪ U (a + 1) := by
        intro v hv
        rcases hv with hvS | hvW
        · by_cases heq : b = a + 1
          · exact .inl (heq ▸ hvS)
          · exact .inr (hS_in_U (by omega) hvS)
        · exact .inr (hU_anti (by omega) hvW.1)
      rw [Set.disjoint_left]
      intro v hva hvb
      have hv1 := hSUb hvb
      rcases hva with hvSa | hvWa
      · rcases hv1 with hvSa1 | hvUa1
        · exact Set.disjoint_left.mp (hSU_disj a) hvSa ((hU_step a).1 hvSa1)
        · exact Set.disjoint_left.mp (hSU_disj a) hvSa ((hU_step a).2 hvUa1)
      · exact hvWa.2 hv1
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hMenger : ∀ n, ∃ (nxt : {x // x ∈ S n} → {y // y ∈ S (n + 1)})
      (P : ∀ x : {x // x ∈ S n}, G.Walk x.val (nxt x).val),
      Function.Injective nxt ∧ (∀ x, (P x).IsPath) ∧ (∀ x, 1 ≤ (P x).length) ∧
      (∀ x z, z ∈ (P x).support → z ≠ x.val → z ≠ (nxt x).val → z ∈ W n) ∧
      Pairwise (fun x₁ x₂ ↦ (P x₁).support.Disjoint (P x₂).support) :=
    fun n ↦ exists_halinLayer_paths G hconn v₀ (lay n) (lay (n + 1))
      (hnext_spec n).1 (hnext_spec n).2.1
  choose nxt P hnxt_inj hP_path hP_len hP_int hP_disj using hMenger
  have hstart : ∀ n, ∃ y : {y // y ∈ S n},
      ∀ k, n = k + 1 → ∀ x : {x // x ∈ S k}, (nxt k x).val ≠ y.val := by
    intro n
    cases n with
    | zero =>
      have hne : (S 0).Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨⟨hne.choose, hne.choose_spec⟩, fun _ h ↦ by omega⟩
    | succ k =>
      let img : Finset V := (S k).attach.image (fun x ↦ (nxt k x).val)
      have hcard_lt : img.card < (S (k + 1)).card := by
        have h1 : img.card ≤ (S k).attach.card := Finset.card_image_le
        rw [Finset.card_attach] at h1
        have h2 := (hnext_spec k).2.2.2
        omega
      have hnot_sub : ¬ S (k + 1) ⊆ img := fun hsub ↦ by
        have := Finset.card_le_card hsub; omega
      obtain ⟨y, hyS, hynimg⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨⟨y, hyS⟩, fun k' hk' x heq ↦ ?_⟩
      cases hk'
      exact hynimg (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, heq⟩)
  choose start hstart_fresh using hstart
  let vert : ∀ n j : ℕ, {x // x ∈ S (n + j)} := fun n j ↦
    Nat.rec (motive := fun j ↦ {x // x ∈ S (n + j)}) (start n) (fun j x ↦ nxt (n + j) x) j
  have hvert_ne : ∀ {n₁ n₂ j₁ j₂}, n₁ ≠ n₂ → n₁ + j₁ = n₂ + j₂ →
      (vert n₁ j₁).val ≠ (vert n₂ j₂).val := by
    intro n₁ n₂ j₁ j₂ hne hsum
    wlog hlt : n₁ < n₂ generalizing n₁ n₂ j₁ j₂
    · exact (this hne.symm hsum.symm (by omega)).symm
    induction j₂ generalizing j₁ with
    | zero =>
      obtain ⟨j₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₁ ≠ 0)
      have heq : n₂ = (n₁ + j₁') + 1 := by omega
      intro hval
      exact hstart_fresh n₂ (n₁ + j₁') heq (vert n₁ j₁') hval
    | succ j₂ ih =>
      obtain ⟨j₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₁ ≠ 0)
      have hsum' : n₁ + j₁' = n₂ + j₂ := by omega
      intro hval
      have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : {x // x ∈ S k₁}),
          (nxt k₁ x).val = (nxt k₂ ⟨x.val, hk ▸ x.property⟩).val := by rintro k _ rfl _; rfl
      have hnxt_eq : nxt (n₂ + j₂) ⟨(vert n₁ j₁').val, hsum' ▸ (vert n₁ j₁').property⟩ =
          nxt (n₂ + j₂) (vert n₂ j₂) :=
        Subtype.ext ((hcast (n₁ + j₁') (n₂ + j₂) hsum' (vert n₁ j₁')).symm.trans hval)
      exact ih hsum' (congrArg Subtype.val (hnxt_inj (n₂ + j₂) hnxt_eq))
  let rayFun : ℕ → ℕ → V := fun n ↦
    concatWalkSeq (v := fun j ↦ (vert n j).val) (fun j ↦ P (n + j) (vert n j))
      (fun j ↦ hP_len (n + j) (vert n j))
  have hmem_layer : ∀ n t, ∃ j r, r < (P (n + j) (vert n j)).length ∧
      rayFun n t = (P (n + j) (vert n j)).getVert r ∧
      rayFun n t ∈ (S (n + j) : Set V) ∪ W (n + j) ∧
      rayFun n t ∈ (P (n + j) (vert n j)).support := by
    intro n t
    obtain ⟨_, hdecomp, _⟩ := concatWalkSeq_spec (v := fun j ↦ (vert n j).val)
      (fun j ↦ P (n + j) (vert n j)) (fun j ↦ hP_len (n + j) (vert n j))
    obtain ⟨j, r, hr, -, heq⟩ := hdecomp t
    have heq' : rayFun n t = (P (n + j) (vert n j)).getVert r := heq
    refine ⟨j, r, hr, heq', ?_, by rw [heq']; exact Walk.getVert_mem_support _ r⟩
    rw [heq']
    by_cases hr0 : r = 0
    · rw [hr0, Walk.getVert_zero]; exact .inl (vert n j).property
    · have hne := (hP_path (n + j) (vert n j)).getVert_ne_endpoints (by omega) hr
      exact .inr (hP_int (n + j) (vert n j) _
        (Walk.getVert_mem_support _ r) hne.1 hne.2)
  let R : ℕ → G.Ray := fun n ↦ ⟨rayFun n, fun t₁ t₂ hteq ↦ by
    obtain ⟨_, hdecomp, _⟩ := concatWalkSeq_spec (v := fun j ↦ (vert n j).val)
      (fun j ↦ P (n + j) (vert n j)) (fun j ↦ hP_len (n + j) (vert n j))
    obtain ⟨j₁, r₁, hr₁, ht₁, heq₁⟩ := hdecomp t₁
    obtain ⟨j₂, r₂, hr₂, ht₂, heq₂⟩ := hdecomp t₂
    have heq₁' : rayFun n t₁ = (P (n + j₁) (vert n j₁)).getVert r₁ := heq₁
    have heq₂' : rayFun n t₂ = (P (n + j₂) (vert n j₂)).getVert r₂ := heq₂
    have h1 : rayFun n t₁ ∈ (S (n + j₁) : Set V) ∪ W (n + j₁) := by
      rw [heq₁']
      by_cases hr0 : r₁ = 0
      · rw [hr0, Walk.getVert_zero]; exact .inl (vert n j₁).property
      · have hne := (hP_path (n + j₁) (vert n j₁)).getVert_ne_endpoints (by omega) hr₁
        exact .inr (hP_int (n + j₁) (vert n j₁) _
          (Walk.getVert_mem_support _ r₁) hne.1 hne.2)
    have h2 : rayFun n t₂ ∈ (S (n + j₂) : Set V) ∪ W (n + j₂) := by
      rw [heq₂']
      by_cases hr0 : r₂ = 0
      · rw [hr0, Walk.getVert_zero]; exact .inl (vert n j₂).property
      · have hne := (hP_path (n + j₂) (vert n j₂)).getVert_ne_endpoints (by omega) hr₂
        exact .inr (hP_int (n + j₂) (vert n j₂) _
          (Walk.getVert_mem_support _ r₂) hne.1 hne.2)
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hReg_disj (by omega : n + j₁ ≠ n + j₂)) h1 (hteq ▸ h2)
    subst hj_eq
    have hr_eq : r₁ = r₂ := (hP_path (n + j₁) (vert n j₁)).getVert_injOn
      (le_of_lt hr₁) (le_of_lt hr₂) (heq₁'.symm.trans (hteq.trans heq₂'))
    omega,
    (concatWalkSeq_spec (v := fun j ↦ (vert n j).val)
      (fun j ↦ P (n + j) (vert n j)) (fun j ↦ hP_len (n + j) (vert n j))).2.2⟩
  refine ⟨R, fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_⟩
  · rw [GraphEnd.eq_iff_endComponent_eq]
    intro K hK
    rw [GraphEnd.endComponent_toEnd, Ray.endComponent_eq_iff]
    obtain ⟨rK, hrK⟩ := walkBall_exhaust G hconn v₀ hK.toFinset
    have hK_sub : K ⊆ walkBall G v₀ rK :=
      fun v hv ↦ hrK (Finset.mem_coe.mpr (hK.mem_toFinset.mpr hv))
    let cum : ℕ → ℕ := Nat.rec 0 (fun j c ↦ c + (P (n + j) (vert n j)).length)
    refine ⟨cum (rK + 1), fun t ht ↦ ?_⟩
    obtain ⟨hcum_lt, hdecomp, _⟩ := concatWalkSeq_spec (v := fun j ↦ (vert n j).val)
      (fun j ↦ P (n + j) (vert n j)) (fun j ↦ hP_len (n + j) (vert n j))
    obtain ⟨j, r, hr, hteq, heq⟩ := hdecomp t
    have heq' : rayFun n t = (P (n + j) (vert n j)).getVert r := heq
    have hteq' : t = cum j + r := hteq
    have hj_ge : rK + 1 ≤ j := by
      by_contra hlt
      push Not at hlt
      have hcum_mono : StrictMono cum := strictMono_nat_of_lt_succ hcum_lt
      have h1 : t < cum (j + 1) := by
        change t < cum j + (P (n + j) (vert n j)).length; omega
      have h2 : cum (j + 1) ≤ cum (rK + 1) := hcum_mono.monotone (show j + 1 ≤ rK + 1 by omega)
      omega
    have hmem : rayFun n t ∈ (S (n + j) : Set V) ∪ W (n + j) := by
      rw [heq']
      by_cases hr0 : r = 0
      · rw [hr0, Walk.getVert_zero]; exact .inl (vert n j).property
      · have hne := (hP_path (n + j) (vert n j)).getVert_ne_endpoints (by omega) hr
        exact .inr (hP_int (n + j) (vert n j) _
          (Walk.getVert_mem_support _ r) hne.1 hne.2)
    have hm_ge : n + j ≤ (lay (n + j)).m := hm_mono.id_le (n + j)
    have hK_sub' : K ⊆ walkBall G v₀ ((lay (n + j)).m - 1) :=
      hK_sub.trans (walkBall_mono G (by omega))
    have hsub := (lay (n + j)).hsub K hK hK_sub'
    rcases hmem with hS' | hW'
    · exact hsub.1 hS'
    · exact hsub.2 hW'.1
  · dsimp only
    rw [Set.disjoint_left]
    rintro v ⟨t₁, rfl⟩ ⟨t₂, heq⟩
    have heq' : rayFun n₂ t₂ = rayFun n₁ t₁ := heq
    obtain ⟨j₁, -, -, -, hmem₁, hsup₁⟩ := hmem_layer n₁ t₁
    obtain ⟨j₂, -, -, -, hmem₂, hsup₂⟩ := hmem_layer n₂ t₂
    have hsum : n₁ + j₁ = n₂ + j₂ := by
      by_contra hne'
      exact Set.disjoint_left.mp (hReg_disj hne') hmem₁ (heq' ▸ hmem₂)
    have hvert_diff := hvert_ne hne hsum
    have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : {x // x ∈ S k₁}),
        (P k₁ x).support = (P k₂ ⟨x.val, hk ▸ x.property⟩).support := by rintro k _ rfl _; rfl
    let v₁' : {x // x ∈ S (n₂ + j₂)} :=
      ⟨(vert n₁ j₁).val, hsum ▸ (vert n₁ j₁).property⟩
    have hsup₁' : rayFun n₁ t₁ ∈ (P (n₂ + j₂) v₁').support := by
      rw [← hcast (n₁ + j₁) (n₂ + j₂) hsum (vert n₁ j₁)]; exact hsup₁
    have hne_sub : v₁' ≠ vert n₂ j₂ := fun h ↦ hvert_diff (congrArg Subtype.val h)
    exact List.disjoint_left.mp (hP_disj (n₂ + j₂) hne_sub) hsup₁' (heq' ▸ hsup₂)

end LocallyFiniteHalin

/-! ### 2. Infinite 3-Uniform Ramsey, Diagonalization, and Tree Betweenness -/

section RamseyAndTreeBetweenness

/-- Infinite pigeonhole principle into a finite codomain. -/
private lemma exists_infinite_fiber {α : Type*} [Finite α] {S : Set ℕ} (hS : S.Infinite)
    (f : ℕ → α) : ∃ c : α, {n ∈ S | f n = c}.Infinite := by
  by_contra hall
  push Not at hall
  have hfin : (⋃ c : α, {n ∈ S | f n = c}).Finite := Set.finite_iUnion hall
  have hsub : S ⊆ ⋃ c : α, {n ∈ S | f n = c} :=
    fun n hn ↦ Set.mem_iUnion.mpr ⟨f n, hn, rfl⟩
  exact hS (hfin.subset hsub)

/-- Extract a strictly increasing sequence from an infinite set of natural numbers. -/
private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, f n ∈ S := by
  classical
  have hnext : ∀ m, ∃ k ∈ S, m < k := fun m ↦ by
    obtain ⟨k, hkS, hkgt⟩ := (hS.sdiff (Set.finite_le_nat m)).nonempty
    exact ⟨k, hkS, Nat.lt_of_not_ge hkgt⟩
  let f : ℕ → ℕ := Nat.rec (hS.nonempty.choose) (fun _ prev ↦ (hnext prev).choose)
  refine ⟨f, strictMono_nat_of_lt_succ (fun n ↦ (hnext (f n)).choose_spec.2), fun n ↦ ?_⟩
  cases n with
  | zero => exact hS.nonempty.choose_spec
  | succ n => exact (hnext (f n)).choose_spec.1

private structure RamseyTwoStep (α : Type*) (c : ℕ → ℕ → α) where
  x : ℕ
  col : α
  S : Set ℕ
  hS_inf : S.Infinite
  hS_spec : ∀ z ∈ S, x < z ∧ c x z = col

/-- 2-uniform infinite Ramsey theorem for finitely many colors. -/
theorem ramsey_two {α : Type*} [Finite α] (c : ℕ → ℕ → α) :
    ∃ (col : α) (f : ℕ → ℕ), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = col := by
  classical
  have hstep : ∀ S : Set ℕ, S.Infinite →
      ∃ st : RamseyTwoStep α c, st.x ∈ S ∧ st.S ⊆ S := by
    intro S hS
    let x := hS.nonempty.choose
    have hx : x ∈ S := hS.nonempty.choose_spec
    let S' : Set ℕ := {z ∈ S | x < z}
    have hS' : S'.Infinite := by
      refine (hS.sdiff (Set.finite_le_nat x)).mono (fun z hz ↦ ?_)
      exact ⟨hz.1, Nat.lt_of_not_ge hz.2⟩
    obtain ⟨col, hcol⟩ := exists_infinite_fiber hS' (c x)
    exact ⟨⟨x, col, {z ∈ S' | c x z = col}, hcol, fun _ hz ↦ ⟨hz.1.2, hz.2⟩⟩,
      hx, fun _ hz ↦ hz.1.1⟩
  let seq : ℕ → RamseyTwoStep α c := Nat.rec (hstep Set.univ Set.infinite_univ).choose
    (fun _ prev ↦ (hstep prev.S prev.hS_inf).choose)
  have hseq_sub : ∀ n, (seq (n + 1)).x ∈ (seq n).S ∧ (seq (n + 1)).S ⊆ (seq n).S :=
    fun n ↦ (hstep (seq n).S (seq n).hS_inf).choose_spec
  have hS_mono : ∀ {a b}, a ≤ b → (seq b).S ⊆ (seq a).S := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact (hseq_sub (a + d)).2.trans ih
  have hmem_later : ∀ {i j}, i < j → (seq j).x ∈ (seq i).S := by
    intro i j hij
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact hS_mono (by omega : i ≤ j') (hseq_sub j').1
  obtain ⟨col, hcol_inf⟩ := exists_infinite_fiber Set.infinite_univ (fun n ↦ (seq n).col)
  obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_mem_of_infinite hcol_inf
  refine ⟨col, fun n ↦ (seq (g n)).x,
    strictMono_nat_of_lt_succ (fun n ↦ ?_), fun i j hij ↦ ?_⟩
  · exact ((seq (g n)).hS_spec _ (hmem_later (hg_mono (Nat.lt_succ_self n)))).1
  · exact ((seq (g i)).hS_spec _ (hmem_later (hg_mono hij))).2.trans (hg_mem i).2

private structure RamseyThreeState (α : Type*) (c : ℕ → ℕ → ℕ → α) (n : ℕ) where
  x : Fin (n + 1) → ℕ
  S : Set ℕ
  hx_mono : StrictMono x
  hS_inf : S.Infinite
  hS_gt : ∀ i : Fin (n + 1), ∀ z ∈ S, x i < z
  hS_const : ∀ i j : Fin (n + 1), i < j →
    ∀ z₁ ∈ S, ∀ z₂ ∈ S, c (x i) (x j) z₁ = c (x i) (x j) z₂

/-- 3-uniform infinite Ramsey theorem for finitely many colors. -/
theorem ramsey_three {α : Type*} [Finite α] (c : ℕ → ℕ → ℕ → α) :
    ∃ (col : α) (f : ℕ → ℕ), StrictMono f ∧
      ∀ i j k, i < j → j < k → c (f i) (f j) (f k) = col := by
  classical
  have hinit : RamseyThreeState α c 0 :=
    { x := fun _ ↦ 0
      S := {z : ℕ | 0 < z}
      hx_mono := fun i j hij ↦ absurd hij (by omega)
      hS_inf := by
        refine (Set.infinite_univ.sdiff (Set.finite_le_nat 0)).mono (fun z hz ↦ ?_)
        exact Nat.lt_of_not_ge hz.2
      hS_gt := fun _ _ hz ↦ hz
      hS_const := fun i j hij ↦ absurd hij (by omega) }
  have hnext : ∀ n (st : RamseyThreeState α c n), ∃ st' : RamseyThreeState α c (n + 1),
      (∀ i : Fin (n + 1), st'.x i.castSucc = st.x i) ∧
      st'.x (Fin.last (n + 1)) ∈ st.S ∧
      st'.S ⊆ st.S := by
    intro n st
    let xnew := st.hS_inf.nonempty.choose
    have hxnew : xnew ∈ st.S := st.hS_inf.nonempty.choose_spec
    let x' : Fin (n + 2) → ℕ := Fin.snoc st.x xnew
    let S0 : Set ℕ := {z ∈ st.S | xnew < z}
    have hS0_inf : S0.Infinite := by
      refine (st.hS_inf.sdiff (Set.finite_le_nat xnew)).mono (fun z hz ↦ ?_)
      exact ⟨hz.1, Nat.lt_of_not_ge hz.2⟩
    let colorVec : ℕ → (Fin (n + 1) → α) := fun z i ↦ c (st.x i) xnew z
    obtain ⟨vec, hvec_inf⟩ := exists_infinite_fiber hS0_inf colorVec
    let S' : Set ℕ := {z ∈ S0 | colorVec z = vec}
    refine ⟨{
      x := x'
      S := S'
      hx_mono := fun i j hij ↦ by
        by_cases hj : j.val = n + 1
        · have hj_eq : j = Fin.last (n + 1) := Fin.ext hj
          have hi_lt : i.val < n + 1 := by have : i.val < j.val := hij; omega
          have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq]; simp only [x', Fin.snoc_castSucc, Fin.snoc_last]
          exact st.hS_gt ⟨i.val, hi_lt⟩ xnew hxnew
        · have hj_lt : j.val < n + 1 := by omega
          have hi_lt : i.val < n + 1 := by have : i.val < j.val := hij; omega
          have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          have hj_eq : j = (⟨j.val, hj_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq]; simp only [x', Fin.snoc_castSucc]
          exact st.hx_mono (show (⟨i.val, hi_lt⟩ : Fin (n + 1)) < ⟨j.val, hj_lt⟩ from hij)
      hS_inf := hvec_inf
      hS_gt := fun i z hz ↦ by
        by_cases hi : i.val = n + 1
        · have hi_eq : i = Fin.last (n + 1) := Fin.ext hi
          rw [hi_eq]; simp only [x', Fin.snoc_last]; exact hz.1.2
        · have hi_lt : i.val < n + 1 := by omega
          have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hi_eq]; simp only [x', Fin.snoc_castSucc]; exact st.hS_gt ⟨i.val, hi_lt⟩ z hz.1.1
      hS_const := fun i j hij z₁ hz₁ z₂ hz₂ ↦ by
        by_cases hj : j.val = n + 1
        · have hj_eq : j = Fin.last (n + 1) := Fin.ext hj
          have hi_lt : i.val < n + 1 := by have : i.val < j.val := hij; omega
          have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq]; simp only [x', Fin.snoc_castSucc, Fin.snoc_last]
          exact (congrFun hz₁.2 ⟨i.val, hi_lt⟩).trans (congrFun hz₂.2 ⟨i.val, hi_lt⟩).symm
        · have hj_lt : j.val < n + 1 := by omega
          have hi_lt : i.val < n + 1 := by have : i.val < j.val := hij; omega
          have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          have hj_eq : j = (⟨j.val, hj_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq]; simp only [x', Fin.snoc_castSucc]
          exact st.hS_const ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩
            (show (⟨i.val, hi_lt⟩ : Fin (n + 1)) < ⟨j.val, hj_lt⟩ from hij)
            z₁ hz₁.1.1 z₂ hz₂.1.1
    }, fun i ↦ by simp [x'], by simp [x', hxnew], fun _ hz ↦ hz.1.1⟩
  let st : ∀ n, RamseyThreeState α c n := Nat.rec hinit (fun n prev ↦ (hnext n prev).choose)
  have hst_agree : ∀ {n m} (h : n ≤ m) (i : Fin (n + 1)),
      (st m).x ⟨i.val, by omega⟩ = (st n).x i := by
    intro n m h i
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rfl
    | succ d ih =>
      have h1 := (hnext (n + d) (st (n + d))).choose_spec.1 ⟨i.val, by omega⟩
      exact h1.trans (ih (Nat.le_add_right n d))
  have hst_sub : ∀ {n m}, n ≤ m → (st m).S ⊆ (st n).S := by
    intro n m h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact (hnext (n + d) (st (n + d))).choose_spec.2.2.trans ih
  let x : ℕ → ℕ := fun n ↦ (st n).x (Fin.last n)
  have hx_eq : ∀ {i n} (hi : i ≤ n), (st n).x ⟨i, by omega⟩ = x i :=
    fun {i n} hi ↦ hst_agree hi (Fin.last i)
  have hx_mem : ∀ {j k}, j < k → x k ∈ (st j).S := by
    intro j k hjk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hst_sub (by omega : j ≤ k') (hnext k' (st k')).choose_spec.2.1
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ (fun n ↦
    (st n).hS_gt (Fin.last n) (x (n + 1)) (hx_mem (Nat.lt_succ_self n)))
  obtain ⟨col, g, hg_mono, hg_const⟩ := ramsey_two (fun i j ↦ c (x i) (x j) (x (j + 1)))
  refine ⟨col, x ∘ g, hx_mono.comp hg_mono, fun i j k hij hjk ↦ ?_⟩
  have hgi_lt : g i < g j := hg_mono hij
  have hgj_lt : g j < g k := hg_mono hjk
  have hconst := (st (g j)).hS_const ⟨g i, by omega⟩ (Fin.last (g j))
    (show (⟨g i, by omega⟩ : Fin (g j + 1)) < Fin.last (g j) from hgi_lt)
    (x (g k)) (hx_mem hgj_lt) (x (g j + 1)) (hx_mem (Nat.lt_succ_self (g j)))
  rw [hx_eq (le_of_lt hgi_lt)] at hconst
  exact hconst.trans (hg_const i j hij)

private structure DiagStep (P : ℕ → ℕ → ℕ → ℕ → Prop) (N : ℕ) where
  A : Set ℕ
  B : Fin N × Fin N × Fin N → Bool
  hA_inf : A.Infinite
  hspec : ∀ k ∈ A, ∀ t : Fin N × Fin N × Fin N, (P k t.1.val t.2.1.val t.2.2.val ↔ B t = true)

/-- Diagonalize a sequence of predicates on `ℕ × ℕ × ℕ` to stabilize on finite prefixes. -/
theorem diagonalize_triples (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    ∃ (seq : ℕ → ℕ) (Pinf : ℕ → ℕ → ℕ → Prop),
      StrictMono seq ∧
      ∀ N, ∀ a < N, ∀ b < N, ∀ c < N, ∀ M ≥ N, (P (seq M) a b c ↔ Pinf a b c) := by
  classical
  have hinit : DiagStep P 0 :=
    ⟨Set.univ, fun t ↦ Fin.elim0 t.1, Set.infinite_univ, fun _ _ t ↦ Fin.elim0 t.1⟩
  have hnext : ∀ N (st : DiagStep P N), ∃ st' : DiagStep P (N + 1), st'.A ⊆ st.A := by
    intro N st
    let enc : ℕ → (Fin (N + 1) × Fin (N + 1) × Fin (N + 1) → Bool) :=
      fun k t ↦ decide (P k t.1.val t.2.1.val t.2.2.val)
    obtain ⟨B', hB'_inf⟩ := exists_infinite_fiber st.hA_inf enc
    refine ⟨⟨{k ∈ st.A | enc k = B'}, B', hB'_inf, fun k hk t ↦ ?_⟩, fun _ hk ↦ hk.1⟩
    have := congrFun hk.2 t
    simp only [enc] at this ⊢
    rw [← this, decide_eq_true_iff]
  let st : ∀ N, DiagStep P N := Nat.rec hinit (fun N prev ↦ (hnext N prev).choose)
  have hst_sub : ∀ {N M}, N ≤ M → (st M).A ⊆ (st N).A := by
    intro N M h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact (hnext (N + d) (st (N + d))).choose_spec.trans ih
  have hpick : ∀ N m, ∃ k ∈ (st N).A, m < k := fun N m ↦ by
    obtain ⟨k, hk1, hk2⟩ := ((st N).hA_inf.sdiff (Set.finite_le_nat m)).nonempty
    exact ⟨k, hk1, Nat.lt_of_not_ge hk2⟩
  let seq : ℕ → ℕ := Nat.rec ((st 0).hA_inf.nonempty.choose)
    (fun N prev ↦ (hpick (N + 1) prev).choose)
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ (fun N ↦ (hpick (N + 1) (seq N)).choose_spec.2)
  have hseq_mem : ∀ N, seq N ∈ (st N).A := fun N ↦ by
    cases N with
    | zero => exact (st 0).hA_inf.nonempty.choose_spec
    | succ N => exact (hpick (N + 1) (seq N)).choose_spec.1
  let Pinf : ℕ → ℕ → ℕ → Prop := fun a b c ↦ P (seq (max a (max b c) + 1)) a b c
  refine ⟨seq, Pinf, hseq_mono, fun N a ha b hb c hc M hM ↦ ?_⟩
  let N₀ := max a (max b c) + 1
  have hN₀ : N₀ ≤ N := by omega
  have h1 := (st N).hspec (seq M) (hst_sub hM (hseq_mem M)) (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)
  have h2 := (st N).hspec (seq N) (hseq_mem N) (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)
  have h3 := (st N₀).hspec (seq N) (hst_sub hN₀ (hseq_mem N))
    (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩)
  have h4 := (st N₀).hspec (seq N₀) (hseq_mem N₀)
    (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩)
  exact (h1.trans h2.symm).trans (h3.trans h4.symm)

/-- Symmetry of the unique simple path in a tree. -/
theorem isTree_path_symm {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (x y : W) :
    ((hT.existsUnique_path x y).choose).reverse = (hT.existsUnique_path y x).choose :=
  (hT.existsUnique_path y x).unique (hT.existsUnique_path x y).choose_spec.1.reverse
    (hT.existsUnique_path y x).choose_spec.1

/-- Prefix of the unique simple path in a tree. -/
theorem isTree_path_takeUntil {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {x y z : W} (hy : y ∈ ((hT.existsUnique_path x z).choose).support) :
    ((hT.existsUnique_path x z).choose).takeUntil y hy = (hT.existsUnique_path x y).choose :=
  (hT.existsUnique_path x y).unique
    ((hT.existsUnique_path x z).choose_spec.1.takeUntil hy)
    (hT.existsUnique_path x y).choose_spec.1

/-- Suffix of the unique simple path in a tree. -/
theorem isTree_path_dropUntil {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {x y z : W} (hy : y ∈ ((hT.existsUnique_path x z).choose).support) :
    ((hT.existsUnique_path x z).choose).dropUntil y hy = (hT.existsUnique_path y z).choose :=
  (hT.existsUnique_path y z).unique
    ((hT.existsUnique_path x z).choose_spec.1.dropUntil hy)
    (hT.existsUnique_path y z).choose_spec.1

/-- In a tree, if `y` lies on the path between `x` and `z` and `x ≠ y`, then `x` does not lie on
the path between `y` and `z`. -/
theorem isTree_not_mem_path_of_between {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {x y z : W}
    (hy : y ∈ ((hT.existsUnique_path x z).choose).support) (hxy : x ≠ y) :
    x ∉ ((hT.existsUnique_path y z).choose).support := by
  classical
  rw [← isTree_path_dropUntil hT hy]
  intro hx
  have hy_rev : y ∈ ((hT.existsUnique_path x z).choose).reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]; exact hy
  have h1 := Walk.endpoint_notMem_support_takeUntil
    (hT.existsUnique_path x z).choose_spec.1.reverse hy_rev hxy
  have hrev : ((hT.existsUnique_path x z).choose).reverse.takeUntil y hy_rev =
      (((hT.existsUnique_path x z).choose).dropUntil y hy).reverse := by
    apply (hT.existsUnique_path z y).unique
    · exact ((hT.existsUnique_path x z).choose_spec.1.reverse).takeUntil _
    · exact ((hT.existsUnique_path x z).choose_spec.1.dropUntil hy).reverse
  rw [hrev, Walk.support_reverse, List.mem_reverse] at h1
  exact h1 hx

/-- In a tree, if `b ∈ path(c, d)` and `a ∈ path(b, c)` and `a ∈ path(b, d)`, then `a = b`. -/
theorem isTree_eq_of_mem_both_branches {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {a b c d : W}
    (hb : b ∈ ((hT.existsUnique_path c d).choose).support)
    (hac : a ∈ ((hT.existsUnique_path b c).choose).support)
    (had : a ∈ ((hT.existsUnique_path b d).choose).support) : a = b := by
  classical
  let p := (hT.existsUnique_path c d).choose
  have hb' : b ∈ p.support := hb
  have hcb : a ∈ (p.takeUntil b hb').support := by
    rw [isTree_path_takeUntil hT hb', ← isTree_path_symm hT b c,
      Walk.support_reverse, List.mem_reverse]
    exact hac
  have hbd : a ∈ (p.dropUntil b hb').support := by
    rw [isTree_path_dropUntil hT hb']
    exact had
  by_contra hab
  have hnodup : p.support.Nodup := (hT.existsUnique_path c d).choose_spec.1.support_nodup
  have hspec := Walk.take_spec p hb'
  have hsupp : p.support = (p.takeUntil b hb').support ++ (p.dropUntil b hb').support.tail := by
    rw [← Walk.support_append, hspec]
  rw [hsupp, List.nodup_append] at hnodup
  have ha_tail : a ∈ (p.dropUntil b hb').support.tail := by
    cases hd : (p.dropUntil b hb').support with
    | nil => exact absurd hd (Walk.support_ne_nil _)
    | cons x l =>
      have hx : x = b := by
        have := Walk.head_support (p.dropUntil b hb')
        simp only [hd, List.head_cons] at this
        exact this
      rw [hd, List.mem_cons] at hbd
      rcases hbd with hax | hmem
      · exact (hab (hax.trans hx)).elim
      · exact hmem
  exact hnodup.2.2 a hcb a ha_tail rfl

end RamseyAndTreeBetweenness

end SimpleGraph
