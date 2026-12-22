module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs

/-!
# Cone-Link Projections and Bounded Geodesic Image in Coned-Off Cayley Graphs

Given a group $G = \langle S \rangle$ with finitely many peripheral subgroups
$H_k = \langle S_{H,k} \rangle$ ($k \in \kappa$) whose coned-off Cayley graph
$\widehat{\Gamma} = \mathrm{conedOffCayleyGraph}(S, H)$ is $\delta$-Rips hyperbolic and fine, this
module develops:

1. Coset representatives and canonical identification of each coset with its peripheral subgroup
   `Group.toPeripheral`.
2. The uniform fineness detour bound `Group.detourBound` $M : \mathbb{N} \to \mathbb{N}$ controlling
   peripheral word lengths of walks avoiding a cone vertex.
3. Cone-link closest-point projections `Group.ConeProj`, coarse Lipschitzness / diameter bounds
   (`Group.dist_coneProj_le_of_dist_le_one`), peripheral undistortion
   (`Group.isUndistortedWRT_of_isRipsHyperbolicWith_isFine`), Bounded Geodesic Image
   (`Group.dist_coneProj_le_of_notMem_geodesic`), and the passing-through lemma
   (`Group.mem_geodesic_of_bgi_lt`).

## Main declarations

- `Group.cosetRep`, `Group.cosetRep_mk`, `Group.toPeripheral`, `Group.coe_toPeripheral`,
  `Group.mul_toPeripheral_inv_mul`, `Group.signedWordDist_toPeripheral_eq_length`,
  `Group.signedWordDist_coe_toPeripheral`
- `Group.detourSet`, `Group.detourSet_mono`, `Group.finite_detourSet`, `Group.detourBound`,
  `Group.detourBound_mono`, `Group.signedWordDist_toPeripheral_le_detourBound`
- `Group.ConeProj`, `Group.coneProj_adj`, `Group.coneProj_dist_add_one`,
  `Group.mem_coneProj_self_of_adj`, `Group.exists_mem_coneProj`,
  `Group.dist_coneProj_le_of_dist_le_one`,
  `Group.isUndistortedWRT_of_isRipsHyperbolicWith_isFine`,
  `Group.dist_coneProj_le_of_notMem_geodesic`, `Group.mem_geodesic_of_bgi_lt`
-/

@[expose] public section

open scoped NNReal

namespace Group

section CosetIdentification

variable {G : Type*} [Group G] {κ : Type*} (H : κ → Subgroup G)

/-- Chosen coset representative $g_c \in G$ for a peripheral coset $c = (k, q)$ satisfying
$(g_c : G / H_k) = q$. -/
noncomputable def cosetRep (c : Σ k : κ, G ⧸ H k) : G :=
  (QuotientGroup.mk_surjective c.2).choose

/-- The chosen representative `Group.cosetRep H c` projects to `c.2` in `G ⧸ H c.1`. -/
theorem cosetRep_mk (c : Σ k : κ, G ⧸ H k) : ((cosetRep H c : G) : G ⧸ H c.1) = c.2 :=
  (QuotientGroup.mk_surjective c.2).choose_spec

/-- Canonical identification of an element `x : G` in coset `c = (k, q)` with the element
`g_c⁻¹ * x ∈ H k`. -/
noncomputable def toPeripheral (c : Σ k : κ, G ⧸ H k) {x : G}
    (hx : (x : G ⧸ H c.1) = c.2) : H c.1 :=
  ⟨(cosetRep H c)⁻¹ * x, QuotientGroup.eq.mp (by rw [cosetRep_mk H c, hx])⟩

/-- Coercion of `Group.toPeripheral H c hx` into `G` equals `(cosetRep H c)⁻¹ * x`. -/
@[simp] theorem coe_toPeripheral (c : Σ k : κ, G ⧸ H k) {x : G} (hx : (x : G ⧸ H c.1) = c.2) :
    ((toPeripheral H c hx : H c.1) : G) = (cosetRep H c)⁻¹ * x := rfl

/-- The group difference of two peripheral coordinates in the same coset `c` coincides in `G` with
`x⁻¹ * y`, independent of the chosen coset representative `cosetRep H c`. -/
theorem mul_toPeripheral_inv_mul (c : Σ k : κ, G ⧸ H k) {x y : G}
    (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2) :
    (((toPeripheral H c hx)⁻¹ * toPeripheral H c hy : H c.1) : G) = x⁻¹ * y := by
  simp [mul_assoc]

/-- Peripheral word distance between two elements `x, y` of the same coset `c` equals the
peripheral word length of `x⁻¹ * y ∈ H c.1`. -/
theorem signedWordDist_toPeripheral_eq_length (S_H : ∀ k, Set (H k))
    (c : Σ k : κ, G ⧸ H k) {x y : G}
    (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2) :
    signedWordDist (S_H c.1) (toPeripheral H c hx) (toPeripheral H c hy) =
      signedWordLength (S_H c.1) ⟨x⁻¹ * y, QuotientGroup.eq.mp (hx.trans hy.symm)⟩ := by
  rw [signedWordDist_def]
  congr 1
  exact Subtype.ext (mul_toPeripheral_inv_mul H c hx hy)

/-- Ambient word distance in `G` is preserved under the coset identification
`Group.toPeripheral`. -/
theorem signedWordDist_coe_toPeripheral (S : Set G) (c : Σ k : κ, G ⧸ H k) {x y : G}
    (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2) :
    signedWordDist S ((toPeripheral H c hx : H c.1) : G) ((toPeripheral H c hy : H c.1) : G) =
      signedWordDist S x y := by
  rw [coe_toPeripheral, coe_toPeripheral, signedWordDist_mul_left]

end CosetIdentification

section DetourBound

variable {G : Type*} [Group G] {κ : Type*}

/-- Elements `h ∈ H k` reachable from `1 : G` in `conedOffCayleyGraph S H` by a walk of length at
most `n` avoiding the identity cone vertex `.inr ⟨k, (1 : G ⧸ H k)⟩`. -/
def detourSet (S : Set G) (H : κ → Subgroup G) (k : κ) (n : ℕ) : Set (H k) :=
  {h : H k | ∃ w : (conedOffCayleyGraph S H).Walk (.inl (1 : G)) (.inl (h : G)),
    w.length ≤ n ∧ Sum.inr ⟨k, ((1 : G) : G ⧸ H k)⟩ ∉ w.support}

/-- Monotonicity of `Group.detourSet` in the walk-length bound `n`. -/
theorem detourSet_mono (S : Set G) (H : κ → Subgroup G) (k : κ) {m n : ℕ} (hmn : m ≤ n) :
    detourSet S H k m ⊆ detourSet S H k n :=
  fun _ ⟨w, hlen, hav⟩ ↦ ⟨w, hlen.trans hmn, hav⟩

/-- In a fine coned-off Cayley graph, `Group.detourSet S H k n` is finite for every peripheral
index `k` and length bound `n`. -/
theorem finite_detourSet {S : Set G} {H : κ → Subgroup G}
    (hfine : (conedOffCayleyGraph S H).IsFine) (k : κ) (n : ℕ) :
    (detourSet S H k n).Finite := by
  classical
  let c₀ : Σ i : κ, G ⧸ H i := ⟨k, ((1 : G) : G ⧸ H k)⟩
  have hadj0 : (conedOffCayleyGraph S H).Adj (.inr c₀) (.inl (1 : G)) := rfl
  let Kset := detourSet S H k n
  have hadj_h (h : Kset) : (conedOffCayleyGraph S H).Adj (.inr c₀) (.inl (h.val : G)) :=
    (conedOffCayleyGraph_adj_inr_inl S H c₀ (h.val : G)).mpr
      (QuotientGroup.eq.mpr (by simp))
  let pathOf (h : Kset) : (conedOffCayleyGraph S H).Walk (.inr c₀) (.inl (1 : G)) :=
    SimpleGraph.Walk.cons (hadj_h h) h.property.choose.reverse.toPath.val
  have hmem (h : Kset) :
      pathOf h ∈ {q : (conedOffCayleyGraph S H).Walk (.inr c₀) (.inl (1 : G)) |
        q.IsPath ∧ q.length ≤ n + 1} := by
    have hw := h.property.choose_spec
    have hc₀_not_rev : Sum.inr c₀ ∉ h.property.choose.reverse.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hw.2
    have hc₀_not_tp : Sum.inr c₀ ∉ h.property.choose.reverse.toPath.val.support :=
      fun hm ↦ hc₀_not_rev (SimpleGraph.Walk.support_toPath_subset_support _ hm)
    refine ⟨SimpleGraph.Walk.IsPath.cons h.property.choose.reverse.toPath.property hc₀_not_tp, ?_⟩
    have htp : h.property.choose.reverse.toPath.val.length ≤ h.property.choose.reverse.length :=
      SimpleGraph.Walk.length_bypass_le_length _
    dsimp only [pathOf]
    rw [SimpleGraph.Walk.length_cons]
    rw [SimpleGraph.Walk.length_reverse] at htp
    omega
  have hinj : Function.Injective pathOf := fun h₁ h₂ heq ↦ by
    have hget := congrArg (fun p ↦ p.getVert 1) heq
    dsimp only [pathOf] at hget
    rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ,
      SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero] at hget
    exact Subtype.ext (Subtype.ext (Sum.inl.inj hget))
  have hfin_paths := (SimpleGraph.isFine_iff.mp hfine) hadj0 (n + 1)
  have _ : Finite {q : (conedOffCayleyGraph S H).Walk (.inr c₀) (.inl (1 : G)) |
      q.IsPath ∧ q.length ≤ n + 1} := hfin_paths.to_subtype
  have _ : Finite Kset := Finite.of_injective
    (fun h : Kset ↦ (⟨pathOf h, hmem h⟩ :
      {q : (conedOffCayleyGraph S H).Walk (.inr c₀) (.inl (1 : G)) |
        q.IsPath ∧ q.length ≤ n + 1}))
    (fun _ _ hab ↦ hinj (congrArg Subtype.val hab))
  exact Set.toFinite Kset

/-- Uniform fineness detour bound $M(n)$: supremum of peripheral word lengths over all
`k : κ` and all `h ∈ detourSet S H k n`. -/
noncomputable def detourBound (S : Set G) (H : κ → Subgroup G) (S_H : ∀ k, Set (H k))
    (n : ℕ) : ℕ :=
  sSup (insert 0 (⋃ k : κ, signedWordLength (S_H k) '' detourSet S H k n))

private lemma detourBoundSet_bddAbove [Finite κ] {S : Set G} {H : κ → Subgroup G}
    (hfine : (conedOffCayleyGraph S H).IsFine) (S_H : ∀ k, Set (H k)) (n : ℕ) :
    BddAbove (insert 0 (⋃ k : κ, signedWordLength (S_H k) '' detourSet S H k n)) :=
  ((Set.finite_iUnion fun k ↦ (finite_detourSet hfine k n).image _).insert 0).bddAbove

/-- `Group.detourBound` is monotone in the walk length bound `n`. -/
theorem detourBound_mono [Finite κ] {S : Set G} {H : κ → Subgroup G}
    (hfine : (conedOffCayleyGraph S H).IsFine) (S_H : ∀ k, Set (H k)) {m n : ℕ} (hmn : m ≤ n) :
    detourBound S H S_H m ≤ detourBound S H S_H n := by
  refine csSup_le_csSup (detourBoundSet_bddAbove hfine S_H n) ⟨0, Set.mem_insert 0 _⟩ ?_
  refine Set.insert_subset_insert (Set.iUnion_mono fun k ↦ ?_)
  exact Set.image_mono (detourSet_mono S H k hmn)

/-- Left-invariant detour bound: if `x, y` lie in coset `c` and are connected in
`conedOffCayleyGraph S H` by a walk of length `≤ n` avoiding `.inr c`, then their peripheral word
distance in `H c.1` is at most `detourBound S H S_H n`. -/
theorem signedWordDist_toPeripheral_le_detourBound [Finite κ] {S : Set G} {H : κ → Subgroup G}
    (hfine : (conedOffCayleyGraph S H).IsFine) (S_H : ∀ k, Set (H k))
    {c : Σ k : κ, G ⧸ H k} {x y : G}
    (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2)
    {n : ℕ} (w : (conedOffCayleyGraph S H).Walk (.inl x) (.inl y))
    (hlen : w.length ≤ n) (hav : Sum.inr c ∉ w.support) :
    signedWordDist (S_H c.1) (toPeripheral H c hx) (toPeripheral H c hy) ≤
      detourBound S H S_H n := by
  rw [signedWordDist_toPeripheral_eq_length]
  let h : H c.1 := ⟨x⁻¹ * y, QuotientGroup.eq.mp (hx.trans hy.symm)⟩
  let e := conedOffLeftMulIso S H x⁻¹
  have h1 : e (.inl x) = .inl (1 : G) := by simp [e]
  have h2 : e (.inl y) = .inl (h : G) := by simp [e, h]
  let w' : (conedOffCayleyGraph S H).Walk (.inl (1 : G)) (.inl (h : G)) :=
    (w.map e.toHom).copy h1 h2
  have hc_img : e (.inr c) = .inr ⟨c.1, ((1 : G) : G ⧸ H c.1)⟩ := by
    rcases c with ⟨k, q⟩
    dsimp only at hx
    rw [← hx]
    simp only [e, conedOffLeftMulIso_apply_inr]
    change Sum.inr (⟨k, ((x⁻¹ * x : G) : G ⧸ H k)⟩ : Σ i : κ, G ⧸ H i) = _
    rw [inv_mul_cancel]
  have hav' : Sum.inr ⟨c.1, ((1 : G) : G ⧸ H c.1)⟩ ∉ w'.support := by
    intro hm
    dsimp only [w'] at hm
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hm
    obtain ⟨u, hu, heu⟩ := List.mem_map.mp hm
    have hu_eq : u = .inr c := e.injective (heu.trans hc_img.symm)
    exact hav (hu_eq ▸ hu)
  have hlen' : w'.length ≤ n := by
    dsimp only [w']; rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]; exact hlen
  have hh_mem : h ∈ detourSet S H c.1 n := ⟨w', hlen', hav'⟩
  refine le_csSup (detourBoundSet_bddAbove hfine S_H n) ?_
  exact Set.mem_insert_of_mem 0 (Set.mem_iUnion.mpr ⟨c.1, ⟨h, hh_mem, rfl⟩⟩)

end DetourBound

section ConeLinkGeometry

variable {G : Type*} [Group G] {κ : Type*}

private lemma notMem_support_of_dist_lt_add {V : Type*} {Γ : SimpleGraph V}
    {u v w : V} {p : Γ.Walk u v} (hp : p.IsGeodesic)
    (h : Γ.dist u v < Γ.dist u w + Γ.dist w v) : w ∉ p.support := by
  intro hw
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi : i ≤ p.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
  rw [← p.getVert_eq_support_getElem hi] at h
  have h1 := hp.dist_getVert (Nat.zero_le i) hi
  have h2 := hp.dist_getVert hi le_rfl
  simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length, Nat.sub_zero] at h1 h2
  have hlen : p.length = Γ.dist u v := hp
  omega

private lemma mem_support_of_length_le_one {V : Type*} {Γ : SimpleGraph V}
    {u v w : V} {p : Γ.Walk u v} (hlen : p.length ≤ 1) (hw : w ∈ p.support) :
    w = u ∨ w = v := by
  cases p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw
  | cons _ q =>
    cases q with
    | nil => simpa using hw
    | cons _ _ => simp at hlen

private lemma notMem_support_append_append_reverse {V : Type*} {Γ : SimpleGraph V}
    {a b c d x : V} {w₁ : Γ.Walk a b} {w₂ : Γ.Walk b c} {w₃ : Γ.Walk d c}
    (h₁ : x ∉ w₁.support) (h₂ : x ∉ w₂.support) (h₃ : x ∉ w₃.support) :
    x ∉ (w₁.append (w₂.append w₃.reverse)).support := by
  intro hm
  rw [SimpleGraph.Walk.support_append] at hm
  rcases List.mem_append.mp hm with ha | hb
  · exact h₁ ha
  · have hb' := List.tail_subset _ hb
    rw [SimpleGraph.Walk.support_append] at hb'
    rcases List.mem_append.mp hb' with hc | hd
    · exact h₂ hc
    · have hd' := List.tail_subset _ hd
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hd'
      exact h₃ hd'

/-- Cone-link closest-point projection of a vertex `z ≠ .inr c` onto the link of cone vertex `c`
in `conedOffCayleyGraph S H`. -/
def ConeProj (S : Set G) (H : κ → Subgroup G) (c : Σ k : κ, G ⧸ H k)
    (z : G ⊕ Σ k : κ, G ⧸ H k) : Set G :=
  {x : G | (conedOffCayleyGraph S H).Adj (.inr c) (.inl x) ∧
    (conedOffCayleyGraph S H).dist (.inl x) z + 1 = (conedOffCayleyGraph S H).dist (.inr c) z}

/-- Every element `x ∈ ConeProj S H c z` belongs to the peripheral coset `c`. -/
theorem coneProj_adj {S : Set G} {H : κ → Subgroup G} {c : Σ k : κ, G ⧸ H k}
    {z : G ⊕ Σ k : κ, G ⧸ H k} {x : G} (hx : x ∈ ConeProj S H c z) :
    (x : G ⧸ H c.1) = c.2 := hx.1

/-- Every element `x ∈ ConeProj S H c z` lies one step closer to `z` than the cone vertex
`.inr c`. -/
theorem coneProj_dist_add_one {S : Set G} {H : κ → Subgroup G} {c : Σ k : κ, G ⧸ H k}
    {z : G ⊕ Σ k : κ, G ⧸ H k} {x : G} (hx : x ∈ ConeProj S H c z) :
    (conedOffCayleyGraph S H).dist (.inl x) z + 1 = (conedOffCayleyGraph S H).dist (.inr c) z :=
  hx.2

/-- A group element `g` belonging to the coset `c` lies in its own cone-link projection
`ConeProj S H c (.inl g)`. -/
theorem mem_coneProj_self_of_adj {S : Set G} {H : κ → Subgroup G}
    {c : Σ k : κ, G ⧸ H k} {g : G} (hg : (g : G ⧸ H c.1) = c.2) :
    g ∈ ConeProj S H c (.inl g) := by
  have hadj : (conedOffCayleyGraph S H).Adj (.inr c) (.inl g) := hg
  refine ⟨hadj, ?_⟩
  rw [SimpleGraph.dist_self, zero_add,
    (SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr hadj]

/-- When `conedOffCayleyGraph S H` is connected, the cone-link projection `ConeProj S H c z` is
nonempty for every vertex `z ≠ .inr c`. -/
theorem exists_mem_coneProj {S : Set G} {H : κ → Subgroup G}
    (hconn : (conedOffCayleyGraph S H).Connected) (c : Σ k : κ, G ⧸ H k)
    {z : G ⊕ Σ k : κ, G ⧸ H k} (hz : z ≠ .inr c) :
    (ConeProj S H c z).Nonempty := by
  let γ := hconn.geodesicWalk (.inr c) z
  have hgeod : γ.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inr c) z
  have hlen_pos : 0 < γ.length := by
    rw [hconn.geodesicWalk_length]
    exact Nat.pos_of_ne_zero fun h0 ↦ hz ((hconn.dist_eq_zero_iff.mp h0).symm)
  have hadj : (conedOffCayleyGraph S H).Adj (γ.getVert 0) (γ.getVert 1) :=
    γ.adj_getVert_succ hlen_pos
  rw [SimpleGraph.Walk.getVert_zero] at hadj
  rcases hv : γ.getVert 1 with x | c'
  · rw [hv] at hadj
    refine ⟨x, hadj, ?_⟩
    have hd := hgeod.dist_getVert (i := 1) (j := γ.length) hlen_pos le_rfl
    rw [hv, SimpleGraph.Walk.getVert_length, hconn.geodesicWalk_length] at hd
    have hpos : 0 < (conedOffCayleyGraph S H).dist (.inr c) z := by
      rwa [← hconn.geodesicWalk_length]
    omega
  · rw [hv] at hadj; exact False.elim hadj

private lemma exists_geodesic_from_coneProj {S : Set G} {H : κ → Subgroup G}
    (hconn : (conedOffCayleyGraph S H).Connected) {c : Σ k : κ, G ⧸ H k}
    {z : G ⊕ Σ k : κ, G ⧸ H k} {x : G} (hx : x ∈ ConeProj S H c z) :
    ∃ α : (conedOffCayleyGraph S H).Walk (.inl x) z,
      α.IsGeodesic ∧ α.length + 1 = (conedOffCayleyGraph S H).dist (.inr c) z ∧
      Sum.inr c ∉ α.support ∧ (SimpleGraph.Walk.cons hx.1 α).IsGeodesic := by
  let α := hconn.geodesicWalk (.inl x) z
  have hα : α.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inl x) z
  have hlen : α.length + 1 = (conedOffCayleyGraph S H).dist (.inr c) z := by
    rw [hconn.geodesicWalk_length]; exact hx.2
  have hcons : (SimpleGraph.Walk.cons hx.1 α).IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_cons]; exact hlen
  have hnot : Sum.inr c ∉ α.support :=
    ((SimpleGraph.Walk.cons_isPath_iff hx.1 α).mp hcons.isPath).2
  exact ⟨α, hα, hlen, hnot, hcons⟩

private lemma dist_coneProj_le_of_far_geodesic [Finite κ] {S : Set G} {H : κ → Subgroup G}
    (S_H : ∀ k, Set (H k)) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    {c : Σ k : κ, G ⧸ H k} {u v : G ⊕ Σ k : κ, G ⧸ H k}
    {γ : (conedOffCayleyGraph S H).Walk u v} (hγ : γ.IsGeodesic)
    (hfar : ∀ w ∈ γ.support, 2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) w)
    {x y : G} (hx : x ∈ ConeProj S H c u) (hy : y ∈ ConeProj S H c v) :
    signedWordDist (S_H c.1) (toPeripheral H c hx.1) (toPeripheral H c hy.1) ≤
      detourBound S H S_H (4 * δ + 2) := by
  have hconn : (conedOffCayleyGraph S H).Connected := hrips.connected
  obtain ⟨αu, hαu, hlen_u, hnot_u, hgu⟩ := exists_geodesic_from_coneProj hconn hx
  obtain ⟨αv, hαv, hlen_v, hnot_v, hgv⟩ := exists_geodesic_from_coneProj hconn hy
  let γu := SimpleGraph.Walk.cons hx.1 αu
  let γv := SimpleGraph.Walk.cons hy.1 αv
  have hdu_ge : 2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) u :=
    hfar u γ.start_mem_support
  have hdv_ge : 2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) v :=
    hfar v γ.end_mem_support
  have hδ2_le : δ + 2 ≤ γu.length := by
    rw [SimpleGraph.Walk.length_cons, hlen_u]; omega
  let p := γu.getVert (δ + 2)
  have hdp_c : (conedOffCayleyGraph S H).dist (.inr c) p = δ + 2 := by
    simpa [p, γu] using hgu.dist_getVert (Nat.zero_le (δ + 2)) hδ2_le
  obtain ⟨q, hq_mem, hpq⟩ := hrips.2 hgu hgv hγ.reverse p (γu.getVert_mem_support (δ + 2))
  have hq_v : q ∈ γv.support := by
    rcases hq_mem with hqv | hqγ
    · exact hqv
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hqγ
      have hfar_q := hfar q hqγ
      have htri := hconn.dist_triangle (u := .inr c) (v := p) (w := q)
      omega
  obtain ⟨r, hr_lt, hqr⟩ := List.mem_iff_getElem.mp hq_v
  have hr_le : r ≤ γv.length := by rw [SimpleGraph.Walk.length_support] at hr_lt; omega
  have hq_eq : q = γv.getVert r := by rw [← hqr, γv.getVert_eq_support_getElem hr_le]
  have hdq_c : (conedOffCayleyGraph S H).dist (.inr c) q = r := by
    rw [hq_eq]
    simpa using hgv.dist_getVert (Nat.zero_le r) hr_le
  have hr_ge : 2 ≤ r := by
    have htri := hconn.dist_triangle (u := .inr c) (v := q) (w := p)
    rw [SimpleGraph.dist_comm (u := q) (v := p)] at htri
    omega
  have hr_le_2δ : r ≤ 2 * δ + 2 := by
    have htri := hconn.dist_triangle (u := .inr c) (v := p) (w := q)
    omega
  let σ := hconn.geodesicWalk p q
  have hσ_geod : σ.IsGeodesic := hconn.isGeodesic_geodesicWalk p q
  have hσ_not : Sum.inr c ∉ σ.support := by
    refine notMem_support_of_dist_lt_add hσ_geod ?_
    rw [SimpleGraph.dist_comm (u := p) (v := .inr c)]
    omega
  have hp_eq : αu.getVert (δ + 1) = p := rfl
  have hq_eq' : αv.getVert (r - 1) = q := by
    have : r = (r - 1) + 1 := by omega
    rw [hq_eq, this]; rfl
  let w₁ : (conedOffCayleyGraph S H).Walk (.inl x) p := (αu.take (δ + 1)).copy rfl hp_eq
  let w₂ : (conedOffCayleyGraph S H).Walk (.inl y) q := (αv.take (r - 1)).copy rfl hq_eq'
  have hw₁_not : Sum.inr c ∉ w₁.support := fun hm ↦ by
    dsimp only [w₁] at hm
    rw [SimpleGraph.Walk.support_copy] at hm
    exact hnot_u ((αu.isSubwalk_take (δ + 1)).support_subset hm)
  have hw₂_not : Sum.inr c ∉ w₂.support := fun hm ↦ by
    dsimp only [w₂] at hm
    rw [SimpleGraph.Walk.support_copy] at hm
    exact hnot_v ((αv.isSubwalk_take (r - 1)).support_subset hm)
  let w : (conedOffCayleyGraph S H).Walk (.inl x) (.inl y) := w₁.append (σ.append w₂.reverse)
  have hw_not : Sum.inr c ∉ w.support :=
    notMem_support_append_append_reverse hw₁_not hσ_not hw₂_not
  have hw_len : w.length ≤ 4 * δ + 2 := by
    dsimp only [w, w₁, w₂, σ]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.take_length, hconn.geodesicWalk_length]
    have h1 : min (δ + 1) αu.length ≤ δ + 1 := min_le_left _ _
    have h2 : min (r - 1) αv.length ≤ r - 1 := min_le_left _ _
    omega
  exact signedWordDist_toPeripheral_le_detourBound hfine S_H hx.1 hy.1 w hw_len hw_not

/-- Coarse Lipschitzness and diameter bound for cone-link projections: if `z₁, z₂ ≠ .inr c` sit at
graph distance `≤ 1` in `conedOffCayleyGraph S H`, then their projections onto the link of `c`
have peripheral word distance at most `detourBound S H S_H (4 * δ + 6)`. -/
theorem dist_coneProj_le_of_dist_le_one [Finite κ] {S : Set G} {H : κ → Subgroup G}
    (S_H : ∀ k, Set (H k)) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    {c : Σ k : κ, G ⧸ H k} {z₁ z₂ : G ⊕ Σ k : κ, G ⧸ H k}
    (hz₁ : z₁ ≠ .inr c) (hz₂ : z₂ ≠ .inr c)
    (hdist : (conedOffCayleyGraph S H).dist z₁ z₂ ≤ 1)
    {x₁ x₂ : G} (hx₁ : x₁ ∈ ConeProj S H c z₁) (hx₂ : x₂ ∈ ConeProj S H c z₂) :
    signedWordDist (S_H c.1) (toPeripheral H c hx₁.1) (toPeripheral H c hx₂.1) ≤
      detourBound S H S_H (4 * δ + 6) := by
  have hconn : (conedOffCayleyGraph S H).Connected := hrips.connected
  let β := hconn.geodesicWalk z₁ z₂
  have hβ_geod : β.IsGeodesic := hconn.isGeodesic_geodesicWalk z₁ z₂
  have hβ_len : β.length ≤ 1 := by rw [hconn.geodesicWalk_length]; exact hdist
  by_cases hnear : (conedOffCayleyGraph S H).dist (.inr c) z₁ ≤ 2 * δ + 3
  · obtain ⟨α₁, _, hlen₁, hnot₁, _⟩ := exists_geodesic_from_coneProj hconn hx₁
    obtain ⟨α₂, _, hlen₂, hnot₂, _⟩ := exists_geodesic_from_coneProj hconn hx₂
    have hβ_not : Sum.inr c ∉ β.support := fun hm ↦
      (mem_support_of_length_le_one hβ_len hm).elim (fun h ↦ hz₁ h.symm) (fun h ↦ hz₂ h.symm)
    let w : (conedOffCayleyGraph S H).Walk (.inl x₁) (.inl x₂) := α₁.append (β.append α₂.reverse)
    have hw_not : Sum.inr c ∉ w.support :=
      notMem_support_append_append_reverse hnot₁ hβ_not hnot₂
    have hd₂ : (conedOffCayleyGraph S H).dist (.inr c) z₂ ≤ 2 * δ + 4 := by
      have htri := hconn.dist_triangle (u := .inr c) (v := z₁) (w := z₂)
      omega
    have hw_len : w.length ≤ 4 * δ + 6 := by
      dsimp only [w]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse]
      omega
    exact signedWordDist_toPeripheral_le_detourBound hfine S_H hx₁.1 hx₂.1 w hw_len hw_not
  · have hfar : ∀ w ∈ β.support, 2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) w := by
      intro w hw
      rcases mem_support_of_length_le_one hβ_len hw with h | h
      · rw [h]; omega
      · rw [h]
        have htri := hconn.dist_triangle (u := .inr c) (v := z₂) (w := z₁)
        rw [SimpleGraph.dist_comm (u := z₂) (v := z₁)] at htri
        omega
    exact (dist_coneProj_le_of_far_geodesic S_H hrips hfine hβ_geod hfar hx₁ hx₂).trans
      (detourBound_mono hfine S_H (by omega))

/-- Every peripheral subgroup `H k` of a relatively hyperbolic pair `(G, H)` is undistorted with
respect to finite generating sets `S_H k` and `S`. -/
theorem isUndistortedWRT_of_isRipsHyperbolicWith_isFine [Finite κ]
    {S : Set G} (hS : Subgroup.closure S = ⊤) {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine) (k : κ) :
    (H k).IsUndistortedWRT (hSH k) hS := by
  classical
  let M_lip := detourBound S H S_H (4 * δ + 6)
  let c₀ : Σ i : κ, G ⧸ H i := ⟨k, ((1 : G) : G ⧸ H k)⟩
  let f : G → G := fun g ↦
    if hg : (g : G ⧸ H k) = c₀.2 then g
    else (exists_mem_coneProj hrips.connected c₀ (z := .inl g) Sum.inl_ne_inr).choose
  have hf_mem : ∀ g : G, f g ∈ ConeProj S H c₀ (.inl g) := fun g ↦ by
    dsimp only [f]
    split_ifs with hg
    · exact mem_coneProj_self_of_adj hg
    · exact (exists_mem_coneProj hrips.connected c₀ (z := .inl g) Sum.inl_ne_inr).choose_spec
  have hf_sub : ∀ x : H k, f (x : G) = (x : G) := fun x ↦ by
    have hx_q : ((x : G) : G ⧸ H k) = c₀.2 :=
      QuotientGroup.eq.mpr (by simp [(H k).inv_mem x.property])
    simp [f, hx_q]
  have hwalk_bound : ∀ {a b : G} (w : (SimpleGraph.mulCayley S).Walk a b),
      signedWordDist (S_H c₀.1) (toPeripheral H c₀ (coneProj_adj (hf_mem a)))
        (toPeripheral H c₀ (coneProj_adj (hf_mem b))) ≤ M_lip * w.length := by
    intro a b w
    induction w with
    | nil => simp [signedWordDist_self]
    | @cons a m b hadj rest ih =>
      have hadj_cone : (conedOffCayleyGraph S H).Adj (.inl a) (.inl m) :=
        (conedOffCayleyGraph_adj_inl_inl S H a m).mpr ((SimpleGraph.mulCayley_adj S a m).mp hadj)
      have hd1 : (conedOffCayleyGraph S H).dist (.inl a) (.inl m) ≤ 1 := by
        rw [(SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr hadj_cone]
      have hstep : signedWordDist (S_H c₀.1) (toPeripheral H c₀ (coneProj_adj (hf_mem a)))
          (toPeripheral H c₀ (coneProj_adj (hf_mem m))) ≤ M_lip :=
        dist_coneProj_le_of_dist_le_one S_H hrips hfine
          Sum.inl_ne_inr Sum.inl_ne_inr hd1 (hf_mem a) (hf_mem m)
      have htri := signedWordDist_triangle (hSH c₀.1) (toPeripheral H c₀ (coneProj_adj (hf_mem a)))
        (toPeripheral H c₀ (coneProj_adj (hf_mem m)))
        (toPeripheral H c₀ (coneProj_adj (hf_mem b)))
      rw [SimpleGraph.Walk.length_cons, Nat.mul_succ]
      omega
  have hlower : ∀ x y : H k,
      signedWordDist (S_H k) x y ≤ M_lip * signedWordDist S (x : G) (y : G) := fun x y ↦ by
    let w := (connected_mulCayley hS).geodesicWalk (x : G) (y : G)
    have hxy_eq : signedWordDist (S_H c₀.1) (toPeripheral H c₀ (coneProj_adj (hf_mem (x : G))))
        (toPeripheral H c₀ (coneProj_adj (hf_mem (y : G)))) = signedWordDist (S_H k) x y := by
      rw [signedWordDist_toPeripheral_eq_length H S_H c₀, signedWordDist_def]
      congr 1
      apply Subtype.ext
      change (f (x : G))⁻¹ * f (y : G) = ((x⁻¹ * y : H k) : G)
      simp [hf_sub]
    have hlen : w.length = signedWordDist S (x : G) (y : G) := by
      rw [(connected_mulCayley hS).geodesicWalk_length, mulCayley_dist_eq_signedWordDist hS]
    rw [← hxy_eq, ← hlen]
    exact hwalk_bound w
  let L_nat : ℕ := max 1 (max ((H k).subtypeLipschitzConst (S_H k) S) M_lip)
  have hL_ge1 : (1 : ℝ) ≤ (L_nat : ℝ) := by exact_mod_cast le_max_left 1 _
  have hL_pos : (0 : ℝ) < (L_nat : ℝ) := lt_of_lt_of_le zero_lt_one hL_ge1
  refine ⟨(L_nat : ℝ), 0, ?_⟩
  rw [@Metric.isQuasiIsometricEmbedding_iff (H k) G
    (wordMetricSpace (hSH k)).toPseudoMetricSpace (wordMetricSpace hS).toPseudoMetricSpace]
  refine ⟨hL_ge1, le_rfl, fun x y ↦ ?_⟩
  change (L_nat : ℝ)⁻¹ * (signedWordDist (S_H k) x y : ℝ) - 0 ≤
      (signedWordDist S (x : G) (y : G) : ℝ) ∧
    (signedWordDist S (x : G) (y : G) : ℝ) ≤
      (L_nat : ℝ) * (signedWordDist (S_H k) x y : ℝ) + 0
  rw [sub_zero, add_zero, inv_mul_le_iff₀ hL_pos]
  have h1 : M_lip ≤ L_nat := (le_max_right _ _).trans (le_max_right _ _)
  have h2 : (H k).subtypeLipschitzConst (S_H k) S ≤ L_nat :=
    (le_max_left _ _).trans (le_max_right _ _)
  constructor
  · exact_mod_cast (hlower x y).trans (Nat.mul_le_mul_right _ h1)
  · exact_mod_cast ((H k).lipschitz_signedWordDist_subtype (hSH_fin k) (hSH k) hS x y).trans
      (Nat.mul_le_mul_right _ h2)

/-- Bounded Geodesic Image (Theorem B) in `conedOffCayleyGraph S H`: if a geodesic `γ` from `u` to
`v` avoids the cone vertex `.inr c`, then the projections of `u` and `v` onto the link of `c` lie
at peripheral word distance at most `5 * detourBound S H S_H (8 * δ + 6)`. -/
theorem dist_coneProj_le_of_notMem_geodesic [Finite κ] {S : Set G} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    {c : Σ k : κ, G ⧸ H k} {u v : G ⊕ Σ k : κ, G ⧸ H k}
    {γ : (conedOffCayleyGraph S H).Walk u v} (hγ : γ.IsGeodesic)
    (hnot : Sum.inr c ∉ γ.support)
    {x y : G} (hx : x ∈ ConeProj S H c u) (hy : y ∈ ConeProj S H c v) :
    signedWordDist (S_H c.1) (toPeripheral H c hx.1) (toPeripheral H c hy.1) ≤
      5 * detourBound S H S_H (8 * δ + 6) := by
  classical
  have hconn : (conedOffCayleyGraph S H).Connected := hrips.connected
  let M := detourBound S H S_H (8 * δ + 6)
  have hM1 : detourBound S H S_H (4 * δ + 2) ≤ M := detourBound_mono hfine S_H (by omega)
  have hM2 : detourBound S H S_H (4 * δ + 6) ≤ M := detourBound_mono hfine S_H (by omega)
  let I : Finset ℕ := (Finset.range (γ.length + 1)).filter fun i ↦
    (conedOffCayleyGraph S H).dist (.inr c) (γ.getVert i) ≤ 2 * δ + 2
  by_cases hI : I.Nonempty
  · let i₁ := I.min' hI
    let i₂ := I.max' hI
    have hi₁_mem : i₁ ∈ I := I.min'_mem hI
    have hi₂_mem : i₂ ∈ I := I.max'_mem hI
    have hi₁_le : i₁ ≤ γ.length := by
      have := (Finset.mem_filter.mp hi₁_mem).1; rw [Finset.mem_range] at this; omega
    have hi₂_le : i₂ ≤ γ.length := by
      have := (Finset.mem_filter.mp hi₂_mem).1; rw [Finset.mem_range] at this; omega
    have hi₁₂ : i₁ ≤ i₂ := I.min'_le i₂ hi₂_mem
    let w₁ := γ.getVert i₁
    let w₂ := γ.getVert i₂
    have hd₁ : (conedOffCayleyGraph S H).dist (.inr c) w₁ ≤ 2 * δ + 2 :=
      (Finset.mem_filter.mp hi₁_mem).2
    have hd₂ : (conedOffCayleyGraph S H).dist (.inr c) w₂ ≤ 2 * δ + 2 :=
      (Finset.mem_filter.mp hi₂_mem).2
    have hw₁_ne : w₁ ≠ .inr c := fun h ↦ hnot (h ▸ γ.getVert_mem_support i₁)
    have hw₂_ne : w₂ ≠ .inr c := fun h ↦ hnot (h ▸ γ.getVert_mem_support i₂)
    obtain ⟨x₁, hx₁⟩ := exists_mem_coneProj hconn c hw₁_ne
    obtain ⟨x₂, hx₂⟩ := exists_mem_coneProj hconn c hw₂_ne
    have hmid : signedWordDist (S_H c.1) (toPeripheral H c hx₁.1) (toPeripheral H c hx₂.1) ≤ M := by
      obtain ⟨α₁, _, hlen₁, hnot₁, _⟩ := exists_geodesic_from_coneProj hconn hx₁
      obtain ⟨α₂, _, hlen₂, hnot₂, _⟩ := exists_geodesic_from_coneProj hconn hx₂
      let γ_mid : (conedOffCayleyGraph S H).Walk w₁ w₂ := ((γ.drop i₁).take (i₂ - i₁)).copy rfl
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hi₁₂])
      have hmid_not : Sum.inr c ∉ γ_mid.support := fun hm ↦ by
        dsimp only [γ_mid] at hm
        rw [SimpleGraph.Walk.support_copy] at hm
        exact hnot ((γ.isSubwalk_drop i₁).support_subset
          (((γ.drop i₁).isSubwalk_take (i₂ - i₁)).support_subset hm))
      have hmid_len : γ_mid.length ≤ 4 * δ + 4 := by
        have hd12 : (conedOffCayleyGraph S H).dist w₁ w₂ = i₂ - i₁ := hγ.dist_getVert hi₁₂ hi₂_le
        have htri := hconn.dist_triangle (u := w₁) (v := .inr c) (w := w₂)
        rw [SimpleGraph.dist_comm (u := w₁) (v := .inr c)] at htri
        dsimp only [γ_mid]
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length]
        have hmin : min (i₂ - i₁) (γ.drop i₁).length ≤ i₂ - i₁ := min_le_left _ _
        omega
      let w : (conedOffCayleyGraph S H).Walk (.inl x₁) (.inl x₂) :=
        α₁.append (γ_mid.append α₂.reverse)
      have hw_not : Sum.inr c ∉ w.support :=
        notMem_support_append_append_reverse hnot₁ hmid_not hnot₂
      have hw_len : w.length ≤ 8 * δ + 6 := by
        dsimp only [w]
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse]
        omega
      exact signedWordDist_toPeripheral_le_detourBound hfine S_H hx₁.1 hx₂.1 w hw_len hw_not
    have hpre : signedWordDist (S_H c.1) (toPeripheral H c hx.1) (toPeripheral H c hx₁.1) ≤
        2 * M := by
      by_cases hi₁0 : i₁ = 0
      · have hw₁_eq : w₁ = u := by simp [w₁, hi₁0]
        have hu_ne : u ≠ .inr c := fun h ↦ hnot (h ▸ γ.start_mem_support)
        have hd0 : (conedOffCayleyGraph S H).dist u w₁ ≤ 1 := by
          rw [hw₁_eq, SimpleGraph.dist_self]; omega
        have hstep := dist_coneProj_le_of_dist_le_one S_H hrips hfine hu_ne hw₁_ne hd0 hx hx₁
        omega
      · let u' := γ.getVert (i₁ - 1)
        have hu'_ne : u' ≠ .inr c := fun h ↦ hnot (h ▸ γ.getVert_mem_support (i₁ - 1))
        obtain ⟨x', hx'⟩ := exists_mem_coneProj hconn c hu'_ne
        let γ_pre := γ.take (i₁ - 1)
        have hpre_geod : γ_pre.IsGeodesic := hγ.subwalk (γ.isSubwalk_take (i₁ - 1))
        have hfar_pre : ∀ w ∈ γ_pre.support,
            2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) w := by
          intro w hw
          obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hw
          have hj_le : j ≤ γ_pre.length := by rw [SimpleGraph.Walk.length_support] at hj_lt; omega
          rw [← γ_pre.getVert_eq_support_getElem hj_le]
          have hpre_len : γ_pre.length ≤ i₁ - 1 := by
            dsimp only [γ_pre]; rw [SimpleGraph.Walk.take_length]; exact min_le_left _ _
          have hj_lt_i₁ : j < i₁ := by omega
          have hget : γ_pre.getVert j = γ.getVert j := by
            dsimp only [γ_pre]
            rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]
          rw [hget]
          by_contra hlt
          have hj_mem : j ∈ I := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega⟩
          have := I.min'_le j hj_mem
          omega
        have hd_pre := dist_coneProj_le_of_far_geodesic S_H hrips hfine hpre_geod hfar_pre hx hx'
        have hadj_pre : (conedOffCayleyGraph S H).Adj u' w₁ := by
          have hlt : i₁ - 1 < γ.length := by omega
          have hstep := γ.adj_getVert_succ hlt
          have hidx : i₁ - 1 + 1 = i₁ := by omega
          rw [hidx] at hstep
          exact hstep
        have hd1 : (conedOffCayleyGraph S H).dist u' w₁ ≤ 1 := by
          rw [(SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr hadj_pre]
        have hd_step := dist_coneProj_le_of_dist_le_one S_H hrips hfine hu'_ne hw₁_ne hd1 hx' hx₁
        have htri := signedWordDist_triangle (hSH c.1) (toPeripheral H c hx.1)
          (toPeripheral H c hx'.1) (toPeripheral H c hx₁.1)
        omega
    have hsuf : signedWordDist (S_H c.1) (toPeripheral H c hx₂.1) (toPeripheral H c hy.1) ≤
        2 * M := by
      by_cases hi₂end : i₂ = γ.length
      · have hw₂_eq : w₂ = v := by simp [w₂, hi₂end]
        have hv_ne : v ≠ .inr c := fun h ↦ hnot (h ▸ γ.end_mem_support)
        have hd0 : (conedOffCayleyGraph S H).dist w₂ v ≤ 1 := by
          rw [hw₂_eq, SimpleGraph.dist_self]; omega
        have hstep := dist_coneProj_le_of_dist_le_one S_H hrips hfine hw₂_ne hv_ne hd0 hx₂ hy
        omega
      · let v' := γ.getVert (i₂ + 1)
        have hv'_ne : v' ≠ .inr c := fun h ↦ hnot (h ▸ γ.getVert_mem_support (i₂ + 1))
        obtain ⟨y', hy'⟩ := exists_mem_coneProj hconn c hv'_ne
        have hadj_suf : (conedOffCayleyGraph S H).Adj w₂ v' :=
          γ.adj_getVert_succ (by omega : i₂ < γ.length)
        have hd1 : (conedOffCayleyGraph S H).dist w₂ v' ≤ 1 := by
          rw [(SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr hadj_suf]
        have hd_step := dist_coneProj_le_of_dist_le_one S_H hrips hfine hw₂_ne hv'_ne hd1 hx₂ hy'
        let γ_suf := γ.drop (i₂ + 1)
        have hsuf_geod : γ_suf.IsGeodesic := hγ.subwalk (γ.isSubwalk_drop (i₂ + 1))
        have hfar_suf : ∀ w ∈ γ_suf.support,
            2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) w := by
          intro w hw
          obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hw
          have hj_le : j ≤ γ_suf.length := by rw [SimpleGraph.Walk.length_support] at hj_lt; omega
          rw [← γ_suf.getVert_eq_support_getElem hj_le]
          have hsuf_len : γ_suf.length = γ.length - (i₂ + 1) := SimpleGraph.Walk.drop_length γ _
          have hget : γ_suf.getVert j = γ.getVert (i₂ + 1 + j) :=
            SimpleGraph.Walk.drop_getVert γ _ _
          rw [hget]
          by_contra hlt
          have hj_mem : i₂ + 1 + j ∈ I := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega⟩
          have := I.le_max' (i₂ + 1 + j) hj_mem
          omega
        have hd_suf := dist_coneProj_le_of_far_geodesic S_H hrips hfine hsuf_geod hfar_suf hy' hy
        have htri := signedWordDist_triangle (hSH c.1) (toPeripheral H c hx₂.1)
          (toPeripheral H c hy'.1) (toPeripheral H c hy.1)
        omega
    have htri1 := signedWordDist_triangle (hSH c.1) (toPeripheral H c hx.1)
      (toPeripheral H c hx₁.1) (toPeripheral H c hy.1)
    have htri2 := signedWordDist_triangle (hSH c.1) (toPeripheral H c hx₁.1)
      (toPeripheral H c hx₂.1) (toPeripheral H c hy.1)
    omega
  · have hfar : ∀ w ∈ γ.support, 2 * δ + 3 ≤ (conedOffCayleyGraph S H).dist (.inr c) w := by
      intro w hw
      obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hw
      have hi_le : i ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
      rw [← γ.getVert_eq_support_getElem hi_le]
      by_contra hlt
      exact hI ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
    have hbd := dist_coneProj_le_of_far_geodesic S_H hrips hfine hγ hfar hx hy
    omega

/-- Passing-through lemma: if two vertices `u, v` have cone-link projections onto `c` at peripheral
word distance strictly exceeding `5 * detourBound S H S_H (8 * δ + 6)`, then every geodesic from
`u` to `v` in `conedOffCayleyGraph S H` must pass through the cone vertex `.inr c`. -/
theorem mem_geodesic_of_bgi_lt [Finite κ] {S : Set G} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    {c : Σ k : κ, G ⧸ H k} {u v : G ⊕ Σ k : κ, G ⧸ H k}
    {γ : (conedOffCayleyGraph S H).Walk u v} (hγ : γ.IsGeodesic)
    {x y : G} (hx : x ∈ ConeProj S H c u) (hy : y ∈ ConeProj S H c v)
    (hgt : 5 * detourBound S H S_H (8 * δ + 6) <
      signedWordDist (S_H c.1) (toPeripheral H c hx.1) (toPeripheral H c hy.1)) :
    Sum.inr c ∈ γ.support := by
  by_contra hnot
  exact absurd (dist_coneProj_le_of_notMem_geodesic hSH hrips hfine hγ hnot hx hy) (not_le.mpr hgt)

end ConeLinkGeometry

end Group
