module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedColoring.PrefixReach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Dvořák's Bounds Linking Admissibility, Estimated Backconnectivity, and Coloring Numbers

This module proves Dvořák's sharp upper bounds on the strong and weak $r$-coloring numbers of a
finite simple graph in terms of its estimated $r$-backconnectivity and $r$-admissibility under
prefix and linear orders, using standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.sum_pow_prefixReachSet_le`: shortest-path tree weighted reach bound
  `∑ v ∈ R_r(u), (k - 1) ^ (r - d_v) ≤ k * (k - 1) ^ (r - 1)` for all `k : ℕ` and `1 ≤ r` when
  every vertex has `estBackconnectivity G lt r x ≤ k`.
- `PaperLib.SimpleGraph.prefixWeakReachSet_subset_biUnion`,
  `PaperLib.SimpleGraph.prefixWeakReachSet_eq_biUnion`: Dvořák's recursive decomposition of
  weak $r$-reachability along strong $r$-reachable first-exit vertices (inclusion under any prefix
  order, exact equality under any linear order).
- `PaperLib.SimpleGraph.geom_sum_eq_div`, `PaperLib.SimpleGraph.geom_sum_Icc_eq_div_sub_one`:
  exact natural-number geometric-sum identities `∑ j ∈ range (r + 1), k ^ j =
  (k ^ (r + 1) - 1) / (k - 1)` with exact divisibility `(k - 1) ∣ k ^ (r + 1) - 1` for `2 ≤ k`.
- `PaperLib.SimpleGraph.ncard_prefixWeakReachSet_le_of_sum_pow_le`: from the weighted strong-reach
  bound `∑ v ∈ R_r(x), (k - 1) ^ (r - d_v) ≤ k * (k - 1) ^ (r - 1)` for all `x` and `2 ≤ k`,
  every vertex satisfies `|W_r(u)| ≤ (k ^ (r + 1) - 1) / (k - 1) - 1`.
- `PaperLib.SimpleGraph.prefixCol_le_of_estBackconnectivity_le`,
  `PaperLib.SimpleGraph.prefixWcol_le_of_estBackconnectivity_le`,
  `PaperLib.SimpleGraph.prefixCol_le_all_of_estBackconnectivity_le`,
  `PaperLib.SimpleGraph.prefixWcol_le_geom_of_estBackconnectivity_le`: sharp strong and weak
  $r$-coloring bounds from bounded estimated $r$-backconnectivity (both in closed form for `2 ≤ k`
  and in unified form for all `k : ℕ`, including `k = 0` and `k = 1`).
- `PaperLib.SimpleGraph.prefixCol_le_of_prefixAdm_le`,
  `PaperLib.SimpleGraph.prefixWcol_le_of_prefixAdm_le`,
  `PaperLib.SimpleGraph.strongColoringNumber_le_of_admissibility_le`,
  `PaperLib.SimpleGraph.weakColoringNumber_le_of_admissibility_le`: corollaries bounding
  `prefixCol`, `prefixWcol`, `strongColoringNumber`, and `weakColoringNumber` in terms of
  `prefixAdm` and `admissibility`.

## References

- Z. Dvořák, *Constant-factor approximation of the domination number in sparse graphs*, European
  Journal of Combinatorics 34 (2013), 833–840, Lemma 6, `doi:10.1016/j.ejc.2012.12.004`.
- M. Grohe, S. Kreutzer, R. Rabinovich, S. Siebertz, and K. Stavropoulos, *Coloring and covering
  nowhere dense graphs*, SIAM Journal on Discrete Mathematics 32 (2018), 2467–2481,
  `doi:10.1137/18M1168753`.
* Michael Breen-McKay, Brian Lavallee, Blair D. Sullivan, *Hardness of the Generalized Coloring
  Numbers*, arXiv:2112.10562 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset

private lemma exists_first_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (P : V → Prop) (hu : ¬ P u) (hw : P w) :
    ∃ (z₀ : V) (hz₀ : z₀ ∈ p.support), P z₀ ∧
      ∀ z ∈ (p.takeUntil z₀ hz₀).support, z ≠ z₀ → ¬ P z := by
  induction p with
  | nil => exact (hu hw).elim
  | @cons u' v' w' hadj q ih =>
    by_cases hv' : P v'
    · refine ⟨v', List.mem_cons_of_mem u' q.start_mem_support, hv', fun z hz hzne ↦ ?_⟩
      rw [Walk.takeUntil_cons q.start_mem_support hadj.ne, Walk.takeUntil_first] at hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz.elim (fun h ↦ h ▸ hu) fun h ↦ (hzne h).elim
    · obtain ⟨z₀, hz₀', hPz₀, hfirst⟩ := ih hv' hw
      have huz₀ : u' ≠ z₀ := fun h ↦ hu (h ▸ hPz₀)
      refine ⟨z₀, List.mem_cons_of_mem u' hz₀', hPz₀, fun z hz hzne ↦ ?_⟩
      rw [Walk.takeUntil_cons hz₀' huz₀, Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ h ▸ hu) fun hz' ↦ hfirst z hz' hzne

private lemma length_takeUntil_add_dropUntil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u z w : V} (p : G.Walk u w) (hz : z ∈ p.support) :
    (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
  rw [← Walk.length_append, Walk.take_spec p hz]

private lemma length_takeUntil_le' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u z w : V} (p : G.Walk u w) (hz : z ∈ p.support) :
    (p.takeUntil z hz).length ≤ p.length := by
  have := length_takeUntil_add_dropUntil p hz
  omega

private lemma getVert_takeUntil_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u z w : V}
    (p : G.Walk u w) (hz : z ∈ p.support) :
    p.getVert (p.takeUntil z hz).length = z := by
  have hspec := congrArg (fun q ↦ q.getVert (p.takeUntil z hz).length) (p.take_spec hz)
  rw [Walk.getVert_append] at hspec
  simpa using hspec.symm

/-! ### Shortest-path tree weighted reach bound -/

/-- **Shortest-path tree weighted reach bound**: let `G` be a finite simple graph, `lt` a prefix
order on `V`, `1 ≤ r`, and `k : ℕ`. If `estBackconnectivity G lt r x ≤ k` for every `x : V`, then
for every `u : V`,
`∑ v ∈ R_r(u, G_lt), (k - 1) ^ (r - reachDist G lt u v) ≤ k * (k - 1) ^ (r - 1)`. -/
theorem sum_pow_prefixReachSet_le {V : Type*} [Finite V] (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (hest : ∀ x : V, estBackconnectivity G lt r x ≤ k) (u : V) :
    ∑ v ∈ (Set.toFinite (prefixReachSet G lt r u)).toFinset,
      (k - 1) ^ (r - reachDist G lt u v) ≤ k * (k - 1) ^ (r - 1) := by
  classical
  cases nonempty_fintype V
  set R : Finset V := (Set.toFinite (prefixReachSet G lt r u)).toFinset
  have hmemR (v : V) : v ∈ R ↔ v ∈ prefixReachSet G lt r u := Set.Finite.mem_toFinset _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hR0 : R = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv ↦ ?_
      obtain ⟨⟨p, hp⟩, _, hdr⟩ := reachDist_spec ((hmemR v).mp hv)
      have hplen : p.length = reachDist G lt u v :=
        le_antisymm hp.2.2.1 (Nat.sInf_le ⟨p, hp.1, hp.2.1, le_rfl, hp.2.2.2⟩)
      have hsp : IsShortestQualifyingPath G lt r p :=
        isShortestQualifyingPath_iff_length_eq_reachDist.mpr ⟨hp.mono_radius hdr, hplen⟩
      have hpack : IsEstPacking G lt r u {⟨v, p⟩} :=
        ⟨fun q hq ↦ by obtain rfl := Finset.mem_singleton.mp hq; exact hsp, by simp⟩
      have h1 : 1 ≤ estBackconnectivity G lt r u := by
        simpa using hpack.card_le_estBackconnectivity
      exact Nat.not_succ_le_zero 0 (h1.trans (hest u))
    simp [hR0]
  -- Shortest interior distances from `u` within `{u} ∪ {x | lt x u}`
  let IsInt (x : V) (d : ℕ) : Prop :=
    ∃ p : G.Walk u x, p.IsPath ∧ p.length = d ∧ (x = u ∨ lt x u) ∧
      ∀ z ∈ p.support, z ≠ u → lt z u
  let ReachInt (x : V) : Prop := ∃ d, IsInt x d
  have hu_int : IsInt u 0 :=
    ⟨Walk.nil, Walk.IsPath.nil, rfl, Or.inl rfl,
      fun z hz hzu ↦ (hzu (by simpa only [Walk.support_nil, List.mem_singleton] using hz)).elim⟩
  let δ (x : V) : ℕ := if h : ReachInt x then @Nat.find _ (Classical.decPred _) h else 0
  have hδ_spec {x : V} (hx : ReachInt x) : IsInt x (δ x) := by
    simp only [δ, hx, ↓reduceDIte]
    exact @Nat.find_spec _ (Classical.decPred _) hx
  have hδ_le {x : V} {d : ℕ} (hd : IsInt x d) : δ x ≤ d := by
    have hx : ReachInt x := ⟨d, hd⟩
    simp only [δ, hx, ↓reduceDIte]
    exact @Nat.find_min' _ (Classical.decPred _) hx d hd
  have hδ_of_walk {x : V} (hx : x = u ∨ lt x u) (w : G.Walk u x)
      (hint : ∀ z ∈ w.support, z ≠ u → lt z u) : ReachInt x ∧ δ x ≤ w.length := by
    have hi : IsInt x w.bypass.length :=
      ⟨w.bypass, w.bypass_isPath, rfl, hx,
        fun z hz ↦ hint z (w.support_bypass_subset_support hz)⟩
    exact ⟨⟨_, hi⟩, (hδ_le hi).trans w.length_bypass_le_length⟩
  have hδ_u : δ u = 0 := Nat.eq_zero_of_le_zero (hδ_le hu_int)
  have hR_not_int {v : V} (hv : v ∈ R) : ¬ ReachInt v := by
    rintro ⟨_, _, _, _, hvu, _⟩
    obtain ⟨_, hne, _, _, hnv, _⟩ := (hmemR v).mp hv
    exact hvu.elim (fun h ↦ hne h.symm) hnv
  have hri_lt_u {z : V} (hz : ReachInt z) (hzu : z ≠ u) : lt z u := by
    obtain ⟨_, _, _, h, _⟩ := hδ_spec hz
    exact h.resolve_left hzu
  -- Shortest-path parents for interior nodes and for leaves in `R`
  have hex_intPar {x : V} (hx : ReachInt x) (hxu : x ≠ u) :
      ∃ y : V, ReachInt y ∧ δ y + 1 = δ x ∧ G.Adj y x := by
    obtain ⟨p, hp, hplen, hxlt, hint⟩ := hδ_spec hx
    have hpos : 1 ≤ δ x := by
      by_contra h0
      exact hxu (Walk.eq_of_length_eq_zero (hplen.trans (by omega))).symm
    let y : V := p.getVert (δ x - 1)
    have hadj : G.Adj y x := by
      have h := p.adj_getVert_succ (by omega : δ x - 1 < p.length)
      rwa [show δ x - 1 + 1 = p.length by omega, Walk.getVert_length] at h
    have hys : y ∈ p.support := p.getVert_mem_support (δ x - 1)
    let q := p.takeUntil y hys
    have hqle : q.length ≤ p.length := length_takeUntil_le' p hys
    have hqlen : q.length = δ x - 1 :=
      hp.getVert_injOn hqle (show δ x - 1 ≤ p.length by omega) (getVert_takeUntil_length p hys)
    have hyu : y = u ∨ lt y u :=
      if h : y = u then Or.inl h else Or.inr (hint y hys h)
    have hy_int : IsInt y (δ x - 1) :=
      ⟨q, hp.takeUntil hys, hqlen, hyu,
        fun z hz ↦ hint z (p.support_takeUntil_subset_support hys hz)⟩
    refine ⟨y, ⟨_, hy_int⟩, ?_, hadj⟩
    have hle : δ y ≤ δ x - 1 := hδ_le hy_int
    have hge : δ x ≤ δ y + 1 := by
      obtain ⟨r₀, _, hr₀len, _, hr₀int⟩ := hδ_spec ⟨_, hy_int⟩
      refine (hδ_of_walk hxlt (r₀.append (Walk.cons hadj Walk.nil)) fun z hz hzu ↦ ?_).2.trans
        (by simp [hr₀len])
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hz2
      · exact hr₀int z hz1 hzu
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hz2
        exact hz2 ▸ hxlt.resolve_left hxu
    omega
  have hex_leafPar {v : V} (hv : v ∈ R) :
      ∃ y : V, ReachInt y ∧ δ y + 1 = reachDist G lt u v ∧ G.Adj y v := by
    obtain ⟨⟨p, hne, hp, hplen_le, hnv, hint⟩, hdpos, _⟩ := reachDist_spec ((hmemR v).mp hv)
    have hplen : p.length = reachDist G lt u v :=
      le_antisymm hplen_le (Nat.sInf_le ⟨p, hne, hp, le_rfl, hnv, hint⟩)
    let y : V := p.getVert (p.length - 1)
    have hadj : G.Adj y v := by
      have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
      rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
    have hys : y ∈ p.support := p.getVert_mem_support (p.length - 1)
    let q := p.takeUntil y hys
    have hqle : q.length ≤ p.length := length_takeUntil_le' p hys
    have hqlen : q.length = p.length - 1 :=
      hp.getVert_injOn hqle (show p.length - 1 ≤ p.length by omega)
        (getVert_takeUntil_length p hys)
    have hyu : y = u ∨ lt y u :=
      if h : y = u then Or.inl h else Or.inr (hint y hys h hadj.ne)
    have hy_int : IsInt y (p.length - 1) :=
      ⟨q, hp.takeUntil hys, hqlen, hyu, fun z hz hzu ↦
        hint z (p.support_takeUntil_subset_support hys hz) hzu fun hzv ↦ by
          have hnodup := hp.support_nodup
          rw [← p.take_spec hys, Walk.support_append, List.nodup_append] at hnodup
          have htail : ∀ {a : V} (r₀ : G.Walk a v), a ≠ v → v ∈ r₀.support.tail := by
            intro a r₀ han
            cases r₀ with
            | nil => exact (han rfl).elim
            | cons _ r' => exact r'.end_mem_support
          exact hnodup.2.2 z hz v (htail (p.dropUntil y hys) hadj.ne) hzv⟩
    refine ⟨y, ⟨_, hy_int⟩, ?_, hadj⟩
    have hle : δ y ≤ p.length - 1 := hδ_le hy_int
    have hge : reachDist G lt u v ≤ δ y + 1 := by
      obtain ⟨r₀, _, hr₀len, _, hr₀int⟩ := hδ_spec ⟨_, hy_int⟩
      refine Nat.sInf_le (mem_prefixReachSet_of_walk hne hnv
        (r₀.append (Walk.cons hadj Walk.nil)) (by simp [hr₀len]) fun z hz hzu hzv ↦ ?_)
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hz2
      · exact hr₀int z hz1 hzu
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hz2
        exact (hzv hz2).elim
    omega
  -- Shortest-path tree domain, depth, parent, and root-to-node walk `upWalk`
  let InDom (x : V) : Prop := x ∈ R ∨ ReachInt x
  let dep (x : V) : ℕ := if x ∈ R then reachDist G lt u x else δ x
  let par (x : V) : V :=
    if hx : x ∈ R then (hex_leafPar hx).choose
    else if hx' : ReachInt x ∧ x ≠ u then (hex_intPar hx'.1 hx'.2).choose
    else u
  have hpar_spec {x : V} (hx : InDom x) (hxu : x ≠ u) :
      ReachInt (par x) ∧ dep (par x) + 1 = dep x ∧ G.Adj (par x) x := by
    by_cases hR : x ∈ R
    · obtain ⟨hri, hdeq, hadj⟩ := (hex_leafPar hR).choose_spec
      have hnR : (hex_leafPar hR).choose ∉ R := fun h ↦ hR_not_int h hri
      simp only [par, hR, ↓reduceDIte, dep, hnR, ↓reduceIte]
      exact ⟨hri, hdeq, hadj⟩
    · have hri : ReachInt x := hx.resolve_left hR
      obtain ⟨hpri, hdeq, hadj⟩ := (hex_intPar hri hxu).choose_spec
      have hnR : (hex_intPar hri hxu).choose ∉ R := fun h ↦ hR_not_int h hpri
      have hpar_eq : par x = (hex_intPar hri hxu).choose := by
        simp only [par, hR, ↓reduceDIte]
        exact dite_eq_left_of_eq_true (eq_true ⟨hri, hxu⟩)
      rw [hpar_eq]
      simp only [dep, hR, hnR, ↓reduceIte]
      exact ⟨hpri, hdeq, hadj⟩
  have hdep_eq_zero_iff {x : V} (hx : InDom x) : dep x = 0 ↔ x = u := by
    constructor
    · intro h0
      by_contra hne
      have := (hpar_spec hx hne).2.1
      omega
    · intro h
      rw [h]
      have hunR : u ∉ R := fun hu ↦ notMem_prefixReachSet_self G lt r u ((hmemR u).mp hu)
      simp only [dep, hunR, ↓reduceIte, hδ_u]
  have hex_upWalk : ∀ (d : ℕ) (x : V), InDom x → dep x = d →
      ∃ w : G.Walk u x, w.length = d ∧
        (∀ i ≤ d, dep (w.getVert i) = i) ∧
        (∀ z ∈ w.support, z ≠ x → ReachInt z) ∧
        (∀ i, i + 1 ≤ d → par (w.getVert (i + 1)) = w.getVert i) := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      obtain rfl := (hdep_eq_zero_iff hx).mp hd
      refine ⟨Walk.nil, rfl, fun i hi ↦ ?_, fun z hz hzx ↦ ?_, fun _ hi ↦ by omega⟩
      · obtain rfl : i = 0 := by omega
        simpa using hd
      · simp only [Walk.support_nil, List.mem_singleton] at hz
        exact (hzx hz).elim
    | succ m ih =>
      intro x hx hd
      have hxu : x ≠ u := fun h ↦ by rw [(hdep_eq_zero_iff hx).mpr h] at hd; omega
      have hps := hpar_spec hx hxu
      have hdm : dep (par x) = m := by omega
      obtain ⟨q, hlen, hgv, hint, hpar_gv⟩ := ih (par x) (Or.inr hps.1) hdm
      set qa := q.append (Walk.cons hps.2.2 Walk.nil)
      have hqalen : qa.length = m + 1 := by simp [qa, hlen]
      have hgv_le : ∀ j ≤ m, qa.getVert j = q.getVert j := fun j hj ↦ by
        simp only [qa, Walk.getVert_append, hlen]
        split_ifs with hlt
        · rfl
        · obtain rfl : j = m := by omega
          simp [← hlen, Walk.getVert_length]
      have hgv_top : qa.getVert (m + 1) = x := by
        rw [← hqalen, Walk.getVert_length]
      refine ⟨qa, hqalen, fun i hi ↦ ?_, fun z hz hzx ↦ ?_, fun i hi ↦ ?_⟩
      · rcases lt_or_eq_of_le hi with hilt | heq
        · rw [hgv_le i (by omega), hgv i (by omega)]
        · rw [heq, hgv_top, hd]
      · rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hzq | hzt
        · exact if hzp : z = par x then hzp ▸ hps.1 else hint z hzq hzp
        · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hzt
          exact (hzx hzt).elim
      · rcases lt_or_eq_of_le (show i ≤ m by omega) with hilt | heq
        · rw [hgv_le (i + 1) hilt, hgv_le i (by omega), hpar_gv i hilt]
        · rw [heq, hgv_top, hgv_le m le_rfl, ← hlen, Walk.getVert_length]
  let upWalk (x : V) (hx : InDom x) : G.Walk u x := (hex_upWalk (dep x) x hx rfl).choose
  have hup_len {x : V} (hx : InDom x) : (upWalk x hx).length = dep x :=
    (hex_upWalk (dep x) x hx rfl).choose_spec.1
  have hup_dep {x : V} (hx : InDom x) {i : ℕ} (hi : i ≤ dep x) :
      dep ((upWalk x hx).getVert i) = i :=
    (hex_upWalk (dep x) x hx rfl).choose_spec.2.1 i hi
  have hup_int {x : V} (hx : InDom x) {z : V} (hz : z ∈ (upWalk x hx).support) (hzx : z ≠ x) :
      ReachInt z :=
    (hex_upWalk (dep x) x hx rfl).choose_spec.2.2.1 z hz hzx
  have hup_dom {x : V} (hx : InDom x) {z : V} (hz : z ∈ (upWalk x hx).support) : InDom z :=
    if hzx : z = x then hzx ▸ hx else Or.inr (hup_int hx hz hzx)
  have hup_par {x : V} (hx : InDom x) {i : ℕ} (hi : i + 1 ≤ dep x) :
      par ((upWalk x hx).getVert (i + 1)) = (upWalk x hx).getVert i :=
    (hex_upWalk (dep x) x hx rfl).choose_spec.2.2.2 i hi
  have hup_isPath {x : V} (hx : InDom x) : (upWalk x hx).IsPath := by
    rw [Walk.isPath_def]
    refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_
    have hlen_sup : (upWalk x hx).support.length = dep x + 1 := by
      rw [Walk.length_support, hup_len hx]
    have hi : (i : ℕ) ≤ dep x := Nat.lt_succ_iff.mp (i.isLt.trans_eq hlen_sup)
    have hj : (j : ℕ) ≤ dep x := Nat.lt_succ_iff.mp (j.isLt.trans_eq hlen_sup)
    have hgi : (upWalk x hx).getVert i = (upWalk x hx).support[i] :=
      Walk.getVert_eq_support_getElem (upWalk x hx) (by rwa [hup_len hx])
    have hgj : (upWalk x hx).getVert j = (upWalk x hx).support[j] :=
      Walk.getVert_eq_support_getElem (upWalk x hx) (by rwa [hup_len hx])
    have hdeq : dep ((upWalk x hx).getVert i) = dep ((upWalk x hx).getVert j) :=
      congrArg dep (hgi.trans (hij.trans hgj.symm))
    rw [hup_dep hx hi, hup_dep hx hj] at hdeq
    exact Fin.ext hdeq
  have hup_mem_iff {x : V} (hx : InDom x) (z : V) :
      z ∈ (upWalk x hx).support ↔ dep z ≤ dep x ∧ (upWalk x hx).getVert (dep z) = z := by
    refine ⟨fun hz ↦ ?_, fun ⟨_, hgv⟩ ↦ hgv ▸ (upWalk x hx).getVert_mem_support (dep z)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hile : i ≤ dep x := by
      rw [Walk.length_support, hup_len hx] at hi; omega
    have hgv : (upWalk x hx).getVert i = (upWalk x hx).support[i] :=
      Walk.getVert_eq_support_getElem (upWalk x hx) (by rwa [hup_len hx])
    rw [← hgv, hup_dep hx hile]
    exact ⟨hile, rfl⟩
  have hup_prefix_gv {x y : V} (hx : InDom x) (hy : InDom y) (hxy : x ∈ (upWalk y hy).support) :
      ∀ i ≤ dep x, (upWalk y hy).getVert i = (upWalk x hx).getVert i := by
    obtain ⟨hdle, hgvx⟩ := (hup_mem_iff hy x).mp hxy
    have hback : ∀ m ≤ dep x,
        (upWalk y hy).getVert (dep x - m) = (upWalk x hx).getVert (dep x - m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.sub_zero, hgvx]
        rw [← hup_len hx, Walk.getVert_length]
      | succ m ih =>
        intro hm
        have hsub : dep x - (m + 1) + 1 = dep x - m := by omega
        rw [← hup_par hy (by omega), ← hup_par hx (by omega), hsub, ih (by omega)]
    intro i hi
    simpa [show dep x - (dep x - i) = i by omega] using hback (dep x - i) (by omega)
  have hup_lt_u {x : V} (hx : InDom x) {z : V} (hz : z ∈ (upWalk x hx).support) (hzu : z ≠ u)
      (hzx : z ≠ x) : lt z u :=
    hri_lt_u (hup_int hx hz hzx) hzu
  have hup_takeUntil_len {x y : V} (hy : InDom y) (hxy : x ∈ (upWalk y hy).support) :
      ((upWalk y hy).takeUntil x hxy).length = dep x := by
    obtain ⟨hdle, hgvx⟩ := (hup_mem_iff hy x).mp hxy
    have htle := length_takeUntil_le' (upWalk y hy) hxy
    exact (hup_isPath hy).getVert_injOn htle (by rw [hup_len hy]; exact hdle)
      ((getVert_takeUntil_length (upWalk y hy) hxy).trans hgvx.symm)
  -- Active tree `T`, children, and leaf partitions
  let T : Finset V := insert u (R.attach.biUnion fun w ↦
    (upWalk w.val (Or.inl w.property)).support.toFinset)
  have hdep_u : dep u = 0 := (hdep_eq_zero_iff (Or.inr ⟨0, hu_int⟩)).mpr rfl
  have hT_dom {x : V} (hx : x ∈ T) : InDom x ∧ dep x ≤ r := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨Or.inr ⟨0, hu_int⟩, by omega⟩
    · obtain ⟨w, -, hxw⟩ := Finset.mem_biUnion.mp hx'
      rw [List.mem_toFinset] at hxw
      have hdw : dep w.val ≤ r := by
        simpa [dep, w.property] using (reachDist_spec ((hmemR w.val).mp w.property)).2.2
      exact ⟨hup_dom (Or.inl w.property) hxw, (((hup_mem_iff
          (Or.inl w.property) x).mp hxw).1).trans hdw⟩
  let leaves (x : V) : Finset V :=
    (R.attach.filter fun w ↦ x ∈ (upWalk w.val (Or.inl w.property)).support).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_leaves {x v : V} :
      v ∈ leaves x ↔ ∃ hv : v ∈ R, x ∈ (upWalk v (Or.inl hv)).support := by
    simp only [leaves, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hx, rfl⟩
      exact ⟨ha, hx⟩
    · rintro ⟨hv, hx⟩
      exact ⟨v, hv, hx, rfl⟩
  let children (x : V) : Finset V := (T.erase u).filter fun c ↦ par c = x
  have hchild_mem {x c : V} (hc : c ∈ children x) : c ≠ u ∧ c ∈ T ∧ par c = x := by
    obtain ⟨hce, hpc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcu, hcT⟩ := Finset.mem_erase.mp hce
    exact ⟨hcu, hcT, hpc⟩
  have hchild_dep {x c : V} (hc : c ∈ children x) : dep c = dep x + 1 := by
    obtain ⟨hcu, hcT, rfl⟩ := hchild_mem hc
    exact (hpar_spec (hT_dom hcT).1 hcu).2.1.symm
  have hchild_parent_supp {x c w : V} (hc : c ∈ children x) (hw : w ∈ R)
      (hcw : c ∈ (upWalk w (Or.inl hw)).support) : x ∈ (upWalk w (Or.inl hw)).support := by
    obtain ⟨_, _, hpc⟩ := hchild_mem hc
    have hdc := hchild_dep hc
    obtain ⟨hdle, hgvc⟩ := (hup_mem_iff (Or.inl hw) c).mp hcw
    have hgvx : (upWalk w (Or.inl hw)).getVert (dep x) = x := by
      have hp := hup_par (Or.inl hw) (i := dep x) (by omega)
      rw [← hdc, hgvc, hpc] at hp
      exact hp.symm
    exact (hup_mem_iff (Or.inl hw) x).mpr ⟨by omega, hgvx⟩
  have hchild_nonempty {x c : V} (hc : c ∈ children x) : (leaves c).Nonempty := by
    obtain ⟨hcu, hcT, _⟩ := hchild_mem hc
    obtain ⟨w, -, hcw⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp hcT).resolve_left hcu)
    exact ⟨w.val, hmem_leaves.mpr ⟨w.property, List.mem_toFinset.mp hcw⟩⟩
  have hleaves_u : leaves u = R := by
    ext v
    rw [hmem_leaves]
    exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, (upWalk v (Or.inl hv)).start_mem_support⟩⟩
  have hleaves_leaf {v : V} (hv : v ∈ R) : leaves v = {v} := by
    ext w
    rw [hmem_leaves, Finset.mem_singleton]
    refine ⟨fun ⟨hw, hvw⟩ ↦ ?_, ?_⟩
    · by_contra hne
      exact hR_not_int hv (hup_int (Or.inl hw) hvw (Ne.symm hne))
    · intro h
      rw [h]
      exact ⟨hv, (upWalk v (Or.inl hv)).end_mem_support⟩
  have hleaves_split {x : V} (hxR : x ∉ R) :
      leaves x = (children x).biUnion leaves ∧
        (children x : Set V).PairwiseDisjoint leaves := by
    refine ⟨Finset.ext fun w ↦ ?_,
      fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    · rw [Finset.mem_biUnion, hmem_leaves]
      constructor
      · rintro ⟨hw, hxw⟩
        have hwx : x ≠ w := fun h ↦ hxR (h ▸ hw)
        obtain ⟨hdle, hgvx⟩ := (hup_mem_iff (Or.inl hw) x).mp hxw
        have hdlt : dep x + 1 ≤ dep w := by
          rcases lt_or_eq_of_le hdle with h | h
          · exact h
          · rw [h, ← hup_len (Or.inl hw), Walk.getVert_length] at hgvx
            exact (hwx hgvx.symm).elim
        let c := (upWalk w (Or.inl hw)).getVert (dep x + 1)
        have hcw : c ∈ (upWalk w (Or.inl hw)).support :=
          (upWalk w (Or.inl hw)).getVert_mem_support (dep x + 1)
        have hpar_c : par c = x := (hup_par (Or.inl hw) hdlt).trans hgvx
        have hdep_c : dep c = dep x + 1 := hup_dep (Or.inl hw) hdlt
        have hcu : c ≠ u := fun h ↦ by rw [h, hdep_u] at hdep_c; omega
        have hcT : c ∈ T := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hcw⟩)
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hcu, hcT⟩, hpar_c⟩,
          hmem_leaves.mpr ⟨hw, hcw⟩⟩
      · rintro ⟨c, hc, hw⟩
        obtain ⟨hwR, hcw⟩ := hmem_leaves.mp hw
        exact ⟨hwR, hchild_parent_supp hc hwR hcw⟩
    · obtain ⟨hwR, hc₁w⟩ := hmem_leaves.mp hw₁
      obtain ⟨_, hc₂w⟩ := hmem_leaves.mp hw₂
      have g1 := ((hup_mem_iff (Or.inl hwR) c₁).mp hc₁w).2
      have g2 := ((hup_mem_iff (Or.inl hwR) c₂).mp hc₂w).2
      rw [hchild_dep hc₁] at g1
      rw [hchild_dep hc₂] at g2
      exact hne (g1.symm.trans g2)
  have hbranch_gv {x c w z : V} (hc : c ∈ children x) (hw : w ∈ R)
      (hcw : c ∈ (upWalk w (Or.inl hw)).support) (hzw : z ∈ (upWalk w (Or.inl hw)).support)
      (hdz : dep x + 1 ≤ dep z) :
      (upWalk z (hup_dom (Or.inl hw) hzw)).getVert (dep x + 1) = c := by
    have hz_eq := hup_prefix_gv (hup_dom (Or.inl hw) hzw) (Or.inl hw) hzw (dep x + 1) hdz
    have hc_eq := ((hup_mem_iff (Or.inl hw) c).mp hcw).2
    rw [hchild_dep hc] at hc_eq
    exact hz_eq.symm.trans hc_eq
  -- Root branching bound: `#(children u) ≤ k`
  have hroot_card : #(children u) ≤ k := by
    let pick (c : {c // c ∈ children u}) : {w // w ∈ R} :=
      ⟨(hchild_nonempty c.property).choose, (hmem_leaves.mp
          (hchild_nonempty c.property).choose_spec).1⟩
    have hpick_mem (c : {c // c ∈ children u}) :
        c.val ∈ (upWalk (pick c).val (Or.inl (pick c).property)).support :=
      (hmem_leaves.mp (hchild_nonempty c.property).choose_spec).2
    let rw (c : {c // c ∈ children u}) : G.RootedWalk u :=
      ⟨(pick c).val, upWalk (pick c).val (Or.inl (pick c).property)⟩
    have hdisj (c₁ c₂ : {c // c ∈ children u}) (hne : c₁ ≠ c₂) (z : V)
        (hz₁ : z ∈ (rw c₁).walk.support) (hz₂ : z ∈ (rw c₂).walk.support) : z = u := by
      by_contra hzu
      have hdz : dep u + 1 ≤ dep z := by
        have hpos := Nat.pos_of_ne_zero fun h0 ↦
          hzu ((hdep_eq_zero_iff (hup_dom (Or.inl (pick c₁).property) hz₁)).mp h0)
        omega
      have b1 := hbranch_gv c₁.property (pick c₁).property (hpick_mem c₁) hz₁ hdz
      have b2 := hbranch_gv c₂.property (pick c₂).property (hpick_mem c₂) hz₂ hdz
      exact hne (Subtype.ext (b1.symm.trans b2))
    have hrw_short (c : {c // c ∈ children u}) : IsShortestQualifyingPath G lt r (rw c).walk := by
      have hwR := (pick c).property
      obtain ⟨_, hne, _, _, hnv, _⟩ := (hmemR (pick c).val).mp hwR
      have hlen : (rw c).walk.length = reachDist G lt u (pick c).val := by
        simp [rw, hup_len (Or.inl hwR), dep, hwR]
      exact isShortestQualifyingPath_iff_length_eq_reachDist.mpr
        ⟨⟨hne, hup_isPath (Or.inl hwR),
          hlen.trans_le (reachDist_spec ((hmemR (pick c).val).mp hwR)).2.2, hnv,
          fun z hz hzu hzw ↦ hup_lt_u (Or.inl hwR) hz hzu hzw⟩, hlen⟩
    have hrw_inj : Function.Injective rw := by
      intro c₁ c₂ heq
      by_contra hne
      have hw1 : (pick c₁).val ∈ (rw c₁).walk.support := (rw c₁).walk.end_mem_support
      have hw2 : (pick c₁).val ∈ (rw c₂).walk.support := by
        rw [← heq]; exact hw1
      have hequ := hdisj c₁ c₂ hne (pick c₁).val hw1 hw2
      exact notMem_prefixReachSet_self G lt r u (hequ ▸ (hmemR _).mp (pick c₁).property)
    let P : Finset (G.RootedWalk u) := (children u).attach.image rw
    have hP : IsEstPacking G lt r u P := by
      refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne z hz₁ hz₂ ↦ ?_⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq
        exact hrw_short c
      · obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
        obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
        exact hdisj c₁ c₂ (fun h ↦ hne (congrArg rw h)) z hz₁ hz₂
    calc #(children u) = #P := by
          rw [Finset.card_image_of_injective _ hrw_inj, Finset.card_attach]
      _ ≤ estBackconnectivity G lt r u := hP.card_le_estBackconnectivity
      _ ≤ k := hest u
  -- Internal branching bound: for `x ∈ T`, `x ≠ u`, `x ∉ R`, `#(children x) ≤ k - 1`
  have hint_card {x : V} (hxT : x ∈ T) (hxu : x ≠ u) (hxR : x ∉ R) :
      #(children x) ≤ k - 1 := by
    have hx_ri : ReachInt x := (hT_dom hxT).1.resolve_left hxR
    have hx_dom : InDom x := Or.inr hx_ri
    have hx_lt_u : lt x u := hri_lt_u hx_ri hxu
    have hdx_eq : dep x = δ x := by simp [dep, hxR]
    have hdx_le : dep x ≤ r := (hT_dom hxT).2
    -- (1) Upward shortest qualifying path from `x` along `(upWalk x).reverse`
    let qUp : G.Walk x u := (upWalk x hx_dom).reverse
    have hqUp_path : qUp.IsPath := (hup_isPath hx_dom).reverse
    obtain ⟨z₀, hz₀, ⟨hz₀x, hnz₀x⟩, hfirst₀⟩ :=
      exists_first_support qUp (fun z ↦ z ≠ x ∧ ¬ lt z x)
        (fun h ↦ h.1 rfl) ⟨hxu.symm, IsPrefixOrder.asym hx_lt_u⟩
    let pUp : G.Walk x z₀ := qUp.takeUntil z₀ hz₀
    have hpUp_dep_lt {z : V} (hz : z ∈ pUp.support) (hzx : z ≠ x) :
        z ∈ (upWalk x hx_dom).support ∧ dep z < dep x := by
      have hz_rev : z ∈ qUp.support := qUp.support_takeUntil_subset_support hz₀ hz
      have hz_up : z ∈ (upWalk x hx_dom).support := by
        simpa [qUp, Walk.support_reverse] using hz_rev
      obtain ⟨hdle, hgv⟩ := (hup_mem_iff hx_dom z).mp hz_up
      refine ⟨hz_up, lt_of_le_of_ne hdle fun heq ↦ hzx ?_⟩
      rw [heq, ← hup_len hx_dom, Walk.getVert_length] at hgv
      exact hgv.symm
    obtain ⟨hz₀_up, hdz₀_lt⟩ := hpUp_dep_lt pUp.end_mem_support hz₀x
    have hz₀_ri : ReachInt z₀ := hup_int hx_dom hz₀_up hz₀x
    have hpUp_len : pUp.length = dep x - dep z₀ := by
      have hsplit := (upWalk x hx_dom).take_spec hz₀_up
      have htl := hup_takeUntil_len hx_dom hz₀_up
      have hdl : ((upWalk x hx_dom).dropUntil z₀ hz₀_up).length = dep x - dep z₀ := by
        have := length_takeUntil_add_dropUntil (upWalk x hx_dom) hz₀_up
        rw [htl, hup_len hx_dom] at this; omega
      have hgv_drop : qUp.getVert (dep x - dep z₀) = z₀ := by
        have hrev : qUp = ((upWalk x hx_dom).dropUntil z₀ hz₀_up).reverse.append
            ((upWalk x hx_dom).takeUntil z₀ hz₀_up).reverse := by
          simp only [qUp]
          conv_lhs => rw [← hsplit]
          rw [Walk.reverse_append]
        rw [hrev, Walk.getVert_append]
        have hrlen : ((upWalk x hx_dom).dropUntil z₀ hz₀_up).reverse.length = dep x - dep z₀ := by
          simpa using hdl
        simp [hrlen]
      have hple : pUp.length ≤ qUp.length := length_takeUntil_le' qUp hz₀
      have hqlen : qUp.length = dep x := by simp [qUp, hup_len hx_dom]
      exact hqUp_path.getVert_injOn hple (show dep x - dep z₀ ≤ qUp.length by omega)
        ((getVert_takeUntil_length qUp hz₀).trans hgv_drop.symm)
    have hpUp_qual : IsQualifyingPath G lt r pUp :=
      ⟨hz₀x.symm, hqUp_path.takeUntil hz₀, by omega, hnz₀x,
        fun z hz hzx hzz₀ ↦ Classical.byContradiction fun hnl ↦ hfirst₀ z hz hzz₀ ⟨hzx, hnl⟩⟩
    have hpUp_short : IsShortestQualifyingPath G lt r pUp := by
      refine ⟨hpUp_qual, fun q hq ↦ ?_⟩
      let w : G.Walk u x := (upWalk z₀ (Or.inr hz₀_ri)).append q.reverse
      have hw_int : ∀ z ∈ w.support, z ≠ u → lt z u := by
        intro z hz hzu
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · by_cases hzz₀ : z = z₀
          · exact hri_lt_u (hzz₀ ▸ hz₀_ri) hzu
          · exact hup_lt_u (Or.inr hz₀_ri) hz1 hzu hzz₀
        · have hzq : z ∈ q.support := by
            simpa [Walk.support_reverse] using List.mem_of_mem_tail hz2
          by_cases hzx : z = x
          · exact hzx ▸ hx_lt_u
          · by_cases hzz₀ : z = z₀
            · exact hri_lt_u (hzz₀ ▸ hz₀_ri) hzu
            · exact IsPrefixOrder.trans (hq.2.2.2.2 z hzq hzx hzz₀) hx_lt_u
      have hδle := (hδ_of_walk (Or.inr hx_lt_u) w hw_int).2
      have hwlen : w.length = dep z₀ + q.length := by
        simp [w, hup_len (Or.inr hz₀_ri)]
      have hqlen := hq.2.2.1
      omega
    -- (2) Downward shortest qualifying path for each child `c ∈ children x`
    let pick (c : {c // c ∈ children x}) : {w // w ∈ R} :=
      ⟨(hchild_nonempty c.property).choose, (hmem_leaves.mp
          (hchild_nonempty c.property).choose_spec).1⟩
    have hpick_c (c : {c // c ∈ children x}) :
        c.val ∈ (upWalk (pick c).val (Or.inl (pick c).property)).support :=
      (hmem_leaves.mp (hchild_nonempty c.property).choose_spec).2
    have hpick_x (c : {c // c ∈ children x}) :
        x ∈ (upWalk (pick c).val (Or.inl (pick c).property)).support :=
      hchild_parent_supp c.property (pick c).property (hpick_c c)
    let qDown (c : {c // c ∈ children x}) : G.Walk x (pick c).val :=
      (upWalk (pick c).val (Or.inl (pick c).property)).dropUntil x (hpick_x c)
    have hpick_end (c : {c // c ∈ children x}) : (pick c).val ≠ x ∧ ¬ lt (pick c).val x := by
      refine ⟨fun h ↦ hxR (h ▸ (pick c).property), fun hlt ↦ ?_⟩
      obtain ⟨_, _, _, _, hnv, _⟩ := (hmemR (pick c).val).mp (pick c).property
      exact hnv (IsPrefixOrder.trans hlt hx_lt_u)
    have hex_down (c : {c // c ∈ children x}) :=
      exists_first_support (qDown c) (fun z ↦ z ≠ x ∧ ¬ lt z x)
        (fun h ↦ h.1 rfl) (hpick_end c)
    let zc (c : {c // c ∈ children x}) : V := (hex_down c).choose
    let hzc (c : {c // c ∈ children x}) : zc c ∈ (qDown c).support :=
      (hex_down c).choose_spec.choose
    let pDown (c : {c // c ∈ children x}) : G.Walk x (zc c) := (qDown c).takeUntil (zc c) (hzc c)
    have hqDown_props (c : {c // c ∈ children x}) {z : V} (hz : z ∈ (qDown c).support) :
        z ∈ (upWalk (pick c).val (Or.inl (pick c).property)).support ∧
          (z ≠ x → dep x + 1 ≤ dep z) := by
      set uw := upWalk (pick c).val (Or.inl (pick c).property)
      have hsup : z ∈ uw.support := uw.support_dropUntil_subset_support (hpick_x c) hz
      refine ⟨hsup, fun hzx ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hj_le : j ≤ (qDown c).length := by
        rw [Walk.length_support] at hj; omega
      have hgj := (Walk.getVert_eq_support_getElem (qDown c) hj_le).symm
      rw [hgj] at hzx ⊢
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hz0 : j = 0 := by omega
        exact hzx (by simp [hz0])
      have htl : (uw.takeUntil x (hpick_x c)).length = dep x :=
        hup_takeUntil_len (Or.inl (pick c).property) (hpick_x c)
      have htot : (uw.takeUntil x (hpick_x c)).length + (qDown c).length = uw.length :=
        length_takeUntil_add_dropUntil uw (hpick_x c)
      have huw_len : uw.length = dep (pick c).val := hup_len (Or.inl (pick c).property)
      have hgv_uw : uw.getVert (dep x + j) = (qDown c).getVert j := by
        have hspec := congrArg (fun r' ↦ r'.getVert (dep x + j)) (uw.take_spec (hpick_x c)).symm
        simp only [Walk.getVert_append, htl, show ¬ dep x + j < dep x by omega, ↓reduceIte,
          Nat.add_sub_cancel_left] at hspec
        exact hspec
      rw [← hgv_uw, hup_dep (Or.inl (pick c).property) (by omega)]
      omega
    have hpDown_dep (c : {c // c ∈ children x}) {z : V} (hz : z ∈ (pDown c).support) (hzx : z ≠ x) :
        z ∈ (upWalk (pick c).val (Or.inl (pick c).property)).support ∧ dep x + 1 ≤ dep z := by
      have hq := hqDown_props c ((qDown c).support_takeUntil_subset_support (hzc c) hz)
      exact ⟨hq.1, hq.2 hzx⟩
    have hpDown_len (c : {c // c ∈ children x}) : (pDown c).length = dep (zc c) - dep x := by
      set uw := upWalk (pick c).val (Or.inl (pick c).property)
      have htl : (uw.takeUntil x (hpick_x c)).length = dep x :=
        hup_takeUntil_len (Or.inl (pick c).property) (hpick_x c)
      have htot : (uw.takeUntil x (hpick_x c)).length + (qDown c).length = uw.length :=
        length_takeUntil_add_dropUntil uw (hpick_x c)
      have huw_len : uw.length = dep (pick c).val := hup_len (Or.inl (pick c).property)
      have hple : (pDown c).length ≤ (qDown c).length := length_takeUntil_le' (qDown c) (hzc c)
      have hgv : uw.getVert (dep x + (pDown c).length) = zc c := by
        have hspec := congrArg (fun r' ↦ r'.getVert (dep x + (pDown c).length))
          (uw.take_spec (hpick_x c)).symm
        simp only [Walk.getVert_append, htl, show ¬ dep x + (pDown c).length < dep x by omega,
          ↓reduceIte, Nat.add_sub_cancel_left] at hspec
        exact hspec.trans (getVert_takeUntil_length (qDown c) (hzc c))
      have hdep_eq := hup_dep (Or.inl (pick c).property)
        (i := dep x + (pDown c).length) (by omega)
      rw [hgv] at hdep_eq
      omega
    have hpDown_short (c : {c // c ∈ children x}) :
        IsShortestQualifyingPath G lt r (pDown c) := by
      obtain ⟨⟨hzcx, hnzcx⟩, hfirstc⟩ := (hex_down c).choose_spec.choose_spec
      obtain ⟨hzc_up, hdzc_ge⟩ := hpDown_dep c (pDown c).end_mem_support hzcx
      have hdw_le : dep (pick c).val ≤ r := by
        simpa [dep, (pick c).property] using (reachDist_spec ((hmemR (pick c).val).mp
            (pick c).property)).2.2
      have hdzc_le : dep (zc c) ≤ r :=
        (((hup_mem_iff (Or.inl (pick c).property) (zc c)).mp hzc_up).1).trans hdw_le
      have hlen := hpDown_len c
      have hqpath : (qDown c).IsPath :=
        (hup_isPath (Or.inl (pick c).property)).dropUntil (hpick_x c)
      have hqual : IsQualifyingPath G lt r (pDown c) :=
        ⟨hzcx.symm, hqpath.takeUntil (hzc c), by omega, hnzcx,
          fun z hz hzx hzzc ↦ Classical.byContradiction fun hnl ↦ hfirstc z hz hzzc ⟨hzx, hnl⟩⟩
      refine ⟨hqual, fun q hq ↦ ?_⟩
      let w : G.Walk u (zc c) := (upWalk x hx_dom).append q
      have hwlen : w.length = dep x + q.length := by simp [w, hup_len hx_dom]
      have hqlen := hq.2.2.1
      have hw_int : ∀ z ∈ w.support, z ≠ u → z ≠ zc c → lt z u := by
        intro z hz hzu hzzc
        rw [Walk.support_append, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · exact if hzx : z = x then hzx ▸ hx_lt_u else hup_lt_u hx_dom hz1 hzu hzx
        · have hzq := List.mem_of_mem_tail hz2
          exact if hzx : z = x then hzx ▸ hx_lt_u
            else IsPrefixOrder.trans (hq.2.2.2.2 z hzq hzx hzzc) hx_lt_u
      by_cases hzw : zc c = (pick c).val
      · have hwR : zc c ∈ R := hzw ▸ (pick c).property
        obtain ⟨_, hne, _, _, hnv, _⟩ := (hmemR (zc c)).mp hwR
        have hmem := mem_prefixReachSet_of_walk hne hnv w le_rfl hw_int
        have hrd : reachDist G lt u (zc c) ≤ w.length := Nat.sInf_le hmem
        have hd_eq : dep (zc c) = reachDist G lt u (zc c) := by simp [dep, hwR]
        omega
      · have hzc_ri : ReachInt (zc c) := hup_int (Or.inl (pick c).property) hzc_up hzw
        have hzc_nR : zc c ∉ R := fun h ↦ hR_not_int h hzc_ri
        have hd_eq : dep (zc c) = δ (zc c) := by simp [dep, hzc_nR]
        have hδle := (hδ_of_walk (if h : zc c = u then Or.inl h else Or.inr (hri_lt_u hzc_ri h))
          w fun z hz hzu ↦ if hzzc : z = zc c then hri_lt_u (hzzc ▸ hzc_ri) hzu
            else hw_int z hz hzu hzzc).2
        omega
    -- (3) Assemble packing `{rwUp} ∪ image rwDown` of cardinality `1 + #(children x) ≤ k`
    let rwUp : G.RootedWalk x := ⟨z₀, pUp⟩
    let rwDown (c : {c // c ∈ children x}) : G.RootedWalk x := ⟨zc c, pDown c⟩
    have hdisj_up_down (c : {c // c ∈ children x}) (z : V) (hz₁ : z ∈ rwUp.walk.support)
        (hz₂ : z ∈ (rwDown c).walk.support) : z = x := by
      by_contra hzx
      have d1 := (hpUp_dep_lt hz₁ hzx).2
      have d2 := (hpDown_dep c hz₂ hzx).2
      omega
    have hdisj_down (c₁ c₂ : {c // c ∈ children x}) (hne : c₁ ≠ c₂) (z : V)
        (hz₁ : z ∈ (rwDown c₁).walk.support) (hz₂ : z ∈ (rwDown c₂).walk.support) : z = x := by
      by_contra hzx
      obtain ⟨hs₁, hd₁⟩ := hpDown_dep c₁ hz₁ hzx
      obtain ⟨hs₂, hd₂⟩ := hpDown_dep c₂ hz₂ hzx
      have b1 := hbranch_gv c₁.property (pick c₁).property (hpick_c c₁) hs₁ hd₁
      have b2 := hbranch_gv c₂.property (pick c₂).property (hpick_c c₂) hs₂ hd₂
      exact hne (Subtype.ext (b1.symm.trans b2))
    have hrwDown_inj : Function.Injective rwDown := by
      intro c₁ c₂ heq
      by_contra hne
      have he1 : zc c₁ ∈ (rwDown c₁).walk.support := (pDown c₁).end_mem_support
      have he2 : zc c₁ ∈ (rwDown c₂).walk.support := by rw [← heq]; exact he1
      exact (hex_down c₁).choose_spec.choose_spec.1.1 (hdisj_down c₁ c₂ hne (zc c₁) he1 he2)
    let D : Finset (G.RootedWalk x) := (children x).attach.image rwDown
    have hnotMem : rwUp ∉ D := by
      intro hmem
      obtain ⟨c, -, heq⟩ := Finset.mem_image.mp hmem
      have he1 : z₀ ∈ rwUp.walk.support := pUp.end_mem_support
      have he2 : z₀ ∈ (rwDown c).walk.support := by rw [heq]; exact he1
      exact hz₀x (hdisj_up_down c z₀ he1 he2)
    have hP : IsEstPacking G lt r x (insert rwUp D) := by
      refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne z hz₁ hz₂ ↦ ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hqD
        · exact hpUp_short
        · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hqD
          exact hpDown_short c
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₁) with rfl | h1
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₂) with rfl | h2
          · exact (hne rfl).elim
          · obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp h2
            exact hdisj_up_down c₂ z hz₁ hz₂
        · obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₂) with rfl | h2
          · exact hdisj_up_down c₁ z hz₂ hz₁
          · obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp h2
            exact hdisj_down c₁ c₂ (fun h ↦ hne (congrArg rwDown h)) z hz₁ hz₂
    have hcard : 1 + #(children x) ≤ k := by
      calc 1 + #(children x) = #(insert rwUp D) := by
            rw [Finset.card_insert_of_notMem hnotMem,
              Finset.card_image_of_injective _ hrwDown_inj, Finset.card_attach, add_comm]
        _ ≤ estBackconnectivity G lt r x := hP.card_le_estBackconnectivity
        _ ≤ k := hest x
    omega
  -- Reverse-depth induction on non-root tree vertices `x ∈ T \ {u}`
  let f (w : V) : ℕ := (k - 1) ^ (r - reachDist G lt u w)
  have hsub_bound : ∀ (s : ℕ) {x : V}, x ∈ T → x ≠ u → r - dep x = s →
      ∑ w ∈ leaves x, f w ≤ (k - 1) ^ s := by
    intro s
    induction s with
    | zero =>
      intro x hxT _ hs
      by_cases hxR : x ∈ R
      · have hdx : dep x = reachDist G lt u x := by simp [dep, hxR]
        simp [hleaves_leaf hxR, f, ← hdx, hs]
      · have hempty : children x = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
          have hdc := hchild_dep hc
          have hcle := (hT_dom (hchild_mem hc).2.1).2
          have hxle := (hT_dom hxT).2
          omega
        rw [(hleaves_split hxR).1, hempty]
        simp
    | succ s ih =>
      intro x hxT hxu hs
      by_cases hxR : x ∈ R
      · have hdx : dep x = reachDist G lt u x := by simp [dep, hxR]
        simp [hleaves_leaf hxR, f, ← hdx, hs]
      · obtain ⟨hsplit, hpd⟩ := hleaves_split hxR
        rw [hsplit, Finset.sum_biUnion hpd]
        calc ∑ c ∈ children x, ∑ w ∈ leaves c, f w
            ≤ ∑ _c ∈ children x, (k - 1) ^ s := Finset.sum_le_sum fun c hc ↦ by
              obtain ⟨hcu, hcT, _⟩ := hchild_mem hc
              have hdc := hchild_dep hc
              exact ih hcT hcu (by omega)
          _ = #(children x) * (k - 1) ^ s := by simp
          _ ≤ (k - 1) * (k - 1) ^ s := Nat.mul_le_mul_right _ (hint_card hxT hxu hxR)
          _ = (k - 1) ^ (s + 1) := (pow_succ' (k - 1) s).symm
  -- Conclude at the root `u`
  have huR : u ∉ R := fun h ↦ notMem_prefixReachSet_self G lt r u ((hmemR u).mp h)
  obtain ⟨hsplit_u, hpd_u⟩ := hleaves_split huR
  rw [← hleaves_u, hsplit_u, Finset.sum_biUnion hpd_u]
  calc ∑ c ∈ children u, ∑ w ∈ leaves c, f w
      ≤ ∑ _c ∈ children u, (k - 1) ^ (r - 1) := Finset.sum_le_sum fun c hc ↦ by
        obtain ⟨hcu, hcT, _⟩ := hchild_mem hc
        have hdc := hchild_dep hc
        exact hsub_bound (r - 1) hcT hcu (by omega)
    _ = #(children u) * (k - 1) ^ (r - 1) := by simp
    _ ≤ k * (k - 1) ^ (r - 1) := Nat.mul_le_mul_right _ hroot_card

/-! ### Strong reach bounds for `k ≥ 2`, `k = 1`, and `k = 0` -/

/-- If `2 ≤ k` and `∑ v ∈ R_r(u), (k - 1) ^ (r - d_v) ≤ k * (k - 1) ^ (r - 1)`, then
`(prefixReachSet G lt r u).ncard ≤ k * (k - 1) ^ (r - 1)`. -/
theorem ncard_prefixReachSet_le_of_sum_pow_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {lt : V → V → Prop} {r k : ℕ} (hk : 2 ≤ k) {u : V}
    (hsum : ∑ v ∈ (Set.toFinite (prefixReachSet G lt r u)).toFinset,
      (k - 1) ^ (r - reachDist G lt u v) ≤ k * (k - 1) ^ (r - 1)) :
    (prefixReachSet G lt r u).ncard ≤ k * (k - 1) ^ (r - 1) := by
  set R := (Set.toFinite (prefixReachSet G lt r u)).toFinset
  calc (prefixReachSet G lt r u).ncard = #R := by
        rw [← Set.ncard_coe_finset R, Set.Finite.coe_toFinset]
    _ = ∑ _v ∈ R, 1 := by simp
    _ ≤ ∑ v ∈ R, (k - 1) ^ (r - reachDist G lt u v) :=
        Finset.sum_le_sum fun _ _ ↦ Nat.one_le_pow _ _ (by omega)
    _ ≤ k * (k - 1) ^ (r - 1) := hsum

/-- When every vertex has `estBackconnectivity G lt r x = 0` and `1 ≤ r`, every `prefixReachSet`
is empty. -/
theorem prefixReachSet_eq_empty_of_estBackconnectivity_le_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) (lt : V → V → Prop) {r : ℕ} (_ : 1 ≤ r)
    (hest : ∀ x : V, estBackconnectivity G lt r x ≤ 0) (u : V) :
    prefixReachSet G lt r u = ∅ := by
  classical
  cases nonempty_fintype V
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  obtain ⟨⟨p, hp⟩, _, hdr⟩ := reachDist_spec hv
  have hplen : p.length = reachDist G lt u v :=
    le_antisymm hp.2.2.1 (Nat.sInf_le ⟨p, hp.1, hp.2.1, le_rfl, hp.2.2.2⟩)
  have hsp : IsShortestQualifyingPath G lt r p :=
    isShortestQualifyingPath_iff_length_eq_reachDist.mpr ⟨hp.mono_radius hdr, hplen⟩
  have hpack : IsEstPacking G lt r u {⟨v, p⟩} :=
    ⟨fun q hq ↦ by obtain rfl := Finset.mem_singleton.mp hq; exact hsp, by simp⟩
  have h1 : 1 ≤ estBackconnectivity G lt r u := by simpa using hpack.card_le_estBackconnectivity
  exact Nat.not_succ_le_zero 0 (h1.trans (hest u))

/-- When every vertex has `estBackconnectivity G lt r x ≤ 1` under a prefix order, every
$r$-reachable vertex lies at distance `1` (`prefixReachSet G lt s u = prefixReachSet G lt 1 u`
for all `1 ≤ s ≤ r`) and `(prefixReachSet G lt s u).ncard ≤ 1`. -/
theorem prefixReachSet_eq_one_and_ncard_le_one_of_estBackconnectivity_le_one {V : Type*}
    [Finite V] (G : SimpleGraph V) (lt : V → V → Prop) [IsPrefixOrder lt] {r s : ℕ}
    (hs1 : 1 ≤ s) (hsr : s ≤ r) (hest : ∀ x : V, estBackconnectivity G lt r x ≤ 1) (u : V) :
    prefixReachSet G lt s u = prefixReachSet G lt 1 u ∧
      (prefixReachSet G lt s u).ncard ≤ 1 := by
  classical
  cases nonempty_fintype V
  have hd1 : ∀ v ∈ prefixReachSet G lt r u, reachDist G lt u v = 1 := by
    intro v hv
    obtain ⟨⟨p, hne, hp, hplen_le, hnv, hint⟩, hdpos, hdr⟩ := reachDist_spec hv
    have hplen : p.length = reachDist G lt u v :=
      le_antisymm hplen_le (Nat.sInf_le ⟨p, hne, hp, le_rfl, hnv, hint⟩)
    by_contra hgt
    have hd2 : 2 ≤ p.length := by omega
    let x := p.getVert 1
    have hadj : G.Adj u x := by
      simpa [x] using p.adj_getVert_succ (by omega : 0 < p.length)
    have hxu : x ≠ u := hadj.ne.symm
    have hxv : x ≠ v := fun h ↦ by
      have hinj := hp.getVert_injOn (show 1 ≤ p.length by omega) (show p.length ≤
        p.length from le_rfl)
        (h.trans p.getVert_length.symm)
      omega
    have hx_lt_u : lt x u := hint x (p.getVert_mem_support 1) hxu hxv
    have hxs : x ∈ p.support := p.getVert_mem_support 1
    set pTail : G.Walk x v := p.dropUntil x hxs
    have htake_len : (p.takeUntil x hxs).length = 1 :=
      hp.getVert_injOn (length_takeUntil_le' p hxs) (show 1 ≤ p.length by omega)
        (getVert_takeUntil_length p hxs)
    have htail_len : pTail.length = p.length - 1 := by
      have htot : (p.takeUntil x hxs).length + pTail.length = p.length :=
        length_takeUntil_add_dropUntil p hxs
      omega
    have hu_not_tail : u ∉ pTail.support := by
      intro hut
      have hnodup := hp.support_nodup
      rw [← p.take_spec hxs, Walk.support_append, List.nodup_append] at hnodup
      have hu_take : u ∈ (p.takeUntil x hxs).support := (p.takeUntil x hxs).start_mem_support
      have htail_mem : ∀ {b : V} (r₀ : G.Walk x b), u ∈ r₀.support → u ∈ r₀.support.tail := by
        intro b r₀ hur
        cases r₀ with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hur
          exact (hxu hur.symm).elim
        | cons _ r' =>
          simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hur ⊢
          exact hur.resolve_left hxu.symm
      exact hnodup.2.2 u hu_take u (htail_mem pTail hut) rfl
    obtain ⟨z, hz, ⟨hzx, hnzx⟩, hfirst⟩ :=
      exists_first_support pTail (fun w ↦ w ≠ x ∧ ¬ lt w x)
        (fun h ↦ h.1 rfl) ⟨hxv.symm, fun hlt ↦ hnv (IsPrefixOrder.trans hlt hx_lt_u)⟩
    set q₂ : G.Walk x z := pTail.takeUntil z hz
    have hq₂d : q₂.length + (pTail.dropUntil z hz).length = pTail.length :=
      length_takeUntil_add_dropUntil pTail hz
    have hq₂_len_le : q₂.length ≤ r := by omega
    have hq₂_qual : IsQualifyingPath G lt r q₂ :=
      ⟨hzx.symm, (hp.dropUntil hxs).takeUntil hz, hq₂_len_le, hnzx,
        fun w hw hwx hwz ↦ Classical.byContradiction fun hnl ↦ hfirst w hw hwz ⟨hwx, hnl⟩⟩
    have hq₂_short : IsShortestQualifyingPath G lt r q₂ := by
      refine ⟨hq₂_qual, fun q' hq' ↦ ?_⟩
      let w : G.Walk u v :=
        (Walk.cons hadj Walk.nil).append (q'.append (pTail.dropUntil z hz))
      have hq₂_pos := hq₂_qual.one_le_length
      have hq'_len := hq'.2.2.1
      have hw_len : w.length ≤ p.length - 1 := by
        simp only [w, Walk.length_append, Walk.length_cons, Walk.length_nil]
        omega
      have hw_int : ∀ a ∈ w.support, a ≠ u → a ≠ v → lt a u := by
        intro a ha hau hav
        simp only [w, Walk.support_append, List.mem_append] at ha
        rcases ha with ha0 | ha_rest
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ha0
          exact ha0.elim (fun h ↦ (hau h).elim) (fun h ↦ h ▸ hx_lt_u)
        · have ha_rest' := List.mem_of_mem_tail ha_rest
          rw [List.mem_append] at ha_rest'
          rcases ha_rest' with ha1 | ha2
          · by_cases hax : a = x
            · exact hax ▸ hx_lt_u
            · by_cases haz : a = z
              · exact hint a (p.support_dropUntil_subset_support hxs (haz ▸ hz)) hau hav
              · exact IsPrefixOrder.trans (hq'.2.2.2.2 a ha1 hax haz) hx_lt_u
          · exact hint a
              (p.support_dropUntil_subset_support hxs
                (pTail.support_dropUntil_subset_support hz (List.mem_of_mem_tail ha2))) hau hav
      exact notMem_prefixReachSet_of_lt_reachDist (i := p.length - 1) (by omega)
        (mem_prefixReachSet_of_walk hne hnv w hw_len hw_int)
    let q₁ : G.Walk x u := Walk.cons hadj.symm Walk.nil
    have hq₁_short : IsShortestQualifyingPath G lt r q₁ :=
      ⟨⟨hxu, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxu]), by simpa [q₁] using hs1.trans hsr,
        IsPrefixOrder.asym hx_lt_u,
        fun a ha hax hau ↦ by
          simp only [q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ha
          exact ha.elim (fun h ↦ (hax h).elim) (fun h ↦ (hau h).elim)⟩,
        fun q' hq' ↦ hq'.1 (Walk.eq_of_length_eq_zero (by simpa [q₁] using hq'.2.2.1))⟩
    let rw₁ : G.RootedWalk x := ⟨u, q₁⟩
    let rw₂ : G.RootedWalk x := ⟨z, q₂⟩
    have hdisj : ∀ a ∈ q₁.support, a ∈ q₂.support → a = x := by
      intro a ha₁ ha₂
      simp only [q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ha₁
      exact ha₁.resolve_right fun hau ↦
        hu_not_tail (hau ▸ pTail.support_takeUntil_subset_support hz ha₂)
    have hne_rw : rw₁ ≠ rw₂ := fun heq ↦ by
      have htu : u = z := congrArg RootedWalk.target heq
      exact hu_not_tail (htu.symm ▸ hz)
    have hpack : IsEstPacking G lt r x {rw₁, rw₂} := by
      refine ⟨fun q hq ↦ ?_, fun a ha b hb hab w hwa hwb ↦ ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hq₁_short
        · obtain rfl := Finset.mem_singleton.mp hq'; exact hq₂_short
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hdisj w hwa hwb
        · exact hdisj w hwb hwa
        · exact (hab rfl).elim
    have h2 : 2 ≤ estBackconnectivity G lt r x := by
      have hc : #({rw₁, rw₂} : Finset (G.RootedWalk x)) = 2 := Finset.card_pair hne_rw
      exact hc ▸ hpack.card_le_estBackconnectivity
    exact absurd (h2.trans (hest x)) (by omega)
  have heq : prefixReachSet G lt s u = prefixReachSet G lt 1 u := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (prefixReachSet_mono_radius G lt hs1 u)
    have hv_r := prefixReachSet_mono_radius G lt hsr u hv
    have h1 := (reachDist_spec hv_r).1
    rwa [hd1 v hv_r] at h1
  refine ⟨heq, ?_⟩
  rw [heq]
  by_contra hgt
  obtain ⟨S, hSsub, hScard⟩ :=
    Set.exists_subset_card_eq (s := prefixReachSet G lt 1 u) (n := 2) (by omega)
  obtain ⟨v₁, v₂, hne, rfl⟩ := Set.ncard_eq_two.mp hScard
  have hv₁ : G.Adj u v₁ ∧ ¬ lt v₁ u := by
    simpa [prefixReachSet_one_eq] using hSsub (Set.mem_insert v₁ {v₂})
  have hv₂ : G.Adj u v₂ ∧ ¬ lt v₂ u := by
    simpa [prefixReachSet_one_eq] using hSsub (Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂))
  let rw₁ : G.RootedWalk u := ⟨v₁, Walk.cons hv₁.1 Walk.nil⟩
  let rw₂ : G.RootedWalk u := ⟨v₂, Walk.cons hv₂.1 Walk.nil⟩
  have hsh : ∀ {v : V} (h : G.Adj u v ∧ ¬ lt v u),
      IsShortestQualifyingPath G lt r (Walk.cons h.1 Walk.nil) := fun h ↦
    ⟨⟨h.1.ne, Walk.IsPath.cons Walk.IsPath.nil (by simp [h.1.ne]), by simpa using hs1.trans hsr,
      h.2, fun a ha hau hav ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        exact ha.elim (fun h ↦ (hau h).elim) (fun h ↦ (hav h).elim)⟩,
      fun q' hq' ↦ hq'.1 (Walk.eq_of_length_eq_zero (by simpa using hq'.2.2.1))⟩
  have hne_rw : rw₁ ≠ rw₂ := fun h ↦ hne (congrArg RootedWalk.target h)
  have hpack : IsEstPacking G lt r u {rw₁, rw₂} := by
    refine ⟨fun q hq ↦ ?_, fun a ha b hb hab w hwa hwb ↦ ?_⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hsh hv₁
      · obtain rfl := Finset.mem_singleton.mp hq'; exact hsh hv₂
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · simp only [rw₁, rw₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hwa hwb
        rcases hwa with hw1 | hw1
        · exact hw1
        · rcases hwb with hw2 | hw2
          · exact hw2
          · exact (hne (hw1.symm.trans hw2)).elim
      · simp only [rw₁, rw₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hwa hwb
        rcases hwa with hw1 | hw1
        · exact hw1
        · rcases hwb with hw2 | hw2
          · exact hw2
          · exact (hne (hw2.symm.trans hw1)).elim
      · exact (hab rfl).elim
  have h2 : 2 ≤ estBackconnectivity G lt r u :=
    Finset.card_pair hne_rw ▸ hpack.card_le_estBackconnectivity
  exact absurd (h2.trans (hest u)) (by omega)

/-! ### Recursive weak-reachability decomposition and geometric-sum bounds -/

/-- Under any prefix order `lt`, every weakly $r$-reachable vertex from `u` either lies in
`prefixReachSet G lt r u` or is weakly `(r - reachDist G lt u w)`-reachable from some first-exit
vertex `w ∈ prefixReachSet G lt r u`. -/
theorem prefixWeakReachSet_subset_biUnion {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop)
    [IsPrefixOrder lt] (r : ℕ) (u : V) :
    prefixWeakReachSet G lt r u ⊆
      prefixReachSet G lt r u ∪
        ⋃ w ∈ prefixReachSet G lt r u, prefixWeakReachSet G lt (r - reachDist G lt u w) w := by
  classical
  rintro v ⟨p, huv, hp, hplen, hnv, hint⟩
  obtain ⟨w, hw, ⟨hwu, hnwu⟩, hfirst⟩ :=
    exists_first_support p (fun z ↦ z ≠ u ∧ ¬ lt z u) (fun h ↦ h.1 rfl) ⟨huv.symm, hnv⟩
  set p₁ : G.Walk u w := p.takeUntil w hw
  set p₂ : G.Walk w v := p.dropUntil w hw
  have hlen_sum : p₁.length + p₂.length = p.length := length_takeUntil_add_dropUntil p hw
  have hp₁_qual : IsQualifyingPath G lt p₁.length p₁ :=
    ⟨hwu.symm, hp.takeUntil hw, le_rfl, hnwu,
      fun z hz hzu hzw ↦ Classical.byContradiction fun hnl ↦ hfirst z hz hzw ⟨hzu, hnl⟩⟩
  have hw_reach : w ∈ prefixReachSet G lt r u := ⟨p₁, hp₁_qual.mono_radius (by omega)⟩
  have hdw_le : reachDist G lt u w ≤ p₁.length := Nat.sInf_le ⟨p₁, hp₁_qual⟩
  by_cases hwv : w = v
  · exact Or.inl (hwv ▸ hw_reach)
  · refine Or.inr (Set.mem_biUnion hw_reach ?_)
    have hw_lt_v : lt w v := hint w hw hwu hwv
    have hu_not_p₂ : u ∉ p₂.support := by
      intro hup₂
      have hnodup := hp.support_nodup
      rw [← p.take_spec hw, Walk.support_append, List.nodup_append] at hnodup
      have htail_mem : ∀ {b : V} (r₀ : G.Walk w b), u ∈ r₀.support → u ∈ r₀.support.tail := by
        intro b r₀ hur
        cases r₀ with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hur
          exact (hwu hur.symm).elim
        | cons _ r' =>
          simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hur ⊢
          exact hur.resolve_left hwu.symm
      exact hnodup.2.2 u p₁.start_mem_support u (htail_mem p₂ hup₂) rfl
    exact ⟨p₂, hwv, hp.dropUntil hw, by omega, IsPrefixOrder.asym hw_lt_v,
      fun z hz _ hzv ↦ hint z (p.support_dropUntil_subset_support hw hz)
        (fun hzu ↦ hu_not_p₂ (hzu ▸ hz)) hzv⟩

/-- **Recursive decomposition of weak $r$-reachability**: under any linear order `l` on `V`,
`W_r(u) = R_r(u) ∪ ⋃ w ∈ R_r(u), W_{r - d_w}(w)`. -/
theorem prefixWeakReachSet_eq_biUnion {V : Type*} (l : LinearOrder V) (G : SimpleGraph V) (r : ℕ)
    (u : V) :
    prefixWeakReachSet G l.lt r u =
      prefixReachSet G l.lt r u ∪
        ⋃ w ∈ prefixReachSet G l.lt r u,
          prefixWeakReachSet G l.lt (r - reachDist G l.lt u w) w := by
  let _ : LinearOrder V := l
  refine Set.Subset.antisymm (prefixWeakReachSet_subset_biUnion G l.lt r u) ?_
  rintro v (hv | hv)
  · exact prefixReachSet_subset_prefixWeakReachSet G l.lt r u hv
  · obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨⟨p₁, huw, _, hp₁len, hnwu, hp₁int⟩, _, hdw_le⟩ := reachDist_spec hw
    obtain ⟨p₂, hwv, _, hp₂len, hnvw, hp₂int⟩ := hvw
    have huw_lt : u < w := lt_of_le_of_ne (not_lt.mp hnwu) huw
    have hwv_lt : w < v := lt_of_le_of_ne (not_lt.mp hnvw) hwv
    have huv_lt : u < v := huw_lt.trans hwv_lt
    refine mem_prefixWeakReachSet_of_walk huv_lt.ne (not_lt_of_gt huv_lt) (p₁.append p₂)
      (by rw [Walk.length_append]; omega) fun z hz hzu hzv ↦ ?_
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact if hzw : z = w then hzw ▸ hwv_lt else (hp₁int z hz1 hzu hzw).trans huv_lt
    · have hzp₂ := List.mem_of_mem_tail hz2
      exact if hzw : z = w then hzw ▸ hwv_lt else hp₂int z hzp₂ hzw hzv

/-- Exact natural-number geometric-sum formula `(k - 1) * ∑ j ∈ range (r + 1), k ^ j =
k ^ (r + 1) - 1`. -/
theorem mul_geom_sum_eq (k r : ℕ) :
    (k - 1) * ∑ j ∈ Finset.range (r + 1), k ^ j = k ^ (r + 1) - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.zero_pow (Nat.succ_pos r)]
  · induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ k ^ (r + 1) := Nat.one_le_pow _ _ hk
      have hsub : (k - 1) * k ^ (r + 1) = k * k ^ (r + 1) - k ^ (r + 1) := by
        rw [Nat.sub_mul, one_mul]
      have hle : k ^ (r + 1) ≤ k * k ^ (r + 1) := Nat.le_mul_of_pos_left _ hk
      rw [hsub, pow_succ' k (r + 1)]
      omega

/-- For any `k : ℕ`, `(k - 1)` divides `k ^ (r + 1) - 1`. -/
theorem sub_one_dvd_pow_sub_one (k r : ℕ) : k - 1 ∣ k ^ (r + 1) - 1 :=
  ⟨∑ j ∈ Finset.range (r + 1), k ^ j, (mul_geom_sum_eq k r).symm⟩

/-- For `2 ≤ k`, `∑ j ∈ range (r + 1), k ^ j = (k ^ (r + 1) - 1) / (k - 1)`. -/
theorem geom_sum_eq_div {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), k ^ j = (k ^ (r + 1) - 1) / (k - 1) := by
  rw [← mul_geom_sum_eq k r, Nat.mul_div_cancel_left _ (by omega)]

/-- For `2 ≤ k`, `∑ j ∈ Icc 1 r, k ^ j = (k ^ (r + 1) - 1) / (k - 1) - 1`. -/
theorem geom_sum_Icc_eq_div_sub_one {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, k ^ j = (k ^ (r + 1) - 1) / (k - 1) - 1 := by
  have hsplit : ∑ j ∈ Finset.range (r + 1), k ^ j = 1 + ∑ j ∈ Finset.Icc 1 r, k ^ j := by
    have hrng : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrng, Finset.sum_insert (by simp), pow_zero]
  rw [← geom_sum_eq_div hk r, hsplit, Nat.add_sub_cancel_left]

/-- Exact cast of `(k ^ (r + 1) - 1) / (k - 1)` to any linearly ordered field for `2 ≤ k`. -/
theorem cast_pow_sub_one_div_eq {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    (((k ^ (r + 1) - 1) / (k - 1) : ℕ) : F) = ((k : F) ^ (r + 1) - 1) / ((k : F) - 1) := by
  have hk1_ne : (k : F) - 1 ≠ 0 := by
    have : (1 : F) < (k : F) := by exact_mod_cast (show 1 < k by omega)
    exact sub_ne_zero.mpr (ne_of_gt this)
  rw [eq_div_iff hk1_ne, mul_comm]
  have hnat : (k - 1) * ((k ^ (r + 1) - 1) / (k - 1)) = k ^ (r + 1) - 1 := by
    rw [← geom_sum_eq_div hk r, mul_geom_sum_eq]
  have hcast : (((k - 1) * ((k ^ (r + 1) - 1) / (k - 1)) : ℕ) : F) =
      ((k ^ (r + 1) - 1 : ℕ) : F) := congrArg Nat.cast hnat
  have hp1 : 1 ≤ k ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
  rwa [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hp1, Nat.cast_pow,
    Nat.cast_one] at hcast

private lemma geom_sum_mul_pow_le (k : ℕ) {t m : ℕ} (htm : t ≤ m) :
    (∑ j ∈ Finset.range (t + 1), k ^ j) * (k - 1) ^ (m - t) ≤
      ∑ j ∈ Finset.range (m + 1), k ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
  clear htm
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (∑ j ∈ Finset.range (t + d + 1), k ^ j) * (k - 1) ≤
        ∑ j ∈ Finset.range (t + d + 2), k ^ j := by
      calc (∑ j ∈ Finset.range (t + d + 1), k ^ j) * (k - 1)
          ≤ (∑ j ∈ Finset.range (t + d + 1), k ^ j) * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
        _ = ∑ j ∈ Finset.range (t + d + 1), k ^ (j + 1) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ (pow_succ k j).symm
        _ ≤ 1 + ∑ j ∈ Finset.range (t + d + 1), k ^ (j + 1) := Nat.le_add_left _ _
        _ = ∑ j ∈ Finset.range (t + d + 2), k ^ j := by
            rw [Finset.sum_range_succ' (fun j ↦ k ^ j) (t + d + 1), pow_zero, add_comm]
    calc (∑ j ∈ Finset.range (t + 1), k ^ j) * (k - 1) ^ (d + 1)
        = (∑ j ∈ Finset.range (t + 1), k ^ j) * (k - 1) ^ d * (k - 1) := by
          rw [pow_succ, ← mul_assoc]
      _ ≤ (∑ j ∈ Finset.range (t + d + 1), k ^ j) * (k - 1) := Nat.mul_le_mul_right _ ih
      _ ≤ ∑ j ∈ Finset.range (t + (d + 1) + 1), k ^ j := by
          simpa [Nat.add_assoc] using hstep

private lemma ncard_weakReach_le_sum_reach {V : Type*} [Finite V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] (s : ℕ) (u : V) :
    (prefixWeakReachSet G lt s u).ncard ≤
      ∑ v ∈ (Set.toFinite (prefixReachSet G lt s u)).toFinset,
        ((prefixWeakReachSet G lt (s - reachDist G lt u v) v).ncard + 1) := by
  classical
  set Rs := (Set.toFinite (prefixReachSet G lt s u)).toFinset
  let F (v : V) : Finset V :=
    insert v (Set.toFinite (prefixWeakReachSet G lt (s - reachDist G lt u v) v)).toFinset
  have hsub : (Set.toFinite (prefixWeakReachSet G lt s u)).toFinset ⊆ Rs.biUnion F := by
    intro w hw
    have hw' := prefixWeakReachSet_subset_biUnion G lt s u ((Set.Finite.mem_toFinset _).mp hw)
    rw [Finset.mem_biUnion]
    rcases hw' with hR | hU
    · exact ⟨w, (Set.Finite.mem_toFinset _).mpr hR, Finset.mem_insert_self _ _⟩
    · obtain ⟨v, hv, hvw⟩ := Set.mem_iUnion₂.mp hU
      exact ⟨v, (Set.Finite.mem_toFinset _).mpr hv,
        Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hvw)⟩
  calc (prefixWeakReachSet G lt s u).ncard
      = #(Set.toFinite (prefixWeakReachSet G lt s u)).toFinset := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    _ ≤ #(Rs.biUnion F) := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ Rs, #(F v) := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ Rs, ((prefixWeakReachSet G lt (s - reachDist G lt u v) v).ncard + 1) :=
        Finset.sum_le_sum fun v _ ↦ by
          refine (Finset.card_insert_le _ _).trans (le_of_eq ?_)
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- **Dvořák's weak $r$-reachability bound**: let `G` be a finite simple graph, `lt` a prefix order
on `V`, `r : ℕ`, and `2 ≤ k`. If
`∑ v ∈ R_r(x, G_lt), (k - 1) ^ (r - reachDist G lt x v) ≤ k * (k - 1) ^ (r - 1)` for every `x : V`,
then every `u : V` satisfies
`(prefixWeakReachSet G lt r u).ncard ≤ (k ^ (r + 1) - 1) / (k - 1) - 1`
(and in particular `≤ (k ^ (r + 1) - 1) / (k - 1)`). -/
theorem ncard_prefixWeakReachSet_le_of_sum_pow_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] (r : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hsum : ∀ x : V, ∑ v ∈ (Set.toFinite (prefixReachSet G lt r x)).toFinset,
      (k - 1) ^ (r - reachDist G lt x v) ≤ k * (k - 1) ^ (r - 1)) (u : V) :
    (prefixWeakReachSet G lt r u).ncard ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 := by
  classical
  have hsum_le : ∀ {s : ℕ}, 1 ≤ s → s ≤ r → ∀ x : V,
      ∑ v ∈ (Set.toFinite (prefixReachSet G lt s x)).toFinset,
        (k - 1) ^ (s - reachDist G lt x v) ≤ k * (k - 1) ^ (s - 1) := by
    intro s hs1 hsr x
    set Rs := (Set.toFinite (prefixReachSet G lt s x)).toFinset
    set Rr := (Set.toFinite (prefixReachSet G lt r x)).toFinset
    have hsub : Rs ⊆ Rr := fun v hv ↦ (Set.Finite.mem_toFinset _).mpr
      (prefixReachSet_mono_radius G lt hsr x ((Set.Finite.mem_toFinset _).mp hv))
    have hmul : (k - 1) ^ (r - s) * (∑ v ∈ Rs, (k - 1) ^ (s - reachDist G lt x v)) ≤
        (k - 1) ^ (r - s) * (k * (k - 1) ^ (s - 1)) := by
      calc (k - 1) ^ (r - s) * ∑ v ∈ Rs, (k - 1) ^ (s - reachDist G lt x v)
          = ∑ v ∈ Rs, (k - 1) ^ (r - reachDist G lt x v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hdv := (reachDist_spec ((Set.Finite.mem_toFinset _).mp hv)).2.2
            rw [← pow_add, show r - s + (s - reachDist G lt x v) = r - reachDist G lt x v by omega]
        _ ≤ ∑ v ∈ Rr, (k - 1) ^ (r - reachDist G lt x v) := Finset.sum_le_sum_of_subset hsub
        _ ≤ k * (k - 1) ^ (r - 1) := hsum x
        _ = (k - 1) ^ (r - s) * (k * (k - 1) ^ (s - 1)) := by
            rw [← mul_assoc, mul_comm ((k - 1) ^ (r - s)) k, mul_assoc, ← pow_add,
              show r - s + (s - 1) = r - 1 by omega]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  let g (s : ℕ) : ℕ := ∑ j ∈ Finset.range (s + 1), k ^ j
  have hmain : ∀ s ≤ r, ∀ x : V, (prefixWeakReachSet G lt s x).ncard + 1 ≤ g s := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hsr x
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp [g]
      · set Rs := (Set.toFinite (prefixReachSet G lt s x)).toFinset
        have hstep1 : (prefixWeakReachSet G lt s x).ncard ≤
            ∑ v ∈ Rs, g (s - reachDist G lt x v) :=
          (ncard_weakReach_le_sum_reach G lt s x).trans (Finset.sum_le_sum fun v hv ↦ by
            obtain ⟨_, hd1, hds⟩ := reachDist_spec ((Set.Finite.mem_toFinset _).mp hv)
            exact ih (s - reachDist G lt x v) (by omega) (by omega) v)
        have hmul : (∑ v ∈ Rs, g (s - reachDist G lt x v)) * (k - 1) ^ (s - 1) ≤
            (k * g (s - 1)) * (k - 1) ^ (s - 1) := by
          calc (∑ v ∈ Rs, g (s - reachDist G lt x v)) * (k - 1) ^ (s - 1)
              = ∑ v ∈ Rs, g (s - reachDist G lt x v) * (k - 1) ^ (s - 1) := Finset.sum_mul _ _ _
            _ ≤ ∑ v ∈ Rs, g (s - 1) * (k - 1) ^ (s - reachDist G lt x v) :=
                Finset.sum_le_sum fun v hv ↦ by
                  obtain ⟨_, hd1, hds⟩ := reachDist_spec ((Set.Finite.mem_toFinset _).mp hv)
                  have hexp : s - 1 = (s - 1 - (s - reachDist G lt x v)) +
                      (s - reachDist G lt x v) := by omega
                  calc g (s - reachDist G lt x v) * (k - 1) ^ (s - 1)
                      = g (s - reachDist G lt x v) *
                          (k - 1) ^ (s - 1 - (s - reachDist G lt x v)) *
                          (k - 1) ^ (s - reachDist G lt x v) := by
                        conv_lhs => rw [hexp]
                        rw [pow_add, mul_assoc]
                    _ ≤ g (s - 1) * (k - 1) ^ (s - reachDist G lt x v) :=
                        Nat.mul_le_mul_right _ (geom_sum_mul_pow_le k (by omega))
            _ = g (s - 1) * ∑ v ∈ Rs, (k - 1) ^ (s - reachDist G lt x v) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ g (s - 1) * (k * (k - 1) ^ (s - 1)) :=
                Nat.mul_le_mul_left _ (hsum_le hs_pos hsr x)
            _ = (k * g (s - 1)) * (k - 1) ^ (s - 1) := by rw [← mul_assoc, mul_comm (g (s - 1)) k]
        have hstep2 : ∑ v ∈ Rs, g (s - reachDist G lt x v) ≤ k * g (s - 1) :=
          Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
        have hg_rec : k * g (s - 1) + 1 = g s := by
          have hs_eq : s = s - 1 + 1 := by omega
          conv_rhs => rw [hs_eq]
          simp only [g]
          rw [Finset.sum_range_succ' (fun j ↦ k ^ j) (s - 1 + 1), pow_zero, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' k j).symm
        exact (Nat.add_le_add_right (hstep1.trans hstep2) 1).trans (le_of_eq hg_rec)
  have hru := hmain r le_rfl u
  rw [← geom_sum_eq_div hk r]
  change (prefixWeakReachSet G lt r u).ncard ≤ g r - 1
  omega

/-! ### Prefix-order and graph-level Dvořák corollaries -/

/-- If `1 ≤ r`, `2 ≤ k`, and `estBackconnectivity G lt r u ≤ k` for every `u : V`, then
`prefixCol G lt r ≤ k * (k - 1) ^ (r - 1)`. -/
theorem prefixCol_le_of_estBackconnectivity_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hest : ∀ u : V, estBackconnectivity G lt r u ≤ k) :
    prefixCol G lt r ≤ k * (k - 1) ^ (r - 1) :=
  prefixCol_le_iff.mpr fun u ↦
    ncard_prefixReachSet_le_of_sum_pow_le hk (sum_pow_prefixReachSet_le G lt hr k hest u)

/-- Unified strong $r$-coloring bound valid for **all** `k : ℕ` (`0`, `1`, and `≥ 2`) and `1 ≤ r`:
if `estBackconnectivity G lt r u ≤ k` for every `u : V`, then
`prefixCol G lt r ≤ if k = 1 then 1 else k * (k - 1) ^ (r - 1)`. -/
theorem prefixCol_le_all_of_estBackconnectivity_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (hest : ∀ u : V, estBackconnectivity G lt r u ≤ k) :
    prefixCol G lt r ≤ if k = 1 then 1 else k * (k - 1) ^ (r - 1) := by
  rcases k with _ | _ | k'
  · refine prefixCol_le_iff.mpr fun u ↦ ?_
    simp [prefixReachSet_eq_empty_of_estBackconnectivity_le_zero G lt hr hest u]
  · refine prefixCol_le_iff.mpr fun u ↦ ?_
    simpa using (prefixReachSet_eq_one_and_ncard_le_one_of_estBackconnectivity_le_one G lt hr
      le_rfl hest u).2
  · simpa using prefixCol_le_of_estBackconnectivity_le G lt hr (by omega) hest

/-- If `1 ≤ r`, `2 ≤ k`, and `estBackconnectivity G lt r u ≤ k` for every `u : V`, then
`prefixWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1`. -/
theorem prefixWcol_le_of_estBackconnectivity_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hest : ∀ u : V, estBackconnectivity G lt r u ≤ k) :
    prefixWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 :=
  prefixWcol_le_iff.mpr fun u ↦
    ncard_prefixWeakReachSet_le_of_sum_pow_le G lt r hk
      (sum_pow_prefixReachSet_le G lt hr k hest) u

/-- Unified geometric-sum weak $r$-coloring bound valid for **all** `k : ℕ` (`0`, `1`, and `≥ 2`)
and `1 ≤ r`: if `estBackconnectivity G lt r u ≤ k` for every `u : V`, then
`prefixWcol G lt r ≤ ∑ j ∈ Finset.Icc 1 r, k ^ j` (`= 0` for `k = 0`, `r` for `k = 1`, and
`(k ^ (r + 1) - 1) / (k - 1) - 1` for `k ≥ 2`). -/
theorem prefixWcol_le_geom_of_estBackconnectivity_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (hest : ∀ u : V, estBackconnectivity G lt r u ≤ k) :
    prefixWcol G lt r ≤ ∑ j ∈ Finset.Icc 1 r, k ^ j := by
  rcases k with _ | _ | k'
  · refine prefixWcol_le_iff.mpr fun u ↦ ?_
    have hsum : ∑ j ∈ Finset.Icc 1 r, (0 : ℕ) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Nat.zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega)
    rw [hsum, Nat.le_zero]
    have hsub := prefixWeakReachSet_subset_biUnion G lt r u
    have hemp := prefixReachSet_eq_empty_of_estBackconnectivity_le_zero G lt hr hest u
    rw [hemp] at hsub
    have hw0 : prefixWeakReachSet G lt r u = ∅ := Set.Subset.antisymm (by simpa using hsub)
      (Set.empty_subset _)
    simp [hw0]
  · have hsum : ∑ j ∈ Finset.Icc 1 r, (0 + 1 : ℕ) ^ j = r := by
      simp only [Nat.zero_add, one_pow, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hsum]
    have hind : ∀ s ≤ r, ∀ u : V, (prefixWeakReachSet G lt s u).ncard ≤ s := by
      intro s
      induction s with
      | zero => intro _ u; simp
      | succ s ih =>
        intro hsr u
        have h1 := prefixReachSet_eq_one_and_ncard_le_one_of_estBackconnectivity_le_one G lt
          (Nat.succ_pos s) hsr hest u
        classical
        set Rs := (Set.toFinite (prefixReachSet G lt (s + 1) u)).toFinset
        have hcard : #Rs ≤ 1 := by
          have : #Rs = (prefixReachSet G lt (s + 1) u).ncard := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact this.trans_le h1.2
        calc (prefixWeakReachSet G lt (s + 1) u).ncard
            ≤ ∑ v ∈ Rs, ((prefixWeakReachSet G lt (s + 1 - reachDist G lt u v) v).ncard + 1) :=
              ncard_weakReach_le_sum_reach G lt (s + 1) u
          _ ≤ ∑ _v ∈ Rs, (s + 1) := Finset.sum_le_sum fun v hv ↦ by
              have hd := (reachDist_spec ((Set.Finite.mem_toFinset _).mp hv)).2.1
              have hle := ih (by omega) v
              exact Nat.add_le_add_right
                ((Set.ncard_le_ncard
                  (prefixWeakReachSet_mono_radius G lt (show s + 1 - reachDist G lt u v ≤
                    s by omega)
                    v) (Set.toFinite _)).trans hle) 1
          _ = #Rs * (s + 1) := by simp
          _ ≤ 1 * (s + 1) := Nat.mul_le_mul_right _ hcard
          _ = s + 1 := one_mul _
    exact prefixWcol_le_iff.mpr (hind r le_rfl)
  · rw [geom_sum_Icc_eq_div_sub_one (by omega) r]
    exact prefixWcol_le_of_estBackconnectivity_le G lt hr (by omega) hest

/-- **Dvořák's bound (`adm_r → col_r`)**: for any prefix order `lt`, `1 ≤ r`, and `2 ≤ k`, if
`prefixAdm G lt r ≤ k`, then `prefixCol G lt r ≤ k * (k - 1) ^ (r - 1)`. -/
theorem prefixCol_le_of_prefixAdm_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hadm : prefixAdm G lt r ≤ k) :
    prefixCol G lt r ≤ k * (k - 1) ^ (r - 1) :=
  prefixCol_le_of_estBackconnectivity_le G lt hr hk fun u ↦
    (estBackconnectivity_le_prefixBackconnectivity G lt r u).trans (prefixAdm_le_iff.mp hadm u)

/-- Unified `adm_r → col_r` bound valid for all `k : ℕ` and `1 ≤ r`. -/
theorem prefixCol_le_all_of_prefixAdm_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (hadm : prefixAdm G lt r ≤ k) :
    prefixCol G lt r ≤ if k = 1 then 1 else k * (k - 1) ^ (r - 1) :=
  prefixCol_le_all_of_estBackconnectivity_le G lt hr k fun u ↦
    (estBackconnectivity_le_prefixBackconnectivity G lt r u).trans (prefixAdm_le_iff.mp hadm u)

/-- **Dvořák's bound (`adm_r → wcol_r`)**: for any prefix order `lt`, `1 ≤ r`, and `2 ≤ k`, if
`prefixAdm G lt r ≤ k`, then `prefixWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1`. -/
theorem prefixWcol_le_of_prefixAdm_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hadm : prefixAdm G lt r ≤ k) :
    prefixWcol G lt r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 :=
  prefixWcol_le_of_estBackconnectivity_le G lt hr hk fun u ↦
    (estBackconnectivity_le_prefixBackconnectivity G lt r u).trans (prefixAdm_le_iff.mp hadm u)

/-- Unified `adm_r → wcol_r` geometric-sum bound valid for all `k : ℕ` and `1 ≤ r`. -/
theorem prefixWcol_le_geom_of_prefixAdm_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : V → V → Prop) [IsPrefixOrder lt] {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (hadm : prefixAdm G lt r ≤ k) :
    prefixWcol G lt r ≤ ∑ j ∈ Finset.Icc 1 r, k ^ j :=
  prefixWcol_le_geom_of_estBackconnectivity_le G lt hr k fun u ↦
    (estBackconnectivity_le_prefixBackconnectivity G lt r u).trans (prefixAdm_le_iff.mp hadm u)

/-- Graph-level Dvořák bound: if `1 ≤ r`, `2 ≤ k`, and `G.admissibility r ≤ k`, then
`G.strongColoringNumber r ≤ k * (k - 1) ^ (r - 1)`. -/
theorem strongColoringNumber_le_of_admissibility_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hadm : G.admissibility r ≤ k) :
    G.strongColoringNumber r ≤ k * (k - 1) ^ (r - 1) := by
  obtain ⟨l, hl⟩ := admissibility_le_iff_exists_linearOrder.mp hadm
  exact strongColoringNumber_le_iff_exists_linearOrder.mpr
    ⟨l, prefixCol_le_of_prefixAdm_le G l.lt hr hk hl⟩

/-- Graph-level Dvořák bound: if `1 ≤ r`, `2 ≤ k`, and `G.admissibility r ≤ k`, then
`G.weakColoringNumber r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1`. -/
theorem weakColoringNumber_le_of_admissibility_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hadm : G.admissibility r ≤ k) :
    G.weakColoringNumber r ≤ (k ^ (r + 1) - 1) / (k - 1) - 1 := by
  obtain ⟨l, hl⟩ := admissibility_le_iff_exists_linearOrder.mp hadm
  exact weakColoringNumber_le_iff_exists_linearOrder.mpr
    ⟨l, prefixWcol_le_of_prefixAdm_le G l.lt hr hk hl⟩

private example :
    (⊤ : SimpleGraph (Fin 4)).strongColoringNumber 2 ≤ 3 * (3 - 1) ^ (2 - 1) ∧
      (⊤ : SimpleGraph (Fin 4)).weakColoringNumber 2 ≤ (3 ^ (2 + 1) - 1) / (3 - 1) - 1 :=
  ⟨strongColoringNumber_le_of_admissibility_le _ (by omega) (by omega)
      (by simp [admissibility_top]),
    weakColoringNumber_le_of_admissibility_le _ (by omega) (by omega)
      (by simp [admissibility_top])⟩

end PaperLib.SimpleGraph
