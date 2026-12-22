module

public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.Supercomponent

/-!
# Tightened Off-Walk Powerful Intervals and Supercomponent Distance Bounds

This module refines the parameter thresholds in the off-walk interval projection and
supercomponent amalgamation framework for the two-path coarse Menger theorem from `c ≥ 7` and
`ℓ ≥ 2 * c + 5` down to `c ≥ 6` and `ℓ ≥ 2 * c + 3`, under standard Lean axioms:

1. **Tightened off-walk `(16 * ℓ)`-powerful interval family**:
   `SimpleGraph.offWalkBall_isPowerfulIntervalSet_tight`, establishing that whenever `6 ≤ c`,
   `2 * c + 3 ≤ ℓ`, `16 * ℓ ≤ R.length + 2`, and no single closed ball of radius `8 * ℓ + c + 2`
   separates `S` from `T`, the interval family indexed by connected components outside the
   `c`-neighborhood of a shortest `S`–`T` walk `R` is `(16 * ℓ)`-powerful in `(0, R.length + 2)`.
2. **Tightened supercomponent distance bounds**:
   `SimpleGraph.superComp_dist_ge_tight` and `SimpleGraph.superComp_to_walk_dist_ge_tight`,
   proving pairwise supercomponent walk length bounds (`5`, `15`, and `7`/`23`) and distance `≥ 3`
   from a supercomponent to short bridge walks into `R` for `6 ≤ c` and `2 * c + 3 ≤ ℓ`.

## Main declarations

* `SimpleGraph.offWalkBall_isPowerfulIntervalSet_tight`: `(16 * ℓ)`-powerful off-walk component
  interval family for `6 ≤ c` and `2 * c + 3 ≤ ℓ`.
* `SimpleGraph.superComp_dist_ge_tight`: pairwise supercomponent walk length bounds (`5`, `15`,
  and `7`/`23`) for `6 ≤ c` and `2 * c + 3 ≤ ℓ`.
* `SimpleGraph.superComp_to_walk_dist_ge_tight`: distance `≥ 3` from vertices of `F₁` to any walk
  of length `≤ c + 1` from `F₂ ≠ F₁` to `V(R)` for `6 ≤ c` and `2 * c + 3 ≤ ℓ`.

## References

* Júlia Baligács, Václav Blažej, Jadwiga Czyżewska, Michał Pilipczuk, Evangelos Protopapas, *A
  coarse block-cut tree theorem*, arXiv:2607.07111 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Tightened Off-Walk Powerful Interval Family (`c ≥ 6`, `ℓ ≥ 2 * c + 3`) -/

section TightWalkDistProjection

variable {V : Type*} {G : SimpleGraph V} {S T : Set V}

private lemma dist_m_vertex_ge_of_not_mem_ball {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {m : ℤ} {c ℓ : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ (R.length : ℤ) + 1) {w : V}
    (hwB : w ∉ G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2)) {k : ℕ} (hk : k ≤ R.length)
    (hdk : G.dist w (R.getVert k) = G.walkDist R w) :
    8 * ℓ + c + 3 ≤ Int.natAbs ((k : ℤ) + 1 - m) + G.walkDist R w := by
  rw [mem_metricBall_iff, ← (hconn (G.walkVertex R m) w).coe_dist_eq_edist] at hwB
  have hfar : 8 * ℓ + c + 3 ≤ G.dist (G.walkVertex R m) w := by
    have : ¬ G.dist (G.walkVertex R m) w ≤ 8 * ℓ + c + 2 := fun hle ↦ hwB (Nat.cast_le.mpr hle)
    omega
  have htri : G.dist (G.walkVertex R m) w ≤
      G.dist (G.walkVertex R m) (G.walkVertex R ((k : ℤ) + 1)) +
        G.dist (G.walkVertex R ((k : ℤ) + 1)) w := hconn.dist_triangle
  have hdist_r := dist_walkVertex_walkVertex R hRdist hu hv hm1 hm2
    (by omega : (1 : ℤ) ≤ (k : ℤ) + 1) (by omega : (k : ℤ) + 1 ≤ (R.length : ℤ) + 1)
  have hdist_w : G.dist (G.walkVertex R ((k : ℤ) + 1)) w = G.walkDist R w := by
    rw [dist_comm, walkVertex_eq_getVert, hdk]
  rw [hdist_r, hdist_w] at htri
  omega

private lemma offWalkBall_sep_two {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    {m : ℤ} {W₁ W₂ : Set V}
    (hW₁_dist : ∀ w ∈ W₁, G.walkDist R w ≤ c)
    (hW₂_dist : ∀ w ∈ W₂, G.walkDist R w ≤ c)
    (ha_W1 : ∀ w ∈ W₁, G.walkLeftCoord R S c w ≤ m - 8 * (ℓ : ℤ) - 3)
    (hb_W2 : ∀ w ∈ W₂, m + 8 * (ℓ : ℤ) + 3 ≤ G.walkRightCoord R T c w)
    (hh0 : 0 ≤ m - 8 * (ℓ : ℤ))
    (hhn : m + 8 * (ℓ : ℤ) ≤ (R.length : ℤ) + 2) :
    ∀ x ∈ W₁ ∪ S, ∀ y ∈ W₂ ∪ T, 2 ≤ G.dist x y := by
  classical
  intro x hx y hy
  have hfromS : ∃ s₀ ∈ S, ∃ q₁ : G.Walk s₀ x,
      (q₁.length : ℤ) ≤ if x ∈ W₁ then m - 8 * (ℓ : ℤ) - 4 + (c : ℤ) else 0 := by
    rcases hx with hxW | hxS
    · have hdw : G.walkDist R x ≤ c := hW₁_dist x hxW
      have hxSn : ¬ (x ∈ S ∧ c + 4 ≤ G.walkDist R x) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkLeftCoord_eq_succ_of_not R c hxSn
      have hsub : (R.take (G.walkMinIdx R x)).length = G.walkMinIdx R x := by
        rw [Walk.take_length]; exact Nat.min_eq_left (walkMinIdx_le R x)
      obtain ⟨q, hqlen⟩ :=
        (hconn (R.getVert (G.walkMinIdx R x)) x).exists_walk_length_eq_dist
      rw [dist_comm, dist_walkMinIdx] at hqlen
      refine ⟨u, hu, (R.take (G.walkMinIdx R x)).append q, ?_⟩
      simp only [hxW, ↓reduceIte, Walk.length_append, hsub, hqlen]
      have hax := ha_W1 x hxW
      omega
    · refine ⟨x, hxS, Walk.nil, ?_⟩
      by_cases hxW : x ∈ W₁
      · simp only [hxW, ↓reduceIte, Walk.length_nil, Nat.cast_zero]; omega
      · simp only [hxW, ↓reduceIte, Walk.length_nil, Nat.cast_zero, le_refl]
  have htoT : ∃ t₀ ∈ T, ∃ q₂ : G.Walk y t₀,
      (q₂.length : ℤ) ≤ if y ∈ W₂ then
        (c : ℤ) + ((R.length : ℤ) + 2) - m - 8 * (ℓ : ℤ) - 4 else 0 := by
    rcases hy with hyW | hyT
    · have hdw : G.walkDist R y ≤ c := hW₂_dist y hyW
      have hyTn : ¬ (y ∈ T ∧ c + 4 ≤ G.walkDist R y) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkRightCoord_eq_succ_of_not R c hyTn
      have hsub : (R.drop (G.walkMaxIdx R y)).length = R.length - G.walkMaxIdx R y :=
        Walk.drop_length _ _
      obtain ⟨q, hqlen⟩ :=
        (hconn y (R.getVert (G.walkMaxIdx R y))).exists_walk_length_eq_dist
      rw [dist_walkMaxIdx] at hqlen
      refine ⟨v, hv, q.append (R.drop (G.walkMaxIdx R y)), ?_⟩
      simp only [hyW, ↓reduceIte, Walk.length_append, hsub, hqlen]
      have hby := hb_W2 y hyW
      have hbl := walkMaxIdx_le R y
      omega
    · refine ⟨y, hyT, Walk.nil, ?_⟩
      by_cases hyW : y ∈ W₂
      · simp only [hyW, ↓reduceIte, Walk.length_nil, Nat.cast_zero]; omega
      · simp only [hyW, ↓reduceIte, Walk.length_nil, Nat.cast_zero, le_refl]
  obtain ⟨s₀, hs₀, q₁, hq₁⟩ := hfromS
  obtain ⟨t₀, ht₀, q₂, hq₂⟩ := htoT
  obtain ⟨qmid, hqmid⟩ := (hconn x y).exists_walk_length_eq_dist
  have htot := hRdist s₀ hs₀ t₀ ht₀ (q₁.append (qmid.append q₂))
  simp only [Walk.length_append, hqmid] at htot
  by_cases hxW : x ∈ W₁ <;> by_cases hyW : y ∈ W₂
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega

private lemma offWalkBall_leftInterval_le {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) (hST : Disjoint S T) {c ℓ : ℕ} (hℓ : 2 * c + 3 ≤ ℓ)
    {m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ (R.length : ℤ) + 1) (hh0 : 0 ≤ m - 8 * (ℓ : ℤ))
    {C : (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {c₁ wStart : V} (hc₁_out : c₁ ∉ {x : V | G.walkDist R x ≤ c})
    (hc₁_comp : (⟨c₁, hc₁_out⟩ : ↥({x : V | G.walkDist R x ≤ c}ᶜ)) ∈ C.supp)
    (hadj : G.Adj c₁ wStart)
    (hwStart : wStart ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ G.walkLeftCoord R S c w ≤ m} ∪ S)
    (hw_notB : wStart ∉ G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2))
    (hw_n2 : wStart ∉ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ m ≤ G.walkRightCoord R T c w} ∪ T)
    (ha_W1 : ∀ w ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ G.walkLeftCoord R S c w ≤ m},
      G.walkLeftCoord R S c w ≤ m - 8 * (ℓ : ℤ) - 3) :
    G.walkIntervalMin R S c (Subtype.val '' C.supp) ≤ m - 8 * (ℓ : ℤ) := by
  let Wset : Set V := {x : V | G.walkDist R x ≤ c}
  let B := G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2)
  let Cverts : Set V := Subtype.val '' C.supp
  by_cases hwW : wStart ∈ Wset
  · have hwW₁ : wStart ∈ {w : V | w ∈ Wset \ B ∧ G.walkLeftCoord R S c w ≤ m} := by
      refine ⟨⟨hwW, hw_notB⟩, ?_⟩
      by_contra hgt; push Not at hgt
      have hle := (walkLeftCoord_bounds R c hST wStart).2.1
      exact hw_n2 (Or.inl ⟨⟨hwW, hw_notB⟩, by omega⟩)
    obtain ⟨hdwStart, hdc₁⟩ := offWalkSurface_adj R hconn hwW hc₁_out hadj.symm
    have hwSn : ¬ (wStart ∈ S ∧ c + 4 ≤ G.walkDist R wStart) := fun ⟨_, hd⟩ ↦ by omega
    have hc₁S : ¬ (c₁ ∈ S ∧ c + 4 ≤ G.walkDist R c₁) := fun ⟨_, hd⟩ ↦ by omega
    have haIdx_le_c1 : G.walkMinIdx R c₁ ≤ G.walkMinIdx R wStart := by
      apply walkMinIdx_le_of_eq R (walkMinIdx_le R wStart)
      have htri : G.dist c₁ (R.getVert (G.walkMinIdx R wStart)) ≤
          G.dist c₁ wStart + G.dist wStart (R.getVert (G.walkMinIdx R wStart)) :=
        hconn.dist_triangle
      have hadj_c1w : G.dist c₁ wStart = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [hadj_c1w, dist_walkMinIdx, hdwStart] at htri
      have hge := walkDist_le_dist R c₁ (walkMinIdx_le R wStart)
      omega
    have hcoord_w := walkLeftCoord_eq_succ_of_not R c hwSn
    have hcoord_c1 := walkLeftCoord_eq_succ_of_not R c hc₁S
    have hc1_mem : c₁ ∈ Cverts := ⟨⟨c₁, hc₁_out⟩, hc₁_comp, rfl⟩
    exact le_trans (walkIntervalMin_le_of_mem R c hST hc1_mem)
      (le_trans (by omega) (le_trans (ha_W1 wStart hwW₁) (by omega)))
  · have hwS : wStart ∈ S := hwStart.elim (fun hwW₁ ↦ False.elim (hwW hwW₁.1.1)) id
    have hw_mem_C : wStart ∈ Cverts := by
      have hadj_C : (G.induce Wsetᶜ).Adj ⟨c₁, hc₁_out⟩ ⟨wStart, hwW⟩ := hadj
      exact ⟨⟨wStart, hwW⟩, ConnectedComponent.mem_supp_of_adj_mem_supp C hc₁_comp hadj_C, rfl⟩
    have hcoord_w : G.walkLeftCoord R S c wStart ≤ m - 8 * (ℓ : ℤ) := by
      by_cases hdc : c + 4 ≤ G.walkDist R wStart
      · have : G.walkLeftCoord R S c wStart = 0 := by
          rw [walkLeftCoord_def]; exact ite_eq_left ⟨hwS, hdc⟩
        omega
      · push Not at hdc
        have hwSn : ¬ (wStart ∈ S ∧ c + 4 ≤ G.walkDist R wStart) := fun ⟨_, hd⟩ ↦ by omega
        have hcoord := walkLeftCoord_eq_succ_of_not R c hwSn
        have ha_le_dr : G.walkMinIdx R wStart ≤ G.walkDist R wStart := by
          obtain ⟨q, hq⟩ :=
            (hconn wStart (R.getVert (G.walkMinIdx R wStart))).exists_walk_length_eq_dist
          rw [dist_walkMinIdx] at hq
          have htot := hRdist wStart hwS v hv (q.append (R.drop (G.walkMinIdx R wStart)))
          simp only [Walk.length_append, Walk.drop_length, hq] at htot
          have ha_le := walkMinIdx_le R wStart
          omega
        have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm1 hm2
          hw_notB (walkMinIdx_le R wStart) (dist_walkMinIdx R wStart)
        omega
    exact le_trans (walkIntervalMin_le_of_mem R c hST hw_mem_C) hcoord_w

private lemma offWalkBall_rightInterval_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) (hST : Disjoint S T) {c ℓ : ℕ} (hℓ : 2 * c + 3 ≤ ℓ)
    {m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ (R.length : ℤ) + 1)
    (hhn : m + 8 * (ℓ : ℤ) ≤ (R.length : ℤ) + 2)
    {C : (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {a₁ wEnd : V} (ha₁_out : a₁ ∉ {x : V | G.walkDist R x ≤ c})
    (ha₁_comp : (⟨a₁, ha₁_out⟩ : ↥({x : V | G.walkDist R x ≤ c}ᶜ)) ∈ C.supp)
    (hadj : G.Adj a₁ wEnd)
    (hwEnd : wEnd ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ m ≤ G.walkRightCoord R T c w} ∪ T)
    (hw_notB : wEnd ∉ G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2))
    (hw_n1 : wEnd ∉ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ G.walkLeftCoord R S c w ≤ m} ∪ S)
    (hb_W2 : ∀ w ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ m ≤ G.walkRightCoord R T c w},
      m + 8 * (ℓ : ℤ) + 3 ≤ G.walkRightCoord R T c w) :
    m + 8 * (ℓ : ℤ) ≤ G.walkIntervalMax R T c (Subtype.val '' C.supp) := by
  let Wset : Set V := {x : V | G.walkDist R x ≤ c}
  let B := G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2)
  let Cverts : Set V := Subtype.val '' C.supp
  by_cases hwW : wEnd ∈ Wset
  · have hwW₂ : wEnd ∈ {w : V | w ∈ Wset \ B ∧ m ≤ G.walkRightCoord R T c w} := by
      refine ⟨⟨hwW, hw_notB⟩, ?_⟩
      by_contra hlt; push Not at hlt
      have hle := (walkLeftCoord_bounds R c hST wEnd).2.1
      exact hw_n1 (Or.inl ⟨⟨hwW, hw_notB⟩, by omega⟩)
    obtain ⟨hdwEnd, hda₁⟩ := offWalkSurface_adj R hconn hwW ha₁_out hadj.symm
    have hwTn : ¬ (wEnd ∈ T ∧ c + 4 ≤ G.walkDist R wEnd) := fun ⟨_, hd⟩ ↦ by omega
    have ha₁T : ¬ (a₁ ∈ T ∧ c + 4 ≤ G.walkDist R a₁) := fun ⟨_, hd⟩ ↦ by omega
    have hbIdx_ge_a1 : G.walkMaxIdx R wEnd ≤ G.walkMaxIdx R a₁ := by
      apply le_walkMaxIdx_of_eq R (walkMaxIdx_le R wEnd)
      have htri : G.dist a₁ (R.getVert (G.walkMaxIdx R wEnd)) ≤
          G.dist a₁ wEnd + G.dist wEnd (R.getVert (G.walkMaxIdx R wEnd)) :=
        hconn.dist_triangle
      have hadj_a1w : G.dist a₁ wEnd = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [hadj_a1w, dist_walkMaxIdx, hdwEnd] at htri
      have hge := walkDist_le_dist R a₁ (walkMaxIdx_le R wEnd)
      omega
    have hcoord_w := walkRightCoord_eq_succ_of_not R c hwTn
    have hcoord_a1 := walkRightCoord_eq_succ_of_not R c ha₁T
    have hbw := hb_W2 wEnd hwW₂
    have ha1_mem : a₁ ∈ Cverts := ⟨⟨a₁, ha₁_out⟩, ha₁_comp, rfl⟩
    have hstep : G.walkRightCoord R T c wEnd ≤ G.walkRightCoord R T c a₁ := by omega
    exact le_trans (by omega : m + 8 * (ℓ : ℤ) ≤ G.walkRightCoord R T c wEnd)
      (le_trans hstep (le_walkIntervalMax_of_mem R c hST ha1_mem))
  · have hwT : wEnd ∈ T := hwEnd.elim (fun hwW₂ ↦ False.elim (hwW hwW₂.1.1)) id
    have hw_mem_C : wEnd ∈ Cverts := by
      have hadj_C : (G.induce Wsetᶜ).Adj ⟨a₁, ha₁_out⟩ ⟨wEnd, hwW⟩ := hadj
      exact ⟨⟨wEnd, hwW⟩, ConnectedComponent.mem_supp_of_adj_mem_supp C ha₁_comp hadj_C, rfl⟩
    have hcoord_w : m + 8 * (ℓ : ℤ) ≤ G.walkRightCoord R T c wEnd := by
      by_cases hdc : c + 4 ≤ G.walkDist R wEnd
      · have : G.walkRightCoord R T c wEnd = (R.length : ℤ) + 2 := by
          rw [walkRightCoord_def]; exact ite_eq_left ⟨hwT, hdc⟩
        omega
      · push Not at hdc
        have hwTn : ¬ (wEnd ∈ T ∧ c + 4 ≤ G.walkDist R wEnd) := fun ⟨_, hd⟩ ↦ by omega
        have hcoord := walkRightCoord_eq_succ_of_not R c hwTn
        have hsub_le_dr : R.length - G.walkMaxIdx R wEnd ≤ G.walkDist R wEnd := by
          obtain ⟨q, hq⟩ :=
            (hconn wEnd (R.getVert (G.walkMaxIdx R wEnd))).exists_walk_length_eq_dist
          rw [dist_walkMaxIdx] at hq
          have htot := hRdist u hu wEnd hwT ((R.take (G.walkMaxIdx R wEnd)).append q.reverse)
          have htk : (R.take (G.walkMaxIdx R wEnd)).length = G.walkMaxIdx R wEnd := by
            rw [Walk.take_length]; exact Nat.min_eq_left (walkMaxIdx_le R wEnd)
          simp only [Walk.length_append, Walk.length_reverse, htk, hq] at htot
          have hb_le := walkMaxIdx_le R wEnd
          omega
        have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm1 hm2
          hw_notB (walkMaxIdx_le R wEnd) (dist_walkMaxIdx R wEnd)
        omega
    exact le_trans hcoord_w (le_walkIntervalMax_of_mem R c hST hw_mem_C)

/-- In a connected graph `G` with shortest `S`–`T` walk `R` (`16 * ℓ ≤ R.length + 2`), if `6 ≤ c`,
`2 * c + 3 ≤ ℓ`, and no single closed ball of radius `8 * ℓ + c + 2` separates `S` from `T`, then
the interval family `{(a(C), b(C))}` indexed by connected components `C` of
`G - {x | G.walkDist R x ≤ c}` is `(16 * ℓ)`-powerful in `(0, R.length + 2)`. -/
theorem offWalkBall_isPowerfulIntervalSet_tight {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    (hL : 16 * ℓ ≤ R.length + 2)
    (hnoSep : ∀ x : V, ¬ G.IsCoarseSeparator S T (8 * ℓ + c + 2) {x}) :
    let Wset : Set V := {x : V | G.walkDist R x ≤ c}
    let ℋ₀ := (fun C : (G.induce Wsetᶜ).ConnectedComponent ↦
      (G.walkIntervalMin R S c (Subtype.val '' C.supp),
        G.walkIntervalMax R T c (Subtype.val '' C.supp))) '' Set.univ
    ℋ₀.IsPowerfulIntervalSet (16 * (ℓ : ℤ)) ((R.length : ℤ) + 2) := by
  have hST : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ by
    have h0 := hRdist x hxS x hxT Walk.nil
    simp only [Walk.length_nil] at h0; omega
  intro Wset ℋ₀
  refine ⟨by omega, by omega, ?_, fun h hh0 hhn ↦ ?_⟩
  · rintro _ ⟨C, _, rfl⟩
    exact walkIntervalMin_le_walkIntervalMax R c hST (C.nonempty_supp.image Subtype.val)
  · classical
    let m : ℤ := h + 8 * (ℓ : ℤ)
    have hm_idx1 : 1 ≤ m := by omega
    have hm_idx2 : m ≤ (R.length : ℤ) + 1 := by omega
    let rm := G.walkVertex R m
    let B := G.metricBall rm (8 * ℓ + c + 2)
    let W₁ := {w : V | w ∈ Wset \ B ∧ G.walkLeftCoord R S c w ≤ m}
    let W₂ := {w : V | w ∈ Wset \ B ∧ m ≤ G.walkRightCoord R T c w}
    have ha_W1 : ∀ w ∈ W₁, G.walkLeftCoord R S c w ≤ m - 8 * (ℓ : ℤ) - 3 := by
      intro w ⟨⟨hwW, hwB⟩, hw_le⟩
      have hdw : G.walkDist R w ≤ c := hwW
      have hwS : ¬ (w ∈ S ∧ c + 4 ≤ G.walkDist R w) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkLeftCoord_eq_succ_of_not R c hwS
      have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm_idx1 hm_idx2
        hwB (walkMinIdx_le R w) (dist_walkMinIdx R w)
      omega
    have hb_W2 : ∀ w ∈ W₂, m + 8 * (ℓ : ℤ) + 3 ≤ G.walkRightCoord R T c w := by
      intro w ⟨⟨hwW, hwB⟩, hw_ge⟩
      have hdw : G.walkDist R w ≤ c := hwW
      have hwT : ¬ (w ∈ T ∧ c + 4 ≤ G.walkDist R w) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkRightCoord_eq_succ_of_not R c hwT
      have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm_idx1 hm_idx2
        hwB (walkMaxIdx_le R w) (dist_walkMaxIdx R w)
      omega
    have hsep12 : ∀ x ∈ W₁ ∪ S, ∀ y ∈ W₂ ∪ T, 2 ≤ G.dist x y :=
      offWalkBall_sep_two R hconn hRdist hu hv hc hℓ
        (fun _ hw ↦ hw.1.1) (fun _ hw ↦ hw.1.1) ha_W1 hb_W2 (by omega) (by omega)
    have hdisj12 : Disjoint (W₁ ∪ S) (W₂ ∪ T) := Set.disjoint_left.mpr fun x hx hy ↦ by
      have h2 := hsep12 x hx x hy; simp at h2
    have hnx := hnoSep rm
    rw [isCoarseSeparator_iff] at hnx
    push Not at hnx
    obtain ⟨s₁, hs₁, t₁, ht₁, P, _, hPfar⟩ := hnx
    have hP_avoidB : ∀ z ∈ P.support, z ∉ B := fun z hzP hzB ↦
      (hPfar rm rfl z hzP).not_ge hzB
    obtain ⟨a₁, b₁, q₁, hadj₁, q₁', hde₁, _, hb₁, hq₁⟩ :=
      exists_first_crossing (fun z ↦ z ∉ W₂ ∪ T) P
        (fun hbad ↦ Set.disjoint_left.mp hdisj12 (Or.inr hs₁) hbad)
        (not_not.mpr (Or.inr ht₁))
    have hb₁_mem : b₁ ∈ W₂ ∪ T := not_not.mp hb₁
    have hq₁_sub : q₁.support ⊆ P.support :=
      (Walk.isSubwalk_of_append_left hde₁).support_subset
    have ha₁_not1 : a₁ ∉ W₁ ∪ S := fun ha₁ ↦ by
      have h2 := hsep12 a₁ ha₁ b₁ hb₁_mem
      rw [dist_eq_one_iff_adj.mpr hadj₁] at h2; omega
    obtain ⟨c₁, d₁, r₁, hadj₂, r₁', hde₂, _, hd₁, hr₁⟩ :=
      exists_first_crossing (fun z ↦ z ∉ W₁ ∪ S) q₁.reverse ha₁_not1
        (not_not.mpr (Or.inr hs₁))
    have hwStart : d₁ ∈ W₁ ∪ S := not_not.mp hd₁
    have hwStart_P : d₁ ∈ P.support := by
      have h1 : d₁ ∈ q₁.reverse.support := (Walk.isSubwalk_of_append_right hde₂).support_subset
        (Walk.support_cons hadj₂ r₁' ▸ List.mem_cons_of_mem _ r₁'.start_mem_support)
      rw [Walk.support_reverse, List.mem_reverse] at h1
      exact hq₁_sub h1
    have hwEnd_P : b₁ ∈ P.support := (Walk.isSubwalk_of_append_right hde₁).support_subset
      (Walk.support_cons hadj₁ q₁' ▸ List.mem_cons_of_mem _ q₁'.start_mem_support)
    let mid : G.Walk c₁ a₁ := r₁.reverse
    have hmid_sup : mid.support ⊆ q₁.support := fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hz' : z ∈ q₁.reverse.support := (Walk.isSubwalk_of_append_left hde₂).support_subset hz
      rwa [Walk.support_reverse, List.mem_reverse] at hz'
    have hmid_out : ∀ z ∈ mid.support, z ∉ Wset := fun z hz hzW ↦ by
      have hzq : z ∈ q₁.support := hmid_sup hz
      have hznB : z ∉ B := hP_avoidB z (hq₁_sub hzq)
      have hzn1 : z ∉ W₁ ∪ S := by
        rw [Walk.support_reverse, List.mem_reverse] at hz; exact hr₁ z hz
      have hzn2 : z ∉ W₂ ∪ T := hq₁ z hzq
      have hca := walkLeftCoord_bounds R c hST z
      by_cases hzm : G.walkLeftCoord R S c z ≤ m
      · exact hzn1 (Or.inl ⟨⟨hzW, hznB⟩, hzm⟩)
      · exact hzn2 (Or.inl ⟨⟨hzW, hznB⟩, by omega⟩)
    let C : (G.induce Wsetᶜ).ConnectedComponent :=
      (G.induce Wsetᶜ).connectedComponentMk ⟨c₁, hmid_out c₁ mid.start_mem_support⟩
    have hc₁_comp : (⟨c₁, hmid_out c₁ mid.start_mem_support⟩ : ↥(Wsetᶜ)) ∈ C.supp := rfl
    have ha₁_comp : (⟨a₁, hmid_out a₁ mid.end_mem_support⟩ : ↥(Wsetᶜ)) ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (Walk.reachable (mid.induce Wsetᶜ hmid_out)).symm
    have ha_C := offWalkBall_leftInterval_le R hconn hRdist hu hv hST hℓ hm_idx1 hm_idx2
      (by omega) (hmid_out c₁ mid.start_mem_support) hc₁_comp hadj₂ hwStart (hP_avoidB d₁ hwStart_P)
      (fun h2 ↦ Set.disjoint_left.mp hdisj12 hwStart h2) ha_W1
    have hb_C := offWalkBall_rightInterval_ge R hconn hRdist hu hv hST hℓ hm_idx1 hm_idx2
      (by omega) (hmid_out a₁ mid.end_mem_support) ha₁_comp hadj₁ hb₁_mem (hP_avoidB b₁ hwEnd_P)
      (fun h1 ↦ Set.disjoint_left.mp hdisj12 h1 hb₁_mem) hb_W2
    refine ⟨(G.walkIntervalMin R S c (Subtype.val '' C.supp),
      G.walkIntervalMax R T c (Subtype.val '' C.supp)), ⟨C, Set.mem_univ _, rfl⟩, ?_⟩
    rw [Set.intervalCaptures_mk]
    exact ⟨by omega, by omega, by omega⟩

end TightWalkDistProjection

/-! ### 2. Tightened Supercomponent Distance Bounds (`c ≥ 6`, `ℓ ≥ 2 * c + 3`) -/

section TightSupercomponent

open PaperLib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S T : Set V}

/-- Any walk `Q` joining vertices `f₁ ∈ V(F₁)` and `f₂ ∈ V(F₂)` of distinct supercomponents
satisfies `5 ≤ Q.length` (`15 ≤ Q.length` if both endpoints belong to walk joints, and
`7 ≤ Q.length` or `23 ≤ Q.length` if `f₁` belongs to a walk joint `X₁` and `f₂ ∉ walkJointSet`),
under the tightened thresholds `6 ≤ c` and `2 * c + 3 ≤ ℓ`. -/
theorem superComp_dist_ge_tight {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ t : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    (hST : Disjoint S T) (aD bD : Fin t → ℤ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_eq : ∀ i, G.walkIntervalMin R S c (Subtype.val '' (D i).supp) = aD i ∧
      G.walkIntervalMax R T c (Subtype.val '' (D i).supp) = bD i)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) → 4 * (ℓ : ℤ) ≤ aD j - bD i)
    {F₁ F₂ : (G.induce (walkJointSet G R c t D 2 3 3 8 ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (Q : G.Walk f₁ f₂) :
    5 ≤ Q.length ∧
      (f₁ ∈ walkJointSet G R c t D 2 3 3 8 →
        f₂ ∈ walkJointSet G R c t D 2 3 3 8 → 15 ≤ Q.length) ∧
      (∀ X₁, IsWalkJoint G R c t D 2 3 3 8 X₁ → f₁ ∈ X₁ →
        f₂ ∉ walkJointSet G R c t D 2 3 3 8 →
        7 ≤ Q.length ∧ (3 ≤ (walkJointTouch G R c t D X₁).card → 23 ≤ Q.length)) := by
  have hD_sep' : ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) →
      ((4 * ℓ : ℕ) : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp) := fun i j hij ↦ by
    rw [(hD_eq j).1, (hD_eq i).2]
    simpa [Nat.cast_mul] using hD_sep i j hij
  have h := superComp_dist_ge R hconn hRdist hu hv (s := 4 * ℓ) (k := 3)
    (m₁ := 2) (b₁ := 3) (m₂ := 3) (b₂ := 8)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hST D hD_sep' hne hf₁ hf₂ Q
  have h1 : 5 ≤ Q.length := by
    have h0 := h.1
    omega
  refine ⟨h1, fun hf₁Z hf₂Z ↦ ?_, fun X₁ hX₁ hf₁X hf₂nZ ↦ ?_⟩
  · have := h.2.1 hf₁Z hf₂Z
    omega
  · have hX := h.2.2 X₁ hX₁ hf₁X hf₂nZ
    exact ⟨by omega, fun hcard ↦ by have := hX.2 hcard; omega⟩

/-- If `F₁ ≠ F₂` are distinct supercomponents and `A` is a walk of length `≤ c + 1` from
`f₂ ∈ V(F₂)` to `r ∈ V(R)`, then `3 ≤ G.dist f₁ z` for every vertex `z ∈ A.support`, under the
tightened thresholds `6 ≤ c` and `2 * c + 3 ≤ ℓ`. -/
theorem superComp_to_walk_dist_ge_tight {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ t : ℕ} (hc : 6 ≤ c) (hℓ : 2 * c + 3 ≤ ℓ)
    (hST : Disjoint S T) (aD bD : Fin t → ℤ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_eq : ∀ i, G.walkIntervalMin R S c (Subtype.val '' (D i).supp) = aD i ∧
      G.walkIntervalMax R T c (Subtype.val '' (D i).supp) = bD i)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) → 4 * (ℓ : ℤ) ≤ aD j - bD i)
    {F₁ F₂ : (G.induce (walkJointSet G R c t D 2 3 3 8 ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ r : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (hr : r ∈ R.support)
    (A : G.Walk f₂ r) (hA : A.length ≤ c + 1) {z : V} (hz : z ∈ A.support) :
    3 ≤ G.dist f₁ z := by
  have hD_sep' : ∀ i j : Fin t, (i : ℕ) + 3 ≤ (j : ℕ) →
      ((4 * ℓ : ℕ) : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp) := fun i j hij ↦ by
    rw [(hD_eq j).1, (hD_eq i).2]
    simpa [Nat.cast_mul] using hD_sep i j hij
  exact superComp_to_walk_dist_ge R hconn hRdist hu hv (s := 4 * ℓ) (k := 3)
    (m₁ := 2) (b₁ := 3) (m₂ := 3) (b₂ := 8) (d := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    hST D hD_sep' hne hf₁ hf₂ hr A hA hz

end TightSupercomponent

end SimpleGraph
