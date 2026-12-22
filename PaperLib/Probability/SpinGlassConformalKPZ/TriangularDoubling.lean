module

public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularRSW

/-!
# Russo–Seymour–Welsh Doubling Inequality on the Triangular Lattice

This module proves the Russo–Seymour–Welsh (RSW) doubling inequality on the critical triangular
site percolation lattice ($p_c = 1/2$), yielding a uniform positive lower bound on the horizontal
crossing probability of `hexRect (8 * m) m` for every $m \ge 1$.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace ProbabilityTheory

/-! ### Section 1: RSW Doubling Theorem and Uniform Aspect-Ratio Crossing Bounds -/

section RSWBounds

/-- In the symmetric upper component `K = rswComp w m γ` cut off by a left-to-right crossing
`γ ⊆ hexRect w m` avoiding `w_top = (w + m, 2 * m)`, there exist boundary subsets `B₁, B₂ ⊆ K`
such that `B₂ ⊆ rectTopRight w m ∪ rectRight (2 * w) m`, every `p ∈ B₁` either lies in
`rectLeft (2 * w) m` or is adjacent to some `q ∈ γ`, and the critical `true` crossing probability
in `K` from `B₁` to `B₂` is at least `1 / 2`. -/
theorem exists_rswComp_crossing_prob_ge_half {w m : ℕ} (hw : 1 ≤ w)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ hexRect w m)
    (hγ_reach : ∀ p ∈ γ, ∃ u ∈ rectLeft w m,
      ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u p, ∀ q ∈ w0.support, q ∈ γ)
    (hγ_cross : ∃ u ∈ rectLeft w m, ∃ v ∈ rectRight w m,
      ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u v, ∀ q ∈ w0.support, q ∈ γ)
    (htop : ((w : ℤ) + m, 2 * (m : ℤ)) ∉ γ) :
    ∃ B₁ B₂ : Finset (ℤ × ℤ),
      B₂ ⊆ rectTopRight w m ∪ rectRight (2 * w) m ∧
      (∀ p ∈ B₁, p ∈ rectLeft (2 * w) m ∨
        ∃ q ∈ γ, SimpleGraph.triangularLatticeGraph.Adj p q) ∧
      (1 / 2 : ℝ) ≤ critProb (walkEvent (rswComp w m γ) B₁ B₂ true) := by
  classical
  let R₂ := hexRect (2 * w) m
  let K := rswComp w m γ
  let w_top : ℤ × ℤ := ((w : ℤ) + m, 2 * (m : ℤ))
  let e₀ := hexEdge3 w_top
  let N := bdryOrbitLen K e₀
  let e : ℕ → HexDirEdge := fun k ↦ (bdryNext K)^[k] e₀
  let ρ := triangularVertReflAt (2 * w)
  have h2w : 1 ≤ 2 * w := by omega
  have hK_dom := isHexJordanDomain_rswComp hw hγ_sub hγ_reach htop
  have hK_symm := vertReflAt_mem_rswComp_iff w m γ
  have hK_sub : K ⊆ R₂ := fun p hp ↦ (Finset.mem_sdiff.mp (mem_primalComp_iff.mp hp).1).1
  have hK_disj_bot := disjoint_rswComp_rectBottom hw hγ_sub hγ_cross
  have hR2_dom := isHexJordanDomain_hexRect h2w m
  have hR2_len : bdryOrbitLen R₂ (hexEdge5 (0, 0)) = 8 * w + 8 * m + 6 := by
    change bdryOrbitLen (hexRect (2 * w) m) (hexEdge5 (0, 0)) = 8 * w + 8 * m + 6
    rw [bdryOrbitLen_hexRect h2w m]; omega
  obtain ⟨he₀, heN1_raw, hcor0_raw, hrefl_raw, ⟨hN_even_raw, hN4_raw⟩, hfaces_le_raw⟩ :=
    rswComp_bdry_symm hw hγ_sub hγ_reach htop
  have heN1 : e (N - 1) = hexEdge2 w_top := heN1_raw
  have hcor0 : hexLeft ((bdryNext K)^[N - 1] e₀) = hexLeft e₀ := hcor0_raw
  have hrefl : ∀ k < N, hexEdgeRefl (2 * w) (e k) = e (N - 1 - k) := hrefl_raw
  have hN_even : 2 ∣ N := hN_even_raw
  have hN4 : 4 ≤ N := hN4_raw
  set h := N / 2
  have hN2h : N = 2 * h := by omega
  have hfaces_le : ∀ k < h,
      2 * (hexLeft (e k)).1 - (hexLeft (e k)).2 ≤ 2 * w ∧
      2 * (hexRight (e k)).1 - (hexRight (e k)).2 ≤ 2 * w := hfaces_le_raw
  have he_mem : ∀ k, e k ∈ bdryEdges K := fun k ↦ bdryNext_iterate_mem he₀ k
  have he_succ : ∀ k, e (k + 1) = bdryNext K (e k) := fun k ↦
    Function.iterate_succ_apply' (bdryNext K) k e₀
  have hγ_of_symm : ∀ q, q ∈ γ ∪ γ.image ρ → 2 * q.1 - q.2 ≤ 2 * w → q ∈ γ := by
    intro q hq hle
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hq
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      have hrR := mem_hexRect_iff.mp (hγ_sub hr)
      have heq : ρ r = r := by
        simp only [ρ, triangularVertReflAt_def] at hle ⊢; exact Prod.ext (by omega) rfl
      rwa [heq]
  have hadj_symm : ∀ {p q : ℤ × ℤ}, p ∈ K → q ∈ R₂ →
      SimpleGraph.triangularLatticeGraph.Adj p q → q ∉ K → q ∈ γ ∪ γ.image ρ := by
    intro p q hp hq hadj hqnK
    by_contra hqn
    apply hqnK
    obtain ⟨_, wp, hwp⟩ := mem_primalComp_iff.mp hp
    refine mem_primalComp_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hq, hqn⟩,
      wp.append (.cons hadj .nil), fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hwp x hx
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_singleton] at hx
      rw [hx]; exact Finset.mem_sdiff.mpr ⟨hq, hqn⟩
  set s₀ := 6 * w + 4 * m + 4
  have hs₀_eq : (bdryNext R₂)^[s₀] (hexEdge5 (0, 0)) = e₀ := by
    have ht := rectCycle_top_eq h2w m (t := 2 * w + 1) (by omega)
    have hidx : 2 * (2 * w) + 4 * m + 3 + (2 * w + 1) = s₀ := by omega
    have hmod : ¬ ((2 * w + 1) % 2 = 0) := by omega
    have hdiv : (2 * w + 1) / 2 = w := by omega
    rw [hidx] at ht
    simp only [hmod, hdiv, ↓reduceIte] at ht
    rw [ht]; congr 1; exact Prod.ext (by dsimp only [w_top]; push_cast; omega) rfl
  have hprefix : ∀ r, (∀ j ≤ r, hexRight (e j) ∉ R₂) →
      ∀ j ≤ r, e j = (bdryNext R₂)^[s₀ + j] (hexEdge5 (0, 0)) := by
    intro r hout j hj
    induction j with
    | zero =>
      change e₀ = (bdryNext R₂)^[s₀ + 0] (hexEdge5 (0, 0))
      simpa only [Nat.add_zero] using hs₀_eq.symm
    | succ t ih =>
      have ht_eq := ih (by omega)
      have he1 : e (t + 1) ∈ bdryEdges R₂ := mem_bdryEdges_iff.mpr
        ⟨hK_sub (mem_bdryEdges_iff.mp (he_mem (t + 1))).1, hout (t + 1) hj⟩
      have he2 : (bdryNext R₂)^[s₀ + (t + 1)] (hexEdge5 (0, 0)) ∈ bdryEdges R₂ :=
        bdryNext_iterate_mem (rectCycle_zero_mem (2 * w) m) _
      refine bdryEdges_source_inj he1 he2 ?_
      rw [he_succ, bdryNext_source, show s₀ + (t + 1) = (s₀ + t) + 1 by omega,
        Function.iterate_succ_apply' (bdryNext R₂), bdryNext_source, ht_eq]
  have h0_bot : (0, 0) ∈ rectBottom (2 * w) m := by
    simp only [mem_rectBottom_iff]; exact ⟨trivial, le_rfl, by positivity⟩
  have hexists : ∃ k < N, hexRight (e k) ∈ R₂ := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ j, hexRight (e j) ∉ R₂ := by
      intro j
      have hmod : e (j % N) = e j := bdryNext_iterate_mod he₀ j
      rw [← hmod]
      exact hnone (j % N) (Nat.mod_lt j (by omega))
    have hbot := hprefix (2 * w + 4 * m + 2) (fun j _ ↦ hall j) (2 * w + 4 * m + 2) le_rfl
    have hfull : s₀ + (2 * w + 4 * m + 2) = bdryOrbitLen R₂ (hexEdge5 (0, 0)) := by omega
    rw [hfull, (bdryOrbitLen_spec (rectCycle_zero_mem (2 * w) m)).2.1] at hbot
    have h0K : (0, 0) ∈ K := by
      have := (mem_bdryEdges_iff.mp (he_mem (2 * w + 4 * m + 2))).1
      rwa [hbot, hexLeft_hexEdge5] at this
    exact Finset.disjoint_left.mp hK_disj_bot h0K h0_bot
  let k₂ := Nat.find hexists
  have hk2_lt : k₂ < N := (Nat.find_spec hexists).1
  have hk2_in : hexRight (e k₂) ∈ R₂ := (Nat.find_spec hexists).2
  have hk2_min : ∀ j < k₂, hexRight (e j) ∉ R₂ := fun j hj ↦ fun hR ↦
    Nat.find_min hexists hj ⟨by omega, hR⟩
  have hk2_pos : 0 < k₂ := by
    by_contra h0
    have hk0 : k₂ = 0 := by omega
    have := hk2_in; simp only [hk0, e, Function.iterate_zero_apply, e₀, hexRight_hexEdge3,
      R₂, mem_hexRect_iff, w_top] at this; omega
  have he_lt_k2 : ∀ j < k₂, e j = (bdryNext R₂)^[s₀ + j] (hexEdge5 (0, 0)) :=
    fun j hj ↦ hprefix (k₂ - 1) (fun t ht ↦ hk2_min t (by omega)) j (by omega)
  have hk2_le_end : k₂ ≤ 2 * w + 4 * m + 2 := by
    by_contra hgt
    have hbot := he_lt_k2 (2 * w + 4 * m + 2) (by omega)
    have hfull : s₀ + (2 * w + 4 * m + 2) = bdryOrbitLen R₂ (hexEdge5 (0, 0)) := by omega
    rw [hfull, (bdryOrbitLen_spec (rectCycle_zero_mem (2 * w) m)).2.1] at hbot
    have h0K : (0, 0) ∈ K := by
      have := (mem_bdryEdges_iff.mp (he_mem (2 * w + 4 * m + 2))).1
      rwa [hbot, hexLeft_hexEdge5] at this
    exact Finset.disjoint_left.mp hK_disj_bot h0K h0_bot
  have hk2_lt_h : k₂ < h := by
    by_contra hge
    have hmir : hexRight (e (N - 1 - k₂)) ∈ R₂ := by
      rw [← hrefl k₂ hk2_lt, hexRight_hexEdgeRefl]
      exact (vertReflAt_double_mem_hexRect_iff w m _).mpr hk2_in
    exact hk2_min (N - 1 - k₂) (by omega) hmir
  have hcor2 : hexLeft (e (k₂ - 1)) = hexLeft (e k₂) := by
    have hstep : e k₂ = bdryNext K (e (k₂ - 1)) := by
      rw [← he_succ, Nat.sub_add_cancel (by omega)]
    rcases bdryNext_left_or_right K (e (k₂ - 1)) with hL | hR
    · exact hstep.symm ▸ hL.symm
    · exfalso; exact hk2_min (k₂ - 1) (by omega) (hR ▸ hstep ▸ hk2_in)
  have hcor4 : hexLeft (e (N - k₂ - 1)) = hexLeft (e (N - k₂)) := by
    have h1 : N - k₂ - 1 = N - 1 - k₂ := by omega
    have h2 : N - k₂ = N - 1 - (k₂ - 1) := by omega
    rw [h1, h2, ← hrefl k₂ hk2_lt, ← hrefl (k₂ - 1) (by omega),
      hexLeft_hexEdgeRefl, hexLeft_hexEdgeRefl, hcor2]
  let A₁ := edgeFaces (bdryArc K e₀ 0 k₂)
  let A₂ := edgeFaces (bdryArc K e₀ h (N - k₂))
  let B₁ := edgeFaces (bdryArc K e₀ k₂ (h + 1))
  let B₂ := edgeFaces (bdryArc K e₀ (N - k₂) N)
  refine ⟨B₁, B₂, ?_, ?_, ?_⟩
  · -- B₂ ⊆ rectTopRight w m ∪ rectRight (2 * w) m
    intro q hq
    obtain ⟨ek, hek, rfl⟩ := mem_edgeFaces.mp hq
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_bdryArc_iff.mp hek
    set j := N - 1 - k
    have hjk2 : j < k₂ := by omega
    have hrefl_k : e k = hexEdgeRefl (2 * w) (e j) := by
      have := (hrefl j (by omega)).symm; rwa [show N - 1 - j = k by omega] at this
    have hq_eq : hexLeft (e k) = ρ (hexLeft (e j)) := by
      rw [hrefl_k, hexLeft_hexEdgeRefl]
    rw [hq_eq]
    have hej := he_lt_k2 j hjk2
    by_cases htop_j : s₀ + j < 8 * w + 4 * m + 5
    · refine Finset.mem_union_left _ ?_
      rw [vertReflAt_mem_rectTopRight_iff]
      have ht := rectCycle_top_eq h2w m (t := 2 * w + 1 + j) (by omega)
      rw [show 2 * (2 * w) + 4 * m + 3 + (2 * w + 1 + j) = s₀ + j by omega] at ht
      rw [hej, ht]
      split_ifs <;>
        (simp only [hexLeft_hexEdge2, hexLeft_hexEdge3, mem_rectTopLeft_iff];
         refine ⟨trivial, ?_, ?_⟩ <;> (push_cast; omega))
    · refine Finset.mem_union_right _ ?_
      rw [vertReflAt_double_mem_rectRight_iff]
      rw [← edgeFaces_rectLeft h2w m, hR2_len]
      refine mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨s₀ + j, by omega, by omega, rfl⟩, ?_⟩
      rw [hej]
  · -- Every p ∈ B₁ lies in rectLeft (2 * w) m or is adjacent to some q ∈ γ
    have hlt_h : ∀ k, k₂ ≤ k → k < h →
        hexLeft (e k) ∈ rectLeft (2 * w) m ∨
          ∃ q ∈ γ, SimpleGraph.triangularLatticeGraph.Adj (hexLeft (e k)) q := by
      intro k hk1 hk2
      set p := hexLeft (e k)
      set q := hexRight (e k)
      have hpK : p ∈ K := (mem_bdryEdges_iff.mp (he_mem k)).1
      have hqnK : q ∉ K := (mem_bdryEdges_iff.mp (he_mem k)).2
      have hpq_le : 2 * p.1 - p.2 ≤ 2 * w ∧ 2 * q.1 - q.2 ≤ 2 * w := hfaces_le k hk2
      by_cases hqR2 : q ∈ R₂
      · exact Or.inr ⟨q, hγ_of_symm q (hadj_symm hpK hqR2 (hexLeft_adj_hexRight (e k)) hqnK)
          hpq_le.2, hexLeft_adj_hexRight (e k)⟩
      · have hek_R2 : e k ∈ bdryEdges R₂ := mem_bdryEdges_iff.mpr ⟨hK_sub hpK, hqR2⟩
        obtain ⟨hsingle, -, -, -⟩ := bdryEdges_single_cycle hR2_dom (rectCycle_zero_mem (2 * w) m)
        obtain ⟨ik, hikN, hik_eq⟩ := hsingle (e k) hek_R2
        rw [hR2_len] at hikN
        by_cases hbot : ik < 4 * w + 2
        · exfalso
          have hp_bot : p ∈ rectBottom (2 * w) m := by
            rw [← edgeFaces_rectBottom h2w m]
            exact mem_edgeFaces.mpr ⟨e k,
              mem_bdryArc_iff.mpr ⟨ik, Nat.zero_le _, by omega, hik_eq⟩, rfl⟩
          exact Finset.disjoint_left.mp hK_disj_bot hpK hp_bot
        · by_cases hright : ik < 4 * w + 4 * m + 3
          · exfalso
            have hp_r : p ∈ rectRight (2 * w) m := by
              rw [← edgeFaces_rectRight h2w m]
              exact mem_edgeFaces.mpr ⟨e k,
                mem_bdryArc_iff.mpr ⟨ik, by omega, by omega, hik_eq⟩, rfl⟩
            have := mem_rectRight_iff.mp hp_r; push_cast at this; omega
          · by_cases hleft : 8 * w + 4 * m + 5 ≤ ik
            · left
              rw [← edgeFaces_rectLeft h2w m, hR2_len]
              exact mem_edgeFaces.mpr ⟨e k,
                mem_bdryArc_iff.mpr ⟨ik, by omega, hikN, hik_eq⟩, rfl⟩
            · exfalso
              set tk := ik - (4 * w + 4 * m + 3)
              have htk_eq := rectCycle_top_eq h2w m (t := tk) (by omega)
              rw [show 2 * (2 * w) + 4 * m + 3 + tk = ik by omega, hik_eq] at htk_eq
              have htk_ge : 2 * w ≤ tk := by
                have hp_eq : p = hexLeft (e k) := rfl
                rw [htk_eq] at hp_eq
                split_ifs at hp_eq <;>
                  (simp only [hexLeft_hexEdge2, hexLeft_hexEdge3] at hp_eq;
                   have h1 := congrArg Prod.fst hp_eq; have h2 := congrArg Prod.snd hp_eq;
                   push_cast at h1 h2; omega)
              have htk_ne : tk ≠ 2 * w := by
                intro heq
                have hmod : tk % 2 = 0 := by omega
                have hdiv : tk / 2 = w := by omega
                simp only [hmod, hdiv, ↓reduceIte] at htk_eq
                have hek_N1 : e k = e (N - 1) := by
                  rw [heN1, htk_eq]; congr 1
                  exact Prod.ext (by dsimp only [w_top]; push_cast; omega) rfl
                have := bdryOrbit_injOn he₀ (by omega : k < N) (by omega : N - 1 < N) hek_N1
                omega
              have hik_ge_s0 : s₀ + k₂ ≤ ik := by
                by_contra hlt_ik
                have hj_lt : ik - s₀ < k₂ := by omega
                have hej := he_lt_k2 (ik - s₀) hj_lt
                rw [show s₀ + (ik - s₀) = ik by omega, hik_eq] at hej
                have := bdryOrbit_injOn he₀ (by omega : ik - s₀ < N) (by omega : k < N) hej
                omega
              set t1 := 2 * w + 1 + (k₂ - 1)
              have he_k2m1 : e (k₂ - 1) =
                  if t1 % 2 = 0 then hexEdge2 ((2 * w : ℕ) + m - (t1 / 2 : ℕ), 2 * m)
                  else hexEdge3 ((2 * w : ℕ) + m - (t1 / 2 : ℕ), 2 * m) := by
                rw [he_lt_k2 (k₂ - 1) (by omega)]
                have := rectCycle_top_eq h2w m (t := t1) (by omega)
                rwa [show 2 * (2 * w) + 4 * m + 3 + t1 = s₀ + (k₂ - 1) by omega] at this
              have ht1_odd : ¬ (t1 % 2 = 0) := by
                intro heven
                simp only [heven, ↓reduceIte] at he_k2m1
                have hek2_eq : e k₂ = bdryNext K (e (k₂ - 1)) := by
                  rw [← he_succ, Nat.sub_add_cancel (by omega)]
                rw [he_k2m1, bdryNext_hexEdge2] at hek2_eq
                have hnotK : (((2 * w : ℕ) + m - (t1 / 2 : ℕ) : ℤ), 2 * (m : ℤ) + 1) ∉ K :=
                  fun hmem ↦ by have := mem_hexRect_iff.mp (hK_sub hmem); omega
                simp only [hnotK, ↓reduceIte] at hek2_eq
                have := mem_hexRect_iff.mp (hek2_eq ▸ hk2_in)
                simp only [hexRight_hexEdge3] at this; omega
              simp only [ht1_odd, ↓reduceIte] at he_k2m1
              set x1 : ℤ := (2 * w : ℕ) + m - (t1 / 2 : ℕ)
              have hek2_eq : e k₂ = bdryNext K (hexEdge3 (x1, 2 * m)) := by
                rw [← he_k2m1, ← he_succ, Nat.sub_add_cancel (by omega)]
              rw [bdryNext_hexEdge3] at hek2_eq
              have hq2_notK : (x1 - 1, 2 * (m : ℤ)) ∉ K := by
                intro hmem
                simp only [hmem, ↓reduceIte] at hek2_eq
                have := mem_hexRect_iff.mp (hek2_eq ▸ hk2_in)
                simp only [hexRight_hexEdge2] at this; omega
              simp only [hq2_notK, ↓reduceIte] at hek2_eq
              set q₂ : ℤ × ℤ := (x1 - 1, 2 * (m : ℤ))
              have hq2_eq : hexRight (e k₂) = q₂ := by rw [hek2_eq, hexRight_hexEdge4]
              have hq2_γ : q₂ ∈ γ := by
                refine hγ_of_symm q₂
                  (hadj_symm (mem_bdryEdges_iff.mp (he_mem k₂)).1 (hq2_eq ▸ hk2_in)
                    (hq2_eq ▸ hexLeft_adj_hexRight (e k₂)) hq2_notK) ?_
                simp only [q₂, x1]; push_cast; omega
              set iq := s₀ + k₂
              have hiq_left : hexLeft ((bdryNext R₂)^[iq] (hexEdge5 (0, 0))) = q₂ := by
                have ht := rectCycle_top_eq h2w m (t := t1 + 1) (by omega)
                rw [show 2 * (2 * w) + 4 * m + 3 + (t1 + 1) = iq by omega] at ht
                have hmod : (t1 + 1) % 2 = 0 := by omega
                have hdiv : (t1 + 1) / 2 = t1 / 2 + 1 := by omega
                simp only [hmod, hdiv, ↓reduceIte] at ht
                rw [ht, hexLeft_hexEdge2]
                exact Prod.ext (by simp only [q₂, x1]; push_cast; omega) rfl
              have hiq_lt_ik : iq < ik := by
                by_contra hle_ik
                have heq_ik : iq = ik := by omega
                have hp_q2 : p = q₂ := by
                  rw [← hiq_left, heq_ik, hik_eq]
                have hq2_not : q₂ ∉ γ ∪ γ.image ρ :=
                  (Finset.mem_sdiff.mp (mem_primalComp_iff.mp (hp_q2 ▸ hpK)).1).2
                exact hq2_not (Finset.mem_union_left _ hq2_γ)
              obtain ⟨u, hu_L, wγ, hwγ⟩ := hγ_reach q₂ hq2_γ
              have hu_L2 : u ∈ rectLeft (2 * w) m := rectLeft_double_eq w m ▸ hu_L
              rw [← edgeFaces_rectLeft h2w m, hR2_len] at hu_L2
              obtain ⟨eu, heu, hu_eq⟩ := mem_edgeFaces.mp hu_L2
              obtain ⟨b2, hb2_lo, hb2_hi, rfl⟩ := mem_bdryArc_iff.mp heu
              obtain ⟨_, wK, hwK⟩ := mem_primalComp_iff.mp hpK
              have ha1_left : hexLeft ((bdryNext R₂)^[s₀] (hexEdge5 (0, 0))) = w_top := by
                rw [hs₀_eq, hexLeft_hexEdge3]
              have ha2_left : hexLeft ((bdryNext R₂)^[ik] (hexEdge5 (0, 0))) = p := by
                rw [hik_eq]
              let hw1 := wK.copy ha1_left.symm ha2_left.symm
              let hw2 := wγ.reverse.copy hiq_left.symm hu_eq.symm
              obtain ⟨r, hr1, hr2⟩ := primal_crossings_intersect hR2_dom
                (rectCycle_zero_mem (2 * w) m)
                (k₁ := s₀) (k₂ := iq) (k₃ := ik) (k₄ := 8 * w + 4 * m + 5)
                (by omega) hiq_lt_ik (by omega) (by rw [hR2_len]; omega)
                (a₁ := s₀) (a₂ := ik) (b₁ := iq) (b₂ := b2)
                ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩ ⟨le_rfl, hiq_lt_ik⟩
                ⟨by omega, by rw [hR2_len]; omega⟩
                hw1 (fun x hx ↦ (Finset.mem_sdiff.mp (hwK x (by
                  rw [SimpleGraph.Walk.support_copy] at hx; exact hx))).1)
                hw2 (fun x hx ↦ by
                  have hxr := mem_hexRect_iff.mp (hγ_sub (hwγ x (by
                    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
                      List.mem_reverse] at hx; exact hx)))
                  simp only [mem_hexRect_iff]; push_cast; omega)
              rw [SimpleGraph.Walk.support_copy] at hr1 hr2
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr2
              exact (Finset.mem_sdiff.mp (hwK r hr1)).2 (Finset.mem_union_left _ (hwγ r hr2))
    intro p hp
    obtain ⟨ek, hek, rfl⟩ := mem_edgeFaces.mp hp
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_bdryArc_iff.mp hek
    by_cases hkh : k < h
    · exact hlt_h k hk1 hkh
    · have hkeq : k = h := by omega
      subst hkeq
      have hstep : e h = bdryNext K (e (h - 1)) := by
        rw [← he_succ, Nat.sub_add_cancel (by omega)]
      rcases bdryNext_left_or_right K (e (h - 1)) with hL | hR
      · change hexLeft (e h) ∈ rectLeft (2 * w) m ∨
          ∃ q ∈ γ, SimpleGraph.triangularLatticeGraph.Adj (hexLeft (e h)) q
        rw [hstep, hL]; exact hlt_h (h - 1) (by omega) (by omega)
      · right
        set q := hexRight (e h)
        have hq_fix : ρ q = q := by
          have href := hrefl (h - 1) (by omega)
          rw [show N - 1 - (h - 1) = h by omega] at href
          calc ρ q = hexRight (hexEdgeRefl (2 * w) (e h)) := (hexRight_hexEdgeRefl _ _).symm
            _ = hexRight (e (h - 1)) := by rw [← href, hexEdgeRefl_involutive]
            _ = q := by rw [← hR, ← hstep]
        have hq_line : 2 * q.1 - q.2 = 2 * w := by
          have h1 := congrArg Prod.fst hq_fix
          simp only [ρ, triangularVertReflAt_def] at h1; omega
        have hp_R2 := mem_hexRect_iff.mp (hK_sub (mem_bdryEdges_iff.mp (he_mem h)).1)
        have hq_dy : -1 ≤ q.2 - (hexLeft (e h)).2 ∧ q.2 - (hexLeft (e h)).2 ≤ 1 :=
          abs_le.mp (abs_snd_sub_le_one_of_adj (hexLeft_adj_hexRight (e h)))
        have hq_R2 : q ∈ R₂ := by
          simp only [R₂, mem_hexRect_iff]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (push_cast; omega)
        exact ⟨q, hγ_of_symm q
          (hadj_symm (mem_bdryEdges_iff.mp (he_mem h)).1 hq_R2 (hexLeft_adj_hexRight (e h))
            (mem_bdryEdges_iff.mp (he_mem h)).2) (by omega),
          hexLeft_adj_hexRight (e h)⟩
  · -- (1 / 2 : ℝ) ≤ critProb (walkEvent K B₁ B₂ true)
    have hA1_refl : ∀ p ∈ A₁, ρ p ∈ B₂ := by
      intro p hp
      obtain ⟨ej, hej, rfl⟩ := mem_edgeFaces.mp hp
      obtain ⟨j, _, hj2, rfl⟩ := mem_bdryArc_iff.mp hej
      refine mem_edgeFaces.mpr ⟨e (N - 1 - j),
        mem_bdryArc_iff.mpr ⟨N - 1 - j, by omega, by omega, rfl⟩, ?_⟩
      rw [← hrefl j (by omega), hexLeft_hexEdgeRefl]
    have hA2_refl : ∀ p ∈ A₂, ρ p ∈ B₁ := by
      intro p hp
      obtain ⟨ej, hej, rfl⟩ := mem_edgeFaces.mp hp
      obtain ⟨j, hj1, hj2, rfl⟩ := mem_bdryArc_iff.mp hej
      refine mem_edgeFaces.mpr ⟨e (N - 1 - j),
        mem_bdryArc_iff.mpr ⟨N - 1 - j, by omega, by omega, rfl⟩, ?_⟩
      rw [← hrefl j (by omega), hexLeft_hexEdgeRefl]
    have hsub : walkEvent K A₁ A₂ true ⊆ {σ | (σ ∘ ρ) ∈ walkEvent K B₁ B₂ true} := by
      intro σ hσ
      obtain ⟨u, hu, v, hv, w0, hw0⟩ := hσ
      refine ⟨ρ v, hA2_refl v hv, ρ u, hA1_refl u hu,
        (w0.map (triangularVertReflAtIso (2 * w)).toHom).reverse.copy
          (triangularVertReflAtIso_toHom_apply (2 * w) v)
          (triangularVertReflAtIso_toHom_apply (2 * w) u), fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hqK, hqσ⟩ := hw0 q hq
      rw [triangularVertReflAtIso_toHom_apply]
      refine ⟨(hK_symm q).mpr hqK, ?_⟩
      change σ (triangularVertReflAt (2 * w) (triangularVertReflAt (2 * w) q)) = true
      rw [triangularVertReflAt_involutive]; exact hqσ
    have hle : critProb (walkEvent K A₁ A₂ true) ≤ critProb (walkEvent K B₁ B₂ true) := by
      calc critProb (walkEvent K A₁ A₂ true)
          ≤ critProb {σ | (σ ∘ ρ) ∈ walkEvent K B₁ B₂ true} := critProb_mono hsub
        _ = critProb (walkEvent K B₁ B₂ true) :=
            critProb_precomp_eq (triangularVertReflAt_involutive (2 * w)).injective
              (measurableSet_walkEvent K B₁ B₂ true)
    have hcover : Set.univ ⊆ walkEvent K A₁ A₂ true ∪ walkEvent K B₁ B₂ false := by
      intro σ _
      exact hex_three_corner_dichotomy hK_dom he₀ hk2_pos hk2_lt_h (by omega)
        (by change N - k₂ < N; omega) hcor0 hcor2 hcor4 σ
    have hsum : (1 : ℝ) ≤ critProb (walkEvent K A₁ A₂ true) +
        critProb (walkEvent K B₁ B₂ false) := by
      calc (1 : ℝ) = critProb Set.univ := critProb_univ.symm
        _ ≤ critProb (walkEvent K A₁ A₂ true ∪ walkEvent K B₁ B₂ false) := critProb_mono hcover
        _ ≤ critProb (walkEvent K A₁ A₂ true) + critProb (walkEvent K B₁ B₂ false) :=
          critProb_union_le _ _
    rw [critProb_walkEvent_false] at hsum
    linarith

/-- **RSW Half-Bridge Bound**: conditioning on the lowest left-to-right crossing in `hexRect w m`
and applying symmetry in its upper component `rswComp w m γ` yields a `true` crossing in
`hexRect (2 * w) m` from `rectLeft (2 * w) m` to `rectTopRight w m ∪ rectRight (2 * w) m` with
probability at least `(1 / 2) * P_H(w, m)`. -/
theorem critProb_rsw_half_bridge_ge {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    (1 / 2 : ℝ) * critProb (walkEvent (hexRect w m) (rectLeft w m) (rectRight w m) true) ≤
      critProb (walkEvent (hexRect (2 * w) m) (rectLeft (2 * w) m)
        (rectTopRight w m ∪ rectRight (2 * w) m) true) := by
  classical
  let R₁ := hexRect w m
  let R₂ := hexRect (2 * w) m
  let eL := rectLeftStart w m
  let k2 := 4 * m + 1
  let k3 := 2 * w + 4 * m + 3
  let k4 := 2 * w + 8 * m + 4
  let lc : ((ℤ × ℤ) → Bool) → List HexDirEdge := lowestCrossingWalk R₁ eL k2 k3 k4
  let arcR := bdryArc R₁ eL k3 k4
  let E₁ := walkEvent R₁ (rectLeft w m) (rectRight w m) true
  let E_br := walkEvent R₂ (rectLeft (2 * w) m) (rectTopRight w m ∪ rectRight (2 * w) m) true
  have hR1_dom := isHexJordanDomain_hexRect hw m
  have heL := rectLeftStart_mem w m
  have hc := isFourArcCorners_hexRect_LR hw m
  have hEF := edgeFaces_hexRect_LR hw m
  have hMN : k2 < bdryOrbitLen R₁ eL := by
    change 4 * m + 1 < bdryOrbitLen (hexRect w m) (rectLeftStart w m)
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hR1_sub_R2 : R₁ ⊆ R₂ := fun p hp ↦ by
    have := mem_hexRect_iff.mp hp; simp only [R₂, mem_hexRect_iff]; omega
  have hhit_iff : ∀ σ, (lc σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ arcR ↔ σ ∈ E₁ := by
    intro σ
    have h := lowestCrossingWalk_hits_A2_iff hR1_dom heL hc σ
    rwa [hEF.1, hEF.2.2.1] at h
  let ext : (↥(R₁ : Set (ℤ × ℤ)) → Bool) → ((ℤ × ℤ) → Bool) := fun f p ↦
    if hp : p ∈ R₁ then f ⟨p, hp⟩ else false
  let hits : List HexDirEdge → Bool := fun W ↦
    match W.getLast? with
    | some e => decide (e ∈ arcR)
    | none => false
  let I : Finset (List HexDirEdge) :=
    (Finset.univ.image fun f ↦ lc (ext f)).filter fun W ↦ hits W = true
  have hlc_ext : ∀ σ, lc (ext fun p ↦ σ p.val) = lc σ := by
    intro σ
    refine lowestCrossingWalk_eq_of_eqOn_exploredFaces heL fun u hu ↦ ?_
    have huR1 : u ∈ R₁ := (mem_exploredFaces_iff.mp hu).2
    simp only [ext, huR1, ↓reduceDIte]
  have hhits_lc : ∀ σ, hits (lc σ) = true ↔ σ ∈ E₁ := by
    intro σ
    rw [← hhit_iff σ]
    have hne : lc σ ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
    change (match (lc σ).getLast? with | some e => decide (e ∈ arcR) | none => false) = true ↔ _
    rw [List.getLast?_eq_some_getLast hne]
    simp only [decide_eq_true_eq]
  let F : List HexDirEdge → Set ((ℤ × ℤ) → Bool) := fun W₀ ↦ {σ | lc σ = W₀}
  have hF_dep : ∀ W₀, DependsOnlyOn (exploredFaces R₁ W₀) (F W₀) :=
    fun W₀ ↦ dependsOnlyOn_lowestCrossingWalk_fiber heL k2 k3 k4 W₀
  have hF_meas : ∀ W₀, MeasurableSet (F W₀) :=
    fun W₀ ↦ measurableSet_of_dependsOnlyOn (hF_dep W₀)
  have hE1_eq : E₁ = ⋃ W₀ ∈ I, F W₀ := by
    ext σ
    simp only [Set.mem_iUnion, F, Set.mem_ofPred_eq, I, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hσ
      exact ⟨lc σ, ⟨⟨fun p ↦ σ p.val, hlc_ext σ⟩, (hhits_lc σ).mpr hσ⟩, rfl⟩
    · rintro ⟨W₀, ⟨_, hhit⟩, rfl⟩
      exact (hhits_lc σ).mp hhit
  have hdisjF : Set.PairwiseDisjoint (I : Set (List HexDirEdge)) F := by
    intro W₁ _ W₂ _ hne
    change Disjoint (F W₁) (F W₂)
    rw [Set.disjoint_left]
    intro σ h1 h2
    exact hne (h1.symm.trans h2)
  have hdisjFE : Set.PairwiseDisjoint (I : Set (List HexDirEdge)) (fun W₀ ↦ F W₀ ∩ E_br) := by
    intro W₁ h1 W₂ h2 hne
    exact (hdisjF h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
  have hfiber : ∀ W₀ ∈ I, (1 / 2 : ℝ) * critProb (F W₀) ≤ critProb (F W₀ ∩ E_br) := by
    intro W₀ hW₀
    simp only [I, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hW₀
    obtain ⟨⟨f₀, hf₀⟩, hhit_b⟩ := hW₀
    set σ₀ := ext f₀
    have hW₀_eq : lc σ₀ = W₀ := hf₀
    have hhit₀ : (lc σ₀).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ arcR := by
      have := hW₀_eq ▸ hhit_b
      exact (hhit_iff σ₀).mpr ((hhits_lc σ₀).mp this)
    set γ := leftFaces R₁ W₀
    have hγ_sub : γ ⊆ R₁ := fun p hp ↦ (mem_leftFaces_iff.mp hp).2
    have hγ_reach : ∀ p ∈ γ, ∃ u ∈ rectLeft w m,
        ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u p, ∀ q ∈ w0.support, q ∈ γ := by
      intro p hp
      dsimp only [γ] at hp
      rw [← hW₀_eq] at hp
      obtain ⟨⟨ep, hepW, rfl⟩, hpR1⟩ := mem_leftFaces_iff.mp hp
      obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp hepW
      have hb' : b < (exploreWalk R₁ (bdryBeta R₁ eL k2) σ₀
          (fun e ↦ decide (e ∈ arcR)) (startEdge R₁ eL k2 σ₀)).length := hb
      have hbL : hexLeft ((exploreWalk R₁ (bdryBeta R₁ eL k2) σ₀
          (fun e ↦ decide (e ∈ arcR)) (startEdge R₁ eL k2 σ₀))[b]'hb') ∈ R₁ := by
        change hexLeft ((lc σ₀)[b]'hb) ∈ R₁; rw [hbe]; exact hpR1
      obtain ⟨u, hu, w0, hw0⟩ := exists_true_walk_in_leftFaces hR1_dom heL hc.k2_pos hMN
        hc.corner0 hb' hbL
      rw [hEF.1] at hu
      have hheq : hexLeft ((exploreWalk R₁ (bdryBeta R₁ eL k2) σ₀
          (fun e ↦ decide (e ∈ arcR)) (startEdge R₁ eL k2 σ₀))[b]'hb') = hexLeft ep := by
        change hexLeft ((lc σ₀)[b]'hb) = hexLeft ep; rw [hbe]
      refine ⟨u, hu, w0.copy rfl hheq, fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hq
      have hmem := hw0 q hq
      change q ∈ leftFaces R₁ (lc σ₀) at hmem
      rwa [hW₀_eq] at hmem
    have hγ_cross : ∃ u ∈ rectLeft w m, ∃ v ∈ rectRight w m,
        ∃ w0 : SimpleGraph.triangularLatticeGraph.Walk u v, ∀ q ∈ w0.support, q ∈ γ := by
      set elast := (lc σ₀).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _)
      have hvR : hexLeft elast ∈ rectRight w m := by
        rw [← hEF.2.2.1]; exact mem_edgeFaces.mpr ⟨elast, hhit₀, rfl⟩
      have hvγ : hexLeft elast ∈ γ := by
        dsimp only [γ]
        rw [← hW₀_eq]
        exact mem_leftFaces_iff.mpr ⟨⟨elast, List.getLast_mem _, rfl⟩,
          (mem_rectRight_iff.mp hvR |> fun h ↦ by simp only [R₁, mem_hexRect_iff]; omega)⟩
      obtain ⟨u, hu, w0, hw0⟩ := hγ_reach _ hvγ
      exact ⟨u, hu, hexLeft elast, hvR, w0, hw0⟩
    have hγ_true : ∀ σ ∈ F W₀, ∀ p ∈ γ, σ p = true := by
      intro σ hσ p hp
      have hWσ : lc σ = W₀ := hσ
      dsimp only [γ] at hp
      rw [← hWσ] at hp
      exact (exploreWalkAux_left_true_right_false (D := R₁) (β := bdryBeta R₁ eL k2) (σ := σ)
        (stop := fun e ↦ decide (e ∈ arcR)) (n := (inDomEdges R₁).card)
        (invTgt_startEdge heL hc.k2_pos hMN σ)).1 p hp
    by_cases htop : ((w : ℤ) + m, 2 * (m : ℤ)) ∈ γ
    · have hsub : F W₀ ⊆ F W₀ ∩ E_br := by
        intro σ hσ
        refine ⟨hσ, ?_⟩
        obtain ⟨u, hu, w0, hw0⟩ := hγ_reach _ htop
        refine ⟨u, rectLeft_double_eq w m ▸ hu, ((w : ℤ) + m, 2 * (m : ℤ)),
          Finset.mem_union_left _ (by
            simp only [mem_rectTopRight_iff]
            exact ⟨trivial, le_rfl, by omega⟩),
          w0, fun q hq ↦ ?_⟩
        exact ⟨hR1_sub_R2 (hγ_sub (hw0 q hq)), hγ_true σ hσ q (hw0 q hq)⟩
      have hnn := critProb_nonneg (F W₀)
      calc (1 / 2 : ℝ) * critProb (F W₀) ≤ critProb (F W₀) := by linarith
        _ ≤ critProb (F W₀ ∩ E_br) := critProb_mono hsub
    · obtain ⟨B₁, B₂, hB2, hB1, hprob⟩ :=
        exists_rswComp_crossing_prob_ge_half hw hγ_sub hγ_reach hγ_cross htop
      set K := rswComp w m γ
      have hK_sub : K ⊆ R₂ := fun p hp ↦ (Finset.mem_sdiff.mp (mem_primalComp_iff.mp hp).1).1
      have hsub : F W₀ ∩ walkEvent K B₁ B₂ true ⊆ F W₀ ∩ E_br := by
        rintro σ ⟨hσF, p, hpB1, v, hvB2, wK, hwK⟩
        refine ⟨hσF, ?_⟩
        rcases hB1 p hpB1 with hpL | ⟨q, hqγ, hadj⟩
        · exact ⟨p, hpL, v, hB2 hvB2, wK, fun x hx ↦ ⟨hK_sub (hwK x hx).1, (hwK x hx).2⟩⟩
        · obtain ⟨u, huL, wγ, hwγ⟩ := hγ_reach q hqγ
          refine ⟨u, rectLeft_double_eq w m ▸ huL, v, hB2 hvB2,
            wγ.append (.cons hadj.symm wK), fun x hx ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append] at hx
          rcases List.mem_append.mp hx with hx | hx
          · have hxγ := hwγ x hx
            exact ⟨hR1_sub_R2 (hγ_sub hxγ), hγ_true σ hσF x hxγ⟩
          · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
            exact ⟨hK_sub (hwK x hx).1, (hwK x hx).2⟩
      have hdisj_KE : Disjoint K (exploredFaces R₁ W₀) := by
        have h := disjoint_rswComp_exploredFaces hw m hhit₀
        change Disjoint (rswComp w m (leftFaces R₁ (lc σ₀))) (exploredFaces R₁ (lc σ₀)) at h
        rwa [hW₀_eq] at h
      have hind := critProb_inter_eq_mul_of_disjoint hdisj_KE.symm
        (hF_dep W₀) (dependsOnlyOn_walkEvent K B₁ B₂ true)
      have hnn := critProb_nonneg (F W₀)
      calc (1 / 2 : ℝ) * critProb (F W₀)
          ≤ critProb (F W₀) * critProb (walkEvent K B₁ B₂ true) := by nlinarith
        _ = critProb (F W₀ ∩ walkEvent K B₁ B₂ true) := hind.symm
        _ ≤ critProb (F W₀ ∩ E_br) := critProb_mono hsub
  calc (1 / 2 : ℝ) * critProb E₁
      = (1 / 2 : ℝ) * critProb (⋃ W₀ ∈ I, F W₀) := by rw [hE1_eq]
    _ = (1 / 2 : ℝ) * ∑ W₀ ∈ I, critProb (F W₀) := by
        rw [critProb_biUnion_finset I F hdisjF (fun W₀ _ ↦ hF_meas W₀)]
    _ = ∑ W₀ ∈ I, (1 / 2 : ℝ) * critProb (F W₀) := Finset.mul_sum I _ _
    _ ≤ ∑ W₀ ∈ I, critProb (F W₀ ∩ E_br) := Finset.sum_le_sum hfiber
    _ = critProb (⋃ W₀ ∈ I, (F W₀ ∩ E_br)) :=
        (critProb_biUnion_finset I (fun W₀ ↦ F W₀ ∩ E_br) hdisjFE
          (fun W₀ _ ↦ (hF_meas W₀).inter (measurableSet_walkEvent _ _ _ _))).symm
    _ ≤ critProb E_br :=
        critProb_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

/-- Two symmetric half-bridges in `hexRect (2 * w) m` must intersect and therefore force a full
left-to-right `true` crossing of `hexRect (2 * w) m`. -/
theorem rsw_bridges_inter_subset {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    walkEvent (hexRect (2 * w) m) (rectLeft (2 * w) m)
        (rectTopRight w m ∪ rectRight (2 * w) m) true ∩
      walkEvent (hexRect (2 * w) m) (rectLeft (2 * w) m ∪ rectTopLeft w m)
        (rectRight (2 * w) m) true ⊆
      walkEvent (hexRect (2 * w) m) (rectLeft (2 * w) m) (rectRight (2 * w) m) true := by
  let R₂ := hexRect (2 * w) m
  have h2w : 1 ≤ 2 * w := by omega
  have hR2_dom := isHexJordanDomain_hexRect h2w m
  have hR2_len : bdryOrbitLen R₂ (hexEdge5 (0, 0)) = 8 * w + 8 * m + 6 := by
    change bdryOrbitLen (hexRect (2 * w) m) (hexEdge5 (0, 0)) = 8 * w + 8 * m + 6
    rw [bdryOrbitLen_hexRect h2w m]; omega
  rintro σ ⟨⟨uL, huL, vL, hvL, wL, hwL⟩, ⟨uR, huR, vR, hvR, wR, hwR⟩⟩
  rcases Finset.mem_union.mp hvL with hvL_TR | hvL_R
  · rcases Finset.mem_union.mp huR with huR_L | huR_TL
    · exact ⟨uR, huR_L, vR, hvR, wR, hwR⟩
    · -- wL : Left → TopRight, wR : TopLeft → Right; they cross by `primal_crossings_intersect`
      have hvR_arc : ∃ a1, 4 * w + 2 ≤ a1 ∧ a1 < 4 * w + 4 * m + 3 ∧
          hexLeft ((bdryNext R₂)^[a1] (hexEdge5 (0, 0))) = vR := by
        rw [← edgeFaces_rectRight h2w m] at hvR
        obtain ⟨e1, he1, hL1⟩ := mem_edgeFaces.mp hvR
        obtain ⟨a1, ha1_lo, ha1_hi, rfl⟩ := mem_bdryArc_iff.mp he1
        exact ⟨a1, by omega, by omega, hL1⟩
      have huR_arc : ∃ a2, 6 * w + 4 * m + 4 ≤ a2 ∧ a2 < 8 * w + 4 * m + 5 ∧
          hexLeft ((bdryNext R₂)^[a2] (hexEdge5 (0, 0))) = uR := by
        have hmem := mem_rectTopLeft_iff.mp huR_TL
        set j := ((2 * w : ℤ) + m - uR.1).toNat
        refine ⟨4 * w + 4 * m + 3 + (2 * j + 1), by omega, by omega, ?_⟩
        have ht := rectCycle_top_eq h2w m (t := 2 * j + 1) (by omega)
        rw [show 2 * (2 * w) + 4 * m + 3 + (2 * j + 1) =
          4 * w + 4 * m + 3 + (2 * j + 1) by omega] at ht
        have hmod : ¬ ((2 * j + 1) % 2 = 0) := by omega
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp only [hmod, hdiv, ↓reduceIte] at ht
        rw [ht, hexLeft_hexEdge3]; exact Prod.ext (by push_cast; omega) (by omega)
      have hvL_arc : ∃ b1, 4 * w + 4 * m + 3 ≤ b1 ∧ b1 < 6 * w + 4 * m + 4 ∧
          hexLeft ((bdryNext R₂)^[b1] (hexEdge5 (0, 0))) = vL := by
        have hmem := mem_rectTopRight_iff.mp hvL_TR
        set j := ((2 * w : ℤ) + m - vL.1).toNat
        refine ⟨4 * w + 4 * m + 3 + 2 * j, by omega, by omega, ?_⟩
        have ht := rectCycle_top_eq h2w m (t := 2 * j) (by omega)
        rw [show 2 * (2 * w) + 4 * m + 3 + 2 * j = 4 * w + 4 * m + 3 + 2 * j by omega] at ht
        have hmod : (2 * j) % 2 = 0 := by omega
        have hdiv : (2 * j) / 2 = j := by omega
        simp only [hmod, hdiv, ↓reduceIte] at ht
        rw [ht, hexLeft_hexEdge2]; exact Prod.ext (by push_cast; omega) (by omega)
      have huL_arc : ∃ b2, 8 * w + 4 * m + 5 ≤ b2 ∧ b2 < 8 * w + 8 * m + 6 ∧
          hexLeft ((bdryNext R₂)^[b2] (hexEdge5 (0, 0))) = uL := by
        rw [← edgeFaces_rectLeft h2w m, hR2_len] at huL
        obtain ⟨e2, he2, hL2⟩ := mem_edgeFaces.mp huL
        obtain ⟨b2, hb2_lo, hb2_hi, rfl⟩ := mem_bdryArc_iff.mp he2
        exact ⟨b2, by omega, by omega, hL2⟩
      obtain ⟨a1, ha1_lo, ha1_hi, ha1_eq⟩ := hvR_arc
      obtain ⟨a2, ha2_lo, ha2_hi, ha2_eq⟩ := huR_arc
      obtain ⟨b1, hb1_lo, hb1_hi, hb1_eq⟩ := hvL_arc
      obtain ⟨b2, hb2_lo, hb2_hi, hb2_eq⟩ := huL_arc
      obtain ⟨p, hp1, hp2⟩ := primal_crossings_intersect hR2_dom (rectCycle_zero_mem (2 * w) m)
        (k₁ := 4 * w + 2) (k₂ := 4 * w + 4 * m + 3)
        (k₃ := 6 * w + 4 * m + 4) (k₄ := 8 * w + 4 * m + 5)
        (by omega) (by omega) (by omega) (by rw [hR2_len]; omega)
        ⟨ha1_lo, ha1_hi⟩ ⟨ha2_lo, ha2_hi⟩ ⟨hb1_lo, hb1_hi⟩ ⟨hb2_lo, by rw [hR2_len]; omega⟩
        (wR.reverse.copy ha1_eq.symm ha2_eq.symm)
        (fun x hx ↦ (hwR x (by
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
            List.mem_reverse] at hx; exact hx)).1)
        (wL.reverse.copy hb1_eq.symm hb2_eq.symm)
        (fun x hx ↦ (hwL x (by
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
            List.mem_reverse] at hx; exact hx)).1)
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hp1 hp2
      refine ⟨uL, huL, vR, hvR, (wL.takeUntil p hp2).append (wR.dropUntil p hp1), fun x hx ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hwL x (SimpleGraph.Walk.support_takeUntil_subset_support _ _ hx)
      · exact hwR x
          (SimpleGraph.Walk.support_dropUntil_subset_support _ _ (List.mem_of_mem_tail hx))
  · exact ⟨uL, huL, vL, hvL_R, wL, hwL⟩

/-- **RSW Doubling Inequality**: the horizontal crossing probability of `hexRect (2 * w) m` is at
least `(1 / 4) * P_H(w, m)^2`. -/
theorem critProb_hexRect_double_ge {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    (1 / 4 : ℝ) *
        (critProb (walkEvent (hexRect w m) (rectLeft w m) (rectRight w m) true)) ^ 2 ≤
      critProb (walkEvent (hexRect (2 * w) m) (rectLeft (2 * w) m) (rectRight (2 * w) m) true) := by
  let R₂ := hexRect (2 * w) m
  let ρ := triangularVertReflAt (2 * w)
  let A_L := walkEvent R₂ (rectLeft (2 * w) m) (rectTopRight w m ∪ rectRight (2 * w) m) true
  let A_R := walkEvent R₂ (rectLeft (2 * w) m ∪ rectTopLeft w m) (rectRight (2 * w) m) true
  have hsym : A_R = {σ | (σ ∘ ρ) ∈ A_L} := by
    ext σ
    simp only [A_R, A_L, Set.mem_ofPred_eq, mem_walkEvent_iff]
    constructor
    · rintro ⟨u, hu, v, hv, w0, hw0⟩
      refine ⟨ρ v, ?_, ρ u, ?_,
        (w0.map (triangularVertReflAtIso (2 * w)).toHom).reverse.copy
          (triangularVertReflAtIso_toHom_apply (2 * w) v)
          (triangularVertReflAtIso_toHom_apply (2 * w) u), fun p hp ↦ ?_⟩
      · refine (vertReflAt_double_mem_rectRight_iff w m (ρ v)).mp ?_
        change triangularVertReflAt (2 * w) (triangularVertReflAt (2 * w) v) ∈ rectRight (2 * w) m
        rwa [triangularVertReflAt_involutive]
      · rcases Finset.mem_union.mp hu with hu | hu
        · exact Finset.mem_union_right _ ((vertReflAt_double_mem_rectRight_iff w m u).mpr hu)
        · exact Finset.mem_union_left _ ((vertReflAt_mem_rectTopRight_iff w m u).mpr hu)
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_map, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [triangularVertReflAtIso_toHom_apply]
        refine ⟨(vertReflAt_double_mem_hexRect_iff w m q).mpr (hw0 q hq).1, ?_⟩
        change σ (triangularVertReflAt (2 * w) (triangularVertReflAt (2 * w) q)) = true
        rw [triangularVertReflAt_involutive]; exact (hw0 q hq).2
    · rintro ⟨u, hu, v, hv, w0, hw0⟩
      refine ⟨ρ v, ?_, ρ u, ?_,
        (w0.map (triangularVertReflAtIso (2 * w)).toHom).reverse.copy
          (triangularVertReflAtIso_toHom_apply (2 * w) v)
          (triangularVertReflAtIso_toHom_apply (2 * w) u), fun p hp ↦ ?_⟩
      · rcases Finset.mem_union.mp hv with hv | hv
        · exact Finset.mem_union_right _ ((vertReflAt_mem_rectTopLeft_iff w m v).mpr hv)
        · refine Finset.mem_union_left _ ((vertReflAt_double_mem_rectRight_iff w m (ρ v)).mp ?_)
          change triangularVertReflAt (2 * w) (triangularVertReflAt (2 * w) v) ∈ rectRight (2 * w) m
          rwa [triangularVertReflAt_involutive]
      · exact (vertReflAt_double_mem_rectRight_iff w m u).mpr hu
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_map, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [triangularVertReflAtIso_toHom_apply]
        exact ⟨(vertReflAt_double_mem_hexRect_iff w m q).mpr (hw0 q hq).1, (hw0 q hq).2⟩
  have hprob_eq : critProb A_R = critProb A_L := by
    rw [hsym]
    exact critProb_precomp_eq (triangularVertReflAt_involutive (2 * w)).injective
      (measurableSet_walkEvent _ _ _ _)
  have hfkg : critProb A_L * critProb A_R ≤ critProb (A_L ∩ A_R) :=
    critProb_mul_le_inter_of_isUpperSet
      (isUpperSet_walkEvent_true _ _ _) (isUpperSet_walkEvent_true _ _ _)
      (measurableSet_walkEvent _ _ _ _) (measurableSet_walkEvent _ _ _ _)
  have hhalf := critProb_rsw_half_bridge_ge hw m
  have hnn := critProb_nonneg (walkEvent (hexRect w m) (rectLeft w m) (rectRight w m) true)
  calc (1 / 4 : ℝ) *
        (critProb (walkEvent (hexRect w m) (rectLeft w m) (rectRight w m) true)) ^ 2
      ≤ critProb A_L * critProb A_L := by nlinarith
    _ = critProb A_L * critProb A_R := by rw [hprob_eq]
    _ ≤ critProb (A_L ∩ A_R) := hfkg
    _ ≤ critProb (walkEvent R₂ (rectLeft (2 * w) m) (rectRight (2 * w) m) true) :=
      critProb_mono (rsw_bridges_inter_subset hw m)

/-- **Uniform RSW Bound for `8 : 1` Rectangles**: for every `m ≥ 1`, the critical left-to-right
crossing probability of `hexRect (8 * m) m` is at least `1 / 4194304`. -/
theorem critProb_hexRect_eight_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 / 4194304 : ℝ) ≤
      critProb (walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true) := by
  have h1 := critProb_hexRect_square_ge_half hm
  have h2 := critProb_hexRect_double_ge hm m
  have h4 := critProb_hexRect_double_ge (w := 2 * m) (by omega) m
  have h8 := critProb_hexRect_double_ge (w := 4 * m) (by omega) m
  rw [show 2 * (2 * m) = 4 * m by omega] at h4
  rw [show 2 * (4 * m) = 8 * m by omega] at h8
  have h2' : (1 / 16 : ℝ) ≤
      critProb (walkEvent (hexRect (2 * m) m) (rectLeft (2 * m) m) (rectRight (2 * m) m) true) := by
    nlinarith
  have h4' : (1 / 1024 : ℝ) ≤
      critProb (walkEvent (hexRect (4 * m) m) (rectLeft (4 * m) m) (rectRight (4 * m) m) true) := by
    nlinarith
  nlinarith

end RSWBounds

end ProbabilityTheory
