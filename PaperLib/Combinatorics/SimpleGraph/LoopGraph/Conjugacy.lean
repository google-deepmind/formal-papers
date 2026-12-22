module

public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.PrimitiveRoot

import Mathlib.Tactic.FinCases

/-!
# Commutation Criterion and Cyclically Reduced Conjugacy in $\pi(H)$

Develops the commutation criterion and cyclically reduced conjugacy structure in the fundamental
groupoid $\pi(H)$ of a loops-allowed graph `H`:

1. **Commutation criterion (`PaperLib.LoopGraph.Pi1.commute_iff`,
   `PaperLib.LoopGraph.Pi1.commute_eq_zpow_of_commute`,
   `PaperLib.LoopGraph.Pi1.zpow_eq_one_of_zpow_eq_of_not_commute`)**: two closed reduced walks in
   $\pi_1(H, v)$ commute iff one is trivial or their minimal-length primitive roots coincide up to
   inversion, handling order-$2$ self-loop torsion uniformly.
2. **Cyclically reduced conjugacy (`PaperLib.LoopGraph.conj_cyclicallyReduced_eq_length`,
   `PaperLib.LoopGraph.conj_cyclicallyReduced_structure`,
   `PaperLib.LoopGraph.zpow_conj_natAbs_le_of_eq`)**: conjugate cyclically reduced elements have
   equal length, solutions of `cu · Q' = Q' · cv` factor as `cu ^ n · p` for a strict prefix
   `p` of `cu`, and non-commutation bounds `n.natAbs` linearly.

## Main definitions

- No new public definitions; develops the conjugacy and centralizer theory of
  `PaperLib.LoopGraph.Pi1`, `PaperLib.LoopGraph.ReducedWalk`, and
  `PaperLib.LoopGraph.primitiveRoot`.

## Main results

- `PaperLib.LoopGraph.loop_conj_cases`: length-$1$ self-loop conjugacy dichotomy in $\pi(H)$.
- `PaperLib.LoopGraph.Pi1.commute_iff`, `PaperLib.LoopGraph.Pi1.commute_eq_zpow_of_commute`,
  `PaperLib.LoopGraph.Pi1.zpow_eq_one_of_zpow_eq_of_not_commute`: commutation criterion in
  $\pi_1(H, v)$ and centralizer power characterization.
- `PaperLib.LoopGraph.conj_cyclicallyReduced_eq_length`,
  `PaperLib.LoopGraph.conj_cyclicallyReduced_structure`: length equality and cyclic-prefix
  normal form for cyclically reduced conjugacy.
- `PaperLib.LoopGraph.zpow_conj_natAbs_le_of_eq`: linear exponent bound under non-commutation.

## References

- N. J. Fine and H. S. Wilf, *Uniqueness Theorems for Periodic Functions*, Proceedings of the
  American Mathematical Society (1965), doi:10.1090/s0002-9939-1965-0174934-9.
- J. R. Stallings, *Topology of finite graphs*, Inventiones mathematicae **71** (1983), 551–565,
  doi:10.1007/bf02095993.
- I. Kapovich and A. Myasnikov, *Stallings Foldings and Subgroups of Free Groups*, Journal of
  Algebra **248** (2002), 608–668, doi:10.1006/jabr.2001.9033.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer, 2001,
  doi:10.1007/978-3-642-61896-3.
- J.-P. Serre, *Trees*, Springer, 1980, doi:10.1007/978-3-642-61856-7.
* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace LoopGraph

section Commutation

variable {V : Type*} {H : LoopGraph V}

private lemma walk_of_pi1_eq_conj {x y : V} (s : ReducedWalk H x y) (c : Pi1 H y) :
    s.mul (c.mul s.inv) = ReducedWalk.ofWalk (s.walk.append (c.walk.append s.walk.reverse)) := by
  rw [ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_reverse,
    ReducedWalk.ofWalk_walk, ReducedWalk.ofWalk_walk]

private lemma mul_conj_cancel_left {u v : V} (p : ReducedWalk H u v) (z : Pi1 H v) :
    p.inv.mul ((p.mul (z.mul p.inv)).mul p) = z := by
  simp only [ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.mul_id]
  rw [← ReducedWalk.mul_assoc p.inv, ReducedWalk.inv_mul, ReducedWalk.id_mul]

private lemma mul_conj_cancel_right {u v : V} (p : ReducedWalk H u v) (z : Pi1 H u) :
    p.mul ((p.inv.mul (z.mul p)).mul p.inv) = z := by
  simp only [ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id]
  rw [← ReducedWalk.mul_assoc p, ReducedWalk.mul_inv, ReducedWalk.id_mul]

private lemma walk_length_one_eq_cons_nil {u : V} :
    ∀ (p : H.Walk u u), p.length = 1 → ∃ h : H.Adj u u, p = .cons h .nil
  | .nil, h => by simp at h
  | .cons h₀ .nil, _ => ⟨h₀, rfl⟩
  | .cons _ (.cons _ _), h => by simp at h

private lemma walk_two_le_eq_cons_m_concat {u v : V} :
    ∀ (p : H.Walk u v), 2 ≤ p.length →
      ∃ (a b : V) (ha : H.Adj u a) (m : H.Walk a b) (hlast : H.Adj b v),
        p = .cons ha (m.concat hlast)
  | .nil, h => by simp at h
  | .cons _ .nil, h => by simp at h
  | .cons ha (.cons hb c'), _ => by
    obtain ⟨b, m, hlast, hm⟩ := Walk.exists_cons_eq_concat hb c'
    exact ⟨_, b, ha, m, hlast, by rw [hm]⟩

private lemma not_two_le_of_loop_conj {yu yv : V} (ℓu : Pi1 H yu) (ℓv : Pi1 H yv)
    (hℓu : ℓu.walk.length = 1) (hℓv : ℓv.walk.length = 1) (Q : ReducedWalk H yu yv)
    (h2 : 2 ≤ Q.walk.length) (heq : ℓu.mul Q = Q.mul ℓv) : False := by
  obtain ⟨h₀, hw_u⟩ := walk_length_one_eq_cons_nil ℓu.walk hℓu
  obtain ⟨h₁, hw_v⟩ := walk_length_one_eq_cons_nil ℓv.walk hℓv
  obtain ⟨a, b, ha, m, hlast, hQ_eq⟩ := walk_two_le_eq_cons_m_concat Q.walk h2
  have hQ_red : (Walk.cons ha (m.concat hlast)).IsReduced := hQ_eq ▸ Q.isReduced
  by_cases hay : a = yu <;> by_cases hby : b = yv
  · subst hay; subst hby
    have hm_red : (m.concat hlast).IsReduced := by
      rw [← Walk.nil_append (m.concat hlast), ← Walk.cons_append] at hQ_red
      exact hQ_red.of_append_right
    have hL : (ℓu.mul Q).walk = m.concat hlast := by
      rw [ReducedWalk.walk_mul, hw_u, hQ_eq, Walk.cons_append, Walk.nil_append,
        Walk.reduce_cons_cancel h₀, Walk.reduce_eq_self_of_isReduced hm_red]
    have hR : (Q.mul ℓv).walk = Walk.cons ha m := by
      rw [ReducedWalk.walk_mul, hw_v, hQ_eq, Walk.concat_eq_append, Walk.cons_append,
        Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hhom := Walk.Homotopic.cancel_backtrack (.cons ha m) hlast .nil
      rw [Walk.append_nil] at hhom
      have hm_red' : (Walk.cons ha m).IsReduced := by
        rw [Walk.concat_eq_append, ← Walk.cons_append] at hQ_red
        exact hQ_red.of_append_left
      exact (Walk.eq_reduce_of_isReduced_of_homotopic hm_red' hhom.symm).symm
    cases m with
    | nil =>
      have hne := Walk.IsReduced.length_ne_two_closed hQ_red
      simp [Walk.concat_eq_append] at hne
    | @cons _ z _ hm₁ m' =>
      have hQ_pref : (Walk.cons ha (.cons hm₁ m')).IsReduced := by
        rw [Walk.concat_eq_append, ← Walk.cons_append] at hQ_red
        exact hQ_red.of_append_left
      have haz : a ≠ z := ((Walk.isReduced_cons_cons_iff ha hm₁ m').mp hQ_pref).1
      have hsnd := congrArg (fun x ↦ x.walk.snd) heq
      rw [hL, hR] at hsnd
      simp [Walk.concat_eq_append] at hsnd
      exact haz hsnd.symm
  · subst hay
    have hm_red : (m.concat hlast).IsReduced := by
      rw [← Walk.nil_append (m.concat hlast), ← Walk.cons_append] at hQ_red
      exact hQ_red.of_append_right
    have hL : (ℓu.mul Q).walk = m.concat hlast := by
      rw [ReducedWalk.walk_mul, hw_u, hQ_eq, Walk.cons_append, Walk.nil_append,
        Walk.reduce_cons_cancel h₀, Walk.reduce_eq_self_of_isReduced hm_red]
    have hR : (Q.mul ℓv).walk = Q.walk.concat h₁ := by
      rw [ReducedWalk.walk_mul, hw_v, Walk.concat_eq_append, Walk.reduce_eq_self_of_isReduced]
      refine Walk.isReduced_append_of_isReduced Q.isReduced (Walk.isReduced_cons_nil h₁)
        fun _ _ ↦ ?_
      rw [hQ_eq, ← Walk.concat_cons, Walk.penultimate_concat]
      simpa using hby
    have hlen := congrArg (fun x ↦ x.walk.length) heq
    rw [hL, hR, Walk.length_concat, hQ_eq, Walk.length_concat, Walk.length_cons,
      Walk.length_concat] at hlen
    omega
  · subst hby
    have hL : (ℓu.mul Q).walk = .cons h₀ Q.walk := by
      rw [ReducedWalk.walk_mul, hw_u, hQ_eq, Walk.cons_append, Walk.nil_append]
      rw [Walk.reduce_eq_self_of_isReduced
        ((Walk.isReduced_cons_cons_iff h₀ ha _).mpr ⟨fun h ↦ hay h.symm, hQ_red⟩), ← hQ_eq]
    have hR : (Q.mul ℓv).walk = Walk.cons ha m := by
      rw [ReducedWalk.walk_mul, hw_v, hQ_eq, Walk.concat_eq_append, Walk.cons_append,
        Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hhom := Walk.Homotopic.cancel_backtrack (.cons ha m) hlast .nil
      rw [Walk.append_nil] at hhom
      have hm_red : (Walk.cons ha m).IsReduced := by
        rw [Walk.concat_eq_append, ← Walk.cons_append] at hQ_red
        exact hQ_red.of_append_left
      exact (Walk.eq_reduce_of_isReduced_of_homotopic hm_red hhom.symm).symm
    have hlen := congrArg (fun x ↦ x.walk.length) heq
    rw [hL, hR, Walk.length_cons, hQ_eq, Walk.length_cons, Walk.length_concat,
      Walk.length_cons] at hlen
    omega
  · have hL : (ℓu.mul Q).walk = .cons h₀ Q.walk := by
      rw [ReducedWalk.walk_mul, hw_u, hQ_eq, Walk.cons_append, Walk.nil_append]
      rw [Walk.reduce_eq_self_of_isReduced
        ((Walk.isReduced_cons_cons_iff h₀ ha _).mpr ⟨fun h ↦ hay h.symm, hQ_red⟩), ← hQ_eq]
    have hR : (Q.mul ℓv).walk = Q.walk.concat h₁ := by
      rw [ReducedWalk.walk_mul, hw_v, Walk.concat_eq_append, Walk.reduce_eq_self_of_isReduced]
      refine Walk.isReduced_append_of_isReduced Q.isReduced (Walk.isReduced_cons_nil h₁)
        fun _ _ ↦ ?_
      rw [hQ_eq, ← Walk.concat_cons, Walk.penultimate_concat]
      simpa using hby
    have hsnd := congrArg (fun x ↦ x.walk.snd) heq
    rw [hL, hR, Walk.snd_cons, hQ_eq, Walk.concat_cons, Walk.snd_cons] at hsnd
    exact hay hsnd.symm

private lemma commute_length_one_loop {y : V} (ℓ C₂ : Pi1 H y) (hℓ : ℓ.walk.length = 1)
    (hC₂ : C₂ ≠ 1) (hcomm : ℓ * C₂ = C₂ * ℓ) : C₂ = ℓ := by
  obtain ⟨h₀, hw_u⟩ := walk_length_one_eq_cons_nil ℓ.walk hℓ
  match hw_c : C₂.walk with
  | .nil => exact (hC₂ (ReducedWalk.ext hw_c)).elim
  | .cons h₁ .nil => exact ReducedWalk.ext (by rw [hw_u, hw_c])
  | .cons _ (.cons _ _) =>
    exact (not_two_le_of_loop_conj ℓ ℓ hℓ hℓ C₂ (by simp [hw_c]) hcomm).elim

/-- Length-1 self-loop conjugacy dichotomy in $\pi(H)$: `ℓu · Q = Q · ℓv` forces `yu = yv`,
`ℓv = ℓu`, and `Q ∈ {1, ℓu}` up to basepoint transport. -/
theorem loop_conj_cases {yu yv : V} (ℓu : Pi1 H yu) (ℓv : Pi1 H yv)
    (hℓu : ℓu.walk.length = 1) (hℓv : ℓv.walk.length = 1) (Q : ReducedWalk H yu yv)
    (heq : ℓu.mul Q = Q.mul ℓv) :
    ∃ h : yu = yv, ℓv = h ▸ ℓu ∧ (Q = h ▸ (1 : Pi1 H yu) ∨ Q = h ▸ ℓu) := by
  obtain ⟨h₀, hw_u⟩ := walk_length_one_eq_cons_nil ℓu.walk hℓu
  obtain ⟨h₁, hw_v⟩ := walk_length_one_eq_cons_nil ℓv.walk hℓv
  cases hQw : Q.walk with
  | nil =>
    exact ⟨rfl, ReducedWalk.ext (by rw [hw_u, hw_v]), Or.inl (ReducedWalk.ext hQw)⟩
  | cons hq q' =>
    cases q' with
    | nil =>
      by_cases hy : yu = yv
      · subst hy
        exact ⟨rfl, ReducedWalk.ext (by rw [hw_u, hw_v]),
          Or.inr (ReducedWalk.ext (by rw [hQw, hw_u]))⟩
      · exfalso
        have hL : (ℓu.mul Q).walk = .cons h₀ (.cons hq .nil) := by
          rw [ReducedWalk.walk_mul, hw_u, hQw, Walk.cons_append, Walk.nil_append,
            Walk.reduce_cons_of_ne h₀ hq (Walk.isReduced_cons_nil hq) hy]
        have hR : (Q.mul ℓv).walk = .cons hq (.cons h₁ .nil) := by
          rw [ReducedWalk.walk_mul, hQw, hw_v, Walk.cons_append, Walk.nil_append,
            Walk.reduce_cons_of_ne hq h₁ (Walk.isReduced_cons_nil h₁) hy]
        have hsnd := congrArg (fun x : ReducedWalk H yu yv ↦ x.walk.snd) heq
        rw [hL, hR] at hsnd; exact hy hsnd
    | cons _ _ =>
      exact (not_two_le_of_loop_conj ℓu ℓv hℓu hℓv Q (by simp [hQw]) heq).elim

private lemma commute_cyclicallyReduced_eq_zpow :
    ∀ n : ℕ, ∀ {y : V} {c₁ C₂ : Pi1 H y},
      c₁.walk.IsCyclicallyReduced → 2 ≤ c₁.walk.length → C₂.walk.length ≤ n →
        c₁ * C₂ = C₂ * c₁ → ∃ z : ℤ, C₂ = primitiveRoot c₁ ^ z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y c₁ C₂ hc₁_cy hc₁_two hlen hcomm
    by_cases hC₂_0 : C₂ = 1
    · subst hC₂_0; exact ⟨0, by simp⟩
    obtain ⟨x₁, k, c', w', hc₁_w₁, hC₂_w₁, hred₁, hmul₁⟩ := c₁.exists_mul_decomp C₂
    obtain ⟨x₂, m, w'', c'', hC₂_w₂, hc₁_w₂, _, hmul₂⟩ := C₂.exists_mul_decomp c₁
    have hmul_eq : c'.reverse.append w' = w''.reverse.append c'' := by
      rw [← hmul₁, ← hmul₂]; exact congrArg ReducedWalk.walk hcomm
    have hlen_mul : c'.length + w'.length = w''.length + c''.length := by
      simpa [Walk.length_append, Walk.length_reverse] using congrArg Walk.length hmul_eq
    have hlen_c₁ : c'.length + k.length = m.length + c''.length := by
      have h1 := congrArg Walk.length hc₁_w₁; have h2 := congrArg Walk.length hc₁_w₂
      simp only [Walk.length_append, Walk.length_reverse] at h1 h2; omega
    have hlen_C₂ : k.length + w'.length = w''.length + m.length := by
      have h1 := congrArg Walk.length hC₂_w₁; have h2 := congrArg Walk.length hC₂_w₂
      simp only [Walk.length_append, Walk.length_reverse] at h1 h2; omega
    have hk_eq_m : k.length = m.length := by omega
    have hw_eq : w'.length = w''.length := by omega
    have hc₁_ne1 : c₁ ≠ 1 := by rintro rfl; simp at hc₁_two
    obtain ⟨p₁, _, hc₁_prim⟩ := exists_pow_primitiveRoot hc₁_ne1
    by_cases hk0 : k.length = 0
    · cases k with
      | cons _ _ => simp at hk0
      | nil =>
        cases m with
        | cons _ _ => simp at hk_eq_m
        | nil =>
          simp only [Walk.reverse_nil, Walk.append_nil, Walk.nil_append]
            at hc₁_w₁ hC₂_w₁ hC₂_w₂ hc₁_w₂
          have hraw : c₁.walk.append C₂.walk = C₂.walk.append c₁.walk := by
            calc c₁.walk.append C₂.walk
              _ = c'.reverse.append w' := by rw [hc₁_w₁, hC₂_w₁]
              _ = w''.reverse.append c'' := hmul_eq
              _ = C₂.walk.append c₁.walk := by rw [← hC₂_w₂, ← hc₁_w₂]
          have hc₁_nil : c₁.walk ≠ .nil := fun h ↦ by simp [h] at hc₁_two
          have hC₂_nil : C₂.walk ≠ .nil := fun h ↦ hC₂_0 (ReducedWalk.ext h)
          obtain ⟨d, a, b, ha, _, hd_c₁, hd_C₂⟩ := Walk.lyndon_schutzenberger hc₁_nil hC₂_nil hraw
          have hd_cy : d.IsCyclicallyReduced :=
            Walk.isCyclicallyReduced_of_pow (fun h ↦ by
              have : d.length = 0 := by rw [h]; rfl
              have hln := congrArg Walk.length hd_c₁
              rw [Walk.length_pow, this, mul_zero] at hln; omega) ha (hd_c₁ ▸ hc₁_cy)
          let D : Pi1 H y := ReducedWalk.mk hd_cy.1
          have hDw : D = ReducedWalk.ofWalk d := (ReducedWalk.ofWalk_walk D).symm
          have hc₁_D : c₁ = D ^ a := ReducedWalk.ext <| by
            rw [hDw, Walk.ReducedWalk.ofWalk_pow_eq_pow hd_cy a, hd_c₁]
          have hC₂_D : C₂ = D ^ b := ReducedWalk.ext <| by
            rw [hDw, Walk.ReducedWalk.ofWalk_pow_eq_pow hd_cy b, hd_C₂]
          obtain ⟨t, _, hD_pow⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hc₁_ne1 ha hc₁_D
          exact ⟨(t * b : ℕ), by rw [hC₂_D, hD_pow, ← pow_mul, zpow_natCast]⟩
    · by_cases hc'0 : c'.length = 0
      · cases c' with
        | cons _ _ => simp at hc'0
        | nil =>
          simp only [Walk.reverse_nil, Walk.nil_append] at hc₁_w₁ hmul₁
          have hk_eq : k = c₁.walk.reverse := by
            simpa using (congrArg Walk.reverse hc₁_w₁).symm
          subst hk_eq
          let W' : Pi1 H y := ReducedWalk.mk (by simpa using hred₁)
          have hC₂_decomp : C₂ = c₁⁻¹ * W' := ReducedWalk.ext <| by
            rw [Pi1.walk_mul, Pi1.walk_inv]
            change C₂.walk = (c₁.walk.reverse.append w').reduce
            rw [← hC₂_w₁, Walk.reduce_eq_self_of_isReduced C₂.isReduced]
          have hw'_lt : W'.walk.length < C₂.walk.length := by
            change w'.length < C₂.walk.length
            rw [hC₂_w₁, Walk.length_append, Walk.length_reverse]; omega
          have hW'_comm : c₁ * W' = W' * c₁ := by
            have h1 : c₁ * (c₁⁻¹ * W') = (c₁⁻¹ * W') * c₁ := hC₂_decomp ▸ hcomm
            have h2 : W' = c₁⁻¹ * W' * c₁ := by simpa [mul_assoc] using h1
            calc c₁ * W' = c₁ * (c₁⁻¹ * W' * c₁) := congrArg (c₁ * ·) h2
              _ = W' * c₁ := by simp [← mul_assoc]
          obtain ⟨z, hz⟩ :=
            ih W'.walk.length (lt_of_lt_of_le hw'_lt hlen) hc₁_cy hc₁_two le_rfl hW'_comm
          refine ⟨z - p₁, ?_⟩
          conv_lhs => rw [hC₂_decomp, hc₁_prim, hz]
          rw [← zpow_natCast, ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg]
      · by_cases hw'0 : w'.length = 0
        · cases w' with
          | cons _ _ => simp at hw'0
          | nil =>
            cases w'' with
            | cons _ _ => simp at hw_eq
            | nil =>
              simp only [Walk.append_nil, Walk.reverse_nil, Walk.nil_append]
                at hC₂_w₁ hC₂_w₂ hmul_eq
              subst hmul_eq
              have hm_eq : m = C₂.walk.reverse := by
                simpa using (congrArg Walk.reverse hC₂_w₂).symm
              obtain rfl : k = C₂.walk := hC₂_w₁.symm
              subst hm_eq
              have hraw : c'.reverse.append C₂.walk.reverse =
                  C₂.walk.reverse.append c'.reverse := by
                rw [← hC₂_w₁]; exact hc₁_w₁.symm.trans hc₁_w₂
              have hc'r_nil : c'.reverse ≠ .nil := fun h ↦
                hc'0 <| by simpa using congrArg Walk.length h
              have hC₂r_nil : C₂.walk.reverse ≠ .nil := fun h ↦ hC₂_0 <| ReducedWalk.ext <| by
                simpa using congrArg Walk.reverse h
              obtain ⟨d, a, b, ha, hb, hd_c', hd_C₂i⟩ :=
                Walk.lyndon_schutzenberger hc'r_nil hC₂r_nil hraw
              have hc₁_pow : c₁.walk = d.pow (a + b) := by
                rw [hc₁_w₁, hd_c', hd_C₂i, Walk.pow_add]
              have hd_cy : d.IsCyclicallyReduced :=
                Walk.isCyclicallyReduced_of_pow (fun h ↦ by
                  have hln := congrArg Walk.length hc₁_pow
                  rw [Walk.length_pow, h, Walk.length_nil, mul_zero] at hln; omega)
                  (by omega) (hc₁_pow ▸ hc₁_cy)
              let D : Pi1 H y := ReducedWalk.mk hd_cy.1
              have hDw : D = ReducedWalk.ofWalk d := (ReducedWalk.ofWalk_walk D).symm
              have hc₁_D : c₁ = D ^ (a + b) := ReducedWalk.ext <| by
                rw [hDw, Walk.ReducedWalk.ofWalk_pow_eq_pow hd_cy (a + b), hc₁_pow]
              have hC₂i_D : C₂⁻¹ = D ^ b := ReducedWalk.ext <| by
                rw [hDw, Walk.ReducedWalk.ofWalk_pow_eq_pow hd_cy b, Pi1.walk_inv, hd_C₂i]
              obtain ⟨t, _, hD_pow⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hc₁_ne1 (by omega) hc₁_D
              exact ⟨-((t * b : ℕ) : ℤ), by
                rw [← inv_inv C₂, hC₂i_D, hD_pow, ← pow_mul, zpow_neg, zpow_natCast]⟩
        · exfalso
          have hk_pos : 0 < k.length := Nat.pos_of_ne_zero hk0
          have hc'_pos : 0 < c'.length := Nat.pos_of_ne_zero hc'0
          have hw''_pos : 0 < w''.length := Nat.pos_of_ne_zero (by omega)
          have hk_nil : ¬k.Nil := by cases k with | nil => simp at hk_pos | cons _ _ => simp
          have hc'_nil : ¬c'.reverse.Nil := by
            cases hcr' : c'.reverse with
            | nil => have := congrArg Walk.length hcr'; simp at this; omega
            | cons _ _ => simp
          have hw''_nil : ¬w''.reverse.Nil := by
            cases hwr' : w''.reverse with
            | nil => have := congrArg Walk.length hwr'; simp at this; omega
            | cons _ _ => simp
          have hsnd₁ : c₁.walk.snd = c'.reverse.snd := by
            rw [hc₁_w₁]; exact Walk.snd_append_of_not_nil hc'_nil _
          have hsnd₂ : c'.reverse.snd = w''.reverse.snd := by
            have := congrArg Walk.snd hmul_eq
            rwa [Walk.snd_append_of_not_nil hc'_nil, Walk.snd_append_of_not_nil hw''_nil] at this
          have hsnd₃ : w''.reverse.snd = C₂.walk.snd := by
            rw [hC₂_w₂]; exact (Walk.snd_append_of_not_nil hw''_nil _).symm
          have hsnd₄ : C₂.walk.snd = k.snd := by
            rw [hC₂_w₁]; exact Walk.snd_append_of_not_nil hk_nil _
          have hpen : c₁.walk.penultimate = k.snd := by
            rw [hc₁_w₁, Walk.penultimate_append_of_not_nil c'.reverse (by
              cases hkr : k.reverse with
              | nil => have := congrArg Walk.length hkr; simp at this; omega
              | cons _ _ => simp)]
            simp
          rcases ((Walk.isCyclicallyReduced_iff_nil_or_two_le c₁.walk).mp hc₁_cy).2
            with hnil | ⟨_, hne⟩
          · simp [hnil] at hc₁_two
          · exact hne (hsnd₁.trans (hsnd₂.trans (hsnd₃.trans (hsnd₄.trans hpen.symm))))

/-- **Commutation Criterion** in $\pi_1(H, v)$: two closed reduced walks `C₁, C₂` commute iff one
is trivial or they share the same (or inverse) minimal-length primitive roots. -/
theorem Pi1.commute_iff {v : V} (C₁ C₂ : Pi1 H v) :
    C₁ * C₂ = C₂ * C₁ ↔
      C₁ = 1 ∨ C₂ = 1 ∨
        primitiveRoot C₁ = primitiveRoot C₂ ∨
        primitiveRoot C₁ = (primitiveRoot C₂)⁻¹ := by
  constructor
  · intro hcomm
    by_cases h1 : C₁ = 1
    · exact Or.inl h1
    by_cases h2 : C₂ = 1
    · exact Or.inr (Or.inl h2)
    right; right
    let s := ReducedWalk.mk (Walk.reducedCoreStem_isReduced C₁.isReduced)
    let c₁ : Pi1 H (C₁.walk.reducedCoreVertex C₁.isReduced) :=
      ReducedWalk.mk (Walk.reducedCore_isReducedCore C₁.isReduced).1
    let C₂' : Pi1 H (C₁.walk.reducedCoreVertex C₁.isReduced) := s.inv.mul (C₂.mul s)
    have hC₁_eq : C₁ = s.mul (c₁.mul s.inv) := ReducedWalk.ext <| by
      rw [walk_of_pi1_eq_conj, ReducedWalk.walk_ofWalk]
      dsimp only [s, c₁]
      rw [ReducedWalk.walk_mk, ReducedWalk.walk_mk, ← Walk.eq_reducedCore_decomp C₁.isReduced,
        Walk.reduce_eq_self_of_isReduced C₁.isReduced]
    have hc₁_eq : c₁ = s.inv.mul (C₁.mul s) := by
      calc c₁ = s.inv.mul ((s.mul (c₁.mul s.inv)).mul s) := (mul_conj_cancel_left s c₁).symm
        _ = s.inv.mul (C₁.mul s) := by rw [← hC₁_eq]
    have hc₁_ne : c₁ ≠ 1 := fun h0 ↦ h1 <| by
      rw [hC₁_eq, h0]; simp [Pi1.one_eq]
    have hC₂'_ne : C₂' ≠ 1 := fun h0 ↦ h2 <| by
      rw [← mul_conj_cancel_right s C₂]; change s.mul (C₂'.mul s.inv) = 1
      rw [h0]; simp [Pi1.one_eq]
    have hcomm' : c₁ * C₂' = C₂' * c₁ := by
      calc c₁ * C₂'
        _ = (s.inv.mul (C₁.mul s)).mul (s.inv.mul (C₂.mul s)) := by rw [hc₁_eq, Pi1.mul_eq]
        _ = s.inv.mul ((C₁.mul (s.mul s.inv)).mul (C₂.mul s)) := by
            simp only [ReducedWalk.mul_assoc]
        _ = s.inv.mul ((C₁.mul C₂).mul s) := by
            simp only [ReducedWalk.mul_inv, ReducedWalk.mul_id, ReducedWalk.mul_assoc]
        _ = s.inv.mul ((C₂.mul C₁).mul s) := by rw [← Pi1.mul_eq, hcomm, Pi1.mul_eq]
        _ = (s.inv.mul (C₂.mul s)).mul (s.inv.mul (C₁.mul s)) := by
            simp only [ReducedWalk.mul_assoc, ← ReducedWalk.mul_assoc s s.inv, ReducedWalk.mul_inv,
              ReducedWalk.id_mul]
        _ = C₂' * c₁ := by rw [← hc₁_eq, Pi1.mul_eq]
    have hprim_rel : (primitiveRoot c₁ = primitiveRoot C₂' ∨
        primitiveRoot c₁ = (primitiveRoot C₂')⁻¹) →
        primitiveRoot C₁ = primitiveRoot C₂ ∨
        primitiveRoot C₁ = (primitiveRoot C₂)⁻¹ := by
      have hp1 : primitiveRoot c₁ = s.inv.mul ((primitiveRoot C₁).mul s) := by
        rw [hc₁_eq]; simpa using primitiveRoot_conj s.inv h1
      have hp2 : primitiveRoot C₂' = s.inv.mul ((primitiveRoot C₂).mul s) := by
        simpa [C₂'] using primitiveRoot_conj s.inv h2
      rintro (he | he)
      · left; rw [← mul_conj_cancel_right s (primitiveRoot C₁),
          ← hp1, he, hp2, mul_conj_cancel_right]
      · right; rw [← mul_conj_cancel_right s (primitiveRoot C₁), ← hp1, he, hp2]
        have hinv : (s.inv.mul ((primitiveRoot C₂).mul s))⁻¹ =
            s.inv.mul ((primitiveRoot C₂)⁻¹.mul s) := by
          simp [Pi1.inv_eq, ReducedWalk.inv_mul_rev, ReducedWalk.mul_assoc]
        rw [hinv, mul_conj_cancel_right]
    apply hprim_rel
    rcases Walk.core_length_one_or_two_le h1 with hc1 | hc2
    · have hc1' : c₁.walk.length = 1 := hc1
      exact Or.inl
        (congrArg primitiveRoot (commute_length_one_loop c₁ C₂' hc1' hC₂'_ne hcomm').symm)
    · have hc2' : 2 ≤ c₁.walk.length := hc2
      have hc₁_cy : c₁.walk.IsCyclicallyReduced :=
        (Walk.reducedCore_isReducedCore C₁.isReduced).isCyclicallyReduced_of_two_le hc2'
      obtain ⟨z, hz⟩ :=
        commute_cyclicallyReduced_eq_zpow C₂'.walk.length hc₁_cy hc2' le_rfl hcomm'
      have hz_ne : z ≠ 0 := fun h0 ↦ hC₂'_ne (by rw [hz, h0, zpow_zero])
      have hc₁_core_two : 2 ≤ (c₁.walk.reducedCore c₁.isReduced).length := by
        have huniq := Walk.reducedCore_decomp_unique c₁.isReduced
          (Walk.reducedCore_isReducedCore C₁.isReduced)
          (show c₁.walk = (.nil : H.Walk _ _).append (c₁.walk.append (.nil : H.Walk _ _).reverse)
            by simp)
        have hl := congrArg (fun d : Σ w, H.Walk _ w × H.Walk w w ↦ d.2.2.length) huniq
        dsimp only at hl; rw [← hl]; exact hc2'
      let R₁ := primitiveRoot c₁
      have hR₁_two : 2 ≤ (R₁.walk.reducedCore R₁.isReduced).length :=
        core_two_le_primitiveRoot hc₁_core_two
      have hR₁_prim : IsPrimitiveRoot R₁ R₁ := by
        refine ⟨⟨1, le_rfl, (pow_one R₁).symm⟩, fun R' ⟨k', hk', heq⟩ ↦ ?_⟩
        obtain ⟨m, _, hCm⟩ := exists_pow_primitiveRoot hc₁_ne
        dsimp only [R₁] at heq ⊢
        rw [heq, ← pow_mul] at hCm
        exact (isPrimitiveRoot_primitiveRoot hc₁_ne).2 R' ⟨k' * m, Nat.mul_pos hk' (by omega), hCm⟩
      have hprimC₂' := primitiveRoot_zpow_of_two_le hR₁_two hR₁_prim hz_ne
      rw [← hz] at hprimC₂'; rw [hprimC₂']
      split_ifs <;> [exact Or.inl rfl; exact Or.inr (inv_inv R₁).symm]
  · rintro (rfl | rfl | heq | heq)
    · simp
    · simp
    · by_cases h1 : C₁ = 1
      · subst h1; simp
      by_cases h2 : C₂ = 1
      · subst h2; simp
      obtain ⟨a, _, ha⟩ := exists_pow_primitiveRoot h1
      obtain ⟨b, _, hb⟩ := exists_pow_primitiveRoot h2
      rw [← heq] at hb
      rw [ha, hb, ← pow_add, ← pow_add, Nat.add_comm]
    · by_cases h1 : C₁ = 1
      · subst h1; simp
      by_cases h2 : C₂ = 1
      · subst h2; simp
      obtain ⟨a, _, ha⟩ := exists_pow_primitiveRoot h1
      obtain ⟨b, _, hb⟩ := exists_pow_primitiveRoot h2
      have hb' : primitiveRoot C₂ = (primitiveRoot C₁)⁻¹ := by rw [heq, inv_inv]
      rw [hb', inv_pow] at hb
      have hinv : C₂ = (primitiveRoot C₁) ^ (-(b : ℤ)) := by
        rw [hb, zpow_neg, zpow_natCast]
      have ha' : C₁ = (primitiveRoot C₁) ^ (a : ℤ) := by rw [zpow_natCast]; exact ha
      rw [ha', hinv, ← zpow_add, ← zpow_add, add_comm]

/-- If `C₁ ≠ 1` commutes with `C₂` in $\pi_1(H, v)$, then `C₂` is an integer power of
`primitiveRoot C₁`. -/
theorem Pi1.commute_eq_zpow_of_commute {v : V} {C₁ C₂ : Pi1 H v} (hC₁ : C₁ ≠ 1)
    (hcomm : C₁ * C₂ = C₂ * C₁) : ∃ z : ℤ, C₂ = primitiveRoot C₁ ^ z := by
  rcases (Pi1.commute_iff C₁ C₂).mp hcomm with rfl | rfl | heq | heq
  · exact (hC₁ rfl).elim
  · exact ⟨0, by simp⟩
  · by_cases h2 : C₂ = 1
    · subst h2; exact ⟨0, by simp⟩
    obtain ⟨b, _, hb⟩ := exists_pow_primitiveRoot h2
    exact ⟨b, by rw [hb, ← heq, zpow_natCast]⟩
  · by_cases h2 : C₂ = 1
    · subst h2; exact ⟨0, by simp⟩
    obtain ⟨b, _, hb⟩ := exists_pow_primitiveRoot h2
    have hb' : primitiveRoot C₂ = (primitiveRoot C₁)⁻¹ := by rw [heq, inv_inv]
    exact ⟨-(b : ℤ), by rw [hb, hb', inv_pow, zpow_neg, zpow_natCast]⟩

/-- If `C₁` and `C₂` do not commute in $\pi_1(H, v)`, the only shared power of their primitive
roots is the identity `1` (handling order-$2$ loop torsion uniformly). -/
theorem Pi1.zpow_eq_one_of_zpow_eq_of_not_commute {v : V} {C₁ C₂ : Pi1 H v}
    (hnc : C₁ * C₂ ≠ C₂ * C₁) {z₁ z₂ : ℤ}
    (heq : primitiveRoot C₁ ^ z₁ = primitiveRoot C₂ ^ z₂) :
    primitiveRoot C₁ ^ z₁ = 1 := by
  by_contra hz1
  have hz2 : primitiveRoot C₂ ^ z₂ ≠ 1 := heq ▸ hz1
  have hC₁ : C₁ ≠ 1 := by rintro rfl; simp at hz1
  have hC₂ : C₂ ≠ 1 := by rintro rfl; simp at hz2
  have hp := congrArg primitiveRoot heq
  rw [primitiveRoot_zpow_of_ne_one hC₁ hz1, primitiveRoot_zpow_of_ne_one hC₂ hz2] at hp
  apply hnc
  rw [Pi1.commute_iff]
  right; right
  split_ifs at hp
  · exact Or.inl hp
  · exact Or.inr hp
  · exact Or.inr (by rw [← hp, inv_inv])
  · exact Or.inl (inv_inj.mp hp)

end Commutation

section ConjugacyStructure

variable {V : Type*} {H : LoopGraph V}

/-- Two cyclically reduced elements of `π₁` that are conjugate in `π(H)` have the same reduced
walk length. -/
theorem conj_cyclicallyReduced_eq_length {yu yv : V} {cu : Pi1 H yu} {cv : Pi1 H yv}
    (hcu : cu.walk.IsCyclicallyReduced) (hcv : cv.walk.IsCyclicallyReduced)
    {Q' : ReducedWalk H yu yv} (heq : cu.mul Q' = Q'.mul cv) :
    cu.walk.length = cv.walk.length := by
  have hle : ∀ {x y : V} (a : Pi1 H x) (b : Pi1 H y) (p : ReducedWalk H x y),
      a.walk.IsCyclicallyReduced → b.walk.IsCyclicallyReduced → a.mul p = p.mul b →
      b.walk.length ≤ a.walk.length := fun {x y} a b p ha hb hconj ↦ by
    have hcv_conj : b = p.inv.mul (a.mul p) := by
      rw [hconj, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]
    let k := 2 * p.walk.length + 1
    have hpow : (b ^ k).walk.length = k * b.walk.length := by
      conv_lhs => rw [← ReducedWalk.ofWalk_walk b]
      rw [Walk.ReducedWalk.ofWalk_pow_eq_pow hb k, Walk.length_pow]
    have hapow : (a ^ k).walk.length = k * a.walk.length := by
      conv_lhs => rw [← ReducedWalk.ofWalk_walk a]
      rw [Walk.ReducedWalk.ofWalk_pow_eq_pow ha k, Walk.length_pow]
    have hcp := Pi1.conj_pow p.inv a k
    simp only [ReducedWalk.inv_inv] at hcp
    rw [← hcv_conj] at hcp
    have hmul_le : (b ^ k).walk.length ≤ k * a.walk.length + 2 * p.walk.length := by
      rw [hcp]
      have h1 := ReducedWalk.length_mul_le p.inv ((a ^ k).mul p)
      have h2 := ReducedWalk.length_mul_le (a ^ k) p
      rw [ReducedWalk.walk_inv, Walk.length_reverse] at h1
      rw [hapow] at h2
      omega
    rw [hpow] at hmul_le
    by_contra hlt
    have hge : k * (a.walk.length + 1) ≤ k * b.walk.length :=
      Nat.mul_le_mul_left k (Nat.lt_of_not_ge hlt)
    rw [Nat.mul_add, mul_one] at hge
    dsimp only [k] at hge hmul_le
    omega
  have hle₁ := hle cu cv Q' hcu hcv heq
  have hconj_sym : cv.mul Q'.inv = Q'.inv.mul cu := by
    have h1 := congrArg (fun z ↦ Q'.inv.mul (z.mul Q'.inv)) heq
    rw [ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id,
      ← ReducedWalk.mul_assoc, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul,
      ReducedWalk.id_mul] at h1
    exact h1.symm
  exact le_antisymm (hle cv cu Q'.inv hcv hcu hconj_sym) hle₁

private lemma conj_cyclicallyReduced_no_cancel_step {yu yv : V} {c₁ : Pi1 H yu} {c₂ : Pi1 H yv}
    (hc₁ : c₁.walk.IsCyclicallyReduced) (hlen : c₁.walk.length = c₂.walk.length)
    (h2 : 2 ≤ c₁.walk.length) {Q' : ReducedWalk H yu yv} (hsnd : Q'.walk.snd = c₁.walk.snd)
    (heq : c₁.mul Q' = Q'.mul c₂) :
    (c₁.mul Q').walk = c₁.walk.append Q'.walk ∧ (Q'.mul c₂).walk = Q'.walk.append c₂.walk := by
  have hne : c₁.walk.snd ≠ c₁.walk.penultimate :=
    (((Walk.isCyclicallyReduced_iff_nil_or_two_le c₁.walk).mp hc₁).2.resolve_left
      fun h0 ↦ by simp [h0] at h2).2
  have hredL : (c₁.walk.append Q'.walk).IsReduced := by
    refine Walk.isReduced_append_of_isReduced c₁.isReduced Q'.isReduced fun _ _ ↦ ?_
    rw [hsnd]; exact hne.symm
  have hLw : (c₁.mul Q').walk = c₁.walk.append Q'.walk := by
    rw [ReducedWalk.walk_mul, Walk.reduce_eq_self_of_isReduced hredL]
  have hRw_len : (Q'.mul c₂).walk.length = Q'.walk.length + c₂.walk.length := by
    rw [← heq, hLw, Walk.length_append, hlen, Nat.add_comm]
  have hR_red : (Q'.walk.append c₂.walk).IsReduced := by
    by_contra hnr
    have hlt := Walk.length_reduce_lt_of_not_isReduced hnr
    rw [Walk.length_append, ← ReducedWalk.walk_mul Q' c₂] at hlt
    omega
  exact ⟨hLw, by rw [ReducedWalk.walk_mul, Walk.reduce_eq_self_of_isReduced hR_red]⟩

private lemma eqRec_splitAt_walk {yu yv : V} {c : H.Walk yu yu} (hc : c.IsReduced)
    {k : ℕ} {q : H.Walk yu yv} {r : H.Walk yv yu}
    (hsp : c.splitAt k = ⟨yv, q, r⟩) (h1 : (c.splitAt k).1 = yv) :
    (h1 ▸ ReducedWalk.mk (hc.splitAt_fst k)).walk = q := by
  have hg : ∀ (s : Σ w : V, H.Walk yu w × H.Walk w yu) (hs : s.2.1.IsReduced)
      (_he : s = ⟨yv, q, r⟩) (h' : s.1 = yv),
      (h' ▸ ReducedWalk.mk hs).walk = q := by
    rintro ⟨_, _, _⟩ hs he h'; cases he; rfl
  exact hg (c.splitAt k) (hc.splitAt_fst k) hsp h1

private lemma conj_cyclicallyReduced_structure_aux :
    ∀ m : ℕ, ∀ {yu yv : V} {cu : Pi1 H yu} {cv : Pi1 H yv},
      cu.walk.IsCyclicallyReduced → cv.walk.IsCyclicallyReduced →
      2 ≤ cu.walk.length → ∀ {Q' : ReducedWalk H yu yv},
      Q'.walk.length ≤ m → cu.mul Q' = Q'.mul cv →
      ∃ (n : ℤ) (k : ℕ) (hk : (cu.walk.splitAt k).1 = yv),
        k < cu.walk.length ∧
        Q' = (cu ^ n).mul (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro yu yv cu cv hcu hcv h2 Q' hQm heq
    have hlen_eq : cu.walk.length = cv.walk.length := conj_cyclicallyReduced_eq_length hcu hcv heq
    by_cases hQ0 : Q'.walk.length = 0
    · cases hQw : Q'.walk with
      | cons _ _ => simp [hQw] at hQ0
      | nil =>
        have hQ1 : Q' = 1 := ReducedWalk.ext hQw
        refine ⟨0, 0, by simp, by omega, ?_⟩
        rw [hQ1, zpow_zero, Pi1.one_eq, ReducedWalk.id_mul]
        exact ReducedWalk.ext (eqRec_splitAt_walk cu.isReduced (Walk.splitAt_zero cu.walk) _).symm
    · have hQne : ¬Q'.walk.Nil := by
        cases hQw : Q'.walk with
        | nil => simp [hQw] at hQ0
        | cons _ _ => simp
      have hcnil : ¬cu.walk.Nil := by
        cases hcw : cu.walk with
        | nil => simp [hcw] at h2
        | cons _ _ => simp
      by_cases hsnd₁ : Q'.walk.snd = cu.walk.snd
      · obtain ⟨hL, hR⟩ := conj_cyclicallyReduced_no_cancel_step hcu hlen_eq h2 hsnd₁ heq
        have hraw : cu.walk.append Q'.walk = Q'.walk.append cv.walk := by rw [← hL, ← hR, heq]
        by_cases hlt : Q'.walk.length < cu.walk.length
        · obtain ⟨r, hcu_eq, _⟩ := Walk.append_eq_append_iff_le (Nat.le_of_lt hlt) hraw.symm
          have hsp := Walk.splitAt_eq_of_append Q'.walk r
          rw [← hcu_eq] at hsp
          have hsp1 : (cu.walk.splitAt Q'.walk.length).1 = yv := by rw [hsp]
          refine ⟨0, Q'.walk.length, hsp1, hlt, ?_⟩
          rw [zpow_zero, Pi1.one_eq, ReducedWalk.id_mul]
          exact ReducedWalk.ext (eqRec_splitAt_walk cu.isReduced hsp hsp1).symm
        · obtain ⟨r, hQ_eq, _⟩ := Walk.append_eq_append_iff_le (Nat.le_of_not_lt hlt) hraw
          have hr_red : r.IsReduced := (hQ_eq ▸ Q'.isReduced).of_append_right
          let R : ReducedWalk H yu yv := ReducedWalk.mk hr_red
          have hQR : Q' = cu.mul R := ReducedWalk.ext <| by
            rw [ReducedWalk.walk_mul]
            change Q'.walk = (cu.walk.append r).reduce
            rw [← hQ_eq, Walk.reduce_eq_self_of_isReduced Q'.isReduced]
          have hR_len : R.walk.length < Q'.walk.length := by
            change r.length < Q'.walk.length
            have := congrArg Walk.length hQ_eq; rw [Walk.length_append] at this; omega
          have hReq : cu.mul R = R.mul cv := by
            calc cu.mul R
              _ = (cu.inv.mul cu).mul (cu.mul R) := by rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
              _ = cu.inv.mul (cu.mul (cu.mul R)) := ReducedWalk.mul_assoc _ _ _
              _ = cu.inv.mul ((cu.mul R).mul cv) := by rw [← hQR, heq]
              _ = cu.inv.mul (cu.mul (R.mul cv)) := by rw [ReducedWalk.mul_assoc]
              _ = (cu.inv.mul cu).mul (R.mul cv) := (ReducedWalk.mul_assoc _ _ _).symm
              _ = R.mul cv := by rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
          obtain ⟨n, k, hk, hkl, hR_form⟩ :=
            ih R.walk.length (lt_of_lt_of_le hR_len hQm) hcu hcv h2 le_rfl hReq
          refine ⟨n + 1, k, hk, hkl, ?_⟩
          rw [hQR, hR_form, ← ReducedWalk.mul_assoc, show cu.mul (cu ^ n : Pi1 H yu) =
              cu ^ (n + 1) by
            nth_rw 1 [← zpow_one cu]
            rw [← Pi1.mul_eq, ← zpow_add, add_comm 1 n]]
      · by_cases hsnd₂ : Q'.walk.snd = cu.walk.penultimate
        · have heq_inv : cu.inv.mul Q' = Q'.mul cv.inv := by
            calc cu.inv.mul Q'
              _ = cu.inv.mul ((Q'.mul cv).mul cv.inv) := by
                  rw [ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id]
              _ = cu.inv.mul ((cu.mul Q').mul cv.inv) := by rw [heq]
              _ = (cu.inv.mul cu).mul (Q'.mul cv.inv) := by
                  rw [ReducedWalk.mul_assoc cu Q' cv.inv, ← ReducedWalk.mul_assoc]
              _ = Q'.mul cv.inv := by rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
          have hcu_i : cu.inv.walk.IsCyclicallyReduced :=
            (Walk.isCyclicallyReduced_reverse_iff _).mpr hcu
          have hlen_i : cu.inv.walk.length = cv.inv.walk.length := by simpa using hlen_eq
          have h2_i : 2 ≤ cu.inv.walk.length := by simpa using h2
          obtain ⟨hL, hR⟩ :=
            conj_cyclicallyReduced_no_cancel_step hcu_i hlen_i h2_i
              (by simpa using hsnd₂) heq_inv
          have hraw : cu.walk.reverse.append Q'.walk = Q'.walk.append cv.walk.reverse := by
            rw [← ReducedWalk.walk_inv, ← hL, heq_inv, hR, ReducedWalk.walk_inv]
          by_cases hlt : Q'.walk.length < cu.walk.length
          · obtain ⟨r, hcu_i_eq, _⟩ :=
              Walk.append_eq_append_iff_le (by simpa using Nat.le_of_lt hlt) hraw.symm
            have hcu_eq : cu.walk = r.reverse.append Q'.walk.reverse := by
              simpa [Walk.reverse_append] using congrArg Walk.reverse hcu_i_eq
            have hsp := Walk.splitAt_eq_of_append r.reverse Q'.walk.reverse
            rw [← hcu_eq] at hsp
            have hsp1 : (cu.walk.splitAt r.reverse.length).1 = yv := by rw [hsp]
            have hQpos : 0 < Q'.walk.length := Nat.pos_of_ne_zero hQ0
            have hrl_lt : r.reverse.length < cu.walk.length := by
              have hl := congrArg Walk.length hcu_eq
              simp only [Walk.length_append, Walk.length_reverse] at hl
              rw [Walk.length_reverse]
              omega
            refine ⟨-1, r.reverse.length, hsp1, hrl_lt, ?_⟩
            have hp_eq : (hsp1 ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst r.reverse.length)).walk =
                r.reverse := eqRec_splitAt_walk cu.isReduced hsp hsp1
            apply ReducedWalk.ext
            rw [zpow_neg_one, Pi1.inv_eq, ReducedWalk.walk_mul, ReducedWalk.walk_inv, hp_eq,
              hcu_i_eq, Walk.append_assoc]
            have hhom : (Q'.walk.append (r.append r.reverse)).Homotopic Q'.walk := by
              simpa using (Walk.Homotopic.self_append_reverse r).append_left Q'.walk
            exact Walk.eq_reduce_of_isReduced_of_homotopic Q'.isReduced hhom.symm
          · obtain ⟨r, hQ_eq, _⟩ :=
              Walk.append_eq_append_iff_le (by simpa using Nat.le_of_not_lt hlt) hraw
            have hr_red : r.IsReduced := (hQ_eq ▸ Q'.isReduced).of_append_right
            let R : ReducedWalk H yu yv := ReducedWalk.mk hr_red
            have hQR : Q' = cu.inv.mul R := ReducedWalk.ext <| by
              rw [ReducedWalk.walk_mul, ReducedWalk.walk_inv]
              change Q'.walk = (cu.walk.reverse.append r).reduce
              rw [← hQ_eq, Walk.reduce_eq_self_of_isReduced Q'.isReduced]
            have hR_len : R.walk.length < Q'.walk.length := by
              change r.length < Q'.walk.length
              have := congrArg Walk.length hQ_eq
              rw [Walk.length_append, Walk.length_reverse] at this; omega
            have hReq : cu.mul R = R.mul cv := by
              calc cu.mul R
                _ = cu.mul ((cu.mul cu.inv).mul R) := by
                    rw [ReducedWalk.mul_inv, ReducedWalk.id_mul]
                _ = cu.mul (cu.mul (cu.inv.mul R)) := by rw [ReducedWalk.mul_assoc]
                _ = cu.mul ((cu.inv.mul R).mul cv) := by rw [← hQR, heq]
                _ = (cu.mul (cu.inv.mul R)).mul cv := (ReducedWalk.mul_assoc _ _ _).symm
                _ = ((cu.mul cu.inv).mul R).mul cv :=
                    congrArg (·.mul cv) (ReducedWalk.mul_assoc cu cu.inv R).symm
                _ = R.mul cv := by rw [ReducedWalk.mul_inv, ReducedWalk.id_mul]
            obtain ⟨n, k, hk, hkl, hR_form⟩ :=
              ih R.walk.length (lt_of_lt_of_le hR_len hQm) hcu hcv h2 le_rfl hReq
            refine ⟨n - 1, k, hk, hkl, ?_⟩
            rw [hQR, hR_form, ← ReducedWalk.mul_assoc,
              show cu.inv.mul (cu ^ n : Pi1 H yu) = cu ^ (n - 1) by
                rw [← Pi1.inv_eq cu]
                nth_rw 1 [← zpow_neg_one cu]
                rw [← Pi1.mul_eq, ← zpow_add, add_comm (-1) n, ← sub_eq_add_neg]]
        · exfalso
          have hL : (cu.mul Q').walk = cu.walk.append Q'.walk := by
            rw [ReducedWalk.walk_mul, Walk.reduce_eq_self_of_isReduced
              (Walk.isReduced_append_of_isReduced cu.isReduced Q'.isReduced
                fun _ _ heq' ↦ hsnd₂ heq'.symm)]
          have hRw_len : (Q'.mul cv).walk.length = Q'.walk.length + cv.walk.length := by
            rw [← heq, hL, Walk.length_append, hlen_eq, Nat.add_comm]
          have hR_red : (Q'.walk.append cv.walk).IsReduced := by
            by_contra hnr
            have hlt := Walk.length_reduce_lt_of_not_isReduced hnr
            rw [Walk.length_append, ← ReducedWalk.walk_mul Q' cv] at hlt; omega
          have hR : (Q'.mul cv).walk = Q'.walk.append cv.walk := by
            rw [ReducedWalk.walk_mul, Walk.reduce_eq_self_of_isReduced hR_red]
          have hraw : cu.walk.append Q'.walk = Q'.walk.append cv.walk := by rw [← hL, ← hR, heq]
          have hsnd := congrArg Walk.snd hraw
          rw [Walk.snd_append_of_not_nil hcnil, Walk.snd_append_of_not_nil hQne] at hsnd
          exact hsnd₁ hsnd.symm

/-- Normal form for solutions of `cu · Q' = Q' · cv` when `cu, cv` are cyclically reduced of
length `≥ 2`: every solution factors as `cu ^ n · p` where `p` is a strict prefix of `cu`. -/
theorem conj_cyclicallyReduced_structure {yu yv : V} {cu : Pi1 H yu} {cv : Pi1 H yv}
    (hcu : cu.walk.IsCyclicallyReduced) (hcv : cv.walk.IsCyclicallyReduced)
    (h2 : 2 ≤ cu.walk.length) {Q' : ReducedWalk H yu yv} (heq : cu.mul Q' = Q'.mul cv) :
    ∃ (n : ℤ) (k : ℕ) (hk : (cu.walk.splitAt k).1 = yv),
      k < cu.walk.length ∧
      Q' = (cu ^ n).mul (hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)) :=
  conj_cyclicallyReduced_structure_aux Q'.walk.length hcu hcv h2 le_rfl heq

private lemma cancel_prefix_eqRec {yu z x : V} (hx₁ hx₂ : z = x)
    (q₁ q₂ : Pi1 H yu) (p : ReducedWalk H yu z) :
    (hx₁ ▸ q₁.mul p).mul (hx₂ ▸ q₂.mul p).inv = q₁.mul q₂.inv := by
  subst hx₁; cases hx₂
  rw [ReducedWalk.inv_mul_rev, ReducedWalk.mul_assoc, ← ReducedWalk.mul_assoc p p.inv,
    ReducedWalk.mul_inv, ReducedWalk.id_mul]

private lemma darts_cyclic_shift_contradiction {yu : V} {r : Pi1 H yu}
    (hr_cy : r.walk.IsCyclicallyReduced) (h2 : 2 ≤ r.walk.length)
    (hprim : IsPrimitiveRoot r r) {d : ℕ} (hd0 : 0 < d) (hd : d < r.walk.length)
    (hshift : ∀ j < r.walk.length,
      r.walk.darts[j]? = r.walk.darts[(j + d) % r.walk.length]?) : False := by
  have hrpos : 0 < r.walk.length := by omega
  rcases hsp : r.walk.splitAt d with ⟨y', p₁, p₂⟩
  have hy' : yu = y' := by
    have h0d := hshift 0 hrpos
    rw [zero_add, Nat.mod_eq_of_lt hd] at h0d
    have h1 := Walk.splitAt_fst_eq_darts_fst r.walk d hd
    rw [hsp] at h1; dsimp only at h1
    have h0' : r.walk.darts[d]'(by simpa) = r.walk.darts[0]'(by simpa) := by
      apply Option.some_injective
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
      exact h0d.symm
    rw [← Walk.darts_zero_fst_of_pos hrpos, ← h0', ← h1]
  rcases hy' with rfl
  have happ : p₁.append p₂ = r.walk := by
    have := r.walk.splitAt_append_eq d; rw [hsp] at this; exact this
  have hp₁_len : p₁.length = d := by
    have := r.walk.length_splitAt_fst d; rw [hsp] at this; dsimp only at this; omega
  have hp₂_len : p₂.length = r.walk.length - d := by
    have := r.walk.length_splitAt_snd d; rw [hsp] at this; dsimp only at this; exact this
  have hp₁_darts : p₁.darts = r.walk.darts.take d := by
    have := r.walk.darts_splitAt_fst d; rw [hsp] at this; exact this
  have hp₂_darts : p₂.darts = r.walk.darts.drop d := by
    have := r.walk.darts_splitAt_snd d; rw [hsp] at this; exact this
  have hcomm_raw : p₁.append p₂ = p₂.append p₁ := by
    apply Walk.darts_injective; apply List.ext_getElem?; intro i
    rw [happ, Walk.darts_append]
    by_cases hi2 : i < p₂.length
    · rw [List.getElem?_append_left (by simpa), hp₂_darts, List.getElem?_drop,
        hshift i (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm d i]
    · by_cases hi : i < r.walk.length
      · have hilt : i - p₂.darts.length < p₁.darts.length := by
          rw [Walk.length_darts, Walk.length_darts, hp₂_len, hp₁_len]; omega
        rw [List.getElem?_append_right (by simpa using le_of_not_gt hi2), Walk.length_darts,
          hp₁_darts, List.getElem?_take_of_lt (by rw [Walk.length_darts] at hilt; omega),
          hshift i hi, show (i + d) % r.walk.length = i - p₂.length from by
            rw [hp₂_len, show i + d = r.walk.length + (i - (r.walk.length - d)) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
      · have hle1 : r.walk.darts.length ≤ i := by simpa using le_of_not_gt hi
        have hle2 : (p₂.darts ++ p₁.darts).length ≤ i := by
          simp only [List.length_append, Walk.length_darts]; omega
        rw [List.getElem?_eq_none hle1, List.getElem?_eq_none hle2]
  have hp₁_ne : p₁ ≠ .nil := fun h ↦ by simp [h] at hp₁_len; omega
  have hp₂_ne : p₂ ≠ .nil := fun h ↦ by simp [h] at hp₂_len; omega
  obtain ⟨w, a, b, ha, hb, hp₁_pow, hp₂_pow⟩ := Walk.lyndon_schutzenberger hp₁_ne hp₂_ne hcomm_raw
  have hr_pow : r.walk = w.pow (a + b) := by rw [← happ, hp₁_pow, hp₂_pow, ← Walk.pow_add]
  have hw_cy : w.IsCyclicallyReduced :=
    Walk.isCyclicallyReduced_of_pow (fun h ↦ by
      have hl := congrArg Walk.length hr_pow; simp [h] at hl; omega) (by omega) (hr_pow ▸ hr_cy)
  let W : Pi1 H yu := ReducedWalk.mk hw_cy.1
  have hr_W : r = W ^ (a + b) := ReducedWalk.ext <| by
    have hWw : W = ReducedWalk.ofWalk w := (ReducedWalk.ofWalk_walk W).symm
    rw [hWw, Walk.ReducedWalk.ofWalk_pow_eq_pow hw_cy (a + b), hr_pow]
  have hmin := hprim.2 W ⟨a + b, by omega, hr_W⟩
  change r.walk.length ≤ w.length at hmin
  have hwlen := congrArg Walk.length hr_pow
  rw [Walk.length_pow] at hwlen
  nlinarith [hwlen, hmin, h2]

private lemma ofWalk_pow_prefix_eq {y : V} {r : Pi1 H y} {k rem q : ℕ}
    (hrem : rem < r.walk.length) {x : V} {u : H.Walk y x} {t : H.Walk x y}
    (hu : r.walk.pow k = u.append t) (hulen : u.length = q * r.walk.length + rem) :
    ∃ h : (r.walk.splitAt rem).1 = x,
      ReducedWalk.ofWalk u =
        h ▸ (r ^ q : Pi1 H y).mul (ReducedWalk.ofWalk (r.walk.splitAt rem).2.1) := by
  have hr_eq : ∀ m : ℕ, ReducedWalk.ofWalk (r.walk.pow m) = (r ^ m : Pi1 H y) := fun m ↦ by
    induction m with
    | zero =>
      rw [Walk.pow_zero, pow_zero, Pi1.one_eq]
      exact ReducedWalk.ext (by simp)
    | succ m ih =>
      rw [Walk.pow_succ, ReducedWalk.ofWalk_append, ih, ReducedWalk.ofWalk_walk, pow_succ',
        Pi1.mul_eq]
  have hle : q * r.walk.length + rem ≤ k * r.walk.length := by
    have hl := congrArg Walk.length hu; rw [Walk.length_pow, Walk.length_append] at hl; omega
  have hq_le : q ≤ k := by nlinarith
  rcases eq_or_lt_of_le hq_le with rfl | hqlt
  · have hrem0 : rem = 0 := by omega
    subst hrem0
    have ht_len : t.length = 0 := by
      have hl := congrArg Walk.length hu; rw [Walk.length_pow, Walk.length_append] at hl; omega
    cases t with
    | cons _ _ => simp at ht_len
    | nil =>
      rw [Walk.append_nil] at hu
      have hg : ∀ s : Σ w : V, H.Walk y w × H.Walk w y, s = ⟨y, .nil, r.walk⟩ →
          ∃ h : s.1 = y,
            ReducedWalk.ofWalk (r.walk.pow q) =
              @Eq.ndrec V s.1 (fun w ↦ H.ReducedWalk y w)
                ((r ^ q : Pi1 H y).mul (ReducedWalk.ofWalk s.2.1)) y h := by
        rintro ⟨w, a, b⟩ h; cases h
        refine ⟨rfl, ?_⟩
        rw [hr_eq]
        change (r ^ q : Pi1 H y) =
          (r ^ q : Pi1 H y).mul (ReducedWalk.ofWalk (ReducedWalk.id H y).walk)
        rw [ReducedWalk.ofWalk_walk, ReducedWalk.mul_id]
      obtain ⟨h0, he0⟩ := hg _ (Walk.splitAt_zero r.walk)
      exact ⟨h0, by rw [← hu]; exact he0⟩
  · have hsplit_r : (r.walk.splitAt rem).2.1.append (r.walk.splitAt rem).2.2 = r.walk :=
      r.walk.splitAt_append_eq rem
    have hpow_de : r.walk.pow k =
        ((r.walk.pow q).append (r.walk.splitAt rem).2.1).append
          ((r.walk.splitAt rem).2.2.append (r.walk.pow (k - q - 1))) := by
      have hk : k = q + (1 + (k - q - 1)) := by omega
      conv_lhs =>
        rw [hk, Walk.pow_add, Walk.pow_add, Walk.pow_succ, Walk.pow_zero, Walk.append_nil]
        arg 2; arg 1; rw [← hsplit_r]
      simp only [Walk.append_assoc]
    have hpref_len : ((r.walk.pow q).append (r.walk.splitAt rem).2.1).length =
        q * r.walk.length + rem := by
      rw [Walk.length_append, Walk.length_pow, Walk.length_splitAt_fst]; omega
    have hsg := Walk.eq_of_append_eq_append_of_length_eq (hulen.trans hpref_len.symm)
      (hu.symm.trans hpow_de)
    cases hsg
    exact ⟨rfl, by rw [ReducedWalk.ofWalk_append, hr_eq]⟩

private lemma not_commute_of_mod_eq_zero {yu : V} {r A : Pi1 H yu} (hnc : A * r ≠ r * A)
    {k : ℕ} {x₁ : V} (k₁ : H.Walk yu x₁) (b₁' : H.Walk x₁ yu)
    (hp₁ : ∃ a₁, r.walk.pow k = k₁.append a₁)
    (hp₂ : ∃ b₂, r.walk.pow k = b₁'.reverse.append b₂)
    (hA : A.walk = k₁.append b₁') (hr_pos : 0 < r.walk.length)
    (hmod : b₁'.length % r.walk.length = k₁.length % r.walk.length) : False := by
  obtain ⟨a₁, ha₁⟩ := hp₁; obtain ⟨b₂, hb₂⟩ := hp₂
  let rem := k₁.length % r.walk.length
  let q₁ := k₁.length / r.walk.length
  let q₂ := b₁'.length / r.walk.length
  have hrem : rem < r.walk.length := Nat.mod_lt _ hr_pos
  have hk₁_de : k₁.length = q₁ * r.walk.length + rem := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod k₁.length r.walk.length).symm
  have hb₁_de : b₁'.length = q₂ * r.walk.length + rem := by
    have h := (Nat.div_add_mod b₁'.length r.walk.length).symm
    rw [hmod, Nat.mul_comm] at h; exact h
  obtain ⟨hx1, hk_of⟩ := ofWalk_pow_prefix_eq hrem ha₁ hk₁_de
  obtain ⟨hx2, hb_of⟩ := ofWalk_pow_prefix_eq hrem hb₂ (by simpa [Walk.length_reverse] using hb₁_de)
  have hA_zpow : A = r ^ ((q₁ : ℤ) - q₂) := by
    have h1 : A = (ReducedWalk.ofWalk k₁).mul (ReducedWalk.ofWalk b₁') := by
      rw [← ReducedWalk.ofWalk_append, ← hA, ReducedWalk.ofWalk_walk]
    have hb_inv : ReducedWalk.ofWalk b₁' = (ReducedWalk.ofWalk b₁'.reverse).inv := by
      rw [← ReducedWalk.ofWalk_reverse, Walk.reverse_reverse]
    rw [h1, hb_inv, hk_of, hb_of,
      cancel_prefix_eqRec hx1 hx2 (r ^ q₁) (r ^ q₂) (ReducedWalk.ofWalk (r.walk.splitAt rem).2.1),
      ← Pi1.inv_eq, ← Pi1.mul_eq, sub_eq_add_neg, zpow_add, zpow_natCast, zpow_neg, zpow_natCast]
  apply hnc
  rw [hA_zpow]
  nth_rw 2 [← zpow_one r]; nth_rw 3 [← zpow_one r]
  rw [← zpow_add, ← zpow_add, add_comm ((q₁ : ℤ) - q₂) 1]

private lemma zpow_conj_nat_le_of_eq {yu : V} {r A : Pi1 H yu}
    (hr_cy : r.walk.IsCyclicallyReduced) (h2 : 2 ≤ r.walk.length) (hprim : IsPrimitiveRoot r r)
    (hnc : A * r ≠ r * A) (k : ℕ) :
    k * r.walk.length ≤ A.walk.length + r.walk.length +
      (((r ^ (k : ℤ)).inv.mul (A.mul (r ^ (k : ℤ))))).walk.length := by
  have hrpos : 0 < r.walk.length := by omega
  have hrpow_pos : (r ^ (k : ℤ)).walk = r.walk.pow k := by
    conv_lhs => rw [← ReducedWalk.ofWalk_walk r]
    rw [Walk.ReducedWalk.ofWalk_zPow_eq_zPow hr_cy (k : ℤ), Walk.zPow_natCast]
  have hrpow_neg : ((r ^ (k : ℤ)).inv).walk = r.walk.reverse.pow k := by
    rw [ReducedWalk.walk_inv, hrpow_pos, Walk.reverse_pow]
  obtain ⟨x₁, k₁, a₁', b₁', hr_neg_eq, hA_eq, _, hleft_mul⟩ := (r ^ (k : ℤ)).inv.exists_mul_decomp A
  obtain ⟨x₂, k₂, a₂', b₂', hleft_eq, hr_pos_eq, _, hfull_mul⟩ :=
    ((r ^ (k : ℤ)).inv.mul A).exists_mul_decomp (r ^ (k : ℤ))
  rw [hrpow_neg] at hr_neg_eq
  rw [hrpow_pos] at hr_pos_eq
  have ha₁_de : r.walk.pow k = k₁.append a₁' := by
    have := congrArg Walk.reverse hr_neg_eq
    simpa [Walk.reverse_pow, Walk.reverse_append] using this
  have hlenA : A.walk.length = k₁.length + b₁'.length := by
    have := congrArg Walk.length hA_eq; simpa [Walk.length_append] using this
  have hlen_rpow : k * r.walk.length = k₂.length + b₂'.length := by
    have := congrArg Walk.length hr_pos_eq; simpa [Walk.length_pow, Walk.length_append] using this
  have hfull_len : (((r ^ (k : ℤ)).inv.mul (A.mul (r ^ (k : ℤ))))).walk.length =
      a₂'.length + b₂'.length := by
    rw [← ReducedWalk.mul_assoc, hfull_mul, Walk.length_append, Walk.length_reverse]
  by_cases hkb : k₂.length ≤ b₁'.length
  · omega
  · have hleft_eq' : a₁'.reverse.append b₁' = a₂'.reverse.append k₂.reverse := by
      rw [← hleft_mul, hleft_eq]
    have hrev_eq : b₁'.reverse.append a₁' = k₂.append a₂' := by
      simpa [Walk.reverse_append] using congrArg Walk.reverse hleft_eq'
    have hle_rev : b₁'.reverse.length ≤ k₂.length := by
      rw [Walk.length_reverse]; exact Nat.le_of_not_ge hkb
    obtain ⟨w', hk₂_eq, ha₁_eq⟩ := Walk.append_eq_append_iff_le hle_rev hrev_eq
    have hw'_len : k₂.length = b₁'.length + w'.length := by
      have := congrArg Walk.length hk₂_eq
      simpa [Walk.length_append, Walk.length_reverse] using this
    by_cases hwr : w'.length < r.walk.length
    · omega
    · exfalso
      have hpow_1 : r.walk.pow k = k₁.append (w'.append a₂') := by rw [ha₁_de, ha₁_eq]
      have hpow_2 : r.walk.pow k = (b₁'.reverse.append w').append b₂' := by rw [hr_pos_eq, hk₂_eq]
      have hk₁_lt : ∀ i < r.walk.length, k₁.length + i < k * r.walk.length := fun i hi ↦ by
        have hl := congrArg Walk.length hpow_1
        simp only [Walk.length_pow, Walk.length_append] at hl; omega
      have hb₁_lt : ∀ i < r.walk.length, b₁'.length + i < k * r.walk.length := fun i hi ↦ by
        have hl := congrArg Walk.length hpow_2
        simp only [Walk.length_pow, Walk.length_append, Walk.length_reverse] at hl; omega
      have hmatch : ∀ i < r.walk.length,
          r.walk.darts[(k₁.length + i) % r.walk.length]? =
            r.walk.darts[(b₁'.length + i) % r.walk.length]? := fun i hi ↦ by
        have hd1 := congrArg Walk.darts hpow_1
        have hd2 := congrArg Walk.darts hpow_2
        have hget1 : (r.walk.pow k).darts[k₁.length + i]? = w'.darts[i]? := by
          rw [hd1, Walk.darts_append, List.getElem?_append_right (by rw [Walk.length_darts]; omega),
            Walk.length_darts, Nat.add_sub_cancel_left, Walk.darts_append,
            List.getElem?_append_left (by rw [Walk.length_darts]; omega)]
        have hget2 : (r.walk.pow k).darts[b₁'.length + i]? = w'.darts[i]? := by
          rw [hd2, Walk.darts_append, Walk.darts_append,
            List.getElem?_append_left (by
              simp only [List.length_append, Walk.length_darts, Walk.length_reverse]; omega),
            List.getElem?_append_right (by
              simp only [Walk.length_darts, Walk.length_reverse]; omega),
            Walk.length_darts, Walk.length_reverse, Nat.add_sub_cancel_left]
        rw [← Walk.darts_pow_getElem? r.walk hrpos k (k₁.length + i) (hk₁_lt i hi),
          ← Walk.darts_pow_getElem? r.walk hrpos k (b₁'.length + i) (hb₁_lt i hi),
          hget1, hget2]
      by_cases hmod : b₁'.length % r.walk.length = k₁.length % r.walk.length
      · exact not_commute_of_mod_eq_zero hnc k₁ b₁' ⟨a₁', ha₁_de⟩
          ⟨w'.append b₂', by simpa [Walk.append_assoc] using hpow_2⟩ hA_eq hrpos hmod
      · have hmod_diff : ∃ d : ℕ, 0 < d ∧ d < r.walk.length ∧
            ∀ j < r.walk.length,
              r.walk.darts[j]? = r.walk.darts[(j + d) % r.walk.length]? := by
          let s₁ := k₁.length % r.walk.length
          let s₂ := b₁'.length % r.walk.length
          let d := (s₂ + r.walk.length - s₁) % r.walk.length
          have hs1 : s₁ < r.walk.length := Nat.mod_lt _ hrpos
          have hs2 : s₂ < r.walk.length := Nat.mod_lt _ hrpos
          have hd0 : 0 < d := by
            by_contra h0
            have hd_eq : d = 0 := by omega
            rcases Nat.dvd_of_mod_eq_zero hd_eq with ⟨q, hq⟩
            rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl | rfl | hq2
            · omega
            · exact hmod (by omega)
            · have hlt2 : s₂ + r.walk.length - s₁ < 2 * r.walk.length := by omega
              nlinarith
          refine ⟨d, hd0, Nat.mod_lt _ hrpos, fun j hj ↦ ?_⟩
          let i := (j + r.walk.length - s₁) % r.walk.length
          have hi : i < r.walk.length := Nat.mod_lt _ hrpos
          have h1 : (k₁.length + i) % r.walk.length = j := by
            dsimp only [i]
            rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
              show s₁ + (j + r.walk.length - s₁) = j + r.walk.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          have h2' : (b₁'.length + i) % r.walk.length = (j + d) % r.walk.length := by
            dsimp only [i, d]
            rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
              show s₂ + (j + r.walk.length - s₁) = j + (s₂ + r.walk.length - s₁) by omega,
              ← Nat.add_mod_mod]
          have hm := hmatch i hi
          rw [h1, h2'] at hm
          exact hm
        obtain ⟨d, hd0, hd, hshift⟩ := hmod_diff
        exact darts_cyclic_shift_contradiction hr_cy h2 hprim hd0 hd hshift

private lemma core_of_cyclicallyReduced_eq_self {yu : V} {cu : Pi1 H yu}
    (hcu : cu.walk.IsCyclicallyReduced) (h2 : 2 ≤ cu.walk.length) :
    2 ≤ (cu.walk.reducedCore cu.isReduced).length := by
  have hc_core : cu.walk.IsReducedCore := hcu.isReducedCore
  have huniq := Walk.reducedCore_decomp_unique cu.isReduced hc_core
    (show cu.walk = Walk.nil.append (cu.walk.append Walk.nil.reverse) by simp)
  have hl := congrArg (fun d : Σ w, H.Walk yu w × H.Walk w w ↦ d.2.2.length) huniq
  simpa [← hl] using h2

private lemma isCyclicallyReduced_of_decomp_stem_length_zero {u v : V}
    {p : H.Walk u u} {s : H.Walk u v} {c : H.Walk v v}
    (hs0 : s.length = 0) (hc : c.IsCyclicallyReduced)
    (hp : p = s.append (c.append s.reverse)) : p.IsCyclicallyReduced := by
  cases s with
  | cons _ _ => simp at hs0
  | nil =>
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at hp
    exact hp ▸ hc

private lemma primitiveRoot_cyclicallyReduced_of_cyclicallyReduced {yu : V} {cu : Pi1 H yu}
    (hcu : cu.walk.IsCyclicallyReduced) (h2 : 2 ≤ cu.walk.length) :
    (primitiveRoot cu).walk.IsCyclicallyReduced ∧ 2 ≤ (primitiveRoot cu).walk.length := by
  have hcu1 : cu ≠ 1 := by rintro rfl; simp at h2
  obtain ⟨m, hm, hcm⟩ := exists_pow_primitiveRoot hcu1
  let R := primitiveRoot cu
  have hR_core2 : 2 ≤ (R.walk.reducedCore R.isReduced).length :=
    core_two_le_primitiveRoot (core_of_cyclicallyReduced_eq_self hcu h2)
  have hR_pow := Walk.pow_walk_of_two_le_core hR_core2 hm
  rw [← hcm] at hR_pow
  have hcr : ((R.walk.reducedCore R.isReduced).pow m).IsCyclicallyReduced := by
    have hcr0 := (Walk.reducedCore_isReducedCore R.isReduced).isCyclicallyReduced_of_two_le hR_core2
    rw [Walk.isCyclicallyReduced_iff]
    exact ⟨hcr0.isReduced_pow m, by simpa [← Walk.pow_add] using hcr0.isReduced_pow (m + m)⟩
  have huniq := Walk.reducedCore_decomp_unique cu.isReduced hcr.isReducedCore hR_pow
  have hc_uniq := Walk.reducedCore_decomp_unique cu.isReduced hcu.isReducedCore
    (show cu.walk = Walk.nil.append (cu.walk.append Walk.nil.reverse) by simp)
  have hstem_len : (R.walk.reducedCoreStem R.isReduced).length = 0 := by
    simpa using congrArg (fun d : Σ w, H.Walk yu w × H.Walk w w ↦ d.2.1.length)
      (huniq.trans hc_uniq.symm)
  have hcy : R.walk.IsCyclicallyReduced :=
    isCyclicallyReduced_of_decomp_stem_length_zero hstem_len
      ((Walk.reducedCore_isReducedCore R.isReduced).isCyclicallyReduced_of_two_le hR_core2)
      (Walk.eq_reducedCore_decomp R.isReduced)
  have hRlen := congrArg Walk.length (Walk.eq_reducedCore_decomp R.isReduced)
  simp only [Walk.length_append, Walk.length_reverse] at hRlen
  change R.walk.IsCyclicallyReduced ∧ 2 ≤ R.walk.length
  exact ⟨hcy, by omega⟩

/-- Bound on `n.natAbs` in non-commuting simultaneous conjugacy search: if `A` does not commute
with cyclically reduced `cu` (`2 ≤ |cu|`) and `cu^(-n) · A · cu^n = p · B · p⁻¹`, then
`n.natAbs ≤ |A| + |B| + |p| + 1`. -/
theorem zpow_conj_natAbs_le_of_eq {yu yv : V} {cu : Pi1 H yu}
    (hcu : cu.walk.IsCyclicallyReduced) (h2 : 2 ≤ cu.walk.length)
    {A : Pi1 H yu} {B : Pi1 H yv} {p : ReducedWalk H yu yv} {n : ℤ}
    (hnc : A * cu ≠ cu * A)
    (heq : (cu ^ n).inv.mul (A.mul (cu ^ n)) = p.mul (B.mul p.inv)) :
    n.natAbs ≤ A.walk.length + B.walk.length + p.walk.length + 1 := by
  have hcu1 : cu ≠ 1 := by rintro rfl; simp at h2
  obtain ⟨m, hm, hcu_pow⟩ := exists_pow_primitiveRoot hcu1
  set R := primitiveRoot cu
  obtain ⟨hR_cy, hR2⟩ := primitiveRoot_cyclicallyReduced_of_cyclicallyReduced hcu h2
  have hR_prim : IsPrimitiveRoot R R := isPrimitiveRoot_self_of_ne_one hcu1
  have hnc_R : A * R ≠ R * A := fun hc ↦ hnc (hcu_pow ▸ (Commute.pow_right hc m).eq)
  have hrhs_le : (p.mul (B.mul p.inv)).walk.length ≤ B.walk.length + 2 * p.walk.length := by
    have h1 := ReducedWalk.length_mul_le p (B.mul p.inv)
    have h2' := ReducedWalk.length_mul_le B p.inv
    rw [ReducedWalk.walk_inv, Walk.length_reverse] at h2'; omega
  have hcu_len : cu.walk.length = m * R.walk.length := by
    have hlen := congrArg (fun x : Pi1 H yu ↦ x.walk.length) hcu_pow
    conv_rhs at hlen => rw [← ReducedWalk.ofWalk_walk R]
    rwa [Walk.ReducedWalk.ofWalk_pow_eq_pow hR_cy m, Walk.length_pow] at hlen
  have hR_bound : m * n.natAbs * R.walk.length ≤
      A.walk.length + R.walk.length + B.walk.length + 2 * p.walk.length := by
    cases hn : n with
    | ofNat k =>
      have hk_mul : cu ^ (k : ℤ) = R ^ ((m * k : ℕ) : ℤ) := by
        rw [hcu_pow, zpow_natCast, zpow_natCast, ← pow_mul]
      have heq' : (cu ^ (k : ℤ)).inv.mul (A.mul (cu ^ (k : ℤ))) = p.mul (B.mul p.inv) := by
        simpa [hn] using heq
      have hle := zpow_conj_nat_le_of_eq hR_cy hR2 hR_prim hnc_R (m * k)
      rw [← hk_mul, heq'] at hle
      dsimp only [R] at hle hrhs_le ⊢
      change m * k * (primitiveRoot cu).walk.length ≤ _
      omega
    | negSucc k =>
      set R' := R⁻¹
      have hR'_cy : R'.walk.IsCyclicallyReduced :=
        (Walk.isCyclicallyReduced_reverse_iff _).mpr hR_cy
      have hR'2 : 2 ≤ R'.walk.length := by simpa [R'] using hR2
      have hR1 : R ≠ 1 := primitiveRoot_ne_one hcu1
      have hinv_prim : primitiveRoot R' = R' := by
        dsimp only [R']; rw [primitiveRoot_inv hR1, primitiveRoot_primitiveRoot]
      have hR'_prim : IsPrimitiveRoot R' R' := by
        have h := isPrimitiveRoot_self_of_ne_one (inv_ne_one.mpr hR1)
        rwa [hinv_prim] at h
      have hnc_R' : A * R' ≠ R' * A := fun hc ↦ hnc_R <| by
        have h1 := congrArg (fun z ↦ R * z * R) hc
        simpa [R', mul_assoc] using h1.symm
      have hk_mul : cu ^ (Int.negSucc k) = R' ^ ((m * (k + 1) : ℕ) : ℤ) := by
        rw [hcu_pow, zpow_negSucc, ← pow_mul, zpow_natCast, inv_pow]
      have heq' : (cu ^ (Int.negSucc k)).inv.mul (A.mul (cu ^ (Int.negSucc k))) =
          p.mul (B.mul p.inv) := by
        simpa [hn] using heq
      have hle := zpow_conj_nat_le_of_eq hR'_cy hR'2 hR'_prim hnc_R' (m * (k + 1))
      rw [← hk_mul, heq'] at hle
      have hlen_R' : R'.walk.length = R.walk.length := by simp [R']
      rw [hlen_R'] at hle
      dsimp only [R] at hle hrhs_le ⊢
      rw [Int.natAbs_negSucc]
      change m * (k + 1) * (primitiveRoot cu).walk.length ≤ _
      omega
  have hmn : m * n.natAbs * R.walk.length = n.natAbs * cu.walk.length := by
    rw [hcu_len, Nat.mul_comm m n.natAbs, Nat.mul_assoc]
  have hR_le_cu : R.walk.length ≤ cu.walk.length := by
    rw [hcu_len]; exact Nat.le_mul_of_pos_left R.walk.length hm
  have hn_le : n.natAbs * cu.walk.length ≤
      A.walk.length + cu.walk.length + B.walk.length + 2 * p.walk.length := by omega
  by_cases hn0 : n.natAbs = 0
  · rw [hn0]; omega
  · have hn_pos : 1 ≤ n.natAbs := Nat.pos_of_ne_zero hn0
    have hmul2 : (n.natAbs - 1) * 2 ≤ (n.natAbs - 1) * cu.walk.length :=
      Nat.mul_le_mul_left (n.natAbs - 1) h2
    have hsub : (n.natAbs - 1) * cu.walk.length = n.natAbs * cu.walk.length - cu.walk.length := by
      rw [Nat.sub_mul, one_mul]
    omega

end ConjugacyStructure

section Witnesses

-- Concrete witness for `Pi1.commute_iff`: order-`2` loop torsion commutation on `k2OneLoop`,
-- inverse primitive root commutation on `completeThree`, and non-commuting triangles in `K₄`.
example :
    let h00 : k2OneLoop.Adj 0 0 := Or.inl rfl
    let ℓ : Pi1 k2OneLoop 0 := ReducedWalk.singleLoop h00
    let h01 : completeThree.Adj 0 1 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    let h12 : completeThree.Adj 1 2 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    let h20 : completeThree.Adj 2 0 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    let c : Pi1 completeThree 0 :=
      ReducedWalk.ofWalk (.cons h01 (.cons h12 (.cons h20 .nil)))
    let K4 := SimpleGraph.toLoopGraph (⊤ : _root_.SimpleGraph (Fin 4))
    let t₁ : Pi1 K4 0 := ReducedWalk.ofWalk
      (.cons ((SimpleGraph.toLoopGraph_adj _ (0 : Fin 4) 1).mpr (by decide))
        (.cons ((SimpleGraph.toLoopGraph_adj _ (1 : Fin 4) 2).mpr (by decide))
          (.cons ((SimpleGraph.toLoopGraph_adj _ (2 : Fin 4) 0).mpr (by decide)) .nil)))
    let t₂ : Pi1 K4 0 := ReducedWalk.ofWalk
      (.cons ((SimpleGraph.toLoopGraph_adj _ (0 : Fin 4) 1).mpr (by decide))
        (.cons ((SimpleGraph.toLoopGraph_adj _ (1 : Fin 4) 3).mpr (by decide))
          (.cons ((SimpleGraph.toLoopGraph_adj _ (3 : Fin 4) 0).mpr (by decide)) .nil)))
    ℓ * (1 : Pi1 k2OneLoop 0) = 1 * ℓ ∧ primitiveRoot ℓ = ℓ ∧
      c * c⁻¹ = c⁻¹ * c ∧ primitiveRoot c⁻¹ = (primitiveRoot c)⁻¹ ∧
      t₁ * t₂ ≠ t₂ * t₁ := by
  intro h00 ℓ h01 h12 h20 c K4 t₁ t₂
  have hc_red : (Walk.cons h01 (.cons h12 (.cons h20 .nil))).IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  have hc_ne : c ≠ 1 := fun hc1 ↦ by
    have := congrArg (fun x : Pi1 completeThree 0 ↦ x.walk.length) hc1
    simp [c, Walk.reduce_eq_self_of_isReduced hc_red] at this
  have hℓ_prim : primitiveRoot ℓ = ℓ := by
    have hc1 : (ℓ.walk.reducedCore ℓ.isReduced).length = 1 := by
      have hu := Walk.reducedCore_decomp_unique ℓ.isReduced
        (⟨Walk.isReduced_cons_nil _, Or.inl (by simp)⟩ : (Walk.cons h00 .nil).IsReducedCore)
        (s := .nil) rfl
      exact (congrArg (fun d : Σ w, k2OneLoop.Walk 0 w × k2OneLoop.Walk w w ↦ d.2.2.length)
        hu).symm
    exact primitiveRoot_eq_self_of_core_length_one (ReducedWalk.singleLoop_ne_one h00) hc1
  refine ⟨by simp, hℓ_prim, by simp, primitiveRoot_inv hc_ne, fun hcomm ↦ ?_⟩
  let w₁ : K4.Walk 0 0 := .cons ((SimpleGraph.toLoopGraph_adj _ (0 : Fin 4) 1).mpr (by decide))
    (.cons ((SimpleGraph.toLoopGraph_adj _ (1 : Fin 4) 2).mpr (by decide))
      (.cons ((SimpleGraph.toLoopGraph_adj _ (2 : Fin 4) 0).mpr (by decide)) .nil))
  let w₂ : K4.Walk 0 0 := .cons ((SimpleGraph.toLoopGraph_adj _ (0 : Fin 4) 1).mpr (by decide))
    (.cons ((SimpleGraph.toLoopGraph_adj _ (1 : Fin 4) 3).mpr (by decide))
      (.cons ((SimpleGraph.toLoopGraph_adj _ (3 : Fin 4) 0).mpr (by decide)) .nil))
  have hw1_red : w₁.IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  have hw2_red : w₂.IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  have ht1_eq : t₁.walk = w₁ := by
    dsimp only [t₁]; rw [ReducedWalk.walk_ofWalk]; exact Walk.reduce_eq_self_of_isReduced hw1_red
  have ht2_eq : t₂.walk = w₂ := by
    dsimp only [t₂]; rw [ReducedWalk.walk_ofWalk]; exact Walk.reduce_eq_self_of_isReduced hw2_red
  have h12_red : (t₁.walk.append t₂.walk).IsReduced := by
    rw [ht1_eq, ht2_eq]
    exact Walk.isReduced_append_of_isReduced hw1_red hw2_red fun _ _ ↦ by decide
  have h21_red : (t₂.walk.append t₁.walk).IsReduced := by
    rw [ht1_eq, ht2_eq]
    exact Walk.isReduced_append_of_isReduced hw2_red hw1_red fun _ _ ↦ by decide
  have hd := congrArg (fun x : Pi1 K4 0 ↦ x.walk.darts[1]?) hcomm
  have hL1 : (w₁.append w₂).darts[1]? = some ((1 : Fin 4), 2) := rfl
  have hR1 : (w₂.append w₁).darts[1]? = some ((1 : Fin 4), 3) := rfl
  rw [Pi1.walk_mul, Pi1.walk_mul, Walk.reduce_eq_self_of_isReduced h12_red,
    Walk.reduce_eq_self_of_isReduced h21_red, ht1_eq, ht2_eq, hL1, hR1] at hd
  exact absurd (Prod.mk.inj (Option.some.inj hd)).2 (by decide)

end Witnesses

end LoopGraph

end PaperLib

end
