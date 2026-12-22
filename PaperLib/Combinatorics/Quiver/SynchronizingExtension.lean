module

public import PaperLib.Combinatorics.Quiver.ResolvingMorphism

import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Adler–Goodwyn–Weiss Common Synchronizing Extensions

This module formalizes the constant-outdegree Adler–Goodwyn–Weiss common synchronizing extension
theorem over arbitrary universe-polymorphic finite quivers (`V : Type u`, `Quiver.{v} V`):

1. **Uniform path-length mixing** (`Quiver.exists_uniform_path_length_to`): in any strongly
   connected, aperiodic finite quiver `V`, for every target vertex `v₀ : V` there exists `N > 0`
   such that every vertex `v : V` admits a directed path to `v₀` of exact length `N`.
2. **Adler–Goodwyn–Weiss extension** (`Quiver.exists_common_synchronizing_extension`): any
   strongly connected, aperiodic finite quiver `V` of constant out-degree `k` admits a strongly
   connected finite quiver `K` (in the same vertex and arrow universes) such that both `V` and
   `SingleObj (Fin k)` are synchronizing right-resolving factors of `K`.
3. **Single-vertex factor reduction and examples**
   (`Quiver.equiv_singleObj_of_isRightResolvingFactor`,
   `Quiver.isSynchronizingFactor_singleObj_of_common_factor`,
   `Quiver.exists_common_synchronizing_extension_twoResetVertex`,
   `Quiver.exists_common_synchronizing_extension_singleObj_two`).

## References

* Theo Morrison, *A note on conjectures generalizing the road colouring theorem*,
  arXiv:2209.06304 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂

namespace Quiver

section UniformPathLength

private lemma exists_shorter_of_not_nodup {V : Type u} [Quiver.{v} V] :
    ∀ {a b : V} (p : Path a b), ¬ p.vertices.Nodup → ∃ q : Path a b, q.length < p.length
  | _, _, .nil, h => absurd (List.nodup_singleton _) h
  | _, z, .cons p' e, h => by
    rw [Path.vertices_cons, List.nodup_concat] at h
    by_cases hz : z ∈ p'.vertices
    · obtain ⟨q₁, _, rfl⟩ := p'.exists_eq_comp_of_mem_vertices hz
      exact ⟨q₁, by simp [Path.length_comp]⟩
    · obtain ⟨q, hq⟩ := exists_shorter_of_not_nodup p' fun hnd ↦ h ⟨hz, hnd⟩
      exact ⟨q.cons e, by simp [hq]⟩

private lemma exists_path_length_lt_card {V : Type u} [Quiver.{v} V] [Finite V] {a b : V}
    (hr : Reachable a b) : ∃ p : Path a b, p.length < Nat.card V := by
  let S : Set ℕ := {n | ∃ p : Path a b, p.length = n}
  have hS : S.Nonempty := let ⟨p⟩ := hr; ⟨p.length, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.sInf_mem hS
  refine ⟨p, ?_⟩
  by_contra! hle
  have hnot : ¬ p.vertices.Nodup := fun hnd ↦ by
    have := hnd.length_le_natCard
    rw [Path.vertices_length, hp] at this
    omega
  obtain ⟨q, hq⟩ := exists_shorter_of_not_nodup p hnot
  have hinf : sInf S ≤ q.length := Nat.sInf_le ⟨q, rfl⟩
  omega

private def closedWalkAddSubmonoid {V : Type u} [Quiver.{v} V] (v₀ : V) : AddSubmonoid ℕ where
  carrier := {n : ℕ | ∃ p : Path v₀ v₀, p.length = n}
  zero_mem' := ⟨Path.nil, rfl⟩
  add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p.comp q, by rw [Path.length_comp, hp, hq]⟩

private lemma setGcd_closedWalkAddSubmonoid_eq_one {V : Type u} [Quiver.{v} V]
    (hV : IsStronglyConnected V) (haper : IsAperiodic V) (v₀ : V) :
    Nat.setGcd (closedWalkAddSubmonoid v₀ : Set ℕ) = 1 := by
  refine Nat.dvd_one.mp ?_
  rw [← (isAperiodic_iff V).mp haper, dvd_period_iff]
  intro n hn
  rw [mem_cycleLengths_iff] at hn
  obtain ⟨_, i, c, rfl⟩ := hn
  obtain ⟨p⟩ := hV v₀ i
  obtain ⟨q⟩ := hV i v₀
  have h1 : Nat.setGcd (closedWalkAddSubmonoid v₀ : Set ℕ) ∣ p.length + q.length :=
    Nat.setGcd_dvd_of_mem ⟨p.comp q, Path.length_comp _ _⟩
  have h2 : Nat.setGcd (closedWalkAddSubmonoid v₀ : Set ℕ) ∣
      p.length + q.length + c.length :=
    Nat.setGcd_dvd_of_mem ⟨p.comp (c.comp q), by simp only [Path.length_comp]; omega⟩
  exact (Nat.dvd_add_iff_right h1).mpr h2

/-- In any strongly connected, aperiodic finite quiver `V`, for every vertex `v₀ : V` there
exists a positive length `N` such that every vertex `v : V` has a path `v ⇝ v₀` of length `N`. -/
theorem exists_uniform_path_length_to {V : Type u} [Quiver.{v} V] [Finite V]
    (hV : IsStronglyConnected V) (haper : IsAperiodic V) (v₀ : V) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : V, ∃ p : Path v v₀, p.length = N := by
  have hnum : (closedWalkAddSubmonoid v₀).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_iff_setGcd _).mpr
      (setGcd_closedWalkAddSubmonoid_eq_one hV haper v₀)
  obtain ⟨M₀, hM₀⟩ := (AddSubmonoid.isNumericalSemigroup_iff_exists_bound _).mp hnum
  refine ⟨M₀ + Nat.card V + 1, by omega, fun v ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := exists_path_length_lt_card (hV v v₀)
  obtain ⟨p₂, hp₂⟩ := hM₀ (M₀ + Nat.card V + 1 - p₁.length) (by omega)
  exact ⟨p₁.comp p₂, by rw [Path.length_comp, hp₂]; omega⟩

end UniformPathLength

section OutDegreeBounds

private lemma nonempty_star_of_length_pos {V : Type u} [Quiver.{v} V] :
    ∀ {a b : V} (p : Path a b), 0 < p.length → Nonempty (Star a)
  | _, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | _, _, .cons p' e, _ => by
    cases p' with
    | nil => exact ⟨⟨_, e⟩⟩
    | cons p'' g => exact nonempty_star_of_length_pos (p''.cons g) (by simp)

private lemma zero_lt_outDegree_of_isAperiodic {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (haper : IsAperiodic V)
    (hdeg : HasConstantOutDegree V k) : 0 < k := by
  have hne := haper.cycleLengths_nonempty
  obtain ⟨n, hn⟩ := hne
  rw [mem_cycleLengths_iff] at hn
  obtain ⟨hpos, i, c, rfl⟩ := hn
  have : Nonempty (Star i) := nonempty_star_of_length_pos c hpos
  rw [← (hasConstantOutDegree_iff V k).mp hdeg i]
  exact Finite.card_pos

private lemma two_le_outDegree_of_card_gt_one {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V) (haper : IsAperiodic V)
    (hdeg : HasConstantOutDegree V k) (hcard : 1 < Nat.card V) : 2 ≤ k := by
  have hk0 : 0 < k := zero_lt_outDegree_of_isAperiodic haper hdeg
  by_contra! hk2
  have hk1 : k = 1 := by omega
  have hsub_star : ∀ v : V, Subsingleton (Star v) := fun v ↦
    Finite.card_le_one_iff_subsingleton.mp (by rw [(hasConstantOutDegree_iff V k).mp hdeg v, hk1])
  have hne_star : ∀ v : V, Nonempty (Star v) := fun v ↦
    Finite.card_pos_iff.mp
      (by rw [(hasConstantOutDegree_iff V k).mp hdeg v, hk1]; exact Nat.one_pos)
  let next : V → V := fun v ↦ (Classical.choice (hne_star v)).1
  have hpath_next : ∀ {a b : V} (p : Path a b), b = next^[p.length] a := by
    intro a b p
    induction p with
    | nil => rfl
    | cons q e ih =>
      rw [Path.length_cons, Function.iterate_succ_apply', ← ih]
      exact congrArg Sigma.fst (Subsingleton.elim ⟨_, e⟩ (Classical.choice (hne_star _)))
  let v₀ : V := Classical.choice haper.nonempty
  obtain ⟨_, hn_cyc⟩ := haper.cycleLengths_nonempty
  rw [mem_cycleLengths_iff] at hn_cyc
  obtain ⟨hn_pos, i₀, c₀, hc₀⟩ := hn_cyc
  obtain ⟨p₁⟩ := hV v₀ i₀
  obtain ⟨p₂⟩ := hV i₀ v₀
  let cyc : Path v₀ v₀ := p₁.comp (c₀.comp p₂)
  have hcyc_pos : 0 < cyc.length := by simp only [cyc, Path.length_comp]; omega
  have hcyc_eq : next^[cyc.length] v₀ = v₀ := (hpath_next cyc).symm
  classical
  let m : ℕ := Nat.find (⟨cyc.length, hcyc_pos, hcyc_eq⟩ : ∃ m, 0 < m ∧ next^[m] v₀ = v₀)
  have hm_spec : 0 < m ∧ next^[m] v₀ = v₀ :=
    Nat.find_spec (⟨cyc.length, hcyc_pos, hcyc_eq⟩ : ∃ m, 0 < m ∧ next^[m] v₀ = v₀)
  have hm_pos : 0 < m := hm_spec.1
  have hm_eq : next^[m] v₀ = v₀ := hm_spec.2
  have hiter_mod : ∀ t : ℕ, next^[t] v₀ = next^[t % m] v₀ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases htm : t < m
      · rw [Nat.mod_eq_of_lt htm]
      · have hsub : t = t - m + m := by omega
        have hm_le : m ≤ t := by omega
        rw [hsub, Function.iterate_add_apply, hm_eq, ih (t - m) (by omega), Nat.add_mod_right]
  have hsurj : Function.Surjective next := fun w ↦ by
    obtain ⟨p⟩ := hV v₀ w
    rw [hpath_next p]
    rcases hp : p.length with _ | r
    · refine ⟨next^[m - 1] v₀, ?_⟩
      rw [← Function.iterate_succ_apply' next (m - 1) v₀, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm_pos, hm_eq]
      rfl
    · exact ⟨next^[r] v₀, (Function.iterate_succ_apply' next r v₀).symm⟩
  have hinj : Function.Injective next := Finite.injective_iff_surjective.mpr hsurj
  have hm_dvd : ∀ r ∈ cycleLengths V, m ∣ r := by
    intro r hr
    rw [mem_cycleLengths_iff] at hr
    obtain ⟨_, i, c, rfl⟩ := hr
    obtain ⟨p⟩ := hV v₀ i
    have hi : i = next^[p.length] v₀ := hpath_next p
    have hci : i = next^[c.length] i := hpath_next c
    have hcomm : next^[p.length] (next^[c.length] v₀) = next^[p.length] v₀ := by
      calc next^[p.length] (next^[c.length] v₀)
          = next^[p.length + c.length] v₀ := (Function.iterate_add_apply next _ _ _).symm
        _ = next^[c.length + p.length] v₀ := by rw [Nat.add_comm]
        _ = next^[c.length] (next^[p.length] v₀) := Function.iterate_add_apply next _ _ _
        _ = next^[c.length] i := by rw [← hi]
        _ = next^[p.length] v₀ := hci.symm.trans hi
    have hret : next^[c.length % m] v₀ = v₀ := by
      rw [← hiter_mod]; exact hinj.iterate p.length hcomm
    by_contra hndvd
    have hmod_pos : 0 < c.length % m :=
      Nat.pos_of_ne_zero (fun hz ↦ hndvd (Nat.dvd_of_mod_eq_zero hz))
    exact Nat.find_min
      (⟨cyc.length, hcyc_pos, hcyc_eq⟩ : ∃ m, 0 < m ∧ next^[m] v₀ = v₀)
      (Nat.mod_lt _ hm_pos) ⟨hmod_pos, hret⟩
  have hm1 : m = 1 := by
    apply Nat.dvd_one.mp
    rw [← (isAperiodic_iff V).mp haper]
    exact dvd_period_iff.mpr hm_dvd
  have hsubV : Subsingleton V := ⟨fun a b ↦ by
    obtain ⟨pa⟩ := hV v₀ a
    obtain ⟨pb⟩ := hV v₀ b
    have ha : a = v₀ := by rw [hpath_next pa, hiter_mod, hm1, Nat.mod_one]; rfl
    have hb : b = v₀ := by rw [hpath_next pb, hiter_mod, hm1, Nat.mod_one]; rfl
    exact ha.trans hb.symm⟩
  exact absurd (Finite.card_le_one_iff_subsingleton.mpr hsubV) (not_le_of_gt hcard)

end OutDegreeBounds

section CountdownExtension

private def CanReachIn {V : Type u} [Quiver.{v} V] (vStar v : V) (r : ℕ) : Prop :=
  ∃ p : Path v vStar, p.length = r

private lemma eq_of_canReachIn_zero {V : Type u} [Quiver.{v} V] {vStar v : V}
    (h : CanReachIn vStar v 0) : v = vStar := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private lemma exists_star_canReachIn_pred_aux {V : Type u} [Quiver.{v} V] :
    ∀ {a b : V} (p : Path a b), 0 < p.length →
      ∃ s : Star a, ∃ q : Path s.1 b, q.length + 1 = p.length
  | _, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | _, _, .cons p' e, _ => by
    cases p' with
    | nil => exact ⟨⟨_, e⟩, .nil, rfl⟩
    | cons p'' g =>
      obtain ⟨s, q, hq⟩ := exists_star_canReachIn_pred_aux (p''.cons g) (by simp)
      exact ⟨s, q.cons e, by simp [hq]⟩

private lemma exists_star_canReachIn_pred {V : Type u} [Quiver.{v} V] {vStar v : V} {r : ℕ}
    (hr : 0 < r) (h : CanReachIn vStar v r) :
    ∃ s : Star v, CanReachIn vStar s.1 (r - 1) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨s, q, hq⟩ := exists_star_canReachIn_pred_aux p hr
  exact ⟨s, q, by omega⟩

private noncomputable def countdownStarSome {V : Type u} [Quiver.{v} V] (vStar v : V) {r : ℕ}
    (hr : 0 < r) (hc : CanReachIn vStar v r) : Star v :=
  Classical.choose (exists_star_canReachIn_pred hr hc)

private lemma countdownStarSome_spec {V : Type u} [Quiver.{v} V] (vStar v : V) {r : ℕ}
    (hr : 0 < r) (hc : CanReachIn vStar v r) :
    CanReachIn vStar (countdownStarSome vStar v hr hc).1 (r - 1) :=
  Classical.choose_spec (exists_star_canReachIn_pred hr hc)

private noncomputable def countdownStar {V : Type u} [Quiver.{v} V] (vStar v : V) (r : ℕ) :
    Option (Star v) := by
  classical
  exact if h : 0 < r ∧ CanReachIn vStar v r
    then some (countdownStarSome vStar v h.1 h.2)
    else none

private lemma countdownStar_eq_some {V : Type u} [Quiver.{v} V] {vStar v : V} {r : ℕ}
    (hr : 0 < r) (hc : CanReachIn vStar v r) :
    countdownStar vStar v r = some (countdownStarSome vStar v hr hc) := by
  classical
  rw [countdownStar]
  split_ifs with hnot
  · rfl
  · exact False.elim (hnot ⟨hr, hc⟩)

private structure FullCountdownState (V : Type u) [Quiver.{v} V] (vStar : V) (N : ℕ) :
    Type u where
  vertex : V
  timer : Fin (N + 1)
  canReach : CanReachIn vStar vertex timer.val

private lemma finite_fullCountdownState {V : Type u} [Quiver.{v} V] [Finite V]
    (vStar : V) (N : ℕ) : Finite (FullCountdownState V vStar N) :=
  Finite.of_injective (fun s : FullCountdownState V vStar N ↦ (s.vertex, s.timer))
    fun a b h ↦ by cases a; cases b; cases h; rfl

private noncomputable def countdownTarget {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ)
    (a : FullCountdownState V vStar N) {b : V} (e : a.vertex ⟶ b) : Fin (N + 1) := by
  classical
  exact if some (⟨b, e⟩ : Star a.vertex) = countdownStar vStar a.vertex a.timer.val
    then ⟨a.timer.val - 1, by omega⟩
    else ⟨N, Nat.lt_succ_self N⟩

private lemma countdownTarget_eq_pred {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (a : FullCountdownState V vStar N) (hr : 0 < a.timer.val) :
    countdownTarget vStar N a (countdownStarSome vStar a.vertex hr a.canReach).2 =
      ⟨a.timer.val - 1, by omega⟩ := by
  classical
  rw [countdownTarget, ite_eq_left_iff.mpr]
  intro hne
  exact False.elim (hne (by
    rw [countdownStar_eq_some hr a.canReach]))

private noncomputable def countdownNext {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ)
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (a : FullCountdownState V vStar N) {b : V} (e : a.vertex ⟶ b) :
    FullCountdownState V vStar N where
  vertex := b
  timer := countdownTarget vStar N a e
  canReach := by
    classical
    dsimp only [countdownTarget]
    split_ifs with h
    · have hc := h
      rw [countdownStar] at hc
      split_ifs at hc with hpos
      · have hs := countdownStarSome_spec vStar a.vertex hpos.1 hpos.2
        have hst : (⟨b, e⟩ : Star a.vertex) = countdownStarSome vStar a.vertex hpos.1 hpos.2 :=
          Option.some.inj hc
        have hb : b = (countdownStarSome vStar a.vertex hpos.1 hpos.2).1 := congrArg Sigma.fst hst
        rw [hb]
        exact hs
    · exact hreachN b

private local instance instQuiverFullCountdownState {V : Type u} [Quiver.{v} V]
    (vStar : V) (N : ℕ) : Quiver.{v} (FullCountdownState V vStar N) where
  Hom a b := {e : a.vertex ⟶ b.vertex // countdownTarget vStar N a e = b.timer}

private def countdownRoot {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ) :
    FullCountdownState V vStar N where
  vertex := vStar
  timer := 0
  canReach := ⟨Path.nil, rfl⟩

private lemma reachable_countdownRoot_aux {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ)
    (hreachN : ∀ v : V, CanReachIn vStar v N) :
    ∀ (n : ℕ) (a : FullCountdownState V vStar N),
      a.timer.val = n → Reachable a (countdownRoot vStar N)
  | 0, a, ha => by
    have hv : a.vertex = vStar := eq_of_canReachIn_zero (ha ▸ a.canReach)
    have ht : a.timer = 0 := Fin.ext ha
    have hroot : a = countdownRoot vStar N := by
      cases a; simp only at hv ht; subst hv ht; rfl
    exact hroot ▸ Reachable.refl _
  | n + 1, a, ha => by
    have hr : 0 < a.timer.val := by omega
    let s := countdownStarSome vStar a.vertex hr a.canReach
    let b := countdownNext vStar N hreachN a s.2
    have hb_timer : b.timer.val = n := by
      change (countdownTarget vStar N a s.2).val = n
      rw [countdownTarget_eq_pred a hr]
      dsimp only
      omega
    have hab : Reachable a b := ⟨Quiver.Hom.toPath (⟨s.2, rfl⟩ : a ⟶ b)⟩
    exact hab.trans (reachable_countdownRoot_aux vStar N hreachN n b hb_timer)

private structure CountdownVertex (V : Type u) [Quiver.{v} V] (vStar : V) (N : ℕ) :
    Type u where
  state : FullCountdownState V vStar N
  reachable : Reachable (countdownRoot vStar N) state

private local instance instQuiverCountdownVertex {V : Type u} [Quiver.{v} V]
    (vStar : V) (N : ℕ) : Quiver.{v} (CountdownVertex V vStar N) where
  Hom x y := x.state ⟶ y.state

private local instance instFiniteCountdownVertex {V : Type u} [Quiver.{v} V] [Finite V]
    (vStar : V) (N : ℕ) : Finite (CountdownVertex V vStar N) :=
  let _ := finite_fullCountdownState vStar N
  Finite.of_injective CountdownVertex.state fun a b h ↦ by
    cases a; cases b; simp only at h; subst h; rfl

private local instance instFiniteHomCountdownVertex {V : Type u} [Quiver.{v} V]
    [∀ a b : V, Finite (a ⟶ b)] (vStar : V) (N : ℕ)
    (x y : CountdownVertex V vStar N) : Finite (x ⟶ y) :=
  Finite.of_injective Subtype.val Subtype.val_injective

private def countdownRootVertex {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ) :
    CountdownVertex V vStar N :=
  ⟨countdownRoot vStar N, Reachable.refl _⟩

private noncomputable def countdownStepVertex {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (x : CountdownVertex V vStar N) {b : V} (e : x.state.vertex ⟶ b) :
    CountdownVertex V vStar N :=
  ⟨countdownNext vStar N hreachN x.state e,
    x.reachable.trans
      ⟨Quiver.Hom.toPath (⟨e, rfl⟩ : x.state ⟶ countdownNext vStar N hreachN x.state e)⟩⟩

private noncomputable def countdownArrow {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (x : CountdownVertex V vStar N) {b : V} (e : x.state.vertex ⟶ b) :
    x ⟶ countdownStepVertex hreachN x e :=
  ⟨e, rfl⟩

private lemma countdownVertex_reachable_of_path {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ} :
    ∀ {a b : FullCountdownState V vStar N} (ha : Reachable (countdownRoot vStar N) a)
      (p : Path a b),
      Reachable (⟨a, ha⟩ : CountdownVertex V vStar N) ⟨b, ha.trans p.reachable⟩
  | _, _, ha, .nil => Reachable.refl _
  | _, _, ha, .cons q e =>
    (countdownVertex_reachable_of_path ha q).trans ⟨Quiver.Hom.toPath (e : _ ⟶ _)⟩

private lemma isStronglyConnected_countdownVertex {V : Type u} [Quiver.{v} V]
    (vStar : V) (N : ℕ) (hreachN : ∀ v : V, CanReachIn vStar v N) :
    IsStronglyConnected (CountdownVertex V vStar N) := by
  intro x y
  obtain ⟨px⟩ := reachable_countdownRoot_aux vStar N hreachN x.state.timer.val x.state rfl
  obtain ⟨py⟩ := y.reachable
  have hx : Reachable x (countdownRootVertex vStar N) :=
    countdownVertex_reachable_of_path x.reachable px
  have hy : Reachable (countdownRootVertex vStar N) y :=
    countdownVertex_reachable_of_path (Reachable.refl _) py
  exact hx.trans hy

private def countdownToBase {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ) :
    CountdownVertex V vStar N ⥤q V where
  obj x := x.state.vertex
  map e := e.val

private lemma countdownToBase_obj {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ)
    (x : CountdownVertex V vStar N) : (countdownToBase vStar N).obj x = x.state.vertex := rfl

private lemma countdownToBase_map {V : Type u} [Quiver.{v} V] (vStar : V) (N : ℕ)
    {x y : CountdownVertex V vStar N} (e : x ⟶ y) :
    (countdownToBase vStar N).map e = e.val := rfl

private lemma star_countdownStep_eq {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (hreachN : ∀ v : V, CanReachIn vStar v N) (x : CountdownVertex V vStar N)
    (v : V) (t : Fin (N + 1)) (hc : CanReachIn vStar v t.val)
    (hr : Reachable (countdownRoot vStar N) ⟨v, t, hc⟩)
    (e : x.state.vertex ⟶ v) (ht : countdownTarget vStar N x.state e = t) :
    (⟨countdownStepVertex hreachN x e, countdownArrow hreachN x e⟩ : Star x) =
      ⟨⟨⟨v, t, hc⟩, hr⟩, ⟨e, ht⟩⟩ := by
  subst ht
  rfl

private noncomputable def countdownStarEquiv {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (x : CountdownVertex V vStar N) : Star x ≃ Star x.state.vertex where
  toFun s := ⟨s.1.state.vertex, s.2.val⟩
  invFun s := ⟨countdownStepVertex hreachN x s.2, countdownArrow hreachN x s.2⟩
  left_inv s := by
    rcases s with ⟨⟨⟨v, t, hc⟩, hr⟩, ⟨e, ht⟩⟩
    exact (star_countdownStep_eq hreachN x v t hc hr e ht)
  right_inv s := by rcases s with ⟨v, e⟩; rfl

private lemma countdownToBase_isRightResolver {V : Type u} [Quiver.{v} V]
    (vStar : V) (N : ℕ) (hV : IsStronglyConnected V)
    (hreachN : ∀ v : V, CanReachIn vStar v N) :
    (countdownToBase vStar N).IsRightResolver := by
  rw [Prefunctor.isRightResolver_iff]
  refine ⟨fun v ↦ ?_, fun x ↦ (countdownStarEquiv hreachN x).bijective⟩
  obtain ⟨p⟩ := hV vStar v
  have hwalk : ∀ {w : V} (q : Path vStar w),
      ∃ y : CountdownVertex V vStar N, y.state.vertex = w := by
    intro w q
    induction q with
    | nil => exact ⟨countdownRootVertex vStar N, rfl⟩
    | cons _ e ih =>
      obtain ⟨y, hy⟩ := ih
      subst hy
      exact ⟨countdownStepVertex hreachN y e, rfl⟩
  exact hwalk p

private lemma countdownStepVertex_vertex {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (x : CountdownVertex V vStar N) {b : V} (e : x.state.vertex ⟶ b) :
    (countdownStepVertex hreachN x e).state.vertex = b := rfl

private lemma hom_cast_heq {W' : Type*} [Quiver W'] {a a' b b' : W'} (ha : a = a')
    (hb : b = b') (e : a ⟶ b) : HEq (e.cast ha hb) e := by subst ha hb; rfl

private lemma toPath_heq_of_heq_arrows {W' : Type*} [Quiver W'] {a₁ a₂ b₁ b₂ : W'}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq f₁.toPath f₂.toPath := by
  subst ha hb; cases eq_of_heq hf; rfl

private lemma path_cast_cast_eq {W' : Type*} [Quiver W'] {a a' a'' b b' b'' : W'}
    (ha₁ : a = a') (hb₁ : b = b') (ha₂ : a' = a'') (hb₂ : b' = b'')
    (ha : a = a'') (hb : b = b'') (p : Path a b) :
    (p.cast ha₁ hb₁).cast ha₂ hb₂ = p.cast ha hb := by
  subst ha₁ hb₁ ha₂ hb₂; rfl

private lemma countdownToBase_liftEnd_step {V : Type u} [Quiver.{v} V] {vStar : V} {N : ℕ}
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (hφ : (countdownToBase vStar N).IsRightResolver)
    (x : CountdownVertex V vStar N) {b : V} (e : x.state.vertex ⟶ b) :
    Prefunctor.liftEnd hφ x
        (e.toPath.cast (countdownToBase_obj vStar N x).symm rfl) =
      countdownStepVertex hreachN x e := by
  refine Prefunctor.liftEnd_eq_of_mapPath hφ
    (p := (countdownArrow hreachN x e).toPath)
    ((countdownToBase_obj vStar N (countdownStepVertex hreachN x e)).trans
      (countdownStepVertex_vertex hreachN x e)) ?_
  have h1 : (countdownToBase vStar N).mapPath (countdownArrow hreachN x e).toPath =
      ((countdownToBase vStar N).map (countdownArrow hreachN x e)).toPath := rfl
  have h2 : HEq ((countdownToBase vStar N).map (countdownArrow hreachN x e)).toPath e.toPath := by
    change HEq e.toPath e.toPath
    rfl
  rw [Path.cast_eq_iff_heq]
  exact ((heq_of_eq h1).trans h2).trans (Path.cast_heq _ _ e.toPath).symm

private lemma cast_comp_left_path {W' : Type*} [Quiver W'] {a a' b c : W'} (ha : a' = a)
    (p : Path a' b) (q : Path b c) :
    (p.comp q).cast ha rfl = (p.cast ha rfl).comp q := by subst ha; rfl

private lemma liftEnd_eq_of_start_eq {W' : Type*} [Quiver W'] {U : Type*} [Quiver U]
    {φ : U ⥤q W'} (hφ : φ.IsRightResolver) {u₁ u₂ : U} (hu : u₁ = u₂) {z : W'}
    {w₁ : Path (φ.obj u₁) z} {w₂ : Path (φ.obj u₂) z}
    (hw : w₁.cast (congrArg φ.obj hu) rfl = w₂) :
    Prefunctor.liftEnd hφ u₁ w₁ = Prefunctor.liftEnd hφ u₂ w₂ := by
  subst hu hw; rfl

private lemma countdownToBase_merge_le {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k)
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (hφ : (countdownToBase vStar N).IsRightResolver) :
    ∀ (n : ℕ) (y₁ y₂ : CountdownVertex V vStar N)
      (hy : y₁.state.vertex = y₂.state.vertex),
      y₁.state.timer.val = n → n ≤ y₂.state.timer.val →
      ∃ (w : V) (v : Path y₁.state.vertex w),
        Prefunctor.liftEnd hφ y₁ (v.cast (countdownToBase_obj vStar N y₁).symm rfl) =
          Prefunctor.liftEnd hφ y₂
            (v.cast (hy.trans (countdownToBase_obj vStar N y₂).symm) rfl)
  | 0, y₁, y₂, hy, h1, _ => by
    have hnt : Nontrivial (Star y₂.state.vertex) :=
      Finite.one_lt_card_iff_nontrivial.mp
        (by rw [(hasConstantOutDegree_iff V k).mp hdeg y₂.state.vertex]; exact hk2)
    let target2 : Star y₂.state.vertex :=
      if h : 0 < y₂.state.timer.val
      then countdownStarSome vStar y₂.state.vertex h y₂.state.canReach
      else Classical.arbitrary (Star y₂.state.vertex)
    obtain ⟨s, hs⟩ := exists_ne target2
    let e₁ : y₁.state.vertex ⟶ s.1 := s.2.cast hy.symm rfl
    refine ⟨s.1, e₁.toPath, ?_⟩
    have hcast :
        e₁.toPath.cast (hy.trans (countdownToBase_obj vStar N y₂).symm) rfl =
          s.2.toPath.cast (countdownToBase_obj vStar N y₂).symm rfl := by
      rw [Path.cast_eq_iff_heq]
      exact (toPath_heq_of_heq_arrows hy rfl (hom_cast_heq hy.symm rfl s.2)).trans
        (Path.cast_heq _ _ s.2.toPath).symm
    rw [hcast, countdownToBase_liftEnd_step hreachN hφ y₁ e₁,
      countdownToBase_liftEnd_step hreachN hφ y₂ s.2]
    have ht1 : (countdownStepVertex hreachN y₁ e₁).state.timer = ⟨N, Nat.lt_succ_self N⟩ := by
      classical
      change countdownTarget vStar N y₁.state e₁ = ⟨N, Nat.lt_succ_self N⟩
      dsimp only [countdownTarget]
      split_ifs with heq
      · rw [countdownStar] at heq
        split_ifs at heq with hpos
        omega
      · rfl
    have ht2 : (countdownStepVertex hreachN y₂ s.2).state.timer = ⟨N, Nat.lt_succ_self N⟩ := by
      classical
      change countdownTarget vStar N y₂.state s.2 = ⟨N, Nat.lt_succ_self N⟩
      dsimp only [countdownTarget]
      split_ifs with heq
      · exfalso
        rw [countdownStar] at heq
        split_ifs at heq with hpos
        have hst : (⟨s.1, s.2⟩ : Star y₂.state.vertex) =
            countdownStarSome vStar y₂.state.vertex hpos.1 hpos.2 :=
          Option.some.inj heq
        have htarget : target2 = countdownStarSome vStar y₂.state.vertex hpos.1 hpos.2 := by
          simp [target2, hpos.1]
        exact hs (hst.trans htarget.symm)
      · rfl
    rcases hz₁ : countdownStepVertex hreachN y₁ e₁ with ⟨⟨v₁, t₁, c₁⟩, r₁⟩
    rcases hz₂ : countdownStepVertex hreachN y₂ s.2 with ⟨⟨v₂, t₂, c₂⟩, r₂⟩
    have hv : v₁ = v₂ := by
      have h1v := congrArg (fun x ↦ x.state.vertex) hz₁
      have h2v := congrArg (fun x ↦ x.state.vertex) hz₂
      exact h1v.symm.trans h2v
    have ht : t₁ = t₂ := by
      have h1t := congrArg (fun x ↦ x.state.timer) hz₁
      have h2t := congrArg (fun x ↦ x.state.timer) hz₂
      exact h1t.symm.trans (ht1.trans ht2.symm |>.trans h2t)
    subst hv ht
    rfl
  | n + 1, y₁, y₂, hy, h1, h12 => by
    have hr₁ : 0 < y₁.state.timer.val := by omega
    let s₁ := countdownStarSome vStar y₁.state.vertex hr₁ y₁.state.canReach
    let y₁' := countdownStepVertex hreachN y₁ s₁.2
    let e₂ : y₂.state.vertex ⟶ s₁.1 := s₁.2.cast hy rfl
    let y₂' := countdownStepVertex hreachN y₂ e₂
    have hy' : y₁'.state.vertex = y₂'.state.vertex := rfl
    have hy₁'_t : y₁'.state.timer.val = n := by
      change (countdownTarget vStar N y₁.state s₁.2).val = n
      rw [countdownTarget_eq_pred y₁.state hr₁]
      dsimp only
      omega
    have hy₂'_t : n ≤ y₂'.state.timer.val := by
      classical
      change n ≤ (countdownTarget vStar N y₂.state e₂).val
      dsimp only [countdownTarget]
      split_ifs
      · dsimp only; omega
      · have hle : y₂.state.timer.val ≤ N := Nat.le_of_lt_succ y₂.state.timer.isLt
        dsimp only; omega
    obtain ⟨w, v', hv'⟩ :=
      countdownToBase_merge_le vStar N hdeg hk2 hreachN hφ n y₁' y₂' hy' hy₁'_t hy₂'_t
    let v'' : Path s₁.1 w := v'.cast (countdownStepVertex_vertex hreachN y₁ s₁.2) rfl
    refine ⟨w, s₁.2.toPath.comp v'', ?_⟩
    rw [cast_comp_left_path, Prefunctor.liftEnd_comp, cast_comp_left_path]
    have hl1 :
        Prefunctor.liftEnd hφ y₁ (s₁.2.toPath.cast (countdownToBase_obj vStar N y₁).symm rfl) =
          y₁' :=
      countdownToBase_liftEnd_step hreachN hφ y₁ s₁.2
    have hcongr1 :
        Prefunctor.liftEnd hφ
            (Prefunctor.liftEnd hφ y₁
              (s₁.2.toPath.cast (countdownToBase_obj vStar N y₁).symm rfl))
            (v''.cast (Prefunctor.obj_liftEnd hφ y₁ _).symm rfl) =
          Prefunctor.liftEnd hφ y₁' (v'.cast (countdownToBase_obj vStar N y₁').symm rfl) :=
      liftEnd_eq_of_start_eq hφ hl1 (by
        rw [Path.cast_eq_iff_heq]
        exact (Path.cast_heq _ _ v').trans (Path.cast_heq _ _ v').symm)
    have hcast2 :
        s₁.2.toPath.cast (hy.trans (countdownToBase_obj vStar N y₂).symm) rfl =
          e₂.toPath.cast (countdownToBase_obj vStar N y₂).symm rfl := by
      rw [Path.cast_eq_iff_heq]
      exact (toPath_heq_of_heq_arrows hy rfl (hom_cast_heq hy rfl s₁.2).symm).trans
        (Path.cast_heq _ _ e₂.toPath).symm
    rw [hcast2, Prefunctor.liftEnd_comp]
    have hl2 :
        Prefunctor.liftEnd hφ y₂ (e₂.toPath.cast (countdownToBase_obj vStar N y₂).symm rfl) =
          y₂' :=
      countdownToBase_liftEnd_step hreachN hφ y₂ e₂
    have hcongr2 :
        Prefunctor.liftEnd hφ
            (Prefunctor.liftEnd hφ y₂
              (e₂.toPath.cast (countdownToBase_obj vStar N y₂).symm rfl))
            (v''.cast (Prefunctor.obj_liftEnd hφ y₂ _).symm rfl) =
          Prefunctor.liftEnd hφ y₂'
            (v'.cast (hy'.trans (countdownToBase_obj vStar N y₂').symm) rfl) :=
      liftEnd_eq_of_start_eq hφ hl2 (by
        rw [Path.cast_eq_iff_heq]
        exact (Path.cast_heq _ _ v').trans (Path.cast_heq _ _ v').symm)
    exact hcongr1.trans (hv'.trans hcongr2.symm)

private lemma countdownToBase_isSynchronizing {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hV : IsStronglyConnected V) (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k)
    (hreachN : ∀ v : V, CanReachIn vStar v N) :
    Prefunctor.IsSynchronizing (countdownToBase_isRightResolver vStar N hV hreachN) := by
  let hφ := countdownToBase_isRightResolver vStar N hV hreachN
  rw [Prefunctor.isSynchronizing_iff]
  intro x₁ x₂ hobj
  refine (Prefunctor.stabilityRel_iff hφ x₁ x₂).mpr ⟨hobj, fun {z} u ↦ ?_⟩
  let y₁ := Prefunctor.liftEnd hφ x₁ u
  let y₂ := Prefunctor.liftEnd hφ x₂ (u.cast hobj rfl)
  have hy₁ : (countdownToBase vStar N).obj y₁ = z := Prefunctor.obj_liftEnd hφ x₁ u
  have hy₂ : (countdownToBase vStar N).obj y₂ = z := Prefunctor.obj_liftEnd hφ x₂ (u.cast hobj rfl)
  have hy : y₁.state.vertex = y₂.state.vertex :=
    (countdownToBase_obj vStar N y₁).symm.trans
      ((hy₁.trans hy₂.symm).trans (countdownToBase_obj vStar N y₂))
  obtain ⟨w, v, hv⟩ :
      ∃ (w : V) (v : Path y₁.state.vertex w),
        Prefunctor.liftEnd hφ y₁ (v.cast (countdownToBase_obj vStar N y₁).symm rfl) =
          Prefunctor.liftEnd hφ y₂
            (v.cast (hy.trans (countdownToBase_obj vStar N y₂).symm) rfl) := by
    rcases le_total y₁.state.timer.val y₂.state.timer.val with hle | hle
    · exact countdownToBase_merge_le vStar N hdeg hk2 hreachN hφ y₁.state.timer.val y₁ y₂ hy rfl hle
    · obtain ⟨w, v', hv'⟩ :=
        countdownToBase_merge_le vStar N hdeg hk2 hreachN hφ y₂.state.timer.val y₂ y₁ hy.symm rfl
            hle
      refine ⟨w, v'.cast hy.symm rfl, ?_⟩
      rw [path_cast_cast_eq, path_cast_cast_eq]
      exact hv'.symm
  refine ⟨w, v.cast ((countdownToBase_obj vStar N y₁).symm.trans hy₁) rfl, ?_⟩
  rw [Prefunctor.liftEnd_comp, Prefunctor.liftEnd_comp]
  have he1 :
      Prefunctor.liftEnd hφ y₁
          ((v.cast ((countdownToBase_obj vStar N y₁).symm.trans hy₁) rfl).cast hy₁.symm rfl) =
        Prefunctor.liftEnd hφ y₁ (v.cast (countdownToBase_obj vStar N y₁).symm rfl) := by
    apply Prefunctor.liftEnd_congr hφ y₁ rfl
    rw [Path.cast_eq_iff_heq]
    exact ((Path.cast_heq _ _ _).trans (Path.cast_heq _ _ v)).trans (Path.cast_heq _ _ v).symm
  have he2 :
      Prefunctor.liftEnd hφ y₂
          ((v.cast ((countdownToBase_obj vStar N y₁).symm.trans hy₁) rfl).cast hy₂.symm rfl) =
        Prefunctor.liftEnd hφ y₂
          (v.cast (hy.trans (countdownToBase_obj vStar N y₂).symm) rfl) := by
    apply Prefunctor.liftEnd_congr hφ y₂ rfl
    rw [Path.cast_eq_iff_heq]
    exact ((Path.cast_heq _ _ _).trans (Path.cast_heq _ _ v)).trans (Path.cast_heq _ _ v).symm
  exact he1.trans (hv.trans he2.symm)

private noncomputable def countdownDefaultStar {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k) (x : FullCountdownState V vStar N) :
    Star x.vertex :=
  if h : 0 < x.timer.val
  then countdownStarSome vStar x.vertex h x.canReach
  else Classical.choice (Finite.card_pos_iff.mp
    (by rw [(hasConstantOutDegree_iff V k).mp hdeg x.vertex]; omega))

private noncomputable def countdownStarEquivFin {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k) (x : FullCountdownState V vStar N) :
    Star x.vertex ≃ Fin k :=
  let e₀ : Star x.vertex ≃ Fin k :=
    Finite.equivFinOfCardEq ((hasConstantOutDegree_iff V k).mp hdeg x.vertex)
  e₀.trans (_root_.Equiv.swap (e₀ (countdownDefaultStar vStar N hdeg hk2 x)) ⟨1, hk2⟩)

private lemma countdownStarEquivFin_star {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k) (x : FullCountdownState V vStar N)
    (hx : 0 < x.timer.val) :
    countdownStarEquivFin vStar N hdeg hk2 x (countdownStarSome vStar x.vertex hx x.canReach) =
      ⟨1, hk2⟩ := by
  have hdef : countdownDefaultStar vStar N hdeg hk2 x =
      countdownStarSome vStar x.vertex hx x.canReach := by
    rw [countdownDefaultStar]
    split_ifs
    rfl
  rw [countdownStarEquivFin, hdef]
  simp

private lemma countdownStarEquivFin_symm_zero_ne {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k) (x : FullCountdownState V vStar N) :
    (countdownStarEquivFin vStar N hdeg hk2 x).symm ⟨0, by omega⟩ ≠
      countdownDefaultStar vStar N hdeg hk2 x := by
  intro heq
  have h1 := congrArg (countdownStarEquivFin vStar N hdeg hk2 x) heq
  rw [_root_.Equiv.apply_symm_apply] at h1
  have h2 : countdownStarEquivFin vStar N hdeg hk2 x (countdownDefaultStar vStar N hdeg hk2 x) =
      ⟨1, hk2⟩ := by
    simp [countdownStarEquivFin]
  rw [h2] at h1
  have hval := congrArg Fin.val h1
  dsimp at hval
  omega

private noncomputable def countdownToSingleObj {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k) :
    CountdownVertex V vStar N ⥤q SingleObj (Fin k) where
  obj _ := SingleObj.star (Fin k)
  map {x _} e :=
    SingleObj.toHom (countdownStarEquivFin vStar N hdeg hk2 x.state ⟨_, e.val⟩)

private lemma countdownToSingleObj_isRightResolver {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k)
    (hreachN : ∀ v : V, CanReachIn vStar v N) :
    (countdownToSingleObj vStar N hdeg hk2).IsRightResolver := by
  rw [Prefunctor.isRightResolver_iff]
  refine ⟨fun _ ↦ ⟨countdownRootVertex vStar N, SingleObj.ext⟩, fun x ↦ ?_⟩
  let φ := countdownToSingleObj vStar N hdeg hk2
  have hcomp : φ.star x =
      (SingleObj.starEquiv (Fin k) (φ.obj x)).symm ∘
        (countdownStarEquivFin vStar N hdeg hk2 x.state) ∘ (countdownStarEquiv hreachN x) := by
    funext ⟨⟨⟨v, t, hc⟩, hr⟩, ⟨e, ht⟩⟩
    rw [Function.comp_apply, Function.comp_apply, SingleObj.starEquiv_symm_apply]
    rfl
  rw [hcomp]
  exact ((SingleObj.starEquiv (Fin k) (φ.obj x)).symm.bijective.comp
    (countdownStarEquivFin vStar N hdeg hk2 x.state).bijective).comp
    (countdownStarEquiv hreachN x).bijective

private def singleObjOnePath {k : ℕ} (hk2 : 2 ≤ k) :
    ℕ → Path (SingleObj.star (Fin k)) (SingleObj.star (Fin k))
  | 0 => Path.nil
  | m + 1 => (singleObjOnePath hk2 m).cons (SingleObj.toHom (⟨1, hk2⟩ : Fin k))

private lemma countdownToSingleObj_liftEnd_zero {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k)
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (hφ : (countdownToSingleObj vStar N hdeg hk2).IsRightResolver)
    (x : CountdownVertex V vStar N) :
    (Prefunctor.liftEnd hφ x
      (SingleObj.toHom (⟨0, by omega⟩ : Fin k)).toPath).state.timer.val = N := by
  let s := (countdownStarEquivFin vStar N hdeg hk2 x.state).symm ⟨0, by omega⟩
  let y := countdownStepVertex hreachN x s.2
  have hl : Prefunctor.liftEnd hφ x (SingleObj.toHom (⟨0, by omega⟩ : Fin k)).toPath = y := by
    refine Prefunctor.liftEnd_eq_of_mapPath hφ
      (p := (countdownArrow hreachN x s.2).toPath) rfl ?_
    rw [Prefunctor.mapPath_toPath, Path.cast_rfl_rfl]
    change (SingleObj.toHom (countdownStarEquivFin vStar N hdeg hk2 x.state s)).toPath = _
    rw [_root_.Equiv.apply_symm_apply]
  rw [hl]
  have hne : (⟨s.1, s.2⟩ : Star x.state.vertex) ≠
      countdownDefaultStar vStar N hdeg hk2 x.state := by
    simpa [s] using countdownStarEquivFin_symm_zero_ne vStar N hdeg hk2 x.state
  classical
  change (countdownTarget vStar N x.state s.2).val = N
  dsimp only [countdownTarget]
  split_ifs with heq
  · exfalso
    rw [countdownStar] at heq
    split_ifs at heq with hpos
    have hst : (⟨s.1, s.2⟩ : Star x.state.vertex) =
        countdownStarSome vStar x.state.vertex hpos.1 hpos.2 :=
      Option.some.inj heq
    have hdef : countdownDefaultStar vStar N hdeg hk2 x.state =
        countdownStarSome vStar x.state.vertex hpos.1 hpos.2 := by
      rw [countdownDefaultStar]
      split_ifs with hnot
      · rfl
      · exact False.elim (hnot hpos.1)
    exact hne (hst.trans hdef.symm)
  · rfl

private lemma countdownToSingleObj_liftEnd_onePath {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k)
    (hreachN : ∀ v : V, CanReachIn vStar v N)
    (hφ : (countdownToSingleObj vStar N hdeg hk2).IsRightResolver) :
    ∀ (m : ℕ) (y : CountdownVertex V vStar N), m ≤ y.state.timer.val →
      (Prefunctor.liftEnd hφ y (singleObjOnePath hk2 m)).state.timer.val = y.state.timer.val - m
  | 0, y, _ => by
    simp only [singleObjOnePath, Prefunctor.liftEnd_nil, Nat.sub_zero]
  | m + 1, y, hm => by
    have ih := countdownToSingleObj_liftEnd_onePath vStar N hdeg hk2 hreachN hφ m y (by omega)
    let z := Prefunctor.liftEnd hφ y (singleObjOnePath hk2 m)
    have hz_pos : 0 < z.state.timer.val := by dsimp [z]; omega
    let s := countdownStarSome vStar z.state.vertex hz_pos z.state.canReach
    let z' := countdownStepVertex hreachN z s.2
    have hstep :
        Prefunctor.liftEnd hφ z (SingleObj.toHom (⟨1, hk2⟩ : Fin k)).toPath = z' := by
      refine Prefunctor.liftEnd_eq_of_mapPath hφ
        (p := (countdownArrow hreachN z s.2).toPath) rfl ?_
      rw [Prefunctor.mapPath_toPath, Path.cast_rfl_rfl]
      change (SingleObj.toHom (countdownStarEquivFin vStar N hdeg hk2 z.state s)).toPath = _
      rw [countdownStarEquivFin_star vStar N hdeg hk2 z.state hz_pos]
    have hcons :
        Prefunctor.liftEnd hφ y (singleObjOnePath hk2 (m + 1)) = z' := by
      change Prefunctor.liftEnd hφ y
        ((singleObjOnePath hk2 m).cons (SingleObj.toHom (⟨1, hk2⟩ : Fin k))) = z'
      rw [Prefunctor.liftEnd_cons]
      exact hstep
    rw [hcons]
    change (countdownTarget vStar N z.state s.2).val = y.state.timer.val - (m + 1)
    rw [countdownTarget_eq_pred z.state hz_pos]
    dsimp only [z] at ih ⊢
    omega

private lemma countdownToSingleObj_isSynchronizing {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (vStar : V) (N : ℕ)
    (hdeg : HasConstantOutDegree V k) (hk2 : 2 ≤ k)
    (hreachN : ∀ v : V, CanReachIn vStar v N) :
    Prefunctor.IsSynchronizing (countdownToSingleObj_isRightResolver vStar N hdeg hk2 hreachN) := by
  let hφ := countdownToSingleObj_isRightResolver vStar N hdeg hk2 hreachN
  rw [Prefunctor.isSynchronizing_iff_forall_exists_singleton_imageSet hφ]
  intro a
  obtain rfl : a = SingleObj.star (Fin k) := SingleObj.ext
  let w : Path (SingleObj.star (Fin k)) (SingleObj.star (Fin k)) :=
    (SingleObj.toHom (⟨0, by omega⟩ : Fin k)).toPath.comp (singleObjOnePath hk2 N)
  refine ⟨SingleObj.star (Fin k), w, ?_⟩
  have hw_root : ∀ x : CountdownVertex V vStar N,
      Prefunctor.liftEnd hφ x w = countdownRootVertex vStar N := by
    intro x
    let y := Prefunctor.liftEnd hφ x (SingleObj.toHom (⟨0, by omega⟩ : Fin k)).toPath
    have hyN : y.state.timer.val = N :=
      countdownToSingleObj_liftEnd_zero vStar N hdeg hk2 hreachN hφ x
    have hz0 : (Prefunctor.liftEnd hφ x w).state.timer.val = 0 := by
      dsimp [w]
      rw [Prefunctor.liftEnd_comp, Path.cast_rfl_rfl]
      change (Prefunctor.liftEnd hφ y (singleObjOnePath hk2 N)).state.timer.val = 0
      rw [countdownToSingleObj_liftEnd_onePath vStar N hdeg hk2 hreachN hφ N y (by omega), hyN,
        Nat.sub_self]
    have hv : (Prefunctor.liftEnd hφ x w).state.vertex = vStar :=
      eq_of_canReachIn_zero (hz0 ▸ (Prefunctor.liftEnd hφ x w).state.canReach)
    have ht : (Prefunctor.liftEnd hφ x w).state.timer = 0 := Fin.ext hz0
    rcases hres : Prefunctor.liftEnd hφ x w with ⟨⟨v, t, hcan⟩, hr⟩
    rw [hres] at hv ht
    dsimp only at hv ht
    subst hv ht
    rfl
  have hdrop : ∀ (x : CountdownVertex V vStar N)
      (hx : (countdownToSingleObj vStar N hdeg hk2).obj x = SingleObj.star (Fin k)),
      Prefunctor.liftEnd hφ x (w.cast hx.symm rfl) = Prefunctor.liftEnd hφ x w := fun _ _ ↦ rfl
  rintro u₁ hu₁ u₂ hu₂
  obtain ⟨x₁, _, hv₁, rfl⟩ := (Prefunctor.mem_imageSet_iff hφ w _ u₁).mp hu₁
  obtain ⟨x₂, _, hv₂, rfl⟩ := (Prefunctor.mem_imageSet_iff hφ w _ u₂).mp hu₂
  rw [hdrop x₁ hv₁, hdrop x₂ hv₂, hw_root x₁, hw_root x₂]

end CountdownExtension

section MainTheorem

private lemma subsingleton_common_sync_extension {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V) (haper : IsAperiodic V)
    (hdeg : HasConstantOutDegree V k) (hsub : Subsingleton V) :
    ∃ (K : Type u) (_ : Quiver.{v} K) (_ : Finite K) (_ : ∀ a b : K, Finite (a ⟶ b)),
      IsStronglyConnected K ∧ IsSynchronizingFactor V K ∧
        IsSynchronizingFactor (SingleObj (Fin k)) K := by
  have hne : Nonempty V := haper.nonempty
  classical
  let eStar : ∀ u : V, Star u ≃ Fin k := fun u ↦
    Finite.equivFinOfCardEq ((hasConstantOutDegree_iff V k).mp hdeg u)
  let φ : V ⥤q SingleObj (Fin k) :=
    { obj := fun _ ↦ SingleObj.star (Fin k)
      map := fun {u v} f ↦ SingleObj.toHom (eStar u ⟨v, f⟩) }
  have hφ : φ.IsRightResolver := by
    rw [Prefunctor.isRightResolver_iff]
    refine ⟨fun _ ↦ ⟨Classical.arbitrary V, SingleObj.ext⟩, fun u ↦ ?_⟩
    have hcomp : φ.star u = (SingleObj.starEquiv (Fin k) (φ.obj u)).symm ∘ eStar u := by
      funext ⟨v, f⟩
      rw [Function.comp_apply, SingleObj.starEquiv_symm_apply]
      rfl
    rw [hcomp]
    exact (SingleObj.starEquiv (Fin k) (φ.obj u)).symm.bijective.comp (eStar u).bijective
  have hsync : Prefunctor.IsSynchronizing hφ :=
    Prefunctor.IsSynchronizing.of_obj_injective hφ fun _ _ _ ↦ Subsingleton.elim _ _
  refine ⟨V, inferInstance, inferInstance, inferInstance, hV, IsSynchronizingFactor.refl V,
    (isSynchronizingFactor_iff _ _).mpr ⟨φ, hφ, hsync⟩⟩

/-- **Adler–Goodwyn–Weiss common synchronizing extension theorem (constant out-degree)**:
every strongly connected, aperiodic finite quiver `V` of constant out-degree `k` admits a strongly
connected finite quiver `K` (in the same vertex and arrow universes as `V`) such that both `V` and
`SingleObj (Fin k)` are synchronizing right-resolving factors of `K`. -/
theorem exists_common_synchronizing_extension {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V) (haper : IsAperiodic V)
    (hdeg : HasConstantOutDegree V k) :
    ∃ (K : Type u) (_ : Quiver.{v} K) (_ : Finite K) (_ : ∀ a b : K, Finite (a ⟶ b)),
      IsStronglyConnected K ∧ IsSynchronizingFactor V K ∧
        IsSynchronizingFactor (SingleObj (Fin k)) K := by
  by_cases hcard : Nat.card V ≤ 1
  · exact subsingleton_common_sync_extension hV haper hdeg
      (Finite.card_le_one_iff_subsingleton.mp hcard)
  · have hlt : 1 < Nat.card V := Nat.lt_of_not_ge hcard
    have hk2 : 2 ≤ k := two_le_outDegree_of_card_gt_one hV haper hdeg hlt
    let vStar : V := Classical.choice haper.nonempty
    obtain ⟨N, _, hreachN⟩ := exists_uniform_path_length_to hV haper vStar
    have hreachN' : ∀ v : V, CanReachIn vStar v N := hreachN
    let _ : Quiver.{v} (CountdownVertex V vStar N) := instQuiverCountdownVertex vStar N
    let _ : Finite (CountdownVertex V vStar N) := instFiniteCountdownVertex vStar N
    let _ : ∀ a b : CountdownVertex V vStar N, Finite (a ⟶ b) :=
      instFiniteHomCountdownVertex vStar N
    refine ⟨CountdownVertex V vStar N, instQuiverCountdownVertex vStar N,
      instFiniteCountdownVertex vStar N, instFiniteHomCountdownVertex vStar N,
      isStronglyConnected_countdownVertex vStar N hreachN',
      (isSynchronizingFactor_iff _ _).mpr ⟨countdownToBase vStar N,
        countdownToBase_isRightResolver vStar N hV hreachN',
        countdownToBase_isSynchronizing vStar N hV hdeg hk2 hreachN'⟩,
      (isSynchronizingFactor_iff _ _).mpr ⟨countdownToSingleObj vStar N hdeg hk2,
        countdownToSingleObj_isRightResolver vStar N hdeg hk2 hreachN',
        countdownToSingleObj_isSynchronizing vStar N hdeg hk2 hreachN'⟩⟩

/-- Any right-resolving factor `W` of a single-vertex quiver `SingleObj α` is quiver-isomorphic to
`SingleObj α`. -/
theorem equiv_singleObj_of_isRightResolvingFactor {α : Type*} {W : Type u} [Quiver.{v} W]
    (h : IsRightResolvingFactor W (SingleObj α)) :
    Nonempty (Quiver.Equiv (SingleObj α) W) := by
  rw [isRightResolvingFactor_iff] at h
  obtain ⟨φ, hφ⟩ := h
  exact ⟨(hφ.isIso_of_obj_bijective ⟨fun _ _ _ ↦ SingleObj.ext, hφ.obj_surjective⟩).equiv⟩

/-- If `M` is a synchronizing factor of both `V` and `SingleObj α`, then `SingleObj α` is a
synchronizing factor of `V`. -/
theorem isSynchronizingFactor_singleObj_of_common_factor {α : Type*} {V : Type u₁} [Quiver.{v₁} V]
    {M : Type u₂} [Quiver.{v₂} M] (hMV : IsSynchronizingFactor M V)
    (hMα : IsSynchronizingFactor M (SingleObj α)) : IsSynchronizingFactor (SingleObj α) V := by
  obtain ⟨e⟩ := equiv_singleObj_of_isRightResolvingFactor hMα.isRightResolvingFactor
  exact (IsSynchronizingFactor.congr_left e).mpr hMV

end MainTheorem

section Examples

/-- Concrete non-vacuity check on `TwoResetVertex` (`|V| = 2`): existence of a strongly connected
finite common synchronizing extension of `TwoResetVertex` and `SingleObj (Fin 2)`. -/
theorem exists_common_synchronizing_extension_twoResetVertex :
    ∃ (K : Type) (_ : Quiver.{0} K) (_ : Finite K) (_ : ∀ a b : K, Finite (a ⟶ b)),
      IsStronglyConnected K ∧ IsSynchronizingFactor TwoResetVertex K ∧
        IsSynchronizingFactor (SingleObj (Fin 2)) K := by
  have : ∀ a b : TwoResetVertex, Finite (a ⟶ b) :=
    fun _ _ ↦ @Finite.of_subsingleton _ ⟨fun _ _ ↦ rfl⟩
  exact exists_common_synchronizing_extension isStronglyConnected_twoResetVertex
    isAperiodic_twoResetVertex hasConstantOutDegree_twoResetVertex

/-- Concrete non-vacuity check on `SingleObj (Fin 2)` (`|V| = 1`): existence of a strongly
connected finite common synchronizing extension of `SingleObj (Fin 2)` with itself. -/
theorem exists_common_synchronizing_extension_singleObj_two :
    ∃ (K : Type) (_ : Quiver.{0} K) (_ : Finite K) (_ : ∀ a b : K, Finite (a ⟶ b)),
      IsStronglyConnected K ∧ IsSynchronizingFactor (SingleObj (Fin 2)) K ∧
        IsSynchronizingFactor (SingleObj (Fin 2)) K := by
  have : Finite (SingleObj (Fin 2)) :=
    Finite.of_equiv Unit ⟨fun _ ↦ SingleObj.star (Fin 2), fun _ ↦ (),
      fun _ ↦ rfl, fun _ ↦ SingleObj.ext⟩
  have : ∀ a b : SingleObj (Fin 2), Finite (a ⟶ b) := fun a b ↦ by
    obtain rfl : a = SingleObj.star (Fin 2) := SingleObj.ext
    obtain rfl : b = SingleObj.star (Fin 2) := SingleObj.ext
    exact Finite.of_equiv (Fin 2) SingleObj.toHom.symm
  exact exists_common_synchronizing_extension (isStronglyConnected_singleObj_fin (by decide))
    (isAperiodic_singleObj_fin (by decide)) (hasConstantOutDegree_singleObj_fin 2)

end Examples

end Quiver
