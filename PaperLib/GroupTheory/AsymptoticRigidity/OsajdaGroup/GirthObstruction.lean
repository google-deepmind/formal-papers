module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Girth Obstruction to Yu's Property A

Proves that any discrete group admitting injective bounded-jump embeddings of finite nonempty
simple graphs with vertex degrees in `[3, D]` and arbitrarily large girth fails Yu's Property
$\mathrm{A}$.

Unlike bounded-degree expanders (which cannot embed into Haagerup groups), large-girth graphs of
minimum degree at least `3` need not expand globally: every subset of size `≤ M < girth` induces a
forest, so every small subset has vertex-to-edge expansion at least `1`, which suffices for the
discrete coarea refutation of Property $\mathrm{A}$.

## Main declarations

* `Group.HasNoShortSimpleCycle`: absence of simple cycles of length in `[3, M]`.
* `Group.edgeBoundary_ge_card_of_noShortSimpleCycle`: every subset of size `≤ M` in a graph with
  minimum degree `≥ 3` and girth `> M` has directed edge boundary at least its cardinality.
* `Group.not_propertyA_witness_of_injective_highGirth`: refutation of Yu's Property $\mathrm{A}$
  from injective bounded-jump embeddings of finite graphs with `3 ≤ deg ≤ D` and girth `→ ∞`.
-/

@[expose] public section

namespace Group

section ForestExpansion

/-- A symmetric irreflexive graph `(V, adj)` has no simple cycle of length in `[3, M]`. -/
def HasNoShortSimpleCycle {V : Type*} (adj : V → V → Prop) (M : ℕ) : Prop :=
  ∀ (k : ℕ) (c : Fin k → V) (hk : 3 ≤ k), k ≤ M → Function.Injective c →
    (∀ i : Fin k, adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) → False

private lemma exists_deg_le_one_of_noShortSimpleCycle {V : Type*}
    (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ u, ¬ adj u u) {M : ℕ} (hgirth : HasNoShortSimpleCycle adj M)
    (T : Finset V) (hTne : T.Nonempty) (hTcard : T.card ≤ M) :
    ∃ u ∈ T, (T.filter (fun v ↦ adj u v)).card ≤ 1 := by
  classical
  by_contra hall
  push Not at hall
  have hge2 : ∀ u ∈ T, 2 ≤ (T.filter (fun v ↦ adj u v)).card := fun u hu ↦ hall u hu
  let v₀ : {x : V // x ∈ T} := ⟨hTne.choose, hTne.choose_spec⟩
  have hpick1 : ∀ u : {x : V // x ∈ T}, ∃ w : {x : V // x ∈ T}, adj u.val w.val := by
    intro u
    have hpos : 0 < (T.filter (fun v ↦ adj u.val v)).card := by have := hge2 u.val u.property; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨w, (Finset.mem_filter.mp hw).1⟩, (Finset.mem_filter.mp hw).2⟩
  have hpick2 : ∀ u prev : {x : V // x ∈ T},
      ∃ w : {x : V // x ∈ T}, adj u.val w.val ∧ w ≠ prev := by
    intro u prev
    have hcard : 2 ≤ (T.filter (fun v ↦ adj u.val v)).card := hge2 u.val u.property
    have herase : 0 < ((T.filter (fun v ↦ adj u.val v)).erase prev.val).card := by
      have hle := Finset.pred_card_le_card_erase (s := T.filter (fun v ↦ adj u.val v)) (a :=
        prev.val)
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase
    rcases Finset.mem_erase.mp hw with ⟨hne, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hwT, hadj⟩
    exact ⟨⟨w, hwT⟩, hadj, fun heq ↦ hne (congrArg Subtype.val heq)⟩
  let step : {x : V // x ∈ T} × {x : V // x ∈ T} → {x : V // x ∈ T} × {x : V // x ∈ T} :=
    fun p ↦ (p.2, (hpick2 p.2 p.1).choose)
  let p₀ : {x : V // x ∈ T} × {x : V // x ∈ T} := (v₀, (hpick1 v₀).choose)
  let seq : ℕ → {x : V // x ∈ T} × {x : V // x ∈ T} := fun n ↦ Nat.rec p₀ (fun _ p ↦ step p) n
  let w : ℕ → {x : V // x ∈ T} := fun n ↦ (seq n).1
  have hw_snd : ∀ n : ℕ, (seq n).2 = w (n + 1) := fun _ ↦ rfl
  have hw_adj : ∀ n : ℕ, adj (w n).val (w (n + 1)).val := by
    intro n
    rw [← hw_snd n]
    cases n with
    | zero => exact (hpick1 v₀).choose_spec
    | succ k => exact (hpick2 (seq k).2 (seq k).1).choose_spec.1
  have hw_noback : ∀ n : ℕ, w (n + 2) ≠ w n := by
    intro n
    exact (hpick2 (seq n).2 (seq n).1).choose_spec.2
  have hrep : ∃ d : ℕ, 0 < d ∧ d ≤ T.card ∧ ∃ i : ℕ, i + d ≤ T.card ∧ w i = w (i + d) := by
    let f : Fin (T.card + 1) → {x : V // x ∈ T} := fun i ↦ w i.val
    have hlt : Fintype.card {x : V // x ∈ T} < Fintype.card (Fin (T.card + 1)) := by
      simp [Fintype.card_coe]
    obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
    · refine ⟨b.val - a.val, by omega, by omega, a.val, by omega, ?_⟩
      simpa [f, Nat.add_sub_cancel' (le_of_lt hlt')] using hfeq
    · refine ⟨a.val - b.val, by omega, by omega, b.val, by omega, ?_⟩
      simpa [f, Nat.add_sub_cancel' (le_of_lt hgt')] using hfeq.symm
  let d : ℕ := Nat.find hrep
  obtain ⟨hd_pos, hd_le_T, i₀, _, hwi⟩ :
      0 < d ∧ d ≤ T.card ∧ ∃ i : ℕ, i + d ≤ T.card ∧ w i = w (i + d) := Nat.find_spec hrep
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ d' ≤ T.card ∧ ∃ i : ℕ, i + d' ≤ T.card ∧ w i = w (i + d')) :=
    fun d' hlt' ↦ Nat.find_min hrep hlt'
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt3
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1] at hwi
      have hadj := hw_adj i₀
      rw [← hwi] at hadj
      exact hirr _ hadj
    · rw [h2] at hwi
      exact hw_noback i₀ hwi.symm
  let c : Fin d → V := fun t ↦ (w (i₀ + t.val)).val
  have hcinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    have hweq : w (i₀ + a.val) = w (i₀ + b.val) := Subtype.ext hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · refine hd_min (b.val - a.val) (by omega) ⟨by omega, by omega, i₀ + a.val, by omega, ?_⟩
      have heq : i₀ + a.val + (b.val - a.val) = i₀ + b.val := by omega
      rw [heq]; exact hweq
    · refine hd_min (a.val - b.val) (by omega) ⟨by omega, by omega, i₀ + b.val, by omega, ?_⟩
      have heq : i₀ + b.val + (a.val - b.val) = i₀ + a.val := by omega
      rw [heq]; exact hweq.symm
  have hcadj : ∀ t : Fin d, adj (c t) (c ⟨(t.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases hlast : t.val + 1 = d
    · have hmod : (t.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
      dsimp [c]
      simp only [hmod, add_zero]
      have h1 := hw_adj (i₀ + t.val)
      have heq : i₀ + t.val + 1 = i₀ + d := by omega
      rw [heq, ← hwi] at h1
      exact h1
    · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp [c]
      simp only [hmod]
      have h1 := hw_adj (i₀ + t.val)
      simpa [Nat.add_assoc] using h1
  exact hgirth d c hd_ge3 (hd_le_T.trans hTcard) hcinj hcadj

private lemma internal_edges_le_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    {M : ℕ} (hgirth : HasNoShortSimpleCycle adj M)
    (T : Finset V) (hTcard : T.card ≤ M) :
    (Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∈ T ∧ adj p.1 p.2)).card ≤ 2 * T.card := by
  suffices h : ∀ n : ℕ, ∀ T : Finset V, T.card = n → T.card ≤ M →
      (Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∈ T ∧ adj p.1 p.2)).card ≤ 2 * T.card
    from h T.card T rfl hTcard
  intro n
  induction n with
  | zero =>
    intro T h0 _
    have hemp : T = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp]
  | succ n ih =>
    intro T hcard hleM
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huT, hdeg_u⟩ := exists_deg_le_one_of_noShortSimpleCycle adj hirr hgirth T hne hleM
    let T' : Finset V := T.erase u
    have hT'card : T'.card = n := by rw [Finset.card_erase_of_mem huT, hcard]; omega
    let E_T := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∈ T ∧ adj p.1 p.2)
    let E_T' := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T' ∧ p.2 ∈ T' ∧ adj p.1 p.2)
    have hih : E_T'.card ≤ 2 * T'.card := ih T' hT'card (by omega)
    let E_out := (T.filter (fun v ↦ adj u v)).image (fun v ↦ (u, v))
    let E_in := (T.filter (fun v ↦ adj u v)).image (fun v ↦ (v, u))
    have hsub : E_T ⊆ E_T' ∪ (E_out ∪ E_in) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hadj⟩
      by_cases h1 : p.1 = u
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hp2, h1 ▸ hadj⟩, ?_⟩
        exact Prod.ext h1.symm rfl
      · by_cases h2 : p.2 = u
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
            ⟨hp1, hsym _ _ (h2 ▸ hadj)⟩, ?_⟩
          exact Prod.ext rfl h2.symm
        · refine Finset.mem_union_left _ ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_erase.mpr ⟨h1, hp1⟩, Finset.mem_erase.mpr ⟨h2, hp2⟩, hadj⟩
    have h1 : E_T.card ≤ E_T'.card + E_out.card + E_in.card := by
      calc E_T.card ≤ (E_T' ∪ (E_out ∪ E_in)).card := Finset.card_le_card hsub
        _ ≤ E_T'.card + (E_out ∪ E_in).card := Finset.card_union_le _ _
        _ ≤ E_T'.card + (E_out.card + E_in.card) := by
            have := Finset.card_union_le E_out E_in; omega
        _ = E_T'.card + E_out.card + E_in.card := by omega
    have hout : E_out.card ≤ 1 := (Finset.card_image_le).trans hdeg_u
    have hin : E_in.card ≤ 1 := (Finset.card_image_le).trans hdeg_u
    change E_T.card ≤ 2 * T.card
    omega

/-- In a finite symmetric irreflexive graph with minimum degree `≥ 3` and girth `> M`, every subset
`T` of cardinality `≤ M` has directed edge boundary at least `|T|`. -/
theorem edgeBoundary_ge_card_of_noShortSimpleCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (hminDeg : ∀ u : V, 3 ≤ (Finset.univ.filter (fun v ↦ adj u v)).card)
    {M : ℕ} (hgirth : HasNoShortSimpleCycle adj M)
    (T : Finset V) (hTcard : T.card ≤ M) :
    T.card ≤ (Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.1 p.2)).card := by
  let E_all := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ adj p.1 p.2)
  let E_in := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∈ T ∧ adj p.1 p.2)
  let E_out := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.1 p.2)
  have hpart : E_all.card = E_in.card + E_out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [E_all, E_in, E_out, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2.1
  have hall_eq : E_all.card = ∑ u ∈ T, (Finset.univ.filter (fun v ↦ adj u v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E_all) (t := T)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hpu⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu ▸ (Finset.mem_filter.mp hpE).2.2⟩
    · intro p₁ hp₁ p₂ hp₂ h2
      have h1 : p₁.1 = u := (Finset.mem_filter.mp hp₁).2
      have h1' : p₂.1 = u := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h1'.symm) h2
    · intro v hv
      exact ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩
  have hge3 : 3 * T.card ≤ E_all.card := by
    rw [hall_eq]
    calc 3 * T.card = ∑ _u ∈ T, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ T, (Finset.univ.filter (fun v ↦ adj u v)).card :=
          Finset.sum_le_sum fun u _ ↦ hminDeg u
  have hin_le : E_in.card ≤ 2 * T.card :=
    internal_edges_le_two_mul_card adj hsym hirr hgirth T hTcard
  change T.card ≤ E_out.card
  omega

end ForestExpansion

section SmallSupportCoarea

private lemma sum_cut_symm {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u)
    (S : Finset V) :
    (∑ u : V, ∑ v : V, if adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
      ∑ u : V, ∑ v : V, if adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hiff : (adj v u ∧ v ∉ S ∧ u ∈ S) ↔ (adj u v ∧ u ∈ S ∧ v ∉ S) :=
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hsym v u h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨hsym u v h1, h3, h2⟩⟩
  simp [hiff]

private lemma sum_cut_eq_card_real {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) :
    (∑ u : V, ∑ v : V, if adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2)).card : ℝ) := by
  rw [show (∑ u : V, ∑ v : V, if adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
      ∑ p : V × V, if adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0 from
      (Finset.sum_product' _ _ _).symm]
  have h : (∑ p : V × V, if adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0) =
      ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hiff : (adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S) ↔ (p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2) := by
      tauto
    simp [hiff]
  rw [h, Finset.sum_boole]

/-- Discrete coarea inequality for nonnegative functions supported on sets of cardinality `≤ M`
in a graph where every subset of cardinality `≤ M` has edge boundary `≥ |T|`. -/
theorem discrete_coarea_of_smallSubsetExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : ∀ u v, adj u v → adj v u)
    {M : ℕ}
    (hexp : ∀ T : Finset V, T.card ≤ M →
      T.card ≤ (Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.1 p.2)).card)
    (g : V → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hsupp : (Finset.univ.filter (fun u ↦ 0 < g u)).card ≤ M) :
    2 * (∑ u : V, g u) ≤
      ∑ u : V, ∑ v : V, if adj u v then |g u - g v| else 0 := by
  classical
  have hrec : ∀ k : ℕ, ∀ f : V → ℝ,
      (∀ u, 0 ≤ f u) →
      (Finset.univ.filter (fun u ↦ 0 < f u)).card ≤ M →
      ((Finset.univ.filter (fun u ↦ 0 < f u)).image f).card ≤ k →
      2 * (∑ u : V, f u) ≤
        ∑ u : V, ∑ v : V, if adj u v then |f u - f v| else 0 := by
    intro k
    induction k with
    | zero =>
      intro f hf0 _ himg
      have hfzero : ∀ u : V, f u = 0 := by
        intro u
        by_contra hne
        have hpos : 0 < f u := lt_of_le_of_ne (hf0 u) (Ne.symm hne)
        have hmem : f u ∈ (Finset.univ.filter (fun w ↦ 0 < f w)).image f :=
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
        have hcardpos : 0 < ((Finset.univ.filter (fun w ↦ 0 < f w)).image f).card :=
          Finset.card_pos.mpr ⟨f u, hmem⟩
        omega
      simp [hfzero]
    | succ k ih =>
      intro f hf0 hf_supp hf_img
      let S := Finset.univ.filter (fun u : V ↦ 0 < f u)
      by_cases hSne : S.Nonempty
      · let m : ℝ := S.inf' hSne f
        obtain ⟨u₀, hu₀S, hu₀eq⟩ := Finset.exists_mem_eq_inf' hSne f
        have hm_pos : 0 < m := by
          change 0 < S.inf' hSne f
          rw [hu₀eq]
          exact (Finset.mem_filter.mp hu₀S).2
        have hm_le : ∀ u ∈ S, m ≤ f u := fun u hu ↦ Finset.inf'_le f hu
        let f' : V → ℝ := fun u ↦ if u ∈ S then f u - m else 0
        have hf'0 : ∀ u : V, 0 ≤ f' u := fun u ↦ by
          by_cases hu : u ∈ S
          · simp only [f', hu, ↓reduceIte]; linarith [hm_le u hu]
          · simp only [f', hu, ↓reduceIte, le_refl]
        have hS'_sub : Finset.univ.filter (fun u : V ↦ 0 < f' u) ⊆ S := by
          intro u hu
          have hpos : 0 < f' u := (Finset.mem_filter.mp hu).2
          by_contra huS
          simp [f', huS] at hpos
        have hf'_supp : (Finset.univ.filter (fun u : V ↦ 0 < f' u)).card ≤ M :=
          (Finset.card_le_card hS'_sub).trans hf_supp
        have hf'_img : ((Finset.univ.filter (fun u : V ↦ 0 < f' u)).image f').card ≤ k := by
          let imgS := S.image f
          let imgS' := (Finset.univ.filter (fun u : V ↦ 0 < f' u)).image f'
          have hsub : imgS'.image (fun x ↦ x + m) ⊆ imgS.erase m := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have huS : u ∈ S := hS'_sub hu
            have hpos : 0 < f' u := (Finset.mem_filter.mp hu).2
            have hfu : f' u + m = f u := by simp [f', huS]
            rw [hfu]
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨u, huS, rfl⟩⟩
            linarith [hpos, hfu]
          have hm_mem : m ∈ imgS := Finset.mem_image.mpr ⟨u₀, hu₀S, hu₀eq.symm⟩
          have hinj : Function.Injective (fun x : ℝ ↦ x + m) := add_left_injective m
          have himg_le : imgS.card ≤ k + 1 := hf_img
          calc imgS'.card = (imgS'.image (fun x ↦ x + m)).card :=
                  (Finset.card_image_of_injective imgS' hinj).symm
            _ ≤ (imgS.erase m).card := Finset.card_le_card hsub
            _ = imgS.card - 1 := Finset.card_erase_of_mem hm_mem
            _ ≤ k := by omega
        have hih := ih f' hf'0 hf'_supp hf'_img
        have hsum_f : (∑ u : V, f u) = (∑ u : V, f' u) + m * (S.card : ℝ) := by
          have hpt : ∀ u : V, f u = f' u + (if u ∈ S then m else 0) := by
            intro u
            by_cases hu : u ∈ S
            · simp [f', hu]
            · have hle : f u ≤ 0 := by
                by_contra hlt; push Not at hlt
                exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              have h0 : f u = 0 := le_antisymm hle (hf0 u)
              simp [f', hu, h0]
          calc (∑ u : V, f u) = ∑ u : V, (f' u + if u ∈ S then m else 0) :=
                  Finset.sum_congr rfl fun u _ ↦ hpt u
            _ = (∑ u : V, f' u) + ∑ u : V, (if u ∈ S then m else 0) := Finset.sum_add_distrib
            _ = (∑ u : V, f' u) + m * (S.card : ℝ) := by
                  congr 1
                  rw [← Finset.sum_filter,
                    show Finset.univ.filter (fun u : V ↦ u ∈ S) = S by ext; simp,
                    Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hdiff_split : ∀ u v : V,
            (if adj u v then |f u - f v| else 0) =
              (if adj u v then |f' u - f' v| else 0) +
              m * (if adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
              m * (if adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := by
          intro u v
          by_cases hadj : adj u v
          · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
            · simp only [hadj, hu, hv, not_true_eq_false, and_false, and_true,
                ↓reduceIte, mul_zero, add_zero, f']
              congr 1; ring
            · have hv0 : f v = 0 := by
                have hle : f v ≤ 0 := by
                  by_contra hlt; push Not at hlt
                  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                exact le_antisymm hle (hf0 v)
              have hfu_ge : m ≤ f u := hm_le u hu
              simp only [hadj, hu, hv, not_false_eq_true, and_self, and_false,
                ↓reduceIte, mul_one, mul_zero, add_zero, f', hv0, sub_zero]
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              ring
            · have hu0 : f u = 0 := by
                have hle : f u ≤ 0 := by
                  by_contra hlt; push Not at hlt
                  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                exact le_antisymm hle (hf0 u)
              have hfv_ge : m ≤ f v := hm_le v hv
              simp only [hadj, hu, hv, not_false_eq_true, and_self, false_and, true_and,
                ↓reduceIte, mul_one, mul_zero, add_zero, f', hu0, zero_sub, abs_neg]
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              ring
            · have hu0 : f u = 0 := by
                have hle : f u ≤ 0 := by
                  by_contra hlt; push Not at hlt
                  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                exact le_antisymm hle (hf0 u)
              have hv0 : f v = 0 := by
                have hle : f v ≤ 0 := by
                  by_contra hlt; push Not at hlt
                  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                exact le_antisymm hle (hf0 v)
              simp [hadj, hu, hv, f', hu0, hv0]
          · simp [hadj]
        have htot : (∑ u : V, ∑ v : V, if adj u v then |f u - f v| else 0) =
            (∑ u : V, ∑ v : V, if adj u v then |f' u - f' v| else 0) +
            2 * m * ((Finset.univ.filter
              (fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2)).card : ℝ) := by
          have h1 : (∑ u : V, ∑ v : V, if adj u v then |f u - f v| else 0) =
              (∑ u : V, ∑ v : V, if adj u v then |f' u - f' v| else 0) +
              m * (∑ u : V, ∑ v : V, if adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
              m * (∑ u : V, ∑ v : V, if adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := by
            simp_rw [hdiff_split, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [h1, sum_cut_symm adj hsym S, sum_cut_eq_card_real adj S]
          ring
        have hexpS : (S.card : ℝ) ≤
            ((Finset.univ.filter
              (fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2)).card : ℝ) := by
          exact_mod_cast hexp S hf_supp
        rw [hsum_f, htot]
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        have hfzero : ∀ u : V, f u = 0 := by
          intro u
          by_contra hne
          have hpos : 0 < f u := lt_of_le_of_ne (hf0 u) (Ne.symm hne)
          have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          rw [hSne] at hmem
          exact Finset.notMem_empty u hmem
        simp [hfzero]
  exact hrec _ g hg0 hsupp le_rfl

end SmallSupportCoarea

section HighGirthObstruction

/-- **High-Girth Obstruction to Yu's Property $\mathrm{A}$**:
if a discrete group `Γ` admits, for every girth threshold `M : ℕ`, a finite nonempty symmetric
irreflexive graph `(V, adj)` with vertex degrees in `[3, D]` and no simple cycle of length in
`[3, M]`, together with an injective map `f : V → Γ` whose edge jumps `(f u)⁻¹ * f v` all lie in a
fixed finite set `K : Finset Γ`, then `Γ` cannot admit `(K, 1 / (D + 1))`-Property-$\mathrm{A}$
witnesses. -/
theorem not_propertyA_witness_of_injective_highGirth {Γ : Type*} [Group Γ]
    (K : Finset Γ) (D : ℕ)
    (hgraphs : ∀ M : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (adj : V → V → Prop) (_ : DecidableRel adj),
      Nonempty V ∧
      (∀ u v, adj u v → adj v u) ∧
      (∀ u, ¬ adj u u) ∧
      (∀ u, 3 ≤ (Finset.univ.filter (fun v ↦ adj u v)).card) ∧
      (∀ u, (Finset.univ.filter (fun v ↦ adj u v)).card ≤ D) ∧
      HasNoShortSimpleCycle adj M ∧
      ∃ f : V → Γ, Function.Injective f ∧ ∀ u v, adj u v → (f u)⁻¹ * f v ∈ K) :
    ¬ (∃ (S : Finset Γ) (η : Γ → Γ → ℝ),
        (∀ x z : Γ, 0 ≤ η x z) ∧
        (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < 1 / ((D : ℝ) + 1)) := by
  classical
  rintro ⟨S, η, hnonneg, hsupp, hsum1, hvar⟩
  obtain ⟨V, _, _, adj, _, hVne, hsym, hirr, hminDeg, hmaxDeg, hgirth, f, hfinj, hfjump⟩ :=
    hgraphs S.card
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hVne
    exact_mod_cast this
  let Z : Finset Γ := Finset.univ.biUnion (fun u : V ↦ S.image (fun s ↦ f u * s))
  have hsuppZ : ∀ u : V, Function.support (η (f u)) ⊆ (Z : Set Γ) := by
    intro u z hz
    rcases hsupp (f u) hz with ⟨s, hs, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)
  have hsumZ_eq_one : ∀ u : V, ∑ z ∈ Z, η (f u) z = 1 := by
    intro u
    rw [← finsum_eq_sum_of_support_subset (η (f u)) (hsuppZ u), hsum1 (f u)]
  have hexp : ∀ T : Finset V, T.card ≤ S.card →
      T.card ≤ (Finset.univ.filter (fun p : V × V ↦ p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.1 p.2)).card :=
    edgeBoundary_ge_card_of_noShortSimpleCycle adj hsym hirr hminDeg hgirth
  have hcoarea_z : ∀ z : Γ,
      2 * (∑ u : V, η (f u) z) ≤
        ∑ u : V, ∑ v : V, if adj u v then |η (f u) z - η (f v) z| else 0 := by
    intro z
    refine discrete_coarea_of_smallSubsetExpansion adj hsym hexp
      (fun u ↦ η (f u) z) (fun u ↦ hnonneg (f u) z) ?_
    have hsub : (Finset.univ.filter (fun u : V ↦ 0 < η (f u) z)).image f ⊆
        S.image (fun s ↦ z * s⁻¹) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hzmem : z ∈ Function.support (η (f u)) := ne_of_gt (Finset.mem_filter.mp hu).2
      rcases hsupp (f u) hzmem with ⟨s, hs, hEq⟩
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      rw [← hEq, mul_inv_cancel_right]
    calc (Finset.univ.filter (fun u : V ↦ 0 < η (f u) z)).card
        = ((Finset.univ.filter (fun u : V ↦ 0 < η (f u) z)).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (S.image (fun s ↦ z * s⁻¹)).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  have hsum_coarea :
      2 * (Fintype.card V : ℝ) ≤
        ∑ u : V, ∑ v : V, if adj u v then ∑ z ∈ Z, |η (f u) z - η (f v) z| else 0 := by
    calc 2 * (Fintype.card V : ℝ)
        = 2 * ∑ u : V, (1 : ℝ) := by simp
      _ = 2 * ∑ u : V, ∑ z ∈ Z, η (f u) z := by
            congr 1; exact Finset.sum_congr rfl fun u _ ↦ (hsumZ_eq_one u).symm
      _ = ∑ z ∈ Z, (2 * ∑ u : V, η (f u) z) := by rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ z ∈ Z, ∑ u : V, ∑ v : V, if adj u v then |η (f u) z - η (f v) z| else 0 :=
            Finset.sum_le_sum fun z _ ↦ hcoarea_z z
      _ = ∑ u : V, ∑ v : V, ∑ z ∈ Z, if adj u v then |η (f u) z - η (f v) z| else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, if adj u v then ∑ z ∈ Z, |η (f u) z - η (f v) z| else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h : adj u v <;> simp [h]
  have hedge_var : ∀ u v : V, adj u v →
      ∑ z ∈ Z, |η (f u) z - η (f v) z| ≤ 1 / ((D : ℝ) + 1) := by
    intro u v huv
    have hk : (f u)⁻¹ * f v ∈ K := hfjump u v huv
    have hmul : f u * ((f u)⁻¹ * f v) = f v := mul_inv_cancel_left (f u) (f v)
    have hsupp_diff : Function.support (fun z ↦ |η (f u * ((f u)⁻¹ * f v)) z - η (f u) z|) ⊆
        (Z : Set Γ) := by
      intro z hz
      rw [hmul] at hz
      have hne : η (f v) z ≠ 0 ∨ η (f u) z ≠ 0 := by
        by_contra h; push Not at h; simp [h.1, h.2] at hz
      rcases hne with hv | hu
      · exact hsuppZ v hv
      · exact hsuppZ u hu
    have hlt := hvar (f u) hk
    rw [finsum_eq_sum_of_support_subset _ hsupp_diff] at hlt
    have heq : (∑ z ∈ Z, |η (f u) z - η (f v) z|) =
        ∑ z ∈ Z, |η (f u * ((f u)⁻¹ * f v)) z - η (f u) z| :=
      Finset.sum_congr rfl fun z _ ↦ by rw [hmul, abs_sub_comm]
    rw [heq]
    exact le_of_lt hlt
  have hupper :
      (∑ u : V, ∑ v : V, if adj u v then ∑ z ∈ Z, |η (f u) z - η (f v) z| else 0) ≤
        (D : ℝ) * (1 / ((D : ℝ) + 1)) * (Fintype.card V : ℝ) := by
    calc ∑ u : V, ∑ v : V, (if adj u v then ∑ z ∈ Z, |η (f u) z - η (f v) z| else 0)
        ≤ ∑ u : V, ∑ v : V, (if adj u v then (1 : ℝ) / ((D : ℝ) + 1) else 0) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          by_cases h : adj u v
          · simp only [h, ↓reduceIte]; exact hedge_var u v h
          · simp [h]
      _ = ∑ u : V, ((Finset.univ.filter (fun v ↦ adj u v)).card : ℝ) * (1 / ((D : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _u : V, (D : ℝ) * (1 / ((D : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmaxDeg u)) (by positivity)
      _ = (D : ℝ) * (1 / ((D : ℝ) + 1)) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hcomb : 2 * (Fintype.card V : ℝ) ≤
      (D : ℝ) * (1 / ((D : ℝ) + 1)) * (Fintype.card V : ℝ) :=
    hsum_coarea.trans hupper
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hstrict : (D : ℝ) * (1 / ((D : ℝ) + 1)) < 1 := by
    rw [mul_div_assoc', div_lt_iff₀ hDpos]
    nlinarith
  nlinarith

end HighGirthObstruction

end Group
