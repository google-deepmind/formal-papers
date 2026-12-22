module

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring

/-!
# Connectedness, Bipartiteness, and Clique Numbers of Integral Circulant Graphs

This module develops the structural, connectedness, bipartiteness, and clique-number theory of
integral circulant gcd-graphs `SimpleGraph.icgGraph n D` on `ZMod n` and unitary Cayley graphs
`SimpleGraph.unitaryCayleyGraph n` under standard Lean axioms:

1. **Divisor lattice operations and scaling embeddings**: monotonicity, empty-set and union
   identities for `SimpleGraph.icgGraph`, together with the canonical induced divisor-scaling
   embeddings `SimpleGraph.icgGraphScaleEmbedding` and
   `SimpleGraph.unitaryCayleyToIcgSingletonEmbedding` mapping `u : ZMod (n / d)` to
   `((d * u.val : ℕ) : ZMod n)`.
2. **Connectedness and bipartiteness**: Hwang's connectedness characterization
   (`(icgGraph n D).Connected ↔ D.gcd id = 1` for proper divisor sets `D` and `2 ≤ n`) and the
   Saxena–Severini–Shparlinski bipartiteness criterion (`Even n ∧ ∀ d ∈ D, Odd d` when
   `D.gcd id = 1`).
3. **Clique numbers**: the Klotz–Sander formula `(unitaryCayleyGraph n).cliqueNum = n.minFac` for
   `2 ≤ n`, the single-divisor formula `(icgGraph n {d}).cliqueNum = (n / d).minFac` for proper
   divisors `d ∣ n`, and the Bašić–Ilić incomparable two-divisor clique dichotomy
   `SimpleGraph.isClique_icgGraph_pair_iff_or` and formula
   `(icgGraph n {d₁, d₂}).cliqueNum = max (n / d₁).minFac (n / d₂).minFac` when `¬ d₁ ∣ d₂` and
   `¬ d₂ ∣ d₁`.
4. **Sharpness and non-vacuity witnesses**: the disconnected bipartite witness `icgGraph 12 {6}`,
   the connected bipartite witness `icgGraph 12 {1, 3}`, the incomparable two-divisor witness
   `icgGraph 12 {4, 6}` of clique number `3`, and the divisibility-sharpness witness
   `icgGraph 12 {1, 2}` whose clique number `3` strictly exceeds
   `max (12 / 1).minFac (12 / 2).minFac = 2`.

## Main declarations

* `SimpleGraph.icgGraph_empty`, `SimpleGraph.icgGraph_mono`, `SimpleGraph.icgGraph_union`,
  `SimpleGraph.icgGraphScaleEmbedding`, `SimpleGraph.unitaryCayleyToIcgSingletonEmbedding`:
  structural operations and divisor-scaling induced embeddings for integral circulant graphs.
* `SimpleGraph.connected_icgGraph_iff`, `SimpleGraph.isBipartite_icgGraph_iff_of_connected`:
  exact arithmetic characterizations of connectedness and bipartiteness.
* `SimpleGraph.cliqueNum_unitaryCayleyGraph`, `SimpleGraph.cliqueNum_icgGraph_singleton_one`,
  `SimpleGraph.cliqueNum_icgGraph_singleton`, `SimpleGraph.isClique_icgGraph_pair_iff_or`,
  `SimpleGraph.cliqueNum_icgGraph_pair_of_not_dvd`: exact clique-number formulas and incomparable
  two-divisor clique dichotomy.
* `SimpleGraph.isBipartite_icgGraph_twelve_six`, `SimpleGraph.not_connected_icgGraph_twelve_six`,
  `SimpleGraph.connected_and_isBipartite_icgGraph_twelve_one_three`,
  `SimpleGraph.cliqueNum_icgGraph_twelve_four_six`,
  `SimpleGraph.cliqueNum_icgGraph_twelve_one_two`,
  `SimpleGraph.cliqueNum_icgGraph_twelve_one_two_gt_max`: concrete sharpness and non-vacuity
  witnesses.

## References

* Milan Bašić, *On uniquely colorable Cayley graphs*, arXiv:2609.03184 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Divisor Lattice Operations and Scaling Embeddings -/

section IcgStructure

private lemma gcd_neg_val_eq {n : ℕ} [NeZero n] (z : ZMod n) :
    Nat.gcd (-z).val n = Nat.gcd z.val n := by
  rw [ZMod.neg_val]
  split_ifs with hz
  · subst hz; simp
  · have hle : z.val ≤ n := (ZMod.val_lt z).le
    have hsub := Nat.gcd_sub_self_right (m := n - z.val) (n := n) (Nat.sub_le n z.val)
    rw [Nat.sub_sub_self hle] at hsub
    rw [← hsub, Nat.gcd_sub_self_left hle, Nat.gcd_comm]

/-- Integral circulant graph with empty divisor set is edgeless (`⊥`). -/
@[simp] theorem icgGraph_empty (n : ℕ) [NeZero n] : icgGraph n (∅ : Set ℕ) = ⊥ := by
  ext x y; simp [icgGraph_adj]

/-- Integral circulant graphs are monotone in the divisor set `D`. -/
theorem icgGraph_mono {n : ℕ} [NeZero n] {D₁ D₂ : Set ℕ} (h : D₁ ⊆ D₂) :
    icgGraph n D₁ ≤ icgGraph n D₂ :=
  fun _ _ ⟨hne, hm⟩ ↦ ⟨hne, h hm⟩

/-- Taking the union of two divisor sets takes the supremum of the corresponding integral circulant
graphs. -/
@[simp] theorem icgGraph_union (n : ℕ) [NeZero n] (D₁ D₂ : Set ℕ) :
    icgGraph n (D₁ ∪ D₂) = icgGraph n D₁ ⊔ icgGraph n D₂ := by
  ext x y
  simp only [icgGraph_adj, Set.mem_union, sup_adj]
  exact and_or_left

private lemma scaleCast_val {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)]
    (u : ZMod (n / d)) :
    (((d * u.val : ℕ) : ZMod n)).val = d * u.val := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hlt : d * u.val < n := by
    calc d * u.val < d * (n / d) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u) hd_pos
      _ = n := Nat.mul_div_cancel' hd
  exact ZMod.val_natCast_of_lt hlt

private lemma scaleCast_injective {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)] :
    Function.Injective (fun u : ZMod (n / d) ↦ ((d * u.val : ℕ) : ZMod n)) := by
  intro u v huv
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hval := congrArg ZMod.val huv
  rw [scaleCast_val hd u, scaleCast_val hd v] at hval
  exact ZMod.val_injective (n / d) (Nat.eq_of_mul_eq_mul_left hd_pos hval)

private lemma scaleCast_gcd_sub {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)]
    (u v : ZMod (n / d)) :
    Nat.gcd (((d * u.val : ℕ) : ZMod n) - ((d * v.val : ℕ) : ZMod n)).val n =
      d * Nat.gcd (u - v).val (n / d) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have huv_eq : (u.val : ZMod (n / d)) - (v.val : ZMod (n / d)) =
      ((u - v).val : ZMod (n / d)) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hdvd : ((n / d : ℕ) : ℤ) ∣ (((u - v).val : ℕ) : ℤ) - ((u.val : ℤ) - (v.val : ℤ)) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; exact huv_eq
  have hdvd' : (n : ℤ) ∣
      ((d * (u - v).val : ℕ) : ℤ) - (((d * u.val : ℕ) : ℤ) - ((d * v.val : ℕ) : ℤ)) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have hn_eq : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    rw [hn_eq]
    push_cast at hq ⊢
    have hsub : (d : ℤ) * (u - v).val - (d * u.val - d * v.val) =
        (d : ℤ) * ((u - v).val - (u.val - v.val)) := by ring
    rw [hsub, hq, mul_assoc]
  have hz_eq : ((d * u.val : ℕ) : ZMod n) - ((d * v.val : ℕ) : ZMod n) =
      ((d * (u - v).val : ℕ) : ZMod n) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr hdvd'
    simpa using this
  rw [hz_eq, scaleCast_val hd (u - v)]
  conv_lhs => rhs; rw [← Nat.mul_div_cancel' hd]
  exact Nat.gcd_mul_left d (u - v).val (n / d)

/-- Canonical divisor-scaling induced graph embedding
`icgGraph (n / d) D ↪g icgGraph n ((d * ·) '' D)` sending `u : ZMod (n / d)` to
`((d * u.val : ℕ) : ZMod n)`. -/
def icgGraphScaleEmbedding {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)] (D : Set ℕ) :
    icgGraph (n / d) D ↪g icgGraph n ((d * ·) '' D) where
  toFun u := ((d * u.val : ℕ) : ZMod n)
  inj' := scaleCast_injective hd
  map_rel_iff' {u v} := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
    simp only [Function.Embedding.coeFn_mk, icgGraph_adj, (scaleCast_injective hd).ne_iff,
      scaleCast_gcd_sub hd u v, (mul_right_injective₀ hd_pos.ne').mem_set_image]

/-- Definitional unfolding of `SimpleGraph.icgGraphScaleEmbedding` on vertices. -/
theorem icgGraphScaleEmbedding_def {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)]
    (D : Set ℕ) :
    (icgGraphScaleEmbedding hd D : ZMod (n / d) → ZMod n) =
      fun u ↦ ((d * u.val : ℕ) : ZMod n) := by rfl

@[simp, grind =]
theorem icgGraphScaleEmbedding_apply {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)]
    (D : Set ℕ) (u : ZMod (n / d)) :
    icgGraphScaleEmbedding hd D u = ((d * u.val : ℕ) : ZMod n) := by rfl

/-- Canonical induced graph embedding `unitaryCayleyGraph (n / d) ↪g icgGraph n {d}` sending
`u : ZMod (n / d)` to `((d * u.val : ℕ) : ZMod n)`. -/
def unitaryCayleyToIcgSingletonEmbedding {n d : ℕ} [NeZero n] (hd : d ∣ n) [NeZero (n / d)] :
    unitaryCayleyGraph (n / d) ↪g icgGraph n ({d} : Set ℕ) where
  toFun u := ((d * u.val : ℕ) : ZMod n)
  inj' := scaleCast_injective hd
  map_rel_iff' {u v} := by
    have h := (icgGraphScaleEmbedding hd ({1} : Set ℕ)).map_rel_iff (a := u) (b := v)
    simpa only [Function.Embedding.coeFn_mk, Set.image_singleton, mul_one,
      icgGraph_singleton_one, icgGraphScaleEmbedding_apply] using h

/-- Definitional unfolding of `SimpleGraph.unitaryCayleyToIcgSingletonEmbedding` on vertices. -/
theorem unitaryCayleyToIcgSingletonEmbedding_def {n d : ℕ} [NeZero n] (hd : d ∣ n)
    [NeZero (n / d)] :
    (unitaryCayleyToIcgSingletonEmbedding hd : ZMod (n / d) → ZMod n) =
      fun u ↦ ((d * u.val : ℕ) : ZMod n) := by rfl

@[simp, grind =]
theorem unitaryCayleyToIcgSingletonEmbedding_apply {n d : ℕ} [NeZero n] (hd : d ∣ n)
    [NeZero (n / d)] (u : ZMod (n / d)) :
    unitaryCayleyToIcgSingletonEmbedding hd u = ((d * u.val : ℕ) : ZMod n) := by rfl

end IcgStructure

/-! ### 2. Connectedness and Bipartiteness of Integral Circulant Graphs -/

section IcgConnectedAndBipartite

private lemma castHom_walk_eq {n g : ℕ} [NeZero n] {D : Finset ℕ} (hg : g ∣ n)
    (hg_dvd_D : ∀ d ∈ D, g ∣ d) {u v : ZMod n} (w : (icgGraph n (D : Set ℕ)).Walk u v) :
    ZMod.castHom hg (ZMod g) u = ZMod.castHom hg (ZMod g) v := by
  induction w with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hgd : g ∣ (x - y).val :=
      (hg_dvd_D _ (icgGraph_adj.mp hxy).2).trans (Nat.gcd_dvd_left _ _)
    have h0 : ZMod.castHom hg (ZMod g) (x - y) = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      exact (map_natCast _ _).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hgd)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans ih

private def addSubgroup_reachable_zero {n : ℕ} [NeZero n] (D : Finset ℕ) :
    AddSubgroup (ZMod n) where
  carrier := {z : ZMod n | (icgGraph n (D : Set ℕ)).Reachable 0 z}
  zero_mem' := Reachable.refl 0
  add_mem' {x y} hx hy := by
    have htr : (icgGraph n (D : Set ℕ)).Reachable (0 + x) (y + x) := by
      rw [icgGraph_eq_circulantGraph] at hy ⊢
      exact hy.map ⟨(· + x), fun {a b} hab ↦ circulantGraph_adj_translate.mpr hab⟩
    rw [zero_add, add_comm] at htr; exact hx.trans htr
  neg_mem' {x} hx := by
    have htr : (icgGraph n (D : Set ℕ)).Reachable (0 + (-x)) (x + (-x)) := by
      rw [icgGraph_eq_circulantGraph] at hx ⊢
      exact hx.map ⟨(· + (-x)), fun {a b} hab ↦ circulantGraph_adj_translate.mpr hab⟩
    rw [zero_add, add_neg_cancel] at htr; exact htr.symm

private lemma icg_adj_add_natCast {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) {d : ℕ} (hd : d ∈ D) (v : ZMod n) :
    (icgGraph n (D : Set ℕ)).Adj v (v + (d : ZMod n)) := by
  have hd_dvd : d ∣ n := (hD d hd).1
  have hd_lt : d < n := (hD d hd).2
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos n)
  have hne : v ≠ v + (d : ZMod n) := fun heq ↦ by
    have hval := congrArg ZMod.val (show (d : ZMod n) = 0 by simpa using heq.symm)
    rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hval; omega
  rw [icgGraph_adj]
  refine ⟨hne, ?_⟩
  have hsub : v - (v + (d : ZMod n)) = -(d : ZMod n) := by ring
  rw [hsub, gcd_neg_val_eq, ZMod.val_natCast_of_lt hd_lt, Nat.gcd_eq_left hd_dvd]
  exact hd

private lemma finset_gcd_mem_addSubgroup {n : ℕ} (H : AddSubgroup (ZMod n))
    (E : Finset ℕ) (hE : ∀ d ∈ E, (d : ZMod n) ∈ H) :
    ((E.gcd id : ℕ) : ZMod n) ∈ H := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [H.zero_mem]
  | @insert a E ha ih =>
    have ha_mem : (a : ZMod n) ∈ H := hE a (Finset.mem_insert_self a E)
    have hE_mem : ((E.gcd id : ℕ) : ZMod n) ∈ H :=
      ih fun d hd ↦ hE d (Finset.mem_insert_of_mem hd)
    rw [Finset.gcd_insert, id_eq, gcd_eq_nat_gcd]
    have hcomb := H.add_mem (H.zsmul_mem ha_mem (Nat.gcdA a (E.gcd id)))
      (H.zsmul_mem hE_mem (Nat.gcdB a (E.gcd id)))
    have hgcd := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab a (E.gcd id))
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hgcd
    rw [hgcd]; simpa [zsmul_eq_mul, mul_comm] using hcomb

/-- **Connectedness of integral circulant graphs**: for `2 ≤ n` and `D : Finset ℕ` with
`∀ d ∈ D, d ∣ n ∧ d < n`, `icgGraph n (D : Set ℕ)` is connected if and only if `D.gcd id = 1`. -/
theorem connected_icgGraph_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) :
    (icgGraph n (D : Set ℕ)).Connected ↔ D.gcd id = 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  constructor
  · intro hconn
    by_cases hD_ne : D.Nonempty
    · obtain ⟨d₀, hd₀⟩ := hD_ne
      have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos (hD d₀ hd₀).1 (NeZero.pos n)
      set g := D.gcd id
      have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦
        hd₀_pos.ne' (zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd hd₀))
      have hg_dvd_n : g ∣ n := (Finset.gcd_dvd hd₀).trans (hD d₀ hd₀).1
      obtain ⟨w⟩ := hconn.preconnected 0 1
      have h01 := castHom_walk_eq hg_dvd_n (fun d hd ↦ Finset.gcd_dvd hd) w
      rw [map_zero, map_one] at h01
      have hsub : Subsingleton (ZMod g) := subsingleton_iff_zero_eq_one.mp h01
      by_contra hne1
      have : Fact (1 < g) := ⟨by omega⟩
      exact false_of_nontrivial_of_subsingleton (ZMod g)
    · rw [Finset.not_nonempty_iff_eq_empty] at hD_ne
      have hbot : icgGraph n (D : Set ℕ) = ⊥ := by simp [hD_ne]
      exact absurd (hbot ▸ hconn) not_connected_bot
  · intro hgcd
    let H := addSubgroup_reachable_zero (n := n) D
    have hD_mem : ∀ d ∈ D, (d : ZMod n) ∈ H := fun d hd ↦ by
      have hadj := icg_adj_add_natCast hD hd 0
      rw [zero_add] at hadj; exact hadj.reachable
    have h1 : (1 : ZMod n) ∈ H := by
      simpa [hgcd] using finset_gcd_mem_addSubgroup H D hD_mem
    have hreach : ∀ z : ZMod n, (icgGraph n (D : Set ℕ)).Reachable 0 z := fun z ↦ by
      have hz : z = (z.val : ℕ) • (1 : ZMod n) := by simp
      exact hz ▸ H.nsmul_mem h1 z.val
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma finset_gcd_mem_pair_addSubgroup {n : ℕ} (T : AddSubgroup (ZMod n × ZMod 2))
    (E : Finset ℕ) (hE : ∀ d ∈ E, ((d : ZMod n), (1 : ZMod 2)) ∈ T) :
    ∃ s : ℤ, (((E.gcd id : ℕ) : ZMod n), (s : ZMod 2)) ∈ T := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp only [Finset.gcd_empty, Nat.cast_zero, Int.cast_zero]; exact T.zero_mem⟩
  | @insert a E ha ih =>
    obtain ⟨sE, hsE⟩ := ih fun d hd ↦ hE d (Finset.mem_insert_of_mem hd)
    have ha_mem : ((a : ZMod n), (1 : ZMod 2)) ∈ T := hE a (Finset.mem_insert_self a E)
    set g := Nat.gcd a (E.gcd id)
    refine ⟨Nat.gcdA a (E.gcd id) * 1 + Nat.gcdB a (E.gcd id) * sE, ?_⟩
    have hcomb := T.add_mem (T.zsmul_mem ha_mem (Nat.gcdA a (E.gcd id)))
      (T.zsmul_mem hsE (Nat.gcdB a (E.gcd id)))
    have h1 :
        Nat.gcdA a (E.gcd id) • (a : ZMod n) +
          Nat.gcdB a (E.gcd id) • ((E.gcd id : ℕ) : ZMod n) = ((g : ℕ) : ZMod n) := by
      have hg := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab a (E.gcd id))
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, zsmul_eq_mul] at hg ⊢
      rw [hg]; ring
    have h2 :
        Nat.gcdA a (E.gcd id) • (1 : ZMod 2) + Nat.gcdB a (E.gcd id) • (sE : ZMod 2) =
          ((Nat.gcdA a (E.gcd id) * 1 + Nat.gcdB a (E.gcd id) * sE : ℤ) : ZMod 2) := by
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_one]
    rw [Finset.gcd_insert, id_eq, gcd_eq_nat_gcd]
    change (((g : ℕ) : ZMod n),
      ((Nat.gcdA a (E.gcd id) * 1 + Nat.gcdB a (E.gcd id) * sE : ℤ) : ZMod 2)) ∈ T
    rw [← h1, ← h2]; exact hcomb

/-- **Saxena–Severini–Shparlinski bipartiteness criterion for connected integral circulant
graphs**: for `n ≥ 1`, `D : Finset ℕ` with `∀ d ∈ D, d ∣ n ∧ d < n`, and `D.gcd id = 1` (which
automatically forces `2 ≤ n`), `icgGraph n (D : Set ℕ)` is bipartite if and only if `n` is even
and every `d ∈ D` is odd. -/
theorem isBipartite_icgGraph_iff_of_connected {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (hconn : D.gcd id = 1) :
    (icgGraph n (D : Set ℕ)).IsBipartite ↔ Even n ∧ ∀ d ∈ D, Odd d := by
  constructor
  · rintro ⟨c⟩
    let c' : ZMod n → ZMod 2 := fun v ↦ (c v : ZMod 2)
    let T : AddSubgroup (ZMod n × ZMod 2) :=
      { carrier := {p | ∀ v : ZMod n, c' (v + p.1) = c' v + p.2}
        zero_mem' := fun v ↦ by simp
        add_mem' := fun {p q} hp hq v ↦ by
          dsimp at hp hq ⊢; rw [← add_assoc, hq (v + p.1), hp v, add_assoc]
        neg_mem' := fun {p} hp v ↦ by
          dsimp at hp ⊢
          have hv := hp (v + (-p.1))
          rw [add_assoc, neg_add_cancel, add_zero] at hv
          exact eq_add_of_sub_eq (by
            simpa [sub_eq_add_neg] using (congrArg (· - p.2) hv).symm) }
    have hT_zero : ∀ ε : ZMod 2, ((0 : ZMod n), ε) ∈ T → ε = 0 := fun ε hε ↦ by
      have h0 := hε 0; dsimp [T] at h0; simpa using h0.symm
    have hT_D : ∀ d ∈ D, ((d : ZMod n), (1 : ZMod 2)) ∈ T := fun d hd v ↦ by
      have hcol : c' v ≠ c' (v + (d : ZMod n)) := c.valid (icg_adj_add_natCast hD hd v)
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 (c' v) with hx | hx <;> rcases h2 (c' (v + (d : ZMod n))) with hy | hy
      · exact absurd (hx.trans hy.symm) hcol
      · rw [hx, hy]; rfl
      · rw [hx, hy]; rfl
      · exact absurd (hx.trans hy.symm) hcol
    obtain ⟨s, hs⟩ := finset_gcd_mem_pair_addSubgroup T D hT_D
    rw [hconn, Nat.cast_one] at hs
    have hmul_s : ∀ d ∈ D, ((d : ℤ) * s : ZMod 2) = 1 := fun d hd ↦ by
      have hds : ((d : ZMod n), ((d : ℤ) * s : ZMod 2)) ∈ T := by
        simpa [Prod.smul_mk, zsmul_eq_mul] using T.zsmul_mem hs (d : ℤ)
      have hdiff : ((0 : ZMod n), ((d : ℤ) * s - 1 : ZMod 2)) ∈ T := by
        simpa [Prod.mk_sub_mk, sub_self] using T.sub_mem hds (hT_D d hd)
      exact sub_eq_zero.mp (hT_zero _ hdiff)
    have hD_ne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hconn
    obtain ⟨d₀, hd₀⟩ := hD_ne
    have hs_one : (s : ZMod 2) = 1 := by
      have hm := hmul_s d₀ hd₀; push_cast at hm
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 (s : ZMod 2) with hs0 | hs1
      · simp [hs0] at hm
      · exact hs1
    have hodd_D : ∀ d ∈ D, Odd d := fun d hd ↦ by
      have hm := hmul_s d hd; push_cast at hm
      rw [hs_one, mul_one] at hm; rw [Nat.odd_iff]
      simpa [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hm
    have heven_n : Even n := by
      have hns : ((0 : ZMod n), ((n : ℤ) * s : ZMod 2)) ∈ T := by
        simpa [Prod.smul_mk, zsmul_eq_mul] using T.zsmul_mem hs (n : ℤ)
      have h0 := hT_zero _ hns; push_cast at h0
      rw [hs_one, mul_one, ZMod.natCast_eq_zero_iff] at h0
      exact even_iff_two_dvd.mpr h0
    exact ⟨heven_n, hodd_D⟩
  · rintro ⟨heven, hodd⟩
    let π₂ : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2)
    refine ⟨Coloring.mk (fun x ↦ π₂ x) ?_⟩
    intro x y hadj
    have hodd_d : Odd (Nat.gcd (x - y).val n) := hodd _ (icgGraph_adj.mp hadj).2
    have hodd_xy : Odd (x - y).val := by
      by_contra hnot
      have h2d : 2 ∣ Nat.gcd (x - y).val n :=
        Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))
          (even_iff_two_dvd.mp heven)
      exact (Nat.not_even_iff_odd.mpr hodd_d) (even_iff_two_dvd.mpr h2d)
    have hsub_ne : π₂ x - π₂ y ≠ 0 := by
      rw [← map_sub]; conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
      exact mt (ZMod.natCast_eq_zero_iff _ _).mp fun h2 ↦
        (Nat.not_even_iff_odd.mpr hodd_xy) (even_iff_two_dvd.mpr h2)
    exact sub_ne_zero.mp hsub_ne

end IcgConnectedAndBipartite

/-! ### 3. Clique Numbers of Unitary Cayley, Single-Divisor, and Two-Divisor ICGs -/

section IcgCliqueNumber

private lemma cliqueNum_mono_of_finite {V : Type*} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact hs.card_eq ▸ (hs.isClique.mono h).card_le_cliqueNum

private lemma cliqueNum_le_of_embedding {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hcl : H.IsClique (s.map f.toEmbedding : Set W) := by
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact f.map_adj_iff.mpr (hs.isClique hx hy (f.injective.ne_iff.mp hne))
  simpa [hs.card_eq] using hcl.card_le_cliqueNum

private lemma isUnit_sub_natCast_of_lt_minFac {n a b : ℕ} (hab : a < b) (hb : b < n.minFac) :
    IsUnit ((b : ZMod n) - (a : ZMod n)) := by
  have hsub : ((b - a : ℕ) : ZMod n) = (b : ZMod n) - (a : ZMod n) := Nat.cast_sub hab.le
  rw [← hsub, ZMod.isUnit_iff_coprime, Nat.Coprime]
  by_contra hne1
  have hg_pos : 0 < Nat.gcd (b - a) n := Nat.gcd_pos_of_pos_left n (by omega)
  have hle1 : n.minFac ≤ Nat.gcd (b - a) n :=
    Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hle2 : Nat.gcd (b - a) n ≤ b - a :=
    Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  omega

/-- **Klotz–Sander clique-number formula for unitary Cayley graphs**: for every `n : ℕ` with
`2 ≤ n`, the clique number of `unitaryCayleyGraph n` equals the smallest prime factor `n.minFac`.
-/
theorem cliqueNum_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    (unitaryCayleyGraph n).cliqueNum = n.minFac := by
  classical
  have : NeZero n := ⟨by omega⟩
  set q := n.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  have : Fact (1 < q) := ⟨hq_prime.one_lt⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (unitaryCayleyGraph n).exists_isNClique_cliqueNum
    let π : ZMod n →+* ZMod q := ZMod.castHom hq_dvd (ZMod q)
    have hinj : Set.InjOn π (s : Set (ZMod n)) := fun x hx y hy hπ ↦ by
      by_contra hne
      have hu : IsUnit (π (x - y)) := (hs.isClique hx hy hne).2.map π
      rw [map_sub, sub_eq_zero.mpr hπ] at hu
      exact not_isUnit_zero hu
    calc (unitaryCayleyGraph n).cliqueNum = s.card := hs.card_eq.symm
      _ = (s.image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (ZMod q) := (s.image π).card_le_univ
      _ = q := ZMod.card q
  · have hq_le : q ≤ n := Nat.minFac_le (by omega)
    let t : Finset (ZMod n) := (Finset.range q).image (Nat.cast : ℕ → ZMod n)
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) (Finset.range q : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      have hval := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (hi.trans_le hq_le),
        ZMod.val_natCast_of_lt (hj.trans_le hq_le)] at hval
    have ht_card : t.card = q := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have ht_cl : (unitaryCayleyGraph n).IsClique (t : Set (ZMod n)) := by
      rw [Finset.coe_image, Finset.coe_range]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
      rw [Set.mem_Iio] at hi hj
      refine ⟨hne, ?_⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hu := isUnit_sub_natCast_of_lt_minFac hij hj
        simpa only [neg_sub] using hu.neg
      · exact absurd rfl hne
      · exact isUnit_sub_natCast_of_lt_minFac hji hi
    exact ht_card ▸ ht_cl.card_le_cliqueNum

/-- For `2 ≤ n`, `icgGraph n {1}` has clique number `n.minFac`. -/
theorem cliqueNum_icgGraph_singleton_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (icgGraph n ({1} : Set ℕ)).cliqueNum = n.minFac := by
  rw [icgGraph_singleton_one, cliqueNum_unitaryCayleyGraph hn]

/-- **Single-divisor integral circulant clique number**: for any proper divisor `d ∣ n` (`d < n`,
`n ≠ 0`), `(icgGraph n {d}).cliqueNum = (n / d).minFac`. -/
theorem cliqueNum_icgGraph_singleton {n d : ℕ} [NeZero n] (hd_dvd : d ∣ n) (hd_lt : d < n) :
    (icgGraph n ({d} : Set ℕ)).cliqueNum = (n / d).minFac := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos n)
  have hm_ge2 : 2 ≤ n / d := by
    have hmul := Nat.mul_div_cancel' hd_dvd
    by_contra hlt2
    have hle1 : n / d ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0, mul_zero] at hmul; exact (NeZero.ne n) hmul.symm
    · rw [h1, mul_one] at hmul; exact hd_lt.ne hmul
  have : NeZero (n / d) := ⟨by omega⟩
  let emb := unitaryCayleyToIcgSingletonEmbedding hd_dvd
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (icgGraph n ({d} : Set ℕ)).exists_isNClique_cliqueNum
    have hs_pos : 0 < s.card := by
      rw [hs.card_eq]
      exact Nat.pos_of_ne_zero (cliqueNum_ne_zero_of_finite _)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hs_pos
    let s' : Finset (ZMod n) := s.map ⟨(· - x₀), sub_left_injective⟩
    have hs'_cl : (icgGraph n ({d} : Set ℕ)).IsClique (s' : Set (ZMod n)) := by
      rw [Finset.coe_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h ↦ hne (congrArg (· - x₀) h)
      have hadj := hs.isClique hx hy hxy
      rw [icgGraph_adj]
      refine ⟨hne, ?_⟩
      simpa only [Function.Embedding.coeFn_mk, sub_sub_sub_cancel_right] using hadj.2
    have h0_mem : (0 : ZMod n) ∈ s' :=
      Finset.mem_map.mpr ⟨x₀, hx₀, sub_self x₀⟩
    let g : ZMod n → ZMod (n / d) := fun z ↦ ((z.val / d : ℕ) : ZMod (n / d))
    have hfg : ∀ z ∈ s', emb (g z) = z := fun z hz ↦ by
      have hd_z : d ∣ z.val := by
        by_cases hz0 : z = 0
        · subst hz0; simp
        · have hadj := hs'_cl hz h0_mem hz0
          have hgcd : Nat.gcd z.val n = d := by simpa [icgGraph_adj] using hadj.2
          exact hgcd ▸ Nat.gcd_dvd_left z.val n
      have hq_lt : z.val / d < n / d := by
        rw [Nat.div_lt_iff_lt_mul hd_pos, Nat.div_mul_cancel hd_dvd]
        exact ZMod.val_lt z
      simp only [emb, g, unitaryCayleyToIcgSingletonEmbedding_apply,
        ZMod.val_natCast_of_lt hq_lt, Nat.mul_div_cancel' hd_z, ZMod.natCast_zmod_val]
    have hinj : Set.InjOn g (s' : Set (ZMod n)) := fun z₁ hz₁ z₂ hz₂ hgz ↦ by
      rw [← hfg z₁ hz₁, ← hfg z₂ hz₂, hgz]
    have hcl_u : (unitaryCayleyGraph (n / d)).IsClique ((s'.image g : Finset _) : Set _) := by
      rw [Finset.coe_image]
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
      have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (congrArg g h)
      have hadj := hs'_cl hz₁ hz₂ hz_ne
      rw [← hfg z₁ hz₁, ← hfg z₂ hz₂] at hadj
      exact emb.map_adj_iff.mp hadj
    calc (icgGraph n ({d} : Set ℕ)).cliqueNum = s.card := hs.card_eq.symm
      _ = s'.card := (Finset.card_map _).symm
      _ = (s'.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (unitaryCayleyGraph (n / d)).cliqueNum := hcl_u.card_le_cliqueNum
      _ = (n / d).minFac := cliqueNum_unitaryCayleyGraph hm_ge2
  · rw [← cliqueNum_unitaryCayleyGraph hm_ge2]
    exact cliqueNum_le_of_embedding emb

private lemma castHom_eq_iff_dvd_gcd {n d : ℕ} [NeZero n] (hd : d ∣ n) (u v : ZMod n) :
    ZMod.castHom hd (ZMod d) u = ZMod.castHom hd (ZMod d) v ↔
      d ∣ Nat.gcd (u - v).val n := by
  rw [← sub_eq_zero, ← map_sub]
  conv_lhs => rw [← ZMod.natCast_zmod_val (u - v)]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h ↦ Nat.dvd_gcd h hd, fun h ↦ h.trans (Nat.gcd_dvd_left _ _)⟩

/-- **Incomparable two-divisor clique dichotomy**: if `d₁ ∣ n` and `d₂ ∣ n` satisfy `¬ d₁ ∣ d₂`
and `¬ d₂ ∣ d₁`, then a subset `s : Set (ZMod n)` is a clique in `icgGraph n {d₁, d₂}` if and only
if it is a clique in `icgGraph n {d₁}` or a clique in `icgGraph n {d₂}`. -/
theorem isClique_icgGraph_pair_iff_or {n d₁ d₂ : ℕ} [NeZero n]
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (h₁₂ : ¬ d₁ ∣ d₂) (h₂₁ : ¬ d₂ ∣ d₁)
    {s : Set (ZMod n)} :
    (icgGraph n ({d₁, d₂} : Set ℕ)).IsClique s ↔
      (icgGraph n ({d₁} : Set ℕ)).IsClique s ∨ (icgGraph n ({d₂} : Set ℕ)).IsClique s := by
  refine ⟨fun hs ↦ ?_, fun h ↦ h.elim
    (fun h₁ ↦ h₁.mono (icgGraph_mono (by simp)))
    (fun h₂ ↦ h₂.mono (icgGraph_mono (by simp)))⟩
  by_contra! hnot
  rcases hnot with ⟨hnot₁, hnot₂⟩
  simp only [IsClique, Set.Pairwise, not_forall] at hnot₁ hnot₂
  obtain ⟨c, hc, e, he, hce_ne, hce_nadj⟩ := hnot₁
  obtain ⟨a, ha, b, hb, hab_ne, hab_nadj⟩ := hnot₂
  have hce_gcd : Nat.gcd (c - e).val n = d₂ := by
    rcases (hs hc he hce_ne).2 with h1 | h2
    · exact absurd ⟨hce_ne, h1⟩ hce_nadj
    · exact h2
  have hab_gcd : Nat.gcd (a - b).val n = d₁ := by
    rcases (hs ha hb hab_ne).2 with h1 | h2
    · exact h1
    · exact absurd ⟨hab_ne, h2⟩ hab_nadj
  let π₁ : ZMod n →+* ZMod d₁ := ZMod.castHom hd₁ (ZMod d₁)
  let π₂ : ZMod n →+* ZMod d₂ := ZMod.castHom hd₂ (ZMod d₂)
  have hπ₁_ab : π₁ a = π₁ b :=
    (castHom_eq_iff_dvd_gcd hd₁ a b).mpr (hab_gcd ▸ dvd_rfl)
  have hπ₂_ab : π₂ a ≠ π₂ b :=
    mt (castHom_eq_iff_dvd_gcd hd₂ a b).mp (hab_gcd ▸ h₂₁)
  have hπ₁_ce : π₁ c ≠ π₁ e :=
    mt (castHom_eq_iff_dvd_gcd hd₁ c e).mp (hce_gcd ▸ h₁₂)
  have hex_w : ∃ w ∈ s, π₁ a ≠ π₁ w := by
    by_cases h : π₁ a ≠ π₁ c
    · exact ⟨c, hc, h⟩
    · push Not at h
      exact ⟨e, he, fun hae ↦ hπ₁_ce (h.symm.trans hae)⟩
  obtain ⟨w, hw, hπ₁_aw⟩ := hex_w
  have haw_ne : a ≠ w := fun heq ↦ hπ₁_aw (congrArg π₁ heq)
  have haw_gcd : Nat.gcd (a - w).val n = d₂ := by
    rcases (hs ha hw haw_ne).2 with h1 | h2
    · exact absurd ((castHom_eq_iff_dvd_gcd hd₁ a w).mpr (h1 ▸ dvd_rfl)) hπ₁_aw
    · exact h2
  have hπ₂_aw : π₂ a = π₂ w :=
    (castHom_eq_iff_dvd_gcd hd₂ a w).mpr (haw_gcd ▸ dvd_rfl)
  have hπ₁_bw : π₁ b ≠ π₁ w := fun hbw ↦ hπ₁_aw (hπ₁_ab.trans hbw)
  have hπ₂_bw : π₂ b ≠ π₂ w := fun hbw ↦ hπ₂_ab (hπ₂_aw.trans hbw.symm)
  have hbw_ne : b ≠ w := fun heq ↦ hπ₁_bw (congrArg π₁ heq)
  rcases (hs hb hw hbw_ne).2 with h1 | h2
  · exact hπ₁_bw ((castHom_eq_iff_dvd_gcd hd₁ b w).mpr (h1 ▸ dvd_rfl))
  · exact hπ₂_bw ((castHom_eq_iff_dvd_gcd hd₂ b w).mpr (h2 ▸ dvd_rfl))

/-- **Bašić–Ilić clique-number formula for incomparable two-divisor integral circulant graphs**:
for proper divisors `d₁ ∣ n` and `d₂ ∣ n` (`d₁ < n`, `d₂ < n`, `n ≠ 0`) with `¬ d₁ ∣ d₂` and
`¬ d₂ ∣ d₁`, `(icgGraph n {d₁, d₂}).cliqueNum = max (n / d₁).minFac (n / d₂).minFac`. -/
theorem cliqueNum_icgGraph_pair_of_not_dvd {n d₁ d₂ : ℕ} [NeZero n]
    (hd₁ : d₁ ∣ n) (hd₁_lt : d₁ < n) (hd₂ : d₂ ∣ n) (hd₂_lt : d₂ < n)
    (h₁₂ : ¬ d₁ ∣ d₂) (h₂₁ : ¬ d₂ ∣ d₁) :
    (icgGraph n ({d₁, d₂} : Set ℕ)).cliqueNum = max (n / d₁).minFac (n / d₂).minFac := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (icgGraph n ({d₁, d₂} : Set ℕ)).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    rcases (isClique_icgGraph_pair_iff_or hd₁ hd₂ h₁₂ h₂₁).mp hs.isClique with hs₁ | hs₂
    · calc s.card ≤ (icgGraph n ({d₁} : Set ℕ)).cliqueNum := hs₁.card_le_cliqueNum
        _ = (n / d₁).minFac := cliqueNum_icgGraph_singleton hd₁ hd₁_lt
        _ ≤ max (n / d₁).minFac (n / d₂).minFac := le_max_left _ _
    · calc s.card ≤ (icgGraph n ({d₂} : Set ℕ)).cliqueNum := hs₂.card_le_cliqueNum
        _ = (n / d₂).minFac := cliqueNum_icgGraph_singleton hd₂ hd₂_lt
        _ ≤ max (n / d₁).minFac (n / d₂).minFac := le_max_right _ _
  · rw [max_le_iff]
    exact ⟨cliqueNum_icgGraph_singleton hd₁ hd₁_lt ▸
        cliqueNum_mono_of_finite (icgGraph_mono (by simp)),
      cliqueNum_icgGraph_singleton hd₂ hd₂_lt ▸
        cliqueNum_mono_of_finite (icgGraph_mono (by simp))⟩

end IcgCliqueNumber

/-! ### 4. Concrete Sharpness and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- **Connectedness-sharpness witness for bipartiteness**: `icgGraph 12 ({6} : Set ℕ)` is
bipartite even though `6` is even, because `{6}` has gcd `6 ≠ 1` and the graph is disconnected. -/
theorem isBipartite_icgGraph_twelve_six : (icgGraph 12 ({6} : Set ℕ)).IsBipartite := by
  refine ⟨Coloring.mk (fun x : ZMod 12 ↦ if x.val < 6 then 0 else 1) ?_⟩
  intro x y hadj
  obtain ⟨hne, hmem⟩ := icgGraph_adj.mp hadj
  have hgcd : Nat.gcd (x - y).val 12 = 6 := Set.mem_singleton_iff.mp hmem
  have hpos : 0 < (x - y).val :=
    Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hne))
  have h6 : 6 ∣ (x - y).val := hgcd ▸ Nat.gcd_dvd_left _ _
  have hlt : (x - y).val < 12 := ZMod.val_lt _
  have hval6 : (x - y).val = 6 := by obtain ⟨k, hk⟩ := h6; omega
  have hxy : x - y = 6 := by rw [← ZMod.natCast_zmod_val (x - y), hval6]; rfl
  have hx : x = y + 6 := by rw [add_comm]; exact eq_add_of_sub_eq hxy
  have hy : y.val < 12 := ZMod.val_lt y
  rw [hx, ZMod.val_add]
  change (if (y.val + (6 : ZMod 12).val) % 12 < 6 then (0 : Fin 2) else 1) ≠
    if y.val < 6 then 0 else 1
  rw [show (6 : ZMod 12).val = 6 by decide]; split_ifs <;> omega

/-- The disconnected bipartite witness `icgGraph 12 ({6} : Set ℕ)` is not connected, confirming
sharpness of `D.gcd id = 1` in `SimpleGraph.isBipartite_icgGraph_iff_of_connected`. -/
theorem not_connected_icgGraph_twelve_six : ¬ (icgGraph 12 ({6} : Set ℕ)).Connected := by
  rw [← Finset.coe_singleton 6,
    connected_icgGraph_iff (by omega) ({6} : Finset ℕ) (by decide)]
  decide

/-- **Joint positive witness for connectedness and bipartiteness**: `icgGraph 12 ({1, 3} : Set ℕ)`
is both connected and bipartite (`Even 12`, `Odd 1`, `Odd 3`, and `gcd {1, 3} = 1`). -/
theorem connected_and_isBipartite_icgGraph_twelve_one_three :
    (icgGraph 12 ({1, 3} : Set ℕ)).Connected ∧ (icgGraph 12 ({1, 3} : Set ℕ)).IsBipartite := by
  have hD : ∀ d ∈ ({1, 3} : Finset ℕ), d ∣ 12 ∧ d < 12 := by decide
  have hgcd : ({1, 3} : Finset ℕ).gcd id = 1 := by decide
  rw [← (by simp : (({1, 3} : Finset ℕ) : Set ℕ) = ({1, 3} : Set ℕ))]
  exact ⟨(connected_icgGraph_iff (by omega) _ hD).mpr hgcd,
    (isBipartite_icgGraph_iff_of_connected _ hD hgcd).mpr ⟨by decide, by decide⟩⟩

/-- **Incomparable two-divisor witness**: for the incomparable divisors `4` and `6` of `12`,
`icgGraph 12 ({4, 6} : Set ℕ)` has clique number `3 = max (12 / 4).minFac (12 / 6).minFac`. -/
theorem cliqueNum_icgGraph_twelve_four_six :
    (icgGraph 12 ({4, 6} : Set ℕ)).cliqueNum = 3 := by
  rw [cliqueNum_icgGraph_pair_of_not_dvd (by decide) (by omega) (by decide) (by omega)
    (by decide) (by decide)]
  have h3 : (12 / 4).minFac = 3 := (by decide : Nat.Prime 3).minFac_eq
  have h2 : (12 / 6).minFac = 2 := (by decide : Nat.Prime 2).minFac_eq
  omega

/-- **Comparable two-divisor clique number**: when `1 ∣ 2` in `ZMod 12`,
`icgGraph 12 ({1, 2} : Set ℕ)` has clique number `3` (achieved by `{0, 1, 2}` and bounded above by
reduction modulo `3`). -/
theorem cliqueNum_icgGraph_twelve_one_two :
    (icgGraph 12 ({1, 2} : Set ℕ)).cliqueNum = 3 := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (icgGraph 12 ({1, 2} : Set ℕ)).exists_isNClique_cliqueNum
    let π₃ : ZMod 12 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)
    have hinj : Set.InjOn π₃ (s : Set (ZMod 12)) := fun x hx y hy hπ ↦ by
      by_contra hne
      have h3 := (castHom_eq_iff_dvd_gcd (by decide : 3 ∣ 12) x y).mp hπ
      rcases (hs.isClique hx hy hne).2 with h1 | h2
      · rw [h1] at h3; exact absurd h3 (by decide)
      · rw [h2] at h3; exact absurd h3 (by decide)
    calc (icgGraph 12 ({1, 2} : Set ℕ)).cliqueNum = s.card := hs.card_eq.symm
      _ = (s.image π₃).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (ZMod 3) := (s.image π₃).card_le_univ
      _ = 3 := ZMod.card 3
  · let t : Finset (ZMod 12) := {0, 1, 2}
    have ht_cl : (icgGraph 12 ({1, 2} : Set ℕ)).IsClique (t : Set (ZMod 12)) := by
      change (t : Set (ZMod 12)).Pairwise _; decide
    exact (show t.card = 3 by decide) ▸ ht_cl.card_le_cliqueNum

/-- **Divisibility-sharpness witness for `cliqueNum_icgGraph_pair_of_not_dvd`**: for `d₁ = 1` and
`d₂ = 2` dividing `12` (`d₁ ∣ d₂`), `(icgGraph 12 {1, 2}).cliqueNum = 3` strictly exceeds
`max (12 / 1).minFac (12 / 2).minFac = 2`. -/
theorem cliqueNum_icgGraph_twelve_one_two_gt_max :
    max (12 / 1).minFac (12 / 2).minFac < (icgGraph 12 ({1, 2} : Set ℕ)).cliqueNum := by
  rw [cliqueNum_icgGraph_twelve_one_two]
  have h12 : (12 / 1).minFac ≤ 2 := Nat.minFac_le_of_dvd (by omega) (by decide)
  have h6 : (12 / 2).minFac ≤ 2 := Nat.minFac_le_of_dvd (by omega) (by decide)
  omega

end ConcreteWitnesses

end SimpleGraph
