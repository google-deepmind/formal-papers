module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Order.Interval.Set.OrdConnectedLinear

import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Order-Connected Parity, Normalized Bounds, and Regular Compression

Complements `PaperLib.Combinatorics.IntervalEdgeColoring.Basic` with:
1. Finite order-connected integer-interval characterizations and even/odd parity splitting on
   `Set ℕ` (`Set.Finite.ordConnected_iff_eq_Icc_sInf_sSup`,
   `Set.OrdConnected.ncard_even_of_ncard_eq_two_mul`,
   `Set.OrdConnected.even_iff_odd_of_ncard_eq_two`,
   `Set.OrdConnected.ncard_even_of_ncard_eq_four`).
2. Normalized (`IsNormalizedIntervalEdgeColoring`) `ofSym2` constructors, incident-interval bounds,
   degree and maximum-degree lower bounds, and `SimpleGraph.Iso` invariance helpers.
3. Ubiquitous-color and parity `1`-factor theorems, middle-color `2` parity for normalized
   interval `3`-colorings, `2`-regular parity obstructions, and modulo-`r` compression for locally
   finite `r`-regular graphs (`IsIntervalColorable.minIntervalColors_eq_of_isRegularOfDegree`,
   `IsIntervalColorable.even_card_of_isRegularOfDegree`).

## Main declarations

- `Set.ordConnected_image_natCast_int`, `Set.ordConnected_image_ofNat`,
  `Set.Finite.ordConnected_iff_eq_Icc_sInf_sSup`, `Set.OrdConnected.eq_Icc_sInf_sSup`,
  `Set.Finite.ordConnected_iff_exists_Icc`, `Set.OrdConnected.sSup_sub_sInf_add_one_eq_ncard`,
  `Set.OrdConnected.eq_Icc_sInf_ncard`, `Set.OrdConnected.ncard_even_of_ncard_eq_two_mul`,
  `Set.OrdConnected.ncard_odd_of_ncard_eq_two_mul`, `Set.OrdConnected.ncard_even_of_ncard_eq_two`,
  `Set.OrdConnected.ncard_odd_of_ncard_eq_two`,
  `Set.OrdConnected.existsUnique_even_of_ncard_eq_two`,
  `Set.OrdConnected.existsUnique_odd_of_ncard_eq_two`,
  `Set.OrdConnected.even_iff_not_even_of_ncard_eq_two`,
  `Set.OrdConnected.even_iff_odd_of_ncard_eq_two`,
  `Set.OrdConnected.ncard_even_of_ncard_eq_four`, `Set.OrdConnected.ncard_odd_of_ncard_eq_four`.
- `SimpleGraph.EdgeLabeling.incidentColorSet_ofSym2`,
  `SimpleGraph.isNormalizedIntervalEdgeColoring_ofSym2_iff`,
  `SimpleGraph.IsNormalizedIntervalEdgeColoring.ofSym2`,
  `SimpleGraph.IsNormalizedIntervalEdgeColoring.exists_incidentColorSet_eq_Icc`,
  `SimpleGraph.IsIntervalEdgeColoring.exists_incidentColorSet_eq_Icc`,
  `SimpleGraph.IsIntervalEdgeColoring.degree_le`,
  `SimpleGraph.IsIntervalEdgeColoring.maxDegree_le`,
  `SimpleGraph.IsIntervalEdgeColoring.minIntervalColors_eq_maxDegree`,
  `SimpleGraph.IsIntervalColorable.maxDegree_le_minIntervalColors`,
  `SimpleGraph.Iso.isIntervalEdgeColoring_iff`,
  `SimpleGraph.Iso.isNormalizedIntervalEdgeColoring_iff`.
- `SimpleGraph.IsProperEdgeColoring.exists_isOneFactor_of_forall_mem_incidentColorSet`,
  `SimpleGraph.IsNormalizedIntervalEdgeColoring.two_mem_incidentColorSet_of_two_le_degree`,
  `SimpleGraph.IsNormalizedIntervalEdgeColoring.even_card_of_three_of_forall_two_le_degree`,
  `SimpleGraph.IsIntervalColorable.even_card_of_isRegularOfDegree_two`,
  `SimpleGraph.IsIntervalEdgeColoring.mod_isNormalizedIntervalEdgeColoring_of_isRegularOfDegree`,
  `SimpleGraph.IsIntervalColorable.minIntervalColors_eq_of_isRegularOfDegree`,
  `SimpleGraph.IsIntervalColorable.even_card_of_isRegularOfDegree`.

## References

* Petros A. Petrosyan, *On interval edge-colorings of outerplanar graphs*, arXiv:1303.1039
  (2013) (source licensed under CC BY 3.0).
-/

public section

namespace Set

/-! ### 1. Order-Connected Subsets of `ℕ` and Parity Splitting -/

section OrdConnectedNat

variable {S : Set ℕ}

/-- Canonical inclusion `ℕ → ℤ` preserves and reflects order-connectedness of subsets of `ℕ`. -/
theorem ordConnected_image_natCast_int :
    ((Nat.cast '' S : Set ℤ)).OrdConnected ↔ S.OrdConnected := by
  rw [ordConnected_def, ordConnected_def]
  refine ⟨fun h x hx y hy z hz ↦ ?_, ?_⟩
  · obtain ⟨w, hw, hwz⟩ := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      ⟨Nat.cast_le.mpr hz.1, Nat.cast_le.mpr hz.2⟩
    exact Nat.cast_injective hwz ▸ hw
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z ⟨hzx, hzy⟩
    have hzt : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg x) hzx)
    exact ⟨z.toNat, h hx hy ⟨Nat.cast_le.mp (hzt.symm ▸ hzx), Nat.cast_le.mp (hzt.symm ▸ hzy)⟩,
      hzt⟩

/-- `Int.ofNat` image form of the order-connectedness equivalence between `ℕ` and `ℤ`. -/
theorem ordConnected_image_ofNat : ((Int.ofNat '' S : Set ℤ)).OrdConnected ↔ S.OrdConnected :=
  ordConnected_image_natCast_int

/-- A finite nonempty subset `S : Set ℕ` is order-connected iff `S = Set.Icc (sInf S) (sSup S)`. -/
theorem Finite.ordConnected_iff_eq_Icc_sInf_sSup (hfin : S.Finite) (hne : S.Nonempty) :
    S.OrdConnected ↔ S = Set.Icc (sInf S) (sSup S) :=
  hne.ordConnected_iff_of_bdd (OrderBot.bddBelow S) hfin.bddAbove

/-- Every finite nonempty order-connected subset `S : Set ℕ` equals `Set.Icc (sInf S) (sSup S)`. -/
theorem OrdConnected.eq_Icc_sInf_sSup (hS : S.OrdConnected) (hfin : S.Finite) (hne : S.Nonempty) :
    S = Set.Icc (sInf S) (sSup S) :=
  (hfin.ordConnected_iff_eq_Icc_sInf_sSup hne).mp hS

/-- A finite nonempty subset `S : Set ℕ` is order-connected iff `S = Set.Icc a b` (`a ≤ b`). -/
theorem Finite.ordConnected_iff_exists_Icc (hfin : S.Finite) (hne : S.Nonempty) :
    S.OrdConnected ↔ ∃ a b : ℕ, a ≤ b ∧ S = Set.Icc a b :=
  ⟨fun hS ↦ ⟨sInf S, sSup S, csInf_le (OrderBot.bddBelow S) (hne.csSup_mem hfin),
    hS.eq_Icc_sInf_sSup hfin hne⟩, fun ⟨_, _, _, h⟩ ↦ h ▸ ordConnected_Icc⟩

private lemma ncard_Icc_nat {a b : ℕ} (hab : a ≤ b) : (Set.Icc a b).ncard = b - a + 1 := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- For a finite nonempty order-connected set `S : Set ℕ`, `sSup S - sInf S + 1 = S.ncard`. -/
theorem OrdConnected.sSup_sub_sInf_add_one_eq_ncard (hS : S.OrdConnected) (hfin : S.Finite)
    (hne : S.Nonempty) : sSup S - sInf S + 1 = S.ncard := by
  have hle : sInf S ≤ sSup S := csInf_le (OrderBot.bddBelow S) (hne.csSup_mem hfin)
  conv_rhs => rw [hS.eq_Icc_sInf_sSup hfin hne, ncard_Icc_nat hle]

/-- Every finite nonempty order-connected set `S : Set ℕ` equals
`Set.Icc (sInf S) (sInf S + S.ncard - 1)`. -/
theorem OrdConnected.eq_Icc_sInf_ncard (hS : S.OrdConnected) (hfin : S.Finite)
    (hne : S.Nonempty) : S = Set.Icc (sInf S) (sInf S + S.ncard - 1) := by
  have hle : sInf S ≤ sSup S := csInf_le (OrderBot.bddBelow S) (hne.csSup_mem hfin)
  have hcard := hS.sSup_sub_sInf_add_one_eq_ncard hfin hne
  have hsup : sSup S = sInf S + S.ncard - 1 := by omega
  exact hsup ▸ hS.eq_Icc_sInf_sSup hfin hne

private lemma ncard_sep_Ico_add_two (a k : ℕ) {P : ℕ → Prop}
    (hP : ∀ u : ℕ, P u ↔ ¬ P (u + 1)) :
    {x ∈ Set.Ico a (a + 2 * (k + 1)) | P x}.ncard =
      {x ∈ Set.Ico a (a + 2 * k) | P x}.ncard + 1 := by
  let u := a + 2 * k
  have hsplit : Set.Ico a (a + 2 * (k + 1)) = Set.Ico a u ∪ {u, u + 1} := by
    ext x; simp only [Set.mem_Ico, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, u]
    omega
  have hfinI : ({x ∈ Set.Ico a u | P x}).Finite := (Set.finite_Ico a u).sep P
  by_cases hPu : P u
  · have hnotPu1 : ¬ P (u + 1) := (hP u).mp hPu
    have heq : {x ∈ Set.Ico a (a + 2 * (k + 1)) | P x} = insert u {x ∈ Set.Ico a u | P x} := by
      ext x; simp only [hsplit, Set.mem_sep_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hxP⟩ ↦ hx.elim (fun h ↦ Or.inr ⟨h, hxP⟩)
        (fun h ↦ h.elim Or.inl fun h1 ↦ absurd (h1 ▸ hxP) hnotPu1),
        fun h ↦ h.elim (fun hx ↦ ⟨Or.inr (Or.inl hx), hx ▸ hPu⟩)
          fun ⟨hx, hxP⟩ ↦ ⟨Or.inl hx, hxP⟩⟩
    have hnot : u ∉ {x ∈ Set.Ico a u | P x} := fun h ↦ lt_irrefl u h.1.2
    rw [heq, Set.ncard_insert_of_notMem hnot hfinI]
  · have hPu1 : P (u + 1) := by by_contra hn; exact hPu ((hP u).mpr hn)
    have heq : {x ∈ Set.Ico a (a + 2 * (k + 1)) | P x} =
        insert (u + 1) {x ∈ Set.Ico a u | P x} := by
      ext x; simp only [hsplit, Set.mem_sep_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hxP⟩ ↦ hx.elim (fun h ↦ Or.inr ⟨h, hxP⟩)
        (fun h ↦ h.elim (fun h0 ↦ absurd (h0 ▸ hxP) hPu) Or.inl),
        fun h ↦ h.elim (fun hx ↦ ⟨Or.inr (Or.inr hx), hx ▸ hPu1⟩)
          fun ⟨hx, hxP⟩ ↦ ⟨Or.inl hx, hxP⟩⟩
    have hnot : u + 1 ∉ {x ∈ Set.Ico a u | P x} := fun h ↦ by have hlt := h.1.2; omega
    rw [heq, Set.ncard_insert_of_notMem hnot hfinI]

private lemma ncard_Ico_of_alt (a : ℕ) {P : ℕ → Prop} (hP : ∀ u : ℕ, P u ↔ ¬ P (u + 1)) :
    ∀ k : ℕ, {x ∈ Set.Ico a (a + 2 * k) | P x}.ncard = k
  | 0 => by simp
  | k + 1 => by rw [ncard_sep_Ico_add_two a k hP, ncard_Ico_of_alt a hP k]

/-- Any finite order-connected set `S : Set ℕ` of cardinality `2 * k` contains `k` even numbers. -/
theorem OrdConnected.ncard_even_of_ncard_eq_two_mul (hS : S.OrdConnected) (hfin : S.Finite)
    {k : ℕ} (hcard : S.ncard = 2 * k) : {x ∈ S | Even x}.ncard = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(Set.ncard_eq_zero hfin).mp hcard]
  · let a := sInf S
    have hS_eq : S = Set.Icc a (a + S.ncard - 1) :=
      hS.eq_Icc_sInf_ncard hfin (Set.nonempty_of_ncard_ne_zero (by omega))
    have hIco : S = Set.Ico a (a + 2 * k) := by
      rw [hS_eq, hcard]; ext x; simp only [Set.mem_Icc, Set.mem_Ico]; omega
    rw [hIco]; exact ncard_Ico_of_alt a (fun u ↦ by simp [Nat.even_add_one]) k

/-- Any finite order-connected set `S : Set ℕ` of cardinality `2 * k` contains `k` odd numbers. -/
theorem OrdConnected.ncard_odd_of_ncard_eq_two_mul (hS : S.OrdConnected) (hfin : S.Finite)
    {k : ℕ} (hcard : S.ncard = 2 * k) : {x ∈ S | Odd x}.ncard = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(Set.ncard_eq_zero hfin).mp hcard]
  · let a := sInf S
    have hS_eq : S = Set.Icc a (a + S.ncard - 1) :=
      hS.eq_Icc_sInf_ncard hfin (Set.nonempty_of_ncard_ne_zero (by omega))
    have hIco : S = Set.Ico a (a + 2 * k) := by
      rw [hS_eq, hcard]; ext x; simp only [Set.mem_Icc, Set.mem_Ico]; omega
    rw [hIco]; refine ncard_Ico_of_alt a (fun u ↦ ?_) k
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, Nat.even_add_one]; tauto

/-- Any finite order-connected set `S : Set ℕ` of cardinality `2` contains `1` even number. -/
theorem OrdConnected.ncard_even_of_ncard_eq_two (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 2) : {x ∈ S | Even x}.ncard = 1 :=
  hS.ncard_even_of_ncard_eq_two_mul hfin (k := 1) hcard

/-- Any finite order-connected set `S : Set ℕ` of cardinality `2` contains `1` odd number. -/
theorem OrdConnected.ncard_odd_of_ncard_eq_two (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 2) : {x ∈ S | Odd x}.ncard = 1 :=
  hS.ncard_odd_of_ncard_eq_two_mul hfin (k := 1) hcard

/-- Any finite order-connected set `S : Set ℕ` of cardinality `2` contains a unique even number. -/
theorem OrdConnected.existsUnique_even_of_ncard_eq_two (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 2) : ∃! x : ℕ, x ∈ S ∧ Even x := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hS.ncard_even_of_ncard_eq_two hfin hcard)
  have ha_mem : a ∈ {x ∈ S | Even x} := ha.symm ▸ Set.mem_singleton a
  exact ⟨a, ha_mem, fun x hx ↦ Set.mem_singleton_iff.mp (ha ▸ hx)⟩

/-- Any finite order-connected set `S : Set ℕ` of cardinality `2` contains a unique odd number. -/
theorem OrdConnected.existsUnique_odd_of_ncard_eq_two (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 2) : ∃! x : ℕ, x ∈ S ∧ Odd x := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hS.ncard_odd_of_ncard_eq_two hfin hcard)
  have ha_mem : a ∈ {x ∈ S | Odd x} := ha.symm ▸ Set.mem_singleton a
  exact ⟨a, ha_mem, fun x hx ↦ Set.mem_singleton_iff.mp (ha ▸ hx)⟩

/-- Distinct elements of a finite order-connected set `S : Set ℕ` of size `2` have opposite `Even`
values. -/
theorem OrdConnected.even_iff_not_even_of_ncard_eq_two (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 2) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    Even x ↔ ¬ Even y := by
  let a := sInf S
  have hS_eq : S = Set.Icc a (a + S.ncard - 1) := hS.eq_Icc_sInf_ncard hfin ⟨x, hx⟩
  have hpair : S = {a, a + 1} := by
    rw [hS_eq, hcard]; ext z; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · simp [Nat.even_add_one]
  · simp [Nat.even_add_one]
  · exact absurd rfl hne

/-- Distinct elements of a finite order-connected set `S : Set ℕ` of size `2` have opposite parity
(`Even x ↔ Odd y`). -/
theorem OrdConnected.even_iff_odd_of_ncard_eq_two (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 2) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    Even x ↔ Odd y := by
  rw [hS.even_iff_not_even_of_ncard_eq_two hfin hcard hx hy hne, Nat.not_even_iff_odd]

/-- Any finite order-connected set `S : Set ℕ` of cardinality `4` contains `2` even numbers. -/
theorem OrdConnected.ncard_even_of_ncard_eq_four (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 4) : {x ∈ S | Even x}.ncard = 2 :=
  hS.ncard_even_of_ncard_eq_two_mul hfin (k := 2) hcard

/-- Any finite order-connected set `S : Set ℕ` of cardinality `4` contains `2` odd numbers. -/
theorem OrdConnected.ncard_odd_of_ncard_eq_four (hS : S.OrdConnected) (hfin : S.Finite)
    (hcard : S.ncard = 4) : {x ∈ S | Odd x}.ncard = 2 :=
  hS.ncard_odd_of_ncard_eq_two_mul hfin (k := 2) hcard

end OrdConnectedNat

end Set

namespace SimpleGraph

/-! ### 2. Normalized `ofSym2` Constructors, Incident Spectra, and Degree Bounds -/

section NormalizedAndDegreeBounds

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Explicit characterization of `(EdgeLabeling.ofSym2 G f).incidentColorSet v`. -/
theorem EdgeLabeling.incidentColorSet_ofSym2 (G : SimpleGraph V) (f : Sym2 V → α) (v : V) :
    (EdgeLabeling.ofSym2 G f).incidentColorSet v =
      {k : α | ∃ u : V, G.Adj v u ∧ f s(v, u) = k} := by
  ext k
  simp only [EdgeLabeling.mem_incidentColorSet_iff, EdgeLabeling.ofSym2_get, Set.mem_ofPred_eq,
    exists_prop]

/-- Every `c.get u v h` in a normalized interval `t`-coloring belongs to `Set.Icc 1 t`. -/
theorem IsNormalizedIntervalEdgeColoring.get_mem_Icc {t : ℕ} {c : G.EdgeLabeling ℕ}
    (hc : G.IsNormalizedIntervalEdgeColoring t c) {u v : V} (h : G.Adj u v) :
    c.get u v h ∈ Set.Icc 1 t := by
  rw [EdgeLabeling.get_eq]
  exact hc.range_eq_Icc ▸ Set.mem_range_self (⟨s(u, v), h⟩ : G.edgeSet)

/-- Every color in `Set.Icc 1 t` is realized as `c.get u v h` on some edge `{u, v}` of `G`
under a normalized interval `t`-coloring. -/
theorem IsNormalizedIntervalEdgeColoring.exists_get_eq_of_mem_Icc {t : ℕ} {c : G.EdgeLabeling ℕ}
    (hc : G.IsNormalizedIntervalEdgeColoring t c) {k : ℕ} (hk : k ∈ Set.Icc 1 t) :
    ∃ (u v : V) (h : G.Adj u v), c.get u v h = k := by
  obtain ⟨⟨e, he⟩, hce⟩ := Set.mem_range.mp (hc.range_eq_Icc.symm ▸ hk)
  induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, hce⟩

/-- Every incident color set in a normalized interval `t`-coloring is contained in `Set.Icc 1 t`. -/
theorem IsNormalizedIntervalEdgeColoring.incidentColorSet_subset_Icc {t : ℕ}
    {c : G.EdgeLabeling ℕ} (hc : G.IsNormalizedIntervalEdgeColoring t c) (v : V) :
    c.incidentColorSet v ⊆ Set.Icc 1 t := by
  intro k hk; obtain ⟨u, h, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hk
  exact hc.get_mem_Icc h

/-- Any graph admitting a normalized interval `t`-coloring with `1 ≤ t` is non-edgeless. -/
theorem IsNormalizedIntervalEdgeColoring.ne_bot {t : ℕ} (ht : 1 ≤ t) {c : G.EdgeLabeling ℕ}
    (hc : G.IsNormalizedIntervalEdgeColoring t c) : G ≠ ⊥ := by
  rintro rfl; obtain ⟨_, _, huv, -⟩ := hc.exists_get_eq_of_mem_Icc ⟨le_rfl, ht⟩; exact huv

/-- Characterization of `IsNormalizedIntervalEdgeColoring t (EdgeLabeling.ofSym2 G f)` in terms
of `f : Sym2 V → ℕ`. -/
theorem isNormalizedIntervalEdgeColoring_ofSym2_iff {t : ℕ} {f : Sym2 V → ℕ} :
    G.IsNormalizedIntervalEdgeColoring t (EdgeLabeling.ofSym2 G f) ↔
      (∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → f s(v, w₁) = f s(v, w₂) → w₁ = w₂) ∧
      (∀ u v, G.Adj u v → f s(u, v) ∈ Set.Icc 1 t) ∧
      (∀ k ∈ Set.Icc 1 t, ∃ u v, G.Adj u v ∧ f s(u, v) = k) ∧
      ∀ v : V, {k : ℕ | ∃ u : V, G.Adj v u ∧ f s(v, u) = k}.OrdConnected := by
  rw [isNormalizedIntervalEdgeColoring_iff, isProperEdgeColoring_iff_forall_adj]
  simp only [EdgeLabeling.ofSym2_apply, EdgeLabeling.incidentColorSet_ofSym2]
  have hico : Set.Ico 1 (1 + t) = Set.Icc 1 t := by ext k; simp [Set.mem_Ico, Set.mem_Icc]; omega
  rw [hico]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hrange, hord⟩
    refine ⟨fun u v huv ↦ hrange ▸ Set.mem_range_self (⟨s(u, v), huv⟩ : G.edgeSet),
      fun k hk ↦ ?_, hord⟩
    obtain ⟨⟨e, he⟩, rfl⟩ := Set.mem_range.mp (hrange.symm ▸ hk)
    induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, rfl⟩
  · rintro ⟨hmem, hsurj, hord⟩
    refine ⟨Set.Subset.antisymm ?_ ?_, hord⟩
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v => exact hmem u v he
    · intro k hk; obtain ⟨u, v, huv, rfl⟩ := hsurj k hk; exact ⟨⟨s(u, v), huv⟩, rfl⟩

/-- Constructor for `IsNormalizedIntervalEdgeColoring t (EdgeLabeling.ofSym2 G f)` from
`f : Sym2 V → ℕ`. -/
theorem IsNormalizedIntervalEdgeColoring.ofSym2 {t : ℕ} {f : Sym2 V → ℕ}
    (hproper : ∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → f s(v, w₁) = f s(v, w₂) → w₁ = w₂)
    (hmem : ∀ u v, G.Adj u v → f s(u, v) ∈ Set.Icc 1 t)
    (hsurj : ∀ k ∈ Set.Icc 1 t, ∃ u v, G.Adj u v ∧ f s(u, v) = k)
    (hord : ∀ v : V, {k : ℕ | ∃ u : V, G.Adj v u ∧ f s(v, u) = k}.OrdConnected) :
    G.IsNormalizedIntervalEdgeColoring t (EdgeLabeling.ofSym2 G f) :=
  isNormalizedIntervalEdgeColoring_ofSym2_iff.mpr ⟨hproper, hmem, hsurj, hord⟩

private lemma range_neighbor_color_eq_incidentColorSet (c : G.EdgeLabeling α) (v : V) :
    Set.range (fun u : G.neighborSet v ↦ c.get v u.val u.property) = c.incidentColorSet v := by
  ext k
  simp only [Set.mem_range, Subtype.exists, mem_neighborSet, EdgeLabeling.mem_incidentColorSet_iff]

/-- Any vertex `v` with `[Finite (G.neighborSet v)]` has a finite incident color set. -/
theorem EdgeLabeling.finite_incidentColorSet_of_finite_neighborSet
    (c : G.EdgeLabeling α) (v : V) [Finite (G.neighborSet v)] : (c.incidentColorSet v).Finite := by
  rw [← range_neighbor_color_eq_incidentColorSet]; exact Set.finite_range _

/-- Under an interval `t`-coloring `c`, any vertex `v` with `1 ≤ G.degree v` has incident color
set `Set.Icc a (a + G.degree v - 1)` where `a = c.minIncidentColor v`. -/
theorem IsIntervalEdgeColoring.exists_incidentColorSet_eq_Icc [G.LocallyFinite] {t : ℕ}
    {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c) {v : V}
    (hdeg : 1 ≤ G.degree v) :
    ∃ a : ℕ, c.incidentColorSet v = Set.Icc a (a + G.degree v - 1) := by
  have hv : ¬ G.IsIsolated v := fun hiso ↦ by
    have h0 : G.degree v = 0 := by
      rw [← G.card_neighborFinset_eq_degree, hiso.neighborFinset_eq_empty, Finset.card_empty]
    omega
  refine ⟨c.minIncidentColor v, ?_⟩
  rw [hc.incidentColorSet_eq_Icc hv]
  have hid := hc.maxIncidentColor_add_one_eq hv
  exact congrArg (Set.Icc (c.minIncidentColor v)) (by omega)

/-- Under a normalized interval `t`-coloring `c`, any vertex `v` with `1 ≤ G.degree v` has incident
color set `Set.Icc a (a + G.degree v - 1)` for some `1 ≤ a` with `a + G.degree v - 1 ≤ t`. -/
theorem IsNormalizedIntervalEdgeColoring.exists_incidentColorSet_eq_Icc [G.LocallyFinite] {t : ℕ}
    {c : G.EdgeLabeling ℕ} (hc : G.IsNormalizedIntervalEdgeColoring t c) {v : V}
    (hdeg : 1 ≤ G.degree v) :
    ∃ a : ℕ, 1 ≤ a ∧ a + G.degree v - 1 ≤ t ∧
      c.incidentColorSet v = Set.Icc a (a + G.degree v - 1) := by
  obtain ⟨a, hIcc⟩ := hc.isIntervalEdgeColoring.exists_incidentColorSet_eq_Icc hdeg
  have ha_mem : a ∈ c.incidentColorSet v := hIcc ▸ ⟨le_rfl, by omega⟩
  have hb_mem : a + G.degree v - 1 ∈ c.incidentColorSet v := hIcc ▸ ⟨by omega, le_rfl⟩
  exact ⟨a, (hc.incidentColorSet_subset_Icc v ha_mem).1,
    (hc.incidentColorSet_subset_Icc v hb_mem).2, hIcc⟩

/-- At any vertex of degree `2` under a normalized interval `t`-coloring,
`c.incidentColorSet v = {a, a + 1}` with `1 ≤ a` and `a + 1 ≤ t`. -/
theorem IsNormalizedIntervalEdgeColoring.exists_incidentColorSet_eq_pair_of_degree_eq_two
    [G.LocallyFinite] {t : ℕ} {c : G.EdgeLabeling ℕ}
    (hc : G.IsNormalizedIntervalEdgeColoring t c) {v : V} (hdeg : G.degree v = 2) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 1 ≤ t ∧ c.incidentColorSet v = {a, a + 1} := by
  obtain ⟨a, ha1, hat, hIcc⟩ := hc.exists_incidentColorSet_eq_Icc (v := v) (by omega)
  refine ⟨a, ha1, by omega, ?_⟩
  rw [hIcc, hdeg]; ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- At any vertex of degree `3` under a normalized interval `t`-coloring,
`c.incidentColorSet v = {a, a + 1, a + 2}` with `1 ≤ a` and `a + 2 ≤ t`. -/
theorem IsNormalizedIntervalEdgeColoring.exists_incidentColorSet_eq_triple_of_degree_eq_three
    [G.LocallyFinite] {t : ℕ} {c : G.EdgeLabeling ℕ}
    (hc : G.IsNormalizedIntervalEdgeColoring t c) {v : V} (hdeg : G.degree v = 3) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 2 ≤ t ∧ c.incidentColorSet v = {a, a + 1, a + 2} := by
  obtain ⟨a, ha1, hat, hIcc⟩ := hc.exists_incidentColorSet_eq_Icc (v := v) (by omega)
  refine ⟨a, ha1, by omega, ?_⟩
  rw [hIcc, hdeg]; ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Every locally finite vertex `v` satisfies `G.degree v ≤ t` under an interval `t`-coloring. -/
theorem IsIntervalEdgeColoring.degree_le [G.LocallyFinite] {t : ℕ} {c : G.EdgeLabeling ℕ}
    (hc : G.IsIntervalEdgeColoring t c) (v : V) : G.degree v ≤ t := by
  obtain ⟨c₁, hc₁⟩ := hc.exists_range_eq_Ico
  have hsub : c.incidentColorSet v ⊆ Set.Ico c₁ (c₁ + t) := by
    rw [← hc₁]
    intro k hk
    obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hk
    exact ⟨⟨s(v, u), hu⟩, rfl⟩
  rw [← hc.ncard_incidentColorSet_eq_degree v]
  refine (Set.ncard_le_ncard hsub (Set.finite_Ico c₁ (c₁ + t))).trans ?_
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]; omega

/-- On a finite graph, any interval `t`-coloring satisfies `G.maxDegree ≤ t`. -/
theorem IsIntervalEdgeColoring.maxDegree_le [Fintype V] [DecidableRel G.Adj] {t : ℕ}
    {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c) : G.maxDegree ≤ t := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr => obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex; rw [hv]; exact hc.degree_le v

/-- On a finite graph admitting an interval `t`-coloring with `0 < t`, `1 ≤ G.maxDegree`. -/
theorem IsIntervalEdgeColoring.one_le_maxDegree [Fintype V] [DecidableRel G.Adj] {t : ℕ}
    (ht : 0 < t) {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c) :
    1 ≤ G.maxDegree := by
  obtain ⟨c₁, hc₁⟩ := hc.exists_range_eq_Ico
  obtain ⟨⟨e, he⟩, -⟩ := Set.mem_range.mp (hc₁.symm ▸ Set.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  induction e using Sym2.ind with | _ u v =>
  have hpos : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr he⟩
  exact hpos.trans (G.degree_le_maxDegree u)

/-- Any interval `t`-coloring with `0 < t` witnesses `G.IsIntervalColorable`. -/
theorem IsIntervalEdgeColoring.isIntervalColorable {t : ℕ} (ht : 0 < t) {c : G.EdgeLabeling ℕ}
    (hc : G.IsIntervalEdgeColoring t c) : G.IsIntervalColorable :=
  ⟨t, ht, c, hc⟩

/-- On a finite interval-colorable graph `G`, `G.maxDegree ≤ G.minIntervalColors`. -/
theorem IsIntervalColorable.maxDegree_le_minIntervalColors [Fintype V] [DecidableRel G.Adj]
    (h : G.IsIntervalColorable) : G.maxDegree ≤ G.minIntervalColors := by
  obtain ⟨_, hc⟩ := h.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
  exact hc.isIntervalEdgeColoring.maxDegree_le

/-- If a finite graph with `0 < G.maxDegree` admits an interval `G.maxDegree`-coloring,
`w(G) = G.maxDegree`. -/
theorem IsIntervalEdgeColoring.minIntervalColors_eq_maxDegree [Fintype V] [DecidableRel G.Adj]
    (hpos : 0 < G.maxDegree) {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring G.maxDegree c) :
    G.minIntervalColors = G.maxDegree :=
  le_antisymm (IsIntervalColorable.minIntervalColors_le hpos hc)
    (hc.isIntervalColorable hpos).maxDegree_le_minIntervalColors

/-- Every interval-colorable graph satisfies `1 ≤ G.minIntervalColors`. -/
theorem IsIntervalColorable.one_le_minIntervalColors (h : G.IsIntervalColorable) :
    1 ≤ G.minIntervalColors := h.minIntervalColors_pos

/-- Upper-bound threshold for `minIntervalColors` on an interval-colorable graph. -/
theorem IsIntervalColorable.minIntervalColors_le_iff (h : G.IsIntervalColorable) {k : ℕ} :
    G.minIntervalColors ≤ k ↔
      ∃ t ≤ k, 0 < t ∧ ∃ c : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t c :=
  ⟨fun hle ↦ ⟨G.minIntervalColors, hle, h.minIntervalColors_pos,
      let ⟨c, hc⟩ := h.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
      ⟨c, hc.isIntervalEdgeColoring⟩⟩,
    fun ⟨_, htk, ht, _, hc⟩ ↦ (IsIntervalColorable.minIntervalColors_le ht hc).trans htk⟩

/-- Lower-bound threshold for `minIntervalColors` on an interval-colorable graph. -/
theorem IsIntervalColorable.le_minIntervalColors_iff (h : G.IsIntervalColorable) {k : ℕ} :
    k ≤ G.minIntervalColors ↔
      ∀ (t : ℕ), 0 < t → ∀ (c : G.EdgeLabeling ℕ), G.IsIntervalEdgeColoring t c → k ≤ t := by
  refine ⟨fun hle _ ht _ hc ↦ hle.trans (IsIntervalColorable.minIntervalColors_le ht hc),
    fun hall ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
  exact hall G.minIntervalColors h.minIntervalColors_pos c hc.isIntervalEdgeColoring

/-- Exact value characterization for `minIntervalColors` on an interval-colorable graph. -/
theorem IsIntervalColorable.minIntervalColors_eq_iff (h : G.IsIntervalColorable) {k : ℕ} :
    G.minIntervalColors = k ↔
      (0 < k ∧ ∃ c : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring k c) ∧
        ∀ (t : ℕ), 0 < t → ∀ (c : G.EdgeLabeling ℕ), G.IsIntervalEdgeColoring t c → k ≤ t := by
  refine ⟨fun hk ↦ ?_, fun ⟨⟨hk, _, hc⟩, hall⟩ ↦ ?_⟩
  · subst hk
    obtain ⟨c, hc⟩ := h.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
    exact ⟨⟨h.minIntervalColors_pos, c, hc.isIntervalEdgeColoring⟩,
      fun _ ht _ hc' ↦ IsIntervalColorable.minIntervalColors_le ht hc'⟩
  · exact le_antisymm (IsIntervalColorable.minIntervalColors_le hk hc)
      (h.le_minIntervalColors_iff.mpr hall)

private lemma pullback_iso_symm_cancel (e : G ≃g H) (c : H.EdgeLabeling α) :
    (c.pullback e.toHom).pullback e.symm.toHom = c :=
  funext fun d ↦ congrArg c (e.mapEdgeSet.apply_symm_apply d)

/-- Graph isomorphisms preserve and reflect interval `t`-colorings under pullback. -/
theorem Iso.isIntervalEdgeColoring_iff (e : G ≃g H) {t : ℕ} {c : H.EdgeLabeling ℕ} :
    G.IsIntervalEdgeColoring t (c.pullback e.toHom) ↔ H.IsIntervalEdgeColoring t c :=
  ⟨fun h ↦ by simpa [pullback_iso_symm_cancel e c] using h.pullback_iso e.symm,
    fun h ↦ h.pullback_iso e⟩

/-- Graph isomorphisms preserve and reflect normalized interval `t`-colorings under pullback. -/
theorem Iso.isNormalizedIntervalEdgeColoring_iff (e : G ≃g H) {t : ℕ} {c : H.EdgeLabeling ℕ} :
    G.IsNormalizedIntervalEdgeColoring t (c.pullback e.toHom) ↔
      H.IsNormalizedIntervalEdgeColoring t c :=
  ⟨fun h ↦ by simpa [pullback_iso_symm_cancel e c] using h.pullback_iso e.symm,
    fun h ↦ h.pullback_iso e⟩

end NormalizedAndDegreeBounds

/-! ### 3. Color-Class Matchings, Parity Obstructions, and Regular Graphs -/

section ParityAndRegular

variable {V α : Type*} {G : SimpleGraph V}

/-- If `c` is a proper edge coloring of `G` and every vertex `v : V` has a unique incident color in
`c.incidentColorSet v` satisfying `P`, then the `P`-colored edges form a `1`-factor of `G`. -/
theorem IsProperEdgeColoring.exists_isOneFactor_of_forall_existsUnique_incidentColorSet
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) {P : α → Prop}
    (hP : ∀ v : V, ∃! k : α, k ∈ c.incidentColorSet v ∧ P k) :
    ∃ μ : V → V, G.IsOneFactor μ ∧ ∀ v : V, ∃ h : G.Adj v (μ v), P (c.get v (μ v) h) := by
  have hex : ∀ v : V, ∃ w : V, ∃ h : G.Adj v w, P (c.get v w h) := fun v ↦ by
    obtain ⟨k, ⟨hk_inc, hkP⟩, -⟩ := hP v
    obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hk_inc
    exact ⟨w, hw, hkP⟩
  have huniq : ∀ (v w₁ w₂ : V) (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂),
      P (c.get v w₁ h₁) → P (c.get v w₂ h₂) → w₁ = w₂ := by
    intro v w₁ w₂ h₁ h₂ hP₁ hP₂
    obtain ⟨k, -, hk_uniq⟩ := hP v
    have heq₁ : c.get v w₁ h₁ = k := hk_uniq _ ⟨EdgeLabeling.mem_incidentColorSet_of_adj h₁, hP₁⟩
    have heq₂ : c.get v w₂ h₂ = k := hk_uniq _ ⟨EdgeLabeling.mem_incidentColorSet_of_adj h₂, hP₂⟩
    exact isProperEdgeColoring_iff_forall_adj.mp hc v w₁ w₂ h₁ h₂ (heq₁.trans heq₂.symm)
  let μ : V → V := fun v ↦ (hex v).choose
  have hadj : ∀ v : V, G.Adj v (μ v) := fun v ↦ (hex v).choose_spec.choose
  have hcol : ∀ v : V, P (c.get v (μ v) (hadj v)) := fun v ↦ (hex v).choose_spec.choose_spec
  have hinv : Function.Involutive μ := fun v ↦ by
    have hsymm : P (c.get (μ v) v (hadj v).symm) := by rw [EdgeLabeling.get_comm]; exact hcol v
    exact (huniq (μ v) v (μ (μ v)) (hadj v).symm (hadj (μ v)) hsymm (hcol (μ v))).symm
  exact ⟨μ, isOneFactor_iff.mpr ⟨hinv, hadj⟩, fun v ↦ ⟨hadj v, hcol v⟩⟩

/-- If `c` is a proper edge coloring of `G` and color `k` appears at every vertex `v : V`, then
the `k`-colored edges form a functional `1`-factor `μ : V → V` of `G`. -/
theorem IsProperEdgeColoring.exists_isOneFactor_of_forall_mem_incidentColorSet
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) {k : α}
    (hk : ∀ v : V, k ∈ c.incidentColorSet v) : ∃ μ : V → V, G.IsOneFactor μ := by
  obtain ⟨μ, hμ, -⟩ :=
    hc.exists_isOneFactor_of_forall_existsUnique_incidentColorSet (P := (· = k))
      fun v ↦ ⟨k, ⟨hk v, rfl⟩, fun _ h ↦ h.2⟩
  exact ⟨μ, hμ⟩

/-- On a `[Fintype V]` graph, if a single color `k` appears at every vertex under a proper edge
coloring, then `Even (Fintype.card V)`. -/
theorem IsProperEdgeColoring.even_card_of_forall_mem_incidentColorSet [Fintype V]
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) {k : α}
    (hk : ∀ v : V, k ∈ c.incidentColorSet v) : Even (Fintype.card V) := by
  obtain ⟨μ, hμ⟩ := hc.exists_isOneFactor_of_forall_mem_incidentColorSet hk
  exact even_card_of_isOneFactor hμ

/-- On a `[Finite V]` graph, if a single color `k` appears at every vertex under a proper edge
coloring, then `Even (Nat.card V)`. -/
theorem IsProperEdgeColoring.even_natCard_of_forall_mem_incidentColorSet [Finite V]
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) {k : α}
    (hk : ∀ v : V, k ∈ c.incidentColorSet v) : Even (Nat.card V) := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]; exact hc.even_card_of_forall_mem_incidentColorSet hk

/-- Under a normalized interval `3`-coloring, every vertex `v` of degree at least `2` is incident
to color `2`. -/
theorem IsNormalizedIntervalEdgeColoring.two_mem_incidentColorSet_of_two_le_degree
    [G.LocallyFinite] {c : G.EdgeLabeling ℕ} (hc : G.IsNormalizedIntervalEdgeColoring 3 c)
    {v : V} (hdeg : 2 ≤ G.degree v) : 2 ∈ c.incidentColorSet v := by
  obtain ⟨a, ha1, hat, hIcc⟩ := hc.exists_incidentColorSet_eq_Icc (v := v) (by omega)
  rw [hIcc, Set.mem_Icc]; omega

/-- Middle-color parity for normalized interval `3`-colorings (`Fintype` form): if `G` admits a
normalized interval `3`-coloring and `∀ v, 2 ≤ G.degree v`, then `Even (Fintype.card V)`. -/
theorem IsNormalizedIntervalEdgeColoring.even_card_of_three_of_forall_two_le_degree [Fintype V]
    [DecidableRel G.Adj] {c : G.EdgeLabeling ℕ} (hc : G.IsNormalizedIntervalEdgeColoring 3 c)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) : Even (Fintype.card V) :=
  hc.1.even_card_of_forall_mem_incidentColorSet (k := 2)
    fun v ↦ hc.two_mem_incidentColorSet_of_two_le_degree (hdeg v)

/-- Middle-color parity for normalized interval `3`-colorings (`Finite` form): if `G` is locally
finite on a finite vertex type, admits a normalized interval `3`-coloring, and
`∀ v, 2 ≤ G.degree v`, then `Even (Nat.card V)`. -/
theorem IsNormalizedIntervalEdgeColoring.even_natCard_of_three_of_forall_two_le_degree [Finite V]
    [G.LocallyFinite] {c : G.EdgeLabeling ℕ} (hc : G.IsNormalizedIntervalEdgeColoring 3 c)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) : Even (Nat.card V) :=
  hc.1.even_natCard_of_forall_mem_incidentColorSet (k := 2)
    fun v ↦ hc.two_mem_incidentColorSet_of_two_le_degree (hdeg v)

/-- Every locally finite `2`-regular graph admitting an interval `t`-coloring has a `1`-factor
formed by its even-colored edges. -/
theorem IsIntervalEdgeColoring.exists_isOneFactor_of_isRegularOfDegree_two [G.LocallyFinite]
    {t : ℕ} {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c)
    (hreg : G.IsRegularOfDegree 2) : ∃ μ : V → V, G.IsOneFactor μ := by
  obtain ⟨μ, hμ, -⟩ :=
    hc.isProperEdgeColoring.exists_isOneFactor_of_forall_existsUnique_incidentColorSet
      (P := Even) fun v ↦
        (hc.ordConnected_incidentColorSet v).existsUnique_even_of_ncard_eq_two
          (hc.finite_incidentColorSet v)
          ((hc.ncard_incidentColorSet_eq_degree v).trans (hreg v))
  exact ⟨μ, hμ⟩

/-- `2`-regular parity obstruction (`Fintype` form): every finite `2`-regular interval-colorable
graph has even order. -/
theorem IsIntervalColorable.even_card_of_isRegularOfDegree_two [Fintype V] [DecidableRel G.Adj]
    (h : G.IsIntervalColorable) (hreg : G.IsRegularOfDegree 2) : Even (Fintype.card V) := by
  obtain ⟨_, _, c, hc⟩ := h
  obtain ⟨μ, hμ⟩ := hc.exists_isOneFactor_of_isRegularOfDegree_two hreg
  exact even_card_of_isOneFactor hμ

/-- `2`-regular parity obstruction (`Finite` form): every locally finite `2`-regular
interval-colorable graph on a finite vertex type has `Even (Nat.card V)`. -/
theorem IsIntervalColorable.even_natCard_of_isRegularOfDegree_two [Finite V] [G.LocallyFinite]
    (h : G.IsIntervalColorable) (hreg : G.IsRegularOfDegree 2) : Even (Nat.card V) := by
  cases nonempty_fintype V; obtain ⟨_, _, c, hc⟩ := h
  obtain ⟨μ, hμ⟩ := hc.exists_isOneFactor_of_isRegularOfDegree_two hreg
  rw [Nat.card_eq_fintype_card]; exact even_card_of_isOneFactor hμ

private lemma eq_of_mem_Icc_of_mod_eq {a r x y : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ Set.Icc a (a + r - 1)) (hy : y ∈ Set.Icc a (a + r - 1)) (hmod : x % r = y % r) :
    x = y := by
  have key : ∀ {u v : ℕ}, u ≤ v → v - u < r → u % r = v % r → u = v := fun {u v} huv hlt hm ↦ by
    have hmeq : u + 0 ≡ u + (v - u) [MOD r] := by simp [Nat.ModEq, Nat.add_sub_of_le huv, hm]
    have hd0 : 0 ≡ v - u [MOD r] := Nat.ModEq.add_left_cancel' u hmeq
    have hd : v - u = 0 := by simp [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hd0; exact hd0.symm
    omega
  rcases le_total x y with hxy | hyx
  · exact key hxy (by rw [Set.mem_Icc] at hx hy; omega) hmod
  · exact (key hyx (by rw [Set.mem_Icc] at hx hy; omega) hmod.symm).symm

/-- Modulo-`r` palette compression: on any locally finite `r`-regular graph (`1 ≤ r`), compressing
an interval `t`-coloring `c` (`0 < t`) via `x ↦ x % r + 1` yields a normalized interval
`r`-coloring. -/
theorem IsIntervalEdgeColoring.mod_isNormalizedIntervalEdgeColoring_of_isRegularOfDegree
    [G.LocallyFinite] {r t : ℕ} (hr : 1 ≤ r) (ht : 0 < t) (hreg : G.IsRegularOfDegree r)
    {c : G.EdgeLabeling ℕ} (hc : G.IsIntervalEdgeColoring t c) :
    G.IsNormalizedIntervalEdgeColoring r (c.compRight fun x ↦ x % r + 1) := by
  let c' : G.EdgeLabeling ℕ := c.compRight fun x ↦ x % r + 1
  have hproper : G.IsProperEdgeColoring c' := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    obtain ⟨a, hIcc⟩ := hc.exists_incidentColorSet_eq_Icc (v := v) (by rw [hreg v]; exact hr)
    have hx₁ : c.get v w₁ h₁ ∈ Set.Icc a (a + r - 1) :=
      hreg v ▸ hIcc ▸ EdgeLabeling.mem_incidentColorSet_of_adj h₁
    have hx₂ : c.get v w₂ h₂ ∈ Set.Icc a (a + r - 1) :=
      hreg v ▸ hIcc ▸ EdgeLabeling.mem_incidentColorSet_of_adj h₂
    have hmod : c.get v w₁ h₁ % r = c.get v w₂ h₂ % r := by
      have heq' : c.get v w₁ h₁ % r + 1 = c.get v w₂ h₂ % r + 1 := heq; omega
    exact isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring v w₁ w₂ h₁ h₂
      (eq_of_mem_Icc_of_mod_eq hr hx₁ hx₂ hmod)
  have hinc_eq : ∀ v : V, c'.incidentColorSet v = Set.Icc 1 r := fun v ↦ by
    have hsub : c'.incidentColorSet v ⊆ Set.Icc 1 r := by
      rintro _ ⟨u, hu, rfl⟩
      have hlt : c.get v u hu % r < r := Nat.mod_lt _ hr
      change c.get v u hu % r + 1 ∈ Set.Icc 1 r; rw [Set.mem_Icc]; omega
    have hcard_Icc : (Set.Icc 1 r).ncard = r := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have hcard_inc : (c'.incidentColorSet v).ncard = r :=
      (hproper.ncard_incidentColorSet_eq_degree v).trans (hreg v)
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.finite_Icc 1 r)
  have hrange : Set.range c' = Set.Ico 1 (1 + r) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨e, rfl⟩
      have hlt : c e % r < r := Nat.mod_lt _ hr
      change c e % r + 1 ∈ Set.Ico 1 (1 + r); rw [Set.mem_Ico]; omega
    · obtain ⟨c₁, hc₁⟩ := hc.exists_range_eq_Ico
      obtain ⟨⟨e, he⟩, -⟩ := Set.mem_range.mp (hc₁.symm ▸ Set.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      induction e using Sym2.ind with | _ u₀ v₀ =>
      intro k hk
      have hkIcc : k ∈ Set.Icc 1 r := by rw [Set.mem_Ico] at hk; exact ⟨hk.1, by omega⟩
      obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ((hinc_eq u₀).symm ▸ hkIcc)
      exact ⟨⟨s(u₀, w), hw⟩, rfl⟩
  refine ⟨hproper, hrange, fun v ↦ ?_⟩
  change (c'.incidentColorSet v).OrdConnected; rw [hinc_eq v]; exact Set.ordConnected_Icc

/-- Every locally finite `r`-regular (`1 ≤ r`) interval-colorable graph satisfies `w(G) = r`. -/
theorem IsIntervalColorable.minIntervalColors_eq_of_isRegularOfDegree [G.LocallyFinite] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree r) (h : G.IsIntervalColorable) :
    G.minIntervalColors = r := by
  obtain ⟨c, hc⟩ := h.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
  have hrpos : 0 < r := hr
  have hcm := hc.isIntervalEdgeColoring.mod_isNormalizedIntervalEdgeColoring_of_isRegularOfDegree
    hr h.minIntervalColors_pos hreg
  have hle : G.minIntervalColors ≤ r :=
    IsIntervalColorable.minIntervalColors_le hrpos hcm.isIntervalEdgeColoring
  obtain ⟨e, -⟩ := h.edgeSet_nonempty
  induction e using Sym2.ind with | _ u₀ v₀ =>
  have hge : r ≤ G.minIntervalColors :=
    hreg u₀ ▸ hc.isIntervalEdgeColoring.degree_le u₀
  exact le_antisymm hle hge

/-- Every finite `r`-regular (`1 ≤ r`) interval-colorable graph has even order. -/
theorem IsIntervalColorable.even_card_of_isRegularOfDegree [Fintype V] [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree r) (h : G.IsIntervalColorable) :
    Even (Fintype.card V) := by
  obtain ⟨_, ht, c, hc⟩ := h
  have hc' := hc.mod_isNormalizedIntervalEdgeColoring_of_isRegularOfDegree hr ht hreg
  refine hc'.1.even_card_of_forall_mem_incidentColorSet (k := 1) fun v ↦ ?_
  obtain ⟨a, ha1, har, hIcc⟩ :=
    hc'.exists_incidentColorSet_eq_Icc (v := v) (by rw [hreg v]; exact hr)
  have ha_eq : a = 1 := by rw [hreg v] at har; omega
  rw [hIcc, ha_eq]; exact ⟨le_rfl, by rw [hreg v]; omega⟩

end ParityAndRegular

end SimpleGraph
