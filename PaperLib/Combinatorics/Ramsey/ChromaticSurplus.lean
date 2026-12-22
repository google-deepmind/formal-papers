module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Chromatic Surplus and Exact Evaluations on Standard Graph Families

This module introduces the chromatic surplus $s(H)$ of a simple graph $H$—defined as the smallest
cardinality of a color class across all proper $\chi(H)$-colorings of $H$—and develops its
isomorphism invariance, attainment and pigeonhole cardinality bounds on finite graphs, and exact
closed-form evaluations across standard families arising in off-diagonal graph Ramsey theory.

## Main declarations

- **Definition & isomorphism invariance**: `SimpleGraph.chromaticSurplus`,
  `SimpleGraph.chromaticSurplus_def`, `SimpleGraph.chromaticSurplus_of_isEmpty`,
  `SimpleGraph.Iso.chromaticSurplus_eq`.
- **Attainment, positivity, and pigeonhole bounds**: `SimpleGraph.one_le_chromaticNumber_toNat`,
  `SimpleGraph.exists_coloring_card_eq_chromaticSurplus`,
  `SimpleGraph.chromaticSurplus_le_card_fiber`,
  `SimpleGraph.chromaticSurplus_le_card_fiber_of_embedding`, `SimpleGraph.one_le_chromaticSurplus`,
  `SimpleGraph.chromaticNumber_toNat_mul_chromaticSurplus_le`,
  `SimpleGraph.chromaticSurplus_le_card`,
  `SimpleGraph.HasNoIsolatedVertices.two_le_chromaticNumber`,
  `SimpleGraph.HasNoIsolatedVertices.two_le_chromaticNumber_toNat`.
- **Edgeless and complete graphs**: `SimpleGraph.chromaticSurplus_bot`,
  `SimpleGraph.chromaticSurplus_eq_card_of_chromaticNumber_toNat_eq_one`,
  `SimpleGraph.chromaticSurplus_top`, `SimpleGraph.chromaticSurplus_top_fin`.
- **Disjoint unions of cliques**: `SimpleGraph.cliqueUnionTwoIsoSumTop`,
  `SimpleGraph.chromaticNumber_sum_top`, `SimpleGraph.chromaticNumber_toNat_sum_top`,
  `SimpleGraph.chromaticSurplus_sum_top_self`, `SimpleGraph.chromaticSurplus_sum_top_of_lt`,
  `SimpleGraph.chromaticSurplus_sum_top`, `SimpleGraph.hasNoIsolatedVertices_sum_top`,
  `SimpleGraph.chromaticNumber_cliqueUnion_const`,
  `SimpleGraph.chromaticNumber_toNat_cliqueUnion_const`,
  `SimpleGraph.chromaticSurplus_cliqueUnion_const`, `SimpleGraph.chromaticNumber_cliqueUnion_two`,
  `SimpleGraph.chromaticNumber_toNat_cliqueUnion_two`,
  `SimpleGraph.chromaticSurplus_cliqueUnion_two`,
  `SimpleGraph.hasNoIsolatedVertices_cliqueUnion_const`.
- **Connected bipartite graphs and double stars**:
  `SimpleGraph.Connected.chromaticNumber_eq_two_of_coloring`,
  `SimpleGraph.Connected.chromaticNumber_toNat_eq_two_of_coloring`,
  `SimpleGraph.Connected.chromaticSurplus_eq_min_of_coloring`, `SimpleGraph.doubleStarBicoloring`,
  `SimpleGraph.chromaticNumber_doubleStar`, `SimpleGraph.chromaticNumber_toNat_doubleStar`,
  `SimpleGraph.chromaticSurplus_doubleStar`, `SimpleGraph.hasNoIsolatedVertices_doubleStar`.

## References

* Sinan Hu, Yuejian Peng, *The Ramsey Number for a Forest versus Disjoint Union of Complete
  Graphs*, arXiv:2201.04884 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Private Helpers -/

private lemma chromaticNumber_ne_top_of_finite {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.chromaticNumber ≠ ⊤ := by
  cases nonempty_fintype W
  exact (H.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne

private lemma coe_chromaticNumber_toNat_of_finite {W : Type*} [Finite W] (H : SimpleGraph W) :
    (H.chromaticNumber.toNat : ℕ∞) = H.chromaticNumber :=
  ENat.natCast_toNat (chromaticNumber_ne_top_of_finite H)

private lemma surjective_of_coloring_chromaticNumber_toNat {W : Type*} [Finite W]
    {H : SimpleGraph W} (c : H.Coloring (Fin H.chromaticNumber.toNat)) :
    Function.Surjective c := by
  have hle : (H.chromaticNumber.toNat : ℕ∞) ≤ H.chromaticNumber := by
    rw [coe_chromaticNumber_toNat_of_finite]
  exact le_chromaticNumber_iff_forall_surjective.mp hle c

private lemma one_le_card_fiber {W : Type*} [Finite W] {H : SimpleGraph W}
    (c : H.Coloring (Fin H.chromaticNumber.toNat)) (i : Fin H.chromaticNumber.toNat) :
    1 ≤ Nat.card {w : W // c w = i} := by
  obtain ⟨w, hw⟩ := surjective_of_coloring_chromaticNumber_toNat c i
  have hne : Nonempty {w : W // c w = i} := ⟨⟨w, hw⟩⟩
  exact Nat.card_pos

private lemma card_fiber_eq_one_of_bijective {X Y : Type*} {g : X → Y}
    (hg : Function.Bijective g) (y : Y) : Nat.card {x : X // g x = y} = 1 := by
  obtain ⟨x, hx⟩ := hg.2 y
  have huniq : Unique {x' : X // g x' = y} :=
    ⟨⟨⟨x, hx⟩⟩, fun ⟨x', hx'⟩ ↦ Subtype.ext (hg.1 (hx'.trans hx.symm))⟩
  exact Nat.card_unique

private def sumFiberEquiv {A B α : Type*} (f : A ⊕ B → α) (a : α) :
    {w : A ⊕ B // f w = a} ≃ {x : A // f (.inl x) = a} ⊕ {y : B // f (.inr y) = a} where
  toFun | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩ | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
  invFun | .inl ⟨x, hx⟩ => ⟨.inl x, hx⟩ | .inr ⟨y, hy⟩ => ⟨.inr y, hy⟩
  left_inv | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ | .inr ⟨_, _⟩ => rfl

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : ∃ y : Fin n, x ≠ y := by
  by_cases hx : x.val = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv : x.val = 1 := congrArg Fin.val h; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hx (congrArg Fin.val h)⟩

/-! ### 2. Definition of Chromatic Surplus and Isomorphism Invariance -/

section Definition

/-- The **chromatic surplus** $s(H)$ of a simple graph $H$ on $W$ is the minimum cardinality of a
color class across all proper $k$-colorings $c : H.\mathrm{Coloring}\;(\mathrm{Fin}\;k)$ where
$k = H.\mathrm{chromaticNumber}.\mathrm{toNat}$ (evaluating to $0$ when no such color class exists,
in particular when $W$ is empty). -/
noncomputable def chromaticSurplus {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {m : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
    (i : Fin H.chromaticNumber.toNat), Nat.card {w : W // c w = i} = m}

/-- Definitional unfolding of `SimpleGraph.chromaticSurplus`. -/
lemma chromaticSurplus_def {W : Type*} (H : SimpleGraph W) :
    H.chromaticSurplus =
      sInf {m : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
        (i : Fin H.chromaticNumber.toNat), Nat.card {w : W // c w = i} = m} := by rfl

/-- The chromatic surplus of a graph on an empty vertex type is `0`. -/
@[simp]
theorem chromaticSurplus_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) :
    H.chromaticSurplus = 0 := by
  have hk : H.chromaticNumber.toNat = 0 := by simp
  suffices {m : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
      (i : Fin H.chromaticNumber.toNat), Nat.card {w : W // c w = i} = m} = ∅ by
    rw [chromaticSurplus_def, this, Nat.sInf_empty]
  ext m
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, i, _⟩
  exact Fin.elim0 (hk ▸ i)

private lemma chromaticSurplus_set_subset_of_iso {W W' : Type*}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    {m : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
      (i : Fin H.chromaticNumber.toNat), Nat.card {w : W // c w = i} = m} ⊆
    {m : ℕ | ∃ (c' : H'.Coloring (Fin H'.chromaticNumber.toNat))
      (i' : Fin H'.chromaticNumber.toNat), Nat.card {w' : W' // c' w' = i'} = m} := by
  have hk : H.chromaticNumber.toNat = H'.chromaticNumber.toNat :=
    congrArg ENat.toNat (chromaticNumber_congr e)
  rintro _ ⟨c, i, rfl⟩
  let g : Fin H.chromaticNumber.toNat ≃ Fin H'.chromaticNumber.toNat := finCongr hk
  let c' : H'.Coloring (Fin H'.chromaticNumber.toNat) :=
    H'.recolorOfEquiv g (c.comp e.symm.toHom)
  refine ⟨c', g i, Nat.card_congr ?_⟩
  exact
    { toFun := fun ⟨w', hw'⟩ ↦ ⟨e.symm w', g.injective hw'⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e w, by
        change g (c (e.symm (e w))) = g i
        rw [e.symm_apply_apply, hw]⟩
      left_inv := fun ⟨w', _⟩ ↦ Subtype.ext (e.apply_symm_apply w')
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w) }

/-- Graph isomorphisms preserve chromatic surplus. -/
theorem Iso.chromaticSurplus_eq {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : H.chromaticSurplus = H'.chromaticSurplus := by
  rw [chromaticSurplus_def, chromaticSurplus_def]
  exact congrArg sInf (Set.Subset.antisymm (chromaticSurplus_set_subset_of_iso e)
    (chromaticSurplus_set_subset_of_iso e.symm))

end Definition

/-! ### 3. Fundamental Bounds and Attainment -/

section Bounds

/-- Every finite nonempty simple graph has positive natural chromatic number
`1 ≤ H.chromaticNumber.toNat`. -/
theorem one_le_chromaticNumber_toNat {W : Type*} [Finite W] [Nonempty W] (H : SimpleGraph W) :
    1 ≤ H.chromaticNumber.toNat := by
  cases nonempty_fintype W
  have hpos : 0 < H.chromaticNumber := H.colorable_of_fintype.chromaticNumber_pos
  rw [← coe_chromaticNumber_toNat_of_finite H, Nat.cast_pos] at hpos
  exact hpos

/-- For any finite nonempty simple graph `H`, the chromatic surplus `H.chromaticSurplus` is
attained as the cardinality of some color class in a proper `H.chromaticNumber.toNat`-coloring. -/
theorem exists_coloring_card_eq_chromaticSurplus {W : Type*} [Finite W] [Nonempty W]
    (H : SimpleGraph W) :
    ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat)) (i : Fin H.chromaticNumber.toNat),
      Nat.card {w : W // c w = i} = H.chromaticSurplus := by
  obtain ⟨c₀⟩ := H.colorable_chromaticNumber_of_fintype
  let i₀ : Fin H.chromaticNumber.toNat := ⟨0, one_le_chromaticNumber_toNat H⟩
  have hne : {m : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
      (i : Fin H.chromaticNumber.toNat), Nat.card {w : W // c w = i} = m}.Nonempty :=
    ⟨Nat.card {w : W // c₀ w = i₀}, c₀, i₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every color class of every proper `H.chromaticNumber.toNat`-coloring of a simple graph
`H` has `Nat.card` at least `H.chromaticSurplus`. -/
theorem chromaticSurplus_le_card_fiber {W : Type*} {H : SimpleGraph W}
    (c : H.Coloring (Fin H.chromaticNumber.toNat)) (i : Fin H.chromaticNumber.toNat) :
    H.chromaticSurplus ≤ Nat.card {w : W // c w = i} :=
  csInf_le (OrderBot.bddBelow _) ⟨c, i, rfl⟩

/-- Pulling back a proper `H.chromaticNumber.toNat`-coloring of a finite graph `G` along a graph
embedding `f : H ↪g G` bounds `H.chromaticSurplus` by every color-class cardinality of `G`. -/
theorem chromaticSurplus_le_card_fiber_of_embedding {W U : Type*} [Finite U]
    {H : SimpleGraph W} {G : SimpleGraph U} (f : H ↪g G)
    (c : G.Coloring (Fin H.chromaticNumber.toNat)) (i : Fin H.chromaticNumber.toNat) :
    H.chromaticSurplus ≤ Nat.card {u : U // c u = i} := by
  refine (chromaticSurplus_le_card_fiber (c.comp f.toHom) i).trans ?_
  exact Nat.card_le_card_of_injective
    (fun x : {w : W // (c.comp f.toHom) w = i} ↦ (⟨f x.val, x.property⟩ : {u : U // c u = i}))
    fun x y hxy ↦ Subtype.ext (f.injective (congrArg Subtype.val hxy))

/-- Every finite nonempty simple graph has chromatic surplus at least `1`. -/
theorem one_le_chromaticSurplus {W : Type*} [Finite W] [Nonempty W] (H : SimpleGraph W) :
    1 ≤ H.chromaticSurplus := by
  obtain ⟨c, i, hci⟩ := exists_coloring_card_eq_chromaticSurplus H
  rw [← hci]
  exact one_le_card_fiber c i

/-- For any finite simple graph `H`, partitioning `W` into the color classes of a proper
`H.chromaticNumber.toNat`-coloring gives
`H.chromaticNumber.toNat * H.chromaticSurplus ≤ Nat.card W`. -/
theorem chromaticNumber_toNat_mul_chromaticSurplus_le {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.chromaticNumber.toNat * H.chromaticSurplus ≤ Nat.card W := by
  cases nonempty_fintype W
  classical
  obtain ⟨c⟩ := H.colorable_chromaticNumber_of_fintype
  have hsum : ∑ i : Fin H.chromaticNumber.toNat, Fintype.card {w : W // c w = i} =
      Fintype.card W := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  rw [Nat.card_eq_fintype_card, ← hsum]
  calc H.chromaticNumber.toNat * H.chromaticSurplus
      = ∑ _i : Fin H.chromaticNumber.toNat, H.chromaticSurplus := by simp
    _ ≤ ∑ i : Fin H.chromaticNumber.toNat, Fintype.card {w : W // c w = i} := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Nat.card_eq_fintype_card]
        exact chromaticSurplus_le_card_fiber c i

/-- The chromatic surplus of any finite simple graph is at most its vertex count `Nat.card W`. -/
theorem chromaticSurplus_le_card {W : Type*} [Finite W] (H : SimpleGraph W) :
    H.chromaticSurplus ≤ Nat.card W := by
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  · calc H.chromaticSurplus
        = 1 * H.chromaticSurplus := (one_mul _).symm
      _ ≤ H.chromaticNumber.toNat * H.chromaticSurplus :=
          Nat.mul_le_mul_right _ (one_le_chromaticNumber_toNat H)
      _ ≤ Nat.card W := chromaticNumber_toNat_mul_chromaticSurplus_le H

/-- Every nonempty simple graph without isolated vertices has chromatic number at least `2`. -/
theorem HasNoIsolatedVertices.two_le_chromaticNumber {W : Type*} [Nonempty W]
    {H : SimpleGraph W} (hH : H.HasNoIsolatedVertices) : 2 ≤ H.chromaticNumber := by
  obtain ⟨v⟩ := ‹Nonempty W›
  obtain ⟨w, hvw⟩ := hasNoIsolatedVertices_iff.mp hH v
  exact two_le_chromaticNumber_of_adj hvw

/-- Every finite nonempty simple graph without isolated vertices satisfies
`2 ≤ H.chromaticNumber.toNat`. -/
theorem HasNoIsolatedVertices.two_le_chromaticNumber_toNat {W : Type*} [Finite W] [Nonempty W]
    {H : SimpleGraph W} (hH : H.HasNoIsolatedVertices) : 2 ≤ H.chromaticNumber.toNat := by
  have h2 : (2 : ℕ∞) ≤ H.chromaticNumber := hH.two_le_chromaticNumber
  rw [← coe_chromaticNumber_toNat_of_finite H] at h2
  exact_mod_cast h2

end Bounds

/-! ### 4. Edgeless and Complete Graphs -/

section BotAndTop

/-- The chromatic surplus of the edgeless graph `⊥` on any finite type `W` equals `Nat.card W`. -/
@[simp]
theorem chromaticSurplus_bot {W : Type*} [Finite W] :
    (⊥ : SimpleGraph W).chromaticSurplus = Nat.card W := by
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  · obtain ⟨c, i, hci⟩ := exists_coloring_card_eq_chromaticSurplus (⊥ : SimpleGraph W)
    have hk : (⊥ : SimpleGraph W).chromaticNumber.toNat = 1 := by rw [chromaticNumber_bot]; rfl
    have hsub : Subsingleton (Fin (⊥ : SimpleGraph W).chromaticNumber.toNat) := hk ▸ inferInstance
    rw [← hci]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun w ↦ Subsingleton.elim (c w) i)

/-- Any finite simple graph `H` with `H.chromaticNumber.toNat = 1` is edgeless and therefore has
chromatic surplus `Nat.card W`. -/
theorem chromaticSurplus_eq_card_of_chromaticNumber_toNat_eq_one {W : Type*} [Finite W]
    {H : SimpleGraph W} (hk : H.chromaticNumber.toNat = 1) : H.chromaticSurplus = Nat.card W := by
  have h1 : H.chromaticNumber = 1 := by
    rw [← coe_chromaticNumber_toNat_of_finite H, hk, Nat.cast_one]
  obtain ⟨rfl, _⟩ := chromaticNumber_eq_one_iff.mp h1
  exact chromaticSurplus_bot

/-- The chromatic surplus of the complete graph `⊤` on any finite nonempty type `W` is `1`. -/
@[simp]
theorem chromaticSurplus_top {W : Type*} [Finite W] [Nonempty W] :
    (⊤ : SimpleGraph W).chromaticSurplus = 1 := by
  refine le_antisymm ?_ (one_le_chromaticSurplus (⊤ : SimpleGraph W))
  have hmul := chromaticNumber_toNat_mul_chromaticSurplus_le (⊤ : SimpleGraph W)
  have hk : (⊤ : SimpleGraph W).chromaticNumber.toNat = Nat.card W := by
    cases nonempty_fintype W
    rw [chromaticNumber_top, ENat.toNat_natCast, Nat.card_eq_fintype_card]
  rw [hk] at hmul
  exact Nat.le_of_mul_le_mul_left (hmul.trans_eq (mul_one _).symm) Nat.card_pos

/-- For `1 ≤ m`, the complete graph `⊤ : SimpleGraph (Fin m)` has chromatic surplus `1`. -/
theorem chromaticSurplus_top_fin {m : ℕ} (hm : 1 ≤ m) :
    (⊤ : SimpleGraph (Fin m)).chromaticSurplus = 1 :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; chromaticSurplus_top

end BotAndTop

/-! ### 5. Disjoint Unions of Complete Graphs and Uniform Clique Unions -/

section CliqueSumsAndUnions

/-- Canonical graph isomorphism `2 K_m ≃g K_m ⊕g K_m` identifying the two-component uniform clique
union `cliqueUnion (fun _ : Fin 2 ↦ m)` with the binary disjoint sum of `⊤ : SimpleGraph (Fin m)`
with itself. -/
def cliqueUnionTwoIsoSumTop (m : ℕ) :
    cliqueUnion (fun _ : Fin 2 ↦ m) ≃g (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m)) where
  toFun | ⟨0, i⟩ => .inl i | ⟨1, i⟩ => .inr i
  invFun | .inl i => ⟨0, i⟩ | .inr i => ⟨1, i⟩
  left_inv | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  right_inv | .inl _ | .inr _ => rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨r, i⟩; rcases v with ⟨s, j⟩
    fin_cases r <;> fin_cases s <;> simp

@[simp] theorem cliqueUnionTwoIsoSumTop_apply_zero (m : ℕ) (i : Fin m) :
    cliqueUnionTwoIsoSumTop m ⟨0, i⟩ = .inl i := by rfl

@[simp] theorem cliqueUnionTwoIsoSumTop_apply_one (m : ℕ) (i : Fin m) :
    cliqueUnionTwoIsoSumTop m ⟨1, i⟩ = .inr i := by rfl

@[simp] theorem cliqueUnionTwoIsoSumTop_symm_apply_inl (m : ℕ) (i : Fin m) :
    (cliqueUnionTwoIsoSumTop m).symm (.inl i) = ⟨0, i⟩ := by rfl

@[simp] theorem cliqueUnionTwoIsoSumTop_symm_apply_inr (m : ℕ) (i : Fin m) :
    (cliqueUnionTwoIsoSumTop m).symm (.inr i) = ⟨1, i⟩ := by rfl

/-- For `l ≤ m`, the disjoint union `(⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))` has
chromatic number `m`. -/
theorem chromaticNumber_sum_top {m l : ℕ} (hml : l ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).chromaticNumber = m := by
  rw [chromaticNumber_sum, chromaticNumber_top, chromaticNumber_top,
    Fintype.card_fin, Fintype.card_fin]
  exact max_eq_left (Nat.cast_le.mpr hml)

/-- For `l ≤ m`, the natural chromatic number of
`(⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))` equals `m`. -/
theorem chromaticNumber_toNat_sum_top {m l : ℕ} (hml : l ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).chromaticNumber.toNat = m := by
  rw [chromaticNumber_sum_top hml, ENat.toNat_natCast]

private lemma bijective_of_top_coloring_of_toNat_eq {n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) (c : (⊤ : SimpleGraph (Fin n)).Coloring α) :
    Function.Bijective c := by
  have hinj : Function.Injective c := Hom.injective_of_top_hom c
  exact (Fintype.bijective_iff_injective_and_card c).mpr ⟨hinj, by simp [hcard]⟩

/-- For `1 ≤ m`, the disjoint union `K_m ⊕g K_m` of two equal complete graphs has chromatic
surplus `2`. -/
theorem chromaticSurplus_sum_top_self (m : ℕ) (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))).chromaticSurplus = 2 := by
  set H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))
  have hne : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  have hk : H.chromaticNumber.toNat = m := chromaticNumber_toNat_sum_top le_rfl
  obtain ⟨c, i, hci⟩ := exists_coloring_card_eq_chromaticSurplus H
  rw [← hci, Nat.card_congr (sumFiberEquiv c i), Nat.card_sum]
  have hL : Function.Bijective c.sumLeft :=
    bijective_of_top_coloring_of_toNat_eq (by simp [hk]) c.sumLeft
  have hR : Function.Bijective c.sumRight :=
    bijective_of_top_coloring_of_toNat_eq (by simp [hk]) c.sumRight
  have hcL : Nat.card {x : Fin m // c (.inl x) = i} = 1 :=
    card_fiber_eq_one_of_bijective hL i
  have hcR : Nat.card {y : Fin m // c (.inr y) = i} = 1 :=
    card_fiber_eq_one_of_bijective hR i
  rw [hcL, hcR]

/-- For `1 ≤ l` and `l < m`, the disjoint union `K_m ⊕g K_l` of two complete graphs of strictly
different orders has chromatic surplus `1`. -/
theorem chromaticSurplus_sum_top_of_lt {m l : ℕ} (hl : 1 ≤ l) (hml : l < m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).chromaticSurplus = 1 := by
  set H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))
  have hne : Nonempty (Fin m ⊕ Fin l) := ⟨.inr ⟨0, hl⟩⟩
  have hk : H.chromaticNumber.toNat = m := chromaticNumber_toNat_sum_top hml.le
  refine le_antisymm ?_ (one_le_chromaticSurplus H)
  let e : Fin m ≃ Fin H.chromaticNumber.toNat := finCongr hk.symm
  let cL : (⊤ : SimpleGraph (Fin m)).Coloring (Fin H.chromaticNumber.toNat) :=
    Coloring.mk e fun huv ↦ e.injective.ne huv
  let cR : (⊤ : SimpleGraph (Fin l)).Coloring (Fin H.chromaticNumber.toNat) :=
    Coloring.mk (fun y ↦ e (Fin.castLE hml.le y)) fun huv ↦
      e.injective.ne ((Fin.castLE_injective hml.le).ne huv)
  let c₀ : H.Coloring (Fin H.chromaticNumber.toNat) := cL.sum cR
  let i₀ : Fin H.chromaticNumber.toNat := e ⟨l, hml⟩
  refine (chromaticSurplus_le_card_fiber c₀ i₀).trans ?_
  rw [Nat.card_congr (sumFiberEquiv c₀ i₀), Nat.card_sum]
  have hcL : Nat.card {x : Fin m // c₀ (.inl x) = i₀} = 1 :=
    card_fiber_eq_one_of_bijective e.bijective i₀
  have hemp : IsEmpty {y : Fin l // c₀ (.inr y) = i₀} :=
    ⟨fun ⟨y, hy⟩ ↦ by
      have hy' : Fin.castLE hml.le y = ⟨l, hml⟩ := e.injective hy
      exact Nat.ne_of_lt y.isLt (congrArg Fin.val hy')⟩
  have hcR : Nat.card {y : Fin l // c₀ (.inr y) = i₀} = 0 := by simp
  rw [hcL, hcR]

/-- For `1 ≤ l ≤ m`, the chromatic surplus of
`(⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))` is `2` when `m = l` and `1` when
`l < m`. -/
theorem chromaticSurplus_sum_top {m l : ℕ} (hl : 1 ≤ l) (hml : l ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).chromaticSurplus =
      if m = l then 2 else 1 := by
  split_ifs with h
  · subst h
    exact chromaticSurplus_sum_top_self m hl
  · exact chromaticSurplus_sum_top_of_lt hl (lt_of_le_of_ne hml (Ne.symm h))

/-- When `2 ≤ m` and `2 ≤ l`, the disjoint sum
`(⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))` has no isolated vertices. -/
theorem hasNoIsolatedVertices_sum_top {m l : ℕ} (hm : 2 ≤ m) (hl : 2 ≤ l) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff]
  rintro (x | y)
  · obtain ⟨x', hx'⟩ := exists_ne_fin hm x
    exact ⟨.inl x', sum_adj_inl.mpr hx'⟩
  · obtain ⟨y', hy'⟩ := exists_ne_fin hl y
    exact ⟨.inr y', sum_adj_inr.mpr hy'⟩

/-- For `1 ≤ t`, the uniform clique union `cliqueUnion (fun _ : Fin t ↦ m)` of `t` copies of `K_m`
has chromatic number `m`. -/
theorem chromaticNumber_cliqueUnion_const {t m : ℕ} (ht : 1 ≤ t) :
    (cliqueUnion (fun _ : Fin t ↦ m)).chromaticNumber = m := by
  refine le_antisymm ?_ ?_
  · have hcol : (cliqueUnion (fun _ : Fin t ↦ m)).Colorable m :=
      ⟨Coloring.mk (fun u ↦ u.2) fun {u v} huv h2 ↦ by
        obtain ⟨hne, h1⟩ := cliqueUnion_adj.mp huv
        exact hne (Sigma.ext h1 (heq_of_eq h2))⟩
    exact hcol.chromaticNumber_le
  · let f : (⊤ : SimpleGraph (Fin m)) →g cliqueUnion (fun _ : Fin t ↦ m) :=
      { toFun := fun x ↦ ⟨⟨0, ht⟩, x⟩
        map_rel' := fun hxy ↦ cliqueUnion_adj_mk_self.mpr hxy }
    simpa [chromaticNumber_top] using chromaticNumber_mono_of_hom f

/-- For `1 ≤ t`, the natural chromatic number of `cliqueUnion (fun _ : Fin t ↦ m)` equals `m`. -/
theorem chromaticNumber_toNat_cliqueUnion_const {t m : ℕ} (ht : 1 ≤ t) :
    (cliqueUnion (fun _ : Fin t ↦ m)).chromaticNumber.toNat = m := by
  rw [chromaticNumber_cliqueUnion_const ht, ENat.toNat_natCast]

/-- For `1 ≤ t` and `1 ≤ m`, the uniform clique union `cliqueUnion (fun _ : Fin t ↦ m)` has
chromatic surplus `t`. -/
theorem chromaticSurplus_cliqueUnion_const {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (cliqueUnion (fun _ : Fin t ↦ m)).chromaticSurplus = t := by
  set H := cliqueUnion (fun _ : Fin t ↦ m)
  have hne : Nonempty (Σ _ : Fin t, Fin m) := ⟨⟨⟨0, ht⟩, ⟨0, hm⟩⟩⟩
  have hk : H.chromaticNumber.toNat = m := chromaticNumber_toNat_cliqueUnion_const ht
  obtain ⟨c, i, hci⟩ := exists_coloring_card_eq_chromaticSurplus H
  rw [← hci]
  have hbij : Function.Bijective (fun u : {u : Σ _ : Fin t, Fin m // c u = i} ↦ u.val.1) := by
    refine ⟨fun ⟨⟨r, x⟩, hu⟩ ⟨⟨s, y⟩, hv⟩ hrs ↦ ?_, fun r ↦ ?_⟩
    · dsimp at hrs
      subst hrs
      have hxy : x = y := by
        by_contra hne_xy
        exact c.valid (cliqueUnion_adj_mk_self.mpr hne_xy) (hu.trans hv.symm)
      subst hxy
      rfl
    · let g : Fin m → Fin H.chromaticNumber.toNat := fun x ↦ c ⟨r, x⟩
      have hginj : Function.Injective g := fun x y hxy ↦ by
        by_contra hne_xy
        exact c.valid (cliqueUnion_adj_mk_self.mpr hne_xy) hxy
      have hg : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hk]⟩
      obtain ⟨x, hx⟩ := hg.2 i
      exact ⟨⟨⟨r, x⟩, hx⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

/-- The two-component clique union `cliqueUnion (fun _ : Fin 2 ↦ m)` has chromatic number `m`. -/
theorem chromaticNumber_cliqueUnion_two (m : ℕ) :
    (cliqueUnion (fun _ : Fin 2 ↦ m)).chromaticNumber = m :=
  chromaticNumber_cliqueUnion_const (by omega)

/-- The natural chromatic number of `cliqueUnion (fun _ : Fin 2 ↦ m)` equals `m`. -/
theorem chromaticNumber_toNat_cliqueUnion_two (m : ℕ) :
    (cliqueUnion (fun _ : Fin 2 ↦ m)).chromaticNumber.toNat = m :=
  chromaticNumber_toNat_cliqueUnion_const (by omega)

/-- For `1 ≤ m`, the two-component clique union `cliqueUnion (fun _ : Fin 2 ↦ m)` has chromatic
surplus `2`. -/
theorem chromaticSurplus_cliqueUnion_two {m : ℕ} (hm : 1 ≤ m) :
    (cliqueUnion (fun _ : Fin 2 ↦ m)).chromaticSurplus = 2 :=
  chromaticSurplus_cliqueUnion_const (by omega) hm

/-- When `2 ≤ m`, the uniform clique union `cliqueUnion (fun _ : Fin t ↦ m)` has no isolated
vertices. -/
theorem hasNoIsolatedVertices_cliqueUnion_const {t m : ℕ} (hm : 2 ≤ m) :
    (cliqueUnion (fun _ : Fin t ↦ m)).HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff]
  rintro ⟨r, x⟩
  obtain ⟨y, hxy⟩ := exists_ne_fin hm x
  exact ⟨⟨r, y⟩, cliqueUnion_adj_mk_self.mpr hxy⟩

end CliqueSumsAndUnions

/-! ### 6. Connected Bipartite Graphs and Double Stars -/

section ConnectedBipartiteAndDoubleStar

private lemma eq_or_swap_of_preconnected_coloring_fin_two {W : Type*} {H : SimpleGraph W}
    (hconn : H.Preconnected) (c₀ c : H.Coloring (Fin 2)) :
    (∀ w, c w = c₀ w) ∨ ∀ w, (c w = 0 ↔ c₀ w = 1) ∧ (c w = 1 ↔ c₀ w = 0) := by
  let cB₀ : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c₀
  let cB : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c
  rcases cB₀.eq_or_eq_recolorOfEquiv_boolNot hconn cB with hsame | hswap
  · left
    intro w
    have hw : cB w = cB₀ w := DFunLike.congr_fun hsame w
    exact finTwoEquiv.injective hw
  · right
    intro w
    have hw : cB w = (H.recolorOfEquiv Equiv.boolNot cB₀) w := DFunLike.congr_fun hswap w
    change finTwoEquiv (c w) = !(finTwoEquiv (c₀ w)) at hw
    generalize c w = a, c₀ w = b at hw ⊢
    fin_cases a <;> fin_cases b <;> simp_all

/-- Any connected graph admitting a proper `2`-coloring whose two color classes are both nonempty
has chromatic number `2`. -/
theorem Connected.chromaticNumber_eq_two_of_coloring {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (c₀ : H.Coloring (Fin 2))
    (h0 : ∃ w, c₀ w = 0) (h1 : ∃ w, c₀ w = 1) :
    H.chromaticNumber = 2 := by
  have hcol : H.Colorable 2 := ⟨c₀⟩
  refine le_antisymm hcol.chromaticNumber_le ?_
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have huv : u ≠ v := fun h ↦ by
    have hc : (0 : Fin 2) = 1 := hu.symm.trans ((congrArg c₀ h).trans hv)
    exact Fin.zero_ne_one hc
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact two_le_chromaticNumber_of_adj hadj

/-- Any connected graph admitting a proper `2`-coloring whose two color classes are both nonempty
has natural chromatic number `2`. -/
theorem Connected.chromaticNumber_toNat_eq_two_of_coloring {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (c₀ : H.Coloring (Fin 2))
    (h0 : ∃ w, c₀ w = 0) (h1 : ∃ w, c₀ w = 1) :
    H.chromaticNumber.toNat = 2 := by
  rw [hconn.chromaticNumber_eq_two_of_coloring c₀ h0 h1]
  rfl

/-- For a finite connected graph `H` with a proper `2`-coloring `c₀ : H.Coloring (Fin 2)` whose
two color classes are both nonempty, the chromatic surplus equals the minimum of the two color
class cardinalities. -/
theorem Connected.chromaticSurplus_eq_min_of_coloring {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (c₀ : H.Coloring (Fin 2))
    (h0 : ∃ w, c₀ w = 0) (h1 : ∃ w, c₀ w = 1) :
    H.chromaticSurplus =
      min (Nat.card {w : W // c₀ w = 0}) (Nat.card {w : W // c₀ w = 1}) := by
  have hne : Nonempty W := hconn.nonempty
  have hk : H.chromaticNumber.toNat = 2 :=
    hconn.chromaticNumber_toNat_eq_two_of_coloring c₀ h0 h1
  let e : Fin 2 ≃ Fin H.chromaticNumber.toNat := finCongr hk.symm
  refine le_antisymm ?_ ?_
  · let c₀' : H.Coloring (Fin H.chromaticNumber.toNat) := H.recolorOfEquiv e c₀
    have hle0 : H.chromaticSurplus ≤ Nat.card {w : W // c₀ w = 0} := by
      refine (chromaticSurplus_le_card_fiber c₀' (e 0)).trans_eq ?_
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ e.apply_eq_iff_eq)
    have hle1 : H.chromaticSurplus ≤ Nat.card {w : W // c₀ w = 1} := by
      refine (chromaticSurplus_le_card_fiber c₀' (e 1)).trans_eq ?_
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ e.apply_eq_iff_eq)
    exact le_min hle0 hle1
  · obtain ⟨c, i, hci⟩ := exists_coloring_card_eq_chromaticSurplus H
    rw [← hci]
    let c' : H.Coloring (Fin 2) := H.recolorOfEquiv e.symm c
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, e.symm i = j := ⟨e.symm i, rfl⟩
    have hcj : Nat.card {w : W // c w = i} = Nat.card {w : W // c' w = j} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by
        rw [← hj]
        change c w = i ↔ e.symm (c w) = e.symm i
        exact e.symm.apply_eq_iff_eq.symm)
    rw [hcj]
    have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases eq_or_swap_of_preconnected_coloring_fin_two hconn.preconnected c₀ c' with hsame | hswap
    · rcases hj01 with rfl | rfl
      · have heq : Nat.card {w : W // c' w = 0} = Nat.card {w : W // c₀ w = 0} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by rw [hsame w])
        exact heq ▸ min_le_left _ _
      · have heq : Nat.card {w : W // c' w = 1} = Nat.card {w : W // c₀ w = 1} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by rw [hsame w])
        exact heq ▸ min_le_right _ _
    · rcases hj01 with rfl | rfl
      · have heq : Nat.card {w : W // c' w = 0} = Nat.card {w : W // c₀ w = 1} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ (hswap w).1)
        exact heq ▸ min_le_right _ _
      · have heq : Nat.card {w : W // c' w = 1} = Nat.card {w : W // c₀ w = 0} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ (hswap w).2)
        exact heq ▸ min_le_left _ _

/-- Canonical proper `2`-coloring of `doubleStar a b` assigning color `0` to the right center
`Sum.inr none` and the `a` left leaves `Sum.inl (some i)`, and color `1` to the left center
`Sum.inl none` and the `b` right leaves `Sum.inr (some j)`. -/
def doubleStarBicoloring (a b : ℕ) : (doubleStar a b).Coloring (Fin 2) :=
  Coloring.mk
    (fun | .inl none => 1 | .inl (some _) => 0 | .inr none => 0 | .inr (some _) => 1)
    (by rintro ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) hadj <;> simp at hadj ⊢)

@[simp] theorem doubleStarBicoloring_apply_inl_none (a b : ℕ) :
    doubleStarBicoloring a b (.inl none) = 1 := by rfl

@[simp] theorem doubleStarBicoloring_apply_inl_some (a b : ℕ) (i : Fin a) :
    doubleStarBicoloring a b (.inl (some i)) = 0 := by rfl

@[simp] theorem doubleStarBicoloring_apply_inr_none (a b : ℕ) :
    doubleStarBicoloring a b (.inr none) = 0 := by rfl

@[simp] theorem doubleStarBicoloring_apply_inr_some (a b : ℕ) (j : Fin b) :
    doubleStarBicoloring a b (.inr (some j)) = 1 := by rfl

/-- Every double star `doubleStar a b` has chromatic number `2`. -/
theorem chromaticNumber_doubleStar (a b : ℕ) : (doubleStar a b).chromaticNumber = 2 :=
  (isTree_doubleStar a b).connected.chromaticNumber_eq_two_of_coloring
    (doubleStarBicoloring a b) ⟨.inr none, rfl⟩ ⟨.inl none, rfl⟩

/-- Every double star `doubleStar a b` has natural chromatic number `2`. -/
theorem chromaticNumber_toNat_doubleStar (a b : ℕ) :
    (doubleStar a b).chromaticNumber.toNat = 2 :=
  (isTree_doubleStar a b).connected.chromaticNumber_toNat_eq_two_of_coloring
    (doubleStarBicoloring a b) ⟨.inr none, rfl⟩ ⟨.inl none, rfl⟩

private lemma card_doubleStarBicoloring_zero (a b : ℕ) :
    Nat.card {w : Option (Fin a) ⊕ Option (Fin b) // doubleStarBicoloring a b w = 0} = a + 1 := by
  let e0 : {w : Option (Fin a) ⊕ Option (Fin b) // doubleStarBicoloring a b w = 0} ≃
      Option (Fin a) :=
    { toFun
        | ⟨.inr none, _⟩ => none | ⟨.inl (some i), _⟩ => some i
        | ⟨.inl none, h⟩ | ⟨.inr (some _), h⟩ => absurd h.symm Fin.zero_ne_one
      invFun | none => ⟨.inr none, rfl⟩ | some i => ⟨.inl (some i), rfl⟩
      left_inv
        | ⟨.inr none, _⟩ | ⟨.inl (some _), _⟩ => rfl
        | ⟨.inl none, h⟩ | ⟨.inr (some _), h⟩ => absurd h.symm Fin.zero_ne_one
      right_inv | none | some _ => rfl }
  rw [Nat.card_congr e0, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- The chromatic surplus of the double star `doubleStar a b` is `min a b + 1`. -/
theorem chromaticSurplus_doubleStar (a b : ℕ) :
    (doubleStar a b).chromaticSurplus = min a b + 1 := by
  rw [(isTree_doubleStar a b).connected.chromaticSurplus_eq_min_of_coloring
    (doubleStarBicoloring a b) ⟨.inr none, rfl⟩ ⟨.inl none, rfl⟩]
  have hc1 : Nat.card {w : Option (Fin a) ⊕ Option (Fin b) // doubleStarBicoloring a b w = 1} =
      b + 1 := by
    let e1 : {w : Option (Fin a) ⊕ Option (Fin b) // doubleStarBicoloring a b w = 1} ≃
        {w : Option (Fin b) ⊕ Option (Fin a) // doubleStarBicoloring b a w = 0} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨doubleStarCommIso a b w, by
          rcases w with (_ | _) | (_ | _) <;> simp_all⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨doubleStarCommIso b a w, by
          rcases w with (_ | _) | (_ | _) <;> simp_all⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by rcases w with _ | _ <;> rfl)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by rcases w with _ | _ <;> rfl) }
    rw [Nat.card_congr e1, card_doubleStarBicoloring_zero]
  rw [card_doubleStarBicoloring_zero, hc1]
  omega

/-- Every double star `doubleStar a b` has no isolated vertices. -/
theorem hasNoIsolatedVertices_doubleStar (a b : ℕ) :
    (doubleStar a b).HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff]
  rintro ((_ | _) | (_ | _))
  exacts [⟨.inr none, by simp⟩, ⟨.inl none, by simp⟩, ⟨.inl none, by simp⟩, ⟨.inr none, by simp⟩]

end ConnectedBipartiteAndDoubleStar

end SimpleGraph
