module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.OrientedMatroid.Chirotope
public import PaperLib.Combinatorics.OrientedMatroid.UnderlyingMatroid.Basic

/-!
# Rank-3 Chirotope Zero-Loci, Acyclic Reorientation, and Initial Wire Order

This module develops the 3-element Grassmann–Plücker sign calculus, the chirotope zero-locus
characterization of hyperplanes in simple rank-`3` matroids, and the acyclic reorientation and
initial bottom-to-top wire ordering of any simple rank-`3` chirotope on `Fin (n + 1)` (`2 ≤ n`)
relative to a chosen element `g = Fin.last n` at infinity.

## Main declarations

- `LineArrangement.chi3`, `LineArrangement.chi3_gp`, `LineArrangement.chi3_gp_zero`,
  `LineArrangement.chi3_gp_pos_left`: rank-`3` chirotope evaluation and strict 3-term
  Grassmann–Plücker propagation.
- `LineArrangement.lineSet`, `LineArrangement.lineSet_eq_of_mem`,
  `LineArrangement.isHyperplane_iff_exists_lineSet`: chirotope zero-locus flats and exact hyperplane
  characterization for simple rank-`3` chirotopes.
- `LineArrangement.exists_min_of_strictTotalOrderOn`: finite nonempty minimum under any strict total
  order on a `Finset`.
- `LineArrangement.normalizedSortedChirotope`: reorients and sorts any simple rank-`3` chirotope on
  `Fin (n + 1)` (`2 ≤ n`) so that `slopeLt` is transitive and invariant under parallelism `parG` and
  `Fin n`'s standard order agrees with the asymptotic order at $x = -\infty$.
- `LineArrangement.exists_normalizedSortedChirotope_id3`: concrete `Fin 3` non-vacuity witness.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Matroid

namespace LineArrangement

section Chi3AndHyperplanes

/-- Evaluation of a rank-`3` chirotope `χ` on the triple `![a, b, c]`. -/
@[expose] def chi3 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c : E) : SignType :=
  χ ![a, b, c]

private lemma prependTwo_eq_vec3 {E : Type*} (a b c : E) :
    OrientedMatroid.prependTwo a b (fun _ : Fin 1 ↦ c) = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

lemma chi3_swap01 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c : E) :
    chi3 χ b a c = -chi3 χ a b c := by
  have h : (![a, b, c] : Fin 3 → E) ∘ Equiv.swap 0 1 = ![b, a, c] := by
    ext i; fin_cases i <;> rfl
  simpa [chi3, h] using χ.apply_comp_swap (by decide : (0 : Fin 3) ≠ 1) ![a, b, c]

lemma chi3_swap12 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c : E) :
    chi3 χ a c b = -chi3 χ a b c := by
  have h : (![a, b, c] : Fin 3 → E) ∘ Equiv.swap 1 2 = ![a, c, b] := by
    ext i; fin_cases i <;> rfl
  simpa [chi3, h] using χ.apply_comp_swap (by decide : (1 : Fin 3) ≠ 2) ![a, b, c]

lemma chi3_swap02 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c : E) :
    chi3 χ c b a = -chi3 χ a b c := by
  have h : (![a, b, c] : Fin 3 → E) ∘ Equiv.swap 0 2 = ![c, b, a] := by
    ext i; fin_cases i <;> rfl
  simpa [chi3, h] using χ.apply_comp_swap (by decide : (0 : Fin 3) ≠ 2) ![a, b, c]

lemma chi3_rot {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c : E) :
    chi3 χ b c a = chi3 χ a b c := by
  rw [chi3_swap01 χ c b a, chi3_swap02 χ a b c, neg_neg]

lemma chi3_rot2 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c : E) :
    chi3 χ c a b = chi3 χ a b c :=
  (chi3_rot χ c a b).symm

lemma chi3_self01 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a c : E) : chi3 χ a a c = 0 :=
  χ.toFun_eq_zero_of_not_injective fun h ↦
    (by decide : (0 : Fin 3) ≠ 1) (h (by simp))

lemma chi3_self12 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b : E) : chi3 χ a b b = 0 :=
  χ.toFun_eq_zero_of_not_injective fun h ↦
    (by decide : (1 : Fin 3) ≠ 2) (h (by simp))

lemma chi3_self02 {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b : E) : chi3 χ a b a = 0 :=
  χ.toFun_eq_zero_of_not_injective fun h ↦
    (by decide : (0 : Fin 3) ≠ 2) (h (by simp))

/-- Three-term Grassmann–Plücker sign inequality for `LineArrangement.chi3` with fixed pivot `p`. -/
lemma chi3_gp {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c d p : E)
    (h1 : 0 ≤ chi3 χ a d p * chi3 χ b c p)
    (h2 : 0 ≤ chi3 χ c d p * chi3 χ a b p) :
    0 ≤ chi3 χ a c p * chi3 χ b d p := by
  have h := χ.grassmannPlucker (by decide : 2 ≤ 3) a b c d (fun _ ↦ p)
  simp only [prependTwo_eq_vec3] at h
  exact h h1 h2

/-- Degenerate 3-term Grassmann–Plücker equality for `LineArrangement.chi3` when
`chi3 χ a b p = 0`. -/
lemma chi3_gp_zero {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c d p : E)
    (hz : chi3 χ a b p = 0) :
    chi3 χ a d p * chi3 χ b c p = chi3 χ a c p * chi3 χ b d p := by
  have h := χ.grassmannPlucker_eq_of_zero (by decide : 2 ≤ 3) a b c d (fun _ ↦ p)
  simp only [prependTwo_eq_vec3] at h
  exact h hz

/-- Strict positive 3-term Grassmann–Plücker propagation: if `chi3 χ a d p * chi3 χ b c p = 1` and
`0 ≤ chi3 χ c d p * chi3 χ a b p`, then `chi3 χ a c p * chi3 χ b d p = 1`. -/
lemma chi3_gp_pos_left {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b c d p : E)
    (h1 : chi3 χ a d p * chi3 χ b c p = 1)
    (h2 : 0 ≤ chi3 χ c d p * chi3 χ a b p) :
    chi3 χ a c p * chi3 χ b d p = 1 := by
  have hnn : 0 ≤ chi3 χ a c p * chi3 χ b d p := chi3_gp χ a b c d p (by rw [h1]; decide) h2
  rcases SignType.trichotomy (chi3 χ a c p * chi3 χ b d p) with hneg | hz | hpos
  · rw [hneg] at hnn; exact absurd hnn (by decide)
  · exfalso
    rcases mul_eq_zero.mp hz with hac | hbd
    · have heq := chi3_gp_zero χ a c b d p hac
      rw [chi3_swap01 χ b c p, mul_neg, h1] at heq
      rw [mul_comm, ← heq] at h2
      exact absurd h2 (by decide)
    · have heq := chi3_gp_zero χ b d a c p hbd
      rw [chi3_swap01 χ a d p, mul_neg, mul_comm (chi3 χ b c p), h1,
        chi3_swap01 χ a b p, chi3_swap01 χ c d p, neg_mul_neg, mul_comm] at heq
      rw [← heq] at h2
      exact absurd h2 (by decide)
  · exact hpos

/-- Zero-locus `{x : E | chi3 χ a b x = 0}` spanned by `a` and `b` in a rank-`3` chirotope `χ`. -/
@[expose] def lineSet {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b : E) : Set E :=
  {x : E | chi3 χ a b x = 0}

lemma mem_lineSet_iff {E : Type*} [Fintype E] [DecidableEq E]
    {χ : OrientedMatroid.Chirotope E 3} {a b x : E} :
    x ∈ lineSet χ a b ↔ chi3 χ a b x = 0 := Iff.rfl

lemma mem_lineSet_left {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b : E) : a ∈ lineSet χ a b :=
  chi3_self02 χ a b

lemma mem_lineSet_right {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b : E) : b ∈ lineSet χ a b :=
  chi3_self12 χ a b

lemma lineSet_comm {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (a b : E) :
    lineSet χ a b = lineSet χ b a := by
  ext x
  simp [lineSet, chi3_swap01 χ b a x]

private lemma vec3_injective_of_ne {E : Type*} {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → E) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma range_vec3_eq {E : Type*} (a b c : E) :
    Set.range (![a, b, c] : Fin 3 → E) = {a, b, c} := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma indep_triple_iff_chi3_ne_zero {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    χ.toMatroid.Indep {a, b, c} ↔ chi3 χ a b c ≠ 0 := by
  have hinj := vec3_injective_of_ne hab hac hbc
  rw [χ.toMatroid_indep_iff]
  refine ⟨fun ⟨g, hsub, hg⟩ ↦ ?_, fun hne ↦ ⟨![a, b, c], by rw [range_vec3_eq], hne⟩⟩
  have hginj := χ.injective_of_ne_zero hg
  have hreq : Set.range (![a, b, c] : Fin 3 → E) = Set.range g := by
    apply Set.eq_of_subset_of_ncard_le (by rwa [range_vec3_eq])
    rw [Set.ncard_range_of_injective hinj, Set.ncard_range_of_injective hginj]
  have hB : χ.toMatroid.IsBase (Set.range (![a, b, c] : Fin 3 → E)) :=
    χ.toMatroid_isBase_iff.mpr ⟨g, hreq.symm, hg⟩
  exact (χ.toMatroid_isBase_range_iff hinj).mp hB

lemma exists_chi3_ne_zero {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple)
    {a b : E} (hab : a ≠ b) :
    ∃ e : E, chi3 χ a b e ≠ 0 := by
  have hind : χ.toMatroid.Indep {a, b} :=
    @Matroid.pair_indep _ _ hsimple a b (by simp) (by simp)
  obtain ⟨g, hsub, hg⟩ := χ.toMatroid_indep_iff.mp hind
  have hginj := χ.injective_of_ne_zero hg
  have hcard_lt : ({a, b} : Finset E).card < (Finset.univ.image g).card := by
    rw [Finset.card_pair hab, Finset.card_image_of_injective _ hginj, Finset.card_fin]
    omega
  obtain ⟨e, he_img, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he_img
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not
  refine ⟨g k, (indep_triple_iff_chi3_ne_zero χ hab (Ne.symm he_not.1) (Ne.symm he_not.2)).mp ?_⟩
  refine χ.toMatroid_indep_iff.mpr ⟨g, ?_, hg⟩
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact hsub (by simp)
  · exact hsub (by simp)
  · exact ⟨k, rfl⟩

private lemma lineSet_eq_right_of_mem {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple)
    {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hc : c ∈ lineSet χ a b) :
    lineSet χ a b = lineSet χ a c := by
  have hsub : ∀ {u v : E}, a ≠ u → u ∈ lineSet χ a v → v ≠ a →
      chi3 χ a v u = 0 → lineSet χ a v ⊆ lineSet χ a u := by
    intro u v _ _ hva hv0 x hx
    obtain ⟨e, he⟩ := exists_chi3_ne_zero χ hsimple hva.symm
    have hbe : chi3 χ v e a ≠ 0 := by rwa [chi3_rot χ a v e]
    have hvc : chi3 χ v u a = 0 := by rwa [chi3_rot χ a v u]
    have hgp := chi3_gp_zero χ v u x e a hvc
    have hvx : chi3 χ v x a = 0 := by rw [chi3_rot χ a v x]; exact hx
    rw [hvx, zero_mul] at hgp
    have hux : chi3 χ u x a = 0 := (mul_eq_zero.mp hgp).resolve_left hbe
    change chi3 χ a u x = 0
    rwa [← chi3_rot χ a u x]
  have h1 : lineSet χ a b ⊆ lineSet χ a c := hsub hac hc hab.symm hc
  have hb_mem : b ∈ lineSet χ a c := h1 (mem_lineSet_right χ a b)
  have h2 : lineSet χ a c ⊆ lineSet χ a b := hsub hab hb_mem hac.symm hb_mem
  exact Subset.antisymm h1 h2

/-- Any two distinct points `c ≠ d` in `lineSet χ a b` (`a ≠ b`) span the same zero-locus
`lineSet χ c d = lineSet χ a b`. -/
lemma lineSet_eq_of_mem {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple)
    {a b c d : E} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∈ lineSet χ a b) (hd : d ∈ lineSet χ a b) :
    lineSet χ a b = lineSet χ c d := by
  by_cases hac : a = c
  · subst hac
    exact lineSet_eq_right_of_mem χ hsimple hab hcd hd
  · have h1 := lineSet_eq_right_of_mem χ hsimple hab hac hc
    rw [h1, lineSet_comm χ a c]
    have hd' : d ∈ lineSet χ c a := lineSet_comm χ a c ▸ h1 ▸ hd
    exact lineSet_eq_right_of_mem χ hsimple (Ne.symm hac) hcd hd'

private lemma closure_pair_eq_lineSet {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple)
    {a b : E} (hab : a ≠ b) :
    χ.toMatroid.closure {a, b} = lineSet χ a b := by
  have hind : χ.toMatroid.Indep {a, b} :=
    @Matroid.pair_indep _ _ hsimple a b (by simp) (by simp)
  ext x
  by_cases hxa : x = a
  · subst hxa
    exact ⟨fun _ ↦ mem_lineSet_left χ x b,
      fun _ ↦ χ.toMatroid.subset_closure {x, b} (by simp) (by simp)⟩
  · by_cases hxb : x = b
    · subst hxb
      exact ⟨fun _ ↦ mem_lineSet_right χ a x,
        fun _ ↦ χ.toMatroid.subset_closure {a, x} (by simp) (by simp)⟩
    · have hnotMem : x ∉ ({a, b} : Set E) := by simp [hxa, hxb]
      have hcl_iff : x ∉ χ.toMatroid.closure {a, b} ↔ χ.toMatroid.Indep (insert x {a, b}) :=
        hind.notMem_closure_iff_of_notMem hnotMem (by simp)
      have hins_eq : (insert x {a, b} : Set E) = {a, b, x} := by ext z; simp; tauto
      rw [← not_iff_not, hcl_iff, hins_eq,
        indep_triple_iff_chi3_ne_zero χ hab (Ne.symm hxa) (Ne.symm hxb)]
      exact Iff.rfl

/-- Hyperplane characterization for simple rank-`3` chirotopes: `H` is a hyperplane of
`χ.toMatroid` if and only if `H = lineSet χ a b` for some pair of distinct elements `a ≠ b`. -/
theorem isHyperplane_iff_exists_lineSet {E : Type*} [Fintype E] [DecidableEq E]
    (χ : OrientedMatroid.Chirotope E 3) (hsimple : χ.toMatroid.Simple) {H : Set E} :
    χ.toMatroid.IsHyperplane H ↔ ∃ a b : E, a ≠ b ∧ H = lineSet χ a b := by
  have hline_flat_ss : ∀ {a b : E}, a ≠ b →
      χ.toMatroid.IsFlat (lineSet χ a b) ∧ lineSet χ a b ⊂ χ.toMatroid.E := by
    intro a b hab
    rw [← closure_pair_eq_lineSet χ hsimple hab]
    refine ⟨χ.toMatroid.isFlat_closure _, ssubset_of_subset_of_ne (by simp) fun hEq ↦ ?_⟩
    obtain ⟨e, he⟩ := exists_chi3_ne_zero χ hsimple hab
    have he_mem : e ∈ χ.toMatroid.closure {a, b} := by rw [hEq]; simp
    rw [closure_pair_eq_lineSet χ hsimple hab] at he_mem
    exact he he_mem
  have hLine_hyp : ∀ {a b : E}, a ≠ b → χ.toMatroid.IsHyperplane (lineSet χ a b) := by
    intro a b hab
    refine ⟨hline_flat_ss hab, fun F ⟨hF, hFE⟩ hHF ↦ ?_⟩
    intro c hcF
    by_contra hcnot
    have hB : χ.toMatroid.IsBase {a, b, c} :=
      χ.toMatroid_isBase_iff.mpr ⟨![a, b, c], range_vec3_eq a b c, hcnot⟩
    have hsubF : ({a, b, c} : Set E) ⊆ F := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hHF (mem_lineSet_left χ x b)
      · exact hHF (mem_lineSet_right χ a x)
      · exact hcF
    have htop : χ.toMatroid.E ⊆ F := by
      rw [← hB.closure_eq, ← hF.closure]
      exact χ.toMatroid.closure_subset_closure hsubF
    exact hFE.not_subset htop
  constructor
  · intro hH
    have hex_pair : ∃ a b : E, a ≠ b ∧ a ∈ H ∧ b ∈ H := by
      by_contra hsub
      push Not at hsub
      have hcard := χ.rank_le_card
      obtain ⟨e₀, e₁, he01⟩ : ∃ e₀ e₁ : E, e₀ ≠ e₁ := by
        have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        exact exists_pair_ne E
      rcases H.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · have hle := hH.2 (hline_flat_ss he01) (empty_subset _)
        exact notMem_empty e₀ (hle (mem_lineSet_left χ e₀ e₁))
      · let b : E := if a = e₀ then e₁ else e₀
        have hab : a ≠ b := by
          dsimp only [b]; split_ifs with h <;> [exact h ▸ he01; exact h]
        have hH_sub : H ⊆ lineSet χ a b := fun x hx ↦ by
          have hxa : x = a := by by_contra hne; exact hsub x a hne hx ha
          exact hxa ▸ mem_lineSet_left χ a b
        have hle := hH.2 (hline_flat_ss hab) hH_sub
        exact hab (by
          by_contra hba
          exact hsub a b hba ha (hle (mem_lineSet_right χ a b)))
    obtain ⟨a, b, hab, ha, hb⟩ := hex_pair
    have hsub_cl : lineSet χ a b ⊆ H := by
      rw [← closure_pair_eq_lineSet χ hsimple hab, ← hH.isFlat.closure]
      exact χ.toMatroid.closure_subset_closure (pair_subset ha hb)
    exact ⟨a, b, hab, Subset.antisymm ((hLine_hyp hab).2 hH.1 hsub_cl) hsub_cl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact hLine_hyp hab

end Chi3AndHyperplanes

section ReorientAndInitialOrder

/-- Finite strict total order rank bijection: for any strict total order `R` on `Fin n`, counting
predecessors yields an equivalence `π : Fin n ≃ Fin n` such that `i < j ↔ R (π i) (π j)`. -/
private noncomputable def equivFinOfStrictTotalOrder {n : ℕ} (R : Fin n → Fin n → Prop)
    [DecidableRel R]
    (hirrefl : ∀ x, ¬ R x x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (htrich : ∀ {x y}, x ≠ y → R x y ∨ R y x) :
    {π : Fin n ≃ Fin n // ∀ i j : Fin n, i < j ↔ R (π i) (π j)} := by
  let rk : Fin n → Fin n := fun x ↦
    ⟨(Finset.univ.filter (fun y ↦ R y x)).card, by
      have hss : Finset.univ.filter (fun y ↦ R y x) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨x, Finset.mem_univ x, by simp [hirrefl x]⟩
      simpa using Finset.card_lt_card hss⟩
  have hrk_lt : ∀ {x y : Fin n}, R x y → rk x < rk y := fun {x y} hxy ↦ by
    change (Finset.univ.filter (fun z ↦ R z x)).card <
      (Finset.univ.filter (fun z ↦ R z y)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [hxy], by simp [hirrefl x]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact htrans hz hxy
  have hinj : Function.Injective rk := fun x y hxy ↦ by
    by_contra hne
    rcases htrich hne with h1 | h2
    · exact (hrk_lt h1).ne hxy
    · exact (hrk_lt h2).ne hxy.symm
  let e : Fin n ≃ Fin n := Equiv.ofBijective rk
    (Fintype.bijective_iff_injective_and_card rk |>.mpr ⟨hinj, rfl⟩)
  refine ⟨e.symm, fun i j ↦ ?_⟩
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  have hj : e (e.symm j) = j := e.apply_symm_apply j
  constructor
  · intro hij
    have hne : e.symm i ≠ e.symm j := fun h ↦ hij.ne (by rw [← hi, ← hj, h])
    rcases htrich hne with h1 | h2
    · exact h1
    · exfalso
      have hlt : rk (e.symm j) < rk (e.symm i) := hrk_lt h2
      change e (e.symm j) < e (e.symm i) at hlt
      rw [hi, hj] at hlt
      exact lt_asymm hij hlt
  · intro hR
    have hlt : rk (e.symm i) < rk (e.symm j) := hrk_lt hR
    change e (e.symm i) < e (e.symm j) at hlt
    rwa [hi, hj] at hlt

/-- Finite nonempty strict-total-order minimum: every nonempty `S : Finset α` under a strict total
order `R` on `S` contains an element `m ∈ S` with `∀ y ∈ S, y ≠ m → R m y`. -/
lemma exists_min_of_strictTotalOrderOn {α : Type*}
    (S : Finset α) (hS : S.Nonempty) (R : α → α → Prop)
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → R x y → R y z → R x z)
    (htrich : ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → R x y ∨ R y x) :
    ∃ m ∈ S, ∀ y ∈ S, y ≠ m → R m y := by
  classical
  obtain ⟨m, hmS, hmin⟩ :=
    Finset.exists_min_image S (fun x ↦ (S.filter (fun y ↦ R y x)).card) hS
  refine ⟨m, hmS, fun y hyS hym ↦ ?_⟩
  rcases htrich hmS hyS hym.symm with hmy | hym_lt
  · exact hmy
  · exfalso
    have hlt : (S.filter (fun z ↦ R z y)).card < (S.filter (fun z ↦ R z m)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hym_lt⟩,
          by simp [Finset.mem_filter, hirrefl y hyS]⟩
      · intro z hz
        obtain ⟨hzS, hzy⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzS, htrans hzS hyS hmS hzy hym_lt⟩
    exact not_le_of_gt hlt (hmin y hyS)

/-- Reorients and sorts any simple rank-`3` chirotope `χ₀` on `Fin (n + 1)` (`2 ≤ n`) into a
chirotope `χ` along a bijection `eL : Fin (n + 1) ≃ Fin (n + 1)` fixing `Fin.last n` such that
zero-loci push forward along `eL`, `slopeLt` is a strict weak order modulo parallelism, and the
standard order `<` on `Fin n` matches the asymptotic wire order at $x = -\infty$. -/
theorem normalizedSortedChirotope
    {n : ℕ} (hn : 2 ≤ n)
    (χ₀ : OrientedMatroid.Chirotope (Fin (n + 1)) 3)
    (hsimple₀ : χ₀.toMatroid.Simple) :
    ∃ (χ : OrientedMatroid.Chirotope (Fin (n + 1)) 3)
      (eL : Fin (n + 1) ≃ Fin (n + 1))
      (bRef : Fin n),
      let g : Fin (n + 1) := Fin.last n
      (∀ a b x : Fin (n + 1), chi3 χ (eL a) (eL b) (eL x) = 0 ↔ chi3 χ₀ a b x = 0) ∧
      χ.toMatroid.Simple ∧
      chi3 χ bRef.castSucc (⟨0, by omega⟩ : Fin n).castSucc g ≠ 0 ∧
      (∀ u v w : Fin n, chi3 χ u.castSucc v.castSucc g = 0 →
        chi3 χ v.castSucc w.castSucc g = 0 → chi3 χ u.castSucc w.castSucc g = 0) ∧
      (∀ u u' v : Fin n, chi3 χ u.castSucc u'.castSucc g = 0 →
        chi3 χ u.castSucc v.castSucc g = 1 → chi3 χ u'.castSucc v.castSucc g = 1) ∧
      (∀ u v w : Fin n, chi3 χ u.castSucc v.castSucc g = 1 →
        chi3 χ v.castSucc w.castSucc g = 1 → chi3 χ u.castSucc w.castSucc g = 1) ∧
      (∀ i j : Fin n, i < j ↔
        chi3 χ j.castSucc i.castSucc g = 1 ∨
          (chi3 χ i.castSucc j.castSucc g = 0 ∧
            ∀ d : Fin n, chi3 χ i.castSucc d.castSucc g ≠ 0 →
              chi3 χ i.castSucc j.castSucc d.castSucc *
                chi3 χ i.castSucc d.castSucc g = 1)) := by
  classical
  let g : Fin (n + 1) := Fin.last n
  let i0 : Fin n := ⟨0, by omega⟩
  let f₀ : Fin (n + 1) := i0.castSucc
  have hf₀g : f₀ ≠ g := (Fin.castSucc_lt_last i0).ne
  obtain ⟨b_el, hb_el⟩ := exists_chi3_ne_zero χ₀ hsimple₀ hf₀g
  have hb_ne_g : b_el ≠ g := fun h ↦ hb_el (h ▸ chi3_self12 χ₀ f₀ g)
  let b₀ : Fin n := ⟨b_el.val, by
    have hlt := b_el.isLt
    have hval : b_el.val ≠ n := fun h ↦ hb_ne_g (Fin.ext h)
    omega⟩
  have hb₀_eq : b₀.castSucc = b_el := Fin.ext rfl
  have hb₀ : chi3 χ₀ f₀ b₀.castSucc g ≠ 0 := by
    rw [hb₀_eq, chi3_swap12 χ₀ f₀ g b_el]
    exact mt SignType.neg_eq_zero_iff.mp hb_el
  let S₁ : Set (Fin (n + 1)) := {x | x ≠ g ∧ chi3 χ₀ f₀ x g = -1}
  let χ' := χ₀.reorient S₁
  have hχ'_mat : χ'.toMatroid = χ₀.toMatroid := χ₀.reorient_toMatroid S₁
  have hreorient_zero : ∀ (ψ : OrientedMatroid.Chirotope (Fin (n + 1)) 3)
      (S : Set (Fin (n + 1))) [DecidablePred (· ∈ S)] (a b c : Fin (n + 1)),
      chi3 (ψ.reorient S) a b c = 0 ↔ chi3 ψ a b c = 0 := by
    intro ψ S _ a b c
    change (ψ.reorient S) ![a, b, c] = 0 ↔ ψ ![a, b, c] = 0
    rw [OrientedMatroid.Chirotope.reorient_apply, mul_eq_zero]
    have hprod : (∏ i : Fin 3, if (![a, b, c] : Fin 3 → Fin (n + 1)) i ∈ S then
        (-1 : SignType) else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by split_ifs <;> decide
    exact or_iff_right hprod
  have hf₀_not_S₁ : f₀ ∉ S₁ := fun h ↦ by
    have := h.2; rw [chi3_self01] at this; exact absurd this (by decide)
  have hg_not_S₁ : g ∉ S₁ := fun h ↦ h.1 rfl
  have hχ'_f₀ : ∀ u : Fin n, chi3 χ₀ f₀ u.castSucc g ≠ 0 → chi3 χ' f₀ u.castSucc g = 1 := by
    intro u hne
    change (χ₀.reorient S₁) ![f₀, u.castSucc, g] = 1
    rw [OrientedMatroid.Chirotope.reorient_apply, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hf₀_not_S₁, hg_not_S₁, ↓reduceIte, one_mul, mul_one]
    rcases SignType.trichotomy (chi3 χ₀ f₀ u.castSucc g) with hneg | hz | hpos
    · have huS : u.castSucc ∈ S₁ := ⟨(Fin.castSucc_lt_last u).ne, hneg⟩
      simp only [huS, ↓reduceIte]
      change (-1 : SignType) * chi3 χ₀ f₀ u.castSucc g = 1
      rw [hneg]; decide
    · exact absurd hz hne
    · have huS : u.castSucc ∉ S₁ := fun h ↦ by
        have h2 := h.2; rw [hpos] at h2; exact absurd h2 (by decide)
      simp only [huS, ↓reduceIte, one_mul]; exact hpos
  have hχ'_b₀ : chi3 χ' f₀ b₀.castSucc g = 1 := hχ'_f₀ b₀ hb₀
  let S₂ : Set (Fin (n + 1)) :=
    {x | x ≠ g ∧ chi3 χ' f₀ x g = 0 ∧ chi3 χ' x b₀.castSucc g = -1}
  let χ₁ := χ'.reorient S₂
  have hχ₁_mat : χ₁.toMatroid = χ₀.toMatroid :=
    (χ'.reorient_toMatroid S₂).trans hχ'_mat
  have hsimple₁ : χ₁.toMatroid.Simple := hχ₁_mat ▸ hsimple₀
  have hg_not_S₂ : g ∉ S₂ := fun h ↦ h.1 rfl
  have hb₀_not_S₂ : b₀.castSucc ∉ S₂ := fun h ↦ by
    have h21 := h.2.1; rw [hχ'_b₀] at h21; exact absurd h21 (by decide)
  have hf₀_not_S₂ : f₀ ∉ S₂ := fun h ↦ by
    have h22 := h.2.2; rw [hχ'_b₀] at h22; exact absurd h22 (by decide)
  have hnorm1 : ∀ u : Fin n, chi3 χ₁ f₀ u.castSucc g ≠ 0 → chi3 χ₁ f₀ u.castSucc g = 1 := by
    intro u hne
    have hne' : chi3 χ' f₀ u.castSucc g ≠ 0 :=
      mt (hreorient_zero χ' S₂ f₀ u.castSucc g).mpr hne
    have hu_not : u.castSucc ∉ S₂ := fun h ↦ hne' h.2.1
    change (χ'.reorient S₂) ![f₀, u.castSucc, g] = 1
    rw [OrientedMatroid.Chirotope.reorient_apply, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hf₀_not_S₂, hu_not, hg_not_S₂, ↓reduceIte, one_mul]
    exact hχ'_f₀ u (mt (hreorient_zero χ₀ S₁ f₀ u.castSucc g).mpr hne')
  have hnorm2 :
      ∀ u : Fin n, chi3 χ₁ f₀ u.castSucc g = 0 → chi3 χ₁ u.castSucc b₀.castSucc g = 1 := by
    intro u hz₁
    have hz' : chi3 χ' f₀ u.castSucc g = 0 :=
      (hreorient_zero χ' S₂ f₀ u.castSucc g).mp hz₁
    have hub_ne : chi3 χ' u.castSucc b₀.castSucc g ≠ 0 := by
      intro hub0
      have hsimple' : χ'.toMatroid.Simple := hχ'_mat ▸ hsimple₀
      have hl_eq : lineSet χ' f₀ g = lineSet χ' u.castSucc g :=
        lineSet_eq_of_mem χ' hsimple' hf₀g (Fin.castSucc_lt_last u).ne
          (by rw [mem_lineSet_iff, chi3_swap12 χ' f₀ u.castSucc g, hz', neg_zero])
          (mem_lineSet_right χ' f₀ g)
      have hb_in : b₀.castSucc ∈ lineSet χ' f₀ g := by
        rw [hl_eq, mem_lineSet_iff, chi3_swap12 χ' u.castSucc b₀.castSucc g, hub0, neg_zero]
      rw [mem_lineSet_iff, chi3_swap12 χ' f₀ b₀.castSucc g, hχ'_b₀] at hb_in
      exact absurd hb_in (by decide)
    change (χ'.reorient S₂) ![u.castSucc, b₀.castSucc, g] = 1
    rw [OrientedMatroid.Chirotope.reorient_apply, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hb₀_not_S₂, hg_not_S₂, ↓reduceIte, mul_one]
    rcases SignType.trichotomy (chi3 χ' u.castSucc b₀.castSucc g) with hneg | hz | hpos
    · have huS : u.castSucc ∈ S₂ := ⟨(Fin.castSucc_lt_last u).ne, hz', hneg⟩
      simp only [huS, ↓reduceIte]
      change (-1 : SignType) * chi3 χ' u.castSucc b₀.castSucc g = 1
      rw [hneg]; decide
    · exact absurd hz hub_ne
    · have huS : u.castSucc ∉ S₂ := fun h ↦ by
        have h22 := h.2.2; rw [hpos] at h22; exact absurd h22 (by decide)
      simp only [huS, ↓reduceIte, one_mul]; exact hpos
  have hpar_trans₁ : ∀ u v w : Fin n, chi3 χ₁ u.castSucc v.castSucc g = 0 →
      chi3 χ₁ v.castSucc w.castSucc g = 0 → chi3 χ₁ u.castSucc w.castSucc g = 0 := by
    intro u v w huv hvw
    have hl : lineSet χ₁ v.castSucc g = lineSet χ₁ u.castSucc g :=
      lineSet_eq_of_mem χ₁ hsimple₁ (Fin.castSucc_lt_last v).ne (Fin.castSucc_lt_last u).ne
        (by rw [mem_lineSet_iff, chi3_swap12 χ₁ v.castSucc u.castSucc g,
          chi3_swap01 χ₁ u.castSucc v.castSucc g, huv, neg_zero, neg_zero])
        (mem_lineSet_right χ₁ v.castSucc g)
    have hw_in : w.castSucc ∈ lineSet χ₁ u.castSucc g := by
      rw [← hl, mem_lineSet_iff, chi3_swap12 χ₁ v.castSucc w.castSucc g, hvw, neg_zero]
    rw [mem_lineSet_iff, chi3_swap12 χ₁ u.castSucc w.castSucc g] at hw_in
    exact SignType.neg_eq_zero_iff.mp hw_in
  have hsl_congr₁ : ∀ u u' v : Fin n, chi3 χ₁ u.castSucc u'.castSucc g = 0 →
      chi3 χ₁ u.castSucc v.castSucc g = 1 → chi3 χ₁ u'.castSucc v.castSucc g = 1 := by
    intro u u' v huu' huv
    by_cases h0u : chi3 χ₁ f₀ u.castSucc g = 0
    · have h0u' : chi3 χ₁ f₀ u'.castSucc g = 0 := hpar_trans₁ i0 u u' h0u huu'
      have hgp := chi3_gp_zero χ₁ u.castSucc u'.castSucc v.castSucc b₀.castSucc g huu'
      rw [hnorm2 u h0u, hnorm2 u' h0u', one_mul, mul_one] at hgp
      exact hgp.trans huv
    · have h0u' : chi3 χ₁ f₀ u'.castSucc g ≠ 0 := fun h0 ↦
        h0u (hpar_trans₁ i0 u' u h0 (by rw [chi3_swap01, huu', neg_zero]))
      have hfu : chi3 χ₁ u.castSucc f₀ g = -1 := by rw [chi3_swap01, hnorm1 u h0u]
      have hfu' : chi3 χ₁ u'.castSucc f₀ g = -1 := by rw [chi3_swap01, hnorm1 u' h0u']
      have hgp := chi3_gp_zero χ₁ u.castSucc u'.castSucc v.castSucc f₀ g huu'
      rw [hfu, hfu', huv] at hgp
      generalize chi3 χ₁ u'.castSucc v.castSucc g = s at hgp ⊢
      decide +revert
  have hsl_trans₁ : ∀ u v w : Fin n, chi3 χ₁ u.castSucc v.castSucc g = 1 →
      chi3 χ₁ v.castSucc w.castSucc g = 1 → chi3 χ₁ u.castSucc w.castSucc g = 1 := by
    intro u v w huv hvw
    have hv0 : chi3 χ₁ f₀ v.castSucc g ≠ 0 := fun hz ↦ by
      by_cases hu0 : chi3 χ₁ f₀ u.castSucc g = 0
      · have huv0 : chi3 χ₁ u.castSucc v.castSucc g = 0 :=
          hpar_trans₁ u i0 v (by rw [chi3_swap01, hu0, neg_zero]) hz
        rw [huv0] at huv; exact absurd huv (by decide)
      · have hvu : chi3 χ₁ v.castSucc u.castSucc g = 1 :=
          hsl_congr₁ i0 v u hz (hnorm1 u hu0)
        rw [chi3_swap01, huv] at hvu; exact absurd hvu (by decide)
    have hw0 : chi3 χ₁ f₀ w.castSucc g ≠ 0 := fun hz ↦ by
      have hwv : chi3 χ₁ w.castSucc v.castSucc g = 1 :=
        hsl_congr₁ i0 w v hz (hnorm1 v hv0)
      rw [chi3_swap01, hvw] at hwv; exact absurd hwv (by decide)
    by_cases hu0 : chi3 χ₁ f₀ u.castSucc g = 0
    · exact hsl_congr₁ i0 u w hu0 (hnorm1 w hw0)
    · have hgp := chi3_gp_pos_left χ₁ f₀ u.castSucc v.castSucc w.castSucc g
        (by rw [hnorm1 w hw0, huv]; decide)
        (by rw [hvw, hnorm1 u hu0]; decide)
      rwa [hnorm1 v hv0, one_mul] at hgp
  have hsl_congr_right₁ : ∀ u v v' : Fin n, chi3 χ₁ v.castSucc v'.castSucc g = 0 →
      chi3 χ₁ u.castSucc v.castSucc g = 1 → chi3 χ₁ u.castSucc v'.castSucc g = 1 := by
    intro u v v' hvv' huv
    have hvu : chi3 χ₁ v.castSucc u.castSucc g = -1 := by rw [chi3_swap01, huv]
    rcases SignType.trichotomy (chi3 χ₁ u.castSucc v'.castSucc g) with hneg | hz | hpos
    · exfalso
      have hv'u : chi3 χ₁ v'.castSucc u.castSucc g = 1 := by rw [chi3_swap01, hneg]; decide
      have hv'v : chi3 χ₁ v'.castSucc v.castSucc g = 0 := by rw [chi3_swap01, hvv', neg_zero]
      have hvu1 := hsl_congr₁ v' v u hv'v hv'u
      rw [hvu] at hvu1; exact absurd hvu1 (by decide)
    · exfalso
      have huv0 : chi3 χ₁ u.castSucc v.castSucc g = 0 :=
        hpar_trans₁ u v' v hz (by rw [chi3_swap01, hvv', neg_zero])
      rw [huv] at huv0; exact absurd huv0 (by decide)
    · exact hpos
  have hpar_sign_eq₁ : ∀ u v d : Fin n, chi3 χ₁ u.castSucc v.castSucc g = 0 →
      chi3 χ₁ u.castSucc d.castSucc g = chi3 χ₁ v.castSucc d.castSucc g := by
    intro u v d huv
    rcases SignType.trichotomy (chi3 χ₁ u.castSucc d.castSucc g) with hneg | hz | hpos
    · have hdu : chi3 χ₁ d.castSucc u.castSucc g = 1 := by rw [chi3_swap01, hneg]; decide
      have hdv := hsl_congr_right₁ d u v huv hdu
      rw [hneg]; rw [chi3_swap01] at hdv
      generalize chi3 χ₁ v.castSucc d.castSucc g = s at hdv ⊢
      decide +revert
    · have hvd0 : chi3 χ₁ v.castSucc d.castSucc g = 0 :=
        hpar_trans₁ v u d (by rw [chi3_swap01, huv, neg_zero]) hz
      rw [hz, hvd0]
    · rw [hpos, hsl_congr₁ u v d huv hpos]
  have hneg_indep₁ : ∀ u v x y : Fin n,
      chi3 χ₁ u.castSucc v.castSucc g = 0 →
      chi3 χ₁ u.castSucc x.castSucc g ≠ 0 →
      chi3 χ₁ u.castSucc y.castSucc g ≠ 0 →
      chi3 χ₁ u.castSucc v.castSucc x.castSucc * chi3 χ₁ u.castSucc x.castSucc g =
        chi3 χ₁ u.castSucc v.castSucc y.castSucc * chi3 χ₁ u.castSucc y.castSucc g := by
    intro u v x y huv hux huy
    have hvgu : chi3 χ₁ v.castSucc g u.castSucc = 0 := by
      rw [chi3_rot χ₁ u.castSucc v.castSucc g]; exact huv
    have hgp := chi3_gp_zero χ₁ v.castSucc g x.castSucc y.castSucc u.castSucc hvgu
    have h1 : chi3 χ₁ v.castSucc y.castSucc u.castSucc =
        chi3 χ₁ u.castSucc v.castSucc y.castSucc :=
      chi3_rot χ₁ u.castSucc v.castSucc y.castSucc
    have h2 : chi3 χ₁ v.castSucc x.castSucc u.castSucc =
        chi3 χ₁ u.castSucc v.castSucc x.castSucc :=
      chi3_rot χ₁ u.castSucc v.castSucc x.castSucc
    have h3 : chi3 χ₁ g x.castSucc u.castSucc = -chi3 χ₁ u.castSucc x.castSucc g := by
      rw [chi3_rot2 χ₁ x.castSucc u.castSucc g, chi3_swap01 χ₁ u.castSucc x.castSucc g]
    have h4 : chi3 χ₁ g y.castSucc u.castSucc = -chi3 χ₁ u.castSucc y.castSucc g := by
      rw [chi3_rot2 χ₁ y.castSucc u.castSucc g, chi3_swap01 χ₁ u.castSucc y.castSucc g]
    rw [h1, h2, h3, h4, mul_neg, mul_neg] at hgp
    generalize chi3 χ₁ u.castSucc v.castSucc x.castSucc = a at hgp ⊢
    generalize chi3 χ₁ u.castSucc x.castSucc g = sx at hgp hux ⊢
    generalize chi3 χ₁ u.castSucc v.castSucc y.castSucc = b at hgp ⊢
    generalize chi3 χ₁ u.castSucc y.castSucc g = sy at hgp huy ⊢
    decide +revert
  have hex_witness₁ : ∀ u : Fin n, ∃ d : Fin n, chi3 χ₁ u.castSucc d.castSucc g ≠ 0 := by
    intro u
    by_cases h0 : chi3 χ₁ f₀ u.castSucc g = 0
    · refine ⟨b₀, ?_⟩; rw [hnorm2 u h0]; decide
    · refine ⟨i0, ?_⟩; rw [chi3_swap01]; exact mt SignType.neg_eq_zero_iff.mp h0
  let R₁ : Fin n → Fin n → Prop := fun u v ↦
    chi3 χ₁ v.castSucc u.castSucc g = 1 ∨
      (chi3 χ₁ u.castSucc v.castSucc g = 0 ∧
        ∀ d : Fin n, chi3 χ₁ u.castSucc d.castSucc g ≠ 0 →
          chi3 χ₁ u.castSucc v.castSucc d.castSucc * chi3 χ₁ u.castSucc d.castSucc g = 1)
  have hR₁_irrefl : ∀ u, ¬ R₁ u u := by
    rintro u (h1 | ⟨-, hall⟩)
    · rw [chi3_self01] at h1; exact absurd h1 (by decide)
    · obtain ⟨d, hd⟩ := hex_witness₁ u
      have h := hall d hd
      rw [chi3_self01, zero_mul] at h; exact absurd h (by decide)
  have hR₁_trich : ∀ {u v : Fin n}, u ≠ v → R₁ u v ∨ R₁ v u := by
    intro u v huv
    rcases SignType.trichotomy (chi3 χ₁ u.castSucc v.castSucc g) with hneg | hz | hpos
    · left; left; rw [chi3_swap01, hneg]; decide
    · obtain ⟨d₀, hd₀⟩ := hex_witness₁ u
      have huvd_ne : chi3 χ₁ u.castSucc v.castSucc d₀.castSucc ≠ 0 := fun h0 ↦ by
        have hl : lineSet χ₁ u.castSucc v.castSucc = lineSet χ₁ u.castSucc g :=
          lineSet_eq_of_mem χ₁ hsimple₁ (Fin.castSucc_inj.not.mpr huv)
            (Fin.castSucc_lt_last u).ne (mem_lineSet_left χ₁ u.castSucc v.castSucc) hz
        exact hd₀ (by
          have hd_in : d₀.castSucc ∈ lineSet χ₁ u.castSucc g := hl ▸ h0
          rw [mem_lineSet_iff, chi3_swap12 χ₁ u.castSucc d₀.castSucc g] at hd_in
          exact SignType.neg_eq_zero_iff.mp hd_in)
      rcases SignType.trichotomy
          (chi3 χ₁ u.castSucc v.castSucc d₀.castSucc * chi3 χ₁ u.castSucc d₀.castSucc g) with
        hn | h0 | hp
      · right; right
        have hvu0 : chi3 χ₁ v.castSucc u.castSucc g = 0 := by rw [chi3_swap01, hz, neg_zero]
        have hvd₀ : chi3 χ₁ v.castSucc d₀.castSucc g = chi3 χ₁ u.castSucc d₀.castSucc g :=
          (hpar_sign_eq₁ u v d₀ hz).symm
        refine ⟨hvu0, fun d hd ↦ ?_⟩
        have hval0 : chi3 χ₁ v.castSucc u.castSucc d₀.castSucc *
            chi3 χ₁ v.castSucc d₀.castSucc g = 1 := by
          rw [chi3_swap01 χ₁ u.castSucc v.castSucc d₀.castSucc, hvd₀, neg_mul, hn]; decide
        rw [hneg_indep₁ v u d d₀ hvu0 hd (hvd₀ ▸ hd₀), hval0]
      · exact absurd h0 (mul_ne_zero huvd_ne hd₀)
      · left; right
        exact ⟨hz, fun d hd ↦ (hneg_indep₁ u v d d₀ hz hd hd₀).trans hp⟩
    · right; left; exact hpos
  have hR₁_trans : ∀ {u v w : Fin n}, R₁ u v → R₁ v w → R₁ u w := by
    rintro u v w (hvu | ⟨huv0, huv_neg⟩) (hwv | ⟨hvw0, hvw_neg⟩)
    · left; exact hsl_trans₁ w v u hwv hvu
    · left; exact hsl_congr₁ v w u hvw0 hvu
    · left; exact hsl_congr_right₁ w v u (by rw [chi3_swap01, huv0, neg_zero]) hwv
    · right
      refine ⟨hpar_trans₁ u v w huv0 hvw0, fun d hd ↦ ?_⟩
      have hvd_eq : chi3 χ₁ v.castSucc d.castSucc g = chi3 χ₁ u.castSucc d.castSucc g :=
        (hpar_sign_eq₁ u v d huv0).symm
      have hwd_eq : chi3 χ₁ w.castSucc d.castSucc g = chi3 χ₁ u.castSucc d.castSucc g :=
        (hpar_sign_eq₁ u w d (hpar_trans₁ u v w huv0 hvw0)).symm
      have h1 := huv_neg d hd
      have h2 := hvw_neg d (hvd_eq ▸ hd)
      rw [hvd_eq] at h2
      set s := chi3 χ₁ u.castSucc d.castSucc g
      have hgw : chi3 χ₁ g w.castSucc d.castSucc = s := by
        rw [chi3_rot2 χ₁ w.castSucc d.castSucc g]; exact hwd_eq
      have hgu : chi3 χ₁ g u.castSucc d.castSucc = s :=
        chi3_rot2 χ₁ u.castSucc d.castSucc g
      have hgv : chi3 χ₁ g v.castSucc d.castSucc = s := by
        rw [chi3_rot2 χ₁ v.castSucc d.castSucc g]; exact hvd_eq
      have hgp := chi3_gp_pos_left χ₁ g u.castSucc v.castSucc w.castSucc d.castSucc
        (by rw [hgw, mul_comm, h1])
        (by rw [hgu, h2]; decide)
      rw [hgv, mul_comm] at hgp
      exact hgp
  obtain ⟨π₀, hπ₀⟩ := equivFinOfStrictTotalOrder R₁ hR₁_irrefl hR₁_trans hR₁_trich
  let eL : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.lastCases g (fun u ↦ (π₀.symm u).castSucc)
      invFun := Fin.lastCases g (fun i ↦ (π₀ i).castSucc)
      left_inv := fun x ↦ by
        cases x using Fin.lastCases with
        | last => simp [g]
        | cast u => simp
      right_inv := fun y ↦ by
        cases y using Fin.lastCases with
        | last => simp [g]
        | cast i => simp }
  have heL_symm_cast : ∀ i : Fin n, eL.symm i.castSucc = (π₀ i).castSucc := fun i ↦ by
    change Fin.lastCases g (fun j ↦ (π₀ j).castSucc) i.castSucc = (π₀ i).castSucc
    exact Fin.lastCases_castSucc i
  have heL_symm_last : eL.symm g = g := by
    change Fin.lastCases g (fun j ↦ (π₀ j).castSucc) (Fin.last n) = g
    exact Fin.lastCases_last
  let χ := χ₁.mapEquiv eL
  have hchi3_map : ∀ i j : Fin n,
      chi3 χ i.castSucc j.castSucc g = chi3 χ₁ (π₀ i).castSucc (π₀ j).castSucc g := fun i j ↦ by
    change χ₁ (eL.symm ∘ ![i.castSucc, j.castSucc, g]) = _
    congr 1; ext k; fin_cases k <;> simp [heL_symm_cast, heL_symm_last]
  have hchi3_map3 : ∀ i j d : Fin n,
      chi3 χ i.castSucc j.castSucc d.castSucc =
        chi3 χ₁ (π₀ i).castSucc (π₀ j).castSucc (π₀ d).castSucc := fun i j d ↦ by
    change χ₁ (eL.symm ∘ ![i.castSucc, j.castSucc, d.castSucc]) = _
    congr 1; ext k; fin_cases k <;> simp [heL_symm_cast]
  have hzero_iff : ∀ a b x : Fin (n + 1), chi3 χ (eL a) (eL b) (eL x) = 0 ↔ chi3 χ₀ a b x = 0 := by
    intro a b x
    have hcomp : eL.symm ∘ ![eL a, eL b, eL x] = ![a, b, x] := by
      ext k; fin_cases k <;> simp
    have hmap : chi3 χ (eL a) (eL b) (eL x) = chi3 χ₁ a b x := by
      change χ₁ (eL.symm ∘ ![eL a, eL b, eL x]) = χ₁ ![a, b, x]
      rw [hcomp]
    rw [hmap, hreorient_zero χ' S₂ a b x, hreorient_zero χ₀ S₁ a b x]
  have hsimple_χ : χ.toMatroid.Simple := by
    obtain ⟨φ⟩ := χ₁.mapEquiv_toMatroid_isIso eL
    refine ⟨fun I hIE hIcard ↦ ?_⟩
    have hpre : φ.image I ⊆ χ₁.toMatroid.E := φ.image_subset_ground I
    have hcard : (φ.image I).encard ≤ 2 := by rwa [φ.encard_image hIE]
    exact (φ.indep_image_iff hIE).mp (hsimple₁.indep_of_encard_le_two hpre hcard)
  obtain ⟨d_w, hd_w⟩ := hex_witness₁ (π₀ ⟨0, by omega⟩)
  let bRef : Fin n := π₀.symm d_w
  have hbRef : chi3 χ bRef.castSucc (⟨0, by omega⟩ : Fin n).castSucc g ≠ 0 := by
    rw [hchi3_map, Equiv.apply_symm_apply, chi3_swap01]
    exact mt SignType.neg_eq_zero_iff.mp hd_w
  refine ⟨χ, eL, bRef, hzero_iff, hsimple_χ, hbRef, ?_, ?_, ?_, ?_⟩
  · intro u v w huv hvw
    rw [hchi3_map] at huv hvw ⊢
    exact hpar_trans₁ (π₀ u) (π₀ v) (π₀ w) huv hvw
  · intro u u' v huu' huv
    rw [hchi3_map] at huu' huv ⊢
    exact hsl_congr₁ (π₀ u) (π₀ u') (π₀ v) huu' huv
  · intro u v w huv hvw
    rw [hchi3_map] at huv hvw ⊢
    exact hsl_trans₁ (π₀ u) (π₀ v) (π₀ w) huv hvw
  · intro i j
    rw [hπ₀ i j]
    dsimp only [R₁]
    rw [hchi3_map j i, hchi3_map i j]
    refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun hall d hd ↦ ?_, fun hall d₁ hd₁ ↦ ?_⟩)
    · rw [hchi3_map3 i j d, hchi3_map i d]
      rw [hchi3_map i d] at hd
      exact hall (π₀ d) hd
    · have h := hall (π₀.symm d₁) (by rwa [hchi3_map, Equiv.apply_symm_apply])
      rwa [hchi3_map3, hchi3_map, Equiv.apply_symm_apply] at h

/-- Every rank-`3` chirotope on `Fin 3` has a simple underlying matroid. -/
lemma simple_of_fin3_chirotope (χ : OrientedMatroid.Chirotope (Fin 3) 3) :
    χ.toMatroid.Simple := by
  obtain ⟨f, hf⟩ := χ.not_all_zero
  have hsurj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp (χ.injective_of_ne_zero hf)
  have hB : χ.toMatroid.IsBase Set.univ :=
    χ.toMatroid_isBase_iff.mpr ⟨f, Set.eq_univ_of_forall hsurj, hf⟩
  exact ⟨fun I _ _ ↦ hB.indep.subset (Set.subset_univ I)⟩

/-- Concrete `Fin 3` non-vacuity witness for `LineArrangement.normalizedSortedChirotope`. -/
theorem exists_normalizedSortedChirotope_id3 :
    let χ₀ : OrientedMatroid.Chirotope (Fin 3) 3 :=
      OrientedMatroid.vectorChirotope (1 : Matrix (Fin 3) (Fin 3) ℚ) (by simp)
    ∃ (χ : OrientedMatroid.Chirotope (Fin 3) 3) (eL : Fin 3 ≃ Fin 3),
      χ.toMatroid.Simple ∧
        ∀ a b x : Fin 3, chi3 χ (eL a) (eL b) (eL x) = 0 ↔ chi3 χ₀ a b x = 0 := by
  intro χ₀
  obtain ⟨χ, eL, _, hzero, hsimple, -⟩ :=
    normalizedSortedChirotope (le_rfl : 2 ≤ 2) χ₀ (simple_of_fin3_chirotope χ₀)
  exact ⟨χ, eL, hsimple, hzero⟩

end ReorientAndInitialOrder

end LineArrangement

end
