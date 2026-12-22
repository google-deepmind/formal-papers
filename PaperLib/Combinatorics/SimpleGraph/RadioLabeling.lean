module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# Multi-Label Radio Labelings of Simple Graphs

Theory of `(m, k)`-radio labelings and `(m, k)`-radio numbers on simple graphs, together with
the single-label (`m = 1`) specialization and open conjectures:
1. **Integer and finite-set separation (`namespace Nat`)**: `Nat.IsIntSeparated`,
   `Nat.IsFinsetSeparated`, `Nat.IsFinsetPairSeparated`, symmetry, monotonicity, translation
   invariance, disjointness, union closure, and `(X.card - 1) * s ≤ X.max' hX - X.min' hX`.
2. **Multi-label radio labelings and numbers (`namespace SimpleGraph`)**:
   `SimpleGraph.IsMultiRadioLabeling`, `SimpleGraph.IsRadioLabeling`, `SimpleGraph.radioSpan`,
   `SimpleGraph.multiRadioNumber`, `SimpleGraph.radioNumber`, existence, normalized attainment,
   injective-homomorphism functoriality, subgraph/isomorphism invariance, parameter monotonicity,
   empty/zero evaluations, single-vertex lower bound, and edgeless graph evaluation.
3. **Open conjectures (`namespace SimpleGraph`)**: `SimpleGraph.PathRadioConjecture`
   (Kchikech--Khennoufa--Togni, 2007), `SimpleGraph.MultiLabelPathRadioConjecture` (Togni, 2026),
   `SimpleGraph.MultiLabelCycleRadioConjecture` (Togni, 2026), and specialization to `m = 1`.
4. **Concrete examples**: explicit labelings, non-examples, and exact evaluations on
   `⊤ : SimpleGraph (Fin 2)` and `cycleGraph 4`.

## References

* Olivier Togni, *On Multi-label radio Labelings of Graphs*, arXiv:2610.25863 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### 1. Integer and Finite-Set Separation -/

/-- Two natural numbers `p` and `q` are *`s`-separated* if `s ≤ |p - q|`. -/
def IsIntSeparated (s p q : ℕ) : Prop := s ≤ Int.natAbs ((p : ℤ) - q)

theorem isIntSeparated_def (s p q : ℕ) :
    IsIntSeparated s p q = (s ≤ Int.natAbs ((p : ℤ) - q)) := by rfl

@[simp, grind =] theorem isIntSeparated_iff {s p q : ℕ} :
    IsIntSeparated s p q ↔ s ≤ Int.natAbs ((p : ℤ) - q) := Iff.rfl

/-- Symmetry of `Nat.IsIntSeparated`. -/
theorem isIntSeparated_comm (s p q : ℕ) : IsIntSeparated s p q ↔ IsIntSeparated s q p := by
  simp only [isIntSeparated_iff]; rw [← Int.natAbs_neg ((p : ℤ) - q), neg_sub]

theorem IsIntSeparated.symm {s p q : ℕ} (h : IsIntSeparated s p q) : IsIntSeparated s q p :=
  (isIntSeparated_comm s p q).mp h

/-- Downward monotonicity of `Nat.IsIntSeparated` in `s`. -/
theorem IsIntSeparated.mono {s₁ s₂ p q : ℕ} (hs : s₁ ≤ s₂) (h : IsIntSeparated s₂ p q) :
    IsIntSeparated s₁ p q := hs.trans h

theorem isIntSeparated_self_iff {s p : ℕ} : IsIntSeparated s p p ↔ s = 0 := by
  simp [isIntSeparated_iff]

/-- Uniform right translation preserves `Nat.IsIntSeparated`. -/
theorem isIntSeparated_add_right (s p q c : ℕ) :
    IsIntSeparated s (p + c) (q + c) ↔ IsIntSeparated s p q := by
  simp only [isIntSeparated_iff, Nat.cast_add]
  have h : ((p : ℤ) + c) - ((q : ℤ) + c) = (p : ℤ) - q := by ring
  rw [h]

/-- Two `s`-separated numbers with `1 ≤ s` are distinct. -/
theorem IsIntSeparated.ne_of_one_le {s p q : ℕ} (hs : 1 ≤ s) (h : IsIntSeparated s p q) :
    p ≠ q := by rintro rfl; have := isIntSeparated_self_iff.mp h; omega

/-- If `p ≤ q` and `IsIntSeparated s p q`, then `p + s ≤ q`. -/
theorem IsIntSeparated.add_le_of_le {s p q : ℕ} (h : IsIntSeparated s p q) (hpq : p ≤ q) :
    p + s ≤ q := by rw [isIntSeparated_iff] at h; omega

/-- A finite set `X : Finset ℕ` is *`s`-separated* if distinct elements are `s`-separated. -/
def IsFinsetSeparated (s : ℕ) (X : Finset ℕ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → IsIntSeparated s a b

theorem isFinsetSeparated_def (s : ℕ) (X : Finset ℕ) :
    IsFinsetSeparated s X = (∀ a ∈ X, ∀ b ∈ X, a ≠ b → IsIntSeparated s a b) := by rfl

theorem isFinsetSeparated_iff {s : ℕ} {X : Finset ℕ} :
    IsFinsetSeparated s X ↔ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → IsIntSeparated s a b := Iff.rfl

/-- Downward monotonicity of `Nat.IsFinsetSeparated` in `s`. -/
theorem IsFinsetSeparated.mono {s₁ s₂ : ℕ} {X : Finset ℕ} (hs : s₁ ≤ s₂)
    (h : IsFinsetSeparated s₂ X) : IsFinsetSeparated s₁ X :=
  fun _ ha _ hb hab ↦ (h _ ha _ hb hab).mono hs

/-- Subset heredity for `Nat.IsFinsetSeparated`. -/
theorem IsFinsetSeparated.subset {s : ℕ} {X Y : Finset ℕ} (hXY : X ⊆ Y)
    (hY : IsFinsetSeparated s Y) : IsFinsetSeparated s X :=
  fun _ ha _ hb hab ↦ hY _ (hXY ha) _ (hXY hb) hab

/-- Uniform translation preserves `Nat.IsFinsetSeparated`. -/
theorem isFinsetSeparated_image_add (s : ℕ) (X : Finset ℕ) (c : ℕ) :
    IsFinsetSeparated s (X.image (· + c)) ↔ IsFinsetSeparated s X := by
  rw [isFinsetSeparated_iff, isFinsetSeparated_iff]
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · exact (isIntSeparated_add_right s a b c).mp (h _ (Finset.mem_image_of_mem _ ha)
      _ (Finset.mem_image_of_mem _ hb) (by omega))
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact (isIntSeparated_add_right s a' b' c).mpr (h a' ha' b' hb' (by omega))

/-- Every nonempty `s`-separated finite set `X` has span at least `(X.card - 1) * s`. -/
theorem IsFinsetSeparated.mul_card_sub_one_le {s : ℕ} {X : Finset ℕ} (hX : X.Nonempty)
    (h : IsFinsetSeparated s X) : (X.card - 1) * s ≤ X.max' hX - X.min' hX := by
  classical
  suffices key : ∀ n (Y : Finset ℕ) (hY : Y.Nonempty), Y.card = n → IsFinsetSeparated s Y →
      (Y.card - 1) * s ≤ Y.max' hY - Y.min' hY from key X.card X hX rfl h
  intro n; induction n with
  | zero =>
    intro Y hY hc _; exact False.elim (Finset.Nonempty.ne_empty hY (Finset.card_eq_zero.mp hc))
  | succ k ih =>
    intro Y hY hcard hsep
    by_cases hk : k = 0
    · subst hk; simp [hcard]
    · set M := Y.max' hY; set m := Y.min' hY; set Y' := Y.erase M
      have hm_ne_M : m ≠ M := by
        intro hEq
        have hYsub : Y ⊆ {M} := fun x hx ↦ Finset.mem_singleton.mpr (by
          have := Finset.min'_le Y x hx; have := Finset.le_max' Y x hx; omega)
        have := (Finset.card_le_card hYsub).trans (Finset.card_singleton M).le; omega
      have hY' : Y'.Nonempty := ⟨m, Finset.mem_erase.mpr ⟨hm_ne_M, Finset.min'_mem Y hY⟩⟩
      have hcard' : Y'.card = k := by
        rw [Finset.card_erase_of_mem (Finset.max'_mem Y hY), hcard]; omega
      have ih' : (k - 1) * s ≤ Y'.max' hY' - Y'.min' hY' := by
        have h0 := ih Y' hY' hcard' (hsep.subset (Finset.erase_subset M Y)); rwa [hcard'] at h0
      set M' := Y'.max' hY'; set m' := Y'.min' hY'
      have hM'_mem : M' ∈ Y := (Finset.erase_subset M Y) (Finset.max'_mem Y' hY')
      have hM'_ne : M' ≠ M := (Finset.mem_erase.mp (Finset.max'_mem Y' hY')).1
      have hstep := (hsep M' hM'_mem M (Finset.max'_mem Y hY) hM'_ne).add_le_of_le
        (Finset.le_max' Y M' hM'_mem)
      have hm'_eq : m' = m := le_antisymm
        (Finset.min'_le Y' m (Finset.mem_erase.mpr ⟨hm_ne_M, Finset.min'_mem Y hY⟩))
        (Finset.min'_le Y m' ((Finset.erase_subset M Y) (Finset.min'_mem Y' hY')))
      have hm'_le_M' := Finset.min'_le Y' M' (Finset.max'_mem Y' hY')
      have hsub_eq : k * s = (k - 1) * s + s := by
        cases k with | zero => exact False.elim (hk rfl) | succ k' => simp [Nat.add_mul]
      rw [hcard, Nat.add_sub_cancel, hsub_eq]; rw [hm'_eq] at ih'; omega

/-- Two finite sets `X, Y : Finset ℕ` are *`s`-separated* if every `a ∈ X` and `b ∈ Y` are
`s`-separated. -/
def IsFinsetPairSeparated (s : ℕ) (X Y : Finset ℕ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ Y, IsIntSeparated s a b

theorem isFinsetPairSeparated_def (s : ℕ) (X Y : Finset ℕ) :
    IsFinsetPairSeparated s X Y = (∀ a ∈ X, ∀ b ∈ Y, IsIntSeparated s a b) := by rfl

theorem isFinsetPairSeparated_iff {s : ℕ} {X Y : Finset ℕ} :
    IsFinsetPairSeparated s X Y ↔ ∀ a ∈ X, ∀ b ∈ Y, IsIntSeparated s a b := Iff.rfl

/-- Symmetry of `Nat.IsFinsetPairSeparated`. -/
theorem isFinsetPairSeparated_comm (s : ℕ) (X Y : Finset ℕ) :
    IsFinsetPairSeparated s X Y ↔ IsFinsetPairSeparated s Y X := by
  simp only [isFinsetPairSeparated_iff]
  exact ⟨fun h b hb a ha ↦ (h a ha b hb).symm, fun h a ha b hb ↦ (h b hb a ha).symm⟩

theorem IsFinsetPairSeparated.symm {s : ℕ} {X Y : Finset ℕ}
    (h : IsFinsetPairSeparated s X Y) : IsFinsetPairSeparated s Y X :=
  (isFinsetPairSeparated_comm s X Y).mp h

/-- Downward monotonicity of `Nat.IsFinsetPairSeparated` in `s`. -/
theorem IsFinsetPairSeparated.mono {s₁ s₂ : ℕ} {X Y : Finset ℕ} (hs : s₁ ≤ s₂)
    (h : IsFinsetPairSeparated s₂ X Y) : IsFinsetPairSeparated s₁ X Y :=
  fun _ ha _ hb ↦ (h _ ha _ hb).mono hs

/-- Two `s`-separated finite sets with `1 ≤ s` are disjoint. -/
theorem disjoint_of_isFinsetPairSeparated {s : ℕ} {X Y : Finset ℕ} (hs : 1 ≤ s)
    (h : IsFinsetPairSeparated s X Y) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun a haX haY ↦ (h a haX a haY).ne_of_one_le hs rfl

/-- The union of `s`-separated sets that are pairwise `s`-separated is `s`-separated. -/
theorem isFinsetSeparated_union {s : ℕ} {X Y : Finset ℕ} (hX : IsFinsetSeparated s X)
    (hY : IsFinsetSeparated s Y) (hXY : IsFinsetPairSeparated s X Y) :
    IsFinsetSeparated s (X ∪ Y) := by
  intro a ha b hb hab
  rcases Finset.mem_union.mp ha with ha' | ha' <;> rcases Finset.mem_union.mp hb with hb' | hb'
  · exact hX a ha' b hb' hab
  · exact hXY a ha' b hb'
  · exact (hXY b hb' a ha').symm
  · exact hY a ha' b hb' hab

/-- Uniform translation preserves `Nat.IsFinsetPairSeparated`. -/
theorem isFinsetPairSeparated_image_add (s : ℕ) (X Y : Finset ℕ) (c : ℕ) :
    IsFinsetPairSeparated s (X.image (· + c)) (Y.image (· + c)) ↔
      IsFinsetPairSeparated s X Y := by
  rw [isFinsetPairSeparated_iff, isFinsetPairSeparated_iff]
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · exact (isIntSeparated_add_right s a b c).mp
      (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb))
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact (isIntSeparated_add_right s a' b' c).mpr (h a' ha' b' hb')

end Nat

namespace SimpleGraph

/-! ### 2. Multi-Label Radio Labelings and Radio Numbers -/

section RadioLabelings

variable {V W : Type*}

/-- An assignment `ℓ : V → Finset ℕ` is an *`(m, k)`-radio labeling* of `G` if every vertex
receives `m` labels and all distinct pairs `(x, cx) ≠ (y, cy)` satisfy
`k + 1 ≤ G.edist x y + |cx - cy|` in `ℕ∞`. -/
def IsMultiRadioLabeling (G : SimpleGraph V) (m k : ℕ) (ℓ : V → Finset ℕ) : Prop :=
  (∀ v : V, (ℓ v).card = m) ∧
    ∀ ⦃x y : V⦄, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y, (x, cx) ≠ (y, cy) →
      ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y + (Int.natAbs ((cx : ℤ) - cy) : ℕ∞)

theorem isMultiRadioLabeling_def (G : SimpleGraph V) (m k : ℕ) (ℓ : V → Finset ℕ) :
    G.IsMultiRadioLabeling m k ℓ = ((∀ v : V, (ℓ v).card = m) ∧
      ∀ ⦃x y : V⦄, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y, (x, cx) ≠ (y, cy) →
        ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y + (Int.natAbs ((cx : ℤ) - cy) : ℕ∞)) := by rfl

theorem isMultiRadioLabeling_iff {G : SimpleGraph V} {m k : ℕ}
    {ℓ : V → Finset ℕ} :
    G.IsMultiRadioLabeling m k ℓ ↔ (∀ v : V, (ℓ v).card = m) ∧
      ∀ ⦃x y : V⦄, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y, (x, cx) ≠ (y, cy) →
        ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y + (Int.natAbs ((cx : ℤ) - cy) : ℕ∞) := Iff.rfl

theorem IsMultiRadioLabeling.card_eq {G : SimpleGraph V} {m k : ℕ} {ℓ : V → Finset ℕ}
    (hℓ : G.IsMultiRadioLabeling m k ℓ) (v : V) : (ℓ v).card = m := hℓ.1 v

theorem IsMultiRadioLabeling.sep_of_ne {G : SimpleGraph V} {m k : ℕ} {ℓ : V → Finset ℕ}
    (hℓ : G.IsMultiRadioLabeling m k ℓ) {x y : V} {cx cy : ℕ} (hx : cx ∈ ℓ x)
    (hy : cy ∈ ℓ y) (hne : (x, cx) ≠ (y, cy)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y + (Int.natAbs ((cx : ℤ) - cy) : ℕ∞) := hℓ.2 cx hx cy hy hne

/-- Every vertex's label set in an `(m, k)`-radio labeling is `(k + 1)`-separated. -/
theorem IsMultiRadioLabeling.isFinsetSeparated {G : SimpleGraph V} {m k : ℕ} {ℓ : V → Finset ℕ}
    (hℓ : G.IsMultiRadioLabeling m k ℓ) (v : V) : Nat.IsFinsetSeparated (k + 1) (ℓ v) := by
  intro a ha b hb hab
  have hsep := hℓ.sep_of_ne ha hb (fun h ↦ hab (congrArg Prod.snd h))
  rw [G.edist_self, zero_add] at hsep; exact Nat.cast_le.mp hsep

/-- Distinct vertices `x ≠ y` at distance `G.edist x y ≤ d` receive `(k + 1 - d)`-separated
label sets. -/
theorem IsMultiRadioLabeling.isFinsetPairSeparated_of_edist_le {G : SimpleGraph V} {m k : ℕ}
    {ℓ : V → Finset ℕ} (hℓ : G.IsMultiRadioLabeling m k ℓ) {x y : V} {d : ℕ} (hxy : x ≠ y)
    (hd : G.edist x y ≤ d) : Nat.IsFinsetPairSeparated (k + 1 - d) (ℓ x) (ℓ y) := by
  intro a ha b hb
  have hsep := hℓ.sep_of_ne ha hb (fun h ↦ hxy (congrArg Prod.fst h))
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ ((d + Int.natAbs ((a : ℤ) - b) : ℕ) : ℕ∞) := by
    calc ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y + (Int.natAbs ((a : ℤ) - b) : ℕ∞) := hsep
      _ ≤ (d : ℕ∞) + (Int.natAbs ((a : ℤ) - b) : ℕ∞) := add_le_add hd le_rfl
      _ = ((d + Int.natAbs ((a : ℤ) - b) : ℕ) : ℕ∞) := by push_cast; rfl
  have hnat := Nat.cast_le.mp hle; rw [Nat.isIntSeparated_iff]; omega

/-- Uniform upward translation preserves `(m, k)`-radio labelings. -/
theorem IsMultiRadioLabeling.image_add {G : SimpleGraph V} {m k : ℕ} {ℓ : V → Finset ℕ}
    (hℓ : G.IsMultiRadioLabeling m k ℓ) (c : ℕ) :
    G.IsMultiRadioLabeling m k (fun v ↦ (ℓ v).image (· + c)) := by
  refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), hℓ.card_eq v]
  · obtain ⟨ax, hax, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ay, hay, rfl⟩ := Finset.mem_image.mp hy
    have hsep := hℓ.sep_of_ne hax hay (fun h ↦ hne (by cases h; rfl))
    have hcast : (((ax + c : ℕ) : ℤ) - ((ay + c : ℕ) : ℤ)) = (ax : ℤ) - ay := by
      push_cast; ring
    simpa [hcast] using hsep

private lemma IsMultiRadioLabeling.image_sub {G : SimpleGraph V} {m k : ℕ} {ℓ : V → Finset ℕ}
    (hℓ : G.IsMultiRadioLabeling m k ℓ) {c : ℕ} (hc : ∀ v a, a ∈ ℓ v → c ≤ a) :
    G.IsMultiRadioLabeling m k (fun v ↦ (ℓ v).image (· - c)) := by
  refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
  · rw [Finset.card_image_of_injOn (fun a ha b hb h ↦ by
      have := hc v a ha; have := hc v b hb; omega), hℓ.card_eq v]
  · obtain ⟨ax, hax, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ay, hay, rfl⟩ := Finset.mem_image.mp hy
    have hsep := hℓ.sep_of_ne hax hay (fun h ↦ hne (by cases h; rfl))
    have := hc x ax hax; have := hc y ay hay
    have hcast : (((ax - c : ℕ) : ℤ) - ((ay - c : ℕ) : ℤ)) = (ax : ℤ) - ay := by omega
    simpa [hcast] using hsep

/-- Downward monotonicity of `SimpleGraph.IsMultiRadioLabeling` in `k`. -/
theorem IsMultiRadioLabeling.mono_right {G : SimpleGraph V} {m k₁ k₂ : ℕ} {ℓ : V → Finset ℕ}
    (hk : k₁ ≤ k₂) (hℓ : G.IsMultiRadioLabeling m k₂ ℓ) : G.IsMultiRadioLabeling m k₁ ℓ := by
  refine isMultiRadioLabeling_iff.mpr ⟨hℓ.card_eq, fun x y cx hx cy hy hne ↦ ?_⟩
  exact (Nat.cast_le.mpr (by omega : k₁ + 1 ≤ k₂ + 1)).trans (hℓ.sep_of_ne hx hy hne)

/-- Pulling back an `(m, k)`-radio labeling along an injective graph homomorphism. -/
theorem IsMultiRadioLabeling.comp_hom_of_injective {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {m k : ℕ} {ℓ : V → Finset ℕ}
    (hℓ : G.IsMultiRadioLabeling m k ℓ) : H.IsMultiRadioLabeling m k (ℓ ∘ f) := by
  refine isMultiRadioLabeling_iff.mpr ⟨fun w ↦ hℓ.card_eq (f w), fun x y cx hx cy hy hne ↦ ?_⟩
  have hne' : (f x, cx) ≠ (f y, cy) := fun h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; exact hne (Prod.ext (hf h1) h2)
  exact (hℓ.sep_of_ne hx hy hne').trans (add_le_add (f.edist_le x y) le_rfl)

/-- Graph isomorphisms preserve and reflect `(m, k)`-radio labelings. -/
theorem Iso.isMultiRadioLabeling_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : H ≃g G)
    (m k : ℕ) (ℓ : V → Finset ℕ) :
    H.IsMultiRadioLabeling m k (ℓ ∘ e) ↔ G.IsMultiRadioLabeling m k ℓ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_hom_of_injective e.toHom e.injective⟩
  have hcomp := h.comp_hom_of_injective e.symm.toHom e.symm.injective
  have heq : (ℓ ∘ e) ∘ e.symm.toHom = ℓ := by funext v; simp
  simpa only [heq] using hcomp

/-- A map `f : V → ℕ` is a *`k`-radio labeling* of `G` if `v ↦ {f v}` is a `(1, k)`-radio
labeling. -/
def IsRadioLabeling (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  G.IsMultiRadioLabeling 1 k (fun v ↦ {f v})

theorem isRadioLabeling_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    G.IsRadioLabeling k f = G.IsMultiRadioLabeling 1 k (fun v ↦ {f v}) := by rfl

theorem isRadioLabeling_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    G.IsRadioLabeling k f ↔ ∀ ⦃x y : V⦄, x ≠ y →
      ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y + (Int.natAbs ((f x : ℤ) - f y) : ℕ∞) := by
  rw [isRadioLabeling_def, isMultiRadioLabeling_iff]
  refine ⟨fun ⟨_, h⟩ x y hxy ↦ h (f x) (Finset.mem_singleton_self _)
      (f y) (Finset.mem_singleton_self _) (fun heq ↦ hxy (congrArg Prod.fst heq)),
    fun h ↦ ⟨fun _ ↦ Finset.card_singleton _, fun x y cx hx cy hy hne ↦ ?_⟩⟩
  simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy
  exact h fun hxy ↦ hne (by subst hxy; rfl)

/-- The *span* of `ℓ : V → Finset ℕ`: `max L - min L` over `L := Finset.univ.biUnion ℓ`, or `0`
if `L` is empty. -/
def radioSpan [Fintype V] (ℓ : V → Finset ℕ) : ℕ :=
  let L := Finset.univ.biUnion ℓ
  if h : L.Nonempty then L.max' h - L.min' h else 0

theorem radioSpan_def [Fintype V] (ℓ : V → Finset ℕ) : radioSpan ℓ =
    let L := Finset.univ.biUnion ℓ; if h : L.Nonempty then L.max' h - L.min' h else 0 := by rfl

theorem radioSpan_eq_max'_sub_min' [Fintype V] {ℓ : V → Finset ℕ}
    (h : (Finset.univ.biUnion ℓ).Nonempty) :
    radioSpan ℓ = (Finset.univ.biUnion ℓ).max' h - (Finset.univ.biUnion ℓ).min' h := by
  rw [radioSpan_def]; dsimp only; split_ifs; rfl

theorem radioSpan_eq_zero_of_not_nonempty [Fintype V] {ℓ : V → Finset ℕ}
    (h : ¬ (Finset.univ.biUnion ℓ).Nonempty) : radioSpan ℓ = 0 := by
  rw [radioSpan_def]; dsimp only; split_ifs; rfl

/-- Any two labels `a ∈ ℓ v` and `b ∈ ℓ w` satisfy `b - a ≤ radioSpan ℓ`. -/
theorem sub_le_radioSpan_of_mem [Fintype V] {ℓ : V → Finset ℕ} {v w : V} {a b : ℕ}
    (ha : a ∈ ℓ v) (hb : b ∈ ℓ w) : b - a ≤ radioSpan ℓ := by
  have haL : a ∈ Finset.univ.biUnion ℓ := Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩
  have hbL : b ∈ Finset.univ.biUnion ℓ := Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, hb⟩
  have hne : (Finset.univ.biUnion ℓ).Nonempty := ⟨a, haL⟩
  rw [radioSpan_eq_max'_sub_min' hne]
  have := Finset.min'_le _ a haL; have := Finset.le_max' _ b hbL; omega

/-- If every label in `ℓ` is at most `s`, then `radioSpan ℓ ≤ s`. -/
theorem radioSpan_le_of_mem_le [Fintype V] {ℓ : V → Finset ℕ} {s : ℕ}
    (h : ∀ v c, c ∈ ℓ v → c ≤ s) : radioSpan ℓ ≤ s := by
  by_cases hne : (Finset.univ.biUnion ℓ).Nonempty
  · rw [radioSpan_eq_max'_sub_min' hne]
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (Finset.max'_mem _ hne)
    exact (Nat.sub_le _ _).trans (h v _ hv)
  · rw [radioSpan_eq_zero_of_not_nonempty hne]; exact Nat.zero_le _

/-- The *`(m, k)`-radio number* of a finite simple graph `G`: the minimum span of an
`(m, k)`-radio labeling of `G`. -/
noncomputable def multiRadioNumber (G : SimpleGraph V) [Fintype V] (m k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ ℓ : V → Finset ℕ, G.IsMultiRadioLabeling m k ℓ ∧ radioSpan ℓ = s}

theorem multiRadioNumber_def (G : SimpleGraph V) [Fintype V] (m k : ℕ) :
    G.multiRadioNumber m k =
      sInf {s : ℕ | ∃ ℓ : V → Finset ℕ, G.IsMultiRadioLabeling m k ℓ ∧ radioSpan ℓ = s} := by rfl

/-- The *`k`-radio number* of a finite simple graph `G`, defined as `G.multiRadioNumber 1 k`. -/
noncomputable def radioNumber (G : SimpleGraph V) [Fintype V] (k : ℕ) : ℕ :=
  G.multiRadioNumber 1 k

theorem radioNumber_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.radioNumber k = G.multiRadioNumber 1 k := by rfl

/-- The `k`-radio number agrees with the `(1, k)`-multi-label radio number. -/
theorem radioNumber_eq_multiRadioNumber_one (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.radioNumber k = G.multiRadioNumber 1 k := by rfl

/-- Every finite simple graph admits at least one `(m, k)`-radio labeling. -/
theorem exists_isMultiRadioLabeling (G : SimpleGraph V) [Finite V] (m k : ℕ) :
    ∃ ℓ : V → Finset ℕ, G.IsMultiRadioLabeling m k ℓ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e := Fintype.equivFin V; let n := Fintype.card V
  refine ⟨fun v ↦ (Finset.range m).image (fun i ↦ (i * n + (e v).val) * (k + 1)), ?_⟩
  refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
  · have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ Nat.eq_of_mul_eq_mul_right hn
      (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hij))),
      Finset.card_range]
  · obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
    have hidx : ix * n + (e x).val ≠ iy * n + (e y).val := fun heq ↦ by
      have hxy : x = y := by
        have hmod := congrArg (· % n) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e x).isLt,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e y).isLt] at hmod
        exact e.injective (Fin.ext hmod)
      subst hxy; exact hne (Prod.ext rfl (congrArg (· * (k + 1)) heq))
    have hfac : ((((ix * n + (e x).val) * (k + 1) : ℕ) : ℤ) -
        (((iy * n + (e y).val) * (k + 1) : ℕ) : ℤ)) =
        ((ix * n + (e x).val : ℤ) - (iy * n + (e y).val : ℤ)) * (k + 1 : ℕ) := by push_cast; ring
    have habs : k + 1 ≤ Int.natAbs ((((ix * n + (e x).val) * (k + 1) : ℕ) : ℤ) -
        (((iy * n + (e y).val) * (k + 1) : ℕ) : ℤ)) := by
      rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 1 ≤ Int.natAbs ((ix * n + (e x).val : ℤ) - (iy * n + (e y).val : ℤ)) := by omega
      simpa only [one_mul] using Nat.mul_le_mul_right (k + 1) hpos
    exact le_add_of_le_right (Nat.cast_le.mpr habs)

/-- Every `(m, k)`-radio labeling `ℓ` bounds `G.multiRadioNumber m k ≤ radioSpan ℓ`. -/
theorem multiRadioNumber_le_radioSpan {G : SimpleGraph V} [Fintype V] {m k : ℕ}
    {ℓ : V → Finset ℕ} (hℓ : G.IsMultiRadioLabeling m k ℓ) :
    G.multiRadioNumber m k ≤ radioSpan ℓ := by
  rw [multiRadioNumber_def]; exact Nat.sInf_le ⟨ℓ, hℓ, rfl⟩

/-- Every finite simple graph attains its `(m, k)`-radio number at some `(m, k)`-radio
labeling. -/
theorem exists_isMultiRadioLabeling_radioSpan_eq (G : SimpleGraph V) [Fintype V] (m k : ℕ) :
    ∃ ℓ : V → Finset ℕ, G.IsMultiRadioLabeling m k ℓ ∧ radioSpan ℓ = G.multiRadioNumber m k := by
  obtain ⟨ℓ₀, hℓ₀⟩ := G.exists_isMultiRadioLabeling m k
  have hne : {s : ℕ | ∃ ℓ : V → Finset ℕ,
      G.IsMultiRadioLabeling m k ℓ ∧ radioSpan ℓ = s}.Nonempty := ⟨radioSpan ℓ₀, ℓ₀, hℓ₀, rfl⟩
  rw [multiRadioNumber_def]; exact Nat.sInf_mem hne

/-- Normalization characterization: `G.multiRadioNumber m k ≤ s` if and only if `G` admits an
`(m, k)`-radio labeling taking values in `{0, ..., s}`. -/
theorem multiRadioNumber_le_iff {G : SimpleGraph V} [Fintype V] {m k s : ℕ} :
    G.multiRadioNumber m k ≤ s ↔
      ∃ ℓ : V → Finset ℕ, G.IsMultiRadioLabeling m k ℓ ∧ ∀ v c, c ∈ ℓ v → c ≤ s := by
  refine ⟨fun h ↦ ?_, fun ⟨ℓ, hℓ, hle⟩ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, hspan⟩ := G.exists_isMultiRadioLabeling_radioSpan_eq m k
    have hspan_le : radioSpan ℓ ≤ s := hspan.trans_le h
    by_cases hne : (Finset.univ.biUnion ℓ).Nonempty
    · let c₀ := (Finset.univ.biUnion ℓ).min' hne
      have hc₀ : ∀ v a, a ∈ ℓ v → c₀ ≤ a := fun v a ha ↦
        Finset.min'_le _ a (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩)
      refine ⟨fun v ↦ (ℓ v).image (· - c₀), hℓ.image_sub hc₀, fun v c hc ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      have hmax := Finset.le_max' _ a (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩)
      rw [radioSpan_eq_max'_sub_min' hne] at hspan_le; omega
    · exact ⟨ℓ, hℓ, fun v c hc ↦
        False.elim (hne ⟨c, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩⟩)⟩
  · exact (multiRadioNumber_le_radioSpan hℓ).trans (radioSpan_le_of_mem_le hle)

/-- Every finite simple graph admits an optimal `(m, k)`-radio labeling with labels in
`{0, ..., G.multiRadioNumber m k}`. -/
theorem exists_optimal_isMultiRadioLabeling (G : SimpleGraph V) [Fintype V] (m k : ℕ) :
    ∃ ℓ : V → Finset ℕ, G.IsMultiRadioLabeling m k ℓ ∧
      ∀ v c, c ∈ ℓ v → c ≤ G.multiRadioNumber m k := multiRadioNumber_le_iff.mp le_rfl

/-- An injective graph homomorphism `H →g G` implies
`H.multiRadioNumber m k ≤ G.multiRadioNumber m k`. -/
theorem multiRadioNumber_le_of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (f : H →g G) (hf : Function.Injective f) (m k : ℕ) :
    H.multiRadioNumber m k ≤ G.multiRadioNumber m k := by
  obtain ⟨ℓ, hℓ, hle⟩ := G.exists_optimal_isMultiRadioLabeling m k
  exact multiRadioNumber_le_iff.mpr
    ⟨ℓ ∘ f, hℓ.comp_hom_of_injective f hf, fun w c hc ↦ hle (f w) c hc⟩

/-- Subgraph monotonicity of `SimpleGraph.multiRadioNumber`. -/
theorem multiRadioNumber_mono {G H : SimpleGraph V} [Fintype V] (hHG : H ≤ G) (m k : ℕ) :
    H.multiRadioNumber m k ≤ G.multiRadioNumber m k :=
  multiRadioNumber_le_of_hom_injective ⟨id, fun h ↦ hHG h⟩ Function.injective_id m k

/-- Graph isomorphisms preserve `SimpleGraph.multiRadioNumber`. -/
theorem Iso.multiRadioNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : H ≃g G) (m k : ℕ) : H.multiRadioNumber m k = G.multiRadioNumber m k :=
  le_antisymm (multiRadioNumber_le_of_hom_injective e.toHom e.injective m k)
    (multiRadioNumber_le_of_hom_injective e.symm.toHom e.symm.injective m k)

/-- Monotonicity of `SimpleGraph.multiRadioNumber` in `m`. -/
theorem multiRadioNumber_mono_left (G : SimpleGraph V) [Fintype V] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (k : ℕ) : G.multiRadioNumber m₁ k ≤ G.multiRadioNumber m₂ k := by
  obtain ⟨ℓ, hℓ, hle⟩ := G.exists_optimal_isMultiRadioLabeling m₂ k
  choose ℓ' hsub hcard using fun v : V ↦
    Finset.exists_subset_card_eq (hm.trans_eq (hℓ.card_eq v).symm)
  exact multiRadioNumber_le_iff.mpr ⟨ℓ', isMultiRadioLabeling_iff.mpr
    ⟨hcard, fun x y cx hx cy hy hne ↦ hℓ.sep_of_ne (hsub x hx) (hsub y hy) hne⟩,
    fun v c hc ↦ hle v c (hsub v hc)⟩

/-- Monotonicity of `SimpleGraph.multiRadioNumber` in `k`. -/
theorem multiRadioNumber_mono_right (G : SimpleGraph V) [Fintype V] (m : ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : G.multiRadioNumber m k₁ ≤ G.multiRadioNumber m k₂ := by
  obtain ⟨ℓ, hℓ, hle⟩ := G.exists_optimal_isMultiRadioLabeling m k₂
  exact multiRadioNumber_le_iff.mpr ⟨ℓ, hℓ.mono_right hk, hle⟩

/-- Single-vertex lower bound: on any nonempty finite graph with `1 ≤ m`,
`(m - 1) * (k + 1) ≤ G.multiRadioNumber m k`. -/
theorem mul_sub_one_le_multiRadioNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) {m : ℕ}
    (hm : 1 ≤ m) (k : ℕ) : (m - 1) * (k + 1) ≤ G.multiRadioNumber m k := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨ℓ, hℓ, hspan⟩ := G.exists_isMultiRadioLabeling_radioSpan_eq m k
  have hne : (ℓ v₀).Nonempty := Finset.card_pos.mp (by rw [hℓ.card_eq v₀]; exact hm)
  have hsep := (hℓ.isFinsetSeparated v₀).mul_card_sub_one_le hne
  rw [hℓ.card_eq v₀] at hsep
  exact hsep.trans ((sub_le_radioSpan_of_mem (Finset.min'_mem _ hne)
    (Finset.max'_mem _ hne)).trans hspan.le)

/-- Exact `(m, k)`-radio number of the edgeless graph `⊥` on a nonempty finite vertex set
with `1 ≤ m`: `(⊥ : SimpleGraph V).multiRadioNumber m k = (m - 1) * (k + 1)`. -/
theorem multiRadioNumber_bot [Fintype V] [Nonempty V] {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (⊥ : SimpleGraph V).multiRadioNumber m k = (m - 1) * (k + 1) := by
  apply le_antisymm _ (mul_sub_one_le_multiRadioNumber (⊥ : SimpleGraph V) hm k)
  refine multiRadioNumber_le_iff.mpr ⟨fun _ ↦ (Finset.range m).image (· * (k + 1)), ?_, ?_⟩
  · refine isMultiRadioLabeling_iff.mpr ⟨fun _ ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h), Finset.card_range]
    · obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hxy : x = y
      · subst hxy
        have hixy : ix ≠ iy := fun h ↦ hne (Prod.ext rfl (congrArg (· * (k + 1)) h))
        have hfac : ((ix * (k + 1) : ℕ) : ℤ) - ((iy * (k + 1) : ℕ) : ℤ) =
            ((ix : ℤ) - iy) * (k + 1 : ℕ) := by push_cast; ring
        have habs : k + 1 ≤ Int.natAbs (((ix * (k + 1) : ℕ) : ℤ) -
            ((iy * (k + 1) : ℕ) : ℤ)) := by
          rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
          have hpos : 1 ≤ Int.natAbs ((ix : ℤ) - iy) := by omega
          simpa only [one_mul] using Nat.mul_le_mul_right (k + 1) hpos
        exact le_add_of_le_right (Nat.cast_le.mpr habs)
      · rw [edist_bot_of_ne hxy, top_add]; exact le_top
  · intro _ c hc; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hi; exact Nat.mul_le_mul_right (k + 1) (by omega)

/-- On an empty vertex type, every `(m, k)`-radio number equals `0`. -/
theorem multiRadioNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (m k : ℕ) :
    G.multiRadioNumber m k = 0 :=
  Nat.eq_zero_of_le_zero <| multiRadioNumber_le_iff.mpr
    ⟨fun v ↦ isEmptyElim v, isMultiRadioLabeling_iff.mpr ⟨fun v ↦ isEmptyElim v,
      fun x _ _ _ _ _ ↦ isEmptyElim x⟩, fun v _ _ ↦ isEmptyElim v⟩

/-- For multiplicity `m = 0`, every `(0, k)`-radio number equals `0`. -/
theorem multiRadioNumber_zero_left (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.multiRadioNumber 0 k = 0 :=
  Nat.eq_zero_of_le_zero <| multiRadioNumber_le_iff.mpr ⟨fun _ ↦ ∅,
    isMultiRadioLabeling_iff.mpr ⟨fun _ ↦ rfl, fun _ _ _ h _ _ _ ↦ by simp at h⟩,
    fun _ _ h ↦ by simp at h⟩

/-- Normalization characterization for the single-label `k`-radio number. -/
theorem radioNumber_le_iff {G : SimpleGraph V} [Fintype V] {k s : ℕ} :
    G.radioNumber k ≤ s ↔ ∃ f : V → ℕ, G.IsRadioLabeling k f ∧ ∀ v, f v ≤ s := by
  rw [radioNumber_eq_multiRadioNumber_one, multiRadioNumber_le_iff]
  refine ⟨fun ⟨ℓ, hℓ, hle⟩ ↦ ?_, fun ⟨f, hf, hle⟩ ↦ ?_⟩
  · choose f hf using fun v : V ↦ Finset.card_eq_one.mp (hℓ.card_eq v)
    refine ⟨f, ?_, fun v ↦ hle v (f v) (by rw [hf v]; exact Finset.mem_singleton_self _)⟩
    rw [isRadioLabeling_def]
    have hfun : (fun v ↦ {f v}) = ℓ := by funext v; exact (hf v).symm
    simpa only [hfun] using hℓ
  · refine ⟨fun v ↦ {f v}, hf, fun v c hc ↦ ?_⟩
    rw [Finset.mem_singleton] at hc; exact hc ▸ hle v

/-- Every finite simple graph admits an optimal `k`-radio labeling with values in
`{0, ..., G.radioNumber k}`. -/
theorem exists_optimal_isRadioLabeling (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    ∃ f : V → ℕ, G.IsRadioLabeling k f ∧ ∀ v, f v ≤ G.radioNumber k :=
  radioNumber_le_iff.mp le_rfl

/-- Graph isomorphisms preserve `SimpleGraph.radioNumber`. -/
theorem Iso.radioNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : H ≃g G) (k : ℕ) : H.radioNumber k = G.radioNumber k := by
  simpa only [radioNumber_eq_multiRadioNumber_one] using e.multiRadioNumber_eq 1 k

/-- Subgraph monotonicity of `SimpleGraph.radioNumber`. -/
theorem radioNumber_mono {G H : SimpleGraph V} [Fintype V] (hHG : H ≤ G) (k : ℕ) :
    H.radioNumber k ≤ G.radioNumber k := multiRadioNumber_mono hHG 1 k

/-- The `k`-radio number of any nonempty edgeless graph is `0`. -/
theorem radioNumber_bot [Fintype V] [Nonempty V] (k : ℕ) :
    (⊥ : SimpleGraph V).radioNumber k = 0 := by
  have h := multiRadioNumber_bot (V := V) (k := k) le_rfl
  simpa only [radioNumber_eq_multiRadioNumber_one, Nat.sub_self, zero_mul] using h

end RadioLabelings

/-! ### 3. Open Conjectures -/

section OpenConjectures

/-- **Path radio conjecture** (Kchikech, Khennoufa, and Togni, 2007): for every integer `k ≥ 1`,
for all sufficiently large `n`, `(pathGraph n).radioNumber k = ((k + 1)^2 + 1) / 2 - 1`. -/
def PathRadioConjecture : Prop := ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  (pathGraph n).radioNumber k = ((k + 1) ^ 2 + 1) / 2 - 1

theorem pathRadioConjecture_def : PathRadioConjecture = (∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ,
  n₀ ≤ n → (pathGraph n).radioNumber k = ((k + 1) ^ 2 + 1) / 2 - 1) := by rfl

theorem pathRadioConjecture_iff : PathRadioConjecture ↔ ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ,
  n₀ ≤ n → (pathGraph n).radioNumber k = ((k + 1) ^ 2 + 1) / 2 - 1 := Iff.rfl

/-- **Multi-label path radio conjecture** (Togni, 2026): for all `k ≥ 1` and `m ≥ 1`, for all
sufficiently large `n`, `(pathGraph n).multiRadioNumber m k = ((k + 1)^2 + 1) / 2 * m - 1`. -/
def MultiLabelPathRadioConjecture : Prop := ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ,
  n₀ ≤ n → (pathGraph n).multiRadioNumber m k = ((k + 1) ^ 2 + 1) / 2 * m - 1

theorem multiLabelPathRadioConjecture_def : MultiLabelPathRadioConjecture =
  (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (pathGraph n).multiRadioNumber m k = ((k + 1) ^ 2 + 1) / 2 * m - 1) := by rfl

theorem multiLabelPathRadioConjecture_iff : MultiLabelPathRadioConjecture ↔
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (pathGraph n).multiRadioNumber m k = ((k + 1) ^ 2 + 1) / 2 * m - 1 := Iff.rfl

/-- **Multi-label cycle radio conjecture** (Togni, 2026): for all `k ≥ 1` and `m ≥ 1`, for all
sufficiently large `n`, `(cycleGraph n).multiRadioNumber m k ≤ ((k + 1)^2 + 1) / 2 * m`. -/
def MultiLabelCycleRadioConjecture : Prop := ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ,
  n₀ ≤ n → (cycleGraph n).multiRadioNumber m k ≤ ((k + 1) ^ 2 + 1) / 2 * m

theorem multiLabelCycleRadioConjecture_def : MultiLabelCycleRadioConjecture =
  (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (cycleGraph n).multiRadioNumber m k ≤ ((k + 1) ^ 2 + 1) / 2 * m) := by rfl

theorem multiLabelCycleRadioConjecture_iff : MultiLabelCycleRadioConjecture ↔
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (cycleGraph n).multiRadioNumber m k ≤ ((k + 1) ^ 2 + 1) / 2 * m := Iff.rfl

/-- Specializing `SimpleGraph.MultiLabelPathRadioConjecture` at `m = 1` implies
`SimpleGraph.PathRadioConjecture`. -/
theorem multiLabelPathRadioConjecture_implies_pathRadioConjecture
    (h : MultiLabelPathRadioConjecture) : PathRadioConjecture := by
  intro k hk; obtain ⟨n₀, hn₀⟩ := h k 1 hk le_rfl
  exact ⟨n₀, fun n hn ↦ by rw [radioNumber_eq_multiRadioNumber_one, hn₀ n hn, Nat.mul_one]⟩

end OpenConjectures

/-! ### 4. Concrete Examples -/

section Witnesses

/-- Example on `Fin 2`: `v ↦ {0, 3}` is a `(2, 2)`-radio labeling of `⊥` but not of `⊤`. -/
theorem exists_isMultiRadioLabeling_and_not_top_fin_two :
    ∃ ℓ : Fin 2 → Finset ℕ, (⊥ : SimpleGraph (Fin 2)).IsMultiRadioLabeling 2 2 ℓ ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsMultiRadioLabeling 2 2 ℓ := by
  refine ⟨fun _ ↦ {0, 3}, isMultiRadioLabeling_iff.mpr ⟨fun _ ↦ by decide, ?_⟩, fun htop ↦ ?_⟩
  · intro x y cx hx cy hy hne
    by_cases hxy : x = y
    · subst hxy
      have h3 : ∀ a ∈ ({0, 3} : Finset ℕ), ∀ b ∈ ({0, 3} : Finset ℕ), a ≠ b →
          3 ≤ Int.natAbs ((a : ℤ) - b) := by decide
      exact le_add_of_le_right (Nat.cast_le.mpr
        (h3 cx hx cy hy (fun h ↦ hne (congrArg (x, ·) h))))
    · rw [edist_bot_of_ne hxy, top_add]; exact le_top
  · have hsep := htop.sep_of_ne (x := (0 : Fin 2)) (y := (1 : Fin 2))
      (cx := 0) (cy := 0) (by decide) (by decide) (by decide)
    rw [edist_top_of_ne (by decide)] at hsep; simp at hsep

/-- Exact `k`-radio number of `⊤ : SimpleGraph (Fin 2)`:
`(⊤ : SimpleGraph (Fin 2)).radioNumber k = k`. -/
theorem radioNumber_top_fin_two (k : ℕ) : (⊤ : SimpleGraph (Fin 2)).radioNumber k = k := by
  apply le_antisymm
  · refine radioNumber_le_iff.mpr ⟨fun v ↦ if v = 0 then 0 else k, ?_, fun v ↦ ?_⟩
    · refine isRadioLabeling_iff.mpr fun x y hxy ↦ ?_
      rw [edist_top_of_ne hxy]
      fin_cases x <;> fin_cases y
      · exact False.elim (hxy rfl)
      · exact Nat.cast_le.mpr (by simp)
      · exact Nat.cast_le.mpr (by simp)
      · exact False.elim (hxy rfl)
    · fin_cases v <;> simp
  · obtain ⟨f, hf, hle⟩ := (⊤ : SimpleGraph (Fin 2)).exists_optimal_isRadioLabeling k
    have hsep := isRadioLabeling_iff.mp hf (by decide : (0 : Fin 2) ≠ 1)
    rw [edist_top_of_ne (by decide)] at hsep
    have hnat : k + 1 ≤ 1 + Int.natAbs ((f 0 : ℤ) - f 1) := by exact_mod_cast hsep
    have := hle 0; have := hle 1; omega

/-- Exact `(2, 2)`-radio number of `⊤ : SimpleGraph (Fin 2)`:
`(⊤ : SimpleGraph (Fin 2)).multiRadioNumber 2 2 = 6`. -/
theorem multiRadioNumber_top_fin_two_two_two :
    (⊤ : SimpleGraph (Fin 2)).multiRadioNumber 2 2 = 6 := by
  apply le_antisymm
  · let ℓ : Fin 2 → Finset ℕ := fun v ↦ if v = 0 then {0, 4} else {2, 6}
    have hsame : ∀ x : Fin 2, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ x, cx ≠ cy →
        3 ≤ Int.natAbs ((cx : ℤ) - cy) := by decide
    have hdiff : ∀ x y : Fin 2, x ≠ y → ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y,
        2 ≤ Int.natAbs ((cx : ℤ) - cy) := by decide
    refine multiRadioNumber_le_iff.mpr
      ⟨ℓ, isMultiRadioLabeling_iff.mpr ⟨by decide, ?_⟩, by decide⟩
    intro x y cx hx cy hy hne
    by_cases hxy : x = y
    · subst hxy; exact le_add_of_le_right (Nat.cast_le.mpr
        (hsame x cx hx cy hy (fun h ↦ hne (congrArg (x, ·) h))))
    · rw [edist_top_of_ne hxy]; exact_mod_cast Nat.add_le_add_left (hdiff x y hxy cx hx cy hy) 1
  · obtain ⟨ℓ, hℓ, hle⟩ := (⊤ : SimpleGraph (Fin 2)).exists_optimal_isMultiRadioLabeling 2 2
    have h0 := (hℓ.isFinsetSeparated 0).mono (by decide : 2 ≤ 2 + 1)
    have h1 := (hℓ.isFinsetSeparated 1).mono (by decide : 2 ≤ 2 + 1)
    have h01 := hℓ.isFinsetPairSeparated_of_edist_le (d := 1) (by decide)
      (edist_top_of_ne (by decide : (0 : Fin 2) ≠ 1)).le
    have hcard : (ℓ 0 ∪ ℓ 1).card = 4 := by
      rw [Finset.card_union_of_disjoint (Nat.disjoint_of_isFinsetPairSeparated (by decide) h01),
        hℓ.card_eq 0, hℓ.card_eq 1]
    have hne : (ℓ 0 ∪ ℓ 1).Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
    have hspan := (Nat.isFinsetSeparated_union h0 h1 h01).mul_card_sub_one_le hne
    rw [hcard] at hspan
    have := (Finset.mem_union.mp (Finset.max'_mem _ hne)).elim (hle 0 _) (hle 1 _); omega

private lemma two_le_edist_of_ne_not_adj {V' : Type*} {G' : SimpleGraph V'} {x y : V'}
    (hxy : x ≠ y) (hadj : ¬ G'.Adj x y) : (2 : ℕ∞) ≤ G'.edist x y :=
  Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne hxy))
    (fun h ↦ hadj (edist_eq_one_iff_adj.mp h.symm)))

/-- Explicit labeling of `cycleGraph 4`: alternating `{0, 2}` and `{1, 3}` gives a `(2, 1)`-radio
labeling of `cycleGraph 4`. -/
theorem isMultiRadioLabeling_cycleGraph_four_two_one :
    (cycleGraph 4).IsMultiRadioLabeling 2 1
      (fun i ↦ if i.val % 2 = 0 then {0, 2} else {1, 3}) := by
  let ℓ : Fin 4 → Finset ℕ := fun i ↦ if i.val % 2 = 0 then {0, 2} else {1, 3}
  have hsame : ∀ x : Fin 4, ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ x, cx ≠ cy →
      2 ≤ Int.natAbs ((cx : ℤ) - cy) := by decide
  have hadj_sep : ∀ x y : Fin 4, (cycleGraph 4).Adj x y → ∀ cx ∈ ℓ x, ∀ cy ∈ ℓ y,
      1 ≤ Int.natAbs ((cx : ℤ) - cy) := by decide
  refine isMultiRadioLabeling_iff.mpr ⟨by decide, fun x y cx hx cy hy hne ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact le_add_of_le_right (Nat.cast_le.mpr
      (hsame x cx hx cy hy (fun h ↦ hne (congrArg (x, ·) h))))
  · by_cases hadj : (cycleGraph 4).Adj x y
    · rw [edist_eq_one_iff_adj.mpr hadj]
      exact_mod_cast Nat.add_le_add_left (hadj_sep x y hadj cx hx cy hy) 1
    · exact (two_le_edist_of_ne_not_adj hxy hadj).trans le_self_add

/-- Non-example on `cycleGraph 4`: the constant assignment `i ↦ {0, 2}` fails to be a
`(2, 1)`-radio labeling of `cycleGraph 4`. -/
theorem not_isMultiRadioLabeling_cycleGraph_four_two_one_const :
    ¬ (cycleGraph 4).IsMultiRadioLabeling 2 1 (fun _ ↦ {0, 2}) := by
  intro h
  have hsep := h.sep_of_ne (x := (0 : Fin 4)) (y := (1 : Fin 4))
    (cx := 0) (cy := 0) (by decide) (by decide) (by decide)
  rw [edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 0 1)] at hsep; simp at hsep

/-- Exact `(2, 1)`-radio number of `cycleGraph 4`: `(cycleGraph 4).multiRadioNumber 2 1 = 3`. -/
theorem multiRadioNumber_cycleGraph_four_two_one :
    (cycleGraph 4).multiRadioNumber 2 1 = 3 := by
  apply le_antisymm
  · exact multiRadioNumber_le_iff.mpr ⟨fun i ↦ if i.val % 2 = 0 then {0, 2} else {1, 3},
      isMultiRadioLabeling_cycleGraph_four_two_one, by decide⟩
  · obtain ⟨ℓ, hℓ, hle⟩ := (cycleGraph 4).exists_optimal_isMultiRadioLabeling 2 1
    have h01 := hℓ.isFinsetPairSeparated_of_edist_le (d := 1) (by decide)
      (edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 0 1)).le
    have hsub : ℓ 0 ∪ ℓ 1 ⊆ Finset.range ((cycleGraph 4).multiRadioNumber 2 1 + 1) := fun c hc ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_union.mp hc).elim (hle 0 c) (hle 1 c)))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Nat.disjoint_of_isFinsetPairSeparated le_rfl h01),
      hℓ.card_eq 0, hℓ.card_eq 1, Finset.card_range] at hcard; omega

/-- Exact `1`-radio number of `cycleGraph 4`: `(cycleGraph 4).radioNumber 1 = 1`. -/
theorem radioNumber_cycleGraph_four_one : (cycleGraph 4).radioNumber 1 = 1 := by
  apply le_antisymm
  · refine radioNumber_le_iff.mpr ⟨fun i ↦ i.val % 2, ?_, by decide⟩
    refine isRadioLabeling_iff.mpr fun x y hxy ↦ ?_
    by_cases hadj : (cycleGraph 4).Adj x y
    · rw [edist_eq_one_iff_adj.mpr hadj]
      have hdiff : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
          1 ≤ Int.natAbs (((a.val % 2 : ℕ) : ℤ) - (b.val % 2 : ℕ)) := by decide
      exact_mod_cast Nat.add_le_add_left (hdiff x y hadj) 1
    · exact (two_le_edist_of_ne_not_adj hxy hadj).trans le_self_add
  · obtain ⟨f, hf, hle⟩ := (cycleGraph 4).exists_optimal_isRadioLabeling 1
    have hsep := isRadioLabeling_iff.mp hf (by decide : (0 : Fin 4) ≠ 1)
    rw [edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 0 1)] at hsep
    have hnat : 2 ≤ 1 + Int.natAbs ((f 0 : ℤ) - f 1) := by exact_mod_cast hsep
    have := hle 0; have := hle 1; omega

end Witnesses

end SimpleGraph
