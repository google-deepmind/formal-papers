module

public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Semilattice.Congruence
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Join-Semilattice Breadth, Ditor's Cardinality Theorem, and Cofinality-Directedness

This module develops join-semilattice breadth (`Order.HasBreadthLE`, `Order.HasBreadth`) without
requiring a bottom element, establishes its finite-subset and low-breadth characterizations,
proves Ditor's 1984 cardinality bound theorem for proper ideals and whole join-semilattices of
breadth at most $n + 1$, and deduces cofinality-directedness (`κ.ord.cof`) for join-semilattices
attaining Ditor's upper bound `(Order.succ)^[n] κ`.

## Main declarations

- `Order.HasBreadthLE`, `Order.HasBreadth`, `Order.HasBreadthLE.mono`, `Order.HasBreadth.eq`,
  `OrderIso.hasBreadthLE_iff`, `OrderIso.hasBreadth_iff`, `Order.HasBreadthLE.of_surjective_supHom`,
  `Order.HasBreadthLE.quotient`, `Order.HasBreadthLE.prod`: join-semilattice breadth at most $n$
  and exact breadth $n$, monotonicity, uniqueness, invariance across `OrderIso`, preservation under
  surjective join-homomorphisms and congruence quotients, and subadditivity on products.
- `Order.hasBreadthLE_zero_iff`, `Order.hasBreadthLE_succ_iff`,
  `Order.hasBreadthLE_one_iff_isTotal`, `Order.hasBreadth_one_iff`,
  `Order.hasBreadthLE_iff_forall_card_eq_succ`, `Order.hasBreadthLE_succ_iff_forall_card_eq`:
  characterizations of breadth $\le 0$ (`Subsingleton`), breadth $\le n + 1$ via nonempty
  `Finset.sup'`, breadth $\le 1$ (`Std.Total`), and $(n + 1)$-element subset reductions.
- `Order.hasBreadth_fin_two`, `Order.hasBreadth_nat`, `Order.hasBreadth_bool_prod_bool`,
  `Order.hasBreadth_modularM_fin_three`: concrete `[Nontrivial]` witnesses of exact breadth $1$ and
  $2$.
- `Order.HasBreadthLE.card_ideal_lt_iterate_succ`, `Order.HasBreadthLE.card_le_iterate_succ`,
  `Order.HasBreadthLE.hasBreadth_of_card_eq`,
  `Order.HasBreadthLE.exists_upperBound_of_card_lt_cof`: Ditor's cardinality bounds on proper ideals
  and join-semilattices, exact breadth at maximum cardinality, and `κ.ord.cof`-directedness at
  maximum cardinality.

## References

* Lorenzo Notaro, *Ladders and Squares*, arXiv:2505.00414 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BreadthFoundations

namespace Order

/-- A join-semilattice `P` (not necessarily having a bottom element) has breadth at most `n` if
every nonempty finite subset `X : Finset P` admits a subset `Y ⊆ X` with `Y.card ≤ n` whose least
upper bound in `P` is `X.sup' hX id`. -/
def HasBreadthLE (P : Type*) [SemilatticeSup P] (n : ℕ) : Prop :=
  ∀ (X : Finset P) (hX : X.Nonempty),
    ∃ Y ⊆ X, Y.card ≤ n ∧ IsLUB (Y : Set P) (X.sup' hX id)

/-- Definitional unfolding of `Order.HasBreadthLE`. -/
lemma hasBreadthLE_def (P : Type*) [SemilatticeSup P] (n : ℕ) :
    HasBreadthLE P n =
      ∀ (X : Finset P) (hX : X.Nonempty),
        ∃ Y ⊆ X, Y.card ≤ n ∧ IsLUB (Y : Set P) (X.sup' hX id) := rfl

/-- Explicit criterion for `Order.HasBreadthLE P n`. -/
@[simp, grind =]
lemma hasBreadthLE_iff {P : Type*} [SemilatticeSup P] {n : ℕ} :
    HasBreadthLE P n ↔
      ∀ (X : Finset P) (hX : X.Nonempty),
        ∃ Y ⊆ X, Y.card ≤ n ∧ IsLUB (Y : Set P) (X.sup' hX id) := Iff.rfl

/-- A join-semilattice `P` has exact breadth `n` if it has breadth at most `n` and does not have
breadth at most `m` for any `m < n`. -/
def HasBreadth (P : Type*) [SemilatticeSup P] (n : ℕ) : Prop :=
  HasBreadthLE P n ∧ ∀ m < n, ¬ HasBreadthLE P m

/-- Definitional unfolding of `Order.HasBreadth`. -/
lemma hasBreadth_def (P : Type*) [SemilatticeSup P] (n : ℕ) :
    HasBreadth P n = (HasBreadthLE P n ∧ ∀ m < n, ¬ HasBreadthLE P m) := rfl

/-- Explicit criterion for `Order.HasBreadth P n`. -/
@[simp, grind =]
lemma hasBreadth_iff {P : Type*} [SemilatticeSup P] {n : ℕ} :
    HasBreadth P n ↔ HasBreadthLE P n ∧ ∀ m < n, ¬ HasBreadthLE P m := Iff.rfl

/-- Monotonicity of `Order.HasBreadthLE` in the breadth bound `n`. -/
theorem HasBreadthLE.mono {P : Type*} [SemilatticeSup P] {m n : ℕ}
    (h : HasBreadthLE P m) (hmn : m ≤ n) : HasBreadthLE P n :=
  fun X hX ↦ let ⟨Y, hYX, hcard, hlub⟩ := h X hX; ⟨Y, hYX, hcard.trans hmn, hlub⟩

/-- Exact breadth of a join-semilattice is unique whenever it exists. -/
theorem HasBreadth.eq {P : Type*} [SemilatticeSup P] {m n : ℕ}
    (hm : HasBreadth P m) (hn : HasBreadth P n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (hn.2 m hlt hm.1).elim
  · rfl
  · exact (hm.2 n hgt hn.1).elim

/-- A join-semilattice `P` has breadth at most `0` if and only if `Subsingleton P`. -/
theorem hasBreadthLE_zero_iff {P : Type*} [SemilatticeSup P] :
    HasBreadthLE P 0 ↔ Subsingleton P := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ X hX ↦ ?_⟩
  · classical
    have hX : ({a, b} : Finset P).Nonempty := ⟨a, by simp⟩
    obtain ⟨Y, _, hcard, hlub⟩ := h {a, b} hX
    rw [Nat.le_zero, Finset.card_eq_zero] at hcard
    subst hcard
    have hleast : ∀ z : P, ({a, b} : Finset P).sup' hX id ≤ z :=
      fun z ↦ hlub.2 (by simp [upperBounds])
    have ha : a = ({a, b} : Finset P).sup' hX id :=
      le_antisymm (Finset.le_sup' (f := id) (by simp)) (hleast a)
    have hb : b = ({a, b} : Finset P).sup' hX id :=
      le_antisymm (Finset.le_sup' (f := id) (by simp)) (hleast b)
    exact ha.trans hb.symm
  · refine ⟨∅, Finset.empty_subset X, le_rfl, ⟨by simp [upperBounds], fun z _ ↦ ?_⟩⟩
    exact (Subsingleton.elim _ z).le

/-- For `n + 1`, `Order.HasBreadthLE P (n + 1)` is equivalent to every nonempty finite `X` admitting
a nonempty subset `Y ⊆ X` of cardinality `≤ n + 1` with `Y.sup' hY id = X.sup' hX id`. -/
theorem hasBreadthLE_succ_iff {P : Type*} [SemilatticeSup P] {n : ℕ} :
    HasBreadthLE P (n + 1) ↔
      ∀ (X : Finset P) (hX : X.Nonempty),
        ∃ (Y : Finset P) (hY : Y.Nonempty),
          Y ⊆ X ∧ Y.card ≤ n + 1 ∧ Y.sup' hY id = X.sup' hX id := by
  rw [hasBreadthLE_iff]
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨Y, hYX, hcard, hlub⟩ := h X hX
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · have ⟨x₀, hx₀⟩ := hX
      have hx₀_eq : ({x₀} : Finset P).sup' (Finset.singleton_nonempty x₀) id = X.sup' hX id := by
        rw [Finset.sup'_singleton, id]
        exact le_antisymm (Finset.le_sup' (f := id) hx₀) (hlub.2 (by simp [upperBounds]))
      exact ⟨{x₀}, Finset.singleton_nonempty x₀, Finset.singleton_subset_iff.mpr hx₀,
        by simp, hx₀_eq⟩
    · exact ⟨Y, hY, hYX, hcard, (Finset.isLUB_sup' hY).unique hlub⟩
  · obtain ⟨Y, hY, hYX, hcard, heq⟩ := h X hX
    exact ⟨Y, hYX, hcard, heq ▸ Finset.isLUB_sup' hY⟩

/-- Breadth at most `n` is preserved under surjective join-semilattice homomorphisms. -/
theorem HasBreadthLE.of_surjective_supHom {P Q F : Type*} [SemilatticeSup P] [SemilatticeSup Q]
    [FunLike F P Q] [SupHomClass F P Q] {n : ℕ} (h : HasBreadthLE P n) (f : F)
    (hf : Function.Surjective f) : HasBreadthLE Q n := by
  rcases n with _ | m
  · have hsub : Subsingleton P := hasBreadthLE_zero_iff.mp h
    have hsubQ : Subsingleton Q := hf.subsingleton
    exact hasBreadthLE_zero_iff.mpr hsubQ
  · rw [hasBreadthLE_succ_iff] at h ⊢
    intro X hX
    classical
    let g : Q → P := Function.surjInv hf
    have hfg : ∀ q : Q, f (g q) = q := Function.surjInv_eq hf
    obtain ⟨Y', hY', hY'X, hcard, heq⟩ := h (X.image g) (hX.image g)
    refine ⟨Y'.image f, hY'.image f, ?_, Finset.card_image_le.trans hcard, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp (hY'X hp)
      rwa [hfg]
    · calc (Y'.image f).sup' (hY'.image f) id
          = Y'.sup' hY' (id ∘ f) := Finset.sup'_image _ _
        _ = f (Y'.sup' hY' id) := (map_finset_sup' f hY' id).symm
        _ = f ((X.image g).sup' (hX.image g) id) := by rw [heq]
        _ = (X.image g).sup' (hX.image g) (f ∘ id) := map_finset_sup' f _ id
        _ = X.sup' hX ((f ∘ id) ∘ g) := Finset.sup'_image _ _
        _ = X.sup' hX id := Finset.sup'_congr hX rfl fun q _ ↦ hfg q

/-- Quotients of a join-semilattice of breadth at most `n` have breadth at most `n`. -/
theorem HasBreadthLE.quotient {P : Type*} [SemilatticeSup P] {n : ℕ}
    (h : HasBreadthLE P n) (c : SupCon P) : HasBreadthLE c.Quotient n :=
  h.of_surjective_supHom c.mkHom (fun q ↦ by
    obtain ⟨x, rfl⟩ := c.mkQuotient_surjective q
    exact ⟨x, c.mkHom_apply x⟩)

end Order

/-- `Order.HasBreadthLE` is invariant across order isomorphisms. -/
theorem OrderIso.hasBreadthLE_iff {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q]
    (e : P ≃o Q) {n : ℕ} : Order.HasBreadthLE P n ↔ Order.HasBreadthLE Q n :=
  ⟨fun h ↦ h.of_surjective_supHom e e.surjective,
    fun h ↦ h.of_surjective_supHom e.symm e.symm.surjective⟩

/-- `Order.HasBreadth` is invariant across order isomorphisms. -/
theorem OrderIso.hasBreadth_iff {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q]
    (e : P ≃o Q) {n : ℕ} : Order.HasBreadth P n ↔ Order.HasBreadth Q n := by
  simp only [Order.hasBreadth_iff, e.hasBreadthLE_iff]

namespace Order

private lemma sup'_attach_eq {α β : Type*} [SemilatticeSup β] {s : Finset α}
    (hs : s.Nonempty) (f : α → β) :
    s.attach.sup' hs.attach (fun x ↦ f x.val) = s.sup' hs f :=
  eq_of_forall_ge_iff fun u ↦ by simp

/-- Product subadditivity of join-semilattice breadth: if `P` has breadth at most `m` and `Q` has
breadth at most `n`, then `P × Q` has breadth at most `m + n`. -/
theorem HasBreadthLE.prod {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q] {m n : ℕ}
    (hm : HasBreadthLE P m) (hn : HasBreadthLE Q n) : HasBreadthLE (P × Q) (m + n) := by
  rcases m with _ | m
  · have : Subsingleton P := hasBreadthLE_zero_iff.mp hm
    rcases _root_.isEmpty_or_nonempty P with hE | hP
    · have : Subsingleton (P × Q) := inferInstance
      exact (hasBreadthLE_zero_iff.mpr this).mono (Nat.zero_le _)
    · obtain ⟨p₀⟩ := hP
      let e : Q ≃o P × Q :=
        { toFun := fun q ↦ (p₀, q)
          invFun := Prod.snd
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨p, _⟩ ↦ Prod.ext (Subsingleton.elim p₀ p) rfl
          map_rel_iff' := by simp }
      simpa using (e.hasBreadthLE_iff (n := n)).mp hn
  · rcases n with _ | n
    · have : Subsingleton Q := hasBreadthLE_zero_iff.mp hn
      rcases _root_.isEmpty_or_nonempty Q with hE | hQ
      · have : Subsingleton (P × Q) := inferInstance
        exact (hasBreadthLE_zero_iff.mpr this).mono (Nat.zero_le _)
      · obtain ⟨q₀⟩ := hQ
        let e : P ≃o P × Q :=
          { toFun := fun p ↦ (p, q₀)
            invFun := Prod.fst
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, q⟩ ↦ Prod.ext rfl (Subsingleton.elim q₀ q)
            map_rel_iff' := by simp }
        exact (e.hasBreadthLE_iff (n := m + 1)).mp hm
    · rw [hasBreadthLE_succ_iff] at hm hn
      have hmn : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      rw [hmn, hasBreadthLE_succ_iff]
      intro X hX
      classical
      let fstHom : SupHom (P × Q) P := ⟨Prod.fst, fun _ _ ↦ rfl⟩
      let sndHom : SupHom (P × Q) Q := ⟨Prod.snd, fun _ _ ↦ rfl⟩
      obtain ⟨Y₁, hY₁, hY₁X, hY₁card, hY₁sup⟩ := hm (X.image Prod.fst) (hX.image Prod.fst)
      obtain ⟨Y₂, hY₂, hY₂X, hY₂card, hY₂sup⟩ := hn (X.image Prod.snd) (hX.image Prod.snd)
      have hlift₁ : ∀ a ∈ Y₁, ∃ u ∈ X, u.1 = a :=
        fun a ha ↦ Finset.mem_image.mp (hY₁X ha)
      have hlift₂ : ∀ b ∈ Y₂, ∃ v ∈ X, v.2 = b :=
        fun b hb ↦ Finset.mem_image.mp (hY₂X hb)
      let U₁ : Finset (P × Q) := Y₁.attach.image fun a ↦ (hlift₁ a.val a.property).choose
      let U₂ : Finset (P × Q) := Y₂.attach.image fun b ↦ (hlift₂ b.val b.property).choose
      have hU₁ : U₁.Nonempty := hY₁.attach.image _
      have hU₂ : U₂.Nonempty := hY₂.attach.image _
      have hU₁X : U₁ ⊆ X := by
        intro u hu
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        exact (hlift₁ a.val a.property).choose_spec.1
      have hU₂X : U₂ ⊆ X := by
        intro v hv
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
        exact (hlift₂ b.val b.property).choose_spec.1
      refine ⟨U₁ ∪ U₂, hU₁.mono Finset.subset_union_left, Finset.union_subset hU₁X hU₂X, ?_, ?_⟩
      · calc (U₁ ∪ U₂).card ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
          _ ≤ Y₁.attach.card + Y₂.attach.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = Y₁.card + Y₂.card := by rw [Finset.card_attach, Finset.card_attach]
          _ ≤ (m + 1) + (n + 1) := Nat.add_le_add hY₁card hY₂card
          _ = (m + n + 1) + 1 := hmn
      · refine Prod.ext ?_ ?_
        · have h1 : (U₁.sup' hU₁ id).1 = (X.sup' hX id).1 := by
            calc (U₁.sup' hU₁ id).1 = fstHom (U₁.sup' hU₁ id) := rfl
              _ = U₁.sup' hU₁ Prod.fst := map_finset_sup' fstHom hU₁ id
              _ = Y₁.attach.sup' hY₁.attach (fun a ↦ ((hlift₁ a.val a.property).choose).1) :=
                Finset.sup'_image _ _
              _ = Y₁.attach.sup' hY₁.attach Subtype.val :=
                Finset.sup'_congr hY₁.attach rfl fun a _ ↦ (hlift₁ a.val a.property).choose_spec.2
              _ = Y₁.sup' hY₁ id := sup'_attach_eq hY₁ id
              _ = (X.image Prod.fst).sup' (hX.image Prod.fst) id := hY₁sup
              _ = X.sup' hX Prod.fst := Finset.sup'_image _ _
              _ = (X.sup' hX id).1 := (map_finset_sup' fstHom hX id).symm
          rw [Finset.sup'_union hU₁ hU₂ id, Prod.fst_sup, h1, sup_eq_left]
          have hle : U₂.sup' hU₂ id ≤ X.sup' hX id :=
            Finset.sup'_le hU₂ id fun v hv ↦ Finset.le_sup' (f := id) (hU₂X hv)
          exact hle.1
        · have h2 : (U₂.sup' hU₂ id).2 = (X.sup' hX id).2 := by
            calc (U₂.sup' hU₂ id).2 = sndHom (U₂.sup' hU₂ id) := rfl
              _ = U₂.sup' hU₂ Prod.snd := map_finset_sup' sndHom hU₂ id
              _ = Y₂.attach.sup' hY₂.attach (fun b ↦ ((hlift₂ b.val b.property).choose).2) :=
                Finset.sup'_image _ _
              _ = Y₂.attach.sup' hY₂.attach Subtype.val :=
                Finset.sup'_congr hY₂.attach rfl fun b _ ↦ (hlift₂ b.val b.property).choose_spec.2
              _ = Y₂.sup' hY₂ id := sup'_attach_eq hY₂ id
              _ = (X.image Prod.snd).sup' (hX.image Prod.snd) id := hY₂sup
              _ = X.sup' hX Prod.snd := Finset.sup'_image _ _
              _ = (X.sup' hX id).2 := (map_finset_sup' sndHom hX id).symm
          rw [Finset.sup'_union hU₁ hU₂ id, Prod.snd_sup, h2, sup_eq_right]
          have hle : U₁.sup' hU₁ id ≤ X.sup' hX id :=
            Finset.sup'_le hU₁ id fun u hu ↦ Finset.le_sup' (f := id) (hU₁X hu)
          exact hle.2

/-- A join-semilattice `P` has breadth at most `1` if and only if its order is total
(`Std.Total (α := P) (· ≤ ·)`). -/
theorem hasBreadthLE_one_iff_isTotal {P : Type*} [SemilatticeSup P] :
    HasBreadthLE P 1 ↔ Std.Total (α := P) (· ≤ ·) := by
  rw [hasBreadthLE_succ_iff]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun h X hX ↦ ?_⟩
  · classical
    have hX : ({a, b} : Finset P).Nonempty := ⟨a, by simp⟩
    obtain ⟨Y, hY, hYX, hcard, heq⟩ := h {a, b} hX
    have hY1 : Y.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hY)
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hY1
    have hy : y ∈ ({a, b} : Finset P) := hYX (Finset.mem_singleton_self y)
    have hsup : ({a, b} : Finset P).sup' hX id = a ⊔ b := by
      refine le_antisymm (Finset.sup'_le hX id ?_) (sup_le ?_ ?_)
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_sup_left
        · rw [Finset.mem_singleton.mp hz']
          exact le_sup_right
      · exact Finset.le_sup' (f := id) (by simp)
      · exact Finset.le_sup' (f := id) (by simp)
    rw [Finset.sup'_singleton, id, hsup] at heq
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Or.inr (le_sup_right.trans_eq heq.symm)
    · rw [Finset.mem_singleton.mp hy'] at heq
      exact Or.inl (le_sup_left.trans_eq heq.symm)
  · induction hX using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact ⟨{a}, Finset.singleton_nonempty a, Finset.Subset.rfl, by simp, rfl⟩
    | cons a s has hs ih =>
      obtain ⟨Y, hY, hYs, hcard, heq⟩ := ih
      have hY1 : Y.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hY)
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hY1
      rw [Finset.sup'_singleton, id] at heq
      rcases h.total a y with hay | hya
      · refine ⟨{y}, Finset.singleton_nonempty y, Finset.singleton_subset_iff.mpr
          (Finset.mem_cons_of_mem (Finset.singleton_subset_iff.mp hYs)), by simp, ?_⟩
        rw [Finset.sup'_singleton, Finset.sup'_cons hs, ← heq, id_eq, id_eq,
          sup_eq_right.mpr hay]
      · refine ⟨{a}, Finset.singleton_nonempty a,
          Finset.singleton_subset_iff.mpr (Finset.mem_cons_self a s), by simp, ?_⟩
        rw [Finset.sup'_singleton, Finset.sup'_cons hs, ← heq, id_eq,
          sup_eq_left.mpr hya]

/-- On a nontrivial join-semilattice `P`, exact breadth `1` is equivalent to totality of
`(· ≤ ·)`. -/
theorem hasBreadth_one_iff {P : Type*} [SemilatticeSup P] [Nontrivial P] :
    HasBreadth P 1 ↔ Std.Total (α := P) (· ≤ ·) := by
  rw [hasBreadth_iff, hasBreadthLE_one_iff_isTotal]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm ↦ ?_⟩⟩
  rw [Nat.lt_one_iff.mp hm, hasBreadthLE_zero_iff]
  exact not_subsingleton P

/-- `(n + 1)`-element subset characterization of join-semilattice breadth: `Order.HasBreadthLE P n`
holds if and only if every `(n + 1)`-element subset `X : Finset P` contains an `n`-element subset
`Y ⊆ X` whose least upper bound in `P` is `X.sup' _ id`. -/
theorem hasBreadthLE_iff_forall_card_eq_succ {P : Type*} [SemilatticeSup P] {n : ℕ} :
    HasBreadthLE P n ↔
      ∀ (X : Finset P) (hX : X.card = n + 1),
        ∃ Y ⊆ X, Y.card = n ∧
          IsLUB (Y : Set P) (X.sup' (Finset.card_pos.mp (hX ▸ Nat.succ_pos n)) id) := by
  refine ⟨fun h X hX ↦ ?_, fun h ↦ ?_⟩
  · have hXne : X.Nonempty := Finset.card_pos.mp (hX ▸ Nat.succ_pos n)
    obtain ⟨Y₀, hY₀X, hY₀card, hlub₀⟩ := h X hXne
    obtain ⟨Y, hY₀Y, hYX, hYcard⟩ :=
      Finset.exists_subsuperset_card_eq hY₀X hY₀card (hX ▸ Nat.le_succ n)
    refine ⟨Y, hYX, hYcard, ⟨fun y hy ↦ Finset.le_sup' (f := id) (hYX hy), fun z hz ↦ ?_⟩⟩
    exact hlub₀.2 fun y hy ↦ hz (hY₀Y hy)
  · rcases n with _ | m
    · rw [hasBreadthLE_zero_iff]
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨Y₁, _, hY₁, hlub₁⟩ := h {a} (Finset.card_singleton a)
      obtain ⟨Y₂, _, hY₂, hlub₂⟩ := h {b} (Finset.card_singleton b)
      rw [Finset.card_eq_zero] at hY₁ hY₂
      subst hY₁; subst hY₂
      rw [Finset.sup'_singleton, id] at hlub₁ hlub₂
      exact le_antisymm (hlub₁.2 (by simp [upperBounds])) (hlub₂.2 (by simp [upperBounds]))
    · rw [hasBreadthLE_iff]
      suffices h_ind : ∀ (k : ℕ) (X : Finset P), X.card = k → ∀ (hX : X.Nonempty),
          ∃ Y ⊆ X, Y.card ≤ m + 1 ∧ IsLUB (Y : Set P) (X.sup' hX id) from
        fun X hX ↦ h_ind X.card X rfl hX
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro X hXcard hX
        by_cases hle : k ≤ m + 1
        · exact ⟨X, Finset.Subset.rfl, hXcard ▸ hle, Finset.isLUB_sup' hX⟩
        · push Not at hle
          classical
          obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq (hXcard ▸ hle)
          obtain ⟨T, hTS, hTcard, hTlub⟩ := h S hScard
          have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ Nat.succ_pos (m + 1))
          have hST_lt : (S \ T).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTS, hScard, hTcard]
            omega
          obtain ⟨x, hx⟩ := hST_lt
          obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
          have hxX : x ∈ X := hSX hxS
          let X' := X.erase x
          have hX'card : X'.card = k - 1 := by
            rw [Finset.card_erase_of_mem hxX, hXcard]
          have hX'ne : X'.Nonempty := by
            rw [← Finset.card_pos, hX'card]
            omega
          have hTX' : T ⊆ X' := fun t ht ↦
            Finset.mem_erase.mpr ⟨fun htx ↦ hxT (htx ▸ ht), hSX (hTS ht)⟩
          have hsup_eq : X'.sup' hX'ne id = X.sup' hX id := by
            refine le_antisymm
              (Finset.sup'_le hX'ne id fun z hz ↦
                Finset.le_sup' (f := id) (Finset.erase_subset x X hz))
              (Finset.sup'_le hX id fun z hz ↦ ?_)
            by_cases hzx : z = x
            · subst hzx
              have hS_le : S.sup' hSne id ≤ X'.sup' hX'ne id :=
                hTlub.2 fun t ht ↦ Finset.le_sup' (f := id) (hTX' ht)
              exact (Finset.le_sup' (f := id) hxS).trans hS_le
            · exact Finset.le_sup' (f := id) (Finset.mem_erase.mpr ⟨hzx, hz⟩)
          obtain ⟨Y, hYX', hYcard, hYlub⟩ := ih (k - 1) (by omega) X' hX'card hX'ne
          exact ⟨Y, hYX'.trans (Finset.erase_subset x X), hYcard, hsup_eq ▸ hYlub⟩

/-- Nonempty-join `(n + 2)`-subset characterization of `Order.HasBreadthLE P (n + 1)`. -/
theorem hasBreadthLE_succ_iff_forall_card_eq {P : Type*} [SemilatticeSup P] {n : ℕ} :
    HasBreadthLE P (n + 1) ↔
      ∀ (X : Finset P) (hX : X.card = n + 2),
        ∃ (Y : Finset P) (hY : Y.Nonempty),
          Y ⊆ X ∧ Y.card = n + 1 ∧
            Y.sup' hY id = X.sup' (Finset.card_pos.mp (hX ▸ Nat.succ_pos (n + 1))) id := by
  rw [hasBreadthLE_iff_forall_card_eq_succ]
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨Y, hYX, hYcard, hlub⟩ := h X hX
    have hYne : Y.Nonempty := Finset.card_pos.mp (hYcard ▸ Nat.succ_pos n)
    exact ⟨Y, hYne, hYX, hYcard, (Finset.isLUB_sup' hYne).unique hlub⟩
  · obtain ⟨Y, hYne, hYX, hYcard, heq⟩ := h X hX
    exact ⟨Y, hYX, hYcard, heq ▸ Finset.isLUB_sup' hYne⟩

/-- Non-tautology witness: `Fin 2` does not have breadth at most `0`. -/
theorem not_hasBreadthLE_fin_two_zero : ¬ HasBreadthLE (Fin 2) 0 := by
  rw [hasBreadthLE_zero_iff]
  exact not_subsingleton (Fin 2)

/-- Positive witness: `Fin 2` has exact breadth `1`. -/
theorem hasBreadth_fin_two : HasBreadth (Fin 2) 1 :=
  hasBreadth_one_iff.mpr inferInstance

/-- Non-tautology witness: `ℕ` does not have breadth at most `0`. -/
theorem not_hasBreadthLE_nat_zero : ¬ HasBreadthLE ℕ 0 := by
  rw [hasBreadthLE_zero_iff]
  exact not_subsingleton ℕ

/-- Positive witness: `ℕ` has exact breadth `1`. -/
theorem hasBreadth_nat : HasBreadth ℕ 1 :=
  hasBreadth_one_iff.mpr inferInstance

/-- Non-tautology witness: `Bool × Bool` does not have breadth at most `1`. -/
theorem not_hasBreadthLE_bool_prod_bool_one : ¬ HasBreadthLE (Bool × Bool) 1 := by
  rw [hasBreadthLE_one_iff_isTotal]
  intro h
  rcases h.total (true, false) (false, true) with hle | hle <;> revert hle <;> decide

/-- Positive witness: `Bool × Bool` has exact breadth `2`. -/
theorem hasBreadth_bool_prod_bool : HasBreadth (Bool × Bool) 2 := by
  have hbBool : HasBreadthLE Bool 1 := hasBreadthLE_one_iff_isTotal.mpr inferInstance
  refine ⟨hbBool.prod hbBool, fun m hm ↦ ?_⟩
  intro hm_le
  exact not_hasBreadthLE_bool_prod_bool_one (hm_le.mono (Nat.le_of_lt_succ hm))

/-- Non-tautology witness: `ModularM (Fin 3)` ($\mathcal{M}_3$) does not have breadth at most
`1`. -/
theorem not_hasBreadthLE_modularM_fin_three_one : ¬ HasBreadthLE (ModularM (Fin 3)) 1 := by
  rw [hasBreadthLE_one_iff_isTotal]
  intro h
  rcases h.total (.atom 0) (.atom 1) with hle | hle
  · rcases ModularM.le_def.mp hle with h₁ | h₂ | h₃
    · cases h₁
    · cases h₂
    · exact absurd h₃ (by decide)
  · rcases ModularM.le_def.mp hle with h₁ | h₂ | h₃
    · cases h₁
    · cases h₂
    · exact absurd h₃ (by decide)

/-- Positive witness: `ModularM (Fin 3)` ($\mathcal{M}_3$) has exact breadth `2`. -/
theorem hasBreadth_modularM_fin_three : HasBreadth (ModularM (Fin 3)) 2 := by
  refine ⟨hasBreadthLE_succ_iff.mpr fun X hX ↦ ?_, fun m hm hm_le ↦
    not_hasBreadthLE_modularM_fin_three_one (hm_le.mono (Nat.le_of_lt_succ hm))⟩
  by_cases hs : X.sup' hX id ∈ X
  · exact ⟨{X.sup' hX id}, Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hs,
      by simp, by simp⟩
  · rcases hsup : X.sup' hX id with _ | i | _
    · have ⟨x₀, hx₀⟩ := hX
      have hx₀_le : x₀ ≤ .bot := hsup ▸ Finset.le_sup' (f := id) hx₀
      rcases ModularM.le_def.mp hx₀_le with rfl | htop | rfl
      · exact (hs (hsup.symm ▸ hx₀)).elim
      · cases htop
      · exact (hs (hsup.symm ▸ hx₀)).elim
    · have hex : ∃ x ∈ X, x ≠ .bot := by
        by_contra! hall
        have hbot : X.sup' hX id ≤ .bot :=
          Finset.sup'_le hX id fun x hx ↦ by simp [hall x hx]
        rw [hsup, ModularM.le_def] at hbot
        rcases hbot with h | h | h <;> cases h
      obtain ⟨x, hx, hxbot⟩ := hex
      have hxi : x ≤ .atom i := hsup ▸ Finset.le_sup' (f := id) hx
      rcases ModularM.le_def.mp hxi with rfl | htop | rfl
      · exact (hxbot rfl).elim
      · cases htop
      · exact (hs (hsup.symm ▸ hx)).elim
    · have hex1 : ∃ i : Fin 3, ModularM.atom i ∈ X := by
        by_contra! hno
        have hall_bot : ∀ x ∈ X, x = .bot := by
          intro x hx
          rcases x with _ | j | _
          · rfl
          · exact (hno j hx).elim
          · exact (hs (hsup.symm ▸ hx)).elim
        have hbot : X.sup' hX id ≤ .bot :=
          Finset.sup'_le hX id fun x hx ↦ by simp [hall_bot x hx]
        rw [hsup, ModularM.le_def] at hbot
        rcases hbot with h | h | h <;> cases h
      obtain ⟨i, hi⟩ := hex1
      have hex2 : ∃ j : Fin 3, j ≠ i ∧ ModularM.atom j ∈ X := by
        by_contra! hno
        have hle_i : X.sup' hX id ≤ .atom i := by
          refine Finset.sup'_le hX id fun x hx ↦ ?_
          rcases x with _ | j | _
          · exact ModularM.le_def.mpr (Or.inl rfl)
          · by_cases hji : j = i
            · subst hji; exact le_rfl
            · exact (hno j hji hx).elim
          · exact (hs (hsup.symm ▸ hx)).elim
        rw [hsup, ModularM.le_def] at hle_i
        rcases hle_i with h | h | h <;> cases h
      obtain ⟨j, hji, hj⟩ := hex2
      have hYne : ({ModularM.atom i, ModularM.atom j} : Finset (ModularM (Fin 3))).Nonempty :=
        ⟨.atom i, by simp⟩
      refine ⟨{.atom i, .atom j}, hYne, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hi
        · rw [Finset.mem_singleton.mp hz']
          exact hj
      · exact Finset.card_insert_le _ _
      · rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, id, id,
          ModularM.atom_sup_atom_of_ne hji.symm]

end Order

end BreadthFoundations

section DitorAndDirectedness

open Cardinal

namespace Order

universe u

private lemma le_iterate_succ (κ : Cardinal.{u}) (n : ℕ) : κ ≤ (Order.succ)^[n] κ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Order.le_succ _)

private lemma iterate_succ_strictMono (κ : Cardinal.{u}) :
    StrictMono (fun n : ℕ ↦ (Order.succ)^[n] κ) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact Order.lt_succ _

private lemma card_le_of_proper_ideal_lt {P : Type u} [SemilatticeSup P]
    {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ ≤ μ)
    (hIic : ∀ p : P, #(Set.Iic p) < κ)
    (hproper : ∀ I : Order.Ideal P, I.IsProper → #(I : Set P) < μ) :
    #P ≤ μ := by
  by_contra! hlt
  have hμ : ℵ₀ ≤ μ := hκ.trans hκμ
  obtain ⟨S, hScard⟩ := Cardinal.le_mk_iff_exists_set.mp hlt.le
  have hSne : S.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hScard]
    exact (Cardinal.aleph0_pos.trans_le hμ).ne'
  let I : Order.Ideal P := Order.Ideal.span S hSne
  let ι := {F : Finset S // F.Nonempty}
  have hI_sub : (I : Set P) ⊆ ⋃ F : ι, Set.Iic (F.val.sup' F.property Subtype.val) := by
    intro x hx
    obtain ⟨F, hF, hxF⟩ := Order.Ideal.mem_span_iff_finset_subtype.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨F, hF⟩, hxF⟩
  have hS_inf : Infinite S := Cardinal.infinite_iff.mpr (hScard.symm ▸ hμ)
  have hι_le : #ι ≤ μ := by
    calc #ι ≤ #(Finset S) := Cardinal.mk_subtype_le _
      _ = #S := Cardinal.mk_finset_of_infinite S
      _ = μ := hScard
  have hI_le : #(I : Set P) ≤ μ := by
    calc #(I : Set P) ≤ #(⋃ F : ι, Set.Iic (F.val.sup' F.property Subtype.val)) :=
          Cardinal.mk_le_mk_of_subset hI_sub
      _ ≤ Cardinal.sum (fun F : ι ↦ #(Set.Iic (F.val.sup' F.property Subtype.val))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #ι * ⨆ F : ι, #(Set.Iic (F.val.sup' F.property Subtype.val)) :=
          Cardinal.sum_le_mk_mul_iSup _
      _ ≤ μ * μ := mul_le_mul' hι_le (ciSup_le' fun F ↦ (hIic _).le.trans hκμ)
      _ = μ := Cardinal.mul_eq_self hμ
  have hI_proper : I.IsProper := by
    refine ⟨fun huniv ↦ hlt.not_ge ?_⟩
    have : #P = #(I : Set P) := by
      rw [← Cardinal.mk_univ, ← huniv]
    exact this.trans_le hI_le
  have hS_le : μ ≤ #(I : Set P) :=
    hScard ▸ Cardinal.mk_le_mk_of_subset (Order.Ideal.subset_span hSne)
  exact (hproper I hI_proper).not_ge hS_le

private lemma ditor_subsemilattice_breadth {P : Type u} [SemilatticeSup P] {n : ℕ}
    (hb : HasBreadthLE P (n + 2)) {I : Order.Ideal P} {p₀ : P} (hp₀ : p₀ ∉ I) :
    let S₀ : Set P := {q : P | ∃ x ∈ I, q = x ⊔ p₀}
    let instSupS₀ : SemilatticeSup S₀ :=
      Subtype.semilatticeSup fun {q₁ q₂} ⟨x₁, hx₁, hq₁⟩ ⟨x₂, hx₂, hq₂⟩ ↦
        ⟨x₁ ⊔ x₂, I.sup_mem hx₁ hx₂, by rw [hq₁, hq₂]; ac_rfl⟩
    @HasBreadthLE S₀ instSupS₀ (n + 1) := by
  intro S₀ instSupS₀
  let _ : SemilatticeSup S₀ := instSupS₀
  let valHom : SupHom S₀ P := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  rw [hasBreadthLE_succ_iff]
  intro X hX
  classical
  let w : S₀ → P := fun a ↦ a.property.choose
  have hw_mem : ∀ a : S₀, w a ∈ I := fun a ↦ a.property.choose_spec.1
  have hw_eq : ∀ a : S₀, w a ⊔ p₀ = (a : P) := fun a ↦ a.property.choose_spec.2.symm
  let X' : Finset P := insert p₀ (X.image w)
  have hX' : X'.Nonempty := Finset.insert_nonempty _ _
  have hX'_sup : X'.sup' hX' id = (X.sup' hX id : S₀).val := by
    rw [Finset.sup'_insert (hX.image w), Finset.sup'_image,
      show (X.sup' hX id : S₀).val = valHom (X.sup' hX id) from rfl,
      map_finset_sup' valHom hX id]
    refine eq_of_forall_ge_iff fun z ↦ ?_
    simp only [sup_le_iff, Finset.sup'_le_iff, Function.comp_apply, id_eq]
    change (p₀ ≤ z ∧ ∀ b ∈ X, w b ≤ z) ↔ ∀ a ∈ X, (a : P) ≤ z
    refine ⟨fun ⟨hp₀z, hwz⟩ a ha ↦ ?_, fun haz ↦ ?_⟩
    · rw [← hw_eq a]; exact sup_le (hwz a ha) hp₀z
    · have ⟨a₀, ha₀⟩ := hX
      exact ⟨le_sup_right.trans (hw_eq a₀ ▸ haz a₀ ha₀),
        fun a ha ↦ le_sup_left.trans (hw_eq a ▸ haz a ha)⟩
  obtain ⟨Y', hY', hY'X', hY'card, hY'sup⟩ := (hasBreadthLE_succ_iff.mp hb) X' hX'
  have hp₀_mem : p₀ ∈ Y' := by
    by_contra hp₀Y'
    have hY'_sub : Y' ⊆ X.image w := fun y hy ↦
      (Finset.mem_insert.mp (hY'X' hy)).resolve_left (fun hy_eq ↦ hp₀Y' (hy_eq ▸ hy))
    have hY'_in_I : Y'.sup' hY' id ∈ I := by
      refine Finset.sup'_mem I (fun _ ha _ hb ↦ I.sup_mem ha hb) Y' hY' id fun y hy ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hY'_sub hy)
      exact hw_mem a
    rw [hY'sup] at hY'_in_I
    exact hp₀ (I.lower (Finset.le_sup' (f := id) (Finset.mem_insert_self _ _)) hY'_in_I)
  let Z' : Finset P := Y'.erase p₀
  have hZ'card : Z'.card ≤ n + 1 := by rw [Finset.card_erase_of_mem hp₀_mem]; omega
  have hZ'_sub : Z' ⊆ X.image w := fun z hz ↦ by
    obtain ⟨hz_ne, hzY'⟩ := Finset.mem_erase.mp hz
    exact (Finset.mem_insert.mp (hY'X' hzY')).resolve_left hz_ne
  rcases Z'.eq_empty_or_nonempty with hZ'empty | hZ'
  · have hY'_eq : Y' = {p₀} := by
      rw [← Finset.insert_erase hp₀_mem]; exact congrArg (insert p₀) hZ'empty
    have hsup_p₀ : (X.sup' hX id : S₀).val = p₀ := by rw [← hX'_sup, ← hY'sup]; simp [hY'_eq]
    let a₀ : S₀ := hX.choose
    have ha₀ : a₀ ∈ X := hX.choose_spec
    have ha₀_eq : a₀ = X.sup' hX id := Subtype.ext (le_antisymm
      (Finset.le_sup' (f := id) ha₀) (by rw [hsup_p₀, ← hw_eq a₀]; exact le_sup_right))
    exact ⟨{a₀}, Finset.singleton_nonempty a₀, Finset.singleton_subset_iff.mpr ha₀,
      by simp, by rw [Finset.sup'_singleton, id_eq, ha₀_eq]⟩
  · have hlift : ∀ z ∈ Z', ∃ a ∈ X, w a = z := fun z hz ↦ Finset.mem_image.mp (hZ'_sub hz)
    let Y : Finset S₀ := Z'.attach.image fun z ↦ (hlift z.val z.property).choose
    refine ⟨Y, hZ'.attach.image _, fun a ha ↦ ?_,
      Finset.card_image_le.trans (Finset.card_attach.trans_le hZ'card), Subtype.ext ?_⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha; exact (hlift z.val z.property).choose_spec.1
    · calc (Y.sup' (hZ'.attach.image _) id : S₀).val
          = valHom (Y.sup' (hZ'.attach.image _) id) := rfl
        _ = Y.sup' (hZ'.attach.image _) Subtype.val := map_finset_sup' valHom _ id
        _ = Z'.attach.sup' hZ'.attach (fun z ↦ ((hlift z.val z.property).choose : P)) :=
            Finset.sup'_image _ _
        _ = Z'.attach.sup' hZ'.attach (fun z ↦ z.val ⊔ p₀) :=
            Finset.sup'_congr hZ'.attach rfl fun z _ ↦ by
              rw [← hw_eq, (hlift z.val z.property).choose_spec.2]
        _ = Z'.sup' hZ' (fun z ↦ z ⊔ p₀) := sup'_attach_eq hZ' (fun z ↦ z ⊔ p₀)
        _ = p₀ ⊔ Z'.sup' hZ' id := by
            refine eq_of_forall_ge_iff fun u ↦ ?_
            simp only [Finset.sup'_le_iff, sup_le_iff, id_eq]
            exact ⟨fun h ↦ ⟨(h hZ'.choose hZ'.choose_spec).2, fun z hz ↦ (h z hz).1⟩,
              fun ⟨hp₀u, hzu⟩ z hz ↦ ⟨hzu z hz, hp₀u⟩⟩
        _ = (insert p₀ Z').sup' (Finset.insert_nonempty _ _) id := (Finset.sup'_insert hZ' id).symm
        _ = Y'.sup' hY' id := by congr 1; exact Finset.insert_erase hp₀_mem
        _ = (X.sup' hX id : S₀).val := hY'sup.trans hX'_sup

private theorem ditor_aux {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∀ (n : ℕ) {P : Type u} [SemilatticeSup P],
      HasBreadthLE P (n + 1) → (∀ p : P, #(Set.Iic p) < κ) →
        (∀ I : Order.Ideal P, I.IsProper → #(I : Set P) < (Order.succ)^[n] κ) ∧
          #P ≤ (Order.succ)^[n] κ := by
  intro n
  induction n with
  | zero =>
    intro P _ hb hIic
    simp only [Function.iterate_zero_apply]
    have hproper : ∀ I : Order.Ideal P, I.IsProper → #(I : Set P) < κ := by
      intro I hI
      have htot : Std.Total (α := P) (· ≤ ·) := hasBreadthLE_one_iff_isTotal.mp hb
      obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, p₀ ∉ I := by
        by_contra! hall; exact hI.ne_univ (Set.eq_univ_of_forall hall)
      have hsub : (I : Set P) ⊆ Set.Iic p₀ := fun x hx ↦
        (htot.total x p₀).resolve_right fun hp₀x ↦ hp₀ (I.lower hp₀x hx)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (hIic p₀)
    exact ⟨hproper, card_le_of_proper_ideal_lt hκ le_rfl hIic hproper⟩
  | succ n ih =>
    intro P _ hb hIic
    rw [Function.iterate_succ_apply']
    let μ := (Order.succ)^[n] κ
    have hκμ : κ ≤ μ := le_iterate_succ κ n
    have hμ : ℵ₀ ≤ μ := hκ.trans hκμ
    have hproper : ∀ I : Order.Ideal P, I.IsProper → #(I : Set P) < Order.succ μ := by
      intro I hI
      obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, p₀ ∉ I := by
        by_contra! hall; exact hI.ne_univ (Set.eq_univ_of_forall hall)
      let S₀ : Set P := {q : P | ∃ x ∈ I, q = x ⊔ p₀}
      let instSupS₀ : SemilatticeSup S₀ :=
        Subtype.semilatticeSup fun {q₁ q₂} ⟨x₁, hx₁, hq₁⟩ ⟨x₂, hx₂, hq₂⟩ ↦
          ⟨x₁ ⊔ x₂, I.sup_mem hx₁ hx₂, by rw [hq₁, hq₂]; ac_rfl⟩
      have hS₀_Iic : ∀ s : S₀, #(Set.Iic s) < κ := by
        intro s
        let emb : Set.Iic s → Set.Iic (s : P) := fun a ↦ ⟨a.val.val, a.property⟩
        have hinj : Function.Injective emb :=
          fun a₁ a₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
        exact (Cardinal.mk_le_of_injective hinj).trans_lt (hIic s.val)
      have hS₀_card : #S₀ ≤ μ :=
        (@ih S₀ instSupS₀ (ditor_subsemilattice_breadth hb hp₀) hS₀_Iic).2
      have hI_sub : (I : Set P) ⊆ ⋃ s : S₀, Set.Iic (s : P) := fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x ⊔ p₀, x, hx, rfl⟩, le_sup_left⟩
      have hI_le : #(I : Set P) ≤ μ := by
        calc #(I : Set P) ≤ #(⋃ s : S₀, Set.Iic (s : P)) :=
              Cardinal.mk_le_mk_of_subset hI_sub
          _ ≤ Cardinal.sum (fun s : S₀ ↦ #(Set.Iic (s : P))) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #S₀ * ⨆ s : S₀, #(Set.Iic (s : P)) :=
              Cardinal.sum_le_mk_mul_iSup _
          _ ≤ μ * μ := mul_le_mul' hS₀_card (ciSup_le' fun s ↦ (hIic s.val).le.trans hκμ)
          _ = μ := Cardinal.mul_eq_self hμ
      exact hI_le.trans_lt (Order.lt_succ μ)
    exact ⟨hproper, card_le_of_proper_ideal_lt hκ (hκμ.trans (Order.le_succ μ)) hIic hproper⟩

/-- **Ditor's Cardinality Bound Theorem (Proper Ideals)**: if `P` is a join-semilattice of breadth
at most `n + 1`, `κ` is an infinite cardinal (`ℵ₀ ≤ κ`), and every principal ideal `Set.Iic p` in
`P` has cardinality `< κ`, then every proper ideal `I : Order.Ideal P` (`I.IsProper`) satisfies
`#(I : Set P) < (Order.succ)^[n] κ`. -/
theorem HasBreadthLE.card_ideal_lt_iterate_succ {P : Type u} [SemilatticeSup P]
    {n : ℕ} {κ : Cardinal.{u}} (hb : HasBreadthLE P (n + 1)) (hκ : ℵ₀ ≤ κ)
    (hIic : ∀ p : P, #(Set.Iic p) < κ) {I : Order.Ideal P} (hI : I.IsProper) :
    #(I : Set P) < (Order.succ)^[n] κ :=
  (ditor_aux hκ n hb hIic).1 I hI

/-- **Ditor's Cardinality Bound Theorem**: if `P` is a join-semilattice of breadth at most `n + 1`,
`κ` is an infinite cardinal (`ℵ₀ ≤ κ`), and every principal ideal `Set.Iic p` in `P` has
cardinality `< κ`, then `#P ≤ (Order.succ)^[n] κ`. -/
theorem HasBreadthLE.card_le_iterate_succ {P : Type u} [SemilatticeSup P]
    {n : ℕ} {κ : Cardinal.{u}} (hb : HasBreadthLE P (n + 1)) (hκ : ℵ₀ ≤ κ)
    (hIic : ∀ p : P, #(Set.Iic p) < κ) :
    #P ≤ (Order.succ)^[n] κ :=
  (ditor_aux hκ n hb hIic).2

/-- Any join-semilattice of breadth at most `n + 1` with principal ideals of cardinality `< κ`
(`ℵ₀ ≤ κ`) that attains Ditor's maximum cardinality `(Order.succ)^[n] κ` has exact breadth
`n + 1`. -/
theorem HasBreadthLE.hasBreadth_of_card_eq {P : Type u} [SemilatticeSup P]
    {n : ℕ} {κ : Cardinal.{u}} (hb : HasBreadthLE P (n + 1)) (hκ : ℵ₀ ≤ κ)
    (hIic : ∀ p : P, #(Set.Iic p) < κ) (hcard : #P = (Order.succ)^[n] κ) :
    HasBreadth P (n + 1) := by
  refine ⟨hb, fun m hm hm_le ↦ ?_⟩
  rcases m with _ | k
  · have : Subsingleton P := hasBreadthLE_zero_iff.mp hm_le
    have hle1 : #P ≤ 1 := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.mk_le_one_iff_set_subsingleton.mpr Set.subsingleton_univ
    have hinf : ℵ₀ ≤ #P := hcard ▸ hκ.trans (le_iterate_succ κ n)
    exact not_lt_of_ge (hinf.trans hle1) Cardinal.one_lt_aleph0
  · have hk : k < n := Nat.succ_lt_succ_iff.mp hm
    have hle := hm_le.card_le_iterate_succ hκ hIic
    rw [hcard] at hle
    exact (iterate_succ_strictMono κ hk).not_ge hle

private lemma card_iUnion_lt_of_lt_cof {ι α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hι : #ι < κ.ord.cof) {f : ι → Set α} (hf : ∀ i : ι, #(f i) < κ) :
    #(⋃ i : ι, f i) < κ := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [Cardinal.aleph0_pos.trans_le hκ]
  · calc #(⋃ i : ι, f i) ≤ Cardinal.sum (fun i : ι ↦ #(f i)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #ι * ⨆ i : ι, #(f i) := Cardinal.sum_le_mk_mul_iSup _
      _ < κ := Cardinal.mul_lt_of_lt hκ (hι.trans_le (Ordinal.cof_ord_le κ))
          (Cardinal.iSup_lt_of_lt_cof_ord hι hf)

private lemma span_quotient_not_hasBreadthLE {P : Type u} [SemilatticeSup P]
    {m : ℕ} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hIic : ∀ p : P, #(Set.Iic p) < κ) (hcard : #P = Order.succ ((Order.succ)^[m] κ))
    {A : Set P} (hAne : A.Nonempty) (hA : #A < κ.ord.cof) :
    ¬ HasBreadthLE (Order.Ideal.span A hAne).supCon.Quotient (m + 1) := by
  classical
  let J : Order.Ideal P := Order.Ideal.span A hAne
  let Q := J.supCon.Quotient
  let π : P → Q := J.supCon.mkQuotient
  have hcof_inf : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hκ))
  have hFinsetA : #(Finset A) < κ.ord.cof := by
    by_cases hfin : Finite A
    · have : Fintype A := Fintype.ofFinite A
      exact (mk_lt_aleph0 (Finset A)).trans_le hcof_inf
    · have : Infinite A := not_finite_iff_infinite.mp hfin
      rwa [Cardinal.mk_finset_of_infinite A]
  have hpre_lt : ∀ p : P, #(π ⁻¹' Set.Iic (π p)) < κ := by
    intro p
    rw [Order.Ideal.mkQuotient_preimage_Iic_span hAne p]
    exact card_iUnion_lt_of_lt_cof hκ hFinsetA fun F ↦ hIic _
  have hQ_Iic : ∀ q : Q, #(Set.Iic q) < κ := by
    intro q
    obtain ⟨p, rfl⟩ := J.supCon.mkQuotient_surjective q
    have himg : Set.Iic (π p) = π '' (π ⁻¹' Set.Iic (π p)) :=
      (Set.image_preimage_eq _ J.supCon.mkQuotient_surjective).symm
    rw [himg]
    exact Cardinal.mk_image_le.trans_lt (hpre_lt p)
  have hfib_lt : ∀ q : Q, #(π ⁻¹' {q}) < κ := by
    intro q
    obtain ⟨p, rfl⟩ := J.supCon.mkQuotient_surjective q
    have hsub : π ⁻¹' {π p} ⊆ π ⁻¹' Set.Iic (π p) :=
      Set.preimage_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (hpre_lt p)
  let μ := (Order.succ)^[m] κ
  have hκμ : κ ≤ μ := le_iterate_succ κ m
  have hμ : ℵ₀ ≤ μ := hκ.trans hκμ
  have hQ_card : #Q = Order.succ μ := by
    refine le_antisymm ?_ ?_
    · exact (Cardinal.mk_le_of_surjective J.supCon.mkQuotient_surjective).trans_eq hcard
    · by_contra! hlt
      have hQ_le : #Q ≤ μ := Order.lt_succ_iff.mp hlt
      have huniv : (Set.univ : Set P) = ⋃ q : Q, π ⁻¹' {q} := by ext x; simp
      have hP_le : #P ≤ μ := by
        calc #P = #(Set.univ : Set P) := Cardinal.mk_univ.symm
          _ = #(⋃ q : Q, π ⁻¹' {q}) := by rw [huniv]
          _ ≤ Cardinal.sum (fun q : Q ↦ #(π ⁻¹' {q})) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #Q * ⨆ q : Q, #(π ⁻¹' {q}) := Cardinal.sum_le_mk_mul_iSup _
          _ ≤ μ * μ := mul_le_mul' hQ_le (ciSup_le' fun q ↦ (hfib_lt q).le.trans hκμ)
          _ = μ := Cardinal.mul_eq_self hμ
      exact (Order.lt_succ μ).not_ge (hcard ▸ hP_le)
  intro hQb
  have hle := hQb.card_le_iterate_succ hκ hQ_Iic
  rw [hQ_card] at hle
  exact (Order.lt_succ μ).not_ge hle

private lemma exists_upperBound_lift_witness {P : Type u} [SemilatticeSup P]
    {m : ℕ} (hb : HasBreadthLE P (m + 2)) (J : Order.Ideal P)
    {X : Finset J.supCon.Quotient} (hXcard : X.card = m + 2)
    (hXno : ∀ Y : Finset J.supCon.Quotient, ∀ hY : Y.Nonempty, Y ⊆ X → Y.card = m + 1 →
      Y.sup' hY id ≠ X.sup' (Finset.card_pos.mp (hXcard ▸ Nat.succ_pos (m + 1))) id) :
    ∃ u : P, ∀ p ∈ J, p ≤ u := by
  classical
  let π := J.supCon.mkQuotient
  have hXne : X.Nonempty := Finset.card_pos.mp (hXcard ▸ Nat.succ_pos (m + 1))
  let g : J.supCon.Quotient → P := Function.surjInv J.supCon.mkQuotient_surjective
  have hπg : ∀ q, π (g q) = q := Function.surjInv_eq J.supCon.mkQuotient_surjective
  let K : Finset P := X.image g
  have hKcard : K.card = m + 2 :=
    (Finset.card_image_of_injective X (Function.injective_surjInv _)).trans hXcard
  have hKne : K.Nonempty := hXne.image g
  have hπ_injOn : Set.InjOn π K := by
    intro x₁ hx₁ x₂ hx₂ hπeq
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hx₂
    rw [hπg, hπg] at hπeq; exact congrArg g hπeq
  have hK_img : K.image π = X := by
    ext q
    simp only [K, Finset.mem_image]
    refine ⟨?_, fun hq ↦ ⟨g q, ⟨q, hq, rfl⟩, hπg q⟩⟩
    rintro ⟨p, ⟨q₀, hq₀, rfl⟩, hp⟩
    rw [hπg] at hp
    exact hp ▸ hq₀
  let u : P := K.sup' hKne id
  refine ⟨u, fun p hpJ ↦ ?_⟩
  have hπ_sup : ∀ (L : Finset P) (hL : L.Nonempty),
      π (p ⊔ L.sup' hL id) = (L.image π).sup' (hL.image π) id := fun L hL ↦ by
    calc π (p ⊔ L.sup' hL id) = π p ⊔ J.supCon.mkHom (L.sup' hL id) :=
          J.supCon.mkQuotient_sup p _
      _ = J.supCon.mkHom (L.sup' hL id) := Order.Ideal.mkQuotient_sup_of_mem hpJ _
      _ = L.sup' hL (J.supCon.mkHom ∘ id) := map_finset_sup' J.supCon.mkHom hL id
      _ = (L.image π).sup' (hL.image π) id := (Finset.sup'_image (hL.image π) id).symm
  have hne_sub : ∀ (L : Finset P) (hL : L.Nonempty), L ⊆ K → L.card = m + 1 →
      p ⊔ L.sup' hL id ≠ p ⊔ u := fun L hL hLK hLcard heq ↦ by
    have hLimg_sub : L.image π ⊆ X := hK_img ▸ Finset.image_subset_image hLK
    have hLimg_card : (L.image π).card = m + 1 :=
      (Finset.card_image_of_injOn (hπ_injOn.mono hLK)).trans hLcard
    have hπ_eq : (L.image π).sup' (hL.image π) id = X.sup' hXne id := by
      rw [← hπ_sup L hL, heq, hπ_sup K hKne]
      congr 1
    exact hXno (L.image π) (hL.image π) hLimg_sub hLimg_card hπ_eq
  have hp_notMem : p ∉ K := by
    intro hpK
    let L := K.erase p
    have hLcard : L.card = m + 1 := by rw [Finset.card_erase_of_mem hpK, hKcard]; omega
    have hLne : L.Nonempty := Finset.card_pos.mp (hLcard ▸ Nat.succ_pos m)
    have heq : p ⊔ L.sup' hLne id = p ⊔ u := by
      calc p ⊔ L.sup' hLne id = (insert p L).sup' (Finset.insert_nonempty _ _) id :=
            (Finset.sup'_insert hLne id).symm
        _ = K.sup' hKne id := by congr 1; exact Finset.insert_erase hpK
        _ = p ⊔ u := (sup_eq_right.mpr (Finset.le_sup' (f := id) hpK)).symm
    exact hne_sub L hLne (Finset.erase_subset p K) hLcard heq
  have hins_card : (insert p K).card = m + 3 := by
    rw [Finset.card_insert_of_notMem hp_notMem, hKcard]
  obtain ⟨Y, hY, hYsub, hYcard, hYsup⟩ :=
    (hasBreadthLE_succ_iff_forall_card_eq.mp hb) (insert p K) hins_card
  rw [Finset.sup'_insert hKne id, id] at hYsup
  by_cases hpY : p ∈ Y
  · let L := Y.erase p
    have hLK : L ⊆ K := fun z hz ↦
      (Finset.mem_insert.mp (hYsub (Finset.mem_erase.mp hz).2)).resolve_left
        (Finset.mem_erase.mp hz).1
    have hLcard : L.card = m + 1 := by rw [Finset.card_erase_of_mem hpY, hYcard]; omega
    have hLne : L.Nonempty := Finset.card_pos.mp (hLcard ▸ Nat.succ_pos m)
    have heq : p ⊔ L.sup' hLne id = p ⊔ u := by
      calc p ⊔ L.sup' hLne id = (insert p L).sup' (Finset.insert_nonempty _ _) id :=
            (Finset.sup'_insert hLne id).symm
        _ = Y.sup' hY id := by congr 1; exact Finset.insert_erase hpY
        _ = p ⊔ u := hYsup
    exact (hne_sub L hLne hLK hLcard heq).elim
  · have hYK : Y ⊆ K := fun z hz ↦
      (Finset.mem_insert.mp (hYsub hz)).resolve_left (fun hzp ↦ hpY (hzp ▸ hz))
    have hYeq : Y = K := Finset.eq_of_subset_of_card_le hYK (hKcard.trans hYcard.symm).le
    have hu_eq : u = p ⊔ u := by
      calc u = K.sup' hKne id := rfl
        _ = Y.sup' hY id := by subst hYeq; rfl
        _ = p ⊔ u := hYsup
    exact le_sup_left.trans_eq hu_eq.symm

/-- **Cofinality-Directedness at Maximum Cardinality**: if `P` is a join-semilattice of breadth at
most `n + 1` with principal ideals of cardinality `< κ` (`ℵ₀ ≤ κ`) and `#P = (Order.succ)^[n] κ`,
then every subset `A : Set P` with `#A < κ.ord.cof` admits an upper bound in `P`. -/
theorem HasBreadthLE.exists_upperBound_of_card_lt_cof {P : Type u} [SemilatticeSup P]
    {n : ℕ} {κ : Cardinal.{u}} (hb : HasBreadthLE P (n + 1)) (hκ : ℵ₀ ≤ κ)
    (hIic : ∀ p : P, #(Set.Iic p) < κ) (hcard : #P = (Order.succ)^[n] κ)
    {A : Set P} (hA : #A < κ.ord.cof) :
    ∃ u : P, ∀ a ∈ A, a ≤ u := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hPne : Nonempty P := by
      rw [← Cardinal.mk_ne_zero_iff, hcard]
      exact (Cardinal.aleph0_pos.trans_le (hκ.trans (le_iterate_succ κ n))).ne'
    obtain ⟨u⟩ := hPne
    exact ⟨u, fun _ ha ↦ ha.elim⟩
  · rcases n with _ | m
    · simp only [Function.iterate_zero_apply] at hcard
      have htot : Std.Total (α := P) (· ≤ ·) := hasBreadthLE_one_iff_isTotal.mp hb
      let U : Set P := ⋃ a : A, Set.Iic (a : P)
      have hU_lt : #U < κ := card_iUnion_lt_of_lt_cof hκ hA fun a ↦ hIic a.val
      have hU_ne : U ≠ Set.univ := by
        intro huniv; rw [huniv, Cardinal.mk_univ, hcard] at hU_lt; exact lt_irrefl κ hU_lt
      obtain ⟨u, hu⟩ : ∃ u : P, u ∉ U := by
        by_contra! hall; exact hU_ne (Set.eq_univ_of_forall hall)
      refine ⟨u, fun a ha ↦ (htot.total a u).resolve_right fun hua ↦ ?_⟩
      exact hu (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hua⟩)
    · rw [Function.iterate_succ_apply'] at hcard
      have hnot_Q := span_quotient_not_hasBreadthLE hκ hIic hcard hAne hA
      rw [hasBreadthLE_succ_iff_forall_card_eq] at hnot_Q
      push Not at hnot_Q
      obtain ⟨X, hXcard, hXno⟩ := hnot_Q
      obtain ⟨u, hu⟩ := exists_upperBound_lift_witness hb (Order.Ideal.span A hAne) hXcard hXno
      exact ⟨u, fun p hpA ↦ hu p (Order.Ideal.subset_span hAne hpA)⟩

end Order

end DitorAndDirectedness
