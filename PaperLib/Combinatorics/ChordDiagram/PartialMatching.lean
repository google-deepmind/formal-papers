/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QCalculus.DiscreteHermiteOrthogonality
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Partial Matchings and Crossing–Nesting $q$-Enumeration

Combinatorial and $q$-enumerative theory of partial matchings on `Fin a` with `b` arcs
(`PartialMatching a b`, matching $\mathrm{Mat}_{a,b}$), the Corteel–Kim–Stanton crossing and
nesting statistics (`crossings`, `nestings`, `stat`, and local arc decomposition `arcStat`),
embedding/restriction and arc-zero insertion/deletion bijections, exact $q$-enumeration in terms
of `QCalculus.qDoubleFactorialOdd` ($[2b - 1]_q!!$), and unweighted cardinality at $q = 1$.

## Main declarations

- `TauCeti.IsPartialMatching`, `TauCeti.PartialMatching`,
  `TauCeti.PartialMatching.equivPerfectMatching`: partial matchings on `Fin a` with `b` arcs
  and canonical equivalence with `TauCeti.PerfectMatching (Fin (2 * b))` when `a = 2 * b`.
- `TauCeti.PartialMatching.crossings`, `TauCeti.PartialMatching.nestings`,
  `TauCeti.PartialMatching.stat`, `TauCeti.PartialMatching.arcStat`,
  `TauCeti.PartialMatching.stat_eq_sum_arcStat`: crossings, nestings, `stat = cr + 2 * ne`,
  and local arc decomposition.
- `TauCeti.PartialMatching.embed`, `TauCeti.PartialMatching.restrict`,
  `TauCeti.PartialMatching.insertArcZero`, `TauCeti.PartialMatching.deleteArcZero`,
  `TauCeti.PartialMatching.arcZeroEquiv`: order-embedding transport, isolated-complement
  restriction, arc-zero insertion/deletion, and statistic shift laws.
- `TauCeti.sum_q_pow_stat_partialMatching`, `TauCeti.card_partialMatching`: exact $q$-enumeration
  of `PartialMatching a b` over any commutative ring via `QCalculus.qDoubleFactorialOdd`, and
  unweighted cardinality at $q = 1$.
- `TauCeti.crossingWitnessPartialMatching`, `TauCeti.not_isPartialMatching_witness`:
  non-vacuity and non-tautology witnesses.

## References

* Sung-Soo Byun, Peter J. Forrester, Jaeseong Oh, *$q$-deformed Gaussian unitary ensemble:
  spectral moments and genus-type expansions*, arXiv:2404.03400 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace TauCeti

/-! ### Partial matchings on `Fin a` -/

/-- A permutation of `Fin a` is a **partial matching** with `b` arcs when it is an involution
with exactly `b` openers (`x < f x`). -/
def IsPartialMatching (a b : ℕ) (f : Equiv.Perm (Fin a)) : Prop :=
  Function.Involutive f ∧ (Finset.univ.filter fun x ↦ x < f x).card = b

/-- A permutation is a partial matching with `b` arcs iff it is an involution with `b` openers. -/
@[simp, grind =]
theorem isPartialMatching_iff {a b : ℕ} {f : Equiv.Perm (Fin a)} :
    IsPartialMatching a b f ↔
      Function.Involutive f ∧ (Finset.univ.filter fun x ↦ x < f x).card = b :=
  Iff.rfl

instance instDecidableIsPartialMatching (a b : ℕ) (f : Equiv.Perm (Fin a)) :
    Decidable (IsPartialMatching a b f) :=
  inferInstanceAs
    (Decidable ((∀ x, f (f x) = x) ∧ (Finset.univ.filter fun x ↦ x < f x).card = b))

/-- A **partial matching** on `Fin a` with `b` arcs: an involution `val` on `Fin a` having
exactly `b` openers `x < val x`. -/
@[ext]
structure PartialMatching (a b : ℕ) where
  /-- The underlying involution on `Fin a`. -/
  val : Equiv.Perm (Fin a)
  /-- The permutation is an involution. -/
  involutive : Function.Involutive val
  /-- The number of arcs (openers `x < val x`) equals `b`. -/
  card_openers : (Finset.univ.filter fun x ↦ x < val x).card = b
  deriving DecidableEq

namespace PartialMatching

variable {a b : ℕ}

/-- Explicit equivalence between `PartialMatching a b` and the subtype of permutations satisfying
`IsPartialMatching a b`. -/
def equivSubtype (a b : ℕ) :
    PartialMatching a b ≃ {f : Equiv.Perm (Fin a) // IsPartialMatching a b f} where
  toFun M := ⟨M.val, M.involutive, M.card_openers⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply_val (M : PartialMatching a b) :
    ((equivSubtype a b M).val : Equiv.Perm (Fin a)) = M.val := rfl

@[simp, grind =]
theorem equivSubtype_symm_apply_val
    (f : {f : Equiv.Perm (Fin a) // IsPartialMatching a b f}) :
    ((equivSubtype a b).symm f).val = f.val := rfl

instance instFintype (a b : ℕ) : Fintype (PartialMatching a b) :=
  Fintype.ofEquiv {f : Equiv.Perm (Fin a) // IsPartialMatching a b f} (equivSubtype a b).symm

/-- A partial matching is an involution. -/
@[simp, grind =]
theorem apply_apply (M : PartialMatching a b) (x : Fin a) : M.val (M.val x) = x :=
  M.involutive x

/-- The two endpoints of an arc determine each other. -/
theorem apply_eq_of_apply_eq (M : PartialMatching a b) {x y : Fin a} (h : M.val x = y) :
    M.val y = x := by
  rw [← h, M.apply_apply]

/-- The partner relation of a partial matching is symmetric. -/
theorem apply_eq_comm (M : PartialMatching a b) {x y : Fin a} : M.val x = y ↔ M.val y = x :=
  ⟨M.apply_eq_of_apply_eq, M.apply_eq_of_apply_eq⟩

/-- The set of openers `{x | x < M.val x}` of a partial matching. -/
def openers (M : PartialMatching a b) : Finset (Fin a) :=
  Finset.univ.filter fun x ↦ x < M.val x

/-- Definitional expansion of `PartialMatching.openers`. -/
theorem openers_def (M : PartialMatching a b) :
    M.openers = Finset.univ.filter fun x ↦ x < M.val x := rfl

@[simp, grind =]
theorem mem_openers_iff (M : PartialMatching a b) (x : Fin a) :
    x ∈ M.openers ↔ x < M.val x := by
  simp [openers_def]

@[simp, grind =]
theorem card_openers_eq (M : PartialMatching a b) : M.openers.card = b :=
  M.card_openers

/-- The set of closers `{x | M.val x < x}` of a partial matching. -/
def closers (M : PartialMatching a b) : Finset (Fin a) :=
  Finset.univ.filter fun x ↦ M.val x < x

/-- Definitional expansion of `PartialMatching.closers`. -/
theorem closers_def (M : PartialMatching a b) :
    M.closers = Finset.univ.filter fun x ↦ M.val x < x := rfl

@[simp, grind =]
theorem mem_closers_iff (M : PartialMatching a b) (x : Fin a) :
    x ∈ M.closers ↔ M.val x < x := by
  simp [closers_def]

/-- The set of isolated vertices `{x | M.val x = x}` of a partial matching. -/
def isolated (M : PartialMatching a b) : Finset (Fin a) :=
  Finset.univ.filter fun x ↦ M.val x = x

/-- Definitional expansion of `PartialMatching.isolated`. -/
theorem isolated_def (M : PartialMatching a b) :
    M.isolated = Finset.univ.filter fun x ↦ M.val x = x := rfl

@[simp, grind =]
theorem mem_isolated_iff (M : PartialMatching a b) (x : Fin a) :
    x ∈ M.isolated ↔ M.val x = x := by
  simp [isolated_def]

/-- The set of arcs `(x, M.val x)` with `x < M.val x` of a partial matching. -/
def arcs (M : PartialMatching a b) : Finset (Fin a × Fin a) :=
  M.openers.map ⟨fun x ↦ (x, M.val x), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

/-- Definitional expansion of `PartialMatching.arcs`. -/
theorem arcs_def (M : PartialMatching a b) :
    M.arcs = M.openers.map ⟨fun x ↦ (x, M.val x), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := rfl

@[simp, grind =]
theorem mem_arcs_iff (M : PartialMatching a b) (p : Fin a × Fin a) :
    p ∈ M.arcs ↔ p.1 < p.2 ∧ M.val p.1 = p.2 := by
  simp only [arcs_def, Finset.mem_map, mem_openers_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hlt, heq⟩
    exact ⟨p.1, heq ▸ hlt, Prod.ext rfl heq⟩

@[simp, grind =]
theorem card_arcs_eq (M : PartialMatching a b) : M.arcs.card = b := by
  rw [arcs_def, Finset.card_map, card_openers_eq]

@[simp, grind =]
theorem card_closers_eq (M : PartialMatching a b) : M.closers.card = b := by
  have himg : M.openers.image M.val = M.closers := by
    ext y
    simp only [Finset.mem_image, mem_openers_iff, mem_closers_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by simpa [M.apply_apply] using hx,
      fun hy ↦ ⟨M.val y, by simpa [M.apply_apply] using hy, M.apply_apply y⟩⟩
  rw [← himg, Finset.card_image_of_injective _ M.val.injective, card_openers_eq]

/-- Decomposition of a sum over `Fin a` into arc endpoint pairs and isolated vertices. -/
lemma sum_univ_eq_sum_arcs_add_isolated (M : PartialMatching a b) (w : Fin a → ℕ) :
    ∑ x : Fin a, w x = ∑ p ∈ M.arcs, (w p.1 + w p.2) + ∑ c ∈ M.isolated, w c := by
  have hunion : M.openers ∪ M.closers ∪ M.isolated = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_openers_iff, mem_closers_iff, mem_isolated_iff,
      Finset.mem_univ, iff_true]
    rcases lt_trichotomy x (M.val x) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint M.openers M.closers := Finset.disjoint_left.mpr fun x hx hy ↦
    lt_irrefl x (lt_trans ((mem_openers_iff M x).mp hx) ((mem_closers_iff M x).mp hy))
  have hd2 : Disjoint (M.openers ∪ M.closers) M.isolated :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rw [mem_isolated_iff] at hy
      rcases Finset.mem_union.mp hx with hx | hx <;>
        simp only [mem_openers_iff, mem_closers_iff, hy] at hx <;> exact lt_irrefl x hx
  have hcl : ∑ y ∈ M.closers, w y = ∑ x ∈ M.openers, w (M.val x) :=
    Finset.sum_bij (fun y _ ↦ M.val y)
      (fun y hy ↦ by simpa [mem_closers_iff, mem_openers_iff, M.apply_apply] using hy)
      (fun _ _ _ _ h ↦ M.val.injective h)
      (fun x hx ↦ ⟨M.val x, by simpa [mem_closers_iff, mem_openers_iff, M.apply_apply] using hx,
        M.apply_apply x⟩)
      (fun y _ ↦ by rw [M.apply_apply])
  rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1, hcl, ← Finset.sum_add_distrib,
    arcs_def, Finset.sum_map]
  rfl

/-- Every vertex in `Fin a` is uniquely an opener, a closer, or isolated. -/
theorem two_mul_add_card_isolated (M : PartialMatching a b) :
    2 * b + M.isolated.card = a := by
  have h := sum_univ_eq_sum_arcs_add_isolated M (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    card_arcs_eq] at h
  omega

/-- If `a < 2 * b`, there are no partial matchings on `Fin a` with `b` arcs. -/
theorem isEmpty_of_lt {a b : ℕ} (h : a < 2 * b) : IsEmpty (PartialMatching a b) :=
  ⟨fun M ↦ by have := M.two_mul_add_card_isolated; omega⟩

/-- The unique partial matching with `0` arcs is the identity permutation. -/
instance instUniqueZero (a : ℕ) : Unique (PartialMatching a 0) where
  default := ⟨1, fun _ ↦ rfl, by simp⟩
  uniq M := by
    ext x
    have hiso : M.isolated = Finset.univ := Finset.eq_univ_of_card M.isolated
      (by have := M.two_mul_add_card_isolated; simpa using this)
    exact congrArg Fin.val ((mem_isolated_iff M x).mp (hiso ▸ Finset.mem_univ x))

/-- When `a = 2 * b`, every partial matching with `b` arcs has no isolated vertices, giving an
equivalence with `TauCeti.PerfectMatching (Fin (2 * b))`. -/
def equivPerfectMatching (b : ℕ) :
    PartialMatching (2 * b) b ≃ PerfectMatching (Fin (2 * b)) where
  toFun M := PerfectMatching.mk M.val M.involutive fun x hx ↦ by
    have hiso : M.isolated.card = 0 := by have := M.two_mul_add_card_isolated; omega
    exact Finset.notMem_empty x ((Finset.card_eq_zero.mp hiso) ▸ (mem_isolated_iff M x).mpr hx)
  invFun D := ⟨D.val, D.apply_apply, by
    let op := Finset.univ.filter fun x : Fin (2 * b) ↦ x < D.val x
    let cl := Finset.univ.filter fun x : Fin (2 * b) ↦ D.val x < x
    have hunion : op ∪ cl = Finset.univ := by
      ext x
      simp only [op, cl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (D.apply_ne x).symm
    have hdisj : Disjoint op cl := Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [op, cl, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact absurd (lt_trans hx hy) (lt_irrefl x)
    have himg : op.image D.val = cl := by
      ext y; simp only [op, cl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by simpa [D.apply_apply] using hx,
        fun hy ↦ ⟨D.val y, by simpa [D.apply_apply] using hy, D.apply_apply y⟩⟩
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← himg,
      Finset.card_image_of_injective _ D.val.injective, Finset.card_univ, Fintype.card_fin]
      at hcard
    change op.card = b; omega⟩
  left_inv _ := PartialMatching.ext (PerfectMatching.val_mk _ _ _)
  right_inv _ := Subtype.ext (PerfectMatching.val_mk _ _ _)

@[simp, grind =]
theorem equivPerfectMatching_apply_val (b : ℕ) (M : PartialMatching (2 * b) b) :
    (equivPerfectMatching b M).val = M.val :=
  PerfectMatching.val_mk _ _ _

@[simp, grind =]
theorem equivPerfectMatching_symm_apply_val (b : ℕ) (D : PerfectMatching (Fin (2 * b))) :
    ((equivPerfectMatching b).symm D).val = D.val := rfl

/-! ### Crossings, nestings, and Corteel–Kim–Stanton statistics -/

/-- The number of **crossings** of a partial matching `M`: pairs of arcs `(a₁, b₁), (a₂, b₂)`
with `a₁ < a₂ < b₁ < b₂`, plus pairs `(a₁, b₁)` and isolated `c` with `a₁ < c < b₁`. -/
def crossings (M : PartialMatching a b) : ℕ :=
  ((M.arcs ×ˢ M.arcs).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2).card +
    ((M.arcs ×ˢ M.isolated).filter fun p ↦ p.1.1 < p.2 ∧ p.2 < p.1.2).card

/-- Definitional expansion of `PartialMatching.crossings`. -/
theorem crossings_def (M : PartialMatching a b) :
    M.crossings =
      ((M.arcs ×ˢ M.arcs).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2).card +
        ((M.arcs ×ˢ M.isolated).filter fun p ↦ p.1.1 < p.2 ∧ p.2 < p.1.2).card := rfl

/-- The number of **nestings** of a partial matching `M`: unordered pairs of arcs
`(a₁, b₁), (a₂, b₂)` with `a₂ < a₁ < b₁ < b₂`, plus pairs `(a₁, b₁)` and isolated `c` with
`c < a₁ < b₁`. -/
def nestings (M : PartialMatching a b) : ℕ :=
  ((M.arcs ×ˢ M.arcs).filter fun p ↦ p.2.1 < p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 < p.2.2).card +
    ((M.arcs ×ˢ M.isolated).filter fun p ↦ p.2 < p.1.1 ∧ p.1.1 < p.1.2).card

/-- Definitional expansion of `PartialMatching.nestings`. -/
theorem nestings_def (M : PartialMatching a b) :
    M.nestings =
      ((M.arcs ×ˢ M.arcs).filter fun p ↦ p.2.1 < p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 < p.2.2).card +
        ((M.arcs ×ˢ M.isolated).filter fun p ↦ p.2 < p.1.1 ∧ p.1.1 < p.1.2).card := rfl

/-- The Corteel–Kim–Stanton statistic `stat(M) = cr(M) + 2 * ne(M)`. -/
def stat (M : PartialMatching a b) : ℕ :=
  M.crossings + 2 * M.nestings

/-- Definitional expansion of `PartialMatching.stat`. -/
theorem stat_def (M : PartialMatching a b) : M.stat = M.crossings + 2 * M.nestings := rfl

/-- The local arc statistic `arcStat M i j = C₁ + C₂ + 2 * (N₁ + N₂)` associated to an arc
`(i, j)` (`i < j`): `C₁` counts crossing arcs with opener in `(i, j)`, `C₂` counts isolated
vertices in `(i, j)`, `N₁` counts enclosing arcs `(c, d)` with `c < i < j < d`, and `N₂` counts
isolated vertices `< i`. -/
def arcStat (M : PartialMatching a b) (i j : Fin a) : ℕ :=
  (M.arcs.filter fun q ↦ i < q.1 ∧ q.1 < j ∧ j < q.2).card +
    (M.isolated.filter fun c ↦ i < c ∧ c < j).card +
    2 * ((M.arcs.filter fun q ↦ q.1 < i ∧ i < j ∧ j < q.2).card +
      (M.isolated.filter fun c ↦ c < i ∧ i < j).card)

/-- Definitional expansion of `PartialMatching.arcStat`. -/
theorem arcStat_def (M : PartialMatching a b) (i j : Fin a) :
    M.arcStat i j =
      (M.arcs.filter fun q ↦ i < q.1 ∧ q.1 < j ∧ j < q.2).card +
        (M.isolated.filter fun c ↦ i < c ∧ c < j).card +
        2 * ((M.arcs.filter fun q ↦ q.1 < i ∧ i < j ∧ j < q.2).card +
          (M.isolated.filter fun c ↦ c < i ∧ i < j).card) := rfl

private lemma card_product_filter {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    ((s ×ˢ t).filter fun p ↦ P p.1 p.2).card = ∑ x ∈ s, (t.filter (P x)).card := by
  simp only [Finset.card_filter, Finset.sum_product]

/-- Decomposition of the global statistic `stat(M)` as the sum of local arc statistics
`arcStat M p.1 p.2` over all arcs `p ∈ M.arcs`. -/
theorem stat_eq_sum_arcStat (M : PartialMatching a b) :
    M.stat = ∑ p ∈ M.arcs, M.arcStat p.1 p.2 := by
  simp only [stat_def, crossings_def, nestings_def, arcStat_def]
  rw [card_product_filter M.arcs M.arcs (fun p q ↦ p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)]
  rw [card_product_filter M.arcs M.isolated (fun p c ↦ p.1 < c ∧ c < p.2)]
  rw [card_product_filter M.arcs M.arcs (fun p q ↦ q.1 < p.1 ∧ p.1 < p.2 ∧ p.2 < q.2)]
  rw [card_product_filter M.arcs M.isolated (fun p c ↦ c < p.1 ∧ p.1 < p.2)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### Order-embedding transport, restriction, and arc-zero decomposition -/

/-- Embed `M : PartialMatching a b` along an order embedding `e : Fin a ↪o Fin m`, fixing every
vertex `y ∉ Set.range e`. -/
noncomputable def embed {a b m : ℕ} (M : PartialMatching a b) (e : Fin a ↪o Fin m) :
    PartialMatching m b :=
  let σ : Equiv.Perm (Fin m) := M.val.extendDomain (Equiv.ofInjective e e.injective)
  have hσ_img : ∀ x : Fin a, σ (e x) = e (M.val x) :=
    fun x ↦ Equiv.Perm.extendDomain_apply_image M.val _ x
  have hσ_not : ∀ y : Fin m, y ∉ Set.range e → σ y = y :=
    fun y hy ↦ Equiv.Perm.extendDomain_apply_not_subtype M.val _ hy
  have hσ_inv : Function.Involutive σ := fun y ↦ by
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy; rw [hσ_img, hσ_img, M.apply_apply]
    · rw [hσ_not y hy, hσ_not y hy]
  have hmap : M.openers.map e.toEmbedding = Finset.univ.filter fun y ↦ y < σ y := by
    ext y
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, mem_openers_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by rw [hσ_img]; exact e.lt_iff_lt.mpr hx, fun hy ↦ ?_⟩
    by_cases hyr : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hyr; rw [hσ_img, e.lt_iff_lt] at hy; exact ⟨x, hy, rfl⟩
    · rw [hσ_not y hyr] at hy; exact absurd hy (lt_irrefl y)
  ⟨σ, hσ_inv, by rw [← hmap, Finset.card_map, M.card_openers_eq]⟩

@[simp, grind =]
theorem embed_apply_mem {a b m : ℕ} (M : PartialMatching a b) (e : Fin a ↪o Fin m)
    (x : Fin a) : (M.embed e).val (e x) = e (M.val x) :=
  Equiv.Perm.extendDomain_apply_image M.val _ x

/-- Outside the range of `e`, `M.embed e` fixes every vertex. -/
theorem embed_apply_notMem {a b m : ℕ} (M : PartialMatching a b) (e : Fin a ↪o Fin m)
    {y : Fin m} (hy : y ∉ Set.range e) : (M.embed e).val y = y :=
  Equiv.Perm.extendDomain_apply_not_subtype M.val _ hy

private noncomputable def prodOrderEmb {a m : ℕ} (e : Fin a ↪o Fin m) :
    (Fin a × Fin a) ↪ (Fin m × Fin m) :=
  ⟨fun p ↦ (e p.1, e p.2), fun _ _ h ↦
    Prod.ext (e.injective (Prod.ext_iff.mp h).1) (e.injective (Prod.ext_iff.mp h).2)⟩

@[simp]
private lemma prodOrderEmb_apply {a m : ℕ} (e : Fin a ↪o Fin m) (p : Fin a × Fin a) :
    prodOrderEmb e p = (e p.1, e p.2) := rfl

private lemma embed_arcs {a b m : ℕ} (M : PartialMatching a b) (e : Fin a ↪o Fin m) :
    (M.embed e).arcs = M.arcs.map (prodOrderEmb e) := by
  ext ⟨u, v⟩
  simp only [mem_arcs_iff, Finset.mem_map, prodOrderEmb_apply]
  constructor
  · rintro ⟨huv, heq⟩
    by_cases hur : u ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hur
      rw [embed_apply_mem] at heq; subst heq
      exact ⟨(x, M.val x), ⟨e.lt_iff_lt.mp huv, rfl⟩, rfl⟩
    · rw [embed_apply_notMem _ _ hur] at heq; subst heq; exact absurd huv (lt_irrefl u)
  · rintro ⟨⟨x, y⟩, ⟨hxy, heq⟩, h⟩
    rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    exact ⟨e.lt_iff_lt.mpr hxy, by rw [embed_apply_mem, heq]⟩

private lemma embed_isolated {a b m : ℕ} (M : PartialMatching a b) (e : Fin a ↪o Fin m) :
    (M.embed e).isolated =
      M.isolated.map e.toEmbedding ∪ (Finset.univ.filter fun y : Fin m ↦ y ∉ Set.range e) := by
  ext y
  simp only [mem_isolated_iff, Finset.mem_union, Finset.mem_map,
    RelEmbedding.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_cases hyr : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hyr
      rw [embed_apply_mem] at hy; exact Or.inl ⟨x, e.injective hy, rfl⟩
    · exact Or.inr hyr
  · rintro (⟨x, hx, rfl⟩ | hyr)
    · rw [embed_apply_mem, hx]
    · exact embed_apply_notMem M e hyr

/-- Restrict `M : PartialMatching m b` along `e : Fin a ↪o Fin m` when every `y ∉ Set.range e`
is isolated. -/
noncomputable def restrict {a b m : ℕ} (M : PartialMatching m b) (e : Fin a ↪o Fin m)
    (hfix : ∀ y, y ∉ Set.range e → M.val y = y) : PartialMatching a b := by
  classical
  have hclosed : ∀ y, y ∈ Set.range e ↔ M.val y ∈ Set.range e := fun y ↦
    ⟨fun ⟨x, hx⟩ ↦ by_contra fun hnot ↦ hnot ⟨x, hx.trans (by
      have := hfix (M.val y) hnot; rwa [M.apply_apply] at this)⟩,
     fun ⟨x, hx⟩ ↦ by_contra fun hnot ↦ hnot ⟨x, by rwa [hfix y hnot] at hx⟩⟩
  let eqv := Equiv.ofInjective e e.injective
  let τ : Equiv.Perm (Fin a) := eqv.symm.permCongr (M.val.subtypePerm fun y ↦ (hclosed y).symm)
  have hτ_def : ∀ x : Fin a, e (τ x) = M.val (e x) := fun x ↦ by
    change e (eqv.symm ((M.val.subtypePerm fun y ↦ (hclosed y).symm) (eqv x))) = M.val (e x)
    exact congrArg Subtype.val (eqv.apply_symm_apply ((M.val.subtypePerm _) (eqv x)))
  have hτ_inv : Function.Involutive τ := fun x ↦ e.injective (by rw [hτ_def, hτ_def, M.apply_apply])
  have hmap : (Finset.univ.filter fun x ↦ x < τ x).map e.toEmbedding = M.openers := by
    ext y
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_openers_iff]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by rw [← hτ_def]; exact e.lt_iff_lt.mpr hx, fun hy ↦ ?_⟩
    by_cases hyr : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hyr; rw [← hτ_def, e.lt_iff_lt] at hy; exact ⟨x, hy, rfl⟩
    · rw [hfix y hyr] at hy; exact absurd hy (lt_irrefl y)
  exact ⟨τ, hτ_inv, by rw [← M.card_openers_eq, ← hmap, Finset.card_map]⟩

/-- Characterization of `PartialMatching.restrict` on `Fin a` via `e`. -/
theorem restrict_apply {a b m : ℕ} (M : PartialMatching m b) (e : Fin a ↪o Fin m)
    (hfix : ∀ y, y ∉ Set.range e → M.val y = y) (x : Fin a) :
    e ((M.restrict e hfix).val x) = M.val (e x) := by
  classical
  dsimp [restrict]
  exact congrArg Subtype.val
    ((Equiv.ofInjective e e.injective).apply_symm_apply ⟨M.val (e x), _⟩)

private noncomputable def isolatedComplementEquiv {a b m : ℕ} (e : Fin a ↪o Fin m) :
    {M : PartialMatching m b // ∀ y, y ∉ Set.range e → M.val y = y} ≃ PartialMatching a b where
  toFun M := M.val.restrict e M.property
  invFun M := ⟨M.embed e, fun y hy ↦ M.embed_apply_notMem e hy⟩
  left_inv M := Subtype.ext (PartialMatching.ext (Equiv.ext fun y ↦ by
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy; rw [embed_apply_mem, restrict_apply]
    · rw [embed_apply_notMem _ _ hy, M.property y hy]))
  right_inv M := PartialMatching.ext (Equiv.ext fun x ↦ e.injective (by
    rw [restrict_apply, embed_apply_mem]))

private lemma card_map_arcs_arcs {a m : ℕ} (e : Fin a ↪o Fin m) (s : Finset (Fin a × Fin a))
    (P : Fin m × Fin m → Fin m × Fin m → Prop) [DecidableRel P]
    (Q : Fin a × Fin a → Fin a × Fin a → Prop) [DecidableRel Q]
    (hPQ : ∀ p q : Fin a × Fin a, P (e p.1, e p.2) (e q.1, e q.2) ↔ Q p q) :
    ((s.map (prodOrderEmb e) ×ˢ s.map (prodOrderEmb e)).filter fun r ↦ P r.1 r.2).card =
      ((s ×ˢ s).filter fun r ↦ Q r.1 r.2).card := by
  simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map, prodOrderEmb_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by simp only [hPQ p q]

private lemma card_map_arcs_iso {a m : ℕ} (e : Fin a ↪o Fin m)
    (s : Finset (Fin a × Fin a)) (t : Finset (Fin a))
    (P : Fin m × Fin m → Fin m → Prop) [DecidableRel P]
    (Q : Fin a × Fin a → Fin a → Prop) [DecidableRel Q]
    (hPQ : ∀ p : Fin a × Fin a, ∀ c : Fin a, P (e p.1, e p.2) (e c) ↔ Q p c) :
    ((s.map (prodOrderEmb e) ×ˢ t.map e.toEmbedding).filter fun r ↦ P r.1 r.2).card =
      ((s ×ˢ t).filter fun r ↦ Q r.1 r.2).card := by
  simp only [Finset.card_filter, Finset.sum_product, Finset.sum_map, prodOrderEmb_apply,
    RelEmbedding.coe_toEmbedding]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp only [hPQ p c]

private lemma card_prod_union_disjoint {α β : Type*} [DecidableEq β] (s : Finset α)
    (t₁ t₂ : Finset β) (hd : Disjoint t₁ t₂) (P : α × β → Prop) [DecidablePred P] :
    ((s ×ˢ (t₁ ∪ t₂)).filter P).card = ((s ×ˢ t₁).filter P).card + ((s ×ˢ t₂).filter P).card := by
  classical
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun r h₁ h₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    exact Finset.disjoint_left.mp hd h₁.1.2 h₂.1.2

/-- Statistic shift under embedding `M : PartialMatching a b` along `e : Fin a ↪o Fin m`. -/
theorem stat_embed {a b m : ℕ} (M : PartialMatching a b) (e : Fin a ↪o Fin m) :
    (M.embed e).stat = M.stat +
      ∑ y ∈ (Finset.univ.filter fun y : Fin m ↦ y ∉ Set.range e),
        ((M.arcs.filter fun p ↦ e p.1 < y ∧ y < e p.2).card +
          2 * (M.arcs.filter fun p ↦ y < e p.1).card) := by
  classical
  let M' := M.embed e
  let outside := Finset.univ.filter fun y : Fin m ↦ y ∉ Set.range e
  have hdisj : Disjoint (M.isolated.map e.toEmbedding) outside :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_filter,
        Finset.mem_univ, true_and, outside] at h1 h2
      rcases h1 with ⟨x, _, rfl⟩; exact h2 ⟨x, rfl⟩
  have hcr : M'.crossings = M.crossings +
      ∑ y ∈ outside, (M.arcs.filter fun p ↦ e p.1 < y ∧ y < e p.2).card := by
    rw [crossings_def, crossings_def, embed_arcs, embed_isolated,
      card_map_arcs_arcs e M.arcs (fun p q ↦ p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)
        (fun p q ↦ p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) (fun _ _ ↦ by simp [e.lt_iff_lt]),
      card_prod_union_disjoint _ _ _ hdisj,
      card_map_arcs_iso e M.arcs M.isolated (fun p c ↦ p.1 < c ∧ c < p.2)
        (fun p c ↦ p.1 < c ∧ c < p.2) (fun _ _ ↦ by simp [e.lt_iff_lt])]
    have hsum : ((M.arcs.map (prodOrderEmb e) ×ˢ outside).filter
        fun r ↦ r.1.1 < r.2 ∧ r.2 < r.1.2).card =
        ∑ y ∈ outside, (M.arcs.filter fun p ↦ e p.1 < y ∧ y < e p.2).card := by
      simp only [Finset.card_filter, Finset.sum_product_right, Finset.sum_map, prodOrderEmb_apply]
      rfl
    omega
  have hne : M'.nestings = M.nestings +
      ∑ y ∈ outside, (M.arcs.filter fun p ↦ y < e p.1).card := by
    rw [nestings_def, nestings_def, embed_arcs, embed_isolated,
      card_map_arcs_arcs e M.arcs (fun p q ↦ q.1 < p.1 ∧ p.1 < p.2 ∧ p.2 < q.2)
        (fun p q ↦ q.1 < p.1 ∧ p.1 < p.2 ∧ p.2 < q.2) (fun _ _ ↦ by simp [e.lt_iff_lt]),
      card_prod_union_disjoint _ _ _ hdisj,
      card_map_arcs_iso e M.arcs M.isolated (fun p c ↦ c < p.1 ∧ p.1 < p.2)
        (fun p c ↦ c < p.1 ∧ p.1 < p.2) (fun _ _ ↦ by simp [e.lt_iff_lt])]
    have hsum : ((M.arcs.map (prodOrderEmb e) ×ˢ outside).filter
        fun r ↦ r.2 < r.1.1 ∧ r.1.1 < r.1.2).card =
        ∑ y ∈ outside, (M.arcs.filter fun p ↦ y < e p.1).card := by
      simp only [Finset.card_filter, Finset.sum_product_right, Finset.sum_map, prodOrderEmb_apply]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt := e.lt_iff_lt.mpr ((mem_arcs_iff M p).mp hp).1
      by_cases hy : y < e p.1 <;> simp [hy, hlt]
    omega
  change M'.stat = M.stat + ∑ y ∈ outside, _
  rw [stat_def, stat_def, hcr, hne, Finset.sum_add_distrib, ← Finset.mul_sum]; omega

/-- Order embedding `Fin a ↪o Fin (a + 2)` avoiding `0` and `k.succ`. -/
noncomputable def complZeroSuccOrderEmb {a : ℕ} (k : Fin (a + 1)) :
    Fin a ↪o Fin (a + 2) :=
  (Fin.succAboveOrderEmb k).trans (Fin.succOrderEmb (a + 1))

@[simp]
theorem complZeroSuccOrderEmb_apply {a : ℕ} (k : Fin (a + 1)) (x : Fin a) :
    complZeroSuccOrderEmb k x = (k.succAbove x).succ := rfl

/-- Range of `complZeroSuccOrderEmb k` is the complement of `{0, k.succ}`. -/
theorem range_complZeroSuccOrderEmb {a : ℕ} (k : Fin (a + 1)) :
    Set.range (complZeroSuccOrderEmb k) = {y : Fin (a + 2) | y ≠ 0 ∧ y ≠ k.succ} := by
  ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, complZeroSuccOrderEmb_apply]
  refine ⟨fun ⟨x, h⟩ ↦ h ▸ ⟨Fin.succ_ne_zero _,
      fun h' ↦ k.succAbove_ne x (Fin.succ_injective _ h')⟩,
    fun ⟨hy0, hyk⟩ ↦ ?_⟩
  obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr hy0
  obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hyk (congrArg Fin.succ h))
  exact ⟨x, rfl⟩

/-- Any vertex distinct from `0` and `k.succ` lies in the range of `complZeroSuccOrderEmb k`. -/
theorem mem_range_complZeroSuccOrderEmb {a : ℕ} {k : Fin (a + 1)} {y : Fin (a + 2)}
    (hy0 : y ≠ 0) (hyk : y ≠ k.succ) : y ∈ Set.range (complZeroSuccOrderEmb k) := by
  rw [range_complZeroSuccOrderEmb]; exact ⟨hy0, hyk⟩

/-- Values of `complZeroSuccOrderEmb k` are distinct from `0` and `k.succ`. -/
theorem complZeroSuccOrderEmb_ne {a : ℕ} (k : Fin (a + 1)) (x : Fin a) :
    complZeroSuccOrderEmb k x ≠ 0 ∧ complZeroSuccOrderEmb k x ≠ k.succ := by
  have h : complZeroSuccOrderEmb k x ∈ Set.range (complZeroSuccOrderEmb k) := ⟨x, rfl⟩
  rwa [range_complZeroSuccOrderEmb] at h

/-- Insert a new arc `(0, k.succ)` into `M : PartialMatching a b`. -/
noncomputable def insertArcZero {a b : ℕ} (M : PartialMatching a b) (k : Fin (a + 1)) :
    {M' : PartialMatching (a + 2) (b + 1) // M'.val 0 = k.succ} := by
  classical
  let e := complZeroSuccOrderEmb k
  let σ : Equiv.Perm (Fin (a + 2)) := Equiv.swap (0 : Fin (a + 2)) k.succ * (M.embed e).val
  have h0 : (M.embed e).val 0 = 0 :=
    M.embed_apply_notMem e fun h ↦ (range_complZeroSuccOrderEmb k ▸ h).1 rfl
  have hk : (M.embed e).val k.succ = k.succ :=
    M.embed_apply_notMem e fun h ↦ (range_complZeroSuccOrderEmb k ▸ h).2 rfl
  have hmem : ∀ x, σ (e x) = e (M.val x) := fun x ↦ by
    have hne := complZeroSuccOrderEmb_ne k (M.val x)
    rw [Equiv.Perm.mul_apply, embed_apply_mem, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
  have hσ0 : σ 0 = k.succ := by rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_left]
  have hσk : σ k.succ = 0 := by rw [Equiv.Perm.mul_apply, hk, Equiv.swap_apply_right]
  have hinv : Function.Involutive σ := fun y ↦ by
    by_cases hy0 : y = 0; · subst hy0; rw [hσ0, hσk]
    · by_cases hyk : y = k.succ; · subst hyk; rw [hσk, hσ0]
      · obtain ⟨x, rfl⟩ := mem_range_complZeroSuccOrderEmb hy0 hyk; rw [hmem, hmem, M.apply_apply]
  have hmap : insert (0 : Fin (a + 2)) (M.openers.map e.toEmbedding) =
      Finset.univ.filter fun y ↦ y < σ y := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      mem_openers_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · rw [hσ0]; exact Fin.succ_pos _
      · rw [hmem]; exact e.lt_iff_lt.mpr hx
    · by_cases hy0 : y = 0; · exact Or.inl hy0
      · have hyk : y ≠ k.succ := fun h ↦ by subst h; rw [hσk] at hy; exact Nat.not_lt_zero _ hy
        obtain ⟨x, rfl⟩ := mem_range_complZeroSuccOrderEmb hy0 hyk
        rw [hmem, e.lt_iff_lt] at hy; exact Or.inr ⟨x, hy, rfl⟩
  have h0not : (0 : Fin (a + 2)) ∉ M.openers.map e.toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, not_exists, not_and]
    exact fun x _ hx ↦ Fin.succ_ne_zero _ hx
  exact ⟨⟨σ, hinv, by rw [← hmap, Finset.card_insert_of_notMem h0not, Finset.card_map,
    M.card_openers_eq]⟩, hσ0⟩

/-- Action of `insertArcZero` on the complement of `{0, k.succ}`. -/
theorem insertArcZero_val_apply_mem {a b : ℕ} (M : PartialMatching a b) (k : Fin (a + 1))
    (x : Fin a) :
    (M.insertArcZero k).val.val (complZeroSuccOrderEmb k x) =
      complZeroSuccOrderEmb k (M.val x) := by
  classical
  have hne := complZeroSuccOrderEmb_ne k (M.val x)
  exact (Equiv.Perm.mul_apply _ _ _).trans
    (by rw [embed_apply_mem, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2])

/-- Delete the arc `(0, k.succ)` from `M : PartialMatching (a + 2) (b + 1)` satisfying
`M.val 0 = k.succ`. -/
noncomputable def deleteArcZero {a b : ℕ} (M : PartialMatching (a + 2) (b + 1)) (k : Fin (a + 1))
    (hk : M.val 0 = k.succ) : PartialMatching a b := by
  classical
  have hk0 : M.val k.succ = 0 := M.apply_eq_of_apply_eq hk
  let σ' : Equiv.Perm (Fin (a + 2)) := Equiv.swap (0 : Fin (a + 2)) k.succ * M.val
  have h0 : σ' 0 = 0 := by change Equiv.swap 0 k.succ (M.val 0) = 0; simp [hk]
  have hk' : σ' k.succ = k.succ := by
    change Equiv.swap 0 k.succ (M.val k.succ) = k.succ; simp [hk0]
  have hoth : ∀ y, y ≠ 0 → y ≠ k.succ → σ' y = M.val y := fun y hy0 hyk ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hyk (M.val.injective (h.trans hk0.symm)))
      (fun h ↦ hy0 (M.val.injective (h.trans hk.symm)))
  have hinv : Function.Involutive σ' := fun y ↦ by
    by_cases hy0 : y = 0; · subst hy0; rw [h0, h0]
    · by_cases hyk : y = k.succ; · subst hyk; rw [hk', hk']
      · rw [hoth y hy0 hyk, hoth (M.val y)
          (fun h ↦ hyk (M.val.injective (h.trans hk0.symm)))
          (fun h ↦ hy0 (M.val.injective (h.trans hk.symm))), M.apply_apply]
  have heq : M.openers.erase 0 = Finset.univ.filter fun y ↦ y < σ' y := by
    ext y; simp only [Finset.mem_erase, mem_openers_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hy0 : y = 0; · subst hy0; simp [h0]
    · by_cases hyk : y = k.succ; · subst hyk; simp [hk0, hk']
      · simp [hy0, hoth y hy0 hyk]
  have hcard : (Finset.univ.filter fun y : Fin (a + 2) ↦ y < σ' y).card = b := by
    rw [← heq, Finset.card_erase_of_mem (by simp [mem_openers_iff, hk]),
      M.card_openers_eq, Nat.add_sub_cancel]
  exact PartialMatching.restrict ⟨σ', hinv, hcard⟩ (complZeroSuccOrderEmb k) fun y hy ↦ by
    rw [range_complZeroSuccOrderEmb] at hy
    by_cases hy0 : y = 0; · subst hy0; exact h0
    · have hyk : y = k.succ := by_contra fun hne ↦ hy ⟨hy0, hne⟩
      subst hyk; exact hk'

/-- Action of `deleteArcZero` on the complement of `{0, k.succ}`. -/
theorem deleteArcZero_apply {a b : ℕ} (M : PartialMatching (a + 2) (b + 1)) (k : Fin (a + 1))
    (hk : M.val 0 = k.succ) (x : Fin a) :
    complZeroSuccOrderEmb k ((M.deleteArcZero k hk).val x) =
      M.val (complZeroSuccOrderEmb k x) := by
  classical
  dsimp [deleteArcZero]
  change (complZeroSuccOrderEmb k) ((PartialMatching.restrict _ (complZeroSuccOrderEmb k) _).val x)
    = _
  rw [restrict_apply]
  have hx := complZeroSuccOrderEmb_ne k x
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hx.2 (M.val.injective (h.trans (M.apply_eq_of_apply_eq hk).symm)))
    (fun h ↦ hx.1 (M.val.injective (h.trans hk.symm)))

/-- Bijection between partial matchings on `Fin (a + 2)` matching `0 ↔ k.succ` and partial
matchings on `Fin a` with one fewer arc. -/
noncomputable def arcZeroEquiv {a b : ℕ} (k : Fin (a + 1)) :
    {M : PartialMatching (a + 2) (b + 1) // M.val 0 = k.succ} ≃ PartialMatching a b where
  toFun M := M.val.deleteArcZero k M.property
  invFun M := M.insertArcZero k
  left_inv M := Subtype.ext (PartialMatching.ext (Equiv.ext fun y ↦ by
    by_cases hy0 : y =
        0; · subst hy0; rw [((M.val.deleteArcZero k M.property).insertArcZero k).property,
            M.property]
    · by_cases hyk : y = k.succ
      · subst hyk
        rw [((M.val.deleteArcZero k M.property).insertArcZero k).val.apply_eq_of_apply_eq
            ((M.val.deleteArcZero k M.property).insertArcZero k).property,
          M.val.apply_eq_of_apply_eq M.property]
      · obtain ⟨x, rfl⟩ := mem_range_complZeroSuccOrderEmb hy0 hyk
        rw [insertArcZero_val_apply_mem, deleteArcZero_apply]))
  right_inv M := PartialMatching.ext (Equiv.ext fun x ↦ (complZeroSuccOrderEmb k).injective (by
    rw [deleteArcZero_apply, insertArcZero_val_apply_mem]))

@[simp]
theorem arcZeroEquiv_symm_apply {a b : ℕ} (k : Fin (a + 1)) (M : PartialMatching a b) :
    (arcZeroEquiv k).symm M = M.insertArcZero k := rfl

private noncomputable def isoZeroEquiv (a b : ℕ) :
    {M : PartialMatching (a + 2) (b + 1) // M.val 0 = 0} ≃
      PartialMatching (a + 1) (b + 1) := by
  refine (Equiv.subtypeEquivRight fun M ↦ ?_).trans
    (isolatedComplementEquiv (Fin.succOrderEmb (a + 1)))
  refine ⟨fun h y hy ↦ ?_, fun h ↦ h 0 fun ⟨x, hx⟩ ↦ Fin.succ_ne_zero x hx⟩
  rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨x, rfl⟩
  · exact h
  · exact absurd ⟨x, rfl⟩ hy

private lemma isoZeroEquiv_symm_apply (a b : ℕ) (M : PartialMatching (a + 1) (b + 1)) :
    ((isoZeroEquiv a b).symm M).val = M.embed (Fin.succOrderEmb (a + 1)) := rfl

private lemma stat_insertZeroIso {a b : ℕ} (M : PartialMatching a b) :
    (M.embed (Fin.succOrderEmb a)).stat = M.stat + 2 * b := by
  rw [stat_embed]
  have hout : (Finset.univ.filter fun y : Fin (a + 1) ↦
      y ∉ Set.range (Fin.succOrderEmb a)) = {0} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Set.mem_range, Fin.coe_succOrderEmb]
    exact Fin.cases (by simp) (fun _ ↦ by simp) y
  have hf1 : (M.arcs.filter fun p ↦ (Fin.succOrderEmb a p.1) < 0 ∧
      0 < (Fin.succOrderEmb a p.2)) = ∅ := by ext p; simp
  have hf2 : (M.arcs.filter fun p ↦ 0 < Fin.succOrderEmb a p.1) = M.arcs := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact Fin.succ_pos _
  rw [hout, Finset.sum_singleton, hf1, hf2, Finset.card_empty, M.card_arcs_eq, zero_add]

private lemma card_filter_map {α β : Type*} (s : Finset α) (e : α ↪ β)
    (P : β → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (h : ∀ x ∈ s, P (e x) ↔ Q x) : ((s.map e).filter P).card = (s.filter Q).card := by
  symm
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_map] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, (h x hx.1).mpr hx.2⟩)
    (fun _ _ _ _ hxy ↦ e.injective hxy)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_map] at hy ⊢
      rcases hy.1 with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, (h x hx).mp hy.2⟩, rfl⟩)

private lemma card_insert_prod_filter {α : Type*} [DecidableEq α] (s : Finset α) (p₀ : α)
    (hp₀ : p₀ ∉ s) (P : α → α → Prop) [DecidableRel P]
    (h00 : ¬ P p₀ p₀) (hr : ∀ x ∈ s, ¬ P x p₀) :
    ((insert p₀ s ×ˢ insert p₀ s).filter fun r ↦ P r.1 r.2).card =
      ((s ×ˢ s).filter fun r ↦ P r.1 r.2).card + (s.filter fun y ↦ P p₀ y).card := by
  classical
  have hunion : (insert p₀ s ×ˢ insert p₀ s).filter (fun r ↦ P r.1 r.2) =
      ((s ×ˢ s).filter fun r ↦ P r.1 r.2) ∪
        ((s.filter fun y ↦ P p₀ y).map ⟨fun y ↦ (p₀, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨rfl | hx, rfl | hy⟩, hP⟩
      · exact absurd hP h00
      · exact Or.inr ⟨y, ⟨hy, hP⟩, rfl⟩
      · exact absurd hP (hr x hx)
      · exact Or.inl ⟨⟨hx, hy⟩, hP⟩
    · rintro (⟨⟨hx, hy⟩, hP⟩ | ⟨z, ⟨hz, hP⟩, hpair⟩)
      · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hP⟩
      · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr hz⟩, hP⟩
  rw [hunion, Finset.card_union_of_disjoint, Finset.card_map]
  exact Finset.disjoint_left.mpr fun ⟨x, y⟩ hx hy ↦ by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hx hy
    rcases hy with ⟨z, _, hpair⟩
    have hx0 : p₀ = x := (Prod.ext_iff.mp hpair).1
    exact hp₀ (hx0 ▸ hx.1.1)

private lemma card_insert_prod_filter_right {α : Type*} [DecidableEq α] (s : Finset α) (p₀ : α)
    (hp₀ : p₀ ∉ s) (P : α → α → Prop) [DecidableRel P]
    (h00 : ¬ P p₀ p₀) (hl : ∀ x ∈ s, ¬ P p₀ x) :
    ((insert p₀ s ×ˢ insert p₀ s).filter fun r ↦ P r.1 r.2).card =
      ((s ×ˢ s).filter fun r ↦ P r.1 r.2).card + (s.filter fun x ↦ P x p₀).card := by
  let swap : (α × α) ≃ (α × α) := Equiv.prodComm α α
  have hbij : ∀ s₁ s₂ : Finset α, ∀ Q : α → α → Prop, ∀ [DecidableRel Q],
      ((s₁ ×ˢ s₂).filter fun r ↦ Q r.1 r.2).card =
      ((s₂ ×ˢ s₁).filter fun r ↦ Q r.2 r.1).card := fun s₁ s₂ Q _ ↦
    Finset.card_bij (fun r _ ↦ swap r)
      (fun r h ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
      (fun _ _ _ _ h ↦ swap.injective h)
      (fun r h ↦ by simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
                    exact ⟨swap r, ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩)
  rw [hbij _ _ P, card_insert_prod_filter s p₀ hp₀ (fun a b ↦ P b a) h00 hl, hbij s s]

/-- Statistic shift under inserting the arc `(0, k.succ)` into `M : PartialMatching a b`. -/
theorem stat_insertArcZero {a b : ℕ} (M : PartialMatching a b) (k : Fin (a + 1)) :
    (M.insertArcZero k).val.stat = M.stat + k.val := by
  classical
  let M' := (M.insertArcZero k).val
  let e := complZeroSuccOrderEmb k
  let embP := prodOrderEmb e
  let p₀ : Fin (a + 2) × Fin (a + 2) := (0, k.succ)
  have harcs : M'.arcs = insert p₀ (M.arcs.map embP) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_insert, Prod.ext_iff, mem_arcs_iff, Finset.mem_map,
      embP, prodOrderEmb_apply, p₀]
    refine ⟨?_, ?_⟩
    · rintro ⟨huv, heq⟩
      by_cases hu0 : u = 0
      · exact Or.inl ⟨hu0, by subst hu0; rw [(M.insertArcZero k).property] at heq; exact heq.symm⟩
      · have huk : u ≠ k.succ := fun h ↦ by
          subst h; rw [M'.apply_eq_of_apply_eq (M.insertArcZero k).property] at heq
          rw [← heq] at huv; exact Nat.not_lt_zero _ huv
        obtain ⟨x, rfl⟩ := mem_range_complZeroSuccOrderEmb hu0 huk
        have hv : v = e (M.val x) := by rw [← heq, insertArcZero_val_apply_mem]
        subst hv; exact Or.inr ⟨(x, M.val x), ⟨e.lt_iff_lt.mp huv, rfl⟩, rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨x, y⟩, ⟨hxy, heq⟩, rfl, rfl⟩)
      · exact ⟨Fin.succ_pos _, (M.insertArcZero k).property⟩
      · exact ⟨e.lt_iff_lt.mpr hxy,
          by change M'.val (e x) = e y; rw [insertArcZero_val_apply_mem, heq]⟩
  have hiso : M'.isolated = M.isolated.map e.toEmbedding := by
    ext y
    simp only [mem_isolated_iff, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, h⟩ ↦ h ▸ by
      change M'.val (e x) = e x; rw [insertArcZero_val_apply_mem, hx]⟩
    have hy0 : y ≠ 0 := fun h ↦ by
      subst h; exact Fin.succ_ne_zero k ((M.insertArcZero k).property.symm.trans hy)
    have hyk : y ≠ k.succ := fun h ↦ by
      subst h
      exact Fin.succ_ne_zero k (hy.symm.trans (M'.apply_eq_of_apply_eq
          (M.insertArcZero k).property))
    obtain ⟨x, rfl⟩ := mem_range_complZeroSuccOrderEmb hy0 hyk
    rw [insertArcZero_val_apply_mem] at hy
    exact ⟨x, e.injective hy, rfl⟩
  have h0not : p₀ ∉ M.arcs.map embP := by
    simp only [Finset.mem_map, Prod.ext_iff, not_exists, not_and, embP, prodOrderEmb_apply, p₀]
    exact fun p _ h0 _ ↦ Fin.succ_ne_zero _ h0
  have hcr : M'.crossings = M.crossings +
      (M.arcs.filter fun p ↦ e p.1 < k.succ ∧ k.succ < e p.2).card +
      (M.isolated.filter fun c ↦ e c < k.succ).card := by
    rw [crossings_def, crossings_def, harcs, hiso,
      card_insert_prod_filter (M.arcs.map embP) p₀ h0not
        (fun r₁ r₂ ↦ r₁.1 < r₂.1 ∧ r₂.1 < r₁.2 ∧ r₁.2 < r₂.2)
        (fun h ↦ lt_irrefl _ h.1) (fun r _ h ↦ Nat.not_lt_zero _ h.1),
      card_map_arcs_arcs e M.arcs (fun r₁ r₂ ↦ r₁.1 < r₂.1 ∧ r₂.1 < r₁.2 ∧ r₁.2 < r₂.2)
        (fun r₁ r₂ ↦ r₁.1 < r₂.1 ∧ r₂.1 < r₁.2 ∧ r₁.2 < r₂.2) (fun _ _ ↦ by simp [e.lt_iff_lt]),
      card_filter_map M.arcs embP (fun y ↦ p₀.1 < y.1 ∧ y.1 < p₀.2 ∧ p₀.2 < y.2)
        (fun p ↦ e p.1 < k.succ ∧ k.succ < e p.2) fun p _ ↦ by
          simp only [embP, prodOrderEmb_apply, p₀]
          exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨Fin.succ_pos _, h.1, h.2⟩⟩,
      Finset.insert_eq, Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun r h₁ h₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h₁ h₂
          exact h0not (h₁.1.1 ▸ h₂.1.1)),
      card_map_arcs_iso e M.arcs M.isolated (fun r c ↦ r.1 < c ∧ c < r.2)
        (fun r c ↦ r.1 < c ∧ c < r.2) (fun _ _ ↦ by simp [e.lt_iff_lt])]
    have hc_sing : (({p₀} ×ˢ M.isolated.map e.toEmbedding).filter
        fun r ↦ r.1.1 < r.2 ∧ r.2 < r.1.2).card =
        (M.isolated.filter fun c ↦ e c < k.succ).card := by
      simp only [Finset.card_filter, Finset.sum_product, Finset.sum_singleton, Finset.sum_map,
        RelEmbedding.coe_toEmbedding, p₀]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [if_congr ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.succ_pos _, h⟩⟩ rfl rfl]
    change _ + (_ + _) = _; rw [hc_sing]; omega
  have hne : M'.nestings = M.nestings +
      (M.arcs.filter fun p ↦ e p.1 < k.succ ∧ e p.2 < k.succ).card := by
    rw [nestings_def, nestings_def, harcs, hiso,
      card_insert_prod_filter_right (M.arcs.map embP) p₀ h0not
        (fun r₁ r₂ ↦ r₂.1 < r₁.1 ∧ r₁.1 < r₁.2 ∧ r₁.2 < r₂.2)
        (fun h ↦ lt_irrefl _ h.1) (fun r _ h ↦ Nat.not_lt_zero _ h.1),
      card_map_arcs_arcs e M.arcs (fun r₁ r₂ ↦ r₂.1 < r₁.1 ∧ r₁.1 < r₁.2 ∧ r₁.2 < r₂.2)
        (fun r₁ r₂ ↦ r₂.1 < r₁.1 ∧ r₁.1 < r₁.2 ∧ r₁.2 < r₂.2) (fun _ _ ↦ by simp [e.lt_iff_lt]),
      card_filter_map M.arcs embP (fun x ↦ p₀.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < p₀.2)
        (fun p ↦ e p.1 < k.succ ∧ e p.2 < k.succ) fun p hp ↦ by
          have hlt := e.lt_iff_lt.mpr ((mem_arcs_iff M p).mp hp).1
          simp only [embP, prodOrderEmb_apply, p₀]
          exact ⟨fun ⟨_, _, h⟩ ↦ ⟨lt_trans hlt h, h⟩, fun ⟨_, h⟩ ↦ ⟨Fin.succ_pos _, hlt, h⟩⟩,
      Finset.insert_eq, Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun r h₁ h₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h₁ h₂
          exact h0not (h₁.1.1 ▸ h₂.1.1)),
      card_map_arcs_iso e M.arcs M.isolated (fun r c ↦ c < r.1 ∧ r.1 < r.2)
        (fun r c ↦ c < r.1 ∧ r.1 < r.2) (fun _ _ ↦ by simp [e.lt_iff_lt])]
    have hn_sing : (({p₀} ×ˢ M.isolated.map e.toEmbedding).filter
        fun r ↦ r.2 < r.1.1 ∧ r.1.1 < r.1.2).card = 0 := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_singleton]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [p₀]
    change _ + (_ + _) = _; rw [hn_sing]; omega
  have hcount :
      (M.arcs.filter fun p ↦ e p.1 < k.succ ∧ k.succ < e p.2).card +
        (M.isolated.filter fun c ↦ e c < k.succ).card +
        2 * (M.arcs.filter fun p ↦ e p.1 < k.succ ∧ e p.2 < k.succ).card = k.val := by
    let w : Fin a → ℕ := fun x ↦ if e x < k.succ then 1 else 0
    have hw_sum : ∑ x : Fin a, w x = k.val := by
      have hS : (Finset.univ.filter fun x : Fin a ↦ e x < k.succ) =
          Finset.univ.filter fun x : Fin a ↦ x.val < k.val := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e,
          complZeroSuccOrderEmb_apply, Fin.succ_lt_succ_iff]
        by_cases hx : x.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt _ _ hx]; exact iff_of_true hx hx
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hx)]
          exact iff_of_false (fun h ↦ hx (Nat.lt_of_succ_lt h)) hx
      have hmap : (Finset.univ.filter fun x : Fin a ↦ x.val < k.val).map
          Fin.valEmbedding = Finset.range k.val := by
        ext n; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
          fun hn ↦ ⟨⟨n, lt_of_lt_of_le hn (Nat.le_of_lt_succ k.isLt)⟩, hn, rfl⟩⟩
      rw [← Finset.card_filter, hS, ← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]
    have harcs_sum : ∑ p ∈ M.arcs, (w p.1 + w p.2) =
        (M.arcs.filter fun p ↦ e p.1 < k.succ ∧ k.succ < e p.2).card +
        2 * (M.arcs.filter fun p ↦ e p.1 < k.succ ∧ e p.2 < k.succ).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : e p.1 < e p.2 := e.lt_iff_lt.mpr ((mem_arcs_iff M p).mp hp).1
      have hne2 : e p.2 ≠ k.succ := (complZeroSuccOrderEmb_ne k p.2).2
      dsimp only [w]
      by_cases h1 : e p.1 < k.succ <;> by_cases h2 : e p.2 < k.succ
      · simp [h1, h2, not_lt_of_gt h2]
      · simp [h1, h2, lt_of_le_of_ne (not_lt.mp h2) hne2.symm]
      · exact absurd (lt_trans hlt h2) h1
      · simp [h1, h2]
    have hiso_sum : ∑ c ∈ M.isolated, w c = (M.isolated.filter fun c ↦ e c < k.succ).card := by
      rw [Finset.card_filter]
    have hw := M.sum_univ_eq_sum_arcs_add_isolated w
    rw [hw_sum, harcs_sum, hiso_sum] at hw; omega
  rw [stat_def, stat_def, hcr, hne]; omega

/-! ### $q$-enumeration of partial matchings -/

/-- Exact $q$-enumeration of partial matchings on `Fin a` with `b` arcs over any commutative
ring `R`:
$$\sum_{M \in \mathrm{Mat}_{a,b}} q^{\mathrm{stat}(M)} =
\begin{bmatrix} a \\ 2b \end{bmatrix}_q [2b - 1]_q!!$$ -/
theorem _root_.TauCeti.sum_q_pow_stat_partialMatching {R : Type*} [CommRing R] (q : R)
    (a b : ℕ) :
    ∑ M : PartialMatching a b, q ^ M.stat =
      QAnalogue.qBinom q a (2 * b) * QCalculus.qDoubleFactorialOdd q b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    cases b with
    | zero =>
      have harcs : (default : PartialMatching a 0).arcs = ∅ :=
        Finset.card_eq_zero.mp (default : PartialMatching a 0).card_arcs_eq
      simp [stat_eq_sum_arcStat, harcs]
    | succ b =>
      cases a with
      | zero => have := isEmpty_of_lt (by omega : 0 < 2 * (b + 1)); simp
      | succ a =>
        cases a with
        | zero =>
          have := isEmpty_of_lt (by omega : 1 < 2 * (b + 1))
          simp [QAnalogue.qBinom_eq_zero_of_lt q (by omega : 1 < 2 * (b + 1))]
        | succ a =>
          have hfib :
              ∑ M : PartialMatching (a + 2) (b + 1), q ^ M.stat =
                (∑ M : {M : PartialMatching (a + 2) (b + 1) // M.val 0 = 0}, q ^ M.val.stat) +
                ∑ k : Fin (a + 1),
                  ∑ M : {M : PartialMatching (a + 2) (b + 1) // M.val 0 = k.succ},
                    q ^ M.val.stat := by
            rw [← Finset.sum_fiberwise (Finset.univ : Finset (PartialMatching (a + 2) (b + 1)))
              (fun M ↦ M.val 0) (fun M ↦ q ^ M.stat), Fin.sum_univ_succ]
            congr 1
            · rw [← Finset.sum_coe_sort]
              exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_coe_sort]
              exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
          have hiso :
              (∑ M : {M : PartialMatching (a + 2) (b + 1) // M.val 0 = 0}, q ^ M.val.stat) =
                q ^ (2 * (b + 1)) * (QAnalogue.qBinom q (a + 1) (2 * (b + 1)) *
                  QCalculus.qDoubleFactorialOdd q (b + 1)) := by
            rw [← Equiv.sum_comp (isoZeroEquiv a b).symm]
            simp_rw [isoZeroEquiv_symm_apply, stat_insertZeroIso, add_comm _ (2 * (b + 1)),
              pow_add, ← Finset.mul_sum, ih (a + 1) (by omega) (b + 1)]
          have harc :
              (∑ k : Fin (a + 1),
                ∑ M : {M : PartialMatching (a + 2) (b + 1) // M.val 0 = k.succ}, q ^ M.val.stat) =
                QAnalogue.qInt q (a + 1) *
                  (QAnalogue.qBinom q a (2 * b) * QCalculus.qDoubleFactorialOdd q b) := by
            have hinner : ∀ k : Fin (a + 1),
                (∑ M : {M : PartialMatching (a + 2) (b + 1) // M.val 0 = k.succ}, q ^ M.val.stat) =
                  q ^ k.val * (QAnalogue.qBinom q a (2 * b) *
                    QCalculus.qDoubleFactorialOdd q b) := fun k ↦ by
              rw [← Equiv.sum_comp (arcZeroEquiv k).symm]
              simp_rw [arcZeroEquiv_symm_apply, stat_insertArcZero, add_comm _ k.val, pow_add,
                ← Finset.mul_sum, ih a (by omega) b]
            simp_rw [hinner, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def]
          have habs :
              QAnalogue.qInt q (a + 1) * QAnalogue.qBinom q a (2 * b) =
                QAnalogue.qBinom q (a + 1) (2 * b + 1) * QAnalogue.qInt q (2 * b + 1) := by
            simpa using (QAnalogue.qBinom_succ_mul_qInt q a (2 * b)).symm
          rw [hfib, hiso, harc, show 2 * (b + 1) = (2 * b + 1) + 1 by omega]
          calc
            q ^ (2 * b + 1 + 1) * (QAnalogue.qBinom q (a + 1) (2 * b + 1 + 1) *
                  QCalculus.qDoubleFactorialOdd q (b + 1)) +
                QAnalogue.qInt q (a + 1) * (QAnalogue.qBinom q a (2 * b) *
                  QCalculus.qDoubleFactorialOdd q b)
              = q ^ (2 * b + 1 + 1) * QAnalogue.qBinom q (a + 1) (2 * b + 1 + 1) *
                  QCalculus.qDoubleFactorialOdd q (b + 1) +
                (QAnalogue.qInt q (a + 1) * QAnalogue.qBinom q a (2 * b)) *
                  QCalculus.qDoubleFactorialOdd q b := by ring
            _ = (q ^ (2 * b + 1 + 1) * QAnalogue.qBinom q (a + 1) (2 * b + 1 + 1) +
                  QAnalogue.qBinom q (a + 1) (2 * b + 1)) *
                  QCalculus.qDoubleFactorialOdd q (b + 1) := by
                  rw [habs, mul_assoc (QAnalogue.qBinom _ _ _), mul_comm (QAnalogue.qInt _ _),
                    ← QCalculus.qDoubleFactorialOdd_succ]; ring
            _ = QAnalogue.qBinom q (a + 2) (2 * b + 1 + 1) *
                  QCalculus.qDoubleFactorialOdd q (b + 1) := by
                  rw [← QAnalogue.qBinom_succ_succ]

/-- Cardinality of `PartialMatching a b` (obtained by specializing $q = 1$ in
`sum_q_pow_stat_partialMatching`):
$$|\mathrm{Mat}_{a,b}| = \binom{a}{2b} (2b - 1)!!.$$ -/
theorem _root_.TauCeti.card_partialMatching (a b : ℕ) :
    Fintype.card (PartialMatching a b) = Nat.choose a (2 * b) * (2 * b - 1)‼ := by
  cases b with
  | zero => simp
  | succ b =>
    have h := TauCeti.sum_q_pow_stat_partialMatching (1 : ℤ) a (b + 1)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      QAnalogue.qBinom_one_left, QCalculus.qDoubleFactorialOdd_one_left, Nat.succ_ne_zero,
      ↓reduceIte] at h
    exact_mod_cast h

end PartialMatching

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete partial matching on `Fin 4` with 2 crossing arcs `(0, 2)` and `(1, 3)`, witnessing
non-vacuity of `PartialMatching 4 2` and positive crossing statistic. -/
def crossingWitnessPartialMatching : PartialMatching 4 2 :=
  ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3,
    fun x ↦ by fin_cases x <;> rfl,
    by
      rw [Finset.card_eq_two]
      refine ⟨0, 1, by decide, ?_⟩
      ext x; fin_cases x <;> decide⟩

/-- The witness `crossingWitnessPartialMatching` has `stat = 1`. -/
@[simp]
theorem crossingWitnessPartialMatching_stat :
    crossingWitnessPartialMatching.stat = 1 := by
  have harcs : crossingWitnessPartialMatching.arcs = {(0, 2), (1, 3)} := by
    ext ⟨u, v⟩
    simp only [PartialMatching.mem_arcs_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    fin_cases u <;> fin_cases v <;> decide
  have hiso : crossingWitnessPartialMatching.isolated = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x
    fin_cases x <;> decide
  rw [PartialMatching.stat_def, PartialMatching.crossings_def, PartialMatching.nestings_def,
    harcs, hiso]
  decide

/-- Non-tautology witness: the identity permutation on `Fin 4` is not a partial matching with
`1` arc. -/
theorem not_isPartialMatching_witness :
    ∃ f : Equiv.Perm (Fin 4), ¬ IsPartialMatching 4 1 f :=
  ⟨1, fun h ↦ absurd h.2 (by decide)⟩

end Witnesses

end TauCeti
