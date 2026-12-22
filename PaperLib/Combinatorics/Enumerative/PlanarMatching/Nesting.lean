module

public import TauCeti.Combinatorics.PlanarMatching.Glue

/-!
# Arc Geometry, Enclosure Order, and Irreducibility of Planar Matchings

Given a planar matching `x : TauCeti.PlanarMatching k` on `Fin k`, every boundary point `a` belongs
to a unique arc `{a, x.1.val a}` with distinct endpoints. Orienting each arc from its smaller
endpoint to its larger endpoint partitions `Fin k` into **openers** (`IsOpener`, `a < x.1.val a`)
and **closers** (`IsCloser`, `x.1.val a < a`) with canonical endpoints `leftEnd` and `rightEnd`.
We prove endpoint parity (`odd_val_add`, `even_val_iff_odd_apply`, `odd_val_iff_even_apply`) and
opener-closer balance (`card_isOpener_mul_two`, `card_isCloser_mul_two`,
`card_isOpener_eq_card_isCloser`), together with a counterexample showing that crossing perfect
matchings on `Fin 4` violate endpoint parity (`exists_perfectMatching_not_odd_val_add`). We
establish the laminar trichotomy of planar arcs
(`arc_trichotomy`), the strict partial order of arc enclosure (`Encloses`,
`instIsStrictOrderEncloses`), the consecutive-endpoint characterization of innermost arcs
(`forall_not_encloses_iff`), and the nesting-depth statistic (`nestingDepth`) together with its
partner invariance, strict monotonicity under enclosure, reflection invariance, and explicit value
on `nested n`. Finally, we construct the empty matching (`empty`), juxtaposition unit and reflection
laws (`append_empty`, `empty_append`, `reflect_append`), outer arc wrapping (`nest`), and the
irreducibility predicate (`IsIrreducible`), proving the prefix non-invariance criterion
(`val_zero_eq_last_iff_forall_prefix`, `isIrreducible_succ_succ_iff_forall_prefix`) and the
canonical equivalence `nestEquiv` between `PlanarMatching k` and irreducible matchings on `k + 2`
points.

## Main declarations

- `PaperLib.PlanarMatching.IsOpener`, `PaperLib.PlanarMatching.IsCloser`: arc openers and closers.
- `PaperLib.PlanarMatching.leftEnd`, `PaperLib.PlanarMatching.rightEnd`: canonical left and right
  endpoints of the arc through a boundary point.
- `PaperLib.PlanarMatching.odd_val_add`, `PaperLib.PlanarMatching.even_val_iff_odd_apply`,
  `PaperLib.PlanarMatching.odd_val_iff_even_apply`,
  `PaperLib.PlanarMatching.card_isOpener_mul_two`, `PaperLib.PlanarMatching.card_isCloser_mul_two`,
  `PaperLib.PlanarMatching.card_isOpener_eq_card_isCloser`,
  `PaperLib.PlanarMatching.exists_perfectMatching_not_odd_val_add`: endpoint parity, opener-closer
  balance, and separation from general perfect matchings on `Fin 4`.
- `PaperLib.PlanarMatching.arc_trichotomy`: laminar trichotomy of arc intervals into equal,
  disjoint, or strictly nested spans.
- `PaperLib.PlanarMatching.Encloses`, `PaperLib.PlanarMatching.instIsStrictOrderEncloses`,
  `PaperLib.PlanarMatching.encloses_iff_mem_Ioo`, `PaperLib.PlanarMatching.forall_not_encloses_iff`:
  strict arc enclosure order and characterization of minimal (innermost) cups.
- `PaperLib.PlanarMatching.nestingDepth`, `PaperLib.PlanarMatching.nestingDepth_lt_of_encloses`,
  `PaperLib.PlanarMatching.nestingDepth_reflect`, `PaperLib.PlanarMatching.nestingDepth_nested`:
  nesting depth of a boundary point and its order and symmetry properties.
- `PaperLib.PlanarMatching.empty`, `PaperLib.PlanarMatching.instUniqueZero`,
  `PaperLib.PlanarMatching.append_empty`, `PaperLib.PlanarMatching.empty_append`,
  `PaperLib.PlanarMatching.reflect_append`: empty planar matching and juxtaposition symmetries.
- `PaperLib.PlanarMatching.nest`, `PaperLib.PlanarMatching.IsIrreducible`,
  `PaperLib.PlanarMatching.val_zero_eq_last_iff_forall_prefix`,
  `PaperLib.PlanarMatching.isIrreducible_succ_succ_iff_forall_prefix`,
  `PaperLib.PlanarMatching.nestEquiv`: outer arc wrapping, irreducibility, prefix-invariance
  equivalence, and outer-wrapping bijection.

## References

* Célia Biane, Greg Hampikian, Sergey Kirgizov, Khaydar Nurligareev, *Endhered patterns in
  matchings and RNA*, arXiv:2404.18802 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PlanarMatching

open Equiv Finset
open TauCeti
open TauCeti.PlanarMatching

section Endpoints
variable {k : ℕ}

/-! ### Arc openers, closers, and canonical endpoints -/

/-- A boundary point `a` of a planar matching `x` is an **opener** when it strictly precedes its
partner (`a < x.1.val a`). -/
def IsOpener (x : PlanarMatching k) (a : Fin k) : Prop := a < x.val.val a

/-- Decidability of `PaperLib.PlanarMatching.IsOpener`. -/
instance instDecidableIsOpener (x : PlanarMatching k) (a : Fin k) : Decidable (IsOpener x a) :=
  inferInstanceAs (Decidable (a < x.val.val a))

/-- A boundary point `a` of a planar matching `x` is a **closer** when its partner strictly
precedes it (`x.1.val a < a`). -/
def IsCloser (x : PlanarMatching k) (a : Fin k) : Prop := x.val.val a < a

/-- Decidability of `PaperLib.PlanarMatching.IsCloser`. -/
instance instDecidableIsCloser (x : PlanarMatching k) (a : Fin k) : Decidable (IsCloser x a) :=
  inferInstanceAs (Decidable (x.val.val a < a))

/-- Characterization of an opener as a boundary point strictly preceding its partner. -/
@[simp, grind =]
theorem isOpener_iff {x : PlanarMatching k} {a : Fin k} : IsOpener x a ↔ a < x.val.val a := Iff.rfl

/-- Characterization of a closer as a boundary point strictly following its partner. -/
@[simp, grind =]
theorem isCloser_iff {x : PlanarMatching k} {a : Fin k} : IsCloser x a ↔ x.val.val a < a := Iff.rfl

/-- Every non-opener of a planar matching is a closer, and vice versa. -/
theorem not_isOpener_iff_isCloser {x : PlanarMatching k} {a : Fin k} :
    ¬ IsOpener x a ↔ IsCloser x a := by
  rw [isOpener_iff, isCloser_iff, not_lt]
  exact ⟨fun h ↦ h.lt_of_ne (x.val.apply_ne a), le_of_lt⟩

/-- Every non-closer of a planar matching is an opener, and vice versa. -/
theorem not_isCloser_iff_isOpener {x : PlanarMatching k} {a : Fin k} :
    ¬ IsCloser x a ↔ IsOpener x a := by rw [← not_isOpener_iff_isCloser, not_not]

/-- Every boundary point of a planar matching is either an opener or a closer. -/
theorem isOpener_or_isCloser (x : PlanarMatching k) (a : Fin k) :
    IsOpener x a ∨ IsCloser x a := by
  by_cases ha : IsOpener x a
  · exact .inl ha
  · exact .inr (not_isOpener_iff_isCloser.mp ha)

/-- The partner of `a` is an opener if and only if `a` is a closer. -/
theorem isOpener_apply_iff_isCloser {x : PlanarMatching k} {a : Fin k} :
    IsOpener x (x.val.val a) ↔ IsCloser x a := by simp [isOpener_iff, isCloser_iff]

/-- The partner of `a` is a closer if and only if `a` is an opener. -/
theorem isCloser_apply_iff_isOpener {x : PlanarMatching k} {a : Fin k} :
    IsCloser x (x.val.val a) ↔ IsOpener x a := by simp [isOpener_iff, isCloser_iff]

/-- Non-vacuity and non-tautology witness for `IsOpener` and `IsCloser` on `PlanarMatching 4`. -/
private theorem exists_isOpener_and_isCloser :
    ∃ x : PlanarMatching 4,
      (∃ a : Fin 4, IsOpener x a ∧ ¬ IsCloser x a) ∧
        (∃ b : Fin 4, IsCloser x b ∧ ¬ IsOpener x b) := by
  refine ⟨nested 2, ⟨0, ?_, ?_⟩, ⟨Fin.last 3, ?_, ?_⟩⟩ <;> simp [nested_val]

/-- The **canonical left endpoint** `min a (x.1.val a)` of the arc of `x` through `a`. -/
def leftEnd (x : PlanarMatching k) (a : Fin k) : Fin k := min a (x.val.val a)

/-- The **canonical right endpoint** `max a (x.1.val a)` of the arc of `x` through `a`. -/
def rightEnd (x : PlanarMatching k) (a : Fin k) : Fin k := max a (x.val.val a)

/-- Definitional unfolding of `PaperLib.PlanarMatching.leftEnd`. -/
theorem leftEnd_def (x : PlanarMatching k) (a : Fin k) : leftEnd x a = min a (x.val.val a) := (rfl)

/-- Definitional unfolding of `PaperLib.PlanarMatching.rightEnd`. -/
theorem rightEnd_def (x : PlanarMatching k) (a : Fin k) : rightEnd x a = max a (x.val.val a) :=
    (rfl)

/-- The canonical left endpoint of the arc through `a` is at most `a`. -/
theorem leftEnd_le_self (x : PlanarMatching k) (a : Fin k) : leftEnd x a ≤ a :=
  min_le_left a (x.val.val a)

/-- The point `a` is at most the canonical right endpoint of its arc. -/
theorem self_le_rightEnd (x : PlanarMatching k) (a : Fin k) : a ≤ rightEnd x a :=
  le_max_left a (x.val.val a)

/-- At an opener `a`, the canonical left endpoint equals `a`. -/
theorem leftEnd_eq_of_isOpener {x : PlanarMatching k} {a : Fin k} (ha : IsOpener x a) :
    leftEnd x a = a := min_eq_left ha.le

/-- At an opener `a`, the canonical right endpoint equals `x.1.val a`. -/
theorem rightEnd_eq_of_isOpener {x : PlanarMatching k} {a : Fin k} (ha : IsOpener x a) :
    rightEnd x a = x.val.val a := max_eq_right ha.le

/-- At a closer `a`, the canonical left endpoint equals `x.1.val a`. -/
theorem leftEnd_eq_of_isCloser {x : PlanarMatching k} {a : Fin k} (ha : IsCloser x a) :
    leftEnd x a = x.val.val a := min_eq_right ha.le

/-- At a closer `a`, the canonical right endpoint equals `a`. -/
theorem rightEnd_eq_of_isCloser {x : PlanarMatching k} {a : Fin k} (ha : IsCloser x a) :
    rightEnd x a = a := max_eq_left ha.le

/-- The canonical left endpoint of any arc strictly precedes its canonical right endpoint. -/
theorem leftEnd_lt_rightEnd (x : PlanarMatching k) (a : Fin k) : leftEnd x a < rightEnd x a := by
  rw [leftEnd_def, rightEnd_def, min_lt_max]
  exact (x.val.apply_ne a).symm

/-- Partner invariance of the canonical left endpoint. -/
@[simp, grind =]
theorem leftEnd_apply (x : PlanarMatching k) (a : Fin k) :
    leftEnd x (x.val.val a) = leftEnd x a := by
  rw [leftEnd_def, leftEnd_def, x.val.apply_apply, min_comm]

/-- Partner invariance of the canonical right endpoint. -/
@[simp, grind =]
theorem rightEnd_apply (x : PlanarMatching k) (a : Fin k) :
    rightEnd x (x.val.val a) = rightEnd x a := by
  rw [rightEnd_def, rightEnd_def, x.val.apply_apply, max_comm]

/-- The partner of the canonical left endpoint is the canonical right endpoint. -/
@[simp, grind =]
theorem val_leftEnd (x : PlanarMatching k) (a : Fin k) :
    x.val.val (leftEnd x a) = rightEnd x a := by
  rcases isOpener_or_isCloser x a with ha | ha
  · rw [leftEnd_eq_of_isOpener ha, rightEnd_eq_of_isOpener ha]
  · rw [leftEnd_eq_of_isCloser ha, rightEnd_eq_of_isCloser ha, x.val.apply_apply]

/-- The partner of the canonical right endpoint is the canonical left endpoint. -/
@[simp, grind =]
theorem val_rightEnd (x : PlanarMatching k) (a : Fin k) :
    x.val.val (rightEnd x a) = leftEnd x a := by
  rcases isOpener_or_isCloser x a with ha | ha
  · rw [leftEnd_eq_of_isOpener ha, rightEnd_eq_of_isOpener ha, x.val.apply_apply]
  · rw [leftEnd_eq_of_isCloser ha, rightEnd_eq_of_isCloser ha]

/-- Idempotence of `leftEnd`. -/
@[simp]
theorem leftEnd_leftEnd (x : PlanarMatching k) (a : Fin k) :
    leftEnd x (leftEnd x a) = leftEnd x a := by
  rw [leftEnd_def, val_leftEnd, min_eq_left (leftEnd_lt_rightEnd x a).le]

/-- Idempotence of `rightEnd`. -/
@[simp]
theorem rightEnd_rightEnd (x : PlanarMatching k) (a : Fin k) :
    rightEnd x (rightEnd x a) = rightEnd x a := by
  rw [rightEnd_def, val_rightEnd, max_eq_left (leftEnd_lt_rightEnd x a).le]

/-- Taking `leftEnd` after `rightEnd` recovers `leftEnd`. -/
@[simp]
theorem leftEnd_rightEnd (x : PlanarMatching k) (a : Fin k) :
    leftEnd x (rightEnd x a) = leftEnd x a := by rw [← val_leftEnd, leftEnd_apply, leftEnd_leftEnd]

/-- Taking `rightEnd` after `leftEnd` recovers `rightEnd`. -/
@[simp]
theorem rightEnd_leftEnd (x : PlanarMatching k) (a : Fin k) :
    rightEnd x (leftEnd x a) = rightEnd x a := by
  rw [← val_rightEnd, rightEnd_apply, rightEnd_rightEnd]

/-- The canonical left endpoint of any arc is an opener. -/
theorem isOpener_leftEnd (x : PlanarMatching k) (a : Fin k) : IsOpener x (leftEnd x a) := by
  rw [isOpener_iff, val_leftEnd]
  exact leftEnd_lt_rightEnd x a

/-- The canonical right endpoint of any arc is a closer. -/
theorem isCloser_rightEnd (x : PlanarMatching k) (a : Fin k) : IsCloser x (rightEnd x a) := by
  rw [isCloser_iff, val_rightEnd]
  exact leftEnd_lt_rightEnd x a

/-- Two boundary points have the same canonical left endpoint if and only if they belong to the
same arc (`b = a ∨ b = x.1.val a`). -/
theorem leftEnd_eq_leftEnd_iff {x : PlanarMatching k} {a b : Fin k} :
    leftEnd x a = leftEnd x b ↔ b = a ∨ b = x.val.val a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hr : rightEnd x a = rightEnd x b := by rw [← val_leftEnd, ← val_leftEnd, h]
    rcases isOpener_or_isCloser x b with hb | hb
    · rw [← leftEnd_eq_of_isOpener hb, ← h, leftEnd_def]
      exact min_choice a (x.val.val a)
    · rw [← rightEnd_eq_of_isCloser hb, ← hr, rightEnd_def]
      exact max_choice a (x.val.val a)
  · rintro (rfl | rfl)
    · rfl
    · exact (leftEnd_apply x a).symm

/-- Two boundary points have the same canonical right endpoint if and only if they belong to the
same arc (`b = a ∨ b = x.1.val a`). -/
theorem rightEnd_eq_rightEnd_iff {x : PlanarMatching k} {a b : Fin k} :
    rightEnd x a = rightEnd x b ↔ b = a ∨ b = x.val.val a := by
  rw [← val_leftEnd, ← val_leftEnd, x.val.val.injective.eq_iff, leftEnd_eq_leftEnd_iff]

/-! ### Endpoint parity and opener-closer balance -/

/-- **Endpoint parity**: for every boundary point `a` of a planar matching `x`, the sum of `a` and
its partner `x.1.val a` is odd. -/
theorem odd_val_add (x : PlanarMatching k) (a : Fin k) : Odd ((x.val.val a : ℕ) + (a : ℕ)) := by
  wlog ha : a < x.val.val a generalizing a
  · have ha' : x.val.val a < x.val.val (x.val.val a) := by
      rw [x.val.apply_apply]
      exact (not_lt.mp ha).lt_of_ne (x.val.apply_ne a)
    simpa only [x.val.apply_apply, add_comm] using this (x.val.val a) ha'
  have hmaps : ∀ b ∈ Finset.Ioo a (x.val.val a), x.val.val b ∈ Finset.Ioo a (x.val.val a) := by
    intro b hb
    rw [Finset.mem_Ioo] at hb ⊢
    exact x.val_apply_mem_Ioo hb.1 hb.2
  obtain ⟨m, hm⟩ := x.val.prop.even_card_of_mapsTo hmaps
  rw [Fin.card_Ioo] at hm
  have _hlt : (a : ℕ) < (x.val.val a : ℕ) := Fin.lt_def.mp ha
  exact ⟨(a : ℕ) + m, by omega⟩

/-- A boundary point `a` of a planar matching has an even index if and only if its partner has an
odd index. -/
theorem even_val_iff_odd_apply {x : PlanarMatching k} {a : Fin k} :
    Even (a : ℕ) ↔ Odd (x.val.val a : ℕ) := by
  obtain ⟨m, hm⟩ := odd_val_add x a
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩⟩

/-- A boundary point `a` of a planar matching has an odd index if and only if its partner has an
even index. -/
theorem odd_val_iff_even_apply {x : PlanarMatching k} {a : Fin k} :
    Odd (a : ℕ) ↔ Even (x.val.val a : ℕ) := by
  obtain ⟨m, hm⟩ := odd_val_add x a
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩⟩

/-- **Opener-closer balance**: twice the number of openers of a planar matching on `k` boundary
points equals `k`. -/
theorem card_isOpener_mul_two (x : PlanarMatching k) : #{a : Fin k | IsOpener x a} * 2 = k := by
  have hbij : #{a : Fin k | ¬ IsOpener x a} = #{a : Fin k | IsOpener x a} := by
    refine Finset.card_nbij' x.val.val x.val.val (fun a ha ↦ ?_) (fun a ha ↦ ?_)
      (fun a _ ↦ x.val.apply_apply a) (fun a _ ↦ x.val.apply_apply a)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        not_isOpener_iff_isCloser, isOpener_apply_iff_isCloser] at ha ⊢
      exact ha
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        not_isOpener_iff_isCloser, isCloser_apply_iff_isOpener] at ha ⊢
      exact ha
  have htot : #{a : Fin k | IsOpener x a} + #{a : Fin k | ¬ IsOpener x a} =
      #(Finset.univ : Finset (Fin k)) :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (IsOpener x)
  rw [hbij, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- Twice the number of closers of a planar matching on `k` boundary points equals `k`. -/
theorem card_isCloser_mul_two (x : PlanarMatching k) : #{a : Fin k | IsCloser x a} * 2 = k := by
  have hcongr : ({a : Fin k | IsCloser x a} : Finset (Fin k)) =
      ({a : Fin k | ¬ IsOpener x a} : Finset (Fin k)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, not_isOpener_iff_isCloser]
  have htot : #{a : Fin k | IsOpener x a} + #{a : Fin k | ¬ IsOpener x a} =
      #(Finset.univ : Finset (Fin k)) :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (IsOpener x)
  have hop := card_isOpener_mul_two x
  rw [← hcongr, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- The set of openers and the set of closers of a planar matching have equal cardinality. -/
theorem card_isOpener_eq_card_isCloser (x : PlanarMatching k) :
    #{a : Fin k | IsOpener x a} = #{a : Fin k | IsCloser x a} := by
  have hop := card_isOpener_mul_two x
  have hcl := card_isCloser_mul_two x
  omega

/-- Endpoint parity separates planar matchings from general perfect matchings on `Fin 4`: the
crossing matching `(0 2)(1 3)` pairs `0` with `2`, whose sum `2` is not odd. -/
theorem exists_perfectMatching_not_odd_val_add :
    ∃ (D : PerfectMatching (Fin 4)) (a : Fin 4), ¬ Odd ((D.val a : ℕ) + (a : ℕ)) :=
  ⟨⟨swap 0 2 * swap 1 3, by decide⟩, 0, by decide⟩

/-! ### Laminar trichotomy of planar arcs -/

private theorem disjoint_or_nested_of_leftEnd_lt {x : PlanarMatching k} {a b : Fin k}
    (hlt : leftEnd x a < leftEnd x b) :
    rightEnd x a < leftEnd x b ∨ (leftEnd x a < leftEnd x b ∧ rightEnd x b < rightEnd x a) := by
  rcases lt_trichotomy (rightEnd x a) (leftEnd x b) with hdisj | heq | hin
  · exact .inl hdisj
  · exfalso
    have hc : IsCloser x (rightEnd x a) := isCloser_rightEnd x a
    have ho : IsOpener x (leftEnd x b) := isOpener_leftEnd x b
    rw [heq] at hc
    exact lt_asymm ho hc
  · refine .inr ⟨hlt, ?_⟩
    rw [← val_leftEnd] at hin ⊢
    have hmem := x.val_apply_mem_Ioo hlt hin
    rw [val_leftEnd] at hmem
    exact hmem.2

/-- **Laminar trichotomy of planar arcs**: for any two boundary points `a` and `b` of a planar
matching `x`, the arc spans `[leftEnd x a, rightEnd x a]` and `[leftEnd x b, rightEnd x b]` are
either equal, strictly disjoint, or strictly nested one inside the other. -/
theorem arc_trichotomy (x : PlanarMatching k) (a b : Fin k) :
    (leftEnd x a = leftEnd x b ∧ rightEnd x a = rightEnd x b) ∨
      (rightEnd x a < leftEnd x b ∨ rightEnd x b < leftEnd x a) ∨
      ((leftEnd x a < leftEnd x b ∧ rightEnd x b < rightEnd x a) ∨
        (leftEnd x b < leftEnd x a ∧ rightEnd x a < rightEnd x b)) := by
  rcases lt_trichotomy (leftEnd x a) (leftEnd x b) with hlt | heq | hgt
  · rcases disjoint_or_nested_of_leftEnd_lt hlt with hdisj | hnest
    · exact .inr (.inl (.inl hdisj))
    · exact .inr (.inr (.inl hnest))
  · exact .inl ⟨heq, by rw [← val_leftEnd, ← val_leftEnd, heq]⟩
  · rcases disjoint_or_nested_of_leftEnd_lt hgt with hdisj | hnest
    · exact .inr (.inl (.inr hdisj))
    · exact .inr (.inr (.inr hnest))

/-! ### Strict arc enclosure and nesting depth -/

/-- The arc of `a` **strictly encloses** the arc of `b` in the planar matching `x` when
`leftEnd x a < leftEnd x b` and `rightEnd x b < rightEnd x a`. -/
def Encloses (x : PlanarMatching k) (a b : Fin k) : Prop :=
  leftEnd x a < leftEnd x b ∧ rightEnd x b < rightEnd x a

/-- Decidability of `PaperLib.PlanarMatching.Encloses`. -/
instance instDecidableEncloses (x : PlanarMatching k) (a b : Fin k) : Decidable (Encloses x a b) :=
  inferInstanceAs (Decidable (leftEnd x a < leftEnd x b ∧ rightEnd x b < rightEnd x a))

/-- Characterization of strict arc enclosure via canonical left and right endpoints. -/
@[grind =]
theorem encloses_iff {x : PlanarMatching k} {a b : Fin k} :
    Encloses x a b ↔ leftEnd x a < leftEnd x b ∧ rightEnd x b < rightEnd x a := Iff.rfl

/-- Strict arc enclosure is a strict partial order on `Fin k`. -/
instance instIsStrictOrderEncloses (x : PlanarMatching k) : IsStrictOrder (Fin k) (Encloses x) where
  irrefl _ h := lt_irrefl _ h.1
  trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Strict arc enclosure is invariant under replacing the outer point by its partner. -/
theorem encloses_apply_left (x : PlanarMatching k) (a b : Fin k) :
    Encloses x (x.val.val a) b ↔ Encloses x a b := by simp [encloses_iff]

/-- Strict arc enclosure is invariant under replacing the inner point by its partner. -/
theorem encloses_apply_right (x : PlanarMatching k) (a b : Fin k) :
    Encloses x a (x.val.val b) ↔ Encloses x a b := by simp [encloses_iff]

/-- The arc of `a` strictly encloses the arc of `b` if and only if `b` lies strictly inside the
open interval `(leftEnd x a, rightEnd x a)`. -/
theorem encloses_iff_mem_Ioo {x : PlanarMatching k} {a b : Fin k} :
    Encloses x a b ↔ b ∈ Set.Ioo (leftEnd x a) (rightEnd x a) := by
  rw [encloses_iff, Set.mem_Ioo]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.trans_le (leftEnd_le_self x b), (self_le_rightEnd x b).trans_lt h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hin : x.val.val b ∈ Set.Ioo (leftEnd x a) (rightEnd x a) := by
    rw [← val_leftEnd] at h₂ ⊢
    exact x.val_apply_mem_Ioo h₁ h₂
  rw [leftEnd_def, rightEnd_def]
  exact ⟨lt_min h₁ hin.1, max_lt h₂ hin.2⟩

/-- **Innermost cup characterization**: the arc of `a` strictly encloses no arc of `x` if and only
if its canonical endpoints are consecutive (`rightEnd x a = leftEnd x a + 1`). -/
theorem forall_not_encloses_iff {x : PlanarMatching k} {a : Fin k} :
    (∀ b, ¬ Encloses x a b) ↔ (rightEnd x a : ℕ) = (leftEnd x a : ℕ) + 1 := by
  simp only [encloses_iff_mem_Ioo, Set.mem_Ioo, Fin.lt_def, not_and]
  have hlt : (leftEnd x a : ℕ) < (rightEnd x a : ℕ) := Fin.lt_def.mp (leftEnd_lt_rightEnd x a)
  have _hrlt : (rightEnd x a : ℕ) < k := (rightEnd x a).isLt
  refine ⟨fun h ↦ ?_, fun h b hb ↦ by omega⟩
  by_contra hne
  have hmid := h ⟨(leftEnd x a : ℕ) + 1, by omega⟩ (by simp)
  simp only at hmid
  omega

/-- Non-vacuity and non-tautology witness for `Encloses` on `PlanarMatching 4`. -/
private theorem exists_encloses_and_not_encloses :
    ∃ x : PlanarMatching 4,
      (∃ a b : Fin 4, Encloses x a b) ∧ (∃ c d : Fin 4, ¬ Encloses x c d) := by
  refine ⟨nested 2, ⟨0, 1, ?_⟩, ⟨1, 0, ?_⟩⟩ <;>
    simp [encloses_iff, leftEnd_def, rightEnd_def, nested_val]

/-- The **nesting depth** of a boundary point `a` in a planar matching `x`: the number of openers
whose arc strictly encloses the arc of `a`. -/
def nestingDepth (x : PlanarMatching k) (a : Fin k) : ℕ :=
  #{c : Fin k | IsOpener x c ∧ Encloses x c a}

/-- Definitional unfolding of `PaperLib.PlanarMatching.nestingDepth`. -/
theorem nestingDepth_def (x : PlanarMatching k) (a : Fin k) :
    nestingDepth x a = #{c : Fin k | IsOpener x c ∧ Encloses x c a} := (rfl)

/-- Partner invariance of nesting depth. -/
@[simp]
theorem nestingDepth_apply (x : PlanarMatching k) (a : Fin k) :
    nestingDepth x (x.val.val a) = nestingDepth x a := by
  simp only [nestingDepth_def, encloses_apply_right]

/-- Nesting depth is strictly increasing along strict arc enclosure. -/
theorem nestingDepth_lt_of_encloses {x : PlanarMatching k} {a b : Fin k}
    (hab : Encloses x a b) : nestingDepth x a < nestingDepth x b := by
  rw [nestingDepth_def, nestingDepth_def]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc ↦ ?_).mpr ?_)
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact ⟨hc.1, IsTrans.trans _ _ _ hc.2 hab⟩
  · refine ⟨leftEnd x a, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨isOpener_leftEnd x a, ?_⟩
      simpa [encloses_iff] using hab
    · simp only [mem_filter, mem_univ, true_and, not_and]
      intro _ hcon
      simp only [encloses_iff, leftEnd_leftEnd, lt_self_iff_false, false_and] at hcon

private theorem leftEnd_reflect_rev (x : PlanarMatching k) (a : Fin k) :
    leftEnd (reflect k x) (Fin.rev a) = Fin.rev (rightEnd x a) := by
  rw [leftEnd_def, rightEnd_def, reflect_apply_val_apply]
  rcases le_total a (x.val.val a) with h | h
  · rw [max_eq_right h, min_eq_right (Fin.rev_le_rev.mpr h)]
  · rw [max_eq_left h, min_eq_left (Fin.rev_le_rev.mpr h)]

private theorem rightEnd_reflect_rev (x : PlanarMatching k) (a : Fin k) :
    rightEnd (reflect k x) (Fin.rev a) = Fin.rev (leftEnd x a) := by
  rw [leftEnd_def, rightEnd_def, reflect_apply_val_apply]
  rcases le_total a (x.val.val a) with h | h
  · rw [min_eq_left h, max_eq_left (Fin.rev_le_rev.mpr h)]
  · rw [min_eq_right h, max_eq_right (Fin.rev_le_rev.mpr h)]

private theorem encloses_reflect_rev (x : PlanarMatching k) (a b : Fin k) :
    Encloses (reflect k x) (Fin.rev a) (Fin.rev b) ↔ Encloses x a b := by
  rw [encloses_iff, encloses_iff, leftEnd_reflect_rev, leftEnd_reflect_rev,
    rightEnd_reflect_rev, rightEnd_reflect_rev, Fin.rev_lt_rev, Fin.rev_lt_rev, and_comm]

/-- Order-reversing reflection transports nesting depth along `Fin.rev`. -/
@[simp]
theorem nestingDepth_reflect (x : PlanarMatching k) (a : Fin k) :
    nestingDepth (reflect k x) a = nestingDepth x (Fin.rev a) := by
  rw [nestingDepth_def, nestingDepth_def]
  have hinv₁ (c : Fin k) : x.val.val (Fin.rev ((reflect k x).val.val c)) = Fin.rev c := by
    have h := reflect_apply_val_apply (reflect k x) ((reflect k x).val.val c)
    rwa [reflect_reflect, (reflect k x).val.apply_apply] at h
  have hinv₂ (c : Fin k) : (reflect k x).val.val (Fin.rev (x.val.val c)) = Fin.rev c := by
    rw [reflect_apply_val_apply, x.val.apply_apply]
  refine Finset.card_nbij' (fun c ↦ Fin.rev ((reflect k x).val.val c))
    (fun c ↦ Fin.rev (x.val.val c)) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    (fun c _ ↦ by dsimp only; rw [hinv₁ c, Fin.rev_rev])
    (fun c _ ↦ by dsimp only; rw [hinv₂ c, Fin.rev_rev])
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨hop, henc⟩ := hc
    rw [isOpener_iff] at hop ⊢
    refine ⟨by rw [hinv₁ c, Fin.rev_lt_rev]; exact hop, ?_⟩
    rw [← encloses_reflect_rev x, Fin.rev_rev, Fin.rev_rev, encloses_apply_left]
    exact henc
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨hop, henc⟩ := hc
    rw [isOpener_iff] at hop ⊢
    refine ⟨by rw [hinv₂ c, Fin.rev_lt_rev]; exact hop, ?_⟩
    have h := (encloses_reflect_rev x (x.val.val c) (Fin.rev a)).mpr
      ((encloses_apply_left x c (Fin.rev a)).mpr henc)
    rwa [Fin.rev_rev] at h

/-- Reflection invariance of nesting depth at a reflected index. -/
theorem nestingDepth_reflect_rev (x : PlanarMatching k) (a : Fin k) :
    nestingDepth (reflect k x) (Fin.rev a) = nestingDepth x a := by
  rw [nestingDepth_reflect, Fin.rev_rev]

/-- On the fully nested planar matching `nested n` of `n + n` points, the nesting depth of `a` is
`min a (2n - 1 - a)`. -/
theorem nestingDepth_nested (n : ℕ) (a : Fin (n + n)) :
    nestingDepth (nested n) a = min (a : ℕ) (2 * n - 1 - (a : ℕ)) := by
  have ha_lt : (a : ℕ) < n + n := a.isLt
  set m : ℕ := min (a : ℕ) (2 * n - 1 - (a : ℕ))
  have hm_lt : m < n := by omega
  have hfilter : ({c : Fin (n + n) | IsOpener (nested n) c ∧ Encloses (nested n) c a} :
      Finset (Fin (n + n))) = Finset.Iio ⟨m, by omega⟩ := by
    ext c
    have hc_lt : (c : ℕ) < n + n := c.isLt
    simp only [mem_filter, mem_univ, true_and, Finset.mem_Iio, isOpener_iff, encloses_iff,
      leftEnd_def, rightEnd_def, nested_val, Fin.revPerm_apply, Fin.lt_def, Fin.val_min,
      Fin.val_max, Fin.val_rev]
    omega
  rw [nestingDepth_def, hfilter, Fin.card_Iio]

end Endpoints

/-! ### Empty matching and juxtaposition symmetries -/

section EmptyAndAppend
variable {k l : ℕ}

/-- The **empty planar matching** on `0` boundary points. -/
def empty : PlanarMatching 0 :=
  ⟨⟨1, isPerfectMatching_iff.mpr ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩⟩,
    Perm.isNoncrossingMatching_one⟩

/-- There is a unique planar matching on `0` boundary points, namely `empty`. -/
scoped instance instUniqueZero : Unique (PlanarMatching 0) where
  default := empty
  uniq _ := ext fun a ↦ a.elim0

/-- Appending the empty matching on the right is the identity. -/
@[simp]
theorem append_empty (x : PlanarMatching k) : x.append empty = x :=
  ext fun a ↦ by
    simpa only [Fin.castAdd_zero, Fin.cast_refl, id_eq] using x.append_val_castAdd empty a

/-- Appending the empty matching on the left is the identity up to canonical index transport
`0 + k = k`. -/
@[simp]
theorem empty_append (x : PlanarMatching k) :
    empty.append x = cast (Nat.zero_add k).symm x :=
  ext fun a ↦ by
    have ha : a = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) a) := Fin.ext (by simp)
    have hcast := cast_apply_val_apply (Nat.zero_add k).symm x (Fin.cast (Nat.zero_add k) a)
    have hcancel : Fin.cast (Nat.zero_add k).symm (Fin.cast (Nat.zero_add k) a) = a :=
      Fin.ext rfl
    rw [hcancel] at hcast
    calc (empty.append x).val.val a
        = (empty.append x).val.val (Fin.natAdd 0 (Fin.cast (Nat.zero_add k) a)) := by
            conv_lhs => rw [ha]
      _ = Fin.natAdd 0 (x.val.val (Fin.cast (Nat.zero_add k) a)) :=
            append_val_natAdd empty x (Fin.cast (Nat.zero_add k) a)
      _ = Fin.cast (Nat.zero_add k).symm (x.val.val (Fin.cast (Nat.zero_add k) a)) :=
            Fin.ext (by simp)
      _ = (cast (Nat.zero_add k).symm x).val.val a := hcast.symm

/-- Order-reversing reflection reverses factor order under juxtaposition up to canonical index
transport `l + k = k + l`. -/
@[scoped simp]
theorem reflect_append (x : PlanarMatching k) (y : PlanarMatching l) :
    reflect (k + l) (x.append y) =
      cast (Nat.add_comm l k) ((reflect l y).append (reflect k x)) :=
  ext fun z ↦ by
    suffices ∀ w : Fin (l + k),
        (reflect (k + l) (x.append y)).val.val (Fin.cast (Nat.add_comm l k) w) =
          (cast (Nat.add_comm l k) ((reflect l y).append (reflect k x))).val.val
            (Fin.cast (Nat.add_comm l k) w) by
      simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
        this (Fin.cast (Nat.add_comm k l) z)
    intro w
    rw [cast_apply_val_apply]
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) w
    · have hzj : Fin.cast (Nat.add_comm l k) (Fin.castAdd k j) =
          Fin.rev (Fin.natAdd k (Fin.rev j)) := by
        apply Fin.ext
        have := j.isLt
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_rev, Fin.val_natAdd]
        omega
      have hy : (reflect l y).val.val j = Fin.rev (y.val.val (Fin.rev j)) := by
        simpa only [Fin.rev_rev] using reflect_apply_val_apply y (Fin.rev j)
      calc (reflect (k + l) (x.append y)).val.val (Fin.cast (Nat.add_comm l k) (Fin.castAdd k j))
          = (reflect (k + l) (x.append y)).val.val (Fin.rev (Fin.natAdd k (Fin.rev j))) := by
              rw [hzj]
        _ = Fin.rev ((x.append y).val.val (Fin.natAdd k (Fin.rev j))) :=
              reflect_apply_val_apply (x.append y) (Fin.natAdd k (Fin.rev j))
        _ = Fin.rev (Fin.natAdd k (y.val.val (Fin.rev j))) := by
              rw [append_val_natAdd]
        _ = Fin.cast (Nat.add_comm l k) (Fin.castAdd k ((reflect l y).val.val j)) := by
              rw [hy]
              apply Fin.ext
              have := (y.val.val (Fin.rev j)).isLt
              simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
              omega
        _ = Fin.cast (Nat.add_comm l k)
              (((reflect l y).append (reflect k x)).val.val (Fin.castAdd k j)) := by
              rw [append_val_castAdd]
    · have hzi : Fin.cast (Nat.add_comm l k) (Fin.natAdd l i) =
          Fin.rev (Fin.castAdd l (Fin.rev i)) := by
        apply Fin.ext
        have := i.isLt
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_rev, Fin.val_castAdd]
        omega
      have hx : (reflect k x).val.val i = Fin.rev (x.val.val (Fin.rev i)) := by
        simpa only [Fin.rev_rev] using reflect_apply_val_apply x (Fin.rev i)
      calc (reflect (k + l) (x.append y)).val.val (Fin.cast (Nat.add_comm l k) (Fin.natAdd l i))
          = (reflect (k + l) (x.append y)).val.val (Fin.rev (Fin.castAdd l (Fin.rev i))) := by
              rw [hzi]
        _ = Fin.rev ((x.append y).val.val (Fin.castAdd l (Fin.rev i))) :=
              reflect_apply_val_apply (x.append y) (Fin.castAdd l (Fin.rev i))
        _ = Fin.rev (Fin.castAdd l (x.val.val (Fin.rev i))) := by
              rw [append_val_castAdd]
        _ = Fin.cast (Nat.add_comm l k) (Fin.natAdd l ((reflect k x).val.val i)) := by
              rw [hx]
              apply Fin.ext
              have := (x.val.val (Fin.rev i)).isLt
              simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]
              omega
        _ = Fin.cast (Nat.add_comm l k)
              (((reflect l y).append (reflect k x)).val.val (Fin.natAdd l i)) := by
              rw [append_val_natAdd]

end EmptyAndAppend

/-! ### Outer arc wrapping and irreducible planar matchings -/

section NestAndIrreducible
variable {k : ℕ}

private def nestFun (x : PlanarMatching k) : Fin (k + 2) → Fin (k + 2) :=
  Fin.cases (Fin.last (k + 1)) (Fin.lastCases 0 fun a ↦ (x.val.val a).castSucc.succ)

private theorem nestFun_zero (x : PlanarMatching k) : nestFun x 0 = Fin.last (k + 1) :=
  Fin.cases_zero

private theorem nestFun_last (x : PlanarMatching k) : nestFun x (Fin.last (k + 1)) = 0 := by
  change nestFun x (Fin.last k).succ = 0
  rw [nestFun, Fin.cases_succ, Fin.lastCases_last]

private theorem nestFun_succ_castSucc (x : PlanarMatching k) (a : Fin k) :
    nestFun x a.castSucc.succ = (x.val.val a).castSucc.succ := by
  rw [nestFun, Fin.cases_succ, Fin.lastCases_castSucc]

private theorem nestFun_involutive (x : PlanarMatching k) : Function.Involutive (nestFun x) := by
  intro y
  induction y using Fin.cases with
  | zero => rw [nestFun_zero, nestFun_last]
  | succ z =>
    induction z using Fin.lastCases with
    | last =>
      change nestFun x (nestFun x (Fin.last (k + 1))) = Fin.last (k + 1)
      rw [nestFun_last, nestFun_zero]
    | cast a =>
      rw [nestFun_succ_castSucc, nestFun_succ_castSucc, x.val.apply_apply]

private theorem nestFun_ne (x : PlanarMatching k) (y : Fin (k + 2)) : nestFun x y ≠ y := by
  induction y using Fin.cases with
  | zero =>
    rw [nestFun_zero]
    exact Fin.last_pos.ne'
  | succ z =>
    induction z using Fin.lastCases with
    | last =>
      change nestFun x (Fin.last (k + 1)) ≠ Fin.last (k + 1)
      rw [nestFun_last]
      exact Fin.last_pos.ne
    | cast a =>
      rw [nestFun_succ_castSucc, ne_eq, Fin.succ_inj, Fin.castSucc_inj]
      exact x.val.apply_ne a

private theorem isNoncrossingMatching_nest (x : PlanarMatching k) :
    (PerfectMatching.ofInvolutive
      (nestFun_involutive x) (nestFun_ne x)).val.IsNoncrossingMatching := by
  rw [Perm.isNoncrossingMatching_iff]
  intro u v huv hvu hlt
  simp only [PerfectMatching.ofInvolutive_apply] at hvu hlt
  induction u using Fin.cases with
  | zero =>
    rw [nestFun_zero] at hlt
    exact (Fin.le_last _).not_gt hlt
  | succ z =>
    induction z using Fin.lastCases with
    | last =>
      exact (Fin.le_last v).not_gt huv
    | cast a =>
      rw [nestFun_succ_castSucc] at hvu hlt
      induction v using Fin.cases with
      | zero => exact (Fin.succ_pos _).not_gt huv
      | succ w =>
        induction w using Fin.lastCases with
        | last =>
          rw [Fin.succ_lt_succ_iff] at hvu
          exact (Fin.castSucc_lt_last _).not_gt hvu
        | cast b =>
          rw [nestFun_succ_castSucc] at hlt
          simp only [Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff] at huv hvu hlt
          exact Perm.isNoncrossingMatching_iff.mp x.property huv hvu hlt

/-- **Outer arc wrapping** of a planar matching `x` on `k` boundary points: a planar matching on
`k + 2` boundary points matching `0` with `k + 1` and shifting every arc of `x` inward by `1`. -/
def nest (x : PlanarMatching k) : PlanarMatching (k + 2) :=
  ⟨PerfectMatching.ofInvolutive (nestFun_involutive x) (nestFun_ne x),
    isNoncrossingMatching_nest x⟩

/-- Outer arc wrapping matches `0` with the last boundary point `k + 1`. -/
@[simp]
theorem nest_val_zero (x : PlanarMatching k) : (nest x).val.val 0 = Fin.last (k + 1) := by
  simp [nest, nestFun_zero]

/-- Outer arc wrapping matches the last boundary point `k + 1` with `0`. -/
@[simp]
theorem nest_val_last (x : PlanarMatching k) : (nest x).val.val (Fin.last (k + 1)) = 0 := by
  simp [nest, nestFun_last]

/-- Outer arc wrapping shifts every interior arc `{a, x a}` to `{a + 1, x a + 1}`. -/
@[simp]
theorem nest_val_succ_castSucc (x : PlanarMatching k) (a : Fin k) :
    (nest x).val.val a.castSucc.succ = (x.val.val a).castSucc.succ := by
  simp [nest, nestFun_succ_castSucc]

/-- Outer arc wrapping is injective. -/
theorem nest_injective : Function.Injective (nest (k := k)) := by
  intro x y hxy
  refine ext fun a ↦ ?_
  have h := congrArg (fun z : PlanarMatching (k + 2) ↦ z.val.val a.castSucc.succ) hxy
  simpa only [nest_val_succ_castSucc, Fin.succ_inj, Fin.castSucc_inj] using h

/-- Outer arc wrapping commutes with order-reversing reflection. -/
@[simp]
theorem reflect_nest (x : PlanarMatching k) :
    reflect (k + 2) (nest x) = nest (reflect k x) :=
  ext fun y ↦ by
    induction y using Fin.cases with
    | zero =>
      have h0 : (0 : Fin (k + 2)) = Fin.rev (Fin.last (k + 1)) := by simp
      calc (reflect (k + 2) (nest x)).val.val 0
          = (reflect (k + 2) (nest x)).val.val (Fin.rev (Fin.last (k + 1))) := by rw [← h0]
        _ = Fin.rev ((nest x).val.val (Fin.last (k + 1))) :=
              reflect_apply_val_apply (nest x) (Fin.last (k + 1))
        _ = (nest (reflect k x)).val.val 0 := by rw [nest_val_last, Fin.rev_zero, nest_val_zero]
    | succ z =>
      induction z using Fin.lastCases with
      | last =>
        have hl : (Fin.last k).succ = Fin.rev (0 : Fin (k + 2)) := by
          apply Fin.ext
          simp
        calc (reflect (k + 2) (nest x)).val.val (Fin.last k).succ
            = (reflect (k + 2) (nest x)).val.val (Fin.rev 0) := by rw [hl]
          _ = Fin.rev ((nest x).val.val 0) := reflect_apply_val_apply (nest x) 0
          _ = (nest (reflect k x)).val.val (Fin.last (k + 1)) := by
                rw [nest_val_zero, Fin.rev_last, nest_val_last]
      | cast a =>
        have hmid : a.castSucc.succ = Fin.rev (Fin.rev a).castSucc.succ := by
          apply Fin.ext
          have := a.isLt
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_rev]
          omega
        have hx : (reflect k x).val.val a = Fin.rev (x.val.val (Fin.rev a)) := by
          simpa only [Fin.rev_rev] using reflect_apply_val_apply x (Fin.rev a)
        calc (reflect (k + 2) (nest x)).val.val a.castSucc.succ
            = (reflect (k + 2) (nest x)).val.val (Fin.rev (Fin.rev a).castSucc.succ) := by
                rw [hmid]
          _ = Fin.rev ((nest x).val.val (Fin.rev a).castSucc.succ) :=
                reflect_apply_val_apply (nest x) (Fin.rev a).castSucc.succ
          _ = Fin.rev (x.val.val (Fin.rev a)).castSucc.succ := by rw [nest_val_succ_castSucc]
          _ = ((reflect k x).val.val a).castSucc.succ := by
                rw [hx]
                apply Fin.ext
                have := (x.val.val (Fin.rev a)).isLt
                simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
                omega
          _ = (nest (reflect k x)).val.val a.castSucc.succ := by rw [nest_val_succ_castSucc]

/-- A planar matching `x` on `k` boundary points is **irreducible** when `2 ≤ k` and its first
point `0` is matched with its last point `k - 1`. -/
def IsIrreducible (x : PlanarMatching k) : Prop :=
  ∃ hk : 2 ≤ k, (x.val.val ⟨0, Nat.zero_lt_of_lt hk⟩ : ℕ) = k - 1

/-- Decidability of `PaperLib.PlanarMatching.IsIrreducible`. -/
instance instDecidableIsIrreducible (x : PlanarMatching k) : Decidable (IsIrreducible x) :=
  inferInstanceAs (Decidable (∃ hk : 2 ≤ k, (x.val.val ⟨0, Nat.zero_lt_of_lt hk⟩ : ℕ) = k - 1))

/-- Characterization of irreducibility for a planar matching on `k` boundary points. -/
@[grind =]
theorem isIrreducible_iff {x : PlanarMatching k} :
    IsIrreducible x ↔ ∃ hk : 2 ≤ k, (x.val.val ⟨0, Nat.zero_lt_of_lt hk⟩ : ℕ) = k - 1 := Iff.rfl

/-- On `k + 2` boundary points, `x` is irreducible if and only if `x` matches `0` with `k + 1`. -/
@[simp]
theorem isIrreducible_succ_succ_iff {x : PlanarMatching (k + 2)} :
    IsIrreducible x ↔ x.val.val 0 = Fin.last (k + 1) := by simp [isIrreducible_iff, Fin.ext_iff]

/-- Every outer-wrapped planar matching is irreducible. -/
theorem isIrreducible_nest (x : PlanarMatching k) : IsIrreducible (nest x) := by
  rw [isIrreducible_succ_succ_iff, nest_val_zero]

/-- **Prefix-invariance criterion**: in a planar matching `x` on `k + 2` points, `0` is matched
with `k + 1` if and only if no nonempty proper prefix `{0, …, r - 1}` is closed under `x`. -/
theorem val_zero_eq_last_iff_forall_prefix {x : PlanarMatching (k + 2)} :
    x.val.val 0 = Fin.last (k + 1) ↔ ∀ r : Fin (k + 2), 0 < r → ∃ a < r, r ≤ x.val.val a := by
  refine ⟨fun h r hr ↦ ⟨0, hr, h ▸ Fin.le_last r⟩, fun h ↦ ?_⟩
  by_contra hne
  have hlt : (x.val.val 0 : ℕ) < k + 1 :=
    Fin.lt_def.mp ((Fin.le_last (x.val.val 0)).lt_of_ne hne)
  let r : Fin (k + 2) := ⟨(x.val.val 0 : ℕ) + 1, by omega⟩
  obtain ⟨a, har, hra⟩ := h r (Fin.lt_def.mpr (by simp [r]))
  have ha_le : a ≤ x.val.val 0 := by
    rw [Fin.lt_def] at har
    rw [Fin.le_def]
    simpa [r] using Nat.le_of_lt_succ har
  rcases eq_or_lt_of_le (Fin.zero_le a) with rfl | ha0
  · rw [Fin.le_def] at hra
    simp only [r] at hra
    omega
  · rcases eq_or_lt_of_le ha_le with haeq | halt
    · rw [haeq, x.val.apply_apply, Fin.le_def] at hra
      simp only [Fin.val_zero, r] at hra
      omega
    · have hin := (x.val_apply_mem_Ioo ha0 halt).2
      rw [Fin.lt_def] at hin
      rw [Fin.le_def] at hra
      simp only [r] at hra
      omega

/-- Prefix-invariance characterization of irreducibility for planar matchings on `k + 2` points. -/
theorem isIrreducible_succ_succ_iff_forall_prefix {x : PlanarMatching (k + 2)} :
    IsIrreducible x ↔ ∀ r : Fin (k + 2), 0 < r → ∃ a < r, r ≤ x.val.val a := by
  rw [isIrreducible_succ_succ_iff, val_zero_eq_last_iff_forall_prefix]

private theorem inner_val_bounds {y : PlanarMatching (k + 2)} (hy : y.val.val 0 = Fin.last (k + 1))
    (a : Fin k) :
    0 < (y.val.val a.castSucc.succ : ℕ) ∧ (y.val.val a.castSucc.succ : ℕ) < k + 1 := by
  have hne0 : y.val.val a.castSucc.succ ≠ 0 := by
    intro h0
    have hlast : y.val.val (Fin.last (k + 1)) = 0 := y.val.apply_eq_of_apply_eq hy
    have heq := y.val.val.injective (h0.trans hlast.symm)
    have hlt : (a.castSucc.succ : ℕ) < (Fin.last (k + 1) : ℕ) := by
      have := a.isLt
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      omega
    exact hlt.ne (congrArg Fin.val heq)
  have hnelast : y.val.val a.castSucc.succ ≠ Fin.last (k + 1) := by
    intro hl
    have heq := y.val.val.injective (hl.trans hy.symm)
    exact Fin.succ_ne_zero _ heq
  have hpos : 0 < (y.val.val a.castSucc.succ : ℕ) :=
    Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)
  have hlt : (y.val.val a.castSucc.succ : ℕ) < k + 1 := by
    have := (y.val.val a.castSucc.succ).isLt
    have hne' : (y.val.val a.castSucc.succ : ℕ) ≠ k + 1 := Fin.val_ne_of_ne hnelast
    omega
  exact ⟨hpos, hlt⟩

private def unnestFun (y : PlanarMatching (k + 2)) (hy : y.val.val 0 = Fin.last (k + 1))
    (a : Fin k) : Fin k :=
  ⟨(y.val.val a.castSucc.succ : ℕ) - 1, by
    have ⟨h₁, h₂⟩ := inner_val_bounds hy a
    omega⟩

private theorem succ_castSucc_unnestFun {y : PlanarMatching (k + 2)}
    (hy : y.val.val 0 = Fin.last (k + 1)) (a : Fin k) :
    (unnestFun y hy a).castSucc.succ = y.val.val a.castSucc.succ := by
  apply Fin.ext
  have ⟨h₁, _⟩ := inner_val_bounds hy a
  simp only [unnestFun, Fin.val_succ, Fin.val_castSucc]
  omega

private theorem unnestFun_involutive {y : PlanarMatching (k + 2)}
    (hy : y.val.val 0 = Fin.last (k + 1)) : Function.Involutive (unnestFun y hy) := by
  intro a
  apply Fin.castSucc_injective
  apply Fin.succ_injective
  rw [succ_castSucc_unnestFun, succ_castSucc_unnestFun, y.val.apply_apply]

private theorem unnestFun_ne {y : PlanarMatching (k + 2)} (hy : y.val.val 0 = Fin.last (k + 1))
    (a : Fin k) : unnestFun y hy a ≠ a := by
  intro h
  have h' : (unnestFun y hy a).castSucc.succ = a.castSucc.succ := by rw [h]
  rw [succ_castSucc_unnestFun] at h'
  exact y.val.apply_ne _ h'

private def unnest (y : PlanarMatching (k + 2)) (hy : y.val.val 0 = Fin.last (k + 1)) :
    PlanarMatching k :=
  ⟨PerfectMatching.ofInvolutive (unnestFun_involutive hy) (unnestFun_ne hy),
    y.property.of_semiconj ((Fin.strictMono_succ).comp (Fin.strictMono_castSucc)) fun a ↦ by
      simp [Function.comp_apply, succ_castSucc_unnestFun]⟩

/-- **Outer-wrapping bijection**: outer arc wrapping `nest` establishes an equivalence between
planar matchings on `k` boundary points and irreducible planar matchings on `k + 2` boundary
points. -/
def nestEquiv (k : ℕ) : PlanarMatching k ≃ {x : PlanarMatching (k + 2) // IsIrreducible x} where
  toFun x := ⟨nest x, isIrreducible_nest x⟩
  invFun y := unnest y.val (isIrreducible_succ_succ_iff.mp y.property)
  left_inv x := ext fun a ↦ by
    apply Fin.castSucc_injective
    apply Fin.succ_injective
    simp [unnest, succ_castSucc_unnestFun]
  right_inv y := Subtype.ext <| ext fun z ↦ by
    have hy : y.val.val.val 0 = Fin.last (k + 1) := isIrreducible_succ_succ_iff.mp y.property
    induction z using Fin.cases with
    | zero =>
      change (nest (unnest y.val hy)).val.val 0 = y.val.val.val 0
      rw [nest_val_zero, hy]
    | succ w =>
      induction w using Fin.lastCases with
      | last =>
        change (nest (unnest y.val hy)).val.val (Fin.last (k + 1)) =
          y.val.val.val (Fin.last (k + 1))
        rw [nest_val_last, y.val.val.apply_eq_of_apply_eq hy]
      | cast a =>
        change (nest (unnest y.val hy)).val.val a.castSucc.succ = y.val.val.val a.castSucc.succ
        rw [nest_val_succ_castSucc]
        simp [unnest, succ_castSucc_unnestFun]

/-- The underlying planar matching of `nestEquiv k x` is `nest x`. -/
@[simp]
theorem coe_nestEquiv_apply (x : PlanarMatching k) :
    (nestEquiv k x : PlanarMatching (k + 2)) = nest x := (rfl)

/-- Outer arc wrapping of `(nestEquiv k).symm y` recovers `y`. -/
@[simp]
theorem nest_nestEquiv_symm_apply (y : {x : PlanarMatching (k + 2) // IsIrreducible x}) :
    nest ((nestEquiv k).symm y) = y.val :=
  congrArg Subtype.val ((nestEquiv k).apply_symm_apply y)

/-- Shifted partner evaluation of `(nestEquiv k).symm y` at an interior point `a`. -/
@[simp]
theorem succ_castSucc_nestEquiv_symm_val (y : {x : PlanarMatching (k + 2) // IsIrreducible x})
    (a : Fin k) :
    (((nestEquiv k).symm y).val.val a).castSucc.succ = y.val.val.val a.castSucc.succ := by
  simp [nestEquiv, unnest, succ_castSucc_unnestFun]

/-- Non-vacuity and non-tautology witness on `PlanarMatching 4`: the nested matching `nested 2` is
irreducible, while the juxtaposed matching `(nested 1).append (nested 1)` is not irreducible. -/
private theorem exists_isIrreducible_and_not_isIrreducible :
    (∃ x : PlanarMatching 4, IsIrreducible x) ∧ (∃ y : PlanarMatching 4, ¬ IsIrreducible y) := by
  refine ⟨⟨nested 2, isIrreducible_succ_succ_iff.mpr (by rw [nested_val]; rfl)⟩,
    ⟨(nested 1).append (nested 1), fun h ↦ ?_⟩⟩
  have h' : ((nested 1).append (nested 1)).val.val 0 = Fin.last 3 :=
    isIrreducible_succ_succ_iff.mp h
  have h0 : ((nested 1).append (nested 1)).val.val (Fin.castAdd 2 (0 : Fin 2)) =
      Fin.castAdd 2 ((nested 1).val.val 0) :=
    append_val_castAdd (nested 1) (nested 1) 0
  have h0' : (Fin.castAdd 2 (0 : Fin 2) : Fin 4) = 0 := rfl
  rw [h0', h'] at h0
  have hv := congrArg Fin.val h0
  simp only [Fin.val_last, Fin.val_castAdd, nested_val, Fin.revPerm_apply, Fin.val_rev,
    Fin.val_zero] at hv
  omega

end NestAndIrreducible

end PaperLib.PlanarMatching
