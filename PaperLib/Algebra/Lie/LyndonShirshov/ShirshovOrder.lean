module

public import PaperLib.Combinatorics.Words.Lyndon
public import PaperLib.RingTheory.Groebner.WordReduction

/-!
# Shirshov Orders and Associative Lyndon–Shirshov Words

Shirshov's lexicographic order and associative Lyndon–Shirshov words on `FreeMonoid X` over a
linearly ordered alphabet `X`:

1. **Shirshov orders**: `FreeMonoid.ShirshovLex X` (`1` is top `⊤`, `of x * u < of y * v ↔
   x < y ∨ (x = y ∧ u < v)`), realized via `shirshovLexOrderIsoDual`, and exact unification with
   `FreeMonoid.DegLex` (`toDegLex_lt_iff_toShirshovLex_lt_of_length_eq`,
   `toDegLex_lt_iff_length_or_shirshovLex`).
2. **Associative Lyndon–Shirshov words (`FreeMonoid.IsALSW`)**: identified with `List.IsLyndon` on
   `OrderDual X` (`isALSW_iff_list_isLyndon`), with decidability, bifix-freeness, primitivity,
   suffix descent, head-maximality, `isALSW_mul_of_lt`, and `isALSW_overlap`.

## Main declarations

- `FreeMonoid.ShirshovLex`, `FreeMonoid.shirshovLexOrderIsoDual`, `FreeMonoid.shirshovLex_lt_iff`,
  `FreeMonoid.shirshovLex_lt_iff_prefix_or_diff`,
  `FreeMonoid.shirshovLex_mul_lt_mul_right_of_not_prefix`,
  `FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq`,
  `FreeMonoid.toDegLex_lt_iff_length_or_shirshovLex`.
- `FreeMonoid.IsALSW`, `FreeMonoid.isALSW_iff_list_isLyndon`, `FreeMonoid.IsALSW.isBifixFree`,
  `FreeMonoid.IsALSW.isPrimitive`, `FreeMonoid.IsALSW.lt_self_of_suffix`,
  `FreeMonoid.isALSW_iff_lt_suffix`, `FreeMonoid.isALSW_mul_of_lt`, `FreeMonoid.isALSW_overlap`.

## References

* Yuqun Chen, Yu Li, Qingyan Tang, *Gröbner-Shirshov bases for some Lie algebras*,
  arXiv:1305.4546 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace FreeMonoid

/-- Decidable equality on `FreeMonoid X` inherited from `List X`. -/
instance instDecidableEqFreeMonoid {X : Type*} [DecidableEq X] : DecidableEq (FreeMonoid X) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm

@[simp] lemma ne_one_iff_length_pos {X : Type*} {w : FreeMonoid X} :
    w ≠ 1 ↔ 0 < w.toList.length := by
  rw [ne_eq, FreeMonoid.ext_iff, toList_one, List.length_pos_iff]

lemma mul_ne_one_left {X : Type*} {a b : FreeMonoid X} (ha : a ≠ 1) : a * b ≠ 1 := by
  intro h; have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) h
  have := ne_one_iff_length_pos.mp ha
  simp only [toList_mul, toList_one, List.length_append, List.length_nil] at *; omega

lemma mul_ne_one_right {X : Type*} {a b : FreeMonoid X} (hb : b ≠ 1) : a * b ≠ 1 := by
  intro h; have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) h
  have := ne_one_iff_length_pos.mp hb
  simp only [toList_mul, toList_one, List.length_append, List.length_nil] at *; omega

lemma eq_of_eq_mul_of_length_eq {X : Type*} {a b c : FreeMonoid X}
    (h : a = b * c) (hlen : a.toList.length = c.toList.length) : a = c := by
  have hl := congrArg (fun z : FreeMonoid X ↦ z.toList.length) h
  simp only [toList_mul, List.length_append] at hl
  have hb : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  simpa [hb] using h

lemma eq_of_mul_eq_mul_of_length_eq {X : Type*} {a b c d : FreeMonoid X}
    (h : a * b = c * d) (hlen : b.toList.length = d.toList.length) : b = d := by
  have hl := congrArg (fun z : FreeMonoid X ↦ z.toList.length) h
  simp only [toList_mul, List.length_append] at hl
  have hd := congrArg (fun z : FreeMonoid X ↦ z.toList.drop a.toList.length) h
  have hac : a.toList.length = c.toList.length := by omega
  simp only [toList_mul] at hd; rw [List.drop_left, hac, List.drop_left] at hd
  exact FreeMonoid.ext hd

lemma split_of_mul_eq_mul_le {X : Type*} {a b c d : FreeMonoid X}
    (h : a * b = c * d) (hlen : a.toList.length ≤ c.toList.length) :
    ∃ m : FreeMonoid X, c = a * m ∧ b = m * d := by
  have happ : a.toList ++ b.toList = c.toList ++ d.toList := by
    simpa only [toList_mul] using congrArg toList h
  have ha_pref : a.toList = c.toList.take a.toList.length := by
    have h1 := congrArg (List.take a.toList.length) happ
    rwa [List.take_left, List.take_append_of_le_length hlen] at h1
  let m := ofList (c.toList.drop a.toList.length)
  have hc : c = a * m := FreeMonoid.ext (by
    rw [toList_mul, toList_ofList, ha_pref, List.take_append_drop])
  exact ⟨m, hc, mul_left_cancel (a := a) (by rw [h, hc, mul_assoc])⟩

/-! ### Shirshov's lexicographic order and unification with `DegLex` -/

section ShirshovLex

/-- Type synonym for `FreeMonoid X` equipped with Shirshov's lexicographic linear order (`1` is top
and `of x * u < of y * v ↔ x < y ∨ (x = y ∧ u < v)`). -/
def ShirshovLex (X : Type*) : Type _ := FreeMonoid X

/-- Multiplicative cancel-monoid structure on `FreeMonoid.ShirshovLex X`. -/
instance instCancelMonoidShirshovLex {X : Type*} : CancelMonoid (ShirshovLex X) :=
  inferInstanceAs (CancelMonoid (FreeMonoid X))

/-- Default empty word `1` on `FreeMonoid.ShirshovLex X`. -/
instance instInhabitedShirshovLex {X : Type*} : Inhabited (ShirshovLex X) := ⟨1⟩

/-- Multiplicative isomorphism from `FreeMonoid X` to `FreeMonoid.ShirshovLex X`. -/
def toShirshovLex {X : Type*} : FreeMonoid X ≃* ShirshovLex X where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Multiplicative isomorphism from `FreeMonoid.ShirshovLex X` to `FreeMonoid X`. -/
def ofShirshovLex {X : Type*} : ShirshovLex X ≃* FreeMonoid X := toShirshovLex.symm

@[simp] lemma ofShirshovLex_toShirshovLex {X : Type*} (u : FreeMonoid X) :
    ofShirshovLex (toShirshovLex u) = u := rfl

@[simp] lemma toShirshovLex_ofShirshovLex {X : Type*} (u : ShirshovLex X) :
    toShirshovLex (ofShirshovLex u) = u := rfl

@[simp] lemma toShirshovLex_symm {X : Type*} : (@toShirshovLex X).symm = ofShirshovLex := rfl

@[simp] lemma ofShirshovLex_symm {X : Type*} : (@ofShirshovLex X).symm = toShirshovLex := rfl

/-- Embedding of `FreeMonoid.ShirshovLex X` into `OrderDual (List (OrderDual X))`. -/
def shirshovLexToDual {X : Type*} (u : ShirshovLex X) : OrderDual (List (OrderDual X)) :=
  OrderDual.toDual ((ofShirshovLex u).toList.map OrderDual.toDual)

/-- Injectivity of `FreeMonoid.shirshovLexToDual`. -/
lemma shirshovLexToDual_injective {X : Type*} :
    Function.Injective (shirshovLexToDual (X := X)) := fun _ _ h ↦
  ofShirshovLex.injective (FreeMonoid.ext
    (List.map_injective_iff.mpr OrderDual.toDual.injective (congrArg OrderDual.ofDual h)))

/-- Shirshov's lexicographic `LinearOrder` on `FreeMonoid.ShirshovLex X`. -/
instance instLinearOrderShirshovLex {X : Type*} [LinearOrder X] : LinearOrder (ShirshovLex X) :=
  LinearOrder.lift' shirshovLexToDual shirshovLexToDual_injective

section LinearOrder

variable {X : Type*} [LinearOrder X]

/-- Explicit order isomorphism `ShirshovLex X ≃o OrderDual (List (OrderDual X))`. -/
def shirshovLexOrderIsoDual : ShirshovLex X ≃o OrderDual (List (OrderDual X)) where
  toFun := shirshovLexToDual
  invFun d := toShirshovLex (ofList ((OrderDual.ofDual d).map OrderDual.ofDual))
  left_inv u := by apply ofShirshovLex.injective; apply FreeMonoid.ext; simp [shirshovLexToDual]
  right_inv d := by simp [shirshovLexToDual]
  map_rel_iff' := Iff.rfl

@[simp] lemma shirshovLexOrderIsoDual_apply (u : ShirshovLex X) :
    shirshovLexOrderIsoDual u = OrderDual.toDual ((ofShirshovLex u).toList.map OrderDual.toDual) :=
  rfl

@[simp] lemma shirshovLexOrderIsoDual_symm_apply (d : OrderDual (List (OrderDual X))) :
    shirshovLexOrderIsoDual.symm d =
      toShirshovLex (ofList ((OrderDual.ofDual d).map OrderDual.ofDual)) := rfl

/-- Characterization of `<` in `ShirshovLex X` via `List.Lex` on `OrderDual X`. -/
lemma ShirshovLex.lt_iff {u v : ShirshovLex X} :
    u < v ↔ List.Lex (· < ·) ((ofShirshovLex v).toList.map OrderDual.toDual)
        ((ofShirshovLex u).toList.map OrderDual.toDual) := by
  rw [← shirshovLexOrderIsoDual.lt_iff_lt, shirshovLexOrderIsoDual_apply,
    shirshovLexOrderIsoDual_apply, OrderDual.toDual_lt_toDual]; rfl

/-- Characterization of `toShirshovLex u < toShirshovLex v` via `List.Lex` on `OrderDual X`. -/
lemma shirshovLex_lt_iff {u v : FreeMonoid X} :
    toShirshovLex u < toShirshovLex v ↔
      List.Lex (· < ·) (v.toList.map OrderDual.toDual) (u.toList.map OrderDual.toDual) :=
  ShirshovLex.lt_iff

/-- Every element of `ShirshovLex X` is `≤ 1`. -/
lemma ShirshovLex.le_one (u : ShirshovLex X) : u ≤ 1 := by
  rw [← not_lt, ShirshovLex.lt_iff]
  simp only [map_one, toList_one, List.map_nil]
  generalize (ofShirshovLex u).toList.map OrderDual.toDual = l
  intro h; cases h

/-- `FreeMonoid.ShirshovLex X` has greatest element `1`. -/
instance ShirshovLex.instOrderTop : OrderTop (ShirshovLex X) where
  top := 1; le_top := ShirshovLex.le_one

@[simp] lemma ShirshovLex.top_eq_one : (⊤ : ShirshovLex X) = 1 := rfl

@[simp] lemma ShirshovLex.lt_one_iff {t : ShirshovLex X} : t < 1 ↔ t ≠ 1 := lt_top_iff_ne_top

@[simp] lemma ShirshovLex.not_one_lt (t : ShirshovLex X) : ¬ (1 : ShirshovLex X) < t := not_top_lt

lemma toShirshovLex_lt_one_iff {t : FreeMonoid X} : toShirshovLex t < 1 ↔ t ≠ 1 := by
  rw [ShirshovLex.lt_one_iff, ← map_one toShirshovLex, toShirshovLex.injective.ne_iff]

private lemma lex_cons_cons_iff {α : Type*} [LinearOrder α] {a b : α} {l₁ l₂ : List α} :
    List.Lex (· < ·) (a :: l₁) (b :: l₂) ↔ a < b ∨ (a = b ∧ List.Lex (· < ·) l₁ l₂) := by
  constructor
  · intro h; cases h with | rel hab => exact Or.inl hab | cons h' => exact Or.inr ⟨rfl, h'⟩
  · rintro (hab | ⟨rfl, h'⟩)
    · exact .rel hab
    · exact .cons h'

/-- Recursive characterization of `<` on nonempty words in `ShirshovLex X`. -/
lemma toShirshovLex_of_mul_lt_of_mul_iff {x y : X} {u v : FreeMonoid X} :
    toShirshovLex (of x * u) < toShirshovLex (of y * v) ↔
      x < y ∨ (x = y ∧ toShirshovLex u < toShirshovLex v) := by
  rw [shirshovLex_lt_iff, shirshovLex_lt_iff]
  simp only [toList_mul, toList_of, List.singleton_append, List.map_cons, lex_cons_cons_iff,
    OrderDual.toDual_lt_toDual, OrderDual.toDual_inj, eq_comm]

/-- Left multiplication strictly preserves and reflects `ShirshovLex` order. -/
lemma toShirshovLex_mul_lt_mul_left_iff (a : FreeMonoid X) {u v : FreeMonoid X} :
    toShirshovLex (a * u) < toShirshovLex (a * v) ↔ toShirshovLex u < toShirshovLex v := by
  induction a using FreeMonoid.mulRecOn with
  | one => simp
  | of_mul _ _ ih => simp only [mul_assoc, toShirshovLex_of_mul_lt_of_mul_iff,
      lt_self_iff_false, true_and, false_or, ih]

/-- Left multiplication preserves and reflects `≤` in `ShirshovLex`. -/
lemma toShirshovLex_mul_le_mul_left_iff (a : FreeMonoid X) {u v : FreeMonoid X} :
    toShirshovLex (a * u) ≤ toShirshovLex (a * v) ↔ toShirshovLex u ≤ toShirshovLex v := by
  simp only [← not_lt, toShirshovLex_mul_lt_mul_left_iff]

/-- Extending a word on the right by a nonempty word strictly decreases it in `ShirshovLex`. -/
lemma toShirshovLex_mul_lt_left (v : FreeMonoid X) {w : FreeMonoid X} (hw : w ≠ 1) :
    toShirshovLex (v * w) < toShirshovLex v := by
  simpa using (toShirshovLex_mul_lt_mul_left_iff v).mpr (toShirshovLex_lt_one_iff.mpr hw)

/-- Extending a word on the right weakly decreases it in `ShirshovLex`. -/
lemma toShirshovLex_mul_le_left (v w : FreeMonoid X) : toShirshovLex (v * w) ≤ toShirshovLex v := by
  simpa using (toShirshovLex_mul_le_mul_left_iff v).mpr (ShirshovLex.le_one (toShirshovLex w))

/-- `toShirshovLex (p * of x * u) < toShirshovLex (p * of y * v)` whenever `x < y`. -/
lemma shirshovLex_lt_of_prefix_diff (p : FreeMonoid X) {x y : X} (hxy : x < y)
    (u v : FreeMonoid X) : toShirshovLex (p * of x * u) < toShirshovLex (p * of y * v) := by
  rw [mul_assoc p (of x) u, mul_assoc p (of y) v, toShirshovLex_mul_lt_mul_left_iff,
    toShirshovLex_of_mul_lt_of_mul_iff]
  exact Or.inl hxy

private lemma list_lex_dual_iff_prefix_or_diff :
    ∀ {l₁ l₂ : List X},
      List.Lex (· < ·) (l₂.map OrderDual.toDual) (l₁.map OrderDual.toDual) ↔
        (∃ w ≠ [], l₁ = l₂ ++ w) ∨
          (∃ p u' v', ∃ x y : X, x < y ∧ l₁ = p ++ x :: u' ∧ l₂ = p ++ y :: v')
  | [], [] => by simp
  | [], _ :: _ => by simp
  | a :: u, [] => by
    simp only [List.map_nil, List.map_cons, List.nil_append]
    exact ⟨fun _ ↦ Or.inl ⟨a :: u, List.cons_ne_nil a u, rfl⟩, fun _ ↦ List.Lex.nil⟩
  | a :: u, b :: v => by
    simp only [List.map_cons, lex_cons_cons_iff, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]
    constructor
    · rintro (hba | ⟨rfl, huv⟩)
      · exact Or.inr ⟨[], u, v, a, b, hba, rfl, rfl⟩
      · rcases list_lex_dual_iff_prefix_or_diff.mp huv with ⟨w, hw, hu⟩ |
          ⟨p, u', v', x, y, hxy, hu, hv⟩
        · exact Or.inl ⟨w, hw, by simp [hu]⟩
        · exact Or.inr ⟨b :: p, u', v', x, y, hxy, by simp [hu], by simp [hv]⟩
    · rintro (⟨w, hw, h⟩ | ⟨p, u', v', x, y, hxy, hu, hv⟩)
      · obtain ⟨rfl, htail⟩ := List.cons.inj h
        exact Or.inr ⟨rfl, list_lex_dual_iff_prefix_or_diff.mpr (Or.inl ⟨w, hw, htail⟩)⟩
      · cases p with
        | nil => simp only [List.nil_append, List.cons.injEq] at hu hv
                 rcases hu with ⟨rfl, rfl⟩; rcases hv with ⟨rfl, rfl⟩; exact Or.inl hxy
        | cons _ p' =>
          simp only [List.cons_append, List.cons.injEq] at hu hv
          rcases hu with ⟨rfl, hu'⟩; rcases hv with ⟨rfl, hv'⟩
          exact Or.inr ⟨rfl, list_lex_dual_iff_prefix_or_diff.mpr
            (Or.inr ⟨p', u', v', x, y, hxy, hu', hv'⟩)⟩

/-- Structural trichotomy for `ShirshovLex`. -/
lemma shirshovLex_lt_iff_prefix_or_diff {u v : FreeMonoid X} :
    toShirshovLex u < toShirshovLex v ↔
      (∃ w ≠ 1, u = v * w) ∨
        (∃ p u' v', ∃ x y : X, x < y ∧ u = p * of x * u' ∧ v = p * of y * v') := by
  rw [shirshovLex_lt_iff, list_lex_dual_iff_prefix_or_diff]
  constructor
  · rintro (⟨w, hw, h⟩ | ⟨p, u', v', x, y, hxy, hu, hv⟩)
    · exact Or.inl ⟨ofList w, fun h0 ↦ hw (congrArg toList h0), FreeMonoid.ext h⟩
    · exact Or.inr ⟨ofList p, ofList u', ofList v', x, y, hxy,
        FreeMonoid.ext (by simpa using hu), FreeMonoid.ext (by simpa using hv)⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨p, u', v', x, y, hxy, rfl, rfl⟩)
    · exact Or.inl ⟨w.toList, fun h ↦ hw (FreeMonoid.ext h), rfl⟩
    · exact Or.inr ⟨p.toList, u'.toList, v'.toList, x, y, hxy, by simp, by simp⟩

/-- Right multiplication preserves `<` in `ShirshovLex` when `v` is not a prefix of `u`. -/
lemma shirshovLex_mul_lt_mul_right_of_not_prefix {u v : FreeMonoid X}
    (huv : toShirshovLex u < toShirshovLex v) (hnp : ¬ v.toList <+: u.toList)
    (c₁ c₂ : FreeMonoid X) : toShirshovLex (u * c₁) < toShirshovLex (v * c₂) := by
  rcases shirshovLex_lt_iff_prefix_or_diff.mp huv with ⟨w, _, rfl⟩ |
      ⟨p, u', v', x, y, hxy, rfl, rfl⟩
  · exact False.elim (hnp ⟨w.toList, rfl⟩)
  · simpa only [mul_assoc] using shirshovLex_lt_of_prefix_diff p hxy (u' * c₁) (v' * c₂)

private lemma list_lex_iff_map_toDual_lex_of_length_eq :
    ∀ {l₁ l₂ : List X}, l₁.length = l₂.length →
      (List.Lex (· < ·) l₁ l₂ ↔
        List.Lex (· < ·) (l₂.map OrderDual.toDual) (l₁.map OrderDual.toDual))
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.map_cons, lex_cons_cons_iff, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]
    rw [list_lex_iff_map_toDual_lex_of_length_eq h, eq_comm (a := a) (b := b)]

/-- On equal-length words, `FreeMonoid.DegLex` coincides identically with `FreeMonoid.ShirshovLex`.
-/
theorem toDegLex_lt_iff_toShirshovLex_lt_of_length_eq {u v : FreeMonoid X}
    (hlen : u.toList.length = v.toList.length) :
    toDegLex u < toDegLex v ↔ toShirshovLex u < toShirshovLex v := by
  rw [DegLex.lt_iff, shirshovLex_lt_iff]
  simp only [ofDegLex_toDegLex, hlen, lt_self_iff_false, true_and, false_or]
  exact list_lex_iff_map_toDual_lex_of_length_eq hlen

/-- On equal-length words, weak `DegLex` coincides with weak `ShirshovLex`. -/
theorem toDegLex_le_iff_toShirshovLex_le_of_length_eq {u v : FreeMonoid X}
    (hlen : u.toList.length = v.toList.length) :
    toDegLex u ≤ toDegLex v ↔ toShirshovLex u ≤ toShirshovLex v := by
  simp only [← not_lt]; exact not_congr (toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen.symm)

/-- Unification of `FreeMonoid.DegLex` with Shirshov's degree-lexicographic order. -/
theorem toDegLex_lt_iff_length_or_shirshovLex {u v : FreeMonoid X} :
    toDegLex u < toDegLex v ↔ u.toList.length < v.toList.length ∨
      (u.toList.length = v.toList.length ∧ toShirshovLex u < toShirshovLex v) := by
  rw [DegLex.lt_iff]
  simp only [ofDegLex_toDegLex]
  refine or_congr_right (and_congr_right_iff.mpr fun hlen ↦ ?_)
  rw [list_lex_iff_map_toDual_lex_of_length_eq hlen, shirshovLex_lt_iff]

/-- Unification of weak `FreeMonoid.DegLex` with Shirshov's degree-lexicographic order. -/
theorem toDegLex_le_iff_length_or_shirshovLex {u v : FreeMonoid X} :
    toDegLex u ≤ toDegLex v ↔ u.toList.length < v.toList.length ∨
      (u.toList.length = v.toList.length ∧ toShirshovLex u ≤ toShirshovLex v) := by
  rw [le_iff_lt_or_eq, toDegLex_lt_iff_length_or_shirshovLex]
  constructor
  · rintro ((hlt | ⟨hlen, hlt⟩) | heq)
    · exact Or.inl hlt
    · exact Or.inr ⟨hlen, hlt.le⟩
    · obtain rfl := toDegLex.injective heq; exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (hlt | ⟨hlen, hle⟩)
    · exact Or.inl (Or.inl hlt)
    · rcases hle.eq_or_lt with heq | hlt
      · exact Or.inr (congrArg toDegLex (toShirshovLex.injective heq))
      · exact Or.inl (Or.inr ⟨hlen, hlt⟩)

end LinearOrder

end ShirshovLex

/-! ### Associative Lyndon–Shirshov words (`FreeMonoid.IsALSW`) -/

section ALSW

variable {X : Type*} [LinearOrder X]

/-- `w : FreeMonoid X` is an associative Lyndon–Shirshov word (`IsALSW`) if `w ≠ 1` and
`toDegLex (v * u) < toDegLex w` for every nontrivial factorization `w = u * v`. -/
def IsALSW (w : FreeMonoid X) : Prop :=
  w ≠ 1 ∧ ∀ u v : FreeMonoid X, u ≠ 1 → v ≠ 1 → w = u * v → toDegLex (v * u) < toDegLex w

lemma isALSW_def (w : FreeMonoid X) : IsALSW w =
    (w ≠ 1 ∧ ∀ u v : FreeMonoid X, u ≠ 1 → v ≠ 1 → w = u * v → toDegLex (v * u) < toDegLex w) :=
  rfl

@[simp, grind =] lemma isALSW_iff {w : FreeMonoid X} : IsALSW w ↔
    w ≠ 1 ∧ ∀ u v : FreeMonoid X, u ≠ 1 → v ≠ 1 → w = u * v → toDegLex (v * u) < toDegLex w :=
  Iff.rfl

/-- Exact bridge between `FreeMonoid.IsALSW` and `List.IsLyndon` on the order-dual alphabet. -/
theorem isALSW_iff_list_isLyndon {w : FreeMonoid X} :
    IsALSW w ↔ List.IsLyndon (w.toList.map OrderDual.toDual) := by
  rw [isALSW_iff, List.isLyndon_iff_lt_suffix_append]
  constructor
  · rintro ⟨hw, hsplit⟩
    refine ⟨by simpa [FreeMonoid.ext_iff] using hw, fun l₁ l₂ hl₁ hl₂ hcat ↦ ?_⟩
    set u := ofList (l₁.map OrderDual.ofDual); set v := ofList (l₂.map OrderDual.ofDual)
    have hu : u ≠ 1 := fun h0 ↦ hl₁ (by simpa [u, FreeMonoid.ext_iff] using h0)
    have hv : v ≠ 1 := fun h0 ↦ hl₂ (by simpa [v, FreeMonoid.ext_iff] using h0)
    have hwuv : w = u * v := FreeMonoid.ext (by
      simpa [u, v] using congrArg (List.map OrderDual.ofDual) hcat)
    have hsh := (toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by
      simp [hwuv, Nat.add_comm])).mp (hsplit u v hu hv hwuv)
    rw [shirshovLex_lt_iff] at hsh
    have hu_map : u.toList.map OrderDual.toDual = l₁ := by simp [u]
    have hv_map : v.toList.map OrderDual.toDual = l₂ := by simp [v]
    change List.Lex (· < ·) _ _
    simpa only [hcat, toList_mul, List.map_append, hu_map, hv_map] using hsh
  · rintro ⟨hw, hsplit⟩
    refine ⟨fun h1 ↦ hw (by simp [h1]), fun u v hu hv hwuv ↦ ?_⟩
    have hl₁ : u.toList.map OrderDual.toDual ≠ [] :=
      fun h0 ↦ hu (FreeMonoid.ext (by simpa using h0))
    have hl₂ : v.toList.map OrderDual.toDual ≠ [] :=
      fun h0 ↦ hv (FreeMonoid.ext (by simpa using h0))
    have hlex : List.Lex (· < ·) _ _ := hsplit _ _ hl₁ hl₂ (by simp [hwuv])
    refine (toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by simp [hwuv, Nat.add_comm])).mpr ?_
    rw [shirshovLex_lt_iff]; simpa [toList_mul, List.map_append] using hlex

/-- Decidability of `FreeMonoid.IsALSW` over a linearly ordered alphabet `X`. -/
instance instDecidablePredIsALSW : DecidablePred (IsALSW (X := X)) :=
  fun _ ↦ decidable_of_iff _ isALSW_iff_list_isLyndon.symm

lemma IsALSW.ne_one {w : FreeMonoid X} (hw : IsALSW w) : w ≠ 1 := hw.1

lemma IsALSW.length_pos {w : FreeMonoid X} (hw : IsALSW w) : 0 < w.toList.length :=
  ne_one_iff_length_pos.mp hw.ne_one

lemma not_isALSW_one : ¬ IsALSW (1 : FreeMonoid X) := fun h ↦ h.ne_one rfl

lemma isALSW_of (x : X) : IsALSW (of x) :=
  isALSW_iff_list_isLyndon.mpr (List.isLyndon_singleton (OrderDual.toDual x))

/-- Every associative Lyndon–Shirshov word is bifix-free (`List.IsBifixFree`). -/
theorem IsALSW.isBifixFree {w : FreeMonoid X} (hw : IsALSW w) : List.IsBifixFree w.toList := by
  have hbf := (isALSW_iff_list_isLyndon.mp hw).isBifixFree; rw [List.isBifixFree_iff] at hbf ⊢
  intro u hu; rcases List.isProperBifix_iff.mp hu with ⟨hne, hlt, ⟨r, hr⟩, ⟨l, hl⟩⟩
  exact hbf (u.map OrderDual.toDual) (List.isProperBifix_iff.mpr ⟨by simpa using hne,
    by simpa using hlt, ⟨r.map OrderDual.toDual, by rw [← List.map_append, hr]⟩,
    ⟨l.map OrderDual.toDual, by rw [← List.map_append, hl]⟩⟩)

/-- Every associative Lyndon–Shirshov word is primitive (`List.IsPrimitive`). -/
theorem IsALSW.isPrimitive {w : FreeMonoid X} (hw : IsALSW w) : List.IsPrimitive w.toList := by
  have hprim := (isALSW_iff_list_isLyndon.mp hw).isPrimitive; rw [List.isPrimitive_iff] at hprim ⊢
  refine ⟨fun h0 ↦ hprim.1 (by simp [h0]), fun d hd0 hd hrot ↦ hprim.2 d hd0 (by simpa using hd) ?_⟩
  rw [← List.map_rotate, hrot]

/-- Every letter in an ALSW `of a * t` is at most the leading letter `a`. -/
theorem IsALSW.head_ge_of_mem {a : X} {t : FreeMonoid X} (hw : IsALSW (of a * t)) {b : X}
    (hb : b ∈ t.toList) : b ≤ a := by
  have hly := isALSW_iff_list_isLyndon.mp hw
  simp only [toList_mul, toList_of, List.singleton_append, List.map_cons] at hly
  exact OrderDual.toDual_le_toDual.mp (hly.head_le_of_mem (List.mem_map_of_mem hb))

/-- Every nontrivial proper suffix `v` of an ALSW `w = a * v` satisfies
`toShirshovLex v < toShirshovLex w`. -/
theorem IsALSW.lt_self_of_suffix {w a v : FreeMonoid X} (hw : IsALSW w) (ha : a ≠ 1) (hv : v ≠ 1)
    (h : w = a * v) : toShirshovLex v < toShirshovLex w := by
  by_contra! hle
  have ha_pos := ne_one_iff_length_pos.mp ha
  have hne : w ≠ v := fun heq ↦ by
    have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (heq.symm.trans h)
    simp only [toList_mul, List.length_append] at this; omega
  rcases shirshovLex_lt_iff_prefix_or_diff.mp (lt_of_le_of_ne hle hne) with ⟨c, _, hwc⟩ |
      ⟨p, w', v', x, y, hxy, hw_eq, hv_eq⟩
  · have hbf := hw.isBifixFree; rw [List.isBifixFree_iff] at hbf
    exact hbf v.toList (List.isProperBifix_iff.mpr ⟨by simpa [FreeMonoid.ext_iff] using hv,
      by simp only [h, toList_mul, List.length_append]; omega,
      ⟨c.toList, by simp [hwc]⟩, ⟨a.toList, by simp [h]⟩⟩)
  · have hlt2 : toShirshovLex w < toShirshovLex (v * a) := by
      rw [hw_eq, hv_eq, mul_assoc (p * of y) v' a]
      exact shirshovLex_lt_of_prefix_diff p hxy w' (v' * a)
    exact lt_asymm (hw.2 a v ha hv h)
      ((toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by simp [h, Nat.add_comm])).mpr hlt2)

/-- Suffix characterization of ALSW. -/
theorem isALSW_iff_lt_suffix {w : FreeMonoid X} :
    IsALSW w ↔ w ≠ 1 ∧
      ∀ a v : FreeMonoid X, a ≠ 1 → v ≠ 1 → w = a * v → toShirshovLex v < toShirshovLex w := by
  refine ⟨fun hw ↦ ⟨hw.ne_one, fun a v ha hv h ↦ hw.lt_self_of_suffix ha hv h⟩,
    fun ⟨hw, hsuff⟩ ↦ ⟨hw, fun u v hu hv h ↦ ?_⟩⟩
  have hnp : ¬ w.toList <+: v.toList := fun hpref ↦ by
    have := hpref.length_le; have := ne_one_iff_length_pos.mp hu
    have : w.toList.length = u.toList.length + v.toList.length := by simp [h]
    omega
  have hsh := shirshovLex_mul_lt_mul_right_of_not_prefix (hsuff u v hu hv h) hnp u 1
  simp only [mul_one] at hsh
  exact (toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by simp [h, Nat.add_comm])).mpr hsh

/-- If `u` and `v` are ALSW and `toShirshovLex v < toShirshovLex u`, then `u * v` is ALSW. -/
theorem isALSW_mul_of_lt {u v : FreeMonoid X} (hu : IsALSW u) (hv : IsALSW v)
    (hvu : toShirshovLex v < toShirshovLex u) : IsALSW (u * v) := by
  have hv_lt_uv : toShirshovLex v < toShirshovLex (u * v) := by
    by_cases hpref : u.toList <+: v.toList
    · rcases hpref with ⟨t, ht⟩
      have hv_eq : v = u * ofList t := FreeMonoid.ext (by simpa using ht.symm)
      have ht_ne : ofList t ≠ 1 := fun h0 ↦ by
        rw [hv_eq, h0, mul_one] at hvu; exact lt_irrefl _ hvu
      simpa only [← hv_eq] using
        (toShirshovLex_mul_lt_mul_left_iff u).mpr (hv.lt_self_of_suffix hu.ne_one ht_ne hv_eq)
    · simpa using shirshovLex_mul_lt_mul_right_of_not_prefix hvu hpref 1 v
  refine isALSW_iff_lt_suffix.mpr ⟨mul_ne_one_left hu.ne_one, fun a s ha hs hsplit ↦ ?_⟩
  have := ne_one_iff_length_pos.mp ha; have := ne_one_iff_length_pos.mp hs
  have := hu.length_pos; have := hv.length_pos
  have hlen_sum : a.toList.length + s.toList.length = u.toList.length + v.toList.length := by
    simpa [toList_mul] using congrArg (fun z : FreeMonoid X ↦ z.toList.length) hsplit.symm
  rcases Nat.lt_trichotomy s.toList.length v.toList.length with hlt | heq | hgt
  · obtain ⟨b, _, hv_eq⟩ := split_of_mul_eq_mul_le hsplit (by omega)
    have hb_ne : b ≠ 1 := ne_one_iff_length_pos.mpr (by
      have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hv_eq
      simp only [toList_mul, List.length_append] at this; omega)
    exact (hv.lt_self_of_suffix hb_ne hs hv_eq).trans hv_lt_uv
  · exact (eq_of_mul_eq_mul_of_length_eq hsplit.symm heq) ▸ hv_lt_uv
  · obtain ⟨s₁, hu_eq, hs_eq⟩ := split_of_mul_eq_mul_le hsplit.symm (by omega)
    have hs₁_ne : s₁ ≠ 1 := ne_one_iff_length_pos.mpr (by
      have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hs_eq
      simp only [toList_mul, List.length_append] at this; omega)
    have hnp : ¬ u.toList <+: s₁.toList := fun hpref ↦ by
      have := hpref.length_le; have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hu_eq
      simp only [toList_mul, List.length_append] at this; omega
    rw [hs_eq]
    exact shirshovLex_mul_lt_mul_right_of_not_prefix (hu.lt_self_of_suffix ha hs₁_ne hu_eq) hnp v v

/-- Overlap closure for ALSW: if `a * u` and `u * b` are ALSW (`a, u, b ≠ 1`), so is `a * u * b`. -/
theorem isALSW_overlap {a u b : FreeMonoid X} (hau : IsALSW (a * u)) (hub : IsALSW (u * b))
    (ha : a ≠ 1) (hu : u ≠ 1) (hb : b ≠ 1) : IsALSW (a * u * b) := by
  have := ne_one_iff_length_pos.mp ha; have := ne_one_iff_length_pos.mp hu
  have := ne_one_iff_length_pos.mp hb
  have hlt_ub_au := (toShirshovLex_mul_lt_left u hb).trans (hau.lt_self_of_suffix ha hu rfl)
  have hnp_au_ub : ¬ (a * u).toList <+: (u * b).toList := by
    intro ⟨r, hr⟩
    have hlen := congrArg List.length hr; simp only [toList_mul, List.length_append] at hlen
    have hpref_u : u.toList <+: (a * u).toList := by
      have h1 := congrArg (List.take u.toList.length) hr
      conv_lhs at h1 => rw [List.take_append_of_le_length (by simp)]
      conv_rhs at h1 => rw [toList_mul, List.take_left]
      exact h1 ▸ List.take_prefix _ _
    have hbf := hau.isBifixFree; rw [List.isBifixFree_iff] at hbf
    exact hbf u.toList (List.isProperBifix_iff.mpr
      ⟨by simpa [FreeMonoid.ext_iff] using hu, by simp; omega, hpref_u, ⟨a.toList, by simp⟩⟩)
  have hlt_ub_aub : toShirshovLex (u * b) < toShirshovLex (a * u * b) := by
    simpa only [mul_one] using shirshovLex_mul_lt_mul_right_of_not_prefix hlt_ub_au hnp_au_ub 1 b
  refine isALSW_iff_lt_suffix.mpr ⟨mul_ne_one_right hb, fun p s hp hs hsplit ↦ ?_⟩
  have := ne_one_iff_length_pos.mp hp; have := ne_one_iff_length_pos.mp hs
  have hsplit' : p * s = a * (u * b) := by rw [← hsplit, mul_assoc]
  have hlen_sum : p.toList.length + s.toList.length =
      a.toList.length + u.toList.length + b.toList.length := by
    simpa [toList_mul, Nat.add_assoc] using
      congrArg (fun z : FreeMonoid X ↦ z.toList.length) hsplit'
  have hub_len : (u * b).toList.length = u.toList.length + b.toList.length := by simp
  rcases Nat.lt_trichotomy s.toList.length (u * b).toList.length with hlt | heq | hgt
  · obtain ⟨q, _, hub_eq⟩ := split_of_mul_eq_mul_le hsplit'.symm (by omega)
    have hq_ne : q ≠ 1 := ne_one_iff_length_pos.mpr (by
      have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hub_eq
      simp only [toList_mul, List.length_append] at this; omega)
    exact (hub.lt_self_of_suffix hq_ne hs hub_eq).trans hlt_ub_aub
  · exact (eq_of_mul_eq_mul_of_length_eq hsplit'.symm heq.symm) ▸ hlt_ub_aub
  · obtain ⟨a₂, ha_eq, hs_eq⟩ := split_of_mul_eq_mul_le hsplit' (by omega)
    have ha₂_pos : 0 < a₂.toList.length := by
      have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hs_eq
      simp only [toList_mul, List.length_append] at this; omega
    have ha₂u_lt : toShirshovLex (a₂ * u) < toShirshovLex (a * u) :=
      hau.lt_self_of_suffix hp (mul_ne_one_right hu) (by rw [ha_eq, mul_assoc])
    have hnp : ¬ (a * u).toList <+: (a₂ * u).toList := fun hpref ↦ by
      have := hpref.length_le
      have : (a₂ * u).toList.length = a₂.toList.length + u.toList.length := by simp
      have : (a * u).toList.length = a.toList.length + u.toList.length := by simp
      have := congrArg (fun z : FreeMonoid X ↦ z.toList.length) ha_eq
      simp only [toList_mul, List.length_append] at this; omega
    rw [hs_eq, ← mul_assoc]
    exact shirshovLex_mul_lt_mul_right_of_not_prefix ha₂u_lt hnp b b

end ALSW

end FreeMonoid
