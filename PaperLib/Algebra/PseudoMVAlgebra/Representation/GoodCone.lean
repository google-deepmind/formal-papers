module

public import PaperLib.Algebra.PseudoMVAlgebra.Representation.GoodSequence

/-!
# Opposite Duality, Right Subtraction, and Lattice Cone Structure on Good Sequences

This module completes the ordered-cone calculus of `PseudoMVAlgebra.GoodSeq` via additive-reversing
duality with `Mᵃᵒᵖ`, establishing right order reflection and cancellation, right order subtraction
`PseudoMVAlgebra.GoodSeq.subR`, bilateral distributivity of addition over joins and meets,
commutativity of orthogonal good sequences, and domination by natural multiples of `single 1`.

## Main declarations

- `PseudoMVAlgebra.GoodSeq.toOp`, `PseudoMVAlgebra.GoodSeq.fromOp`,
  `PseudoMVAlgebra.GoodSeq.toOp_add`, `PseudoMVAlgebra.GoodSeq.toOp_le_toOp_iff`: involutive
  order-preserving additive anti-equivalence between `GoodSeq M` and `GoodSeq Mᵃᵒᵖ`.
- `PseudoMVAlgebra.GoodSeq.add_le_add_iff_right`, `PseudoMVAlgebra.GoodSeq.instIsRightCancelAdd`,
  `PseudoMVAlgebra.GoodSeq.subR`, `PseudoMVAlgebra.GoodSeq.subR_add_of_le`: right order reflection,
  right cancellation, and right subtraction on `GoodSeq M`.
- `PseudoMVAlgebra.GoodSeq.add_sup`, `PseudoMVAlgebra.GoodSeq.sup_add`,
  `PseudoMVAlgebra.GoodSeq.add_inf`, `PseudoMVAlgebra.GoodSeq.inf_add`,
  `PseudoMVAlgebra.GoodSeq.add_comm_of_inf_eq_zero`,
  `PseudoMVAlgebra.GoodSeq.add_eq_sup_of_inf_eq_zero_goodSeq`,
  `PseudoMVAlgebra.GoodSeq.exists_le_nsmul_single_one`: bilateral distributivity over `⊔` and `⊓`,
  orthogonality commutativity, and strong-unit domination.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section GoodSeqOppositeBridge

namespace PseudoMVAlgebra

namespace GoodSeq

variable {M : Type*} [PseudoMVAlgebra M]

private lemma single_op_add_single_op (x y : M) :
    single (AddOpposite.op y) + single (AddOpposite.op x) =
      single (AddOpposite.op (pCarry x y)) + single (AddOpposite.op (x + y)) := by
  have h1 : AddOpposite.op y + AddOpposite.op x =
      AddOpposite.op (pCarry x y) + AddOpposite.op (x + y) :=
    congr_arg AddOpposite.op
      ((isGoodPair_iff_add_eq_left _ _).mp (isGoodPair_add_pCarry x y)).symm
  rw [single_add_single, single_add_single, h1, pCarry_op_eq]

private lemma foldr_op_append (l₁ l₂ : List M) :
    (l₁ ++ l₂).foldr (fun x acc ↦ acc + single (AddOpposite.op x)) (0 : GoodSeq Mᵃᵒᵖ) =
      l₂.foldr (fun x acc ↦ acc + single (AddOpposite.op x)) 0 +
        l₁.foldr (fun x acc ↦ acc + single (AddOpposite.op x)) 0 := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, add_assoc]

private lemma foldr_op_range_eq_of_eq_zero_ge (a : GoodSeq M) {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ i : ℕ, m ≤ i → a i = 0) :
    ((List.range n).map a).foldr (fun x acc ↦ acc + single (AddOpposite.op x)) (0 : GoodSeq Mᵃᵒᵖ) =
      ((List.range m).map a).foldr (fun x acc ↦ acc + single (AddOpposite.op x)) 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, List.range_succ, List.map_append, List.map_singleton, foldr_op_append,
      List.foldr_cons, List.foldr_nil, hm (m + k) (by omega), AddOpposite.op_zero,
      single_zero_eq, add_zero, zero_add, ih]

/-- Canonical additive-reversing map `GoodSeq M → GoodSeq Mᵃᵒᵖ` sending a good sequence
$(a_0, \dots, a_{n-1})$ to $\mathrm{single}(\mathrm{op}\;a_{n-1}) + \dots +
\mathrm{single}(\mathrm{op}\;a_0)$. -/
noncomputable def toOp (a : GoodSeq M) : GoodSeq Mᵃᵒᵖ :=
  ((List.range (Classical.choose a.exists_eq_zero_ge)).map a).foldr
    (fun x acc ↦ acc + single (AddOpposite.op x)) 0

/-- Definitional unfolding of `toOp a`. -/
lemma toOp_def (a : GoodSeq M) :
    toOp a = ((List.range (Classical.choose a.exists_eq_zero_ge)).map a).foldr
      (fun x acc ↦ acc + single (AddOpposite.op x)) 0 := rfl

/-- Characterization of `toOp a` independent of the chosen support bound `n`. -/
lemma toOp_eq_foldr_of_eq_zero_ge {a : GoodSeq M} {n : ℕ} (hn : ∀ i : ℕ, n ≤ i → a i = 0) :
    toOp a = ((List.range n).map a).foldr
      (fun x acc ↦ acc + single (AddOpposite.op x)) 0 := by
  let N := Classical.choose a.exists_eq_zero_ge
  have hN : ∀ i : ℕ, N ≤ i → a i = 0 := Classical.choose_spec a.exists_eq_zero_ge
  rcases le_total N n with hle | hle
  · exact (foldr_op_range_eq_of_eq_zero_ge a hle hN).symm
  · exact foldr_op_range_eq_of_eq_zero_ge a hle hn

/-- `toOp` sends `0` to `0`. -/
@[simp]
lemma toOp_zero : toOp (0 : GoodSeq M) = 0 :=
  toOp_eq_foldr_of_eq_zero_ge (n := 0) fun _ _ ↦ rfl

/-- `toOp` maps `single x` to `single (AddOpposite.op x)`. -/
@[simp]
lemma toOp_single (x : M) : toOp (single x) = single (AddOpposite.op x) := by
  rw [toOp_eq_foldr_of_eq_zero_ge (n := 1) fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl]
  simp

private lemma foldr_op_range_cons :
    ∀ (n : ℕ) (x : M) (a : GoodSeq M),
      single (AddOpposite.op (carrySeq x a n)) +
          ((List.range n).map (cons x a)).foldr
            (fun y acc ↦ acc + single (AddOpposite.op y)) 0 =
        ((List.range n).map a).foldr (fun y acc ↦ acc + single (AddOpposite.op y)) 0 +
          single (AddOpposite.op x)
  | 0, x, _ => by simp
  | n + 1, x, a => by
    rw [List.range_succ, List.map_append, List.map_singleton, foldr_op_append,
      List.map_append, List.map_singleton, foldr_op_append, List.foldr_cons, List.foldr_nil,
      List.foldr_cons, List.foldr_nil, zero_add, zero_add, ← add_assoc, carrySeq_succ, cons_apply,
      ← single_op_add_single_op, add_assoc, foldr_op_range_cons n x a, ← add_assoc]

/-- `toOp` converts left insertion `cons x a` into right addition of `single (AddOpposite.op x)`. -/
lemma toOp_cons (x : M) (a : GoodSeq M) :
    toOp (cons x a) = toOp a + single (AddOpposite.op x) := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  have hxn : ∀ i : ℕ, n + 1 ≤ i → cons x a i = 0 :=
    fun _ hi ↦ cons_apply_eq_zero_of_eq_zero_ge x hn hi
  have hc_end : carrySeq x a (n + 1) = 0 := carrySeq_eq_zero_of_eq_zero_ge x hn le_rfl
  rw [toOp_eq_foldr_of_eq_zero_ge hxn, toOp_eq_foldr_of_eq_zero_ge hn]
  have h := foldr_op_range_cons (n + 1) x a
  rwa [hc_end, AddOpposite.op_zero, single_zero_eq, zero_add,
    foldr_op_range_eq_of_eq_zero_ge a (Nat.le_succ n) hn] at h

/-- The opposite good-sequence map `toOp` reverses monoid addition:
`toOp (a + b) = toOp b + toOp a`. -/
theorem toOp_add (a b : GoodSeq M) : toOp (a + b) = toOp b + toOp a := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  have ha : a = consList ((List.range n).map a) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hn, add_zero_goodSeq]
  have hlist : ∀ l : List M, toOp (consList l 0 + b) = toOp b + toOp (consList l 0) := by
    intro l
    induction l with
    | nil => simp [consList_nil]
    | cons x l ih =>
      rw [consList_cons, cons_eq_single_add, add_assoc, ← cons_eq_single_add, toOp_cons, ih,
        ← cons_eq_single_add x (consList l 0), toOp_cons, add_assoc]
  exact ha ▸ hlist ((List.range n).map a)

/-- Inverse of `toOp`, mapping `GoodSeq Mᵃᵒᵖ → GoodSeq M` by stripping `AddOpposite.op` twice. -/
noncomputable def fromOp (b : GoodSeq Mᵃᵒᵖ) : GoodSeq M :=
  ⟨fun i ↦ (toOp b i).unop.unop,
   ⟨fun i ↦ by
      have h := (toOp b).isGoodPair_succ i
      rw [isGoodPair_iff] at h ⊢
      exact congr_arg (fun z ↦ z.unop.unop) h,
    let ⟨N, hN⟩ := (toOp b).exists_eq_zero_ge
    ⟨N, fun i hi ↦ congr_arg (fun z ↦ z.unop.unop) (hN i hi)⟩⟩⟩

/-- Evaluation of `fromOp b` at index `i`. -/
@[simp, grind =]
lemma fromOp_apply (b : GoodSeq Mᵃᵒᵖ) (i : ℕ) : fromOp b i = (toOp b i).unop.unop := rfl

/-- Definitional formula for the underlying function of `fromOp b`. -/
lemma fromOp_def (b : GoodSeq Mᵃᵒᵖ) :
    (fromOp b : ℕ → M) = fun i ↦ (toOp b i).unop.unop := rfl

private def unopTwice (c : GoodSeq Mᵃᵒᵖᵃᵒᵖ) : GoodSeq M :=
  ⟨fun i ↦ (c i).unop.unop,
   ⟨fun i ↦ by
      have h := c.isGoodPair_succ i
      rw [isGoodPair_iff] at h ⊢
      exact congr_arg (fun z ↦ z.unop.unop) h,
    let ⟨N, hN⟩ := c.exists_eq_zero_ge
    ⟨N, fun i hi ↦ congr_arg (fun z ↦ z.unop.unop) (hN i hi)⟩⟩⟩

private lemma fromOp_eq_unopTwice (b : GoodSeq Mᵃᵒᵖ) : fromOp b = unopTwice (toOp b) := rfl

private lemma unopTwice_zero : unopTwice (0 : GoodSeq Mᵃᵒᵖᵃᵒᵖ) = 0 := rfl

private lemma unopTwice_cons (z : Mᵃᵒᵖᵃᵒᵖ) (c : GoodSeq Mᵃᵒᵖᵃᵒᵖ) :
    unopTwice (cons z c) = cons z.unop.unop (unopTwice c) := by
  have hcarry : ∀ i : ℕ, (carrySeq z c i).unop.unop = carrySeq z.unop.unop (unopTwice c) i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [carrySeq_succ, carrySeq_succ, ← ih]
      rfl
  ext i
  exact congr_arg₂ (· + ·) (hcarry i) rfl

private lemma unopTwice_add (c₁ c₂ : GoodSeq Mᵃᵒᵖᵃᵒᵖ) :
    unopTwice (c₁ + c₂) = unopTwice c₁ + unopTwice c₂ := by
  obtain ⟨n, hn⟩ := c₁.exists_eq_zero_ge
  have hc₁ : c₁ = consList ((List.range n).map c₁) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hn, add_zero_goodSeq]
  have hlist : ∀ l : List Mᵃᵒᵖᵃᵒᵖ,
      unopTwice (consList l 0 + c₂) = unopTwice (consList l 0) + unopTwice c₂ := by
    intro l
    induction l with
    | nil => simp [consList_nil, unopTwice_zero]
    | cons z l ih =>
      rw [consList_cons, cons_eq_single_add, add_assoc, ← cons_eq_single_add, unopTwice_cons, ih,
        ← cons_eq_single_add z (consList l 0), unopTwice_cons, cons_eq_single_add,
        cons_eq_single_add, add_assoc]
  exact hc₁ ▸ hlist ((List.range n).map c₁)

/-- `fromOp` reverses monoid addition: `fromOp (b₁ + b₂) = fromOp b₂ + fromOp b₁`. -/
lemma fromOp_add (b₁ b₂ : GoodSeq Mᵃᵒᵖ) : fromOp (b₁ + b₂) = fromOp b₂ + fromOp b₁ := by
  rw [fromOp_eq_unopTwice, toOp_add, unopTwice_add, ← fromOp_eq_unopTwice, ← fromOp_eq_unopTwice]

/-- `fromOp` sends `0` to `0`. -/
@[simp]
lemma fromOp_zero : fromOp (0 : GoodSeq Mᵃᵒᵖ) = 0 := by
  rw [fromOp_eq_unopTwice, toOp_zero, unopTwice_zero]

/-- `fromOp` maps `single y` to `single y.unop`. -/
@[simp]
lemma fromOp_single (y : Mᵃᵒᵖ) : fromOp (single y) = single y.unop := by
  rw [fromOp_eq_unopTwice, toOp_single]
  exact ext fun | 0 => rfl | _ + 1 => rfl

/-- `fromOp` is a left inverse to `toOp`. -/
@[simp]
lemma fromOp_toOp (a : GoodSeq M) : fromOp (toOp a) = a := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  have ha : a = consList ((List.range n).map a) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hn, add_zero_goodSeq]
  have hlist : ∀ l : List M, fromOp (toOp (consList l 0)) = consList l 0 := by
    intro l
    induction l with
    | nil => simp [consList_nil]
    | cons x l ih =>
      rw [consList_cons, toOp_cons, fromOp_add, fromOp_single, AddOpposite.unop_op, ih,
        cons_eq_single_add]
  exact ha ▸ hlist ((List.range n).map a)

/-- `toOp` is a left inverse to `fromOp`. -/
@[simp]
lemma toOp_fromOp (b : GoodSeq Mᵃᵒᵖ) : toOp (fromOp b) = b := by
  obtain ⟨n, hn⟩ := b.exists_eq_zero_ge
  have hb : b = consList ((List.range n).map b) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hn, add_zero_goodSeq]
  have hlist : ∀ l : List Mᵃᵒᵖ, toOp (fromOp (consList l 0)) = consList l 0 := by
    intro l
    induction l with
    | nil => simp [consList_nil]
    | cons y l ih =>
      rw [consList_cons, cons_eq_single_add, fromOp_add, fromOp_single, toOp_add, toOp_single,
        AddOpposite.op_unop, ih]
  exact hb ▸ hlist ((List.range n).map b)

end GoodSeq

end PseudoMVAlgebra

end GoodSeqOppositeBridge

section GoodSeqRightSubAndLattice

namespace PseudoMVAlgebra

namespace GoodSeq

variable {M : Type*} [PseudoMVAlgebra M]

/-- The opposite good-sequence map `toOp` preserves and reflects componentwise order:
`toOp a ≤ toOp b ↔ a ≤ b`. -/
theorem toOp_le_toOp_iff {a b : GoodSeq M} : toOp a ≤ toOp b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨d, hd⟩ := (le_iff_exists_add_right (toOp a) (toOp b)).mp h
    have hd' := congr_arg fromOp hd
    rw [fromOp_add, fromOp_toOp, fromOp_toOp] at hd'
    exact hd' ▸ le_add_left_goodSeq (fromOp d) a
  · obtain ⟨c, rfl⟩ := (le_iff_exists_add_right a b).mp h
    rw [toOp_add]
    exact le_add_left_goodSeq (toOp c) (toOp a)

/-- Right order reflection on `GoodSeq M`: `b + a ≤ c + a` holds if and only if `b ≤ c`. -/
@[simp]
theorem add_le_add_iff_right (a : GoodSeq M) {b c : GoodSeq M} :
    b + a ≤ c + a ↔ b ≤ c := by
  rw [← toOp_le_toOp_iff, toOp_add, toOp_add, add_le_add_iff_left, toOp_le_toOp_iff]

/-- Right cancellation on `GoodSeq M`. -/
noncomputable instance instIsRightCancelAdd : IsRightCancelAdd (GoodSeq M) where
  add_right_cancel a _ _ h :=
    le_antisymm ((add_le_add_iff_right a).mp h.le) ((add_le_add_iff_right a).mp h.ge)

/-- Right subtraction `subR b a` on `GoodSeq M`, satisfying `subR b a + a = b` whenever `a ≤ b`. -/
noncomputable def subR (b a : GoodSeq M) : GoodSeq M :=
  fromOp (subL (toOp b) (toOp a))

/-- Definitional unfolding of `subR b a`. -/
lemma subR_def (b a : GoodSeq M) : subR b a = fromOp (subL (toOp b) (toOp a)) := rfl

/-- Right subtraction cancels right addition: `subR (b + a) a = b`. -/
@[simp]
lemma subR_add_self (b a : GoodSeq M) : subR (b + a) a = b := by
  rw [subR_def, toOp_add, subL_add_self, fromOp_toOp]

/-- Whenever `a ≤ b` in `GoodSeq M`, right subtraction satisfies `subR b a + a = b`. -/
theorem subR_add_of_le {a b : GoodSeq M} (h : a ≤ b) : subR b a + a = b := by
  calc subR b a + a
      = fromOp (subL (toOp b) (toOp a)) + fromOp (toOp a) := by rw [subR_def, fromOp_toOp]
    _ = fromOp (toOp a + subL (toOp b) (toOp a)) := (fromOp_add _ _).symm
    _ = fromOp (toOp b) := by rw [add_subL_of_le (toOp_le_toOp_iff.mpr h)]
    _ = b := fromOp_toOp b

/-- Order characterization via left summands: `a ≤ b ↔ ∃ c, c + a = b`. -/
lemma le_iff_exists_add_left (a b : GoodSeq M) : a ≤ b ↔ ∃ c : GoodSeq M, c + a = b :=
  ⟨fun h ↦ ⟨subR b a, subR_add_of_le h⟩, fun ⟨c, hc⟩ ↦ hc ▸ le_add_left_goodSeq c a⟩

/-- Left addition distributes over supremum in `GoodSeq M`. -/
theorem add_sup (a b c : GoodSeq M) : a + (b ⊔ c) = (a + b) ⊔ (a + c) := by
  refine le_antisymm ?_
    (sup_le ((add_le_add_iff_left a).mpr le_sup_left) ((add_le_add_iff_left a).mpr le_sup_right))
  have ha : a ≤ (a + b) ⊔ (a + c) := (le_add_right_goodSeq a b).trans le_sup_left
  obtain ⟨z, hz⟩ := (le_iff_exists_add_right a _).mp ha
  have hb : b ≤ z := (add_le_add_iff_left a).mp (hz ▸ le_sup_left)
  have hc : c ≤ z := (add_le_add_iff_left a).mp (hz ▸ le_sup_right)
  exact ((add_le_add_iff_left a).mpr (sup_le hb hc)).trans_eq hz

/-- Right addition distributes over supremum in `GoodSeq M`. -/
theorem sup_add (b c a : GoodSeq M) : (b ⊔ c) + a = (b + a) ⊔ (c + a) := by
  refine le_antisymm ?_
    (sup_le ((add_le_add_iff_right a).mpr le_sup_left) ((add_le_add_iff_right a).mpr le_sup_right))
  have ha : a ≤ (b + a) ⊔ (c + a) := (le_add_left_goodSeq b a).trans le_sup_left
  obtain ⟨z, hz⟩ := (le_iff_exists_add_left a _).mp ha
  have hb : b ≤ z := (add_le_add_iff_right a).mp (hz ▸ le_sup_left)
  have hc : c ≤ z := (add_le_add_iff_right a).mp (hz ▸ le_sup_right)
  exact ((add_le_add_iff_right a).mpr (sup_le hb hc)).trans_eq hz

/-- Left addition distributes over infimum in `GoodSeq M`. -/
theorem add_inf (a b c : GoodSeq M) : a + (b ⊓ c) = (a + b) ⊓ (a + c) := by
  refine le_antisymm
    (le_inf ((add_le_add_iff_left a).mpr inf_le_left) ((add_le_add_iff_left a).mpr inf_le_right)) ?_
  have ha : a ≤ (a + b) ⊓ (a + c) :=
    le_inf (le_add_right_goodSeq a b) (le_add_right_goodSeq a c)
  obtain ⟨z, hz⟩ := (le_iff_exists_add_right a _).mp ha
  have hb : z ≤ b := (add_le_add_iff_left a).mp (hz.symm ▸ inf_le_left)
  have hc : z ≤ c := (add_le_add_iff_left a).mp (hz.symm ▸ inf_le_right)
  exact hz ▸ (add_le_add_iff_left a).mpr (le_inf hb hc)

/-- Right addition distributes over infimum in `GoodSeq M`. -/
theorem inf_add (b c a : GoodSeq M) : (b ⊓ c) + a = (b + a) ⊓ (c + a) := by
  refine le_antisymm
    (le_inf ((add_le_add_iff_right a).mpr inf_le_left) ((add_le_add_iff_right a).mpr inf_le_right))
    ?_
  have ha : a ≤ (b + a) ⊓ (c + a) :=
    le_inf (le_add_left_goodSeq b a) (le_add_left_goodSeq c a)
  obtain ⟨z, hz⟩ := (le_iff_exists_add_left a _).mp ha
  have hb : z ≤ b := (add_le_add_iff_right a).mp (hz.symm ▸ inf_le_left)
  have hc : z ≤ c := (add_le_add_iff_right a).mp (hz.symm ▸ inf_le_right)
  exact hz ▸ (add_le_add_iff_right a).mpr (le_inf hb hc)

private lemma single_comm_of_inf_eq_zero {x y : M} (h : x ⊓ y = 0) :
    single x + single y = single y + single x := by
  have hp : IsPartialAddDefined x y := by
    rw [isPartialAddDefined_iff]
    exact le_antisymm ((le_inf (pMul_le_right y x) (pMul_le_left y x)).trans_eq h) (zero_le _)
  have hp' : IsPartialAddDefined y x := by
    rw [isPartialAddDefined_iff]
    exact le_antisymm ((le_inf (pMul_le_left x y) (pMul_le_right x y)).trans_eq h) (zero_le _)
  rw [single_add_single_of_isPartialAddDefined hp, single_add_single_of_isPartialAddDefined hp',
    add_eq_sup_of_inf_eq_zero h, add_eq_sup_of_inf_eq_zero (inf_comm x y ▸ h), sup_comm]

/-- Orthogonal good sequences commute additively (`a ⊓ b = 0 → a + b = b + a`). -/
theorem add_comm_of_inf_eq_zero {a b : GoodSeq M} (hab : a ⊓ b = 0) :
    a + b = b + a := by
  have hxy : ∀ i j : ℕ, a i ⊓ b j = 0 := fun i j ↦
    le_antisymm
      ((inf_le_inf (a.antitone (Nat.zero_le i)) (b.antitone (Nat.zero_le j))).trans_eq
        (DFunLike.congr_fun hab 0))
      (zero_le _)
  obtain ⟨na, hna⟩ := a.exists_eq_zero_ge
  obtain ⟨nb, hnb⟩ := b.exists_eq_zero_ge
  have ha : a = consList ((List.range na).map a) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hna, add_zero_goodSeq]
  have hb : b = consList ((List.range nb).map b) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hnb, add_zero_goodSeq]
  have hcomm_list : ∀ (la lb : List M),
      (∀ x ∈ la, ∀ y ∈ lb, x ⊓ y = 0) →
      consList la 0 + consList lb 0 = consList lb 0 + consList la 0 := by
    intro la
    induction la with
    | nil => simp [consList_nil]
    | cons x la ihla =>
      intro lb hmem
      have hsingle_lb : ∀ lb' : List M, (∀ y ∈ lb', x ⊓ y = 0) →
          single x + consList lb' 0 = consList lb' 0 + single x := by
        intro lb' hmem'
        induction lb' with
        | nil => simp [consList_nil]
        | cons y lb' ihlb =>
          calc single x + consList (y :: lb') 0
              = (single x + single y) + consList lb' 0 := by
                rw [consList_cons, cons_eq_single_add, add_assoc]
            _ = single y + (single x + consList lb' 0) := by
                rw [single_comm_of_inf_eq_zero (hmem' y List.mem_cons_self), add_assoc]
            _ = single y + (consList lb' 0 + single x) := by
                rw [ihlb (fun z hz ↦ hmem' z (List.mem_cons_of_mem y hz))]
            _ = consList (y :: lb') 0 + single x := by
                rw [← add_assoc, ← cons_eq_single_add, consList_cons]
      calc consList (x :: la) 0 + consList lb 0
          = single x + (consList la 0 + consList lb 0) := by
            rw [consList_cons, cons_eq_single_add, add_assoc]
        _ = (single x + consList lb 0) + consList la 0 := by
            rw [ihla lb (fun z hz y hy ↦ hmem z (List.mem_cons_of_mem x hz) y hy), add_assoc]
        _ = (consList lb 0 + single x) + consList la 0 := by
            rw [hsingle_lb lb (fun y hy ↦ hmem x List.mem_cons_self y hy)]
        _ = consList lb 0 + consList (x :: la) 0 := by
            rw [add_assoc, ← cons_eq_single_add, consList_cons]
  rw [ha, hb]
  refine hcomm_list _ _ fun x hx y hy ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  exact hxy i j

/-- Orthogonal good sequences satisfy `a + b = a ⊔ b`. -/
theorem add_eq_sup_of_inf_eq_zero_goodSeq {a b : GoodSeq M} (hab : a ⊓ b = 0) :
    a + b = a ⊔ b := by
  have hle : a ⊔ b ≤ a + b := sup_le (le_add_right_goodSeq a b) (le_add_left_goodSeq a b)
  obtain ⟨w, hw⟩ := (le_iff_exists_add_right (a ⊔ b) (a + b)).mp hle
  rw [sup_add] at hw
  have hwb : w ≤ b := (add_le_add_iff_left a).mp (hw ▸ le_sup_left)
  have hwa : w ≤ a := (add_le_add_iff_left b).mp
    ((add_comm_of_inf_eq_zero hab ▸ hw) ▸ le_sup_right)
  have hw0 : w = 0 := le_antisymm ((le_inf hwa hwb).trans_eq hab) w.nonneg
  calc a + b = (a ⊔ b) + w := by rw [sup_add, hw]
    _ = a ⊔ b := by rw [hw0, add_zero]

/-- Entry `i` of `n • single (1 : M)` is `1` for `i < n` and `0` otherwise. -/
lemma nsmul_single_one_apply :
    ∀ (n i : ℕ), ((n • single (1 : M) : GoodSeq M) i) = if i < n then 1 else 0
  | 0, i => by rw [zero_nsmul, zero_apply]; simp
  | n + 1, i => by
    have hsucc : ((n + 1) • single (1 : M) : GoodSeq M) = cons 1 (n • single 1) := by
      rw [succ_nsmul', ← cons_eq_single_add]
    have hcarry : ∀ k : ℕ,
        carrySeq (1 : M) (n • single (1 : M) : GoodSeq M) k = if k ≤ n then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [carrySeq_succ, ih, nsmul_single_one_apply n k]
        by_cases hk : k < n
        · have hk1 : k ≤ n := hk.le
          have hk2 : k + 1 ≤ n := hk
          simp [hk, hk1, hk2]
        · have hk2 : ¬ (k + 1 ≤ n) := by omega
          simp [hk, hk2]
    rw [hsucc, cons_apply, hcarry i, nsmul_single_one_apply n i]
    by_cases hi : i < n
    · have hi1 : i ≤ n := hi.le
      have hi2 : i < n + 1 := Nat.lt_succ_of_lt hi
      simp [hi, hi1, hi2]
    · by_cases hieq : i = n
      · subst hieq; simp
      · have hi1 : ¬ (i ≤ n) := by omega
        have hi2 : ¬ (i < n + 1) := by omega
        simp [hi, hi1, hi2]

/-- Every good sequence is bounded above by `n • single 1` for some `n : ℕ`. -/
theorem exists_le_nsmul_single_one (a : GoodSeq M) :
    ∃ n : ℕ, a ≤ n • single 1 := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  refine ⟨n, fun i ↦ ?_⟩
  rw [nsmul_single_one_apply]
  by_cases hi : i < n
  · simp [hi]
  · rw [hn i (Nat.not_lt.mp hi)]
    simp [hi]

end GoodSeq

end PseudoMVAlgebra

end GoodSeqRightSubAndLattice
