module

public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Carry

/-!
# Good Sequences and the Positive-Cone Monoid of a Pseudo MV-Algebra

This module constructs the cancellative, bi-subtractive distributive-lattice monoid
`PseudoMVAlgebra.GoodSeq` of finitely supported good sequences over an arbitrary (not necessarily
commutative) Georgescu–Iorgulescu pseudo MV-algebra `M`, forming the positive cone of
Dvurečenskij's universal unital $\ell$-group.

## Main declarations

- `PseudoMVAlgebra.IsGoodSeqFn`, `PseudoMVAlgebra.GoodSeq`, `PseudoMVAlgebra.GoodSeq.single`,
  `PseudoMVAlgebra.GoodSeq.tail`, `PseudoMVAlgebra.GoodSeq.cons`: finitely supported good sequences
  $f : \mathbb{N} \to M$ equipped with componentwise `DistribLattice` and `OrderBot`, single-term
  embedding, tail shift, and carry-propagating left insertion.
- `PseudoMVAlgebra.GoodSeq.instAddMonoid`, `PseudoMVAlgebra.GoodSeq.add_le_add_iff_left`,
  `PseudoMVAlgebra.GoodSeq.subL`: monoid addition, left order reflection and cancellation, and
  left order subtraction.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section GoodSeqCarrier

namespace PseudoMVAlgebra

/-- Predicate asserting that `f : ℕ → M` is a finitely supported good sequence:
`IsGoodPair (f i) (f (i + 1))` for all `i : ℕ`, and `f i = 0` for all sufficiently large `i`. -/
def IsGoodSeqFn {M : Type*} [PseudoMVAlgebra M] (f : ℕ → M) : Prop :=
  (∀ i : ℕ, IsGoodPair (f i) (f (i + 1))) ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → f i = 0

/-- Definitional `@[simp, grind =]` characterization of `IsGoodSeqFn`. -/
@[simp, grind =]
lemma isGoodSeqFn_iff {M : Type*} [PseudoMVAlgebra M] (f : ℕ → M) :
    IsGoodSeqFn f ↔
      (∀ i : ℕ, IsGoodPair (f i) (f (i + 1))) ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → f i = 0 :=
  Iff.rfl

/-- Every good sequence function `f : ℕ → M` is antitone (`i ≤ j → f j ≤ f i`). -/
theorem IsGoodSeqFn.antitone {M : Type*} [PseudoMVAlgebra M] {f : ℕ → M} (hf : IsGoodSeqFn f) :
    Antitone f :=
  antitone_nat_of_succ_le fun i ↦ (hf.1 i).le

/-- Positive witness for `IsGoodSeqFn` on the nontrivial carrier `ThreeChain`. -/
theorem isGoodSeqFn_single_one_threeChain :
    IsGoodSeqFn (fun | 0 => (1 : ThreeChain) | _ + 1 => 0) :=
  ⟨fun | 0 => isGoodPair_zero_right 1 | _ + 1 => isGoodPair_zero_right 0,
   1, fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl⟩

/-- Negative witness for `IsGoodSeqFn` on the nontrivial carrier `ThreeChain` (violating finite
support). -/
theorem not_isGoodSeqFn_const_one_threeChain :
    ¬ IsGoodSeqFn (fun _ : ℕ ↦ (1 : ThreeChain)) := by
  rw [isGoodSeqFn_iff]
  rintro ⟨_, N, hN⟩
  exact absurd (hN N le_rfl) nofun

/- Explicit universe `u` records that `GoodSeq M` lives in the same universe `Type u` as `M`. -/
/-- Carrier of finitely supported good sequences over a pseudo MV-algebra `M`, forming the
positive-cone monoid of Dvurečenskij's universal unital $\ell$-group. -/
def GoodSeq.{u} (M : Type u) [PseudoMVAlgebra M] : Type u :=
  {f : ℕ → M // IsGoodSeqFn f}

namespace GoodSeq

variable {M : Type*} [PseudoMVAlgebra M]

/- `GoodSeq M` is a fresh type definition, so registering `FunLike`, `Zero`, `DistribLattice`,
and `OrderBot` globally introduces zero diamonds. -/
/-- `FunLike` instance viewing a good sequence as a function `ℕ → M`. -/
instance instFunLike : FunLike (GoodSeq M) ℕ M where
  coe a := a.val
  coe_injective _ _ h := Subtype.ext h

/-- Extensionality for `GoodSeq M`: two good sequences are equal iff they agree at every index. -/
@[ext]
lemma ext {a b : GoodSeq M} (h : ∀ i : ℕ, a i = b i) : a = b :=
  DFunLike.ext a b h

/-- Adjacent entries `(a i, a (i + 1))` of a good sequence form a good pair. -/
lemma isGoodPair_succ (a : GoodSeq M) (i : ℕ) : IsGoodPair (a i) (a (i + 1)) :=
  a.property.1 i

/-- Every good sequence vanishes from some index `N : ℕ` onward. -/
lemma exists_eq_zero_ge (a : GoodSeq M) : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → a i = 0 :=
  a.property.2

/-- Every good sequence is antitone as a function `ℕ → M`. -/
lemma antitone (a : GoodSeq M) : Antitone a :=
  a.property.antitone

/-- Zero good sequence (`i ↦ 0`). -/
instance instZero : Zero (GoodSeq M) :=
  ⟨⟨fun _ ↦ 0, ⟨fun _ ↦ isGoodPair_zero_right 0, 0, fun _ _ ↦ rfl⟩⟩⟩

/-- Evaluation of the zero good sequence at any index `i`. -/
@[simp] lemma zero_apply (i : ℕ) : (0 : GoodSeq M) i = 0 := rfl

/-- Componentwise distributive lattice structure on `GoodSeq M`. -/
instance instDistribLattice : DistribLattice (GoodSeq M) where
  le a b := ∀ i : ℕ, a i ≤ b i
  le_refl a i := le_refl (a i)
  le_trans _ _ _ h1 h2 i := (h1 i).trans (h2 i)
  le_antisymm _ _ h1 h2 := ext fun i ↦ le_antisymm (h1 i) (h2 i)
  sup a b := ⟨fun i ↦ a i ⊔ b i, ⟨fun i ↦ (a.isGoodPair_succ i).sup (b.isGoodPair_succ i),
    let ⟨Na, hNa⟩ := a.exists_eq_zero_ge
    let ⟨Nb, hNb⟩ := b.exists_eq_zero_ge
    ⟨max Na Nb, fun i hi ↦ by
      dsimp only
      rw [hNa i ((le_max_left _ _).trans hi), hNb i ((le_max_right _ _).trans hi), sup_idem]⟩⟩⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 i := sup_le (h1 i) (h2 i)
  inf a b := ⟨fun i ↦ a i ⊓ b i, ⟨fun i ↦ (a.isGoodPair_succ i).inf (b.isGoodPair_succ i),
    let ⟨Na, hNa⟩ := a.exists_eq_zero_ge
    ⟨Na, fun i hi ↦ by dsimp only; rw [hNa i hi, inf_eq_left.mpr (zero_le _)]⟩⟩⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 i := le_inf (h1 i) (h2 i)
  le_sup_inf a b c i := le_sup_inf (x := a i) (y := b i) (z := c i)

/-- Bottom element `⊥ = 0` on `GoodSeq M`. -/
instance instOrderBot : OrderBot (GoodSeq M) where
  bot := 0
  bot_le a i := zero_le (a i)

/-- Identification of the bottom element `⊥` of `GoodSeq M` with `0`. -/
@[simp] lemma bot_eq_zero : (⊥ : GoodSeq M) = 0 := rfl

/-- Componentwise characterization of the order on `GoodSeq M`. -/
@[grind =] lemma le_iff {a b : GoodSeq M} : a ≤ b ↔ ∀ i : ℕ, a i ≤ b i := Iff.rfl

/-- Evaluation of a binary join in `GoodSeq M` at index `i`. -/
@[simp, grind =] lemma sup_apply (a b : GoodSeq M) (i : ℕ) : (a ⊔ b) i = a i ⊔ b i := rfl

/-- Evaluation of a binary meet in `GoodSeq M` at index `i`. -/
@[simp, grind =] lemma inf_apply (a b : GoodSeq M) (i : ℕ) : (a ⊓ b) i = a i ⊓ b i := rfl

/-- Every good sequence is nonnegative (`0 ≤ a`). -/
@[simp] lemma nonneg (a : GoodSeq M) : 0 ≤ a := bot_le

/-- A good sequence with leading entry `a 0 = 0` is identically zero. -/
lemma eq_zero_of_apply_zero_eq_zero {a : GoodSeq M} (h0 : a 0 = 0) : a = 0 :=
  ext fun i ↦ le_antisymm ((a.antitone (Nat.zero_le i)).trans_eq h0) (zero_le _)

/-- Single-element good sequence `(x, 0, 0, ...)`. -/
def single (x : M) : GoodSeq M :=
  ⟨fun | 0 => x | _ + 1 => 0,
   ⟨fun | 0 => isGoodPair_zero_right x | _ + 1 => isGoodPair_zero_right 0,
    1, fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl⟩⟩

/-- Definitional formula for the underlying function of `single x`. -/
lemma single_def (x : M) : (single x : ℕ → M) = fun | 0 => x | _ + 1 => 0 := rfl

/-- Entry `0` of `single x` is `x`. -/
@[simp, grind =] lemma single_zero (x : M) : single x 0 = x := rfl

/-- Every successor entry `i + 1` of `single x` is `0`. -/
@[simp, grind =] lemma single_succ (x : M) (i : ℕ) : single x (i + 1) = 0 := rfl

/-- Embedding `0 : M` via `single` gives the zero good sequence. -/
@[simp]
lemma single_zero_eq : single (0 : M) = 0 :=
  ext fun | 0 => rfl | _ + 1 => rfl

/-- The single-element embedding `single : M → GoodSeq M` is injective. -/
lemma single_injective : Function.Injective (single : M → GoodSeq M) :=
  fun x y h ↦ by simpa using DFunLike.congr_fun h 0

/-- `single` is an order embedding: `single x ≤ single y ↔ x ≤ y`. -/
@[simp]
lemma single_le_single {x y : M} : single x ≤ single y ↔ x ≤ y :=
  ⟨fun h ↦ h 0, fun h i ↦ by cases i with | zero => exact h | succ _ => exact le_rfl⟩

/-- A good sequence satisfies `a ≤ single 1` if and only if `a = single (a 0)`. -/
lemma le_single_one_iff {a : GoodSeq M} : a ≤ single 1 ↔ a = single (a 0) := by
  refine ⟨fun h ↦ ext fun i ↦ ?_, fun h ↦ h ▸ single_le_single.mpr (le_one (a 0))⟩
  cases i with
  | zero => rfl
  | succ k => exact le_antisymm (h (k + 1)) (zero_le _)

/-- Tail shift `i ↦ a (i + 1)` of a good sequence `a`. -/
def tail (a : GoodSeq M) : GoodSeq M :=
  ⟨fun i ↦ a (i + 1),
   ⟨fun i ↦ a.isGoodPair_succ (i + 1),
    let ⟨N, hN⟩ := a.exists_eq_zero_ge
    ⟨N, fun i hi ↦ hN (i + 1) (by omega)⟩⟩⟩

/-- Evaluation of `tail a` at index `i`. -/
@[simp, grind =] lemma tail_apply (a : GoodSeq M) (i : ℕ) : tail a i = a (i + 1) := rfl

/-- Definitional formula for the underlying function of `tail a`. -/
lemma tail_def (a : GoodSeq M) : (tail a : ℕ → M) = fun i ↦ a (i + 1) := rfl

end GoodSeq

end PseudoMVAlgebra

end GoodSeqCarrier

section GoodSeqAddition

namespace PseudoMVAlgebra

namespace GoodSeq

variable {M : Type*} [PseudoMVAlgebra M]

/-- Iterated carry stream along a sequence `f : ℕ → M` starting from initial carry `x : M`. -/
def carrySeq (x : M) (f : ℕ → M) : ℕ → M
  | 0 => x
  | i + 1 => pCarry (carrySeq x f i) (f i)

/-- Base value of the carry stream `carrySeq x f` at index `0`. -/
@[simp, grind =] lemma carrySeq_zero (x : M) (f : ℕ → M) : carrySeq x f 0 = x := rfl

/-- Recurrence step for the carry stream `carrySeq x f` at `i + 1`. -/
@[simp, grind =] lemma carrySeq_succ (x : M) (f : ℕ → M) (i : ℕ) :
    carrySeq x f (i + 1) = pCarry (carrySeq x f i) (f i) := rfl

/-- Definitional unfolding of `carrySeq x f i`. -/
lemma carrySeq_def (x : M) (f : ℕ → M) (i : ℕ) :
    carrySeq x f i = match i with | 0 => x | k + 1 => pCarry (carrySeq x f k) (f k) := by
  cases i <;> rfl

/-- Raw sequence produced by inserting `x : M` on the left of `f : ℕ → M` with carry propagation. -/
def consSeq (x : M) (f : ℕ → M) (i : ℕ) : M :=
  carrySeq x f i + f i

/-- Evaluation of `consSeq x f` at index `i`. -/
@[simp, grind =] lemma consSeq_apply (x : M) (f : ℕ → M) (i : ℕ) :
    consSeq x f i = carrySeq x f i + f i := rfl

/-- Definitional unfolding of `consSeq x f` as a function `ℕ → M`. -/
lemma consSeq_def (x : M) (f : ℕ → M) : consSeq x f = fun i ↦ carrySeq x f i + f i := rfl

/-- Zero initial carry produces the identically zero carry stream. -/
@[simp]
lemma carrySeq_zero_left (f : ℕ → M) : ∀ i : ℕ, carrySeq 0 f i = 0
  | 0 => rfl
  | i + 1 => by rw [carrySeq_succ, carrySeq_zero_left f i, pCarry_zero_left]

/-- Inserting `0` on the left leaves any raw sequence `f : ℕ → M` unchanged. -/
@[simp]
lemma consSeq_zero_left (f : ℕ → M) : consSeq 0 f = f :=
  funext fun i ↦ by rw [consSeq_apply, carrySeq_zero_left, zero_add]

/-- Pointwise monotonicity of `carrySeq` in both the initial carry and the underlying sequence. -/
lemma carrySeq_mono {x₁ x₂ : M} {f₁ f₂ : ℕ → M} (hx : x₁ ≤ x₂) (hf : ∀ i, f₁ i ≤ f₂ i) :
    ∀ i : ℕ, carrySeq x₁ f₁ i ≤ carrySeq x₂ f₂ i
  | 0 => hx
  | i + 1 => pCarry_mono (carrySeq_mono hx hf i) (hf i)

private lemma carrySeq_pCarry_invariant (x y : M) (f : ℕ → M) :
    ∀ i : ℕ,
      carrySeq (x + y) (consSeq (pCarry x y) f) i =
        carrySeq x (consSeq y f) i + carrySeq y f i ∧
      carrySeq (pCarry x y) f i =
        pCarry (carrySeq x (consSeq y f) i) (carrySeq y f i)
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => by
    obtain ⟨ih1, ih2⟩ := carrySeq_pCarry_invariant x y f i
    set rx := carrySeq x (consSeq y f) i
    set ry := carrySeq y f i
    refine ⟨?_, ?_⟩
    · rw [carrySeq_succ, consSeq_apply, ih1, ih2, carrySeq_succ, consSeq_apply, carrySeq_succ]
      exact pCarry_braid_snd rx ry (f i)
    · rw [carrySeq_succ, ih2, carrySeq_succ, consSeq_apply, carrySeq_succ]
      exact pCarry_braid_thd rx ry (f i)

/-- Carry-fusion law for left insertion on sequences:
`consSeq (x + y) (consSeq (pCarry x y) f) = consSeq x (consSeq y f)`. -/
theorem consSeq_pCarry (x y : M) (f : ℕ → M) :
    consSeq (x + y) (consSeq (pCarry x y) f) = consSeq x (consSeq y f) := by
  ext i
  obtain ⟨ih1, ih2⟩ := carrySeq_pCarry_invariant x y f i
  rw [consSeq_apply, consSeq_apply, consSeq_apply, consSeq_apply, ih1, ih2]
  exact pCarry_braid_fst (carrySeq x (consSeq y f) i) (carrySeq y f i) (f i)

/-- If `f` vanishes from index `n` onward, `carrySeq x f` vanishes from index `n + 1` onward. -/
lemma carrySeq_eq_zero_of_eq_zero_ge (x : M) {f : ℕ → M} {n : ℕ}
    (hf : ∀ i : ℕ, n ≤ i → f i = 0) {i : ℕ} (hi : n + 1 ≤ i) :
    carrySeq x f i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction k with
  | zero => rw [Nat.add_zero, carrySeq_succ, hf n le_rfl, pCarry_zero_right]
  | succ k ih => rw [← Nat.add_assoc, carrySeq_succ, ih, pCarry_zero_left]

/-- If `f` vanishes from index `n` onward, `consSeq x f` vanishes from index `n + 1` onward. -/
lemma consSeq_eq_zero_of_eq_zero_ge (x : M) {f : ℕ → M} {n : ℕ}
    (hf : ∀ i : ℕ, n ≤ i → f i = 0) {i : ℕ} (hi : n + 1 ≤ i) :
    consSeq x f i = 0 := by
  rw [consSeq_apply, carrySeq_eq_zero_of_eq_zero_ge x hf hi, hf i (by omega), add_zero]

/-- Left insertion of `x : M` into a good sequence `a : GoodSeq M`. -/
def cons (x : M) (a : GoodSeq M) : GoodSeq M :=
  ⟨consSeq x a,
   ⟨fun i ↦ (a.isGoodPair_succ i).add_pCarry_add (carrySeq x a i),
    let ⟨N, hN⟩ := a.exists_eq_zero_ge
    ⟨N + 1, fun _ hi ↦ consSeq_eq_zero_of_eq_zero_ge x hN hi⟩⟩⟩

/-- Evaluation of `cons x a` at index `i`. -/
@[simp, grind =] lemma cons_apply (x : M) (a : GoodSeq M) (i : ℕ) :
    cons x a i = carrySeq x a i + a i := rfl

/-- Definitional formula for the underlying function of `cons x a`. -/
lemma cons_def (x : M) (a : GoodSeq M) : (cons x a : ℕ → M) = consSeq x a := rfl

/-- If `a` vanishes from index `n` onward, `cons x a` vanishes from index `n + 1` onward. -/
lemma cons_apply_eq_zero_of_eq_zero_ge (x : M) {a : GoodSeq M} {n : ℕ}
    (ha : ∀ i : ℕ, n ≤ i → a i = 0) {i : ℕ} (hi : n + 1 ≤ i) :
    cons x a i = 0 :=
  consSeq_eq_zero_of_eq_zero_ge x ha hi

/-- Inserting `0` on the left of a good sequence leaves it unchanged. -/
@[simp]
lemma cons_zero_left (a : GoodSeq M) : cons 0 a = a :=
  ext fun i ↦ congr_fun (consSeq_zero_left a) i

/-- Inserting `x` on the left of the zero good sequence yields `single x`. -/
@[simp]
lemma cons_zero_right (x : M) : cons x 0 = single x := by
  ext i
  cases i with
  | zero => exact add_zero x
  | succ k => simp

/-- Carry-fusion law on good sequences: inserting `pCarry x y` followed by `x + y` agrees with
inserting `y` followed by `x`. -/
theorem cons_pCarry (x y : M) (a : GoodSeq M) :
    cons (x + y) (cons (pCarry x y) a) = cons x (cons y a) :=
  ext fun i ↦ congr_fun (consSeq_pCarry x y a) i

/-- Monotonicity of `cons` in both arguments. -/
lemma cons_mono {x₁ x₂ : M} {a₁ a₂ : GoodSeq M} (hx : x₁ ≤ x₂) (ha : a₁ ≤ a₂) :
    cons x₁ a₁ ≤ cons x₂ a₂ :=
  fun i ↦ add_mono (carrySeq_mono hx ha i) (ha i)

/-- Every good sequence equals `cons (a 0) (tail a)`. -/
theorem cons_apply_zero_tail (a : GoodSeq M) : cons (a 0) (tail a) = a := by
  have hc : ∀ i : ℕ, carrySeq (a 0) (tail a) i = a i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [carrySeq_succ, ih, tail_apply]
      exact (isGoodPair_iff_pCarry_eq_right _ _).mp (a.isGoodPair_succ i)
  ext i
  rw [cons_apply, hc i, tail_apply]
  exact (isGoodPair_iff_add_eq_left _ _).mp (a.isGoodPair_succ i)

/-- Left subtraction of a single element `x : M` from a good sequence `a`. -/
def subLeftElem (x : M) (a : GoodSeq M) : GoodSeq M :=
  cons (pMul (pNegR x) (a 0)) (tail a)

/-- Evaluation of `subLeftElem x a` at index `i`. -/
@[simp, grind =] lemma subLeftElem_apply (x : M) (a : GoodSeq M) (i : ℕ) :
    subLeftElem x a i = cons (pMul (pNegR x) (a 0)) (tail a) i := rfl

/-- Definitional unfolding of `subLeftElem x a`. -/
lemma subLeftElem_def (x : M) (a : GoodSeq M) :
    subLeftElem x a = cons (pMul (pNegR x) (a 0)) (tail a) := rfl

/-- Monotonicity of `subLeftElem x` in its good-sequence argument. -/
lemma subLeftElem_mono {x : M} {a₁ a₂ : GoodSeq M} (ha : a₁ ≤ a₂) :
    subLeftElem x a₁ ≤ subLeftElem x a₂ :=
  cons_mono (pMul_mono le_rfl (ha 0)) fun i ↦ ha (i + 1)

/-- Single-element left subtraction is a left inverse to `cons x`. -/
@[simp]
lemma subLeftElem_cons (x : M) (a : GoodSeq M) :
    subLeftElem x (cons x a) = a := by
  have hcarry_shift : ∀ i : ℕ, carrySeq x a (i + 1) = carrySeq (pCarry x (a 0)) (tail a) i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [carrySeq_succ, ih, carrySeq_succ, tail_apply]
  have htail : tail (cons x a) = cons (pCarry x (a 0)) (tail a) :=
    ext fun i ↦ by rw [tail_apply, cons_apply, hcarry_shift i, ← tail_apply, cons_apply]
  set u := pMul (pNegR x) (x + a 0)
  set v := pCarry x (a 0)
  have hu_eq : u = pNegR x ⊓ a 0 := by
    simpa [pNegL_pNegR_eq] using (inf_eq_pMul_pNegL_add (pNegR x) (a 0)).symm
  have huv_add : u + v = a 0 := by
    rw [hu_eq]
    exact inf_add_pMul_pNegR (pNegR x) (a 0)
  have huv_carry : pCarry u v = 0 := by
    rw [pCarry_eq_zero_iff, isPartialAddDefined_iff_le_pNegL, pNegL_pCarry, hu_eq]
    exact inf_le_left.trans (le_add_left _ _)
  rw [subLeftElem_def, cons_apply x a 0, carrySeq_zero, htail, ← cons_pCarry u v (tail a),
    huv_add, huv_carry, cons_zero_left]
  exact cons_apply_zero_tail a

/-- Whenever `x ≤ a 0`, reinserting `x` after `subLeftElem x a` recovers `a`. -/
lemma cons_subLeftElem {x : M} {a : GoodSeq M} (hx : x ≤ a 0) :
    cons x (subLeftElem x a) = a := by
  set w := pMul (pNegR x) (a 0)
  have hxw_add : x + w = a 0 := add_pMul_pNegR_of_le hx
  have hxw_carry : pCarry x w = 0 := by
    rw [pCarry_eq_zero_iff, isPartialAddDefined_iff_le_pNegR]
    exact pMul_le_left (pNegR x) (a 0)
  rw [subLeftElem_def, ← cons_pCarry x w (tail a), hxw_add, hxw_carry, cons_zero_left]
  exact cons_apply_zero_tail a

/-- Order reflection for left insertion: `cons x a ≤ cons x b ↔ a ≤ b`. -/
@[simp]
lemma cons_le_cons_iff (x : M) {a b : GoodSeq M} :
    cons x a ≤ cons x b ↔ a ≤ b :=
  ⟨fun h ↦ by simpa only [subLeftElem_cons] using subLeftElem_mono (x := x) h,
   cons_mono le_rfl⟩

end GoodSeq

end PseudoMVAlgebra

end GoodSeqAddition

section GoodSeqMonoid

namespace PseudoMVAlgebra

namespace GoodSeq

variable {M : Type*} [PseudoMVAlgebra M]

/-- Iterated tail shift `i ↦ a (i + k)` of a good sequence. -/
def shift : ℕ → GoodSeq M → GoodSeq M
  | 0, a => a
  | k + 1, a => shift k (tail a)

/-- Shifting a good sequence by `0` leaves it unchanged. -/
@[simp, grind =] lemma shift_zero (a : GoodSeq M) : shift 0 a = a := rfl

/-- Recurrence step for `shift` at `k + 1`. -/
@[simp, grind =] lemma shift_succ (k : ℕ) (a : GoodSeq M) :
    shift (k + 1) a = shift k (tail a) := rfl

/-- Definitional unfolding of `shift k a`. -/
lemma shift_def (k : ℕ) (a : GoodSeq M) :
    shift k a = match k with | 0 => a | m + 1 => shift m (tail a) := by
  cases k <;> rfl

/-- Entry `i` of `shift k a` equals `a (i + k)`. -/
@[simp]
lemma shift_apply : ∀ (k : ℕ) (a : GoodSeq M) (i : ℕ), shift k a i = a (i + k)
  | 0, a, i => by rw [shift_zero, Nat.add_zero]
  | k + 1, a, i => by
    rw [shift_succ, shift_apply k (tail a) i, tail_apply]
    exact congr_arg a (by omega)

/-- Commutation of `tail` and `shift`: `tail (shift k a) = shift (k + 1) a`. -/
lemma shift_tail_comm : ∀ (k : ℕ) (a : GoodSeq M), tail (shift k a) = shift (k + 1) a
  | 0, a => rfl
  | k + 1, a => by rw [shift_succ, shift_tail_comm k (tail a), ← shift_succ]

/-- Decomposition of `shift k a` as `cons (a k) (shift (k + 1) a)`. -/
lemma shift_eq_cons (k : ℕ) (a : GoodSeq M) :
    shift k a = cons (a k) (shift (k + 1) a) := by
  have h := (cons_apply_zero_tail (shift k a)).symm
  rwa [shift_apply k a 0, Nat.zero_add, shift_tail_comm] at h

/-- If `a` vanishes from index `n` onward, `shift n a = 0`. -/
lemma shift_eq_zero_of_eq_zero_ge {n : ℕ} {a : GoodSeq M} (ha : ∀ i : ℕ, n ≤ i → a i = 0) :
    shift n a = 0 :=
  ext fun i ↦ by
    rw [shift_apply, zero_apply]
    exact ha (i + n) (by omega)

/-- Fold `cons` over a finite prefix list `l : List M` onto `b : GoodSeq M`. -/
def consList (l : List M) (b : GoodSeq M) : GoodSeq M :=
  l.foldr cons b

/-- Folding `cons` over the empty list leaves `b` unchanged. -/
@[simp, grind =] lemma consList_nil (b : GoodSeq M) : consList [] b = b := rfl

/-- Step law for `consList` on a nonempty list `x :: l`. -/
@[simp, grind =] lemma consList_cons (x : M) (l : List M) (b : GoodSeq M) :
    consList (x :: l) b = cons x (consList l b) := rfl

/-- Definitional unfolding of `consList l b` as `l.foldr cons b`. -/
lemma consList_def (l : List M) (b : GoodSeq M) : consList l b = l.foldr cons b := rfl

/-- Compatibility of `consList` with list concatenation. -/
lemma consList_append (l₁ l₂ : List M) (b : GoodSeq M) :
    consList (l₁ ++ l₂) b = consList l₁ (consList l₂ b) :=
  List.foldr_append

/-- Extending the prefix range beyond a support bound `m` of `a` does not change `consList`. -/
lemma consList_range_eq_of_eq_zero_ge (a b : GoodSeq M) {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ i : ℕ, m ≤ i → a i = 0) :
    consList ((List.range n).map a) b = consList ((List.range m).map a) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, List.range_succ, List.map_append, List.map_singleton, consList_append,
      consList_cons, consList_nil, hm (m + k) (by omega), cons_zero_left]
    exact ih

/-- Prefix-suffix reconstruction of a good sequence via `consList` and `shift`. -/
lemma consList_range_shift : ∀ (n : ℕ) (a : GoodSeq M),
    consList ((List.range n).map a) (shift n a) = a
  | 0, a => rfl
  | n + 1, a => by
    rw [List.range_succ, List.map_append, List.map_singleton, consList_append, consList_cons,
      consList_nil, ← shift_eq_cons n a, consList_range_shift n a]

/-- Monoid addition on `GoodSeq M`, inserting the finite support of `a` onto `b`. -/
noncomputable def add (a b : GoodSeq M) : GoodSeq M :=
  consList ((List.range (Classical.choose a.exists_eq_zero_ge)).map a) b

/-- Definitional unfolding of `add a b`. -/
lemma add_def (a b : GoodSeq M) :
    add a b = consList ((List.range (Classical.choose a.exists_eq_zero_ge)).map a) b := rfl

/-- Characterization of `add a b` independent of the chosen support bound `n`. -/
theorem add_eq_consList_of_eq_zero_ge {a : GoodSeq M} (b : GoodSeq M) {n : ℕ}
    (hn : ∀ i : ℕ, n ≤ i → a i = 0) :
    add a b = consList ((List.range n).map a) b := by
  let N := Classical.choose a.exists_eq_zero_ge
  have hN : ∀ i : ℕ, N ≤ i → a i = 0 := Classical.choose_spec a.exists_eq_zero_ge
  rcases le_total N n with hle | hle
  · exact (consList_range_eq_of_eq_zero_ge a b hle hN).symm
  · exact consList_range_eq_of_eq_zero_ge a b hle hn

private lemma consList_range_cons :
    ∀ (n : ℕ) (x : M) (a b : GoodSeq M),
      consList ((List.range n).map (cons x a)) (cons (carrySeq x a n) b) =
        cons x (consList ((List.range n).map a) b)
  | 0, _, _, _ => rfl
  | n + 1, x, a, b => by
    rw [List.range_succ, List.map_append, List.map_singleton, consList_append, consList_cons,
      consList_nil, List.map_append, List.map_singleton, consList_append, consList_cons,
      consList_nil]
    have hstep : cons (cons x a n) (cons (carrySeq x a (n + 1)) b) =
        cons (carrySeq x a n) (cons (a n) b) := by
      rw [cons_apply, carrySeq_succ, cons_pCarry]
    rw [hstep, consList_range_cons n x a (cons (a n) b)]

/-- Left insertion commutes with raw good-sequence addition:
`add (cons x a) b = cons x (add a b)`. -/
@[simp]
lemma cons_add (x : M) (a b : GoodSeq M) : add (cons x a) b = cons x (add a b) := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  have hxn : ∀ i : ℕ, n + 1 ≤ i → cons x a i = 0 :=
    fun _ hi ↦ cons_apply_eq_zero_of_eq_zero_ge x hn hi
  have hc_end : carrySeq x a (n + 1) = 0 := carrySeq_eq_zero_of_eq_zero_ge x hn le_rfl
  rw [add_eq_consList_of_eq_zero_ge b hxn, add_eq_consList_of_eq_zero_ge b hn]
  have h := consList_range_cons (n + 1) x a b
  rwa [hc_end, cons_zero_left, consList_range_eq_of_eq_zero_ge a b (Nat.le_succ n) hn] at h

/-- Left zero law for raw good-sequence addition: `add 0 b = b`. -/
@[simp]
lemma zero_add_goodSeq (b : GoodSeq M) : add 0 b = b :=
  add_eq_consList_of_eq_zero_ge b (n := 0) fun _ _ ↦ rfl

/-- Right zero law for raw good-sequence addition: `add a 0 = a`. -/
@[simp]
lemma add_zero_goodSeq (a : GoodSeq M) : add a 0 = a := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  rw [add_eq_consList_of_eq_zero_ge 0 hn, ← shift_eq_zero_of_eq_zero_ge hn]
  exact consList_range_shift n a

private lemma add_consList_assoc :
    ∀ (l : List M) (b c : GoodSeq M),
      add (consList l b) c = consList l (add b c)
  | [], _, _ => rfl
  | x :: l, b, c => by
    rw [consList_cons, cons_add, add_consList_assoc l b c, consList_cons]

/-- Addition instance on `GoodSeq M`. -/
noncomputable instance instAdd : Add (GoodSeq M) := ⟨add⟩

/-- Definitional identification of `+` on `GoodSeq M` with `add`. -/
lemma add_eq (a b : GoodSeq M) : a + b = add a b := rfl

/-- Associativity of raw good-sequence addition. -/
lemma add_assoc_goodSeq (a b c : GoodSeq M) : add (add a b) c = add a (add b c) := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  have ha : a = consList ((List.range n).map a) 0 := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hn, add_zero_goodSeq]
  calc add (add a b) c
      = add (add (consList ((List.range n).map a) 0) b) c := by rw [← ha]
    _ = consList ((List.range n).map a) (add b c) := by
        rw [add_consList_assoc, zero_add_goodSeq, add_consList_assoc]
    _ = add (consList ((List.range n).map a) 0) (add b c) := by
        rw [add_consList_assoc, zero_add_goodSeq]
    _ = add a (add b c) := by rw [← ha]

/-- Additive monoid structure on `GoodSeq M`. -/
noncomputable instance instAddMonoid : AddMonoid (GoodSeq M) where
  add := (· + ·)
  zero := 0
  zero_add := zero_add_goodSeq
  add_zero := add_zero_goodSeq
  add_assoc := add_assoc_goodSeq
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Left insertion `cons x b` equals `single x + b` in the monoid `GoodSeq M`. -/
lemma cons_eq_single_add (x : M) (b : GoodSeq M) : cons x b = single x + b := by
  have h1 : single x = cons x 0 := (cons_zero_right x).symm
  rw [add_eq, h1, cons_add, zero_add_goodSeq]

/-- Sum of two single-element good sequences:
`single x + single y = cons (x + y) (single (pCarry x y))`. -/
lemma single_add_single (x y : M) :
    single x + single y = cons (x + y) (single (pCarry x y)) := by
  rw [← cons_eq_single_add, ← cons_zero_right y, ← cons_pCarry, cons_zero_right]

/-- When `IsPartialAddDefined x y`, `single` preserves addition:
`single x + single y = single (x + y)`. -/
lemma single_add_single_of_isPartialAddDefined {x y : M} (h : IsPartialAddDefined x y) :
    single x + single y = single (x + y) := by
  rw [single_add_single, (pCarry_eq_zero_iff x y).mpr h, single_zero_eq, cons_zero_right]

end GoodSeq

end PseudoMVAlgebra

end GoodSeqMonoid

section GoodSeqLeftSubtraction

namespace PseudoMVAlgebra

namespace GoodSeq

variable {M : Type*} [PseudoMVAlgebra M]

/-- Left order reflection on `GoodSeq M`: `a + b ≤ a + c` holds if and only if `b ≤ c`. -/
@[simp]
theorem add_le_add_iff_left (a : GoodSeq M) {b c : GoodSeq M} :
    a + b ≤ a + c ↔ b ≤ c := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  rw [add_eq, add_eq, add_eq_consList_of_eq_zero_ge b hn, add_eq_consList_of_eq_zero_ge c hn]
  induction (List.range n).map a with
  | nil => exact Iff.rfl
  | cons x l ih => rw [consList_cons, consList_cons, cons_le_cons_iff, ih]

/-- Left cancellation on `GoodSeq M`. -/
noncomputable instance instIsLeftCancelAdd : IsLeftCancelAdd (GoodSeq M) where
  add_left_cancel a _ _ h :=
    le_antisymm ((add_le_add_iff_left a).mp h.le) ((add_le_add_iff_left a).mp h.ge)

/-- Every good sequence `a` is bounded above by `a + b`. -/
lemma le_add_right_goodSeq (a b : GoodSeq M) : a ≤ a + b := by
  simpa using (add_le_add_iff_left a (b := 0) (c := b)).mpr b.nonneg

/-- Every good sequence `b` is bounded above by `a + b`. -/
lemma le_add_left_goodSeq (a b : GoodSeq M) : b ≤ a + b := by
  obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
  rw [add_eq, add_eq_consList_of_eq_zero_ge b hn]
  induction (List.range n).map a with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [consList_cons]
    have hstep : consList l b ≤ cons x (consList l b) := by
      simpa using cons_mono (zero_le x) (le_refl (consList l b))
    exact ih.trans hstep

private lemma foldl_subLeftElem_consList :
    ∀ (l : List M) (b : GoodSeq M),
      l.foldl (fun acc x ↦ subLeftElem x acc) (consList l b) = b
  | [], _ => rfl
  | x :: l, b => by
    rw [List.foldl_cons, consList_cons, subLeftElem_cons]
    exact foldl_subLeftElem_consList l b

private lemma consList_foldl_subLeftElem :
    ∀ (l : List M) {b : GoodSeq M},
      consList l 0 ≤ b → consList l (l.foldl (fun acc x ↦ subLeftElem x acc) b) = b
  | [], _, _ => rfl
  | x :: l, b, hle => by
    rw [consList_cons] at hle
    rw [consList_cons, List.foldl_cons]
    have hx : x ≤ b 0 := (le_add_right x _).trans (hle 0)
    have hsub : consList l 0 ≤ subLeftElem x b := by
      rw [← cons_le_cons_iff x, cons_subLeftElem hx]
      exact hle
    rw [consList_foldl_subLeftElem l hsub, cons_subLeftElem hx]

/-- Left subtraction `subL b a` on `GoodSeq M`, satisfying `a + subL b a = b` whenever `a ≤ b`. -/
noncomputable def subL (b a : GoodSeq M) : GoodSeq M :=
  ((List.range (Classical.choose a.exists_eq_zero_ge)).map a).foldl
    (fun acc x ↦ subLeftElem x acc) b

/-- Definitional unfolding of `subL b a`. -/
lemma subL_def (b a : GoodSeq M) :
    subL b a = ((List.range (Classical.choose a.exists_eq_zero_ge)).map a).foldl
      (fun acc x ↦ subLeftElem x acc) b := rfl

/-- Left subtraction cancels left addition: `subL (a + b) a = b`. -/
@[simp]
lemma subL_add_self (a b : GoodSeq M) : subL (a + b) a = b := by
  let N := Classical.choose a.exists_eq_zero_ge
  have hN : ∀ i : ℕ, N ≤ i → a i = 0 := Classical.choose_spec a.exists_eq_zero_ge
  rw [subL_def, add_eq, add_eq_consList_of_eq_zero_ge b hN]
  exact foldl_subLeftElem_consList _ b

/-- Whenever `a ≤ b` in `GoodSeq M`, left subtraction satisfies `a + subL b a = b`. -/
theorem add_subL_of_le {a b : GoodSeq M} (h : a ≤ b) : a + subL b a = b := by
  let N := Classical.choose a.exists_eq_zero_ge
  have hN : ∀ i : ℕ, N ≤ i → a i = 0 := Classical.choose_spec a.exists_eq_zero_ge
  have ha0 : consList ((List.range N).map a) 0 = a := by
    rw [← add_eq_consList_of_eq_zero_ge 0 hN, add_zero_goodSeq]
  rw [subL_def, add_eq, add_eq_consList_of_eq_zero_ge _ hN]
  exact consList_foldl_subLeftElem _ (ha0.symm ▸ h)

/-- Order characterization via right summands: `a ≤ b ↔ ∃ c, a + c = b`. -/
lemma le_iff_exists_add_right (a b : GoodSeq M) : a ≤ b ↔ ∃ c : GoodSeq M, a + c = b :=
  ⟨fun h ↦ ⟨subL b a, add_subL_of_le h⟩, fun ⟨c, hc⟩ ↦ hc ▸ le_add_right_goodSeq a c⟩

end GoodSeq

end PseudoMVAlgebra

end GoodSeqLeftSubtraction
