module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.PrescribedDistance

/-!
# $b$-Symbol Read Channels, $b$-Symbol Weight and Distance, Balls, and Extremal Code Sizes

This module develops the foundational metric and combinatorial theory of $b$-symbol read channels
on finite word spaces `Fin n → α`, building on `TauCeti.cyclicShiftPerm` and Mathlib's Hamming
metric (`hammingNorm`, `hammingDist`):

1. **The $b$-symbol read map**: `TauCeti.bSymbolRead b n` maps each word `y : Fin n → α` to the
   sequence of cyclic contiguous $b$-tuples `fun i j ↦ y (((cyclicShiftPerm n) ^ j.1) i)`,
   packaged also as `TauCeti.bSymbolReadAddHom` and `TauCeti.bSymbolReadLinearMap`, injective for
   `1 ≤ b`, and reducing at `b = 1` to the coordinate evaluation word (`bSymbolRead_one`).
2. **$b$-symbol weight and distance**: `TauCeti.bSymbolWeight` and `TauCeti.bSymbolDist` measure
   the Hamming weight and distance of $b$-symbol reads, satisfying metric axioms, translation
   invariance (`bSymbolDist_add_right`, `bSymbolDist_sub_right`), `b = 1` specializations
   (`bSymbolWeight_one`, `bSymbolDist_one`), and the Hamming-to-$b$-symbol weight inequalities
   (`bSymbolWeight_le_mul_hammingNorm`, `hammingNorm_add_sub_one_le_bSymbolWeight`).
3. **$b$-symbol spheres, balls, volumes, and center independence**: `TauCeti.bSymbolSphere` and
   `TauCeti.bSymbolBall`, disjoint sphere decomposition, translation invariance for `[AddGroup α]`,
   universal alphabet-size volumes `TauCeti.bSymbolSphereVolume` and `TauCeti.bSymbolBallVolume`
   together with exact cardinality theorems for arbitrary finite alphabets `α` of size `q`, and
   volume sum identities.
4. **Minimum $b$-symbol distance and extremal code sizes**: `TauCeti.bSymbolMinDist` (bridged to
   `Set.hammingMinDist` both at `b = 1` and via `bSymbolRead b n '' C`), extremal unconstrained
   code size `TauCeti.maxBSymbolCodeCard` (with `b = 1` bridge to `maxPrescribedDistCodeCard`),
   extremal constant-$b$-symbol-weight code size `TauCeti.maxBSymbolConstWeightCodeCard`,
   attainment, universal alphabet transport, and concrete `[Nontrivial]` witnesses on
   `Fin 4 → ZMod 2` and `bSymbolBallVolume 3 2 11 4 = 23`.

## Main declarations

* `TauCeti.bSymbolRead`, `TauCeti.bSymbolRead_def`, `TauCeti.bSymbolRead_apply`,
  `TauCeti.bSymbolRead_zero`, `TauCeti.bSymbolRead_add`, `TauCeti.bSymbolRead_sub`,
  `TauCeti.bSymbolRead_neg`, `TauCeti.bSymbolRead_smul`, `TauCeti.bSymbolReadAddHom`,
  `TauCeti.bSymbolReadLinearMap`, `TauCeti.bSymbolRead_injective`, `TauCeti.bSymbolRead_one`.
* `TauCeti.bSymbolWeight`, `TauCeti.bSymbolDist`, `TauCeti.bSymbolWeight_def`,
  `TauCeti.bSymbolDist_def`, `TauCeti.bSymbolWeight_zero`, `TauCeti.bSymbolWeight_eq_zero_iff`,
  `TauCeti.bSymbolWeight_pos_iff`, `TauCeti.bSymbolWeight_le`, `TauCeti.bSymbolWeight_neg`,
  `TauCeti.bSymbolWeight_add_le`, `TauCeti.bSymbolWeight_smul_le`, `TauCeti.bSymbolDist_self`,
  `TauCeti.bSymbolDist_comm`, `TauCeti.bSymbolDist_eq_zero_iff`, `TauCeti.bSymbolDist_pos_iff`,
  `TauCeti.bSymbolDist_triangle`, `TauCeti.bSymbolDist_le`, `TauCeti.bSymbolDist_zero_left`,
  `TauCeti.bSymbolDist_zero_right`, `TauCeti.bSymbolDist_eq_bSymbolWeight_sub`,
  `TauCeti.bSymbolDist_add_right`, `TauCeti.bSymbolDist_sub_right`, `TauCeti.bSymbolWeight_one`,
  `TauCeti.bSymbolDist_one`, `TauCeti.bSymbolWeight_le_mul_hammingNorm`,
  `TauCeti.hammingNorm_add_sub_one_le_bSymbolWeight`.
* `TauCeti.bSymbolSphere`, `TauCeti.bSymbolBall`, `TauCeti.bSymbolSphere_def`,
  `TauCeti.bSymbolBall_def`, `TauCeti.mem_bSymbolSphere`, `TauCeti.mem_bSymbolBall`,
  `TauCeti.bSymbolSphere_zero`, `TauCeti.bSymbolBall_zero`, `TauCeti.self_mem_bSymbolBall`,
  `TauCeti.bSymbolBall_eq_biUnion_bSymbolSphere`, `TauCeti.pairwiseDisjoint_bSymbolSphere`,
  `TauCeti.card_bSymbolSphere_zero`, `TauCeti.card_bSymbolBall_zero`,
  `TauCeti.bSymbolSphereVolume`, `TauCeti.bSymbolBallVolume`, `TauCeti.card_bSymbolSphere`,
  `TauCeti.card_bSymbolBall`, `TauCeti.bSymbolBallVolume_zero_right`,
  `TauCeti.bSymbolBallVolume_pos`, `TauCeti.bSymbolBallVolume_succ`,
  `TauCeti.sum_bSymbolSphereVolume_eq_pow`.
* `TauCeti.bSymbolMinDist`, `TauCeti.bSymbolMinDist_def`,
  `TauCeti.bSymbolMinDist_eq_zero_of_subsingleton`, `TauCeti.bSymbolMinDist_le`,
  `TauCeti.le_bSymbolMinDist_iff`, `TauCeti.bSymbolMinDist_le_card`,
  `TauCeti.bSymbolMinDist_one_eq_hammingMinDist`,
  `TauCeti.bSymbolMinDist_eq_hammingMinDist_image`, `TauCeti.bSymbolMinDist_pair`,
  `TauCeti.maxBSymbolCodeCard`,
  `TauCeti.maxBSymbolConstWeightCodeCard`, `TauCeti.exists_bSymbolCode_card_eq_maxBSymbolCodeCard`,
  `TauCeti.exists_bSymbolConstWeightCode_card_eq`, `TauCeti.card_le_maxBSymbolCodeCard`,
  `TauCeti.card_le_maxBSymbolConstWeightCodeCard`,
  `TauCeti.maxBSymbolCodeCard_one_eq_maxPrescribedDistCodeCard`,
  `TauCeti.maxBSymbolCodeCard_mono_dist`, `TauCeti.maxBSymbolCodeCard_pos`,
  `TauCeti.maxBSymbolConstWeightCodeCard_pos`.
* `TauCeti.bSymbolWeight_fin_four_zmod_two`,
  `TauCeti.bSymbolMinDist_fin_four_zmod_two`,
  `TauCeti.bSymbolWeight_lt_hammingNorm_add_sub_one_fin_four_zmod_two`,
  `TauCeti.bSymbolBallVolume_two_two_four_two`,
  `TauCeti.bSymbolBallVolume_three_two_eleven_four`.

## References

* Gyanendra K. Verma, Nupur Patanker, Abhay Kumar Singh, *Code size constraints in b-symbol read
  channels: A bound analysis*, arXiv:2504.10088 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

/-! ### The $b$-symbol read map -/

section BSymbolRead

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- The $b$-symbol read map sending a word `y : Fin n → α` to its cyclic contiguous $b$-tuples
`(y_i, y_{i+1}, ..., y_{i+b-1})` with indices reduced modulo `n`. -/
def bSymbolRead (b n : ℕ) {α : Type*} : (Fin n → α) → (Fin n → Fin b → α) :=
  fun y i j ↦ y (((cyclicShiftPerm n) ^ j.val) i)

/-- Definitional expansion of `TauCeti.bSymbolRead`. -/
theorem bSymbolRead_def (b n : ℕ) {α : Type*} (y : Fin n → α) :
    bSymbolRead b n y = fun i j ↦ y (((cyclicShiftPerm n) ^ j.val) i) := rfl

/-- Coordinate evaluation of `TauCeti.bSymbolRead`. -/
@[simp, grind =]
theorem bSymbolRead_apply (b n : ℕ) {α : Type*} (y : Fin n → α) (i : Fin n) (j : Fin b) :
    bSymbolRead b n y i j = y (((cyclicShiftPerm n) ^ j.val) i) := rfl

/-- Modular index formula for `bSymbolRead` when `n ≠ 0`. -/
theorem bSymbolRead_apply_val (b : ℕ) {n : ℕ} [NeZero n] {α : Type*} (y : Fin n → α)
    (i : Fin n) (j : Fin b) :
    bSymbolRead b n y i j = y ⟨(i.val + j.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [bSymbolRead_apply]
  congr 1
  exact Fin.ext (cyclicShiftPerm_pow_apply_val j.val i)

/-- Reading the zero word gives the zero array of $b$-tuples. -/
@[simp]
theorem bSymbolRead_zero (b n : ℕ) {α : Type*} [Zero α] :
    bSymbolRead b n (0 : Fin n → α) = 0 := rfl

/-- The $b$-symbol read map preserves pointwise addition. -/
@[simp]
theorem bSymbolRead_add (b n : ℕ) {α : Type*} [Add α] (x y : Fin n → α) :
    bSymbolRead b n (x + y) = bSymbolRead b n x + bSymbolRead b n y := rfl

/-- The $b$-symbol read map preserves pointwise subtraction. -/
@[simp]
theorem bSymbolRead_sub (b n : ℕ) {α : Type*} [Sub α] (x y : Fin n → α) :
    bSymbolRead b n (x - y) = bSymbolRead b n x - bSymbolRead b n y := rfl

/-- The $b$-symbol read map preserves pointwise negation. -/
@[simp]
theorem bSymbolRead_neg (b n : ℕ) {α : Type*} [Neg α] (y : Fin n → α) :
    bSymbolRead b n (-y) = -bSymbolRead b n y := rfl

/-- The $b$-symbol read map preserves scalar multiplication. -/
@[simp]
theorem bSymbolRead_smul (b n : ℕ) {R α : Type*} [SMul R α] (c : R) (y : Fin n → α) :
    bSymbolRead b n (c • y) = c • bSymbolRead b n y := rfl

/-- The $b$-symbol read map commutes with postcomposition by an alphabet function. -/
theorem bSymbolRead_comp (b n : ℕ) {α β : Type*} (f : α → β) (y : Fin n → α) :
    bSymbolRead b n (f ∘ y) = fun i j ↦ f (bSymbolRead b n y i j) := rfl

/-- Bundled additive monoid homomorphism for `TauCeti.bSymbolRead`. -/
def bSymbolReadAddHom (b n : ℕ) (α : Type*) [AddZeroClass α] :
    (Fin n → α) →+ (Fin n → Fin b → α) where
  toFun := bSymbolRead b n
  map_zero' := bSymbolRead_zero b n
  map_add' := bSymbolRead_add b n

/-- Evaluation of `TauCeti.bSymbolReadAddHom`. -/
@[simp]
theorem bSymbolReadAddHom_apply (b n : ℕ) (α : Type*) [AddZeroClass α] (y : Fin n → α) :
    bSymbolReadAddHom b n α y = bSymbolRead b n y := rfl

/-- Bundled $R$-linear map for `TauCeti.bSymbolRead`. -/
def bSymbolReadLinearMap (b n : ℕ) (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    (Fin n → M) →ₗ[R] (Fin n → Fin b → M) where
  toFun := bSymbolRead b n
  map_add' := bSymbolRead_add b n
  map_smul' := bSymbolRead_smul b n

/-- Evaluation of `TauCeti.bSymbolReadLinearMap`. -/
@[simp]
theorem bSymbolReadLinearMap_apply (b n : ℕ) (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] (y : Fin n → M) :
    bSymbolReadLinearMap b n R M y = bSymbolRead b n y := rfl

/-- For `1 ≤ b`, the $b$-symbol read map is injective. -/
theorem bSymbolRead_injective {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (α : Type*) :
    Function.Injective (bSymbolRead b n (α := α)) := by
  intro x y hxy
  ext i
  have hi := congrFun (congrFun hxy i) ⟨0, hb⟩
  simpa only [bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply] using hi

/-- At `b = 1`, the $1$-symbol read map gives each coordinate `y i` as a constant `Fin 1` tuple. -/
@[simp]
theorem bSymbolRead_one (n : ℕ) {α : Type*} (y : Fin n → α) :
    bSymbolRead 1 n y = fun i _ ↦ y i := by
  ext i j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [bSymbolRead_apply]

/-- At `b = 1`, `bSymbolRead 1 n y` agrees at `(i, j)` with `y i`. -/
theorem bSymbolRead_one_apply (n : ℕ) {α : Type*} (y : Fin n → α) (i : Fin n) (j : Fin 1) :
    bSymbolRead 1 n y i j = y i := by
  simp

end BSymbolRead

/-! ### $b$-symbol weight and $b$-symbol distance -/

section BSymbolWeightAndDist

/-- The $b$-symbol weight of a word `y : Fin n → α`, defined as the Hamming weight of its
$b$-symbol read `bSymbolRead b n y`. -/
def bSymbolWeight (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (y : Fin n → α) : ℕ :=
  hammingNorm (bSymbolRead b n y)

/-- The $b$-symbol distance between two words `x, y : Fin n → α`, defined as the Hamming distance
between `bSymbolRead b n x` and `bSymbolRead b n y`. -/
def bSymbolDist (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  hammingDist (bSymbolRead b n x) (bSymbolRead b n y)

/-- Definitional expansion of `TauCeti.bSymbolWeight`. -/
theorem bSymbolWeight_def (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (y : Fin n → α) :
    bSymbolWeight b y = hammingNorm (bSymbolRead b n y) := rfl

/-- Definitional expansion of `TauCeti.bSymbolDist`. -/
theorem bSymbolDist_def (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    bSymbolDist b x y = hammingDist (bSymbolRead b n x) (bSymbolRead b n y) := rfl

/-- The zero word has $b$-symbol weight `0`. -/
@[simp]
theorem bSymbolWeight_zero (b n : ℕ) {α : Type*} [Zero α] [DecidableEq α] :
    bSymbolWeight b (0 : Fin n → α) = 0 := by
  simp [bSymbolWeight_def]

/-- For `1 ≤ b`, a word has $b$-symbol weight `0` if and only if it is the zero word. -/
@[simp]
theorem bSymbolWeight_eq_zero_iff {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [Zero α] [DecidableEq α]
    {y : Fin n → α} :
    bSymbolWeight b y = 0 ↔ y = 0 := by
  rw [bSymbolWeight_def, hammingNorm_eq_zero, ← bSymbolRead_zero b n]
  exact (bSymbolRead_injective hb n α).eq_iff

/-- For `1 ≤ b`, a word has positive $b$-symbol weight if and only if it is nonzero. -/
@[simp]
theorem bSymbolWeight_pos_iff {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [Zero α] [DecidableEq α]
    {y : Fin n → α} :
    0 < bSymbolWeight b y ↔ y ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bSymbolWeight_eq_zero_iff hb]

/-- The $b$-symbol weight of a length-`n` word is at most `n`. -/
theorem bSymbolWeight_le (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (y : Fin n → α) :
    bSymbolWeight b y ≤ n := by
  simpa only [bSymbolWeight_def, Fintype.card_fin] using
    (hammingNorm_le_card_fintype (x := bSymbolRead b n y))

/-- Negation preserves $b$-symbol weight. -/
@[simp]
theorem bSymbolWeight_neg (b : ℕ) {n : ℕ} {α : Type*} [SubtractionMonoid α] [DecidableEq α]
    (y : Fin n → α) :
    bSymbolWeight b (-y) = bSymbolWeight b y := by
  rw [bSymbolWeight_def, bSymbolWeight_def, bSymbolRead_neg, TauCeti.hammingNorm_neg]

/-- The $b$-symbol weight is subadditive. -/
theorem bSymbolWeight_add_le (b : ℕ) {n : ℕ} {α : Type*} [AddZeroClass α] [DecidableEq α]
    (x y : Fin n → α) :
    bSymbolWeight b (x + y) ≤ bSymbolWeight b x + bSymbolWeight b y := by
  rw [bSymbolWeight_def, bSymbolWeight_def, bSymbolWeight_def, bSymbolRead_add]
  exact TauCeti.hammingNorm_add_le _ _

/-- Scaling a word cannot increase its $b$-symbol weight. -/
theorem bSymbolWeight_smul_le (b : ℕ) {n : ℕ} {R α : Type*} [Zero R] [Zero α]
    [SMulWithZero R α] [DecidableEq α] (c : R) (y : Fin n → α) :
    bSymbolWeight b (c • y) ≤ bSymbolWeight b y := by
  rw [bSymbolWeight_def, bSymbolWeight_def, bSymbolRead_smul]
  exact hammingNorm_smul_le_hammingNorm

/-- Every word has $b$-symbol distance `0` to itself. -/
@[simp]
theorem bSymbolDist_self (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    bSymbolDist b x x = 0 :=
  hammingDist_self _

/-- Symmetry of $b$-symbol distance. -/
theorem bSymbolDist_comm (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    bSymbolDist b x y = bSymbolDist b y x :=
  hammingDist_comm _ _

/-- For `1 ≤ b`, two words have $b$-symbol distance `0` if and only if they are equal. -/
@[simp]
theorem bSymbolDist_eq_zero_iff {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [DecidableEq α]
    {x y : Fin n → α} :
    bSymbolDist b x y = 0 ↔ x = y := by
  rw [bSymbolDist_def, hammingDist_eq_zero]
  exact (bSymbolRead_injective hb n α).eq_iff

/-- For `1 ≤ b`, two words have positive $b$-symbol distance if and only if they are distinct. -/
@[simp]
theorem bSymbolDist_pos_iff {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [DecidableEq α]
    {x y : Fin n → α} :
    0 < bSymbolDist b x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bSymbolDist_eq_zero_iff hb]

/-- Triangle inequality for $b$-symbol distance. -/
theorem bSymbolDist_triangle (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (x y z : Fin n → α) :
    bSymbolDist b x z ≤ bSymbolDist b x y + bSymbolDist b y z :=
  hammingDist_triangle _ _ _

/-- The $b$-symbol distance between two length-`n` words is at most `n`. -/
theorem bSymbolDist_le (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    bSymbolDist b x y ≤ n := by
  simpa only [bSymbolDist_def, Fintype.card_fin] using
    (hammingDist_le_card_fintype (x := bSymbolRead b n x) (y := bSymbolRead b n y))

/-- Distance from the zero word equals $b$-symbol weight. -/
@[simp]
theorem bSymbolDist_zero_left (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (y : Fin n → α) :
    bSymbolDist b 0 y = bSymbolWeight b y := by
  simp [bSymbolDist_def, bSymbolWeight_def]

/-- Distance to the zero word equals $b$-symbol weight. -/
@[simp]
theorem bSymbolDist_zero_right (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) :
    bSymbolDist b x 0 = bSymbolWeight b x := by
  simp [bSymbolDist_def, bSymbolWeight_def]

/-- Over an additive group, $b$-symbol distance equals the $b$-symbol weight of the difference. -/
theorem bSymbolDist_eq_bSymbolWeight_sub (b : ℕ) {n : ℕ} {α : Type*} [AddGroup α] [DecidableEq α]
    (x y : Fin n → α) :
    bSymbolDist b x y = bSymbolWeight b (x - y) := by
  rw [bSymbolDist_def, bSymbolWeight_def, bSymbolRead_sub]
  exact TauCeti.hammingDist_eq_hammingNorm_sub _ _

/-- Right-translation invariance of $b$-symbol distance under addition. -/
@[simp]
theorem bSymbolDist_add_right (b : ℕ) {n : ℕ} {α : Type*} [Add α] [IsRightCancelAdd α]
    [DecidableEq α] (x y z : Fin n → α) :
    bSymbolDist b (x + z) (y + z) = bSymbolDist b x y := by
  simp only [bSymbolDist_def, bSymbolRead_add]
  exact hammingDist_comp (fun i a ↦ a + bSymbolRead b n z i) fun _ _ _ h ↦ add_right_cancel h

/-- Right-translation invariance of $b$-symbol distance under subtraction. -/
@[simp]
theorem bSymbolDist_sub_right (b : ℕ) {n : ℕ} {α : Type*} [AddGroup α] [DecidableEq α]
    (x y z : Fin n → α) :
    bSymbolDist b (x - z) (y - z) = bSymbolDist b x y := by
  simpa only [sub_eq_add_neg] using bSymbolDist_add_right b x y (-z)

/-- At `b = 1`, $1$-symbol weight coincides with Hamming weight. -/
@[simp]
theorem bSymbolWeight_one {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (y : Fin n → α) :
    bSymbolWeight 1 y = hammingNorm y := by
  rw [bSymbolWeight_def, bSymbolRead_one]
  exact hammingNorm_comp (fun _ ↦ Function.const (Fin 1))
    (fun _ a b h ↦ congrFun h 0) (fun _ ↦ rfl)

/-- At `b = 1`, $1$-symbol distance coincides with Hamming distance. -/
@[simp]
theorem bSymbolDist_one {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    bSymbolDist 1 x y = hammingDist x y := by
  rw [bSymbolDist_def, bSymbolRead_one, bSymbolRead_one]
  exact hammingDist_comp (fun _ ↦ Function.const (Fin 1)) (fun _ a b h ↦ congrFun h 0)

/-- Upper bound on $b$-symbol weight in terms of Hamming weight:
`bSymbolWeight b y ≤ b * hammingNorm y`. -/
theorem bSymbolWeight_le_mul_hammingNorm (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (y : Fin n → α) :
    bSymbolWeight b y ≤ b * hammingNorm y := by
  classical
  rw [bSymbolWeight_def, hammingNorm]
  let suppY : Finset (Fin n) := Finset.univ.filter fun k ↦ y k ≠ 0
  have hsub : (Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n y i ≠ 0) ⊆
      suppY.biUnion fun k ↦
        (Finset.univ : Finset (Fin b)).image fun j ↦ ((cyclicShiftPerm n) ^ j.val).symm k := by
    intro i hi
    have hne : bSymbolRead b n y i ≠ 0 := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine Finset.mem_biUnion.mpr ⟨((cyclicShiftPerm n) ^ j.val) i, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      exact Equiv.symm_apply_apply _ i
  calc
    (Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n y i ≠ 0).card
        ≤ (suppY.biUnion fun k ↦
            (Finset.univ : Finset (Fin b)).image fun j ↦
              ((cyclicShiftPerm n) ^ j.val).symm k).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ suppY, ((Finset.univ : Finset (Fin b)).image fun j ↦
          ((cyclicShiftPerm n) ^ j.val).symm k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ suppY, b := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin b)))
          (f := fun j : Fin b ↦ ((cyclicShiftPerm n) ^ j.val).symm k))
    _ = b * hammingNorm y := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rfl

private lemma bSymbolWeight_comp_cyclicShiftPerm (b n : ℕ) {α : Type*} [Zero α] [DecidableEq α]
    (y : Fin n → α) (m : ℕ) :
    bSymbolWeight b (y ∘ ⇑((cyclicShiftPerm n) ^ m)) = bSymbolWeight b y := by
  have hread : bSymbolRead b n (y ∘ ⇑((cyclicShiftPerm n) ^ m)) =
      (bSymbolRead b n y) ∘ ⇑((cyclicShiftPerm n) ^ m) := by
    ext i j
    simp only [bSymbolRead_apply, Function.comp_apply]
    have hcomm : ((cyclicShiftPerm n) ^ m) (((cyclicShiftPerm n) ^ j.val) i) =
        ((cyclicShiftPerm n) ^ j.val) (((cyclicShiftPerm n) ^ m) i) := by
      change (((cyclicShiftPerm n) ^ m) * ((cyclicShiftPerm n) ^ j.val)) i =
        (((cyclicShiftPerm n) ^ j.val) * ((cyclicShiftPerm n) ^ m)) i
      rw [← pow_add, ← pow_add, add_comm]
    rw [hcomm]
  rw [bSymbolWeight_def, bSymbolWeight_def, hread, Equiv.hammingNorm_comp]

private lemma bSymbolWeight_eq_hammingNorm_add_sub_one_aux {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {α : Type*} [Zero α] [DecidableEq α] {y : Fin n → α} (hy0 : 0 < hammingNorm y)
    (hvanish : ∀ j : Fin b, y ⟨j.val, j.isLt.trans_le hbn⟩ = 0) :
    hammingNorm y + (b - 1) ≤ bSymbolWeight b y := by
  classical
  have hsupp_ne : (Finset.univ.filter fun k : Fin n ↦ y k ≠ 0).Nonempty := by
    rwa [← Finset.card_pos]
  let suppY : Finset (Fin n) := Finset.univ.filter fun k ↦ y k ≠ 0
  let k₀ : Fin n := suppY.min' hsupp_ne
  have hk₀_mem : k₀ ∈ suppY := Finset.min'_mem suppY hsupp_ne
  have hk₀_ne : y k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_ge : b ≤ k₀.val := by
    by_contra hlt
    push Not at hlt
    exact hk₀_ne (hvanish ⟨k₀.val, hlt⟩)
  let tail : Finset (Fin n) :=
    (Finset.univ : Finset (Fin (b - 1))).image fun t ↦
      ⟨k₀.val - (t.val + 1), by have := k₀.isLt; omega⟩
  have htail_card : tail.card = b - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
  have hdisj : Disjoint suppY tail := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    rcases Finset.mem_image.mp hiT with ⟨t, -, rfl⟩
    have hmin : k₀ ≤ ⟨k₀.val - (t.val + 1), by have := k₀.isLt; omega⟩ :=
      Finset.min'_le suppY _ hiS
    have hval : k₀.val ≤ k₀.val - (t.val + 1) := hmin
    omega
  have hsub : suppY ∪ tail ⊆ Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n y i ≠ 0 := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with hiS | hiT
    · intro hzero
      have h0 : bSymbolRead b n y i ⟨0, hb⟩ = 0 := congrFun hzero ⟨0, hb⟩
      simp only [bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply] at h0
      exact (Finset.mem_filter.mp hiS).2 h0
    · rcases Finset.mem_image.mp hiT with ⟨t, -, rfl⟩
      have hne_pos : NeZero n := ⟨by omega⟩
      intro hzero
      have hj : bSymbolRead b n y ⟨k₀.val - (t.val + 1), by have := k₀.isLt; omega⟩
          ⟨t.val + 1, by omega⟩ = 0 := congrFun hzero ⟨t.val + 1, by omega⟩
      rw [bSymbolRead_apply_val] at hj
      have hidx : (⟨((k₀.val - (t.val + 1)) + (t.val + 1)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :
          Fin n) = k₀ := by
        refine Fin.ext ?_
        have hlt : k₀.val - (t.val + 1) + (t.val + 1) = k₀.val := by omega
        dsimp only
        rw [hlt, Nat.mod_eq_of_lt k₀.isLt]
      rw [hidx] at hj
      exact hk₀_ne hj
  calc
    hammingNorm y + (b - 1) = suppY.card + tail.card := by rw [htail_card]; rfl
    _ = (suppY ∪ tail).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ bSymbolWeight b y := Finset.card_le_card hsub

/-- Lower bound on $b$-symbol weight in terms of Hamming weight: when `1 ≤ b ≤ n` and
`0 < hammingNorm y ≤ n - (b - 1)`, we have `hammingNorm y + b - 1 ≤ bSymbolWeight b y`. -/
theorem hammingNorm_add_sub_one_le_bSymbolWeight {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {α : Type*} [Zero α] [DecidableEq α] {y : Fin n → α} (hy0 : 0 < hammingNorm y)
    (hyle : hammingNorm y ≤ n - (b - 1)) :
    hammingNorm y + b - 1 ≤ bSymbolWeight b y := by
  have hgoal : hammingNorm y + (b - 1) ≤ bSymbolWeight b y := by
    by_cases hfull : bSymbolWeight b y = n
    · omega
    · have hlt : bSymbolWeight b y < n := lt_of_le_of_ne (bSymbolWeight_le b y) hfull
      have hlt_univ : (Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n y i ≠ 0).card <
          (Finset.univ : Finset (Fin n)).card := by
        simpa only [bSymbolWeight_def, hammingNorm, Finset.card_univ, Fintype.card_fin] using hlt
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      have hi₀_zero : bSymbolRead b n y i₀ = 0 := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi₀
      let y' : Fin n → α := y ∘ ⇑((cyclicShiftPerm n) ^ i₀.val)
      have hnorm' : hammingNorm y' = hammingNorm y :=
        Equiv.hammingNorm_comp ((cyclicShiftPerm n) ^ i₀.val) y
      have hwt' : bSymbolWeight b y' = bSymbolWeight b y :=
        bSymbolWeight_comp_cyclicShiftPerm b n y i₀.val
      have hvanish : ∀ j : Fin b, y' ⟨j.val, j.isLt.trans_le hbn⟩ = 0 := fun j ↦ by
        have hne_pos : NeZero n := ⟨by omega⟩
        have hj0 := congrFun hi₀_zero j
        rw [bSymbolRead_apply_val] at hj0
        have heq_idx : ((cyclicShiftPerm n) ^ i₀.val) ⟨j.val, j.isLt.trans_le hbn⟩ =
            ⟨(i₀.val + j.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
          Fin.ext (by rw [cyclicShiftPerm_pow_apply_val, add_comm])
        simpa only [y', Function.comp_apply, heq_idx, Pi.zero_apply] using hj0
      rw [← hnorm', ← hwt']
      exact bSymbolWeight_eq_hammingNorm_add_sub_one_aux hb hbn (hnorm'.symm ▸ hy0) hvanish
  omega

end BSymbolWeightAndDist

/-! ### $b$-symbol spheres, balls, volumes, and center independence -/

section SpheresAndBalls

/-- The $b$-symbol sphere of radius `r` centered at `a : Fin n → α`. -/
def bSymbolSphere (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (r : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun y ↦ bSymbolDist b a y = r

/-- The closed $b$-symbol ball of radius `r` centered at `a : Fin n → α`. -/
def bSymbolBall (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (r : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun y ↦ bSymbolDist b a y ≤ r

section SpheresAndBallsAPI

variable {b n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Definitional expansion of `TauCeti.bSymbolSphere`. -/
theorem bSymbolSphere_def (b : ℕ) (a : Fin n → α) (r : ℕ) :
    bSymbolSphere b a r = Finset.univ.filter fun y ↦ bSymbolDist b a y = r := rfl

/-- Definitional expansion of `TauCeti.bSymbolBall`. -/
theorem bSymbolBall_def (b : ℕ) (a : Fin n → α) (r : ℕ) :
    bSymbolBall b a r = Finset.univ.filter fun y ↦ bSymbolDist b a y ≤ r := rfl

/-- Membership characterization of `TauCeti.bSymbolSphere`. -/
@[simp, grind =]
theorem mem_bSymbolSphere {a y : Fin n → α} {r : ℕ} :
    y ∈ bSymbolSphere b a r ↔ bSymbolDist b a y = r := by
  simp [bSymbolSphere_def]

/-- Membership characterization of `TauCeti.bSymbolBall`. -/
@[simp, grind =]
theorem mem_bSymbolBall {a y : Fin n → α} {r : ℕ} :
    y ∈ bSymbolBall b a r ↔ bSymbolDist b a y ≤ r := by
  simp [bSymbolBall_def]

/-- For `1 ≤ b`, the $b$-symbol sphere of radius `0` centered at `a` is `{a}`. -/
@[simp]
theorem bSymbolSphere_zero (hb : 1 ≤ b) (a : Fin n → α) : bSymbolSphere b a 0 = {a} := by
  ext y
  simp [bSymbolDist_eq_zero_iff hb, eq_comm]

/-- For `1 ≤ b`, the closed $b$-symbol ball of radius `0` centered at `a` is `{a}`. -/
@[simp]
theorem bSymbolBall_zero (hb : 1 ≤ b) (a : Fin n → α) : bSymbolBall b a 0 = {a} := by
  ext y
  simp [bSymbolDist_eq_zero_iff hb, eq_comm]

/-- Every word lies in every closed $b$-symbol ball centered at itself. -/
theorem self_mem_bSymbolBall (b : ℕ) (a : Fin n → α) (r : ℕ) : a ∈ bSymbolBall b a r := by
  simp

/-- A $b$-symbol sphere of radius strictly exceeding `n` is empty. -/
theorem bSymbolSphere_eq_empty_of_lt (b : ℕ) (a : Fin n → α) {r : ℕ} (hr : n < r) :
    bSymbolSphere b a r = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦
    ((mem_bSymbolSphere.mp hy).symm.trans_le (bSymbolDist_le b _ _)).not_gt hr

/-- A closed $b$-symbol ball of radius at least `n` is the entire word space. -/
theorem bSymbolBall_eq_univ_of_le (b : ℕ) (a : Fin n → α) {r : ℕ} (hr : n ≤ r) :
    bSymbolBall b a r = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun y ↦
    mem_bSymbolBall.mpr ((bSymbolDist_le b a y).trans hr)

/-- Concentric $b$-symbol spheres around `a` of distinct radii are pairwise disjoint. -/
theorem pairwiseDisjoint_bSymbolSphere (b : ℕ) (a : Fin n → α) (s : Set ℕ) :
    s.PairwiseDisjoint (bSymbolSphere b a) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
    hne ((mem_bSymbolSphere.mp hy₁).symm.trans (mem_bSymbolSphere.mp hy₂))

/-- Every closed $b$-symbol ball decomposes into concentric $b$-symbol spheres. -/
theorem bSymbolBall_eq_biUnion_bSymbolSphere (b : ℕ) (a : Fin n → α) (r : ℕ) :
    bSymbolBall b a r = (Finset.range (r + 1)).biUnion (bSymbolSphere b a) := by
  ext y
  rw [mem_bSymbolBall, Finset.mem_biUnion]
  simp

end SpheresAndBallsAPI

/-- Center-independence of $b$-symbol sphere cardinalities over an additive group via translation
`y ↦ y - a`. -/
theorem card_bSymbolSphere_zero {n : ℕ} {α : Type*} [Fintype α] [AddGroup α] [DecidableEq α]
    (b : ℕ) (a : Fin n → α) (r : ℕ) :
    (bSymbolSphere b a r).card = (bSymbolSphere b (0 : Fin n → α) r).card := by
  refine Finset.card_bij (fun y _ ↦ y - a) ?_ ?_ ?_
  · intro y hy
    rw [mem_bSymbolSphere] at hy ⊢
    have h := bSymbolDist_sub_right b a y a
    rw [sub_self] at h
    exact h.trans hy
  · intro y₁ _ y₂ _ h
    exact sub_left_inj.mp h
  · intro z hz
    refine ⟨z + a, ?_, add_sub_cancel_right z a⟩
    rw [mem_bSymbolSphere] at hz ⊢
    have h := bSymbolDist_add_right b 0 z a
    rw [zero_add] at h
    exact h.trans hz

/-- Center-independence of closed $b$-symbol ball cardinalities over an additive group via
translation `y ↦ y - a`. -/
theorem card_bSymbolBall_zero {n : ℕ} {α : Type*} [Fintype α] [AddGroup α] [DecidableEq α]
    (b : ℕ) (a : Fin n → α) (r : ℕ) :
    (bSymbolBall b a r).card = (bSymbolBall b (0 : Fin n → α) r).card := by
  refine Finset.card_bij (fun y _ ↦ y - a) ?_ ?_ ?_
  · intro y hy
    rw [mem_bSymbolBall] at hy ⊢
    have h := bSymbolDist_sub_right b a y a
    rw [sub_self] at h
    exact h.trans_le hy
  · intro y₁ _ y₂ _ h
    exact sub_left_inj.mp h
  · intro z hz
    refine ⟨z + a, ?_, add_sub_cancel_right z a⟩
    rw [mem_bSymbolBall] at hz ⊢
    have h := bSymbolDist_add_right b 0 z a
    rw [zero_add] at h
    exact h.trans_le hz

end SpheresAndBalls

section BSymbolVolumes

/-- The canonical $b$-symbol sphere volume over an alphabet of size `q`, centered at `0` on
`Fin n → Fin q` for `q ≥ 1` (and `1` if `q = 0, n = 0, r = 0`, else `0`). -/
def bSymbolSphereVolume (b q n r : ℕ) : ℕ :=
  if hq : 0 < q then
    have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    (bSymbolSphere b (0 : Fin n → Fin q) r).card
  else if n = 0 ∧ r = 0 then 1 else 0

/-- The canonical closed $b$-symbol ball volume over an alphabet of size `q`, centered at `0` on
`Fin n → Fin q` for `q ≥ 1` (and `1` if `q = 0, n = 0`, else `0`). -/
def bSymbolBallVolume (b q n r : ℕ) : ℕ :=
  if hq : 0 < q then
    have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    (bSymbolBall b (0 : Fin n → Fin q) r).card
  else if n = 0 then 1 else 0

/-- Definitional expansion of `TauCeti.bSymbolSphereVolume`. -/
theorem bSymbolSphereVolume_def (b q n r : ℕ) :
    bSymbolSphereVolume b q n r =
      if hq : 0 < q then
        have : NeZero q := ⟨Nat.ne_of_gt hq⟩
        (bSymbolSphere b (0 : Fin n → Fin q) r).card
      else if n = 0 ∧ r = 0 then 1 else 0 := rfl

/-- Definitional expansion of `TauCeti.bSymbolBallVolume`. -/
theorem bSymbolBallVolume_def (b q n r : ℕ) :
    bSymbolBallVolume b q n r =
      if hq : 0 < q then
        have : NeZero q := ⟨Nat.ne_of_gt hq⟩
        (bSymbolBall b (0 : Fin n → Fin q) r).card
      else if n = 0 then 1 else 0 := rfl

/-- When `[NeZero q]`, `bSymbolSphereVolume b q n r` equals
`(bSymbolSphere b (0 : Fin n → Fin q) r).card`. -/
theorem bSymbolSphereVolume_eq_card (b q n r : ℕ) [NeZero q] :
    bSymbolSphereVolume b q n r = (bSymbolSphere b (0 : Fin n → Fin q) r).card := by
  rw [bSymbolSphereVolume_def]
  exact dite_eq_left_of_eq_true (eq_true (NeZero.pos q))

/-- When `[NeZero q]`, `bSymbolBallVolume b q n r` equals
`(bSymbolBall b (0 : Fin n → Fin q) r).card`. -/
theorem bSymbolBallVolume_eq_card (b q n r : ℕ) [NeZero q] :
    bSymbolBallVolume b q n r = (bSymbolBall b (0 : Fin n → Fin q) r).card := by
  rw [bSymbolBallVolume_def]
  exact dite_eq_left_of_eq_true (eq_true (NeZero.pos q))

/-- Expresses `bSymbolBallVolume b q n r` as the sum of sphere volumes up to radius `r`. -/
theorem bSymbolBallVolume_eq_sum_bSymbolSphereVolume (b q n r : ℕ) :
    bSymbolBallVolume b q n r = ∑ j ∈ Finset.range (r + 1), bSymbolSphereVolume b q n j := by
  by_cases hq : 0 < q
  · have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    rw [bSymbolBallVolume_eq_card, bSymbolBall_eq_biUnion_bSymbolSphere, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ (bSymbolSphereVolume_eq_card b q n j).symm
    · exact (pairwiseDisjoint_bSymbolSphere b _ _).subset (Set.subset_univ _)
  · rw [bSymbolBallVolume_def, dite_eq_right_of_eq_false (eq_false hq)]
    simp_rw [bSymbolSphereVolume_def, dite_eq_right_of_eq_false (eq_false hq)]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]

/-- One-step recursion for `bSymbolBallVolume` in the radius `r`. -/
@[simp, grind =]
theorem bSymbolBallVolume_succ (b q n r : ℕ) :
    bSymbolBallVolume b q n (r + 1) =
      bSymbolBallVolume b q n r + bSymbolSphereVolume b q n (r + 1) := by
  rw [bSymbolBallVolume_eq_sum_bSymbolSphereVolume, bSymbolBallVolume_eq_sum_bSymbolSphereVolume]
  exact Finset.sum_range_succ _ (r + 1)

/-- At radius `0`, `bSymbolSphereVolume b q n 0 = 1` when `1 ≤ b` and `1 ≤ q`. -/
@[simp, grind =]
theorem bSymbolSphereVolume_zero_right {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (n : ℕ) :
    bSymbolSphereVolume b q n 0 = 1 := by
  have : NeZero q := ⟨by omega⟩
  rw [bSymbolSphereVolume_eq_card, bSymbolSphere_zero hb, Finset.card_singleton]

/-- At radius `0`, `bSymbolBallVolume b q n 0 = 1` when `1 ≤ b` and `1 ≤ q`. -/
@[simp, grind =]
theorem bSymbolBallVolume_zero_right {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (n : ℕ) :
    bSymbolBallVolume b q n 0 = 1 := by
  have : NeZero q := ⟨by omega⟩
  rw [bSymbolBallVolume_eq_card, bSymbolBall_zero hb, Finset.card_singleton]

/-- For `1 ≤ q`, the closed $b$-symbol ball volume is strictly positive. -/
theorem bSymbolBallVolume_pos (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    0 < bSymbolBallVolume b q n r := by
  have : NeZero q := ⟨by omega⟩
  rw [bSymbolBallVolume_eq_card, Finset.card_pos]
  exact ⟨0, self_mem_bSymbolBall b _ r⟩

/-- Summing canonical $b$-symbol sphere volumes up to radius `n` gives `q ^ n` for `1 ≤ q`. -/
theorem sum_bSymbolSphereVolume_eq_pow (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), bSymbolSphereVolume b q n j = q ^ n := by
  have : NeZero q := ⟨by omega⟩
  rw [← bSymbolBallVolume_eq_sum_bSymbolSphereVolume, bSymbolBallVolume_eq_card,
    bSymbolBall_eq_univ_of_le b _ le_rfl, Finset.card_univ, Fintype.card_pi]
  simp

/-- At radius `r = n`, the closed $b$-symbol ball volume equals `q ^ n` for `1 ≤ q`. -/
@[simp]
theorem bSymbolBallVolume_self (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    bSymbolBallVolume b q n n = q ^ n := by
  rw [bSymbolBallVolume_eq_sum_bSymbolSphereVolume]
  exact sum_bSymbolSphereVolume_eq_pow b hq n

private lemma bSymbolDist_zero_piCongrRight (b n : ℕ) {α β : Type*} [Zero β]
    [DecidableEq α] [DecidableEq β] (a : Fin n → α) (τ : Fin n → (α ≃ β))
    (hτ : ∀ i, τ i (a i) = 0) (y : Fin n → α) :
    bSymbolDist b (0 : Fin n → β) (Equiv.piCongrRight τ y) = bSymbolDist b a y := by
  rw [bSymbolDist_def, bSymbolDist_def, hammingDist, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · ext j
    have hj := congrFun heq j
    simp only [bSymbolRead_apply, Pi.zero_apply, Equiv.piCongrRight_apply, Pi.map_apply] at hj ⊢
    exact (τ (((cyclicShiftPerm n) ^ j.val) i)).injective
      ((hτ (((cyclicShiftPerm n) ^ j.val) i)).trans hj)
  · ext j
    have hj := congrFun heq j
    simp only [bSymbolRead_apply, Pi.zero_apply, Equiv.piCongrRight_apply, Pi.map_apply] at hj ⊢
    rw [← hj, hτ]

/-- **General alphabet-size invariance for $b$-symbol spheres**: for any finite alphabet `α`
and any center `a : Fin n → α`,
`(bSymbolSphere b a r).card = bSymbolSphereVolume b (Fintype.card α) n r`. -/
@[simp]
theorem card_bSymbolSphere (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (r : ℕ) :
    (bSymbolSphere b a r).card = bSymbolSphereVolume b (Fintype.card α) n r := by
  cases n with
  | zero =>
    have huniq : ∀ y : Fin 0 → α, y = a := fun y ↦ Subsingleton.elim y a
    have hsphere : bSymbolSphere b a r = if r = 0 then {a} else ∅ := by
      ext y
      by_cases hr : r = 0
      · subst hr; simp [huniq y]
      · simp [huniq y, hr, Ne.symm hr]
    rw [hsphere]
    by_cases hq : 0 < Fintype.card α
    · have : NeZero (Fintype.card α) := ⟨Nat.ne_of_gt hq⟩
      rw [bSymbolSphereVolume_eq_card]
      have hsphere0 : bSymbolSphere b (0 : Fin 0 → Fin (Fintype.card α)) r =
          if r = 0 then {0} else ∅ := by
        ext y
        have hy0 : y = 0 := Subsingleton.elim y 0
        by_cases hr : r = 0
        · subst hr; simp [hy0]
        · simp [hy0, hr, Ne.symm hr]
      rw [hsphere0]
      split_ifs <;> simp
    · rw [bSymbolSphereVolume_def, dite_eq_right_of_eq_false (eq_false hq)]
      split_ifs <;> simp_all
  | succ m =>
    have hpos : 0 < Fintype.card α := @Fintype.card_pos α _ ⟨a 0⟩
    have : NeZero (Fintype.card α) := ⟨Nat.ne_of_gt hpos⟩
    rw [bSymbolSphereVolume_eq_card]
    let σ : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    let τ : Fin (m + 1) → (α ≃ Fin (Fintype.card α)) :=
      fun i ↦ σ.trans (Equiv.swap (σ (a i)) 0)
    have hτ : ∀ i, τ i (a i) = 0 := fun i ↦ by simp [τ]
    let Φ : (Fin (m + 1) → α) ≃ (Fin (m + 1) → Fin (Fintype.card α)) :=
      Equiv.piCongrRight τ
    refine Finset.card_bij (fun y _ ↦ Φ y) ?_ ?_ ?_
    · intro y hy
      rw [mem_bSymbolSphere] at hy ⊢
      exact (bSymbolDist_zero_piCongrRight b (m + 1) a τ hτ y).trans hy
    · intro _ _ _ _ h
      exact Φ.injective h
    · intro z hz
      refine ⟨Φ.symm z, ?_, Φ.apply_symm_apply z⟩
      rw [mem_bSymbolSphere] at hz ⊢
      have hdist := bSymbolDist_zero_piCongrRight b (m + 1) a τ hτ (Φ.symm z)
      rw [Φ.apply_symm_apply] at hdist
      exact hdist.symm.trans hz

/-- Alphabet-size cardinality formula for `bSymbolSphere` parameterized by `q = Fintype.card α`. -/
theorem card_bSymbolSphere_eq (b q : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) (a : Fin n → α) (r : ℕ) :
    (bSymbolSphere b a r).card = bSymbolSphereVolume b q n r :=
  hq ▸ card_bSymbolSphere b a r

/-- **General alphabet-size invariance for closed $b$-symbol balls**: for any finite alphabet `α`
and any center `a : Fin n → α`,
`(bSymbolBall b a r).card = bSymbolBallVolume b (Fintype.card α) n r`. -/
@[simp]
theorem card_bSymbolBall (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (r : ℕ) :
    (bSymbolBall b a r).card = bSymbolBallVolume b (Fintype.card α) n r := by
  rw [bSymbolBall_eq_biUnion_bSymbolSphere, Finset.card_biUnion]
  · simp_rw [card_bSymbolSphere]
    exact (bSymbolBallVolume_eq_sum_bSymbolSphereVolume b (Fintype.card α) n r).symm
  · exact (pairwiseDisjoint_bSymbolSphere b a _).subset (Set.subset_univ _)

/-- Alphabet-size cardinality formula for `bSymbolBall` parameterized by `q = Fintype.card α`. -/
theorem card_bSymbolBall_eq (b q : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) (a : Fin n → α) (r : ℕ) :
    (bSymbolBall b a r).card = bSymbolBallVolume b q n r :=
  hq ▸ card_bSymbolBall b a r

end BSymbolVolumes

/-! ### Minimum $b$-symbol distance and extremal code sizes -/

section BSymbolMinDist

/-- The minimum $b$-symbol distance of a code `C : Set (Fin n → α)`, equal to the least
$b$-symbol distance between distinct codewords (and `0` when `C.Subsingleton`). -/
noncomputable def bSymbolMinDist (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → α)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bSymbolDist b x y = d}

/-- The empty code has minimum $b$-symbol distance `0`. -/
@[simp]
theorem bSymbolMinDist_empty (b n : ℕ) (α : Type*) [DecidableEq α] :
    bSymbolMinDist b (∅ : Set (Fin n → α)) = 0 :=
  Nat.sInf_eq_zero.2 <| .inr <| Set.eq_empty_of_forall_notMem fun _ ⟨_, hx, _⟩ ↦ hx

section BSymbolMinDistAPI

variable {b n : ℕ} {α : Type*} [DecidableEq α]

/-- Definitional expansion of `TauCeti.bSymbolMinDist`. -/
theorem bSymbolMinDist_def (b : ℕ) (C : Set (Fin n → α)) :
    bSymbolMinDist b C = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bSymbolDist b x y = d} := rfl

/-- A code with at most one word has minimum $b$-symbol distance `0`. -/
theorem bSymbolMinDist_eq_zero_of_subsingleton {C : Set (Fin n → α)} (hC : C.Subsingleton) :
    bSymbolMinDist b C = 0 :=
  Nat.sInf_eq_zero.2 <| .inr <| Set.eq_empty_of_forall_notMem
    fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)

/-- A singleton code has minimum $b$-symbol distance `0`. -/
@[simp]
theorem bSymbolMinDist_singleton (b : ℕ) (x : Fin n → α) :
    bSymbolMinDist b ({x} : Set (Fin n → α)) = 0 :=
  bSymbolMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton

/-- The minimum $b$-symbol distance bounds the distance between any two distinct codewords. -/
theorem bSymbolMinDist_le {C : Set (Fin n → α)} {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) :
    bSymbolMinDist b C ≤ bSymbolDist b x y := by
  rw [bSymbolMinDist_def]
  exact Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- Every code with two distinct words attains its minimum $b$-symbol distance. -/
theorem exists_bSymbolDist_eq_bSymbolMinDist {C : Set (Fin n → α)} (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bSymbolDist b x y = bSymbolMinDist b C := by
  rw [bSymbolMinDist_def]
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bSymbolDist b x y = d})
    ⟨_, x, hx, y, hy, hxy, rfl⟩

/-- Lower-bound characterization for minimum $b$-symbol distance of a nontrivial code. -/
theorem le_bSymbolMinDist_iff {C : Set (Fin n → α)} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ bSymbolMinDist b C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y := by
  refine ⟨fun hd x hx y hy hxy ↦ hd.trans (bSymbolMinDist_le hx hy hxy), fun hd ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_bSymbolDist_eq_bSymbolMinDist (b := b) hC
  exact hdist ▸ hd x hx y hy hxy

/-- For `1 ≤ b`, minimum $b$-symbol distance is positive iff the code has two distinct words. -/
@[simp]
theorem bSymbolMinDist_pos_iff (hb : 1 ≤ b) {C : Set (Fin n → α)} :
    0 < bSymbolMinDist b C ↔ C.Nontrivial :=
  ⟨fun h ↦ Set.not_subsingleton_iff.1 fun hC ↦
      h.ne' (bSymbolMinDist_eq_zero_of_subsingleton hC),
    fun hC ↦ (le_bSymbolMinDist_iff hC).2 fun _ _ _ _ hxy ↦ (bSymbolDist_pos_iff hb).2 hxy⟩

/-- For `1 ≤ b`, minimum $b$-symbol distance is zero iff the code has at most one word. -/
@[simp]
theorem bSymbolMinDist_eq_zero_iff (hb : 1 ≤ b) {C : Set (Fin n → α)} :
    bSymbolMinDist b C = 0 ↔ C.Subsingleton := by
  simpa only [Nat.pos_iff_ne_zero, not_not, Set.not_nontrivial_iff] using
    (not_congr (bSymbolMinDist_pos_iff hb (C := C)))

/-- The minimum $b$-symbol distance never exceeds the block length `n`. -/
theorem bSymbolMinDist_le_card (b : ℕ) (C : Set (Fin n → α)) :
    bSymbolMinDist b C ≤ n := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨x, hx, y, hy, hxy⟩
  · exact (bSymbolMinDist_eq_zero_of_subsingleton hC).trans_le (Nat.zero_le _)
  · exact (bSymbolMinDist_le hx hy hxy).trans (bSymbolDist_le b x y)

/-- At `b = 1`, minimum $1$-symbol distance coincides with `Set.hammingMinDist`. -/
@[simp]
theorem bSymbolMinDist_one_eq_hammingMinDist (C : Set (Fin n → α)) :
    bSymbolMinDist 1 C = Set.hammingMinDist C := by
  rw [bSymbolMinDist_def, Set.hammingMinDist_def]
  simp only [bSymbolDist_one]

/-- For `1 ≤ b`, the minimum $b$-symbol distance of `C` equals the minimum Hamming distance of
its image under `bSymbolRead b n`. -/
theorem bSymbolMinDist_eq_hammingMinDist_image {b : ℕ} (hb : 1 ≤ b) (C : Set (Fin n → α)) :
    bSymbolMinDist b C = Set.hammingMinDist (bSymbolRead b n '' C) := by
  rw [bSymbolMinDist_def, Set.hammingMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨bSymbolRead b n x, Set.mem_image_of_mem _ hx,
      bSymbolRead b n y, Set.mem_image_of_mem _ hy,
      (bSymbolRead_injective hb n α).ne hxy, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hxy (congrArg _ h), rfl⟩

/-- The minimum $b$-symbol distance of a two-word code is the distance between its words. -/
@[simp]
theorem bSymbolMinDist_pair (b : ℕ) (x y : Fin n → α) :
    bSymbolMinDist b ({x, y} : Set (Fin n → α)) = bSymbolDist b x y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · refine le_antisymm (bSymbolMinDist_le (by simp) (by simp) hxy) ?_
    refine (le_bSymbolMinDist_iff ⟨x, by simp, y, by simp, hxy⟩).2 ?_
    rintro u (rfl | rfl) v (rfl | rfl) huv
    · exact absurd rfl huv
    · exact le_rfl
    · exact (bSymbolDist_comm b v u).le
    · exact absurd rfl huv

end BSymbolMinDistAPI

end BSymbolMinDist

section ExtremalCodes

/-- The maximum cardinality of a nonempty code in `Fin n → Fin q` with pairwise $b$-symbol
distance at least `d` between distinct words (`0` if no nonempty code exists). -/
noncomputable def maxBSymbolCodeCard (b q n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
    C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y).sup Finset.card

/-- Definitional expansion of `TauCeti.maxBSymbolCodeCard`. -/
theorem maxBSymbolCodeCard_def (b q n d : ℕ)
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y] :
    maxBSymbolCodeCard b q n d =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
        C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y).sup Finset.card := by
  unfold maxBSymbolCodeCard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- The maximum cardinality of a nonempty constant-$b$-symbol-weight-`w` code in `Fin n → Fin q`
with pairwise $b$-symbol distance at least `d` (`0` if `q = 0` or no such code exists). -/
noncomputable def maxBSymbolConstWeightCodeCard (b q n d w : ℕ) : ℕ := by
  classical
  exact if hq : 0 < q then
    have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ (∀ c ∈ C, bSymbolWeight b c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y).sup Finset.card
  else 0

/-- At `q = 0`, `maxBSymbolConstWeightCodeCard b 0 n d w = 0`. -/
@[simp]
theorem maxBSymbolConstWeightCodeCard_zero_alphabet (b n d w : ℕ) :
    maxBSymbolConstWeightCodeCard b 0 n d w = 0 := by
  unfold maxBSymbolConstWeightCodeCard
  simp

/-- Definitional expansion of `TauCeti.maxBSymbolConstWeightCodeCard` when `[NeZero q]`. -/
theorem maxBSymbolConstWeightCodeCard_def (b q n d w : ℕ) [NeZero q]
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ (∀ c ∈ C, bSymbolWeight b c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y] :
    maxBSymbolConstWeightCodeCard b q n d w =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
        C.Nonempty ∧ (∀ c ∈ C, bSymbolWeight b c = w) ∧
          ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y).sup Finset.card := by
  unfold maxBSymbolConstWeightCodeCard
  rw [dite_eq_left_of_eq_true (eq_true (NeZero.pos q))]
  dsimp only
  congr 1
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_le_maxBSymbolCodeCard_fin {b q n d : ℕ} {C : Finset (Fin n → Fin q)}
    (hne : C.Nonempty) (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxBSymbolCodeCard b q n d := by
  classical
  rw [maxBSymbolCodeCard_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hne, hdist⟩)

private lemma card_le_maxBSymbolConstWeightCodeCard_fin {b q n d w : ℕ} [NeZero q]
    {C : Finset (Fin n → Fin q)} (hne : C.Nonempty) (hwt : ∀ c ∈ C, bSymbolWeight b c = w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxBSymbolConstWeightCodeCard b q n d w := by
  classical
  rw [maxBSymbolConstWeightCodeCard_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hne, hwt, hdist⟩)

/-- For `1 ≤ q`, `maxBSymbolCodeCard b q n d` is strictly positive. -/
theorem maxBSymbolCodeCard_pos (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    0 < maxBSymbolCodeCard b q n d := by
  have : NeZero q := ⟨by omega⟩
  have hsing : ({(0 : Fin n → Fin q)} : Finset (Fin n → Fin q)).card ≤
      maxBSymbolCodeCard b q n d :=
    card_le_maxBSymbolCodeCard_fin (Finset.singleton_nonempty _) (by simp)
  rw [Finset.card_singleton] at hsing
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one hsing

/-- For `1 ≤ q`, `maxBSymbolCodeCard b q n d` is attained by a nonempty code in `Fin n → Fin q`.
-/
theorem exists_bSymbolCode_card_eq_maxBSymbolCodeCard (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    ∃ C : Finset (Fin n → Fin q), C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) ∧
        C.card = maxBSymbolCodeCard b q n d := by
  classical
  have : NeZero q := ⟨by omega⟩
  let S : Finset (Finset (Fin n → Fin q)) :=
    Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y
  have hS_ne : S.Nonempty :=
    ⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp⟩⟩
  obtain ⟨C, hCS, hsup⟩ := Finset.exists_mem_eq_sup S hS_ne Finset.card
  obtain ⟨hne, hdist⟩ := (Finset.mem_filter.mp hCS).2
  refine ⟨C, hne, hdist, ?_⟩
  rw [maxBSymbolCodeCard_def]
  exact hsup.symm

/-- For `1 ≤ q` and `0 < bSymbolSphereVolume b q n w`, `maxBSymbolConstWeightCodeCard b q n d w`
is strictly positive. -/
theorem maxBSymbolConstWeightCodeCard_pos (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n d w : ℕ)
    (hw : 0 < bSymbolSphereVolume b q n w) :
    0 < maxBSymbolConstWeightCodeCard b q n d w := by
  have : NeZero q := ⟨by omega⟩
  rw [bSymbolSphereVolume_eq_card, Finset.card_pos] at hw
  obtain ⟨c, hc⟩ := hw
  have hwt : bSymbolWeight b c = w := by
    simpa only [mem_bSymbolSphere, bSymbolDist_zero_left] using hc
  have hsing : ({c} : Finset (Fin n → Fin q)).card ≤
      maxBSymbolConstWeightCodeCard b q n d w :=
    card_le_maxBSymbolConstWeightCodeCard_fin (Finset.singleton_nonempty c)
      (by simp [hwt]) (by simp)
  rw [Finset.card_singleton] at hsing
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one hsing

/-- For `[NeZero q]` and `0 < bSymbolSphereVolume b q n w`,
`maxBSymbolConstWeightCodeCard b q n d w` is attained by a nonempty
constant-$b$-symbol-weight-`w` code in `Fin n → Fin q`. -/
theorem exists_bSymbolConstWeightCode_card_eq (b q n d w : ℕ) [NeZero q]
    (hw : 0 < bSymbolSphereVolume b q n w) :
    ∃ C : Finset (Fin n → Fin q), C.Nonempty ∧
      (∀ c ∈ C, bSymbolWeight b c = w) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) ∧
        C.card = maxBSymbolConstWeightCodeCard b q n d w := by
  classical
  rw [bSymbolSphereVolume_eq_card, Finset.card_pos] at hw
  obtain ⟨c, hc⟩ := hw
  have hwt0 : bSymbolWeight b c = w := by
    simpa only [mem_bSymbolSphere, bSymbolDist_zero_left] using hc
  let S : Finset (Finset (Fin n → Fin q)) :=
    Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ (∀ c ∈ C, bSymbolWeight b c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y
  have hS_ne : S.Nonempty :=
    ⟨{c}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp [hwt0],
      by simp⟩⟩
  obtain ⟨C, hCS, hsup⟩ := Finset.exists_mem_eq_sup S hS_ne Finset.card
  obtain ⟨hne, hwt, hdist⟩ := (Finset.mem_filter.mp hCS).2
  refine ⟨C, hne, hwt, hdist, ?_⟩
  rw [maxBSymbolConstWeightCodeCard_def]
  exact hsup.symm

private lemma bSymbolDist_piCongrRight_const {b n : ℕ} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (σ : α ≃ β) (x y : Fin n → α) :
    bSymbolDist b (Equiv.piCongrRight (fun _ ↦ σ) x)
      (Equiv.piCongrRight (fun _ ↦ σ) y) = bSymbolDist b x y := by
  rw [bSymbolDist_def, bSymbolDist_def]
  exact hammingDist_comp (γ := fun _ ↦ Fin b → α) (β := fun _ ↦ Fin b → β)
    (fun _ a j ↦ σ (a j)) (fun _ a₁ a₂ h ↦ funext fun j ↦ σ.injective (congrFun h j))
    (x := bSymbolRead b n x) (y := bSymbolRead b n y)

/-- **Universal alphabet transport for `maxBSymbolCodeCard`**: any code in `Fin n → α` over a
finite alphabet `α` of cardinality `q` with pairwise $b$-symbol distance `≥ d` has cardinality at
most `maxBSymbolCodeCard b q n d`. -/
theorem card_le_maxBSymbolCodeCard {b q n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) {C : Finset (Fin n → α)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxBSymbolCodeCard b q n d := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · let σ : α ≃ Fin q := Fintype.equivFinOfCardEq hq
    let Φ : (Fin n → α) ≃ (Fin n → Fin q) := Equiv.piCongrRight fun _ ↦ σ
    let C' : Finset (Fin n → Fin q) := C.image Φ
    have hcard : C'.card = C.card := Finset.card_image_of_injective C Φ.injective
    have hne' : C'.Nonempty := hne.image Φ
    have hdist' : ∀ u ∈ C', ∀ v ∈ C', u ≠ v → d ≤ bSymbolDist b u v := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h ↦ huv (congrArg Φ h)
      rw [bSymbolDist_piCongrRight_const]
      exact hdist x hx y hy hxy
    exact hcard ▸ card_le_maxBSymbolCodeCard_fin hne' hdist'

/-- **Universal alphabet transport for `maxBSymbolConstWeightCodeCard`**: any constant-$b$-symbol-
weight-`w` code in `Fin n → α` over a finite alphabet `α` with `0 : α` and `Fintype.card α = q`
has cardinality at most `maxBSymbolConstWeightCodeCard b q n d w`. -/
theorem card_le_maxBSymbolConstWeightCodeCard {b q n d w : ℕ} {α : Type*} [Fintype α] [Zero α]
    [DecidableEq α] (hq : Fintype.card α = q) {C : Finset (Fin n → α)}
    (hwt : ∀ c ∈ C, bSymbolWeight b c = w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxBSymbolConstWeightCodeCard b q n d w := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hq_pos : 0 < q := hq ▸ Fintype.card_pos
    have : NeZero q := ⟨Nat.ne_of_gt hq_pos⟩
    let σ₀ : α ≃ Fin q := Fintype.equivFinOfCardEq hq
    let σ : α ≃ Fin q := σ₀.trans (Equiv.swap (σ₀ 0) 0)
    have hσ0 : σ 0 = 0 := by simp [σ]
    let Φ : (Fin n → α) ≃ (Fin n → Fin q) := Equiv.piCongrRight fun _ ↦ σ
    let C' : Finset (Fin n → Fin q) := C.image Φ
    have hcard : C'.card = C.card := Finset.card_image_of_injective C Φ.injective
    have hne' : C'.Nonempty := hne.image Φ
    have hwt' : ∀ u ∈ C', bSymbolWeight b u = w := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
      have hweq : bSymbolWeight b (Φ c) = bSymbolWeight b c := by
        rw [bSymbolWeight_def, bSymbolWeight_def]
        exact hammingNorm_comp (γ := fun _ ↦ Fin b → α) (β := fun _ ↦ Fin b → Fin q)
          (fun _ a j ↦ σ (a j))
          (fun _ a₁ a₂ h ↦ funext fun j ↦ σ.injective (congrFun h j))
          (fun _ ↦ funext fun _ ↦ hσ0) (x := bSymbolRead b n c)
      exact hweq.trans (hwt c hc)
    have hdist' : ∀ u ∈ C', ∀ v ∈ C', u ≠ v → d ≤ bSymbolDist b u v := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h ↦ huv (congrArg Φ h)
      rw [bSymbolDist_piCongrRight_const]
      exact hdist x hx y hy hxy
    exact hcard ▸ card_le_maxBSymbolConstWeightCodeCard_fin hne' hwt' hdist'

/-- Monotonicity of `maxBSymbolCodeCard` in the minimum distance threshold `d`. -/
theorem maxBSymbolCodeCard_mono_dist (b q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxBSymbolCodeCard b q n d₂ ≤ maxBSymbolCodeCard b q n d₁ := by
  classical
  rw [maxBSymbolCodeCard_def, maxBSymbolCodeCard_def]
  refine Finset.sup_mono fun C hC ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  exact ⟨hC.1, fun x hx y hy hne ↦ hd.trans (hC.2 x hx y hy hne)⟩

/-- At `b = 1` and `1 ≤ q`, `maxBSymbolCodeCard 1 q n d` coincides with
`maxPrescribedDistCodeCard q n (Set.Ici d)`. -/
theorem maxBSymbolCodeCard_one_eq_maxPrescribedDistCodeCard {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    maxBSymbolCodeCard 1 q n d = maxPrescribedDistCodeCard q n (Set.Ici d) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, _, hdist, hcard⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard 1 hq n d
    have hpres : IsPrescribedDistCode (Set.Ici d) C := by
      rw [isPrescribedDistCode_iff]
      intro x hx y hy hxy
      simpa only [Set.mem_Ici, bSymbolDist_one] using hdist x hx y hy hxy
    exact hcard ▸ hpres.card_le_maxPrescribedDistCodeCard_fin
  · obtain ⟨C, hpres, hcard⟩ :=
      exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard q n (Set.Ici d)
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty] at hcard
      rw [← hcard]
      exact Nat.zero_le _
    · have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist 1 x y := by
        intro x hx y hy hxy
        have hm := isPrescribedDistCode_iff.mp hpres x hx y hy hxy
        simpa only [bSymbolDist_one] using Set.mem_Ici.mp hm
      exact hcard ▸ card_le_maxBSymbolCodeCard_fin hne hdist

end ExtremalCodes

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- Positive `[Nontrivial]` witness on `Fin 4 → ZMod 2`: the alternating word `![1, 0, 1, 0]` has
Hamming weight `2 ≤ 4 - (2 - 1)` and strictly larger $2$-symbol weight `4 > 2 + 2 - 1`. -/
theorem bSymbolWeight_fin_four_zmod_two :
    bSymbolWeight 2 (![1, 0, 1, 0] : Fin 4 → ZMod 2) = 4 ∧
      hammingNorm (![1, 0, 1, 0] : Fin 4 → ZMod 2) + 2 - 1 <
        bSymbolWeight 2 (![1, 0, 1, 0] : Fin 4 → ZMod 2) := by
  decide

/-- Positive `[Nontrivial]` witness for `bSymbolMinDist` on `Fin 4 → ZMod 2`: the two-word code
`{0, ![1, 0, 1, 0]}` has minimum $2$-symbol distance `4`. -/
theorem bSymbolMinDist_fin_four_zmod_two :
    bSymbolMinDist 2 ({0, (![1, 0, 1, 0] : Fin 4 → ZMod 2)} : Set (Fin 4 → ZMod 2)) = 4 := by
  rw [bSymbolMinDist_pair]
  decide

/-- Sharpness `[Nontrivial]` witness on `Fin 4 → ZMod 2`: the all-ones word `![1, 1, 1, 1]`
violates `hammingNorm y ≤ n - (b - 1)` and has `bSymbolWeight 2 y = 4 < hammingNorm y + 2 - 1 = 5`.
-/
theorem bSymbolWeight_lt_hammingNorm_add_sub_one_fin_four_zmod_two :
    bSymbolWeight 2 (![1, 1, 1, 1] : Fin 4 → ZMod 2) <
      hammingNorm (![1, 1, 1, 1] : Fin 4 → ZMod 2) + 2 - 1 := by
  decide

/-- Small-length exact ball-volume witness via `decide`: `bSymbolBallVolume 2 2 4 2 = 5`. -/
theorem bSymbolBallVolume_two_two_four_two : bSymbolBallVolume 2 2 4 2 = 5 := by
  decide

private lemma bSymbolWeight_three_eleven_le_four_imp_hammingNorm_le_two
    {y : Fin 11 → Fin 2} (hy : bSymbolWeight 3 y ≤ 4) :
    hammingNorm y ≤ 2 := by
  by_contra hgt
  push Not at hgt
  by_cases hle9 : hammingNorm y ≤ 9
  · have hlb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 3) (n := 11) (y := y)
      (by omega) (by omega) (by omega) (by omega)
    have h5 : 5 ≤ hammingNorm y + 3 - 1 := by omega
    exact absurd (h5.trans hlb) (by omega)
  · have hge10 : 10 ≤ hammingNorm y := by omega
    have hfull : ∀ i : Fin 11, bSymbolRead 3 11 y i ≠ 0 := by
      intro i hzero
      let p₀ : Fin 11 := ((cyclicShiftPerm 11) ^ 0) i
      let p₁ : Fin 11 := ((cyclicShiftPerm 11) ^ 1) i
      let p₂ : Fin 11 := ((cyclicShiftPerm 11) ^ 2) i
      have hp01 : p₀ ≠ p₁ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [p₀, p₁, cyclicShiftPerm_pow_apply_val, add_zero, Nat.mod_eq_of_lt i.isLt] at hv
        omega
      have hp02 : p₀ ≠ p₂ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [p₀, p₂, cyclicShiftPerm_pow_apply_val, add_zero, Nat.mod_eq_of_lt i.isLt] at hv
        omega
      have hp12 : p₁ ≠ p₂ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [p₁, p₂, cyclicShiftPerm_pow_apply_val] at hv
        omega
      have hz0 : y p₀ = 0 := congrFun hzero 0
      have hz1 : y p₁ = 0 := congrFun hzero 1
      have hz2 : y p₂ = 0 := congrFun hzero 2
      have hsub : Finset.univ.filter (fun k : Fin 11 ↦ y k ≠ 0) ⊆
          Finset.univ \ {p₀, p₁, p₂} := by
        intro k hk
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, ?_⟩
        have hkne : y k ≠ 0 := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl) <;> exact hkne (by assumption)
      have hcard3 : ({p₀, p₁, p₂} : Finset (Fin 11)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hp12]
        simp [hp01, hp02]
      have hle8 : hammingNorm y ≤ 8 := by
        calc
          hammingNorm y ≤ (Finset.univ \ {p₀, p₁, p₂} : Finset (Fin 11)).card :=
            Finset.card_le_card hsub
          _ = 11 - 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hcard3]
          _ = 8 := rfl
      omega
    have hwt11 : bSymbolWeight 3 y = 11 := by
      have hfilt : (Finset.univ.filter fun i : Fin 11 ↦ bSymbolRead 3 11 y i ≠ 0) =
          Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfull i⟩
      rw [bSymbolWeight_def, hammingNorm, hfilt, Finset.card_univ, Fintype.card_fin]
    omega

private lemma mem_tripleWindow_three_eleven_iff {i k : Fin 11} :
    i ∈ ({((cyclicShiftPerm 11) ^ 2).symm k, (cyclicShiftPerm 11).symm k, k} : Finset (Fin 11)) ↔
      ∃ j : Fin 3, ((cyclicShiftPerm 11) ^ j.val) i = k := by
  constructor
  · intro hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨2, Equiv.apply_symm_apply _ k⟩
    · exact ⟨1, Equiv.apply_symm_apply _ k⟩
    · exact ⟨0, by simp⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inl (Equiv.symm_apply_apply (cyclicShiftPerm 11) i).symm)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (Equiv.symm_apply_apply ((cyclicShiftPerm 11) ^ 2) i).symm

private lemma tripleWindow_three_eleven_card_inter_le_one {i j : Fin 11} (hne : i ≠ j)
    (hij : cyclicShiftPerm 11 i ≠ j) (hji : cyclicShiftPerm 11 j ≠ i) :
    ({((cyclicShiftPerm 11) ^ 2).symm i, (cyclicShiftPerm 11).symm i, i} ∩
      {((cyclicShiftPerm 11) ^ 2).symm j, (cyclicShiftPerm 11).symm j, j} :
        Finset (Fin 11)).card ≤ 1 := by
  have hcheck : ∀ a b : Fin 11, a ≠ b → cyclicShiftPerm 11 a ≠ b → cyclicShiftPerm 11 b ≠ a →
      ({((cyclicShiftPerm 11) ^ 2).symm a, (cyclicShiftPerm 11).symm a, a} ∩
        {((cyclicShiftPerm 11) ^ 2).symm b, (cyclicShiftPerm 11).symm b, b} :
          Finset (Fin 11)).card ≤ 1 := by
    decide
  exact hcheck i j hne hij hji

private lemma fin_two_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  refine Fin.ext ?_
  have hx0 : x.val ≠ 0 := fun h0 ↦ hx (Fin.ext h0)
  omega

/-- Exact ball-volume witness from the $b$-symbol literature: `bSymbolBallVolume 3 2 11 4 = 23`.
-/
theorem bSymbolBallVolume_three_two_eleven_four : bSymbolBallVolume 3 2 11 4 = 23 := by
  rw [bSymbolBallVolume_eq_card]
  let single : Fin 11 → Fin 11 → Fin 2 := fun i k ↦ if k = i then 1 else 0
  let pairAdj : Fin 11 → Fin 11 → Fin 2 :=
    fun i k ↦ if k = i ∨ k = cyclicShiftPerm 11 i then 1 else 0
  let S₁ : Finset (Fin 11 → Fin 2) := Finset.univ.image single
  let S₂ : Finset (Fin 11 → Fin 2) := Finset.univ.image pairAdj
  have hsingle_inj : Function.Injective single := fun i₁ i₂ h ↦ by
    have hi := congrFun h i₁
    simp only [single, ↓reduceIte] at hi
    by_contra hne
    simp [hne] at hi
  have hpair_inj : Function.Injective pairAdj := fun i₁ i₂ h ↦ by
    have hstep : ∀ a b : Fin 11,
        (fun k ↦ if k = a ∨ k = cyclicShiftPerm 11 a then (1 : Fin 2) else 0) =
        (fun k ↦ if k = b ∨ k = cyclicShiftPerm 11 b then (1 : Fin 2) else 0) → a = b := by
      decide
    exact hstep i₁ i₂ h
  have hsingle_wt : ∀ i : Fin 11, bSymbolWeight 3 (single i) = 3 := by
    decide
  have hpair_wt : ∀ i : Fin 11, bSymbolWeight 3 (pairAdj i) = 4 := by
    decide
  have hball_eq : bSymbolBall 3 (0 : Fin 11 → Fin 2) 4 = insert 0 (S₁ ∪ S₂) := by
    ext y
    rw [mem_bSymbolBall, bSymbolDist_zero_left, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hy
      have hnorm := bSymbolWeight_three_eleven_le_four_imp_hammingNorm_le_two hy
      have hcases : hammingNorm y = 0 ∨ hammingNorm y = 1 ∨ hammingNorm y = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (hammingNorm_eq_zero.mp h0)
      · refine Or.inr (Or.inl ?_)
        rw [hammingNorm, Finset.card_eq_one] at h1
        obtain ⟨i, hi⟩ := h1
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        ext k
        have hk := (Finset.ext_iff.mp hi k)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk
        by_cases hki : k = i
        · have hy1 : y k = 1 := fin_two_eq_one_of_ne_zero (hk.mpr hki)
          subst hki
          rw [hy1]
          simp [single]
        · have hy0 : y k = 0 := not_not.mp (mt hk.mp hki)
          simp [single, hki, hy0]
      · refine Or.inr (Or.inr ?_)
        rw [hammingNorm, Finset.card_eq_two] at h2
        obtain ⟨i, j, hne, hij⟩ := h2
        have hy_supp : ∀ k : Fin 11, y k ≠ 0 ↔ k = i ∨ k = j := fun k ↦ by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] using (Finset.ext_iff.mp hij k)
        have hadj : cyclicShiftPerm 11 i = j ∨ cyclicShiftPerm 11 j = i := by
          by_contra hnot
          push Not at hnot
          let Wi : Finset (Fin 11) :=
            {((cyclicShiftPerm 11) ^ 2).symm i, (cyclicShiftPerm 11).symm i, i}
          let Wj : Finset (Fin 11) :=
            {((cyclicShiftPerm 11) ^ 2).symm j, (cyclicShiftPerm 11).symm j, j}
          have hW_sub : Wi ∪ Wj ⊆ Finset.univ.filter fun m : Fin 11 ↦ bSymbolRead 3 11 y m ≠ 0 := by
            intro m hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
            rcases Finset.mem_union.mp hm with hmi | hmj
            · obtain ⟨t, ht⟩ := mem_tripleWindow_three_eleven_iff.mp hmi
              intro hzero
              have ht0 := congrFun hzero t
              simp only [bSymbolRead_apply, ht, Pi.zero_apply] at ht0
              exact ((hy_supp i).mpr (Or.inl rfl)) ht0
            · obtain ⟨t, ht⟩ := mem_tripleWindow_three_eleven_iff.mp hmj
              intro hzero
              have ht0 := congrFun hzero t
              simp only [bSymbolRead_apply, ht, Pi.zero_apply] at ht0
              exact ((hy_supp j).mpr (Or.inr rfl)) ht0
          have hWi_card : Wi.card = 3 := by
            have h3 : ∀ a : Fin 11,
                ({((cyclicShiftPerm 11) ^ 2).symm a, (cyclicShiftPerm 11).symm a, a} :
                  Finset (Fin 11)).card = 3 := by decide
            exact h3 i
          have hWj_card : Wj.card = 3 := by
            have h3 : ∀ a : Fin 11,
                ({((cyclicShiftPerm 11) ^ 2).symm a, (cyclicShiftPerm 11).symm a, a} :
                  Finset (Fin 11)).card = 3 := by decide
            exact h3 j
          have hinter := tripleWindow_three_eleven_card_inter_le_one hne hnot.1 hnot.2
          change (Wi ∩ Wj).card ≤ 1 at hinter
          have hunion_card := Finset.card_union_add_card_inter Wi Wj
          have h5 : 5 ≤ bSymbolWeight 3 y := by
            calc
              5 ≤ (Wi ∪ Wj).card := by omega
              _ ≤ bSymbolWeight 3 y := Finset.card_le_card hW_sub
          omega
        rcases hadj with rfl | rfl
        · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          ext k
          by_cases hk : k = i ∨ k = cyclicShiftPerm 11 i
          · have hy1 : y k = 1 := fin_two_eq_one_of_ne_zero ((hy_supp k).mpr hk)
            rw [hy1]
            simp [pairAdj, hk]
          · have hy0 : y k = 0 := not_not.mp (mt (hy_supp k).mp hk)
            simp [pairAdj, hk, hy0]
        · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          ext k
          by_cases hk : k = j ∨ k = cyclicShiftPerm 11 j
          · have hy1 : y k = 1 := fin_two_eq_one_of_ne_zero ((hy_supp k).mpr hk.symm)
            rw [hy1]
            simp [pairAdj, hk]
          · have hy0 : y k = 0 := not_not.mp (mt (hy_supp k).mp (by tauto))
            simp [pairAdj, hk, hy0]
    · rintro (rfl | hy)
      · simp
      · rcases hy with hy₁ | hy₂
        · rcases Finset.mem_image.mp hy₁ with ⟨i, -, rfl⟩
          rw [hsingle_wt i]
          decide
        · rcases Finset.mem_image.mp hy₂ with ⟨i, -, rfl⟩
          rw [hpair_wt i]
  have h0_notMem : (0 : Fin 11 → Fin 2) ∉ S₁ ∪ S₂ := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
      have hwt := congrArg (bSymbolWeight 3) hi
      rw [hsingle_wt i, bSymbolWeight_zero] at hwt
      omega
    · rcases Finset.mem_image.mp h2 with ⟨i, -, hi⟩
      have hwt := congrArg (bSymbolWeight 3) hi
      rw [hpair_wt i, bSymbolWeight_zero] at hwt
      omega
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨j, -, hj⟩
    have hwt := congrArg (bSymbolWeight 3) hj
    rw [hsingle_wt i, hpair_wt j] at hwt
    omega
  rw [hball_eq, Finset.card_insert_of_notMem h0_notMem, Finset.card_union_of_disjoint hdisj12,
    Finset.card_image_of_injective _ hsingle_inj, Finset.card_image_of_injective _ hpair_inj,
    Finset.card_univ, Fintype.card_fin]

end ConcreteWitnesses

end TauCeti
