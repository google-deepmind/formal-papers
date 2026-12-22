module

public import PaperLib.Algebra.Loop.Isotope
public import PaperLib.Algebra.Loop.Extension

/-!
# Loop Varieties, Powers, Middle Bol Loops, and Universal Flexibility

Flexibility, left/right alternativity, the antiautomorphic inverse property (AAIP), left-associated
integer powers (`Loop.zpow`), power-associativity, diassociativity, the four equivalent Moufang
identities (`M1`, `M2`, `N1`, `N2`), middle Bol loops and their equivalence with universal AAIP and
pairwise Moufang characterization, universally flexible (UF) and left/right semi-universally
flexible (SUF) loops with their division and permutation-commutator characterizations, and
separating witnesses on `CommLoop6`, `LeftBolLoop8`, and `OctonionUnitLoop`.

## Main declarations

- `Loop.IsFlexible`, `Loop.IsLeftAlternative`, `Loop.IsRightAlternative`, `Loop.IsAlternative`,
  `Loop.HasAAIP`, `Loop.HasAAIP.mulEquivOp`, `Loop.hasInverseProperty_iff_lip_aaip`,
  `Loop.hasInverseProperty_iff_rip_aaip`: flexibility, alternativity, and two-of-three AAIP/IP laws.
- `Loop.zpow`, `Loop.IsPowerAssociative`, `Loop.IsDiassociative`,
  `Loop.isPowerAssociative_iff_zpow_add`, `Loop.IsDiassociative.isPowerAssociative`,
  `Loop.IsDiassociative.isAlternative`, `Loop.IsDiassociative.isFlexible`,
  `Loop.IsDiassociative.hasInverseProperty`, `Loop.OctonionUnitLoop.isDiassociative`: powers,
  power-associativity, and diassociativity.
- `Loop.isMoufang_iff_M1`, `Loop.isMoufang_iff_M2`, `Loop.isMoufang_iff_N1`,
  `Loop.IsMiddleBol`, `Loop.isMiddleBol_iff_mirror`, `Loop.isMiddleBol_iff_isUniversal_hasAAIP`,
  `Loop.IsMoufang.isMiddleBol`, `Loop.isMoufang_iff_isLeftBol_and_isRightBol`,
  `Loop.isMoufang_iff_isLeftBol_and_isMiddleBol`,
  `Loop.isMoufang_iff_isRightBol_and_isMiddleBol`: Moufang identities and middle Bol loops.
- `Loop.IsUniversallyFlexible`, `Loop.IsLeftSUF`, `Loop.IsRightSUF`, `Loop.IsSUF`,
  `Loop.isUniversallyFlexible_iff_eq`, `Loop.isUniversallyFlexible_iff_commute`,
  `Loop.isLeftSUF_iff_eq`, `Loop.isLeftSUF_iff_commute`, `Loop.isRightSUF_iff_eq`,
  `Loop.isRightSUF_iff_commute`, `Loop.IsMoufang.isUniversallyFlexible`: universal and
  semi-universal flexibility.

## References

* Riley Britten, Michael Kinyon, Kenneth Kunen, J. D. Phillips, *Loops with universal and
  semi-universal flexibility*, arXiv:2312.06061 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Loop

/-! ### Flexibility, Alternativity, and Antiautomorphic Inverse Property -/

section FlexAltAAIP

/-- A loop `L` is flexible if `(x * y) * x = x * (y * x)` for all `x, y : L`. -/
def IsFlexible (L : Type*) [Loop L] : Prop := ∀ x y : L, (x * y) * x = x * (y * x)

/-- A loop `L` is left alternative if `x * (x * y) = (x * x) * y` for all `x, y : L`. -/
def IsLeftAlternative (L : Type*) [Loop L] : Prop := ∀ x y : L, x * (x * y) = (x * x) * y

/-- A loop `L` is right alternative if `(x * y) * y = x * (y * y)` for all `x, y : L`. -/
def IsRightAlternative (L : Type*) [Loop L] : Prop := ∀ x y : L, (x * y) * y = x * (y * y)

/-- A loop `L` is alternative if it is both left alternative and right alternative. -/
def IsAlternative (L : Type*) [Loop L] : Prop := IsLeftAlternative L ∧ IsRightAlternative L

/-- A loop `L` has the antiautomorphic inverse property (AAIP) if
`leftInv (x * y) = leftInv y * leftInv x` for all `x, y : L`. -/
def HasAAIP (L : Type*) [Loop L] : Prop := ∀ x y : L, leftInv (x * y) = leftInv y * leftInv x

variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]

@[simp, grind =] theorem isFlexible_iff :
    IsFlexible L ↔ ∀ x y : L, (x * y) * x = x * (y * x) := Iff.rfl

@[simp, grind =] theorem isLeftAlternative_iff :
    IsLeftAlternative L ↔ ∀ x y : L, x * (x * y) = (x * x) * y := Iff.rfl

@[simp, grind =] theorem isRightAlternative_iff :
    IsRightAlternative L ↔ ∀ x y : L, (x * y) * y = x * (y * y) := Iff.rfl

@[simp, grind =] theorem isAlternative_iff :
    IsAlternative L ↔ IsLeftAlternative L ∧ IsRightAlternative L := Iff.rfl

@[simp, grind =] theorem hasAAIP_iff :
    HasAAIP L ↔ ∀ x y : L, leftInv (x * y) = leftInv y * leftInv x := Iff.rfl

/-- Flexibility in terms of left and right multiplication permutations:
`Commute (Quasigroup.rightMulPerm x) (Quasigroup.leftMulPerm x)` for all `x : L`. -/
theorem isFlexible_iff_commute :
    IsFlexible L ↔ ∀ x : L, Commute (Quasigroup.rightMulPerm x) (Quasigroup.leftMulPerm x) := by
  refine ⟨fun h x ↦ Equiv.ext fun y ↦ (h x y), fun h x y ↦ ?_⟩
  exact Equiv.congr_fun (h x) y

/-- Every flexible loop has two-sided inverses: `1 / x = x \ 1`. -/
theorem IsFlexible.hasTwoSidedInverses (h : IsFlexible L) : HasTwoSidedInverses L := by
  intro x
  apply Quasigroup.mul_right_cancel (x := x)
  rw [leftInv_mul]
  have hf := h x (rightInv x)
  rw [mul_rightInv, one_mul] at hf
  exact Quasigroup.mul_left_cancel (x := x) (by rw [mul_one, ← hf])

/-- Every commutative loop is flexible. -/
theorem IsCommutative.isFlexible (h : IsCommutative L) : IsFlexible L := fun x y ↦ by
  rw [h (x * y) x, h x y]

/-- Every Moufang loop is flexible. -/
theorem IsMoufang.isFlexible (h : IsMoufang L) : IsFlexible L := h.flexible

/-- Every left Bol loop is left alternative. -/
theorem IsLeftBol.isLeftAlternative (h : IsLeftBol L) : IsLeftAlternative L := fun x y ↦ by
  have h1 := h x 1 y
  simpa only [mul_one, one_mul] using h1

/-- Every right Bol loop is right alternative. -/
theorem IsRightBol.isRightAlternative (h : IsRightBol L) : IsRightAlternative L := fun x y ↦ by
  have h1 := h y 1 x
  simpa only [mul_one, one_mul] using h1

/-- Every Moufang loop is alternative. -/
theorem IsMoufang.isAlternative (h : IsMoufang L) : IsAlternative L :=
  ⟨h.isLeftBol.isLeftAlternative, h.isRightBol.isRightAlternative⟩

/-- Flexibility is invariant under loop isomorphism. -/
theorem IsFlexible.of_equiv (h : IsFlexible L₁) (e : L₁ ≃* L₂) : IsFlexible L₂ := by
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  simp only [← map_mul]
  exact congrArg e (h a b)

/-- Left alternativity is invariant under loop isomorphism. -/
theorem IsLeftAlternative.of_equiv (h : IsLeftAlternative L₁) (e : L₁ ≃* L₂) :
    IsLeftAlternative L₂ := by
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  simp only [← map_mul]
  exact congrArg e (h a b)

/-- Right alternativity is invariant under loop isomorphism. -/
theorem IsRightAlternative.of_equiv (h : IsRightAlternative L₁) (e : L₁ ≃* L₂) :
    IsRightAlternative L₂ := by
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  simp only [← map_mul]
  exact congrArg e (h a b)

/-- Alternativity is invariant under loop isomorphism. -/
theorem IsAlternative.of_equiv (h : IsAlternative L₁) (e : L₁ ≃* L₂) : IsAlternative L₂ :=
  ⟨h.1.of_equiv e, h.2.of_equiv e⟩

/-- AAIP is invariant under loop isomorphism. -/
theorem HasAAIP.of_equiv (h : HasAAIP L₁) (e : L₁ ≃* L₂) : HasAAIP L₂ := by
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  have hinv (t : L₁) : leftInv (e t) = e (leftInv t) := (map_leftInv e.toMonoidHom t).symm
  rw [← map_mul, hinv (a * b), hinv a, hinv b, h a b, map_mul]

/-- Flexibility is self-dual under passing to the opposite loop. -/
theorem isFlexible_mulOpposite_iff :
    IsFlexible (MulOpposite L) ↔ IsFlexible L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx.symm
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h u v).symm

/-- Left alternativity on `Lᵒᵖ` is equivalent to right alternativity on `L`. -/
theorem isLeftAlternative_mulOpposite_iff :
    IsLeftAlternative (MulOpposite L) ↔ IsRightAlternative L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h v u)

/-- Right alternativity on `Lᵒᵖ` is equivalent to left alternativity on `L`. -/
theorem isRightAlternative_mulOpposite_iff :
    IsRightAlternative (MulOpposite L) ↔ IsLeftAlternative L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h v u)

/-- Alternativity is self-dual under passing to the opposite loop. -/
theorem isAlternative_mulOpposite_iff :
    IsAlternative (MulOpposite L) ↔ IsAlternative L := by
  simp only [isAlternative_iff, isLeftAlternative_mulOpposite_iff,
    isRightAlternative_mulOpposite_iff, and_comm]

/-- Every AAIP loop has two-sided inverses: `1 / x = x \ 1`. -/
theorem HasAAIP.hasTwoSidedInverses (h : HasAAIP L) : HasTwoSidedInverses L := fun x ↦ by
  have h1 := h x (rightInv x)
  rw [mul_rightInv, leftInv_one, leftInv_rightInv] at h1
  exact (rightInv_eq_iff.mpr h1.symm).symm

/-- Every AAIP loop is canonically isomorphic to its opposite loop via
`x ↦ MulOpposite.op (leftInv x)`. -/
def HasAAIP.mulEquivOp (h : HasAAIP L) : L ≃* MulOpposite L where
  toFun x := MulOpposite.op (leftInv x)
  invFun y := leftInv y.unop
  left_inv x := h.hasTwoSidedInverses.leftInv_leftInv x
  right_inv y := MulOpposite.unop_injective (h.hasTwoSidedInverses.leftInv_leftInv y.unop)
  map_mul' x y := by rw [h x y, MulOpposite.op_mul]

@[simp, grind =] theorem HasAAIP.mulEquivOp_apply (h : HasAAIP L) (x : L) :
    h.mulEquivOp x = MulOpposite.op (leftInv x) := rfl

@[simp, grind =] theorem HasAAIP.mulEquivOp_symm_apply (h : HasAAIP L) (y : MulOpposite L) :
    h.mulEquivOp.symm y = leftInv y.unop := rfl

/-- AAIP is self-dual under passing to the opposite loop. -/
theorem hasAAIP_mulOpposite_iff : HasAAIP (MulOpposite L) ↔ HasAAIP L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h2L := hasTwoSidedInverses_mulOpposite_iff.mp h.hasTwoSidedInverses
    have hxy := congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))
    simp only [← MulOpposite.op_mul, MulOpposite.leftInv_op, MulOpposite.unop_op,
      ← h2L _] at hxy
    exact hxy
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    have h2 := h.hasTwoSidedInverses
    simp only [← MulOpposite.op_mul, MulOpposite.leftInv_op, ← h2 _]
    exact congrArg MulOpposite.op (h v u)

/-- In a loop, LIP and AAIP imply RIP. -/
theorem HasLeftInverseProperty.hasRightInverseProperty_of_hasAAIP
    (hlip : HasLeftInverseProperty L) (haaip : HasAAIP L) : HasRightInverseProperty L := by
  intro x y
  have h2 := hlip.hasTwoSidedInverses
  have h1 := congrArg leftInv (hlip (leftInv x) (leftInv y))
  rw [haaip, haaip, h2.leftInv_leftInv, h2.leftInv_leftInv] at h1
  rwa [h2 x] at h1

/-- In a loop, RIP and AAIP imply LIP. -/
theorem HasRightInverseProperty.hasLeftInverseProperty_of_hasAAIP
    (hrip : HasRightInverseProperty L) (haaip : HasAAIP L) : HasLeftInverseProperty L := by
  intro x y
  have h2 := hrip.hasTwoSidedInverses
  have h1 := congrArg leftInv (hrip (leftInv x) (leftInv y))
  rw [haaip, haaip, rightInv_leftInv, h2.leftInv_leftInv, h2.leftInv_leftInv] at h1
  exact h1

/-- A loop has the inverse property if and only if it has both LIP and AAIP. -/
theorem hasInverseProperty_iff_lip_aaip :
    HasInverseProperty L ↔ HasLeftInverseProperty L ∧ HasAAIP L :=
  ⟨fun h ↦ ⟨h.1, h.leftInv_mul_rev⟩,
   fun ⟨hlip, haaip⟩ ↦ ⟨hlip, hlip.hasRightInverseProperty_of_hasAAIP haaip⟩⟩

/-- A loop has the inverse property if and only if it has both RIP and AAIP. -/
theorem hasInverseProperty_iff_rip_aaip :
    HasInverseProperty L ↔ HasRightInverseProperty L ∧ HasAAIP L :=
  ⟨fun h ↦ ⟨h.2, h.leftInv_mul_rev⟩,
   fun ⟨hrip, haaip⟩ ↦ ⟨hrip.hasLeftInverseProperty_of_hasAAIP haaip, hrip⟩⟩

/-- In an IP loop, left alternativity holds if and only if right alternativity holds. -/
theorem HasInverseProperty.isLeftAlternative_iff_isRightAlternative (h : HasInverseProperty L) :
    IsLeftAlternative L ↔ IsRightAlternative L := by
  have he : L ≃* MulOpposite L := HasAAIP.mulEquivOp h.leftInv_mul_rev
  constructor
  · intro hla
    exact isLeftAlternative_mulOpposite_iff.mp (hla.of_equiv he)
  · intro hra
    exact isRightAlternative_mulOpposite_iff.mp (hra.of_equiv he)

end FlexAltAAIP

/-! ### Integer Powers, Power-Associativity, and Diassociativity -/

section PowersAndAssociativity

/-- Left-associated integer powers `zpow x n = (leftMulPerm x ^ n) 1` in a loop `L`. -/
def zpow {L : Type*} [Loop L] (x : L) (n : ℤ) : L := ((Quasigroup.leftMulPerm x) ^ n) 1

section ZPowLemmas
variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]

theorem zpow_def (x : L) (n : ℤ) : zpow x n = ((Quasigroup.leftMulPerm x) ^ n) 1 := rfl

@[simp, grind =] theorem zpow_zero (x : L) : zpow x 0 = 1 := by
  rw [zpow_def, _root_.zpow_zero, Equiv.Perm.one_apply]

@[simp, grind =] theorem zpow_one (x : L) : zpow x 1 = x := by
  rw [zpow_def, _root_.zpow_one, Quasigroup.leftMulPerm_apply, mul_one]

@[simp, grind =] theorem zpow_neg_one (x : L) : zpow x (-1) = rightInv x := by
  rw [zpow_def, _root_.zpow_neg_one, Equiv.Perm.inv_def, Quasigroup.leftMulPerm_symm_apply]
  exact (rightInv_def x).symm

theorem zpow_add_one (x : L) (n : ℤ) : zpow x (n + 1) = x * zpow x n := by
  rw [zpow_def, add_comm n 1, _root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply,
    Quasigroup.leftMulPerm_apply, zpow_def]

theorem zpow_sub_one (x : L) (n : ℤ) : zpow x (n - 1) = Quasigroup.ldiv x (zpow x n) := by
  rw [zpow_def, sub_eq_add_neg, add_comm n (-1), _root_.zpow_add, _root_.zpow_neg_one,
    Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Quasigroup.leftMulPerm_symm_apply, zpow_def]

@[simp, grind =] theorem map_zpow (f : L₁ →* L₂) (x : L₁) (n : ℤ) :
    f (zpow x n) = zpow (f x) n := by
  induction n using Int.induction_on with
  | zero => simp only [zpow_zero, map_one]
  | succ k ih => rw [zpow_add_one, map_mul, ih, zpow_add_one]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = (-(k : ℤ)) - 1 from rfl, zpow_sub_one, map_ldiv, ih, zpow_sub_one]

end ZPowLemmas

/-- A loop `L` is power-associative if every single-element subloop `subloopClosure {x}` is
associative. -/
def IsPowerAssociative (L : Type*) [Loop L] : Prop :=
  ∀ x : L, ∀ a b c : L,
    a ∈ subloopClosure ({x} : Set L) →
    b ∈ subloopClosure ({x} : Set L) →
    c ∈ subloopClosure ({x} : Set L) →
    (a * b) * c = a * (b * c)

/-- A loop `L` is diassociative if every two-generated subloop `subloopClosure {x, y}` is
associative. -/
def IsDiassociative (L : Type*) [Loop L] : Prop :=
  ∀ x y : L, ∀ a b c : L,
    a ∈ subloopClosure ({x, y} : Set L) →
    b ∈ subloopClosure ({x, y} : Set L) →
    c ∈ subloopClosure ({x, y} : Set L) →
    (a * b) * c = a * (b * c)

variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]

@[simp, grind =] theorem isPowerAssociative_iff :
    IsPowerAssociative L ↔ ∀ x a b c : L,
      a ∈ subloopClosure ({x} : Set L) →
      b ∈ subloopClosure ({x} : Set L) →
      c ∈ subloopClosure ({x} : Set L) →
      (a * b) * c = a * (b * c) := Iff.rfl

@[simp, grind =] theorem isDiassociative_iff :
    IsDiassociative L ↔ ∀ x y a b c : L,
      a ∈ subloopClosure ({x, y} : Set L) →
      b ∈ subloopClosure ({x, y} : Set L) →
      c ∈ subloopClosure ({x, y} : Set L) →
      (a * b) * c = a * (b * c) := Iff.rfl

/-- Every diassociative loop is power-associative. -/
theorem IsDiassociative.isPowerAssociative (h : IsDiassociative L) : IsPowerAssociative L :=
  fun x a b c ha hb hc ↦ by
    have hsub : subloopClosure ({x} : Set L) ⊆ subloopClosure ({x, x} : Set L) :=
      subloopClosure_minimal (isSubloop_subloopClosure _) fun z hz ↦
        subset_subloopClosure ({x, x} : Set L)
          (by rw [Set.mem_singleton_iff] at hz; simp [hz])
    exact h x x a b c (hsub ha) (hsub hb) (hsub hc)

/-- Every element `zpow x n` belongs to `subloopClosure {x}`. -/
theorem zpow_mem_subloopClosure (x : L) (n : ℤ) : zpow x n ∈ subloopClosure ({x} : Set L) := by
  have hS := isSubloop_subloopClosure ({x} : Set L)
  have hx : x ∈ subloopClosure ({x} : Set L) := subset_subloopClosure _ (Set.mem_singleton x)
  induction n using Int.induction_on with
  | zero => simpa only [zpow_zero] using hS.one_mem
  | succ k ih => rw [zpow_add_one]; exact hS.mul_mem hx ih
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -(k : ℤ) - 1 from rfl, zpow_sub_one]
    exact hS.ldiv_mem hx ih

/-- In a power-associative loop, `zpow x m * zpow x n = zpow x (m + n)` for all `m, n : ℤ`. -/
theorem IsPowerAssociative.zpow_add (h : IsPowerAssociative L) (x : L) (m n : ℤ) :
    zpow x m * zpow x n = zpow x (m + n) := by
  have hassoc : ∀ a b c : L,
      a ∈ subloopClosure ({x} : Set L) →
      b ∈ subloopClosure ({x} : Set L) →
      c ∈ subloopClosure ({x} : Set L) →
      (a * b) * c = a * (b * c) := h x
  have hzpow_nonneg : ∀ k : ℕ, ∀ n : ℤ, zpow x (k : ℤ) * zpow x n = zpow x ((k : ℤ) + n) := by
    intro k
    induction k with
    | zero => intro n; simp only [Nat.cast_zero, zpow_zero, one_mul, zero_add]
    | succ k ih =>
      intro n
      have h1 : zpow x ((k + 1 : ℕ) : ℤ) = x * zpow x (k : ℤ) := by
        push_cast; exact zpow_add_one x (k : ℤ)
      have h2 : zpow x (((k + 1 : ℕ) : ℤ) + n) = x * zpow x ((k : ℤ) + n) := by
        push_cast; rw [show (k : ℤ) + 1 + n = (k : ℤ) + n + 1 by omega, zpow_add_one]
      rw [h1, h2, hassoc x (zpow x (k : ℤ)) (zpow x n)
        (subset_subloopClosure _ (Set.mem_singleton x))
        (zpow_mem_subloopClosure x _) (zpow_mem_subloopClosure x _), ih n]
  have hzpow_one_left : ∀ a : ℤ, x * zpow x a = zpow x (1 + a) := by
    intro a; simpa only [zpow_one, Nat.cast_one] using hzpow_nonneg 1 a
  have hzpow_neg : ∀ k : ℕ, ∀ n : ℤ, zpow x (-(k : ℤ)) * zpow x n = zpow x (-(k : ℤ) + n) := by
    intro k
    induction k with
    | zero => intro n; simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_add]
    | succ k ih =>
      intro n
      apply Quasigroup.mul_left_cancel (x := x)
      rw [← hassoc x (zpow x (-((k + 1 : ℕ) : ℤ))) (zpow x n)
        (subset_subloopClosure _ (Set.mem_singleton x))
        (zpow_mem_subloopClosure x _) (zpow_mem_subloopClosure x _)]
      rw [hzpow_one_left, show (1 : ℤ) + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega, ih n]
      rw [hzpow_one_left]
      congr 1; omega
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hzpow_nonneg k n
  · exact hzpow_neg k n

/-- A loop `L` is power-associative if and only if `zpow x m * zpow x n = zpow x (m + n)`
for all `x : L` and `m, n : ℤ`. -/
theorem isPowerAssociative_iff_zpow_add :
    IsPowerAssociative L ↔ ∀ x : L, ∀ m n : ℤ, zpow x m * zpow x n = zpow x (m + n) := by
  refine ⟨fun h ↦ h.zpow_add, fun h x ↦ ?_⟩
  let S : Set L := {z : L | ∃ n : ℤ, z = zpow x n}
  have hS : IsSubloop S := by
    refine ⟨⟨0, (zpow_zero x).symm⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨m + n, h x m n⟩
    · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨n - m, Quasigroup.ldiv_eq_iff.mpr ?_⟩
      rw [h x m (n - m), add_sub_cancel]
    · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨m - n, Quasigroup.rdiv_eq_iff.mpr ?_⟩
      rw [h x (m - n) n, sub_add_cancel]
  have hxS : ({x} : Set L) ⊆ S := fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, (zpow_one x).symm⟩
  have hsub := subloopClosure_minimal hS hxS
  intro a b c ha hb hc
  obtain ⟨m, rfl⟩ := hsub ha
  obtain ⟨n, rfl⟩ := hsub hb
  obtain ⟨k, rfl⟩ := hsub hc
  rw [h x m n, h x (m + n) k, h x n k, h x m (n + k), add_assoc]

/-- Every diassociative loop has two-sided inverses and the inverse property. -/
theorem IsDiassociative.hasInverseProperty (h : IsDiassociative L) : HasInverseProperty L := by
  have hcl : ∀ x y : L, x ∈ subloopClosure ({x, y} : Set L) ∧
      y ∈ subloopClosure ({x, y} : Set L) ∧
      leftInv x ∈ subloopClosure ({x, y} : Set L) ∧
      rightInv x ∈ subloopClosure ({x, y} : Set L) := fun x y ↦
    let S := isSubloop_subloopClosure ({x, y} : Set L)
    let hx := subset_subloopClosure ({x, y} : Set L) (Set.mem_insert x {y})
    let hy := subset_subloopClosure ({x, y} : Set L) (Set.mem_insert_of_mem x (Set.mem_singleton y))
    ⟨hx, hy, S.rdiv_mem S.one_mem hx, S.ldiv_mem hx S.one_mem⟩
  have h2 : HasTwoSidedInverses L := fun x ↦ by
    obtain ⟨hx, _, hl, hr⟩ := hcl x x
    calc leftInv x = leftInv x * (x * rightInv x) := by rw [mul_rightInv, mul_one]
      _ = (leftInv x * x) * rightInv x := (h x x (leftInv x) x (rightInv x) hl hx hr).symm
      _ = rightInv x := by rw [leftInv_mul, one_mul]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨hx, hy, hl, _⟩ := hcl x y
    rw [← h x y (leftInv x) x y hl hx hy, leftInv_mul, one_mul]
  · obtain ⟨hx, hy, _, hr⟩ := hcl x y
    rw [h x y y x (rightInv x) hy hx hr, mul_rightInv, mul_one]

/-- Every diassociative loop is alternative. -/
theorem IsDiassociative.isAlternative (h : IsDiassociative L) : IsAlternative L := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hx := subset_subloopClosure ({x, y} : Set L) (Set.mem_insert x {y})
    have hy := subset_subloopClosure ({x, y} : Set L)
      (Set.mem_insert_of_mem x (Set.mem_singleton y))
    exact (h x y x x y hx hx hy).symm
  · have hx := subset_subloopClosure ({x, y} : Set L) (Set.mem_insert x {y})
    have hy := subset_subloopClosure ({x, y} : Set L)
      (Set.mem_insert_of_mem x (Set.mem_singleton y))
    exact h x y x y y hx hy hy

/-- Every diassociative loop is flexible. -/
theorem IsDiassociative.isFlexible (h : IsDiassociative L) : IsFlexible L := fun x y ↦ by
  have hx := subset_subloopClosure ({x, y} : Set L) (Set.mem_insert x {y})
  have hy := subset_subloopClosure ({x, y} : Set L) (Set.mem_insert_of_mem x (Set.mem_singleton y))
  exact h x y x y x hx hy hx

/-- Diassociativity is invariant under loop isomorphism. -/
theorem IsDiassociative.of_equiv (h : IsDiassociative L₁) (e : L₁ ≃* L₂) :
    IsDiassociative L₂ := by
  intro x y a b c ha hb hc
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  obtain ⟨c', rfl⟩ := e.surjective c
  have hpre : ∀ u : L₁, e u ∈ subloopClosure ({e x', e y'} : Set L₂) →
      u ∈ subloopClosure ({x', y'} : Set L₁) := fun u hu ↦ by
    let T : Set L₂ := e '' subloopClosure ({x', y'} : Set L₁)
    have hS := isSubloop_subloopClosure ({x', y'} : Set L₁)
    have hT : IsSubloop T := by
      refine ⟨⟨1, hS.one_mem, map_one e⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, hS.mul_mem hp hq, map_mul e p q⟩
      · rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨Quasigroup.ldiv p q, hS.ldiv_mem hp hq, map_ldiv e.toMonoidHom p q⟩
      · rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨Quasigroup.rdiv p q, hS.rdiv_mem hp hq, map_rdiv e.toMonoidHom p q⟩
    have hsub : ({e x', e y'} : Set L₂) ⊆ T := by
      rintro z (rfl | rfl)
      · exact ⟨x', subset_subloopClosure _ (Set.mem_insert x' _), rfl⟩
      · exact ⟨y', subset_subloopClosure _ (Set.mem_insert_of_mem x' (Set.mem_singleton y')), rfl⟩
    obtain ⟨w, hw, hew⟩ := subloopClosure_minimal hT hsub hu
    exact e.injective hew ▸ hw
  simp only [← map_mul]
  exact congrArg e (h x' y' a' b' c' (hpre a' ha) (hpre b' hb) (hpre c' hc))

/-- The octonion unit loop `OctonionUnitLoop` is diassociative. -/
theorem OctonionUnitLoop.isDiassociative : IsDiassociative OctonionUnitLoop :=
  fun x y _ _ _ ha hb hc ↦ OctonionUnitLoop.mul_assoc_of_two_gen x y ha hb hc

end PowersAndAssociativity

/-! ### Four Moufang Identities and Middle Bol Loops -/

section MoufangAndMiddleBol
variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]

private theorem ldiv_eq_leftInv_mul {a b : L} (hlip : HasLeftInverseProperty L) :
    Quasigroup.ldiv a b = leftInv a * b := by
  refine Quasigroup.ldiv_eq_iff.mpr ?_
  have h2 := hlip.hasTwoSidedInverses
  have h1 := hlip (leftInv a) b
  rwa [h2.leftInv_leftInv] at h1

private theorem rdiv_eq_mul_rightInv {a b : L} (hrip : HasRightInverseProperty L) :
    Quasigroup.rdiv a b = a * rightInv b := by
  refine Quasigroup.rdiv_eq_iff.mpr ?_
  have h2 := hrip.hasTwoSidedInverses
  have h1 := hrip (rightInv b) a
  rwa [← h2 (rightInv b), leftInv_rightInv] at h1

/-- Moufang identity `M1`: `(x * (y * z)) * x = (x * y) * (z * x)` is equivalent to
`IsMoufang L` (`N2`). -/
theorem isMoufang_iff_M1 :
    IsMoufang L ↔ ∀ x y z : L, (x * (y * z)) * x = (x * y) * (z * x) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hip := h.hasInverseProperty
    have hl_cancel : ∀ u v : L, u * (leftInv u * v) = v := fun u v ↦ by
      have h' := hip.1 (leftInv u) v
      rwa [hip.leftInv_leftInv] at h'
    have hr_cancel : ∀ u v : L, (u * leftInv v) * v = u := fun u v ↦ by
      have h' := hip.2 (leftInv v) u
      rwa [← hip.leftInv_eq_rightInv, hip.leftInv_leftInv] at h'
    have hzy : (y * z) * leftInv z = y := by
      simpa only [← hip.leftInv_eq_rightInv z] using hip.2 z y
    have hsub : ((x * (y * z)) * x) * leftInv (z * x) = x * y := by
      rw [hip.leftInv_mul_rev, ← h x (y * z) (leftInv x * leftInv z), hl_cancel, hzy]
    have hfinal := congrArg (· * (z * x)) hsub
    rwa [hr_cancel] at hfinal
  · have hflex : IsFlexible L := fun a b ↦ by
      simpa only [one_mul, mul_one] using h a 1 b
    have h2 := hflex.hasTwoSidedInverses
    have hxl : ∀ a w : L, a * (leftInv a * w) = w := fun a w ↦ by
      have h1 := h a (leftInv a) w
      have h11 : a * (leftInv a * w) * a = (a * leftInv a) * (w * a) := h1
      rw [h2.mul_leftInv, one_mul] at h11
      exact Quasigroup.mul_right_cancel (x := a) h11
    have hxr : ∀ a w : L, (w * leftInv a) * a = w := fun a w ↦ by
      have h1 := h a w (leftInv a)
      have h11 : (a * (w * leftInv a)) * a = (a * w) * (leftInv a * a) := h1
      rw [leftInv_mul, mul_one, hflex] at h11
      exact Quasigroup.mul_left_cancel (x := a) h11
    have hrip : HasRightInverseProperty L := fun a w ↦ by
      rw [← h2 a]
      have h1 := hxr (leftInv a) w
      rwa [h2.leftInv_leftInv] at h1
    have hlip : HasLeftInverseProperty L := fun a w ↦ by
      have h1 := hxl (leftInv a) w
      rwa [h2.leftInv_leftInv] at h1
    have hip : HasInverseProperty L := ⟨hlip, hrip⟩
    have hm : x * (y * x) = (x * (y * (x * z))) * leftInv z := by
      have h1 : x * (y * x) = x * (((y * (x * z)) * leftInv (x * z)) * x) := by
        rw [h2 (x * z), hip.2 (x * z) y]
      rw [h1, hip.leftInv_mul_rev, ← hflex x _, h x (y * (x * z)) (leftInv z * leftInv x),
        hxr x (leftInv z)]
    have hmz := congrArg (· * z) hm
    rw [← hflex x y, hxr z (x * (y * (x * z)))] at hmz
    exact hmz.symm

/-- Moufang identity `M2`: `x * ((y * z) * x) = (x * y) * (z * x)` is equivalent to
`IsMoufang L`. -/
theorem isMoufang_iff_M2 :
    IsMoufang L ↔ ∀ x y z : L, x * ((y * z) * x) = (x * y) * (z * x) := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · rw [← h.flexible x (y * z)]
    exact isMoufang_iff_M1.mp h x y z
  · have hflex : IsFlexible L := fun a b ↦ by
      have h1 := h a b 1
      simpa only [mul_one, one_mul] using h1.symm
    refine isMoufang_iff_M1.mpr fun x y z ↦ ?_
    rw [hflex x (y * z)]
    exact h x y z

/-- Moufang identity `N1`: `((x * y) * z) * y = x * (y * (z * y))` is equivalent to
`IsMoufang L`. -/
theorem isMoufang_iff_N1 :
    IsMoufang L ↔ ∀ x y z : L, ((x * y) * z) * y = x * (y * (z * y)) := by
  rw [← isMoufang_mulOpposite_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop
      (h (MulOpposite.op y) (MulOpposite.op z) (MulOpposite.op x))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨w, rfl⟩ := MulOpposite.op_surjective z
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h w u v)

end MoufangAndMiddleBol

section MiddleBolProps

/-- A loop `L` is a middle Bol loop if `x * ((y * z) \ x) = (x / z) * (y \ x)` for all
`x, y, z : L`. -/
def IsMiddleBol (L : Type*) [Loop L] : Prop :=
  ∀ x y z : L, x * Quasigroup.ldiv (y * z) x = Quasigroup.rdiv x z * Quasigroup.ldiv y x

variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]

@[simp, grind =] theorem isMiddleBol_iff :
    IsMiddleBol L ↔
      ∀ x y z : L, x * Quasigroup.ldiv (y * z) x = Quasigroup.rdiv x z * Quasigroup.ldiv y x :=
  Iff.rfl

/-- Mirror characterization of middle Bol loops:
`(x / (y * z)) * x = (x / z) * (y \ x)` for all `x, y, z : L`. -/
theorem isMiddleBol_iff_mirror :
    IsMiddleBol L ↔
      ∀ x y z : L, Quasigroup.rdiv x (y * z) * x = Quasigroup.rdiv x z * Quasigroup.ldiv y x := by
  have hmid : ∀ x w : L, (∀ u v : L, u * Quasigroup.ldiv (1 * v) u =
      Quasigroup.rdiv u v * Quasigroup.ldiv 1 u) →
      x * Quasigroup.ldiv w x = Quasigroup.rdiv x w * x := fun x w h ↦ by
    simpa only [one_mul, one_ldiv] using h x w
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hflex := hmid x (y * z) (fun u v ↦ h u 1 v)
    rw [← hflex]
    exact h x y z
  · have hflex : ∀ u w : L, Quasigroup.rdiv u w * u = u * Quasigroup.ldiv w u := fun u w ↦ by
      simpa only [mul_one, rdiv_one] using h u w 1
    rw [← hflex x (y * z)]
    exact h x y z

/-- The middle Bol property is self-dual under passing to the opposite loop. -/
theorem isMiddleBol_mulOpposite_iff : IsMiddleBol (MulOpposite L) ↔ IsMiddleBol L := by
  rw [isMiddleBol_iff_mirror]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop
      (h (MulOpposite.op x) (MulOpposite.op z) (MulOpposite.op y))
    simp only [← MulOpposite.op_mul, MulOpposite.op_ldiv, MulOpposite.op_rdiv,
      MulOpposite.unop_op] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨w, rfl⟩ := MulOpposite.op_surjective z
    simp only [← MulOpposite.op_mul, MulOpposite.op_ldiv, MulOpposite.op_rdiv]
    exact congrArg MulOpposite.op (h u w v)

/-- The middle Bol property is invariant under loop isomorphism. -/
theorem IsMiddleBol.of_equiv (h : IsMiddleBol L₁) (e : L₁ ≃* L₂) : IsMiddleBol L₂ := by
  intro x y z
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  obtain ⟨c, rfl⟩ := e.surjective z
  change e.toMonoidHom a * Quasigroup.ldiv (e.toMonoidHom b * e.toMonoidHom c) (e.toMonoidHom a) =
    Quasigroup.rdiv (e.toMonoidHom a) (e.toMonoidHom c) *
      Quasigroup.ldiv (e.toMonoidHom b) (e.toMonoidHom a)
  simp only [← map_mul, ← map_ldiv, ← map_rdiv]
  exact congrArg e (h a b c)

/-- A loop is middle Bol if and only if it is universally AAIP. -/
theorem isMiddleBol_iff_isUniversal_hasAAIP :
    IsMiddleBol L ↔ IsUniversal (fun Q _ ↦ HasAAIP Q) L := by
  refine ⟨fun h u v x y ↦ ?_, fun h v x z ↦ ?_⟩
  · let A : L := v * u
    have hmirror := isMiddleBol_iff_mirror.mp h
    have h_inv_eq : ∀ w : PrincipalIsotope u v,
        leftInv w = rightInv w ∧ (leftInv w).val = A * Quasigroup.ldiv w.val A := fun w ↦ by
      have h1 : Quasigroup.rdiv A (Quasigroup.ldiv v w.val) * u =
          A * Quasigroup.ldiv w.val A := by
        have hmid1 := h A v (Quasigroup.ldiv v w.val)
        rw [Quasigroup.mul_ldiv_cancel] at hmid1
        have hvA : Quasigroup.ldiv v A = u := Quasigroup.ldiv_mul_cancel v u
        rw [hvA] at hmid1
        exact hmid1.symm
      have h2 : v * Quasigroup.ldiv (Quasigroup.rdiv w.val u) A =
          A * Quasigroup.ldiv w.val A := by
        have hmid2 := hmirror A (Quasigroup.rdiv w.val u) u
        rw [Quasigroup.rdiv_mul_cancel] at hmid2
        have huA : Quasigroup.rdiv A u = v := Quasigroup.mul_rdiv_cancel v u
        rw [huA] at hmid2
        exact hmid2.symm.trans (by simpa only [one_mul, one_ldiv] using (h A 1 w.val).symm)
      refine ⟨PrincipalIsotope.ext ?_, ?_⟩
      · simpa only [PrincipalIsotope.leftInv_val, PrincipalIsotope.rightInv_val] using
          h1.trans h2.symm
      · simpa only [PrincipalIsotope.leftInv_val] using h1
    apply PrincipalIsotope.ext
    rw [(h_inv_eq (x * y)).2, PrincipalIsotope.mul_val, PrincipalIsotope.mul_val]
    have hy_eq : Quasigroup.rdiv (leftInv y).val u =
        Quasigroup.rdiv A (Quasigroup.ldiv v y.val) := by
      rw [PrincipalIsotope.leftInv_val, Quasigroup.mul_rdiv_cancel]
    have hx_eq : Quasigroup.ldiv v (leftInv x).val =
        Quasigroup.ldiv (Quasigroup.rdiv x.val u) A := by
      rw [(h_inv_eq x).1, PrincipalIsotope.rightInv_val, Quasigroup.ldiv_mul_cancel]
    rw [hy_eq, hx_eq]
    exact h A (Quasigroup.rdiv x.val u) (Quasigroup.ldiv v y.val)
  · have haaip := h 1 v
    have h2 := haaip.hasTwoSidedInverses
    have hinv_eq : ∀ w : L, Quasigroup.rdiv v (Quasigroup.ldiv v w) = v * Quasigroup.ldiv w v :=
      fun w ↦ by
        have hw := congrArg Quasigroup.Isotope.val (h2 ⟨w⟩)
        simpa only [PrincipalIsotope.leftInv_val, PrincipalIsotope.rightInv_val, rdiv_one,
          mul_one] using hw
    have haa := congrArg Quasigroup.Isotope.val (haaip ⟨x⟩ ⟨v * z⟩)
    simp only [PrincipalIsotope.mul_val, PrincipalIsotope.leftInv_val, rdiv_one, mul_one,
      Quasigroup.ldiv_mul_cancel] at haa
    rw [hinv_eq (x * z), hinv_eq x, Quasigroup.ldiv_mul_cancel] at haa
    exact haa

/-- Every Moufang loop is a middle Bol loop. -/
theorem IsMoufang.isMiddleBol (h : IsMoufang L) : IsMiddleBol L := by
  intro x y z
  have hip := h.hasInverseProperty
  rw [ldiv_eq_leftInv_mul hip.1, hip.leftInv_mul_rev, rdiv_eq_mul_rightInv hip.2,
    ldiv_eq_leftInv_mul hip.1, ← hip.leftInv_eq_rightInv z]
  exact isMoufang_iff_M2.mp h x (leftInv z) (leftInv y)

/-- A loop is Moufang if and only if it is both left Bol and right Bol. -/
theorem isMoufang_iff_isLeftBol_and_isRightBol :
    IsMoufang L ↔ IsLeftBol L ∧ IsRightBol L := by
  refine ⟨fun h ↦ ⟨h.isLeftBol, h.isRightBol⟩, fun ⟨hlb, hrb⟩ ↦ ?_⟩
  have hlip := hlb.hasLeftInverseProperty
  have hrip : HasRightInverseProperty L := fun x y ↦ by
    have h1 := hrb x (rightInv x) y
    rw [mul_rightInv, one_mul] at h1
    exact Quasigroup.mul_right_cancel (x := x) h1
  have hip : HasInverseProperty L := ⟨hlip, hrip⟩
  have hflex : IsFlexible L := fun x y ↦ by
    have h3 : y * x = leftInv x * ((x * y) * x) := by
      have hrb1 := hrb x y (leftInv x)
      simpa only [leftInv_mul, one_mul] using hrb1
    have h4 := congrArg (x * ·) h3
    have hl : x * (leftInv x * ((x * y) * x)) = (x * y) * x := by
      have hl' := hip.1 (leftInv x) ((x * y) * x)
      rwa [hip.hasTwoSidedInverses.leftInv_leftInv] at hl'
    exact (h4.trans hl).symm
  intro x y z
  rw [hflex x y]
  exact hlb x y z

/-- Every middle Bol loop has the antiautomorphic inverse property. -/
theorem IsMiddleBol.hasAAIP (h : IsMiddleBol L) : HasAAIP L :=
  (isMiddleBol_iff_isUniversal_hasAAIP.mp h 1 1).of_equiv PrincipalIsotope.equivSelfOneOne

/-- A loop is Moufang if and only if it is both left Bol and middle Bol. -/
theorem isMoufang_iff_isLeftBol_and_isMiddleBol :
    IsMoufang L ↔ IsLeftBol L ∧ IsMiddleBol L := by
  refine ⟨fun h ↦ ⟨h.isLeftBol, h.isMiddleBol⟩, fun ⟨hlb, hmb⟩ ↦ ?_⟩
  have hip : HasInverseProperty L :=
    hasInverseProperty_iff_lip_aaip.mpr ⟨hlb.hasLeftInverseProperty, hmb.hasAAIP⟩
  have hflex : IsFlexible L := fun x y ↦ by
    have hm := hmb x 1 (leftInv y)
    rw [one_mul, ldiv_eq_leftInv_mul hip.1, hip.leftInv_leftInv, one_ldiv,
      rdiv_eq_mul_rightInv hip.2, ← hip.leftInv_eq_rightInv, hip.leftInv_leftInv] at hm
    exact hm.symm
  intro x y z
  rw [hflex x y]
  exact hlb x y z

/-- A loop is Moufang if and only if it is both right Bol and middle Bol. -/
theorem isMoufang_iff_isRightBol_and_isMiddleBol :
    IsMoufang L ↔ IsRightBol L ∧ IsMiddleBol L := by
  rw [← isMoufang_mulOpposite_iff, isMoufang_iff_isLeftBol_and_isMiddleBol,
    isLeftBol_mulOpposite_iff, isMiddleBol_mulOpposite_iff]

end MiddleBolProps

/-! ### Universal and Semi-Universal Flexibility -/

section UniversalFlexibility

/-- A loop `L` is universally flexible (UF) if every principal isotope of `L` is flexible. -/
def IsUniversallyFlexible (L : Type*) [Loop L] : Prop :=
  IsUniversal (fun Q _ ↦ IsFlexible Q) L

/-- A loop `L` is left semi-universally flexible (left SUF) if every left isotope
`PrincipalIsotope a 1` is flexible. -/
def IsLeftSUF (L : Type*) [Loop L] : Prop :=
  IsLeftSemiUniversal (fun Q _ ↦ IsFlexible Q) L

/-- A loop `L` is right semi-universally flexible (right SUF) if every right isotope
`PrincipalIsotope 1 b` is flexible. -/
def IsRightSUF (L : Type*) [Loop L] : Prop :=
  IsRightSemiUniversal (fun Q _ ↦ IsFlexible Q) L

/-- A loop `L` is semi-universally flexible (SUF) if it is both left SUF and right SUF. -/
def IsSUF (L : Type*) [Loop L] : Prop :=
  IsSemiUniversal (fun Q _ ↦ IsFlexible Q) L

variable {L L₁ L₂ : Type*} [Loop L] [Loop L₁] [Loop L₂]

@[simp, grind =] theorem isUniversallyFlexible_iff :
    IsUniversallyFlexible L ↔ ∀ u v : L, IsFlexible (PrincipalIsotope u v) := Iff.rfl

@[simp, grind =] theorem isLeftSUF_iff :
    IsLeftSUF L ↔ ∀ u : L, IsFlexible (PrincipalIsotope u (1 : L)) := Iff.rfl

@[simp, grind =] theorem isRightSUF_iff :
    IsRightSUF L ↔ ∀ v : L, IsFlexible (PrincipalIsotope (1 : L) v) := Iff.rfl

@[simp, grind =] theorem isSUF_iff :
    IsSUF L ↔ IsLeftSUF L ∧ IsRightSUF L := Iff.rfl

theorem IsUniversallyFlexible.isFlexible (h : IsUniversallyFlexible L) : IsFlexible L :=
  IsUniversal.self (P := fun Q _ ↦ IsFlexible Q) (fun e hQ ↦ hQ.of_equiv e) h

theorem IsUniversallyFlexible.isSUF (h : IsUniversallyFlexible L) : IsSUF L :=
  IsUniversal.isSemiUniversal (P := fun Q _ ↦ IsFlexible Q) h

theorem IsLeftSUF.isFlexible (h : IsLeftSUF L) : IsFlexible L :=
  IsLeftSemiUniversal.self (P := fun Q _ ↦ IsFlexible Q) (fun e hQ ↦ hQ.of_equiv e) h

theorem IsRightSUF.isFlexible (h : IsRightSUF L) : IsFlexible L :=
  IsRightSemiUniversal.self (P := fun Q _ ↦ IsFlexible Q) (fun e hQ ↦ hQ.of_equiv e) h

theorem IsSUF.isLeftSUF (h : IsSUF L) : IsLeftSUF L := h.1

theorem IsSUF.isRightSUF (h : IsSUF L) : IsRightSUF L := h.2

theorem IsSUF.isFlexible (h : IsSUF L) : IsFlexible L := h.isLeftSUF.isFlexible

/-- A loop `L` is universally flexible if and only if
`(x / u) * (v \ ((y / u) * (v \ x))) = (((x / u) * (v \ y)) / u) * (v \ x)`
for all `u, v, x, y : L`. -/
theorem isUniversallyFlexible_iff_eq :
    IsUniversallyFlexible L ↔ ∀ u v x y : L,
      Quasigroup.rdiv x u * Quasigroup.ldiv v (Quasigroup.rdiv y u * Quasigroup.ldiv v x) =
        Quasigroup.rdiv (Quasigroup.rdiv x u * Quasigroup.ldiv v y) u * Quasigroup.ldiv v x := by
  refine ⟨fun h u v x y ↦ ?_, fun h u v x y ↦ ?_⟩
  · simpa only [PrincipalIsotope.mul_val] using
      (congrArg Quasigroup.Isotope.val (h u v ⟨x⟩ ⟨y⟩)).symm
  · exact PrincipalIsotope.ext
      (by simpa only [PrincipalIsotope.mul_val] using (h u v x.val y.val).symm)

/-- Permutation commutator characterization of universal flexibility:
`R(v \ x) * R(u)⁻¹` commutes with `L(x / u) * L(v)⁻¹` for all `u, v, x : L`. -/
theorem isUniversallyFlexible_iff_commute :
    IsUniversallyFlexible L ↔ ∀ u v x : L,
      Commute (Quasigroup.rightMulPerm (Quasigroup.ldiv v x) * (Quasigroup.rightMulPerm u).symm)
        (Quasigroup.leftMulPerm (Quasigroup.rdiv x u) * (Quasigroup.leftMulPerm v).symm) := by
  rw [isUniversallyFlexible_iff_eq]
  refine ⟨fun h u v x ↦ Equiv.ext fun y ↦ ?_, fun h u v x y ↦ ?_⟩
  · simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
      Quasigroup.leftMulPerm_symm_apply, Quasigroup.rightMulPerm_apply,
      Quasigroup.rightMulPerm_symm_apply] using (h u v x y).symm
  · simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
      Quasigroup.leftMulPerm_symm_apply, Quasigroup.rightMulPerm_apply,
      Quasigroup.rightMulPerm_symm_apply] using (Equiv.congr_fun (h u v x) y).symm

/-- A loop `L` is left semi-universally flexible if and only if
`(x / u) * ((y / u) * x) = (((x / u) * y) / u) * x` for all `u, x, y : L`. -/
theorem isLeftSUF_iff_eq :
    IsLeftSUF L ↔ ∀ u x y : L,
      Quasigroup.rdiv x u * (Quasigroup.rdiv y u * x) =
        Quasigroup.rdiv (Quasigroup.rdiv x u * y) u * x := by
  refine ⟨fun h u x y ↦ ?_, fun h u x y ↦ ?_⟩
  · simpa only [PrincipalIsotope.mul_val, one_ldiv] using
      (congrArg Quasigroup.Isotope.val (h u ⟨x⟩ ⟨y⟩)).symm
  · exact PrincipalIsotope.ext
      (by simpa only [PrincipalIsotope.mul_val, one_ldiv] using (h u x.val y.val).symm)

/-- Permutation commutator characterization of left semi-universal flexibility:
`R(x) * R(u)⁻¹` commutes with `L(x / u)` for all `u, x : L`. -/
theorem isLeftSUF_iff_commute :
    IsLeftSUF L ↔ ∀ u x : L,
      Commute (Quasigroup.rightMulPerm x * (Quasigroup.rightMulPerm u).symm)
        (Quasigroup.leftMulPerm (Quasigroup.rdiv x u)) := by
  rw [isLeftSUF_iff_eq]
  refine ⟨fun h u x ↦ Equiv.ext fun y ↦ ?_, fun h u x y ↦ ?_⟩
  · simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
      Quasigroup.rightMulPerm_apply, Quasigroup.rightMulPerm_symm_apply] using (h u x y).symm
  · simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
      Quasigroup.rightMulPerm_apply, Quasigroup.rightMulPerm_symm_apply] using
      (Equiv.congr_fun (h u x) y).symm

/-- A loop `L` is right semi-universally flexible if and only if
`x * (v \ (y * (v \ x))) = (x * (v \ y)) * (v \ x)` for all `v, x, y : L`. -/
theorem isRightSUF_iff_eq :
    IsRightSUF L ↔ ∀ v x y : L,
      x * Quasigroup.ldiv v (y * Quasigroup.ldiv v x) =
        (x * Quasigroup.ldiv v y) * Quasigroup.ldiv v x := by
  refine ⟨fun h v x y ↦ ?_, fun h v x y ↦ ?_⟩
  · simpa only [PrincipalIsotope.mul_val, rdiv_one] using
      (congrArg Quasigroup.Isotope.val (h v ⟨x⟩ ⟨y⟩)).symm
  · exact PrincipalIsotope.ext
      (by simpa only [PrincipalIsotope.mul_val, rdiv_one] using (h v x.val y.val).symm)

/-- Permutation commutator characterization of right semi-universal flexibility:
`R(v \ x)` commutes with `L(x) * L(v)⁻¹` for all `v, x : L`. -/
theorem isRightSUF_iff_commute :
    IsRightSUF L ↔ ∀ v x : L,
      Commute (Quasigroup.rightMulPerm (Quasigroup.ldiv v x))
        (Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm v).symm) := by
  rw [isRightSUF_iff_eq]
  refine ⟨fun h v x ↦ Equiv.ext fun y ↦ ?_, fun h v x y ↦ ?_⟩
  · simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
      Quasigroup.leftMulPerm_symm_apply, Quasigroup.rightMulPerm_apply] using (h v x y).symm
  · simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
      Quasigroup.leftMulPerm_symm_apply, Quasigroup.rightMulPerm_apply] using
      (Equiv.congr_fun (h v x) y).symm

/-- Left SUF on `Lᵒᵖ` is equivalent to right SUF on `L`. -/
theorem isLeftSUF_mulOpposite_iff : IsLeftSUF (MulOpposite L) ↔ IsRightSUF L := by
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · exact isFlexible_mulOpposite_iff.mp
      ((h (MulOpposite.op b)).of_equiv (PrincipalIsotope.mulOppositeRightEquiv b).symm)
  · obtain ⟨b, rfl⟩ := MulOpposite.op_surjective a
    exact (isFlexible_mulOpposite_iff.mpr (h b)).of_equiv
      (PrincipalIsotope.mulOppositeRightEquiv b)

/-- Right SUF on `Lᵒᵖ` is equivalent to left SUF on `L`. -/
theorem isRightSUF_mulOpposite_iff : IsRightSUF (MulOpposite L) ↔ IsLeftSUF L := by
  rw [← isLeftSUF_mulOpposite_iff (L := MulOpposite L)]
  rw [isLeftSUF_iff_eq, isLeftSUF_iff_eq]
  refine ⟨fun h u x y ↦ ?_, fun h u x y ↦ ?_⟩
  · have hx := congrArg (fun t ↦ MulOpposite.unop t.unop)
      (h (MulOpposite.op (MulOpposite.op u)) (MulOpposite.op (MulOpposite.op x))
        (MulOpposite.op (MulOpposite.op y)))
    simpa only [MulOpposite.op_rdiv, MulOpposite.op_ldiv, ← MulOpposite.op_mul,
      MulOpposite.unop_op] using hx
  · obtain ⟨u', rfl⟩ := MulOpposite.op_surjective u
    obtain ⟨u'', rfl⟩ := MulOpposite.op_surjective u'
    obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨x'', rfl⟩ := MulOpposite.op_surjective x'
    obtain ⟨y', rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨y'', rfl⟩ := MulOpposite.op_surjective y'
    simpa only [MulOpposite.op_rdiv, MulOpposite.op_ldiv, ← MulOpposite.op_mul] using
      congrArg (fun t ↦ MulOpposite.op (MulOpposite.op t)) (h u'' x'' y'')

/-- Semi-universal flexibility is self-dual under passing to the opposite loop. -/
theorem isSUF_mulOpposite_iff : IsSUF (MulOpposite L) ↔ IsSUF L := by
  simp only [isSUF_iff, isLeftSUF_mulOpposite_iff, isRightSUF_mulOpposite_iff, and_comm]

/-- Universal flexibility is self-dual under passing to the opposite loop. -/
theorem isUniversallyFlexible_mulOpposite_iff :
    IsUniversallyFlexible (MulOpposite L) ↔ IsUniversallyFlexible L := by
  rw [isUniversallyFlexible_iff_eq, isUniversallyFlexible_iff_eq]
  refine ⟨fun h u v x y ↦ ?_, fun h u v x y ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop
      (h (MulOpposite.op v) (MulOpposite.op u) (MulOpposite.op x) (MulOpposite.op y))
    simp only [MulOpposite.op_rdiv, MulOpposite.op_ldiv, ← MulOpposite.op_mul,
      MulOpposite.unop_op] at hx
    exact hx.symm
  · obtain ⟨u', rfl⟩ := MulOpposite.op_surjective u
    obtain ⟨v', rfl⟩ := MulOpposite.op_surjective v
    obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨y', rfl⟩ := MulOpposite.op_surjective y
    simp only [MulOpposite.op_rdiv, MulOpposite.op_ldiv, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h v' u' x' y').symm

/-- Universal flexibility is invariant under loop isomorphism. -/
theorem IsUniversallyFlexible.of_equiv (h : IsUniversallyFlexible L₁) (e : L₁ ≃* L₂) :
    IsUniversallyFlexible L₂ := by
  rw [isUniversallyFlexible_iff_eq] at h ⊢
  intro u v x y
  obtain ⟨u', rfl⟩ := e.surjective u
  obtain ⟨v', rfl⟩ := e.surjective v
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  change Quasigroup.rdiv (e.toMonoidHom x') (e.toMonoidHom u') *
      Quasigroup.ldiv (e.toMonoidHom v')
        (Quasigroup.rdiv (e.toMonoidHom y') (e.toMonoidHom u') *
          Quasigroup.ldiv (e.toMonoidHom v') (e.toMonoidHom x')) =
    Quasigroup.rdiv (Quasigroup.rdiv (e.toMonoidHom x') (e.toMonoidHom u') *
      Quasigroup.ldiv (e.toMonoidHom v') (e.toMonoidHom y')) (e.toMonoidHom u') *
      Quasigroup.ldiv (e.toMonoidHom v') (e.toMonoidHom x')
  simp only [← map_ldiv, ← map_rdiv, ← map_mul]
  exact congrArg e (h u' v' x' y')

/-- Left SUF is invariant under loop isomorphism. -/
theorem IsLeftSUF.of_equiv (h : IsLeftSUF L₁) (e : L₁ ≃* L₂) : IsLeftSUF L₂ := by
  rw [isLeftSUF_iff_eq] at h ⊢
  intro u x y
  obtain ⟨u', rfl⟩ := e.surjective u
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  change Quasigroup.rdiv (e.toMonoidHom x') (e.toMonoidHom u') *
      (Quasigroup.rdiv (e.toMonoidHom y') (e.toMonoidHom u') * e.toMonoidHom x') =
    Quasigroup.rdiv (Quasigroup.rdiv (e.toMonoidHom x') (e.toMonoidHom u') *
      e.toMonoidHom y') (e.toMonoidHom u') * e.toMonoidHom x'
  simp only [← map_rdiv, ← map_mul]
  exact congrArg e (h u' x' y')

/-- Right SUF is invariant under loop isomorphism. -/
theorem IsRightSUF.of_equiv (h : IsRightSUF L₁) (e : L₁ ≃* L₂) : IsRightSUF L₂ := by
  rw [isRightSUF_iff_eq] at h ⊢
  intro v x y
  obtain ⟨v', rfl⟩ := e.surjective v
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  change e.toMonoidHom x' * Quasigroup.ldiv (e.toMonoidHom v')
      (e.toMonoidHom y' * Quasigroup.ldiv (e.toMonoidHom v') (e.toMonoidHom x')) =
    (e.toMonoidHom x' * Quasigroup.ldiv (e.toMonoidHom v') (e.toMonoidHom y')) *
      Quasigroup.ldiv (e.toMonoidHom v') (e.toMonoidHom x')
  simp only [← map_ldiv, ← map_mul]
  exact congrArg e (h v' x' y')

/-- Semi-universal flexibility is invariant under loop isomorphism. -/
theorem IsSUF.of_equiv (h : IsSUF L₁) (e : L₁ ≃* L₂) : IsSUF L₂ :=
  ⟨IsLeftSUF.of_equiv h.1 e, IsRightSUF.of_equiv h.2 e⟩

/-- Every middle Bol loop is universally middle Bol: every principal isotope of a middle Bol
loop is a middle Bol loop. -/
theorem IsMiddleBol.isUniversal (h : IsMiddleBol L) :
    IsUniversal (fun Q _ ↦ IsMiddleBol Q) L := by
  have hU : ∀ (M : Type _) [Loop M] (f g k : L ≃ M), IsIsotopism f g k → HasAAIP M :=
    (isUniversal_iff_forall_isIsotopism (fun e hQ ↦ hQ.of_equiv e)).mp
      (isMiddleBol_iff_isUniversal_hasAAIP.mp h)
  intro u v
  rw [isMiddleBol_iff_isUniversal_hasAAIP]
  intro p q
  let f₁ := (Quasigroup.rightMulPerm u).trans (PrincipalIsotope.equiv u v).symm
  let g₁ := (Quasigroup.leftMulPerm v).trans (PrincipalIsotope.equiv u v).symm
  let k₁ := (PrincipalIsotope.equiv u v).symm
  let f₂ := (Quasigroup.rightMulPerm p).trans (PrincipalIsotope.equiv p q).symm
  let g₂ := (Quasigroup.leftMulPerm q).trans (PrincipalIsotope.equiv p q).symm
  let k₂ := (PrincipalIsotope.equiv p q).symm
  have h1 : ∀ x y : L, k₁ (x * y) = f₁ x * g₁ y := fun x y ↦ PrincipalIsotope.ext <| by
    change x * y = Quasigroup.rdiv (x * u) u * Quasigroup.ldiv v (v * y)
    rw [Quasigroup.mul_rdiv_cancel, Quasigroup.ldiv_mul_cancel]
  have h2 : ∀ a b : PrincipalIsotope u v, k₂ (a * b) = f₂ a * g₂ b := fun a b ↦
    PrincipalIsotope.ext <| by
      change a * b = Quasigroup.rdiv (a * p) p * Quasigroup.ldiv q (q * b)
      rw [Quasigroup.mul_rdiv_cancel, Quasigroup.ldiv_mul_cancel]
  exact hU (PrincipalIsotope p q) (f₁.trans f₂) (g₁.trans g₂) (k₁.trans k₂)
    (isIsotopism_iff.mpr fun x y ↦ by simp only [Equiv.trans_apply, h1, h2])

private theorem isMoufang_leftIsotope (h : IsMoufang L) (u : L) :
    IsMoufang (PrincipalIsotope u (1 : L)) := by
  have hip := h.hasInverseProperty
  let a := leftInv u
  have hua : ∀ w : L, Quasigroup.rdiv w u = w * a := fun w ↦ by
    rw [rdiv_eq_mul_rightInv hip.2, ← hip.leftInv_eq_rightInv]
  have hlb : IsLeftBol (PrincipalIsotope u (1 : L)) := by
    intro x y z
    apply PrincipalIsotope.ext
    simp only [PrincipalIsotope.mul_val, hua, one_ldiv]
    have hx_eq : (x.val * a) * u = x.val := by
      have hr := hip.2 (leftInv u) x.val
      rwa [← hip.leftInv_eq_rightInv, hip.leftInv_leftInv] at hr
    have h1 : (x.val * a) * ((y.val * a) * x.val) =
        (((x.val * a) * (y.val * a)) * (x.val * a)) * u := by
      have hN2 := h (x.val * a) (y.val * a) u
      rwa [hx_eq] at hN2
    have h2 : ((x.val * a) * ((y.val * a) * x.val)) * a =
        ((x.val * a) * (y.val * a)) * (x.val * a) := by
      rw [h1]
      have hr := hip.2 u (((x.val * a) * (y.val * a)) * (x.val * a))
      rwa [← hip.leftInv_eq_rightInv] at hr
    rw [h2]
    exact h (x.val * a) (y.val * a) z.val
  exact isMoufang_iff_isLeftBol_and_isMiddleBol.mpr ⟨hlb, h.isMiddleBol.isUniversal u 1⟩

private theorem isMoufang_rightIsotope (h : IsMoufang L) (v : L) :
    IsMoufang (PrincipalIsotope (1 : L) v) := by
  rw [← isMoufang_mulOpposite_iff]
  exact (isMoufang_leftIsotope (isMoufang_mulOpposite_iff.mpr h) (MulOpposite.op v)).of_equiv
    (PrincipalIsotope.mulOppositeRightEquiv v).symm

/-- Every Moufang loop is universally Moufang: every principal isotope of a Moufang loop is
Moufang. -/
theorem IsMoufang.isUniversal (h : IsMoufang L) : IsUniversal (fun Q _ ↦ IsMoufang Q) L := by
  intro u v
  let Q := PrincipalIsotope u (1 : L)
  let R := PrincipalIsotope (1 : Q) (⟨v * u⟩ : Q)
  have hQ : IsMoufang Q := isMoufang_leftIsotope h u
  have hR : IsMoufang R := isMoufang_rightIsotope hQ ⟨v * u⟩
  let e : R ≃* PrincipalIsotope u v :=
    { toFun := fun x ↦ ⟨x.val.val⟩
      invFun := fun x ↦ ⟨⟨x.val⟩⟩
      left_inv := fun ⟨⟨_⟩⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl
      map_mul' := fun x y ↦ PrincipalIsotope.ext <| by
        change ((Quasigroup.rdiv (x.val : Q) (1 : Q) *
            Quasigroup.ldiv (⟨v * u⟩ : Q) (y.val : Q) : Q)).val =
          Quasigroup.rdiv x.val.val u * Quasigroup.ldiv v y.val.val
        rw [rdiv_one, PrincipalIsotope.mul_val, PrincipalIsotope.ldiv_val, one_mul, one_ldiv,
          Quasigroup.mul_rdiv_cancel] }
  exact hR.of_equiv e

/-- Every Moufang loop is universally flexible. -/
theorem IsMoufang.isUniversallyFlexible (h : IsMoufang L) : IsUniversallyFlexible L :=
  fun u v ↦ (h.isUniversal u v).isFlexible

end UniversalFlexibility

/-! ### Finite Separating Witnesses -/

section Witnesses

/-- `CommLoop6` is flexible. -/
theorem CommLoop6.isFlexible : IsFlexible CommLoop6 := CommLoop6.isCommutative.isFlexible

/-- `CommLoop6` is not left semi-universally flexible. -/
theorem CommLoop6.not_isLeftSUF : ¬ IsLeftSUF CommLoop6 := by
  intro h
  have hf := congrArg (fun w : PrincipalIsotope (⟨1⟩ : CommLoop6) ⟨0⟩ ↦ w.val.val)
    (h ⟨1⟩ ⟨⟨2⟩⟩ ⟨⟨3⟩⟩)
  revert hf; decide

/-- `LeftBolLoop8` is left alternative. -/
theorem LeftBolLoop8.isLeftAlternative : IsLeftAlternative LeftBolLoop8 :=
  LeftBolLoop8.isLeftBol.isLeftAlternative

/-- `LeftBolLoop8` is not flexible. -/
theorem LeftBolLoop8.not_isFlexible : ¬ IsFlexible LeftBolLoop8 := by
  intro h
  have hf := congrArg LeftBolLoop8.c
    (h ⟨true, false, false⟩ ⟨false, true, false⟩)
  revert hf; decide

/-- `OctonionUnitLoop` is a middle Bol loop. -/
theorem OctonionUnitLoop.isMiddleBol : IsMiddleBol OctonionUnitLoop :=
  OctonionUnitLoop.isMoufang.isMiddleBol

/-- `OctonionUnitLoop` is universally flexible. -/
theorem OctonionUnitLoop.isUniversallyFlexible : IsUniversallyFlexible OctonionUnitLoop :=
  OctonionUnitLoop.isMoufang.isUniversallyFlexible

end Witnesses

end Loop

