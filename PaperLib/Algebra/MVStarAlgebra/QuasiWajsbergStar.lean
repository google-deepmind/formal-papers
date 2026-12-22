module

public import PaperLib.Algebra.MVStarAlgebra.WajsbergStar
public import Mathlib.Basic.SetLike.Basic

/-!
# Quasi-Wajsberg* Algebras

Formalizes Cai–Jiang–Chen's quasi-Wajsberg* algebras (`QuasiWajsbergStarAlgebra`), the variety
`QW*` of algebras `(W, →, ¬, ⁺, ⁻, 1)` of type `⟨2, 1, 1, 1, 0⟩` obeying `(QW*1)`–`(QW*12)` with
dedicated operation names (`qwsImp`, `qwsNeg`, `qwsPos`, `qwsNegPart`, `qwsOne`), together with
their equational calculus, regular subalgebra `R(W)`, morphisms, subalgebras, products, syntactic
terms, congruences (`μ` and `τ`), and regular/flat models.

## Main declarations

- `QuasiWajsbergStarAlgebra`, `QuasiWajsbergStarAlgebra.ext_inst`,
  `QuasiWajsbergStarAlgebra.ofInjective`, `QuasiWajsbergStarAlgebra.ofFlat`.
- Derived operations & calculus: `qwsZero`, `qwsSup`, `qwsInf`, `qwsLe`, `IsRegular`, `regularSet`,
  `IsRegularAlgebra`, `IsFlat`, `IsDesignated`, `qwsNeg_qwsImp_comm`, `qwsImp_qwsNeg_comm`,
  `qwsImp_self_eq`, `qwsImp_self`, `qwsImp_self_qwsNeg_qwsImp`, `qwsZero_qwsImp_idem`,
  `isRegular_qwsImp`, `isRegular_qwsNeg_qwsImp`, `isRegular_qwsOne`, `isRegular_qwsZero`,
  `isRegular_neg_iff`, `qwsZero_qwsImp_eq_iff`, `qwsImp_eq_zero_of_isFlat`,
  `isFlat_iff_qwsImp_eq_zero`.
- Regular subalgebra & bridges: `WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra`,
  `RegularSubalgebra`, `instWajsbergStarAlgebraRegularSubalgebra`,
  `toWajsbergStarAlgebraOfIsRegularAlgebra`, `regProjHom`, `regInclHom`.
- Morphisms, subalgebras, products: `QuasiWajsbergStarHom`, `QuasiWajsbergStarEquiv`,
  `QuasiWajsbergStarSubalgebra`, `Prod`/`Pi`/`ULift` instances.
- Syntactic terms: `QuasiWajsbergStarTerm`, `QuasiWajsbergStarTerm.eval`,
  `QuasiWajsbergStarTerm.bind`, `QuasiWajsbergStarTerm.map`, `QuasiWajsbergStarHom.map_eval`,
  `WajsbergStarTerm.evalQuasi`, `QuasiWajsbergStarHom.map_evalQuasi`.
- Congruences & `μ`/`τ` decomposition: `QuasiWajsbergStarCon`, `Quotient`, `mkHom`, `liftHom`,
  `ker`, `muCon`, `tauCon`, `muCon_inf_tauCon`, `muQuotientEquivRegular`,
  `muQuotientWajsbergStarEquivRegular`, `subdirectEmbedHom`, `subdirectEmbedHom_injective`.
- `[Nontrivial]` witnesses & diamond checks: `StandardWajsbergStar`, `FlatStrongWSInt`,
  `FlatNonStrongWSInt`.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Equational Definition, Extensionality, and Constructors -/

/-- A *quasi-Wajsberg* algebra* `(W, →, ¬, ⁺, ⁻, 1)` of type `⟨2, 1, 1, 1, 0⟩` obeying axioms
`(QW*1)`–`(QW*12)` of Cai–Jiang–Chen, with dedicated names to prevent typeclass diamonds. -/
class QuasiWajsbergStarAlgebra (W : Type*) where
  /-- Quasi-Wajsberg* implication `x → y`. -/
  qwsImp : W → W → W
  /-- Involutive negation `¬x`. -/
  qwsNeg : W → W
  /-- Positive-part unary operation `x⁺`. -/
  qwsPos : W → W
  /-- Negative-part unary operation `x⁻`. -/
  qwsNegPart : W → W
  /-- Top constant `1`. -/
  qwsOne : W
  /-- `(QW*1)`: contraposition `x → y = (¬y) → (¬x)`. -/
  qwsImp_contrapose (x y : W) : qwsImp x y = qwsImp (qwsNeg y) (qwsNeg x)
  /-- `(QW*2)`: left-exchange `(x → 1) → ((y → 1) → z) = (y → 1) → ((x → 1) → z)`. -/
  qwsImp_qwsOne_swap (x y z : W) :
    qwsImp (qwsImp x qwsOne) (qwsImp (qwsImp y qwsOne) z) =
      qwsImp (qwsImp y qwsOne) (qwsImp (qwsImp x qwsOne) z)
  /-- `(QW*3)`: top absorption `(1 → x) → 1 = 1`. -/
  qwsImp_qwsOne_left (x : W) : qwsImp (qwsImp qwsOne x) qwsOne = qwsOne
  /-- `(QW*4)`: regularity of implications `(z → z) → (x → y) = x → y`. -/
  qwsImp_self_qwsImp (x y z : W) : qwsImp (qwsImp z z) (qwsImp x y) = qwsImp x y
  /-- `(QW*5)` positive part, first equality: `(1 → 1) → x⁺ = ((1 → 1) → x)⁺`. -/
  qwsZero_qwsImp_qwsPos (x : W) :
    qwsImp (qwsImp qwsOne qwsOne) (qwsPos x) = qwsPos (qwsImp (qwsImp qwsOne qwsOne) x)
  /-- `(QW*5)` positive part, second equality: `((1 → 1) → x)⁺ = (x → 1) → 1`. -/
  qwsPos_qwsZero_qwsImp_eq (x : W) :
    qwsPos (qwsImp (qwsImp qwsOne qwsOne) x) = qwsImp (qwsImp x qwsOne) qwsOne
  /-- `(QW*5)` negative part, first equality: `(1 → 1) → x⁻ = ((1 → 1) → x)⁻`. -/
  qwsZero_qwsImp_qwsNegPart (x : W) :
    qwsImp (qwsImp qwsOne qwsOne) (qwsNegPart x) = qwsNegPart (qwsImp (qwsImp qwsOne qwsOne) x)
  /-- `(QW*5)` negative part, second equality: `((1 → 1) → x)⁻ = (x → ¬1) → ¬1`. -/
  qwsNegPart_qwsZero_qwsImp_eq (x : W) :
    qwsNegPart (qwsImp (qwsImp qwsOne qwsOne) x) =
      qwsImp (qwsImp x (qwsNeg qwsOne)) (qwsNeg qwsOne)
  /-- `(QW*6)`: decomposition `x → y = (y⁺ → x⁻) → (x⁺ → y⁻)`. -/
  qwsImp_decomp (x y : W) :
    qwsImp x y = qwsImp (qwsImp (qwsPos y) (qwsNegPart x)) (qwsImp (qwsPos x) (qwsNegPart y))
  /-- `(QW*7)`: anti-symmetry of negation over implication `¬(x → y) = y → x`. -/
  qwsNeg_qwsImp (x y : W) : qwsNeg (qwsImp x y) = qwsImp y x
  /-- `(QW*8)`: double negation involution `¬¬x = x`. -/
  qwsNeg_qwsNeg (x : W) : qwsNeg (qwsNeg x) = x
  /-- `(QW*9)`: positive-part compatibility `(x → (¬x → y))⁺ = x⁺ → (¬x⁺ → y⁺)`. -/
  qwsPos_qwsImp_qwsNeg (x y : W) :
    qwsPos (qwsImp x (qwsImp (qwsNeg x) y)) =
      qwsImp (qwsPos x) (qwsImp (qwsNeg (qwsPos x)) (qwsPos y))
  /-- `(QW*10)`: commutativity of derived join `x ∨ y = y ∨ x`. -/
  qwsSup_comm' (x y : W) :
    let sup (a b : W) := qwsImp (qwsImp (qwsPos (qwsImp (qwsPos a) (qwsPos b)))
      (qwsNegPart (qwsNeg a))) (qwsImp (qwsNegPart (qwsImp (qwsNegPart b) (qwsNegPart a)))
      (qwsNegPart a)); sup x y = sup y x
  /-- `(QW*11)`: associativity of derived join `x ∨ (y ∨ z) = (x ∨ y) ∨ z`. -/
  qwsSup_assoc' (x y z : W) :
    let sup (a b : W) := qwsImp (qwsImp (qwsPos (qwsImp (qwsPos a) (qwsPos b)))
      (qwsNegPart (qwsNeg a))) (qwsImp (qwsNegPart (qwsImp (qwsNegPart b) (qwsNegPart a)))
      (qwsNegPart a)); sup x (sup y z) = sup (sup x y) z
  /-- `(QW*12)`: right-distributivity over derived join `x → (y ∨ z) = (x → y) ∨ (x → z)`. -/
  qwsImp_qwsSup' (x y z : W) :
    let sup (a b : W) := qwsImp (qwsImp (qwsPos (qwsImp (qwsPos a) (qwsPos b)))
      (qwsNegPart (qwsNeg a))) (qwsImp (qwsNegPart (qwsImp (qwsNegPart b) (qwsNegPart a)))
      (qwsNegPart a)); qwsImp x (sup y z) = sup (qwsImp x y) (qwsImp x z)

attribute [simp, grind =] QuasiWajsbergStarAlgebra.qwsImp_qwsOne_left
  QuasiWajsbergStarAlgebra.qwsNeg_qwsImp QuasiWajsbergStarAlgebra.qwsNeg_qwsNeg
attribute [grind =] QuasiWajsbergStarAlgebra.qwsImp_self_qwsImp

namespace QuasiWajsbergStarAlgebra

/-- Extensionality for `QuasiWajsbergStarAlgebra` instances on the same carrier `W`. -/
@[ext] theorem ext_inst {W : Type*} {W₁ W₂ : QuasiWajsbergStarAlgebra W}
    (hImp : ∀ x y : W, @qwsImp W W₁ x y = @qwsImp W W₂ x y)
    (hNeg : ∀ x : W, @qwsNeg W W₁ x = @qwsNeg W W₂ x)
    (hPos : ∀ x : W, @qwsPos W W₁ x = @qwsPos W W₂ x)
    (hNegPart : ∀ x : W, @qwsNegPart W W₁ x = @qwsNegPart W W₂ x)
    (hOne : @qwsOne W W₁ = @qwsOne W W₂) : W₁ = W₂ := by
  cases W₁ with | mk i₁ n₁ p₁ np₁ o₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  cases W₂ with | mk i₂ n₂ p₂ np₂ o₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  have hI : i₁ = i₂ := funext fun x ↦ funext (hImp x); have hN : n₁ = n₂ := funext hNeg
  have hP : p₁ = p₂ := funext hPos; have hNP : np₁ = np₂ := funext hNegPart
  dsimp only at hOne; subst hI hN hP hNP hOne; rfl

/-- Pull back a `QuasiWajsbergStarAlgebra` along an injective map preserving `(→, ¬, ⁺, ⁻, 1)`. -/
@[instance_reducible]
def ofInjective {α β : Type*} [QuasiWajsbergStarAlgebra β] (f : α → β) (hf : Function.Injective f)
    (imp : α → α → α) (neg pos negPart : α → α) (one : α) (h1 : f one = qwsOne)
    (hn : ∀ x, f (neg x) = qwsNeg (f x)) (hp : ∀ x, f (pos x) = qwsPos (f x))
    (hnp : ∀ x, f (negPart x) = qwsNegPart (f x))
    (hi : ∀ x y, f (imp x y) = qwsImp (f x) (f y)) : QuasiWajsbergStarAlgebra α where
  qwsImp := imp; qwsNeg := neg; qwsPos := pos; qwsNegPart := negPart; qwsOne := one
  qwsImp_contrapose _ _ := hf <| by simp only [hi, hn]; exact qwsImp_contrapose _ _
  qwsImp_qwsOne_swap _ _ _ := hf <| by simp only [hi, h1]; exact qwsImp_qwsOne_swap _ _ _
  qwsImp_qwsOne_left _ := hf <| by simp only [hi, h1, qwsImp_qwsOne_left]
  qwsImp_self_qwsImp _ _ _ := hf <| by simp only [hi, qwsImp_self_qwsImp]
  qwsZero_qwsImp_qwsPos _ := hf <| by simp only [hi, hp, h1]; exact qwsZero_qwsImp_qwsPos _
  qwsPos_qwsZero_qwsImp_eq _ := hf <| by simp only [hi, hp, h1]; exact qwsPos_qwsZero_qwsImp_eq _
  qwsZero_qwsImp_qwsNegPart _ := hf <| by simp only [hi, hnp, h1]; exact qwsZero_qwsImp_qwsNegPart _
  qwsNegPart_qwsZero_qwsImp_eq _ := hf <| by
    simp only [hi, hnp, hn, h1]; exact qwsNegPart_qwsZero_qwsImp_eq _
  qwsImp_decomp _ _ := hf <| by simp only [hi, hp, hnp]; exact qwsImp_decomp _ _
  qwsNeg_qwsImp _ _ := hf <| by simp only [hn, hi, qwsNeg_qwsImp]
  qwsNeg_qwsNeg _ := hf <| by simp only [hn, qwsNeg_qwsNeg]
  qwsPos_qwsImp_qwsNeg _ _ := hf <| by simp only [hi, hn, hp]; exact qwsPos_qwsImp_qwsNeg _ _
  qwsSup_comm' _ _ := hf <| by dsimp only; simp only [hi, hn, hp, hnp]; exact qwsSup_comm' _ _
  qwsSup_assoc' _ _ _ := hf <| by dsimp only; simp only [hi, hn, hp, hnp]; exact qwsSup_assoc' _ _ _
  qwsImp_qwsSup' _ _ _ := hf <| by
    dsimp only; simp only [hi, hn, hp, hnp]; exact qwsImp_qwsSup' _ _ _

/-- Constructor for flat `QuasiWajsbergStarAlgebra` structures (`qwsImp _ _ = z`, `1 = z`). -/
@[instance_reducible]
def ofFlat {α : Type*} (z : α) (neg pos negPart : α → α) (hneg_z : neg z = z)
    (hneg_inv : ∀ x, neg (neg x) = x) (hpos_z : pos z = z) (hnegPart_z : negPart z = z) :
    QuasiWajsbergStarAlgebra α where
  qwsImp _ _ := z; qwsNeg := neg; qwsPos := pos; qwsNegPart := negPart; qwsOne := z
  qwsImp_contrapose _ _ := rfl; qwsImp_qwsOne_swap _ _ _ := rfl; qwsImp_qwsOne_left _ := rfl
  qwsImp_self_qwsImp _ _ _ := rfl; qwsZero_qwsImp_qwsPos _ := hpos_z.symm
  qwsPos_qwsZero_qwsImp_eq _ := hpos_z; qwsZero_qwsImp_qwsNegPart _ := hnegPart_z.symm
  qwsNegPart_qwsZero_qwsImp_eq _ := hnegPart_z; qwsImp_decomp _ _ := rfl
  qwsNeg_qwsImp _ _ := hneg_z; qwsNeg_qwsNeg := hneg_inv; qwsPos_qwsImp_qwsNeg _ _ := hpos_z
  qwsSup_comm' _ _ := rfl; qwsSup_assoc' _ _ _ := rfl; qwsImp_qwsSup' _ _ _ := rfl

/-! ### Section 2: Derived Operations and Core Calculus -/

section Calculus
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

/-- Neutral zero constant `0 := 1 → 1` in a quasi-Wajsberg* algebra. -/
def qwsZero : W := qwsImp qwsOne qwsOne

theorem qwsZero_def : (qwsZero : W) = qwsImp qwsOne qwsOne := rfl

/-- Derived join `x ∨ y := ((x⁺ → y⁺)⁺ → (¬x)⁻) → ((y⁻ → x⁻)⁻ → x⁻)`. -/
def qwsSup (x y : W) : W :=
  qwsImp (qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos y))) (qwsNegPart (qwsNeg x)))
    (qwsImp (qwsNegPart (qwsImp (qwsNegPart y) (qwsNegPart x))) (qwsNegPart x))

theorem qwsSup_def (x y : W) : qwsSup x y =
    qwsImp (qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos y))) (qwsNegPart (qwsNeg x)))
      (qwsImp (qwsNegPart (qwsImp (qwsNegPart y) (qwsNegPart x))) (qwsNegPart x)) := rfl

/-- Derived meet `x ∧ y := ¬((¬x) ∨ (¬y))`. -/
def qwsInf (x y : W) : W := qwsNeg (qwsSup (qwsNeg x) (qwsNeg y))

theorem qwsInf_def (x y : W) : qwsInf x y = qwsNeg (qwsSup (qwsNeg x) (qwsNeg y)) := rfl

/-- Natural quasi-ordering `x ≤ y ↔ x ∨ y = 0 → y`. -/
def qwsLe (x y : W) : Prop := qwsSup x y = qwsImp qwsZero y

theorem qwsLe_def (x y : W) : qwsLe x y ↔ qwsSup x y = qwsImp qwsZero y := Iff.rfl

/-- An element `x` of a quasi-Wajsberg* algebra is *regular* if `0 → x = x`. -/
def IsRegular (x : W) : Prop := qwsImp qwsZero x = x

theorem isRegular_def (x : W) : IsRegular x ↔ qwsImp qwsZero x = x := Iff.rfl

/-- An element `x` is *designated* if `x = (c → 1) → 1` for some `c : W`. -/
def IsDesignated (x : W) : Prop := ∃ c : W, x = qwsImp (qwsImp c qwsOne) qwsOne

@[simp, grind =] theorem isDesignated_iff (x : W) :
    IsDesignated x ↔ ∃ c : W, x = qwsImp (qwsImp c qwsOne) qwsOne := Iff.rfl

section AlgebraPreds
variable (W)
/-- The set `R(W) = {x ∈ W | 0 → x = x}` of regular elements of `W`. -/
def regularSet : Set W := {x : W | IsRegular x}

/-- A quasi-Wajsberg* algebra `W` is *regular* if `0 → x = x` for all `x`. -/
def IsRegularAlgebra : Prop := ∀ x : W, IsRegular x

/-- A quasi-Wajsberg* algebra `W` is *flat* if `0 = 1`. -/
def IsFlat : Prop := (qwsZero : W) = qwsOne
end AlgebraPreds

@[simp, grind =] theorem mem_regularSet_iff (x : W) : x ∈ regularSet W ↔ IsRegular x := Iff.rfl

theorem isRegularAlgebra_def : IsRegularAlgebra W ↔ ∀ x : W, IsRegular x := Iff.rfl

theorem isFlat_def : IsFlat W ↔ (qwsZero : W) = qwsOne := Iff.rfl

theorem qwsSup_comm (x y : W) : qwsSup x y = qwsSup y x := qwsSup_comm' x y

theorem qwsSup_assoc (x y z : W) : qwsSup x (qwsSup y z) = qwsSup (qwsSup x y) z :=
  qwsSup_assoc' x y z

theorem qwsImp_qwsSup (x y z : W) : qwsImp x (qwsSup y z) = qwsSup (qwsImp x y) (qwsImp x z) :=
  qwsImp_qwsSup' x y z

theorem qwsInf_comm (x y : W) : qwsInf x y = qwsInf y x := by rw [qwsInf_def, qwsSup_comm]; rfl

theorem qwsInf_assoc (x y z : W) : qwsInf x (qwsInf y z) = qwsInf (qwsInf x y) z := by
  simp only [qwsInf_def, qwsNeg_qwsNeg, qwsSup_assoc]

@[simp, grind =] theorem qwsNeg_qwsImp_qwsNeg (x y : W) :
    qwsImp (qwsNeg x) (qwsNeg y) = qwsImp y x := (qwsImp_contrapose y x).symm

/-- Negation-implication symmetry `(¬x) → y = (¬y) → x`. -/
theorem qwsNeg_qwsImp_comm (x y : W) : qwsImp (qwsNeg x) y = qwsImp (qwsNeg y) x := by
  rw [qwsImp_contrapose (qwsNeg x) y, qwsNeg_qwsNeg]

/-- Implication-negation symmetry `x → (¬y) = y → (¬x)`. -/
theorem qwsImp_qwsNeg_comm (x y : W) : qwsImp x (qwsNeg y) = qwsImp y (qwsNeg x) := by
  rw [qwsImp_contrapose x (qwsNeg y), qwsNeg_qwsNeg]

/-- Self-implication is constant across elements: `x → x = y → y`. -/
theorem qwsImp_self_eq (x y : W) : qwsImp x x = qwsImp y y :=
  (qwsImp_self_qwsImp x x y).symm.trans <| (qwsNeg_qwsImp _ _).symm.trans <|
    (congrArg qwsNeg (qwsImp_self_qwsImp y y x)).trans (qwsNeg_qwsImp y y)

@[simp, grind =] theorem qwsImp_self (x : W) : qwsImp x x = qwsZero := qwsImp_self_eq x qwsOne

/-- Self-implication absorbs negated implications: `(z → z) → ¬(x → y) = ¬(x → y)`. -/
theorem qwsImp_self_qwsNeg_qwsImp (x y z : W) :
    qwsImp (qwsImp z z) (qwsNeg (qwsImp x y)) = qwsNeg (qwsImp x y) := by
  rw [qwsNeg_qwsImp, qwsImp_self_qwsImp]

@[simp, grind =] theorem qwsZero_qwsImp_qwsImp (x y : W) :
    qwsImp qwsZero (qwsImp x y) = qwsImp x y := qwsImp_self_qwsImp x y qwsOne

@[grind =] theorem qwsZero_qwsImp_idem (x : W) :
    qwsImp qwsZero (qwsImp qwsZero x) = qwsImp qwsZero x := qwsZero_qwsImp_qwsImp qwsZero x

@[simp, grind =] theorem qwsNeg_qwsZero : qwsNeg (qwsZero : W) = qwsZero := qwsNeg_qwsImp _ _

theorem qwsImp_qwsZero_eq (x : W) : qwsImp x qwsZero = qwsNeg (qwsImp qwsZero x) :=
  (qwsNeg_qwsImp qwsZero x).symm

theorem qwsZero_qwsImp_qwsNeg (x : W) : qwsImp qwsZero (qwsNeg x) = qwsNeg (qwsImp qwsZero x) := by
  rw [qwsImp_contrapose qwsZero (qwsNeg x), qwsNeg_qwsNeg, qwsNeg_qwsZero, qwsImp_qwsZero_eq]

theorem isRegular_qwsImp (x y : W) : IsRegular (qwsImp x y) := qwsZero_qwsImp_qwsImp x y

theorem isRegular_qwsNeg_qwsImp (x y : W) : IsRegular (qwsNeg (qwsImp x y)) :=
  qwsNeg_qwsImp x y ▸ isRegular_qwsImp y x

theorem isRegular_qwsZero : IsRegular (qwsZero : W) := isRegular_qwsImp qwsOne qwsOne

@[grind =] theorem qwsZero_qwsImp_qwsZero : qwsImp (qwsZero : W) qwsZero = qwsZero :=
  isRegular_qwsZero

theorem isRegular_qwsOne : IsRegular (qwsOne : W) :=
  let h : qwsImp (qwsImp (qwsOne : W) qwsZero) qwsOne = qwsOne := qwsImp_qwsOne_left qwsZero
  (congrArg (qwsImp qwsZero) h.symm).trans ((qwsZero_qwsImp_qwsImp _ _).trans h)

@[simp, grind =] theorem qwsZero_qwsImp_qwsOne : qwsImp (qwsZero : W) qwsOne = qwsOne :=
  isRegular_qwsOne

@[simp, grind =] theorem qwsOne_qwsImp_qwsZero : qwsImp (qwsOne : W) qwsZero = qwsNeg qwsOne := by
  rw [qwsImp_qwsZero_eq, qwsZero_qwsImp_qwsOne]

@[simp, grind =] theorem qwsImp_qwsNeg_one_one : qwsImp (qwsNeg (qwsOne : W)) qwsOne = qwsOne := by
  simpa only [qwsOne_qwsImp_qwsZero] using qwsImp_qwsOne_left (qwsZero : W)

@[simp, grind =] theorem qwsImp_one_qwsNeg_one :
    qwsImp (qwsOne : W) (qwsNeg qwsOne) = qwsNeg qwsOne := by
  rw [← qwsNeg_qwsImp (qwsNeg qwsOne) qwsOne, qwsImp_qwsNeg_one_one]

theorem isRegular_neg {x : W} (hx : IsRegular x) : IsRegular (qwsNeg x) := by
  rw [isRegular_def, qwsZero_qwsImp_qwsNeg, hx]

@[simp, grind =] theorem isRegular_neg_iff {x : W} : IsRegular (qwsNeg x) ↔ IsRegular x :=
  ⟨fun h ↦ by simpa [qwsNeg_qwsNeg] using isRegular_neg h, isRegular_neg⟩

theorem isRegular_iff_exists_imp {x : W} : IsRegular x ↔ ∃ a b : W, x = qwsImp a b :=
  ⟨fun hx ↦ ⟨qwsZero, x, hx.symm⟩, fun ⟨_, _, h⟩ ↦ h ▸ isRegular_qwsImp _ _⟩

theorem isRegular_qwsSup (x y : W) : IsRegular (qwsSup x y) := isRegular_qwsImp _ _

theorem IsDesignated.isRegular {x : W} (hx : IsDesignated x) : IsRegular x := by
  rcases hx with ⟨_, rfl⟩; exact isRegular_qwsImp _ _

theorem isDesignated_qwsOne : IsDesignated (qwsOne : W) :=
  ⟨qwsOne, by rw [qwsImp_self, qwsZero_qwsImp_qwsOne]⟩

theorem isDesignated_qwsZero : IsDesignated (qwsZero : W) :=
  ⟨qwsNeg qwsOne, by rw [qwsImp_qwsNeg_one_one, qwsImp_self]⟩

@[simp, grind =] theorem qwsPos_qwsZero : qwsPos (qwsZero : W) = qwsZero := by
  simpa [← qwsZero_def] using qwsPos_qwsZero_qwsImp_eq (qwsZero : W)

@[simp, grind =] theorem qwsNegPart_qwsZero : qwsNegPart (qwsZero : W) = qwsZero := by
  have h := qwsNegPart_qwsZero_qwsImp_eq (qwsZero : W)
  rwa [← qwsZero_def, qwsZero_qwsImp_qwsZero, isRegular_neg isRegular_qwsOne, qwsImp_self] at h

@[simp, grind =] theorem qwsPos_qwsOne : qwsPos (qwsOne : W) = qwsOne := by
  simpa [← qwsZero_def] using qwsPos_qwsZero_qwsImp_eq (qwsOne : W)

@[simp, grind =] theorem qwsNegPart_qwsOne : qwsNegPart (qwsOne : W) = qwsZero := by
  simpa [← qwsZero_def] using qwsNegPart_qwsZero_qwsImp_eq (qwsOne : W)

theorem qwsZero_qwsImp_qwsPos' (x : W) :
    qwsImp qwsZero (qwsPos x) = qwsPos (qwsImp qwsZero x) := qwsZero_qwsImp_qwsPos x

theorem qwsZero_qwsImp_qwsNegPart' (x : W) :
    qwsImp qwsZero (qwsNegPart x) = qwsNegPart (qwsImp qwsZero x) := qwsZero_qwsImp_qwsNegPart x

/-- On regular elements, `x⁺` coincides with `(x → 1) → 1`. -/
theorem qwsPos_of_isRegular {x : W} (hx : IsRegular x) :
    qwsPos x = qwsImp (qwsImp x qwsOne) qwsOne := by
  have h := qwsPos_qwsZero_qwsImp_eq x; rwa [← qwsZero_def, hx] at h

/-- On regular elements, `x⁻` coincides with `(x → ¬1) → ¬1`. -/
theorem qwsNegPart_of_isRegular {x : W} (hx : IsRegular x) :
    qwsNegPart x = qwsImp (qwsImp x (qwsNeg qwsOne)) (qwsNeg qwsOne) := by
  have h := qwsNegPart_qwsZero_qwsImp_eq x; rwa [← qwsZero_def, hx] at h

theorem isRegular_qwsPos_of_isRegular {x : W} (hx : IsRegular x) : IsRegular (qwsPos x) :=
  qwsPos_of_isRegular hx ▸ isRegular_qwsImp _ _

theorem isRegular_qwsNegPart_of_isRegular {x : W} (hx : IsRegular x) : IsRegular (qwsNegPart x) :=
  qwsNegPart_of_isRegular hx ▸ isRegular_qwsImp _ _

/-- On regular elements, `¬(x⁺) = (¬x)⁻`. -/
theorem qwsNeg_qwsPos_of_isRegular {x : W} (hx : IsRegular x) :
    qwsNeg (qwsPos x) = qwsNegPart (qwsNeg x) := by
  rw [qwsPos_of_isRegular hx, qwsNegPart_of_isRegular (isRegular_neg hx), qwsNeg_qwsImp,
    qwsImp_contrapose qwsOne (qwsImp x qwsOne), qwsNeg_qwsImp, qwsImp_contrapose qwsOne x]

@[simp, grind =] theorem qwsSup_self (x : W) : qwsSup x x = qwsImp qwsZero x := by
  rw [qwsSup_def, qwsImp_self, qwsPos_qwsZero, qwsImp_self, qwsNegPart_qwsZero,
    qwsZero_qwsImp_qwsNegPart', qwsZero_qwsImp_qwsNegPart', qwsZero_qwsImp_qwsNeg,
    ← qwsNeg_qwsPos_of_isRegular (isRegular_qwsImp _ _)]
  have hd := (qwsImp_decomp (qwsZero : W) x).symm
  rwa [qwsPos_qwsZero, qwsNegPart_qwsZero, qwsImp_qwsZero_eq, qwsZero_qwsImp_qwsPos',
    qwsZero_qwsImp_qwsNegPart'] at hd

@[simp, grind =] theorem qwsImp_zero_right (x y : W) :
    qwsImp x (qwsImp qwsZero y) = qwsImp x y := by
  rw [← qwsSup_self y, qwsImp_qwsSup, qwsSup_self, qwsZero_qwsImp_qwsImp]

@[simp, grind =] theorem qwsImp_zero_left (x y : W) :
    qwsImp (qwsImp qwsZero x) y = qwsImp x y := by
  rw [qwsImp_contrapose (qwsImp qwsZero x) y, ← qwsZero_qwsImp_qwsNeg, qwsImp_zero_right,
    qwsNeg_qwsImp_qwsNeg]

theorem qwsImp_zero_both (x y : W) :
    qwsImp (qwsImp qwsZero x) (qwsImp qwsZero y) = qwsImp x y := by
  rw [qwsImp_zero_left, qwsImp_zero_right]

theorem qwsSup_eq_qwsSup_zero (x y : W) :
    qwsSup x y = qwsSup (qwsImp qwsZero x) (qwsImp qwsZero y) := by
  simp only [qwsSup_def]
  rw [← qwsImp_zero_both (qwsPos x) (qwsPos y), ← qwsImp_zero_both (qwsNegPart y) (qwsNegPart x),
    qwsZero_qwsImp_qwsPos', qwsZero_qwsImp_qwsPos', qwsZero_qwsImp_qwsNegPart',
    qwsZero_qwsImp_qwsNegPart']
  congr 1
  · rw [← qwsImp_zero_right _ (qwsNegPart (qwsNeg x)), qwsZero_qwsImp_qwsNegPart',
      qwsZero_qwsImp_qwsNeg]
  · rw [← qwsImp_zero_right _ (qwsNegPart x), qwsZero_qwsImp_qwsNegPart']

@[simp, grind =] theorem qwsSup_zero_left (x y : W) :
    qwsSup (qwsImp qwsZero x) y = qwsSup x y := by
  rw [qwsSup_eq_qwsSup_zero (qwsImp qwsZero x) y, qwsZero_qwsImp_idem, ← qwsSup_eq_qwsSup_zero]

@[simp, grind =] theorem qwsSup_zero_right (x y : W) :
    qwsSup x (qwsImp qwsZero y) = qwsSup x y := by
  rw [qwsSup_eq_qwsSup_zero x (qwsImp qwsZero y), qwsZero_qwsImp_idem, ← qwsSup_eq_qwsSup_zero]

theorem qwsLe_refl (x : W) : qwsLe x x := qwsSup_self x

theorem qwsLe_trans {x y z : W} (hxy : qwsLe x y) (hyz : qwsLe y z) : qwsLe x z := by
  rw [qwsLe_def] at hxy hyz ⊢
  rw [← qwsSup_zero_right x z, ← hyz, qwsSup_assoc, hxy, qwsSup_zero_left, hyz]

/-- Antisymmetry modulo regularization: `(x ≤ y ∧ y ≤ x) ↔ 0 → x = 0 → y`. -/
theorem qwsZero_qwsImp_eq_iff {x y : W} :
    (qwsLe x y ∧ qwsLe y x) ↔ qwsImp qwsZero x = qwsImp qwsZero y := by
  refine ⟨fun ⟨hxy, hyx⟩ ↦ by rw [qwsLe_def] at hxy hyx; rw [← hyx, qwsSup_comm, hxy],
    fun h ↦ ⟨?_, ?_⟩⟩ <;> rw [qwsLe_def, qwsSup_eq_qwsSup_zero]
  · rw [h, qwsSup_self, qwsZero_qwsImp_idem]
  · rw [← h, qwsSup_self, qwsZero_qwsImp_idem]

theorem qwsZero_qwsImp_eq_zero_of_isFlat (hf : IsFlat W) (x : W) : qwsImp qwsZero x = qwsZero := by
  have h := qwsImp_qwsOne_left (qwsNeg x)
  rwa [← hf, qwsImp_qwsZero_eq (qwsImp qwsZero (qwsNeg x)), qwsZero_qwsImp_idem,
    qwsZero_qwsImp_qwsNeg, qwsNeg_qwsNeg] at h

theorem qwsImp_eq_zero_of_isFlat (hf : IsFlat W) (x y : W) : qwsImp x y = qwsZero :=
  qwsZero_qwsImp_qwsImp x y ▸ qwsZero_qwsImp_eq_zero_of_isFlat hf (qwsImp x y)

/-- Flatness characterization via trivial implications: `0 = 1 ↔ ∀ x y, x → y = 0`. -/
theorem isFlat_iff_qwsImp_eq_zero : IsFlat W ↔ ∀ x y : W, qwsImp x y = qwsZero :=
  ⟨qwsImp_eq_zero_of_isFlat, fun h ↦ by
    rw [isFlat_def, ← qwsZero_qwsImp_qwsOne]; exact (h qwsZero qwsOne).symm⟩

theorem isFlat_iff_qwsZero_qwsImp_eq_zero : IsFlat W ↔ ∀ x : W, qwsImp qwsZero x = qwsZero :=
  ⟨qwsZero_qwsImp_eq_zero_of_isFlat, fun h ↦ by
    rw [isFlat_def, ← qwsZero_qwsImp_qwsOne]; exact (h qwsOne).symm⟩

theorem isFlat_iff_regular_eq_zero : IsFlat W ↔ ∀ x : W, IsRegular x → x = qwsZero :=
  ⟨fun hf _ hx ↦ hx ▸ qwsZero_qwsImp_eq_zero_of_isFlat hf _,
    fun h ↦ (h qwsOne isRegular_qwsOne).symm⟩
end Calculus
end QuasiWajsbergStarAlgebra

/-! ### Section 3: Regular Subalgebra `R(W)` and `WajsbergStarAlgebra` Bridges -/

namespace WajsbergStarAlgebra
/-- Every `WajsbergStarAlgebra` is canonically a regular `QuasiWajsbergStarAlgebra`. -/
@[instance_reducible]
def toQuasiWajsbergStarAlgebra (M : Type*) [WajsbergStarAlgebra M] :
    QuasiWajsbergStarAlgebra M where
  qwsImp := wsImp; qwsNeg := wsNeg; qwsPos := posPart; qwsNegPart := negPart; qwsOne := wsOne
  qwsImp_contrapose := wsImp_contrapose; qwsImp_qwsOne_swap := wsImp_wsOne_swap
  qwsImp_qwsOne_left := wsImp_wsOne_left; qwsImp_self_qwsImp x y z := wsImp_self_wsImp (wsImp x y) z
  qwsZero_qwsImp_qwsPos _ := by simp only [wsImp_self_wsImp]
  qwsPos_qwsZero_qwsImp_eq _ := by rw [wsImp_self_wsImp, posPart_def]
  qwsZero_qwsImp_qwsNegPart _ := by simp only [wsImp_self_wsImp]
  qwsNegPart_qwsZero_qwsImp_eq _ := by rw [wsImp_self_wsImp, negPart_def]
  qwsImp_decomp := wsImp_decomp; qwsNeg_qwsImp := wsNeg_wsImp; qwsNeg_qwsNeg := wsNeg_wsNeg
  qwsPos_qwsImp_qwsNeg := posPart_wsImp_wsNeg; qwsSup_comm' := wsSup_comm
  qwsSup_assoc' := wsSup_assoc; qwsImp_qwsSup' := wsImp_wsSup
attribute [instance 100] toQuasiWajsbergStarAlgebra

section Bridge
open QuasiWajsbergStarAlgebra
variable {M : Type*} [WajsbergStarAlgebra M] (x y : M)
@[simp, grind =] theorem qwsImp_eq_wsImp : qwsImp x y = wsImp x y := rfl

@[simp, grind =] theorem qwsNeg_eq_wsNeg : qwsNeg x = wsNeg x := rfl

@[simp, grind =] theorem qwsPos_eq_posPart : qwsPos x = posPart x := rfl

@[simp, grind =] theorem qwsNegPart_eq_negPart : qwsNegPart x = negPart x := rfl

@[simp, grind =] theorem qwsOne_eq_wsOne : (qwsOne : M) = wsOne := rfl

@[simp, grind =] theorem qwsZero_eq_wsZero : (qwsZero : M) = wsZero := rfl

@[simp, grind =] theorem qwsSup_eq_wsSup : qwsSup x y = wsSup x y := rfl

@[simp, grind =] theorem qwsLe_iff_wsLe : qwsLe x y ↔ wsLe x y := by
  rw [qwsLe_def, wsLe_def, qwsSup_eq_wsSup, qwsImp_eq_wsImp, qwsZero_eq_wsZero, wsZero_wsImp]

@[grind =] theorem qwsIsDesignated_iff_isDesignated :
    QuasiWajsbergStarAlgebra.IsDesignated x ↔ WajsbergStarAlgebra.IsDesignated x := by
  simp only [QuasiWajsbergStarAlgebra.isDesignated_iff, WajsbergStarAlgebra.isDesignated_iff,
    qwsImp_eq_wsImp, qwsOne_eq_wsOne, posPart_def]

@[simp] theorem isRegular_of_wajsbergStar : IsRegular x := wsZero_wsImp x

/-- Every `WajsbergStarAlgebra` is a regular `QuasiWajsbergStarAlgebra`. -/
theorem isRegularAlgebra_of_wajsbergStar : IsRegularAlgebra M := isRegular_of_wajsbergStar
end Bridge
end WajsbergStarAlgebra

namespace QuasiWajsbergStarAlgebra

/-- The regular subalgebra `R(W) = {x : W // IsRegular x}` of a quasi-Wajsberg* algebra `W`. -/
abbrev RegularSubalgebra (W : Type*) [QuasiWajsbergStarAlgebra W] : Type _ := {x : W // IsRegular x}

section RegularSubalgebraAPI
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

private lemma regular_sup_eq {a b : W} (ha : IsRegular a) (hb : IsRegular b) :
    let pos (x : W) := qwsImp (qwsImp x qwsOne) qwsOne
    let neg (x : W) := qwsImp (qwsImp x (qwsNeg qwsOne)) (qwsNeg qwsOne)
    qwsImp (qwsImp (pos (qwsImp (pos a) (pos b))) (neg (qwsNeg a)))
      (qwsImp (neg (qwsImp (neg b) (neg a))) (neg a)) = qwsSup a b := by
  dsimp only; rw [← qwsPos_of_isRegular ha, ← qwsPos_of_isRegular hb,
    ← qwsPos_of_isRegular (isRegular_qwsImp _ _), ← qwsNegPart_of_isRegular (isRegular_neg ha),
    ← qwsNegPart_of_isRegular hb, ← qwsNegPart_of_isRegular ha,
    ← qwsNegPart_of_isRegular (isRegular_qwsImp _ _), qwsSup_def]

/-- Equip a regular `QuasiWajsbergStarAlgebra W` with its underlying `WajsbergStarAlgebra`
structure (explicit `def` to avoid typeclass loops). -/
@[instance_reducible]
def toWajsbergStarAlgebraOfIsRegularAlgebra (h : IsRegularAlgebra W) : WajsbergStarAlgebra W where
  wsImp := qwsImp; wsNeg := qwsNeg; wsOne := qwsOne
  wsImp_contrapose := qwsImp_contrapose; wsImp_wsOne_swap := qwsImp_qwsOne_swap
  wsImp_wsOne_left := qwsImp_qwsOne_left; wsImp_self_wsImp x y := by rw [qwsImp_self, h x]
  wsImp_decomp' x y := by
    dsimp only; rw [← qwsPos_of_isRegular (h x), ← qwsPos_of_isRegular (h y),
      ← qwsNegPart_of_isRegular (h x), ← qwsNegPart_of_isRegular (h y)]; exact qwsImp_decomp x y
  wsNeg_wsImp := qwsNeg_qwsImp; wsNeg_wsNeg := qwsNeg_qwsNeg
  posPart_wsImp_wsNeg' x y := by
    dsimp only; rw [← qwsPos_of_isRegular (isRegular_qwsImp _ _), qwsPos_qwsImp_qwsNeg,
      qwsPos_of_isRegular (h x), qwsPos_of_isRegular (h y)]
  wsSup_comm' x y := by
    dsimp only; rw [regular_sup_eq (h x) (h y), regular_sup_eq (h y) (h x), qwsSup_comm]
  wsSup_assoc' x y z := by
    dsimp only; rw [regular_sup_eq (h y) (h z), regular_sup_eq (h x) (h y),
      regular_sup_eq (h x) (isRegular_qwsSup _ _), regular_sup_eq (isRegular_qwsSup _ _) (h z),
      qwsSup_assoc]
  wsImp_wsSup' x y z := by
    dsimp only; rw [regular_sup_eq (h y) (h z),
      regular_sup_eq (isRegular_qwsImp x y) (isRegular_qwsImp x z), qwsImp_qwsSup]

/-- Canonical `WajsbergStarAlgebra` structure on the regular subalgebra `R(W)`. -/
instance instWajsbergStarAlgebraRegularSubalgebra : WajsbergStarAlgebra (RegularSubalgebra W) :=
  let instQ : QuasiWajsbergStarAlgebra (RegularSubalgebra W) :=
    ofInjective Subtype.val Subtype.val_injective
      (fun x y ↦ ⟨qwsImp x.val y.val, isRegular_qwsImp x.val y.val⟩)
      (fun x ↦ ⟨qwsNeg x.val, isRegular_neg x.property⟩)
      (fun x ↦ ⟨qwsPos x.val, isRegular_qwsPos_of_isRegular x.property⟩)
      (fun x ↦ ⟨qwsNegPart x.val, isRegular_qwsNegPart_of_isRegular x.property⟩)
      ⟨qwsOne, isRegular_qwsOne⟩ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  @toWajsbergStarAlgebraOfIsRegularAlgebra
      (RegularSubalgebra W) instQ fun x ↦ Subtype.ext x.property

namespace RegularSubalgebra
open WajsbergStarAlgebra hiding posPart_def negPart_def
variable (x y : RegularSubalgebra W)
@[simp] theorem coe_wsOne : (wsOne : RegularSubalgebra W).val = qwsOne := rfl

@[simp] theorem coe_wsZero : (wsZero : RegularSubalgebra W).val = qwsZero := rfl

@[simp, grind =] theorem coe_wsNeg : (wsNeg x).val = qwsNeg x.val := rfl

@[simp, grind =] theorem coe_wsImp : (wsImp x y).val = qwsImp x.val y.val := rfl

@[simp, grind =] theorem coe_posPart : (posPart x).val = qwsPos x.val :=
    (qwsPos_of_isRegular x.property).symm

@[simp, grind =] theorem coe_negPart : (negPart x).val = qwsNegPart x.val :=
  (qwsNegPart_of_isRegular x.property).symm

@[simp, grind =] theorem coe_wsSup : (wsSup x y).val = qwsSup x.val y.val := by
  simp only [wsSup_def, coe_wsImp, coe_posPart, coe_negPart, coe_wsNeg, qwsSup_def]

@[simp, grind =] theorem wsLe_iff : wsLe x y ↔ qwsLe x.val y.val := by
  rw [wsLe_def, Subtype.ext_iff, coe_wsSup, qwsLe_def, y.property]

@[simp, grind =] theorem isDesignated_iff :
    WajsbergStarAlgebra.IsDesignated x ↔ QuasiWajsbergStarAlgebra.IsDesignated x.val := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.val, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨⟨qwsImp qwsZero c, isRegular_qwsImp _ _⟩, ?_⟩⟩
  · have hv := congrArg Subtype.val hc; rwa [WajsbergStarAlgebra.posPart_def] at hv
  · refine Subtype.ext ?_
    rw [WajsbergStarAlgebra.posPart_def, coe_wsImp, coe_wsImp, coe_wsOne, qwsImp_zero_left]
    exact hc
end RegularSubalgebra

/-- Round-trip: regular `QuasiWajsbergStarAlgebra` via `WajsbergStarAlgebra`. -/
theorem toQuasiWajsbergStarAlgebra_toWajsbergStarAlgebraOfIsRegularAlgebra
    (h : IsRegularAlgebra W) : @WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra W
      (toWajsbergStarAlgebraOfIsRegularAlgebra h) = ‹_› :=
  ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ (qwsPos_of_isRegular (h x)).symm)
    (fun x ↦ (qwsNegPart_of_isRegular (h x)).symm) rfl
end RegularSubalgebraAPI

/-- Round-trip: `WajsbergStarAlgebra` → `QuasiWajsbergStarAlgebra` → `WajsbergStarAlgebra`. -/
theorem toWajsbergStarAlgebraOfIsRegularAlgebra_toQuasiWajsbergStarAlgebra
    {M : Type*} [inst : WajsbergStarAlgebra M] :
    @toWajsbergStarAlgebraOfIsRegularAlgebra M (WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra M)
      WajsbergStarAlgebra.isRegularAlgebra_of_wajsbergStar = inst :=
  WajsbergStarAlgebra.ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl
end QuasiWajsbergStarAlgebra

/-! ### Section 4: Morphisms, Isomorphisms, Subalgebras, and Products -/

/-- Bundled quasi-Wajsberg* algebra homomorphism `f : W → V` preserving `1`, `¬`, `⁺`, `⁻`, `→`. -/
structure QuasiWajsbergStarHom (W V : Type*) [QuasiWajsbergStarAlgebra W]
    [QuasiWajsbergStarAlgebra V] where
  /-- Underlying function. -/
  toFun : W → V
  /-- Preservation of `qwsOne`. -/
  map_qwsOne' : toFun QuasiWajsbergStarAlgebra.qwsOne = QuasiWajsbergStarAlgebra.qwsOne
  /-- Preservation of `qwsNeg`. -/
  map_qwsNeg' (x : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsNeg x) = QuasiWajsbergStarAlgebra.qwsNeg (toFun x)
  /-- Preservation of `qwsPos`. -/
  map_qwsPos' (x : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsPos x) = QuasiWajsbergStarAlgebra.qwsPos (toFun x)
  /-- Preservation of `qwsNegPart`. -/
  map_qwsNegPart' (x : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsNegPart x) = QuasiWajsbergStarAlgebra.qwsNegPart (toFun x)
  /-- Preservation of `qwsImp`. -/
  map_qwsImp' (x y : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsImp x y) =
      QuasiWajsbergStarAlgebra.qwsImp (toFun x) (toFun y)

namespace QuasiWajsbergStarHom
open QuasiWajsbergStarAlgebra
variable {W V U : Type*} [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V]
  [QuasiWajsbergStarAlgebra U]

/-- Function coercion for bundled quasi-Wajsberg*-homomorphisms. -/
instance instFunLike : FunLike (QuasiWajsbergStarHom W V) W V :=
  ⟨toFun, fun | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl => rfl⟩

@[simp] theorem toFun_eq_coe (f : QuasiWajsbergStarHom W V) : f.toFun = f := rfl

@[ext] theorem ext {f g : QuasiWajsbergStarHom W V} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
section MapAPI
variable (f : QuasiWajsbergStarHom W V) (x y : W)
@[simp, grind =] theorem map_qwsOne : f qwsOne = qwsOne := f.map_qwsOne'

@[simp, grind =] theorem map_qwsNeg : f (qwsNeg x) = qwsNeg (f x) := f.map_qwsNeg' x

@[simp, grind =] theorem map_qwsPos : f (qwsPos x) = qwsPos (f x) := f.map_qwsPos' x

@[simp, grind =] theorem map_qwsNegPart : f (qwsNegPart x) = qwsNegPart (f x) := f.map_qwsNegPart' x

@[simp, grind =] theorem map_qwsImp : f (qwsImp x y) = qwsImp (f x) (f y) := f.map_qwsImp' x y

@[simp, grind =] theorem map_qwsZero : f qwsZero = qwsZero := by
  rw [qwsZero_def, map_qwsImp, map_qwsOne, qwsImp_self]

@[simp, grind =] theorem map_qwsSup : f (qwsSup x y) = qwsSup (f x) (f y) := by simp [qwsSup_def]

@[simp, grind =] theorem map_qwsInf : f (qwsInf x y) = qwsInf (f x) (f y) := by simp [qwsInf_def]
end MapAPI
theorem map_qwsLe (f : QuasiWajsbergStarHom W V) {x y : W} (h : qwsLe x y) : qwsLe (f x) (f y) := by
  rw [qwsLe_def] at h ⊢; rw [← f.map_qwsSup, h, f.map_qwsImp, f.map_qwsZero]

theorem map_isRegular (f : QuasiWajsbergStarHom W V) {x : W} (hx : IsRegular x) :
    IsRegular (f x) := by rw [isRegular_def] at hx ⊢; rw [← f.map_qwsZero, ← f.map_qwsImp, hx]

theorem map_isDesignated (f : QuasiWajsbergStarHom W V) {x : W} (hx : IsDesignated x) :
    IsDesignated (f x) := by rcases hx with ⟨c, rfl⟩; exact ⟨f c, by simp⟩

variable (W) in
/-- Identity quasi-Wajsberg*-homomorphism on `W`. -/
protected def id : QuasiWajsbergStarHom W W :=
  ⟨_root_.id, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Default endomorphism on `W` given by the identity homomorphism. -/
instance instInhabited : Inhabited (QuasiWajsbergStarHom W W) := ⟨.id W⟩

@[simp, grind =] theorem id_apply (x : W) : QuasiWajsbergStarHom.id W x = x := rfl

/-- Composition of quasi-Wajsberg*-homomorphisms. -/
def comp (g : QuasiWajsbergStarHom V U) (f : QuasiWajsbergStarHom W V) : QuasiWajsbergStarHom W U :=
  ⟨fun x ↦ g (f x), by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem comp_apply (g : QuasiWajsbergStarHom V U) (f : QuasiWajsbergStarHom W V)
    (x : W) : (g.comp f) x = g (f x) := rfl
end QuasiWajsbergStarHom

/-- View a `WajsbergStarHom` as a `QuasiWajsbergStarHom`. -/
def WajsbergStarHom.toQuasiWajsbergStarHom {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] (f : WajsbergStarHom M₁ M₂) : QuasiWajsbergStarHom M₁ M₂ :=
  ⟨f, f.map_wsOne, f.map_wsNeg, f.map_posPart, f.map_negPart, f.map_wsImp⟩

namespace QuasiWajsbergStarAlgebra
section RegularHom
variable (W : Type*) [QuasiWajsbergStarAlgebra W]
/-- Canonical surjective projection homomorphism `x ↦ ⟨0 → x, ...⟩` onto `R(W)`. -/
def regProjHom : QuasiWajsbergStarHom W (RegularSubalgebra W) where
  toFun x := ⟨qwsImp qwsZero x, isRegular_qwsImp qwsZero x⟩
  map_qwsOne' := Subtype.ext qwsZero_qwsImp_qwsOne
  map_qwsNeg' x := Subtype.ext (qwsZero_qwsImp_qwsNeg x)
  map_qwsPos' x := Subtype.ext <| by
    change qwsImp qwsZero (qwsPos x) = qwsImp (qwsImp (qwsImp qwsZero x) qwsOne) qwsOne
    rw [qwsImp_zero_left, qwsZero_def, qwsZero_qwsImp_qwsPos, qwsPos_qwsZero_qwsImp_eq]
  map_qwsNegPart' x := Subtype.ext <| by
    change qwsImp qwsZero (qwsNegPart x) =
      qwsImp (qwsImp (qwsImp qwsZero x) (qwsNeg qwsOne)) (qwsNeg qwsOne)
    rw [qwsImp_zero_left, qwsZero_def, qwsZero_qwsImp_qwsNegPart, qwsNegPart_qwsZero_qwsImp_eq]
  map_qwsImp' x y := Subtype.ext ((qwsZero_qwsImp_qwsImp x y).trans (qwsImp_zero_both x y).symm)

/-- Canonical inclusion homomorphism `R(W) → W` of the regular subalgebra. -/
def regInclHom : QuasiWajsbergStarHom (RegularSubalgebra W) W :=
  ⟨Subtype.val, rfl, fun _ ↦ rfl, fun x ↦ (qwsPos_of_isRegular x.property).symm,
    fun x ↦ (qwsNegPart_of_isRegular x.property).symm, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem coe_regProjHom (x : W) : (regProjHom W x).val = qwsImp qwsZero x := rfl

@[simp, grind =] theorem coe_regInclHom : ⇑(regInclHom W) = Subtype.val := rfl

@[simp, grind =] theorem regProjHom_comp_regInclHom :
    (regProjHom W).comp (regInclHom W) = .id (RegularSubalgebra W) :=
  QuasiWajsbergStarHom.ext fun x ↦ Subtype.ext x.property

theorem regProjHom_surjective : Function.Surjective (regProjHom W) :=
    fun r ↦ ⟨r.val, Subtype.ext r.property⟩
end RegularHom
end QuasiWajsbergStarAlgebra

/-- Bundled quasi-Wajsberg* algebra isomorphism `W ≃ V` preserving `1`, `¬`, `⁺`, `⁻`, and `→`. -/
structure QuasiWajsbergStarEquiv (W V : Type*) [QuasiWajsbergStarAlgebra W]
    [QuasiWajsbergStarAlgebra V] extends W ≃ V where
  /-- Preservation of `qwsOne`. -/
  map_qwsOne' : toFun QuasiWajsbergStarAlgebra.qwsOne = QuasiWajsbergStarAlgebra.qwsOne
  /-- Preservation of `qwsNeg`. -/
  map_qwsNeg' (x : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsNeg x) = QuasiWajsbergStarAlgebra.qwsNeg (toFun x)
  /-- Preservation of `qwsPos`. -/
  map_qwsPos' (x : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsPos x) = QuasiWajsbergStarAlgebra.qwsPos (toFun x)
  /-- Preservation of `qwsNegPart`. -/
  map_qwsNegPart' (x : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsNegPart x) = QuasiWajsbergStarAlgebra.qwsNegPart (toFun x)
  /-- Preservation of `qwsImp`. -/
  map_qwsImp' (x y : W) :
    toFun (QuasiWajsbergStarAlgebra.qwsImp x y) =
      QuasiWajsbergStarAlgebra.qwsImp (toFun x) (toFun y)

namespace QuasiWajsbergStarEquiv
open QuasiWajsbergStarAlgebra
variable {W V U : Type*} [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V]
  [QuasiWajsbergStarAlgebra U]

/-- `EquivLike` instance for bundled quasi-Wajsberg*-isomorphisms. -/
instance instEquivLike : EquivLike (QuasiWajsbergStarEquiv W V) W V where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk _ _ _ _ _ _ => cases e₂ with | mk _ _ _ _ _ _ =>
    congr; exact Equiv.coe_fn_injective h₁

@[simp] theorem coe_toEquiv (e : QuasiWajsbergStarEquiv W V) : ⇑e.toEquiv = e := rfl

@[ext] theorem ext {e₁ e₂ : QuasiWajsbergStarEquiv W V} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `QuasiWajsbergStarHom` of a `QuasiWajsbergStarEquiv`. -/
def toQuasiWajsbergStarHom (e : QuasiWajsbergStarEquiv W V) : QuasiWajsbergStarHom W V :=
  ⟨e.toFun, e.map_qwsOne', e.map_qwsNeg', e.map_qwsPos', e.map_qwsNegPart', e.map_qwsImp'⟩
section EquivAPI
variable (e : QuasiWajsbergStarEquiv W V) (x y : W)
@[simp, grind =] theorem map_qwsOne : e qwsOne = qwsOne := e.map_qwsOne'

@[simp, grind =] theorem map_qwsNeg : e (qwsNeg x) = qwsNeg (e x) := e.map_qwsNeg' x

@[simp, grind =] theorem map_qwsPos : e (qwsPos x) = qwsPos (e x) := e.map_qwsPos' x

@[simp, grind =] theorem map_qwsNegPart : e (qwsNegPart x) = qwsNegPart (e x) := e.map_qwsNegPart' x

@[simp, grind =] theorem map_qwsImp : e (qwsImp x y) = qwsImp (e x) (e y) := e.map_qwsImp' x y

@[simp, grind =] theorem map_qwsZero : e qwsZero = qwsZero := e.toQuasiWajsbergStarHom.map_qwsZero

@[simp, grind =] theorem map_qwsSup : e (qwsSup x y) = qwsSup (e x) (e y) :=
  e.toQuasiWajsbergStarHom.map_qwsSup x y

@[simp, grind =] theorem map_qwsInf : e (qwsInf x y) = qwsInf (e x) (e y) :=
  e.toQuasiWajsbergStarHom.map_qwsInf x y
end EquivAPI
variable (W) in
/-- Reflexive quasi-Wajsberg*-isomorphism. -/
protected def refl : QuasiWajsbergStarEquiv W W :=
  ⟨Equiv.refl W, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Inverse of a quasi-Wajsberg*-isomorphism. -/
def symm (e : QuasiWajsbergStarEquiv W V) : QuasiWajsbergStarEquiv V W :=
  let m₁ {f : W → W} {g : V → V} (h : ∀ x, e.toFun (f x) = g (e.toFun x)) (y : V) :
      e.invFun (g y) = f (e.invFun y) :=
    e.toEquiv.injective ((e.right_inv _).trans ((congrArg g (e.right_inv y).symm).trans (h _).symm))
  ⟨e.toEquiv.symm, e.toEquiv.injective ((e.right_inv _).trans e.map_qwsOne'.symm),
    m₁ e.map_qwsNeg', m₁ e.map_qwsPos', m₁ e.map_qwsNegPart', fun y₁ y₂ ↦ e.toEquiv.injective <| by
      change e.toFun (e.invFun (qwsImp y₁ y₂)) = e.toFun (qwsImp (e.invFun y₁) (e.invFun y₂))
      rw [e.right_inv, e.map_qwsImp', e.right_inv, e.right_inv]⟩

@[simp, grind =] theorem apply_symm_apply (e : QuasiWajsbergStarEquiv W V) (y : V) :
    e (e.symm y) = y := e.right_inv y

@[simp, grind =] theorem symm_apply_apply (e : QuasiWajsbergStarEquiv W V) (x : W) :
    e.symm (e x) = x := e.left_inv x

/-- Composition (transitivity) of quasi-Wajsberg*-isomorphisms. -/
def trans (e₁ : QuasiWajsbergStarEquiv W V) (e₂ : QuasiWajsbergStarEquiv V U) :
    QuasiWajsbergStarEquiv W U :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp⟩

/-- Construct a `QuasiWajsbergStarEquiv` from a bijective `QuasiWajsbergStarHom`. -/
noncomputable def ofBijective (f : QuasiWajsbergStarHom W V) (hf : Function.Bijective f) :
    QuasiWajsbergStarEquiv W V :=
  ⟨Equiv.ofBijective f hf, f.map_qwsOne, f.map_qwsNeg, f.map_qwsPos, f.map_qwsNegPart, f.map_qwsImp⟩

theorem isRegularAlgebra_iff (e : QuasiWajsbergStarEquiv W V) :
    IsRegularAlgebra W ↔ IsRegularAlgebra V :=
  ⟨fun h y ↦ e.apply_symm_apply y ▸ e.toQuasiWajsbergStarHom.map_isRegular (h (e.symm y)),
    fun h x ↦ e.symm_apply_apply x ▸ e.symm.toQuasiWajsbergStarHom.map_isRegular (h (e x))⟩

theorem isFlat_iff (e : QuasiWajsbergStarEquiv W V) : IsFlat W ↔ IsFlat V :=
  ⟨fun h ↦ by rw [isFlat_def, ← e.map_qwsZero, ← e.map_qwsOne, h],
    fun h ↦ by rw [isFlat_def, ← e.symm.map_qwsZero, ← e.symm.map_qwsOne, h]⟩
end QuasiWajsbergStarEquiv

/-- View a `WajsbergStarEquiv` as a `QuasiWajsbergStarEquiv`. -/
def WajsbergStarEquiv.toQuasiWajsbergStarEquiv {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] (e : WajsbergStarEquiv M₁ M₂) : QuasiWajsbergStarEquiv M₁ M₂ :=
  ⟨e.toEquiv, e.map_wsOne, e.map_wsNeg, e.map_posPart, e.map_negPart, e.map_wsImp⟩

/-- A subalgebra of a quasi-Wajsberg* algebra `W`: a subset closed under `1`, `¬`, `⁺`, `⁻`, `→`. -/
structure QuasiWajsbergStarSubalgebra (W : Type*) [QuasiWajsbergStarAlgebra W] where
  /-- Underlying subset of `W`. -/
  carrier : Set W
  /-- Containment of `1`. -/
  qwsOne_mem' : QuasiWajsbergStarAlgebra.qwsOne ∈ carrier
  /-- Closure under `qwsNeg`. -/
  qwsNeg_mem' {x : W} : x ∈ carrier → QuasiWajsbergStarAlgebra.qwsNeg x ∈ carrier
  /-- Closure under `qwsPos`. -/
  qwsPos_mem' {x : W} : x ∈ carrier → QuasiWajsbergStarAlgebra.qwsPos x ∈ carrier
  /-- Closure under `qwsNegPart`. -/
  qwsNegPart_mem' {x : W} : x ∈ carrier → QuasiWajsbergStarAlgebra.qwsNegPart x ∈ carrier
  /-- Closure under `qwsImp`. -/
  qwsImp_mem' {x y : W} :
    x ∈ carrier → y ∈ carrier → QuasiWajsbergStarAlgebra.qwsImp x y ∈ carrier

namespace QuasiWajsbergStarSubalgebra
open QuasiWajsbergStarAlgebra
variable {W V : Type*} [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V]
/-- `SetLike` instance for quasi-Wajsberg* subalgebras. -/
instance instSetLike : SetLike (QuasiWajsbergStarSubalgebra W) W :=
  ⟨carrier, fun S₁ S₂ h ↦ by cases S₁; cases S₂; congr⟩

@[ext] theorem ext {S₁ S₂ : QuasiWajsbergStarSubalgebra W} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) :
    S₁ = S₂ := SetLike.ext h
section Mem
variable (S : QuasiWajsbergStarSubalgebra W)
/-- Induced `QuasiWajsbergStarAlgebra` instance on the subtype `S` of a subalgebra. -/
instance instQuasiWajsbergStarAlgebraSubtype : QuasiWajsbergStarAlgebra S :=
  ofInjective Subtype.val Subtype.val_injective
    (fun x y ↦ ⟨qwsImp x.val y.val, S.qwsImp_mem' x.property y.property⟩)
        (fun x ↦ ⟨qwsNeg x.val, S.qwsNeg_mem' x.property⟩)
    (fun x ↦ ⟨qwsPos x.val, S.qwsPos_mem' x.property⟩)
        (fun x ↦ ⟨qwsNegPart x.val, S.qwsNegPart_mem' x.property⟩)
    ⟨qwsOne, S.qwsOne_mem'⟩ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical inclusion homomorphism `S → W` of a quasi-Wajsberg*-subalgebra. -/
def subtypeHom : QuasiWajsbergStarHom S W :=
  ⟨Subtype.val, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem qwsZero_mem : qwsZero ∈ S := S.qwsImp_mem' S.qwsOne_mem' S.qwsOne_mem'
end Mem
/-- Image subalgebra `range f` of a quasi-Wajsberg*-homomorphism `f : W → V`. -/
def range (f : QuasiWajsbergStarHom W V) : QuasiWajsbergStarSubalgebra V :=
  ⟨Set.range f, ⟨qwsOne, f.map_qwsOne⟩, by rintro _ ⟨x, rfl⟩; exact ⟨_, f.map_qwsNeg x⟩,
    by rintro _ ⟨x, rfl⟩; exact ⟨_, f.map_qwsPos x⟩,
    by rintro _ ⟨x, rfl⟩; exact ⟨_, f.map_qwsNegPart x⟩,
    by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, f.map_qwsImp x y⟩⟩

variable (W) in
/-- The set `R(W)` of regular elements packaged as a `QuasiWajsbergStarSubalgebra W`. -/
def regular : QuasiWajsbergStarSubalgebra W :=
  ⟨regularSet W, isRegular_qwsOne, isRegular_neg, isRegular_qwsPos_of_isRegular,
    isRegular_qwsNegPart_of_isRegular, fun _ _ ↦ isRegular_qwsImp _ _⟩

@[simp, grind =] theorem mem_regular_iff (x : W) : x ∈ regular W ↔ IsRegular x := Iff.rfl
end QuasiWajsbergStarSubalgebra

section Products
open QuasiWajsbergStarAlgebra

/-- Coordinatewise `QuasiWajsbergStarAlgebra` instance on binary products `W × V`. -/
instance Prod.instQuasiWajsbergStarAlgebra {W V : Type*} [QuasiWajsbergStarAlgebra W]
    [QuasiWajsbergStarAlgebra V] : QuasiWajsbergStarAlgebra (W × V) where
  qwsImp p q := (qwsImp p.1 q.1, qwsImp p.2 q.2); qwsNeg p := (qwsNeg p.1, qwsNeg p.2)
  qwsPos p := (qwsPos p.1, qwsPos p.2); qwsNegPart p := (qwsNegPart p.1, qwsNegPart p.2)
  qwsOne := (qwsOne, qwsOne)
  qwsImp_contrapose _ _ := Prod.ext (qwsImp_contrapose _ _) (qwsImp_contrapose _ _)
  qwsImp_qwsOne_swap _ _ _ := Prod.ext (qwsImp_qwsOne_swap _ _ _) (qwsImp_qwsOne_swap _ _ _)
  qwsImp_qwsOne_left _ := Prod.ext (qwsImp_qwsOne_left _) (qwsImp_qwsOne_left _)
  qwsImp_self_qwsImp _ _ _ := Prod.ext (qwsImp_self_qwsImp _ _ _) (qwsImp_self_qwsImp _ _ _)
  qwsZero_qwsImp_qwsPos _ := Prod.ext (qwsZero_qwsImp_qwsPos _) (qwsZero_qwsImp_qwsPos _)
  qwsPos_qwsZero_qwsImp_eq _ := Prod.ext (qwsPos_qwsZero_qwsImp_eq _) (qwsPos_qwsZero_qwsImp_eq _)
  qwsZero_qwsImp_qwsNegPart _ :=
    Prod.ext (qwsZero_qwsImp_qwsNegPart _) (qwsZero_qwsImp_qwsNegPart _)
  qwsNegPart_qwsZero_qwsImp_eq _ :=
    Prod.ext (qwsNegPart_qwsZero_qwsImp_eq _) (qwsNegPart_qwsZero_qwsImp_eq _)
  qwsImp_decomp _ _ := Prod.ext (qwsImp_decomp _ _) (qwsImp_decomp _ _)
  qwsNeg_qwsImp _ _ := Prod.ext (qwsNeg_qwsImp _ _) (qwsNeg_qwsImp _ _)
  qwsNeg_qwsNeg _ := Prod.ext (qwsNeg_qwsNeg _) (qwsNeg_qwsNeg _)
  qwsPos_qwsImp_qwsNeg _ _ := Prod.ext (qwsPos_qwsImp_qwsNeg _ _) (qwsPos_qwsImp_qwsNeg _ _)
  qwsSup_comm' _ _ := Prod.ext (qwsSup_comm' _ _) (qwsSup_comm' _ _)
  qwsSup_assoc' _ _ _ := Prod.ext (qwsSup_assoc' _ _ _) (qwsSup_assoc' _ _ _)
  qwsImp_qwsSup' _ _ _ := Prod.ext (qwsImp_qwsSup' _ _ _) (qwsImp_qwsSup' _ _ _)

/-- Coordinatewise `QuasiWajsbergStarAlgebra` instance on dependent products `∀ i, W i`. -/
instance Pi.instQuasiWajsbergStarAlgebra {ι : Type*} {W : ι → Type*}
    [∀ i, QuasiWajsbergStarAlgebra (W i)] : QuasiWajsbergStarAlgebra (∀ i, W i) where
  qwsImp f g i := qwsImp (f i) (g i); qwsNeg f i := qwsNeg (f i)
  qwsPos f i := qwsPos (f i); qwsNegPart f i := qwsNegPart (f i); qwsOne _ := qwsOne
  qwsImp_contrapose _ _ := funext fun _ ↦ qwsImp_contrapose _ _
  qwsImp_qwsOne_swap _ _ _ := funext fun _ ↦ qwsImp_qwsOne_swap _ _ _
  qwsImp_qwsOne_left _ := funext fun _ ↦ qwsImp_qwsOne_left _
  qwsImp_self_qwsImp _ _ _ := funext fun _ ↦ qwsImp_self_qwsImp _ _ _
  qwsZero_qwsImp_qwsPos _ := funext fun _ ↦ qwsZero_qwsImp_qwsPos _
  qwsPos_qwsZero_qwsImp_eq _ := funext fun _ ↦ qwsPos_qwsZero_qwsImp_eq _
  qwsZero_qwsImp_qwsNegPart _ := funext fun _ ↦ qwsZero_qwsImp_qwsNegPart _
  qwsNegPart_qwsZero_qwsImp_eq _ := funext fun _ ↦ qwsNegPart_qwsZero_qwsImp_eq _
  qwsImp_decomp _ _ := funext fun _ ↦ qwsImp_decomp _ _
  qwsNeg_qwsImp _ _ := funext fun _ ↦ qwsNeg_qwsImp _ _
  qwsNeg_qwsNeg _ := funext fun _ ↦ qwsNeg_qwsNeg _
  qwsPos_qwsImp_qwsNeg _ _ := funext fun _ ↦ qwsPos_qwsImp_qwsNeg _ _
  qwsSup_comm' _ _ := funext fun _ ↦ qwsSup_comm' _ _
  qwsSup_assoc' _ _ _ := funext fun _ ↦ qwsSup_assoc' _ _ _
  qwsImp_qwsSup' _ _ _ := funext fun _ ↦ qwsImp_qwsSup' _ _ _

/-- Universe-lifted `QuasiWajsbergStarAlgebra` instance on `ULift W`. -/
instance ULift.instQuasiWajsbergStarAlgebra {W : Type*} [QuasiWajsbergStarAlgebra W] :
    QuasiWajsbergStarAlgebra (ULift W) :=
  ofInjective ULift.down ULift.down_injective
    (fun x y ↦ .up (qwsImp x.down y.down)) (fun x ↦ .up (qwsNeg x.down))
    (fun x ↦ .up (qwsPos x.down)) (fun x ↦ .up (qwsNegPart x.down))
    (.up qwsOne) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pairing of two quasi-Wajsberg*-homomorphisms `f : W → V` and `g : W → U` into `V × U`. -/
def QuasiWajsbergStarHom.prod {W V U : Type*} [QuasiWajsbergStarAlgebra W]
    [QuasiWajsbergStarAlgebra V] [QuasiWajsbergStarAlgebra U] (f : QuasiWajsbergStarHom W V)
    (g : QuasiWajsbergStarHom W U) : QuasiWajsbergStarHom W (V × U) :=
  ⟨fun x ↦ (f x, g x), Prod.ext f.map_qwsOne g.map_qwsOne,
    fun x ↦ Prod.ext (f.map_qwsNeg x) (g.map_qwsNeg x),
    fun x ↦ Prod.ext (f.map_qwsPos x) (g.map_qwsPos x),
    fun x ↦ Prod.ext (f.map_qwsNegPart x) (g.map_qwsNegPart x),
    fun x y ↦ Prod.ext (f.map_qwsImp x y) (g.map_qwsImp x y)⟩

@[simp, grind =] theorem QuasiWajsbergStarHom.prod_apply {W V U : Type*}
    [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V] [QuasiWajsbergStarAlgebra U]
    (f : QuasiWajsbergStarHom W V) (g : QuasiWajsbergStarHom W U) (x : W) :
    f.prod g x = (f x, g x) := rfl
end Products

/-! ### Section 5: Syntactic Terms `QuasiWajsbergStarTerm` and `WajsbergStarTerm.evalQuasi` -/

/-- Free algebraic terms in the quasi-Wajsberg* signature `(→, ¬, ⁺, ⁻, 1)` over variables `V`. -/
inductive QuasiWajsbergStarTerm (V : Type*) : Type _ where
  /-- Variable `x ∈ V`. -/ | var (x : V) : QuasiWajsbergStarTerm V
  /-- Constant `1`. -/ | one : QuasiWajsbergStarTerm V
  /-- Negation `¬t`. -/ | neg (t : QuasiWajsbergStarTerm V) : QuasiWajsbergStarTerm V
  /-- Positive part `t⁺`. -/ | posPart (t : QuasiWajsbergStarTerm V) : QuasiWajsbergStarTerm V
  /-- Negative part `t⁻`. -/ | negPart (t : QuasiWajsbergStarTerm V) : QuasiWajsbergStarTerm V
  /-- Implication `t₁ → t₂`. -/ | imp (t₁ t₂ : QuasiWajsbergStarTerm V) : QuasiWajsbergStarTerm V
  deriving DecidableEq

namespace QuasiWajsbergStarTerm
/-- Syntactic zero constant `0 := 1 → 1`. -/
def zero {V : Type*} : QuasiWajsbergStarTerm V := .imp .one .one

/-- Syntactic derived join `t₁ ∨ t₂`. -/
def sup {V : Type*} (p q : QuasiWajsbergStarTerm V) : QuasiWajsbergStarTerm V :=
  .imp (.imp (.posPart (.imp p.posPart q.posPart)) p.neg.negPart)
    (.imp (.negPart (.imp q.negPart p.negPart)) p.negPart)

section EvalOps
variable {V α : Type*} (i : α → α → α) (n p np : α → α) (o : α) (v : V → α)
/-- Generic evaluation of a `QuasiWajsbergStarTerm V` using raw operations `(i, n, p, np, o)`. -/
def evalOps : QuasiWajsbergStarTerm V → α
  | .var x => v x | .one => o | .neg t => n (evalOps t) | .posPart t => p (evalOps t)
  | .negPart t => np (evalOps t) | .imp t₁ t₂ => i (evalOps t₁) (evalOps t₂)
section SimpOps
variable (t t₁ t₂ : QuasiWajsbergStarTerm V)
@[simp, grind =] theorem evalOps_var (x : V) : evalOps i n p np o v (.var x) = v x := rfl

@[simp, grind =] theorem evalOps_one : evalOps i n p np o v .one = o := rfl

@[simp, grind =] theorem evalOps_neg :
    evalOps i n p np o v (.neg t) = n (evalOps i n p np o v t) := rfl

@[simp, grind =] theorem evalOps_posPart :
    evalOps i n p np o v (.posPart t) = p (evalOps i n p np o v t) := rfl

@[simp, grind =] theorem evalOps_negPart :
    evalOps i n p np o v (.negPart t) = np (evalOps i n p np o v t) := rfl

@[simp, grind =] theorem evalOps_imp :
    evalOps i n p np o v (.imp t₁ t₂) =
      i (evalOps i n p np o v t₁) (evalOps i n p np o v t₂) := rfl
end SimpOps
end EvalOps

section Eval
open QuasiWajsbergStarAlgebra
variable {V W : Type*} [QuasiWajsbergStarAlgebra W] (v : V → W) (p q : QuasiWajsbergStarTerm V)
/-- Evaluation of a `QuasiWajsbergStarTerm V` in a `QuasiWajsbergStarAlgebra W`. -/
def eval (t : QuasiWajsbergStarTerm V) : W := evalOps qwsImp qwsNeg qwsPos qwsNegPart qwsOne v t

theorem eval_def (t : QuasiWajsbergStarTerm V) :
    eval v t = evalOps qwsImp qwsNeg qwsPos qwsNegPart qwsOne v t := rfl

@[simp, grind =] theorem eval_var (x : V) : eval v (.var x) = v x := rfl

@[simp, grind =] theorem eval_one : eval v .one = qwsOne := rfl

@[simp, grind =] theorem eval_neg : eval v (.neg p) = qwsNeg (eval v p) := rfl

@[simp, grind =] theorem eval_posPart : eval v (.posPart p) = qwsPos (eval v p) := rfl

@[simp, grind =] theorem eval_negPart : eval v (.negPart p) = qwsNegPart (eval v p) := rfl

@[simp, grind =] theorem eval_imp : eval v (.imp p q) = qwsImp (eval v p) (eval v q) := rfl

@[simp, grind =] theorem eval_zero : eval v .zero = qwsZero := rfl

@[simp, grind =] theorem eval_sup : eval v (p.sup q) = qwsSup (eval v p) (eval v q) := rfl
end Eval

section BindMap
variable {V U Z : Type*} (σ : V → QuasiWajsbergStarTerm U) (f : V → U)
  (p q : QuasiWajsbergStarTerm V)
/-- Simultaneous substitution of terms `σ : V → QuasiWajsbergStarTerm U`. -/
def bind (σ : V → QuasiWajsbergStarTerm U) : QuasiWajsbergStarTerm V → QuasiWajsbergStarTerm U
  | .var x => σ x | .one => .one | .neg p => .neg (bind σ p)
  | .posPart p => .posPart (bind σ p) | .negPart p => .negPart (bind σ p)
  | .imp p q => .imp (bind σ p) (bind σ q)

/-- Variable renaming along `f : V → U`. -/
def map (f : V → U) (t : QuasiWajsbergStarTerm V) : QuasiWajsbergStarTerm U :=
  bind (fun x ↦ .var (f x)) t

@[simp, grind =] theorem bind_var (x : V) : bind σ (.var x) = σ x := rfl

@[simp, grind =] theorem bind_one : bind σ .one = .one := rfl

@[simp, grind =] theorem bind_neg : bind σ (.neg p) = .neg (bind σ p) := rfl

@[simp, grind =] theorem bind_posPart : bind σ (.posPart p) = .posPart (bind σ p) := rfl

@[simp, grind =] theorem bind_negPart : bind σ (.negPart p) = .negPart (bind σ p) := rfl

@[simp, grind =] theorem bind_imp : bind σ (.imp p q) = .imp (bind σ p) (bind σ q) := rfl

@[simp, grind =] theorem bind_id (t : QuasiWajsbergStarTerm V) : bind .var t = t := by
  induction t with | var _ | one => rfl | neg _ ih | posPart _ ih | negPart _ ih => simp [ih]
                   | imp _ _ h1 h2 => simp [h1, h2]

theorem bind_bind (τ : U → QuasiWajsbergStarTerm Z) (t : QuasiWajsbergStarTerm V) :
    bind τ (bind σ t) = bind (fun x ↦ bind τ (σ x)) t := by
  induction t with | var _ | one => rfl | neg _ ih | posPart _ ih | negPart _ ih => simp [ih]
                   | imp _ _ h1 h2 => simp [h1, h2]

@[simp, grind =] theorem map_var (x : V) : map f (.var x) = .var (f x) := rfl

@[simp, grind =] theorem map_id (t : QuasiWajsbergStarTerm V) : map _root_.id t = t := bind_id t

theorem map_comp (g : U → Z) (t : QuasiWajsbergStarTerm V) : map (g ∘ f) t = map g (map f t) :=
  (bind_bind (fun x ↦ .var (f x)) (fun y ↦ .var (g y)) t).symm

@[simp, grind =] theorem evalOps_bind {α : Type*} (i : α → α → α) (n pn np : α → α) (o : α)
    (v : U → α) (t : QuasiWajsbergStarTerm V) :
    evalOps i n pn np o v (bind σ t) =
      evalOps i n pn np o (fun x ↦ evalOps i n pn np o v (σ x)) t := by
  induction t with | var _ | one => rfl | neg _ ih | posPart _ ih | negPart _ ih => simp [ih]
                   | imp _ _ h1 h2 => simp [h1, h2]

@[simp, grind =] theorem eval_bind {W : Type*} [QuasiWajsbergStarAlgebra W] (v : U → W)
    (t : QuasiWajsbergStarTerm V) : eval v (bind σ t) = eval (fun x ↦ eval v (σ x)) t :=
  evalOps_bind σ _ _ _ _ _ v t

@[simp, grind =] theorem eval_map {W : Type*} [QuasiWajsbergStarAlgebra W] (v : U → W)
    (t : QuasiWajsbergStarTerm V) : eval v (map f t) = eval (v ∘ f) t :=
  eval_bind (fun x ↦ .var (f x)) v t
end BindMap
end QuasiWajsbergStarTerm

/-- Quasi-Wajsberg* homomorphisms commute with `QuasiWajsbergStarTerm` evaluation. -/
theorem QuasiWajsbergStarHom.map_eval {V W₁ W₂ : Type*} [QuasiWajsbergStarAlgebra W₁]
    [QuasiWajsbergStarAlgebra W₂] (f : QuasiWajsbergStarHom W₁ W₂) (v : V → W₁)
    (t : QuasiWajsbergStarTerm V) :
    f (QuasiWajsbergStarTerm.eval v t) = QuasiWajsbergStarTerm.eval (fun x ↦ f (v x)) t := by
  induction t with | var _ => rfl | one => exact f.map_qwsOne
                   | neg _ ih | posPart _ ih | negPart _ ih => simp [ih]
                   | imp _ _ h1 h2 => simp [h1, h2]

namespace WajsbergStarTerm
section EvalQuasi
open QuasiWajsbergStarAlgebra
variable {V W : Type*} [QuasiWajsbergStarAlgebra W] (v : V → W) (p q : WajsbergStarTerm V)
/-- Evaluation of a `(→, ¬, 1)`-term `WajsbergStarTerm V` in any `QuasiWajsbergStarAlgebra W`. -/
def evalQuasi (t : WajsbergStarTerm V) : W := t.evalOps qwsImp qwsNeg qwsOne v

theorem evalQuasi_def (t : WajsbergStarTerm V) :
    evalQuasi v t = t.evalOps qwsImp qwsNeg qwsOne v := rfl

@[simp, grind =] theorem evalQuasi_var (x : V) : evalQuasi v (.var x) = v x := rfl

@[simp, grind =] theorem evalQuasi_one : evalQuasi v .one = qwsOne := rfl

@[simp, grind =] theorem evalQuasi_neg : evalQuasi v (.neg p) = qwsNeg (evalQuasi v p) := rfl

@[simp, grind =] theorem evalQuasi_imp :
    evalQuasi v (.imp p q) = qwsImp (evalQuasi v p) (evalQuasi v q) := rfl

@[simp, grind =] theorem evalQuasi_bot : evalQuasi v (bot : WajsbergStarTerm V) = qwsNeg qwsOne :=
  rfl

@[simp, grind =] theorem evalQuasi_zero : evalQuasi v (zero : WajsbergStarTerm V) = qwsZero := rfl

@[simp, grind =] theorem evalQuasi_bind {U : Type*} (w : U → W) (σ : V → WajsbergStarTerm U)
    (t : WajsbergStarTerm V) : evalQuasi w (bind σ t) = evalQuasi (fun x ↦ evalQuasi w (σ x)) t :=
  evalOps_bind qwsImp qwsNeg qwsOne w σ t

@[simp, grind =] theorem evalQuasi_map {U : Type*} (w : U → W) (f : V → U)
    (t : WajsbergStarTerm V) : evalQuasi w (map f t) = evalQuasi (w ∘ f) t :=
  evalOps_map qwsImp qwsNeg qwsOne w f t

@[simp, grind =] theorem evalQuasi_eq_eval {M : Type*} [WajsbergStarAlgebra M] (u : V → M)
    (t : WajsbergStarTerm V) : evalQuasi u t = eval u t := rfl
end EvalQuasi
end WajsbergStarTerm

/-- Quasi-Wajsberg* homomorphisms commute with `WajsbergStarTerm.evalQuasi`. -/
theorem QuasiWajsbergStarHom.map_evalQuasi {V W₁ W₂ : Type*} [QuasiWajsbergStarAlgebra W₁]
    [QuasiWajsbergStarAlgebra W₂] (f : QuasiWajsbergStarHom W₁ W₂) (v : V → W₁)
    (t : WajsbergStarTerm V) :
    f (WajsbergStarTerm.evalQuasi v t) = WajsbergStarTerm.evalQuasi (fun x ↦ f (v x)) t := by
  induction t with | var _ => rfl | one => exact f.map_qwsOne
                   | neg _ ih => simp [ih] | imp _ _ h1 h2 => simp [h1, h2]

/-! ### Section 6: Congruences, Quotients, and Canonical `μ`/`τ` Decomposition -/

/-- A congruence relation `θ` on a quasi-Wajsberg* algebra `W`: an equivalence relation compatible
with `qwsImp`, `qwsNeg`, `qwsPos`, and `qwsNegPart`. -/
structure QuasiWajsbergStarCon (W : Type*) [QuasiWajsbergStarAlgebra W] where
  /-- Underlying binary relation `x ~ y`. -/
  r : W → W → Prop
  /-- Reflexivity. -/
  refl' (x : W) : r x x
  /-- Symmetry. -/
  symm' {x y : W} : r x y → r y x
  /-- Transitivity. -/
  trans' {x y z : W} : r x y → r y z → r x z
  /-- Compatibility with `qwsImp`. -/
  imp_compat' {x₁ y₁ x₂ y₂ : W} :
    r x₁ y₁ → r x₂ y₂ →
      r (QuasiWajsbergStarAlgebra.qwsImp x₁ x₂) (QuasiWajsbergStarAlgebra.qwsImp y₁ y₂)
  /-- Compatibility with `qwsNeg`. -/
  neg_compat' {x y : W} :
    r x y → r (QuasiWajsbergStarAlgebra.qwsNeg x) (QuasiWajsbergStarAlgebra.qwsNeg y)
  /-- Compatibility with `qwsPos`. -/
  pos_compat' {x y : W} :
    r x y → r (QuasiWajsbergStarAlgebra.qwsPos x) (QuasiWajsbergStarAlgebra.qwsPos y)
  /-- Compatibility with `qwsNegPart`. -/
  negPart_compat' {x y : W} :
    r x y → r (QuasiWajsbergStarAlgebra.qwsNegPart x) (QuasiWajsbergStarAlgebra.qwsNegPart y)

namespace QuasiWajsbergStarCon
open QuasiWajsbergStarAlgebra
open _root_.Quotient (inductionOn inductionOn₂ inductionOn₃)
variable {W V : Type*} [QuasiWajsbergStarAlgebra W] [QuasiWajsbergStarAlgebra V]

/-- Two congruences on `W` are equal iff they relate the same pairs. -/
@[ext] theorem ext {θ₁ θ₂ : QuasiWajsbergStarCon W} (h : ∀ x y, θ₁.r x y ↔ θ₂.r x y) :
    θ₁ = θ₂ := by
  cases θ₁ with | mk r₁ _ _ _ _ _ _ _ => cases θ₂ with | mk r₂ _ _ _ _ _ _ _ =>
  have hr : r₁ = r₂ := funext fun x ↦ funext fun y ↦ propext (h x y); subst hr; rfl

section ConAPI
variable (θ : QuasiWajsbergStarCon W)
theorem refl (x : W) : θ.r x x := θ.refl' x

theorem symm {x y : W} (h : θ.r x y) : θ.r y x := θ.symm' h

theorem trans {x y z : W} (h₁ : θ.r x y) (h₂ : θ.r y z) : θ.r x z := θ.trans' h₁ h₂

theorem imp_compat {x₁ y₁ x₂ y₂ : W} (h₁ : θ.r x₁ y₁) (h₂ : θ.r x₂ y₂) :
    θ.r (qwsImp x₁ x₂) (qwsImp y₁ y₂) := θ.imp_compat' h₁ h₂

theorem neg_compat {x y : W} (h : θ.r x y) : θ.r (qwsNeg x) (qwsNeg y) := θ.neg_compat' h

theorem pos_compat {x y : W} (h : θ.r x y) : θ.r (qwsPos x) (qwsPos y) := θ.pos_compat' h

theorem negPart_compat {x y : W} (h : θ.r x y) : θ.r (qwsNegPart x) (qwsNegPart y) :=
  θ.negPart_compat' h

/-- Associated `Setoid W` of a congruence `θ`. -/
def toSetoid : Setoid W := ⟨θ.r, ⟨θ.refl, θ.symm, θ.trans⟩⟩

/-- Quotient carrier `W / θ` of a quasi-Wajsberg* algebra `W` by `θ`. -/
def Quotient : Type _ := _root_.Quotient θ.toSetoid

/-- Canonical projection `x ↦ x/θ` into `θ.Quotient`. -/
def toQuot (x : W) : θ.Quotient := _root_.Quotient.mk θ.toSetoid x

theorem sound {x y : W} (h : θ.r x y) : θ.toQuot x = θ.toQuot y := _root_.Quotient.sound h

theorem exact {x y : W} (h : θ.toQuot x = θ.toQuot y) : θ.r x y := _root_.Quotient.exact h

@[simp, grind =] theorem toQuot_eq_iff {x y : W} : θ.toQuot x = θ.toQuot y ↔ θ.r x y :=
  ⟨θ.exact, θ.sound⟩

/-- Canonical `QuasiWajsbergStarAlgebra` structure on the quotient `θ.Quotient`. -/
instance instQuasiWajsbergStarAlgebraQuotient : QuasiWajsbergStarAlgebra θ.Quotient where
  qwsImp := _root_.Quotient.lift₂ (s₁ := θ.toSetoid) (s₂ := θ.toSetoid)
    (fun x y ↦ θ.toQuot (qwsImp x y)) (fun _ _ _ _ h₁ h₂ ↦ θ.sound (θ.imp_compat h₁ h₂))
  qwsNeg := _root_.Quotient.lift (s := θ.toSetoid)
    (fun x ↦ θ.toQuot (qwsNeg x)) (fun _ _ h ↦ θ.sound (θ.neg_compat h))
  qwsPos := _root_.Quotient.lift (s := θ.toSetoid)
    (fun x ↦ θ.toQuot (qwsPos x)) (fun _ _ h ↦ θ.sound (θ.pos_compat h))
  qwsNegPart := _root_.Quotient.lift (s := θ.toSetoid)
    (fun x ↦ θ.toQuot (qwsNegPart x)) (fun _ _ h ↦ θ.sound (θ.negPart_compat h))
  qwsOne := θ.toQuot qwsOne
  qwsImp_contrapose x y := inductionOn₂ x y fun a b ↦ congrArg _ (qwsImp_contrapose a b)
  qwsImp_qwsOne_swap x y z := inductionOn₃ x y z fun a b c ↦ congrArg _ (qwsImp_qwsOne_swap a b c)
  qwsImp_qwsOne_left x := inductionOn x fun a ↦ congrArg _ (qwsImp_qwsOne_left a)
  qwsImp_self_qwsImp x y z := inductionOn₃ x y z fun a b c ↦ congrArg _ (qwsImp_self_qwsImp a b c)
  qwsZero_qwsImp_qwsPos x := inductionOn x fun a ↦ congrArg _ (qwsZero_qwsImp_qwsPos a)
  qwsPos_qwsZero_qwsImp_eq x := inductionOn x fun a ↦ congrArg _ (qwsPos_qwsZero_qwsImp_eq a)
  qwsZero_qwsImp_qwsNegPart x := inductionOn x fun a ↦ congrArg _ (qwsZero_qwsImp_qwsNegPart a)
  qwsNegPart_qwsZero_qwsImp_eq x :=
    inductionOn x fun a ↦ congrArg _ (qwsNegPart_qwsZero_qwsImp_eq a)
  qwsImp_decomp x y := inductionOn₂ x y fun a b ↦ congrArg _ (qwsImp_decomp a b)
  qwsNeg_qwsImp x y := inductionOn₂ x y fun a b ↦ congrArg _ (qwsNeg_qwsImp a b)
  qwsNeg_qwsNeg x := inductionOn x fun a ↦ congrArg _ (qwsNeg_qwsNeg a)
  qwsPos_qwsImp_qwsNeg x y := inductionOn₂ x y fun a b ↦ congrArg _ (qwsPos_qwsImp_qwsNeg a b)
  qwsSup_comm' x y := inductionOn₂ x y fun a b ↦ congrArg _ (qwsSup_comm' a b)
  qwsSup_assoc' x y z := inductionOn₃ x y z fun a b c ↦ congrArg _ (qwsSup_assoc' a b c)
  qwsImp_qwsSup' x y z := inductionOn₃ x y z fun a b c ↦ congrArg _ (qwsImp_qwsSup' a b c)

@[simp, grind =] theorem qwsImp_toQuot (x y : W) :
    qwsImp (θ.toQuot x) (θ.toQuot y) = θ.toQuot (qwsImp x y) := rfl

@[simp, grind =] theorem qwsNeg_toQuot (x : W) : qwsNeg (θ.toQuot x) = θ.toQuot (qwsNeg x) := rfl

@[simp, grind =] theorem qwsPos_toQuot (x : W) : qwsPos (θ.toQuot x) = θ.toQuot (qwsPos x) := rfl

@[simp, grind =] theorem qwsNegPart_toQuot (x : W) :
    qwsNegPart (θ.toQuot x) = θ.toQuot (qwsNegPart x) := rfl

@[simp, grind =] theorem qwsSup_toQuot (x y : W) :
    qwsSup (θ.toQuot x) (θ.toQuot y) = θ.toQuot (qwsSup x y) := rfl

/-- Canonical quotient homomorphism `W → W/θ`. -/
def mkHom : QuasiWajsbergStarHom W θ.Quotient :=
  ⟨θ.toQuot, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem mkHom_apply (x : W) : θ.mkHom x = θ.toQuot x := rfl

theorem mkHom_surjective : Function.Surjective θ.mkHom := fun q ↦ inductionOn q fun x ↦ ⟨x, rfl⟩

/-- Universal property of the quotient: descend a homomorphism constant on `θ`-classes. -/
def liftHom (f : QuasiWajsbergStarHom W V) (hf : ∀ x y, θ.r x y → f x = f y) :
    QuasiWajsbergStarHom θ.Quotient V :=
  ⟨_root_.Quotient.lift f hf, f.map_qwsOne, fun q ↦ inductionOn q f.map_qwsNeg,
    fun q ↦ inductionOn q f.map_qwsPos, fun q ↦ inductionOn q f.map_qwsNegPart,
    fun p q ↦ inductionOn₂ p q f.map_qwsImp⟩

@[simp, grind =] theorem liftHom_toQuot (f : QuasiWajsbergStarHom W V)
    (hf : ∀ x y, θ.r x y → f x = f y) (x : W) : θ.liftHom f hf (θ.toQuot x) = f x := rfl
end ConAPI

/-- Kernel congruence `ker f` of a quasi-Wajsberg*-homomorphism `f : W → V`. -/
def ker (f : QuasiWajsbergStarHom W V) : QuasiWajsbergStarCon W :=
  ⟨fun x y ↦ f x = f y, fun _ ↦ rfl, Eq.symm, Eq.trans,
    fun h₁ h₂ ↦ by simp only [f.map_qwsImp, h₁, h₂], fun h ↦ by simp only [f.map_qwsNeg, h],
    fun h ↦ by simp only [f.map_qwsPos, h], fun h ↦ by simp only [f.map_qwsNegPart, h]⟩

@[simp, grind =] theorem ker_r_iff (f : QuasiWajsbergStarHom W V) (x y : W) :
    (ker f).r x y ↔ f x = f y := Iff.rfl
end QuasiWajsbergStarCon

namespace QuasiWajsbergStarAlgebra
section CanonicalDecomposition
variable (W : Type*) [QuasiWajsbergStarAlgebra W]

/-- Canonical congruence `μ` on `W`, defined verbatim by `⟨x, y⟩ ∈ μ ↔ x ≤ y ∧ y ≤ x`. -/
def muCon : QuasiWajsbergStarCon W where
  r x y := qwsLe x y ∧ qwsLe y x
  refl' x := ⟨qwsLe_refl x, qwsLe_refl x⟩; symm' h := ⟨h.2, h.1⟩
  trans' h₁ h₂ := ⟨qwsLe_trans h₁.1 h₂.1, qwsLe_trans h₂.2 h₁.2⟩
  imp_compat' h₁ h₂ := by
    rw [qwsZero_qwsImp_eq_iff] at h₁ h₂ ⊢
    rw [qwsZero_qwsImp_qwsImp, qwsZero_qwsImp_qwsImp, ← qwsImp_zero_both, h₁, h₂, qwsImp_zero_both]
  neg_compat' h := by
    rw [qwsZero_qwsImp_eq_iff] at h ⊢; rw [qwsZero_qwsImp_qwsNeg, qwsZero_qwsImp_qwsNeg, h]
  pos_compat' h := by
    rw [qwsZero_qwsImp_eq_iff] at h ⊢; rw [qwsZero_qwsImp_qwsPos', qwsZero_qwsImp_qwsPos', h]
  negPart_compat' h := by
    rw [qwsZero_qwsImp_eq_iff] at h ⊢
    rw [qwsZero_qwsImp_qwsNegPart', qwsZero_qwsImp_qwsNegPart', h]

/-- Canonical congruence `τ` on `W`, defined verbatim by `⟨x, y⟩ ∈ τ ↔ x = y ∨ (x, y ∈ R(W))`. -/
def tauCon : QuasiWajsbergStarCon W where
  r x y := x = y ∨ (IsRegular x ∧ IsRegular y)
  refl' _ := Or.inl rfl
  symm' h := h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
  trans' h₁ h₂ := h₁.elim (fun h ↦ h ▸ h₂) fun ⟨hx, hy⟩ ↦
    h₂.elim (fun h ↦ h ▸ Or.inr ⟨hx, hy⟩) (fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩)
  imp_compat' _ _ := Or.inr ⟨isRegular_qwsImp _ _, isRegular_qwsImp _ _⟩
  neg_compat' h := h.elim (fun heq ↦ Or.inl (congrArg qwsNeg heq))
    (fun ⟨hx, hy⟩ ↦ Or.inr ⟨isRegular_neg hx, isRegular_neg hy⟩)
  pos_compat' h := h.elim (fun heq ↦ Or.inl (congrArg qwsPos heq))
    (fun ⟨hx, hy⟩ ↦ Or.inr ⟨isRegular_qwsPos_of_isRegular hx, isRegular_qwsPos_of_isRegular hy⟩)
  negPart_compat' h := h.elim (fun heq ↦ Or.inl (congrArg qwsNegPart heq))
    (fun ⟨hx, hy⟩ ↦
      Or.inr ⟨isRegular_qwsNegPart_of_isRegular hx, isRegular_qwsNegPart_of_isRegular hy⟩)

/-- The quotient `W / μ` is a regular quasi-Wajsberg* algebra. -/
theorem isRegularAlgebra_muQuotient : IsRegularAlgebra (muCon W).Quotient := fun q ↦
  _root_.Quotient.inductionOn q fun x ↦
    (muCon W).sound (qwsZero_qwsImp_eq_iff.mpr (qwsZero_qwsImp_idem x))

/-- Canonical `WajsbergStarAlgebra` structure on `W / μ` (explicit `def` to prevent diamonds). -/
@[instance_reducible]
def muQuotientWajsbergStarAlgebra : WajsbergStarAlgebra (muCon W).Quotient :=
  toWajsbergStarAlgebraOfIsRegularAlgebra (isRegularAlgebra_muQuotient W)

/-- Canonical isomorphism `W / μ ≃ R(W)` of quasi-Wajsberg* algebras. -/
def muQuotientEquivRegular : QuasiWajsbergStarEquiv (muCon W).Quotient (RegularSubalgebra W) :=
  let h := (muCon W).liftHom (regProjHom W) fun _ _ h ↦ Subtype.ext (qwsZero_qwsImp_eq_iff.mp h)
  ⟨⟨h, fun r ↦ (muCon W).toQuot r.val,
    fun q ↦ _root_.Quotient.inductionOn q fun x ↦
      (muCon W).sound (qwsZero_qwsImp_eq_iff.mpr (qwsZero_qwsImp_idem x)),
    fun r ↦ Subtype.ext r.property⟩,
    h.map_qwsOne, h.map_qwsNeg, h.map_qwsPos, h.map_qwsNegPart, h.map_qwsImp⟩

/-- Canonical `WajsbergStarEquiv` between `W / μ` (with `muQuotientWajsbergStarAlgebra`) and
`R(W)`. -/
def muQuotientWajsbergStarEquivRegular :
    @WajsbergStarEquiv (muCon W).Quotient (RegularSubalgebra W)
      (muQuotientWajsbergStarAlgebra W) _ :=
  let _ : WajsbergStarAlgebra (muCon W).Quotient := muQuotientWajsbergStarAlgebra W
  let e := muQuotientEquivRegular W
  ⟨e.toEquiv, e.map_qwsImp', e.map_qwsNeg', e.map_qwsOne'⟩

/-- The quotient `W / τ` is a flat quasi-Wajsberg* algebra. -/
theorem isFlat_tauQuotient : IsFlat (tauCon W).Quotient :=
  (tauCon W).sound (Or.inr ⟨isRegular_qwsZero, isRegular_qwsOne⟩)

/-- Canonical subdirect embedding `W → (W / μ) × (W / τ)`. -/
def subdirectEmbedHom : QuasiWajsbergStarHom W ((muCon W).Quotient × (tauCon W).Quotient) :=
  (muCon W).mkHom.prod (tauCon W).mkHom
end CanonicalDecomposition

section CanonicalDecompositionAPI
variable {W : Type*} [QuasiWajsbergStarAlgebra W]
theorem muCon_def (x y : W) : (muCon W).r x y ↔ qwsLe x y ∧ qwsLe y x := Iff.rfl

/-- Characterization of `μ`: `⟨x, y⟩ ∈ μ ↔ 0 → x = 0 → y`. -/
theorem muCon_iff_zero_imp_eq (x y : W) :
    (muCon W).r x y ↔ qwsImp qwsZero x = qwsImp qwsZero y := qwsZero_qwsImp_eq_iff

/-- `μ` coincides with the kernel congruence of `regProjHom W`. -/
theorem muCon_eq_ker_regProjHom : muCon W = QuasiWajsbergStarCon.ker (regProjHom W) := by
  ext x y; simp only [muCon_iff_zero_imp_eq, QuasiWajsbergStarCon.ker_r_iff, Subtype.ext_iff,
    coe_regProjHom]

theorem tauCon_def (x y : W) : (tauCon W).r x y ↔ x = y ∨ (IsRegular x ∧ IsRegular y) := Iff.rfl

/-- Canonical congruence intersection `μ ∩ τ = Δ` (diagonal relation). -/
theorem muCon_inf_tauCon {x y : W} (hμ : (muCon W).r x y) (hτ : (tauCon W).r x y) : x = y := by
  rw [muCon_iff_zero_imp_eq] at hμ
  rcases hτ with rfl | ⟨hx, hy⟩
  · rfl
  · rw [← hx, hμ, hy]

/-- Diagonal characterization of `μ ∩ τ`: `(⟨x, y⟩ ∈ μ ∧ ⟨x, y⟩ ∈ τ) ↔ x = y`. -/
theorem muCon_inf_tauCon_iff (x y : W) : ((muCon W).r x y ∧ (tauCon W).r x y) ↔ x = y :=
  ⟨fun ⟨hμ, hτ⟩ ↦ muCon_inf_tauCon hμ hτ, fun h ↦ h ▸ ⟨(muCon W).refl x, (tauCon W).refl x⟩⟩

@[simp, grind =] theorem subdirectEmbedHom_apply (x : W) :
    subdirectEmbedHom W x = ((muCon W).toQuot x, (tauCon W).toQuot x) := rfl

variable (W) in
/-- Injectivity of the subdirect embedding `W → (W / μ) × (W / τ)`. -/
theorem subdirectEmbedHom_injective : Function.Injective (subdirectEmbedHom W) := fun _ _ h ↦
  muCon_inf_tauCon ((muCon W).exact (congrArg Prod.fst h)) ((tauCon W).exact (congrArg Prod.snd h))
end CanonicalDecompositionAPI
end QuasiWajsbergStarAlgebra

/-! ### Section 7: Flat Models, `[Nontrivial]` Witnesses, and Diamond Consistency -/

section Witnesses
open QuasiWajsbergStarAlgebra

/-- `StandardWajsbergStar` (`Set.Icc (-1 : ℝ) 1`) is a regular quasi-Wajsberg* algebra. -/
theorem StandardWajsbergStar.isRegularAlgebra : IsRegularAlgebra (Set.Icc (-1 : ℝ) 1) :=
  WajsbergStarAlgebra.isRegularAlgebra_of_wajsbergStar

/-- `StandardWajsbergStar` is not flat (`0 ≠ 1`). -/
theorem StandardWajsbergStar.not_isFlat : ¬ IsFlat (Set.Icc (-1 : ℝ) 1) := fun h ↦ by
  have hv := congrArg Subtype.val h
  rw [WajsbergStarAlgebra.qwsZero_eq_wsZero, WajsbergStarAlgebra.qwsOne_eq_wsOne,
    StandardWajsbergStar.val_wsZero, StandardWajsbergStar.val_wsOne] at hv
  exact zero_ne_one hv

/-- Positive and negative `IsDesignated` witnesses on `StandardWajsbergStar`. -/
theorem StandardWajsbergStar.isDesignated_witness :
    IsDesignated (qwsOne : Set.Icc (-1 : ℝ) 1) ∧
      ¬ IsDesignated (qwsNeg (qwsOne : Set.Icc (-1 : ℝ) 1)) :=
  ⟨isDesignated_qwsOne, by
    rw [WajsbergStarAlgebra.qwsIsDesignated_iff_isDesignated, WajsbergStarAlgebra.qwsNeg_eq_wsNeg,
      WajsbergStarAlgebra.qwsOne_eq_wsOne]
    exact StandardWajsbergStar.not_isDesignated_neg_one⟩

/-- Separation witness on `StandardWajsbergStar`: `τ` relates `0` and `1`, whereas `μ` does not. -/
theorem StandardWajsbergStar.tauCon_ne_muCon :
    (tauCon (Set.Icc (-1 : ℝ) 1)).r qwsZero qwsOne ∧
      ¬ (muCon (Set.Icc (-1 : ℝ) 1)).r qwsZero qwsOne :=
  ⟨Or.inr ⟨isRegular_qwsZero, isRegular_qwsOne⟩, fun h ↦ by
    have h' := (muCon_iff_zero_imp_eq (qwsZero : Set.Icc (-1 : ℝ) 1) qwsOne).mp h
    rw [qwsZero_qwsImp_qwsZero, qwsZero_qwsImp_qwsOne] at h'
    exact StandardWajsbergStar.not_isFlat h'⟩

/-- Flat strong quasi-Wajsberg* algebra on `ℤ` (`a → b = 0`, `¬a = -a`, `a⁺ = 0`, `a⁻ = 0`). -/
def FlatStrongWSInt : Type := ℤ

/-- Nontriviality witness for `FlatStrongWSInt`. -/
instance FlatStrongWSInt.instNontrivial : Nontrivial FlatStrongWSInt :=
  inferInstanceAs (Nontrivial ℤ)

/-- Canonical flat strong `QuasiWajsbergStarAlgebra` instance on `FlatStrongWSInt`. -/
instance FlatStrongWSInt.instQuasiWajsbergStarAlgebra : QuasiWajsbergStarAlgebra FlatStrongWSInt :=
  ofFlat (α := ℤ) 0 (-·) (fun _ ↦ 0) (fun _ ↦ 0) neg_zero neg_neg rfl rfl

theorem FlatStrongWSInt.isFlat : IsFlat FlatStrongWSInt := rfl

theorem FlatStrongWSInt.not_isRegularAlgebra : ¬ IsRegularAlgebra FlatStrongWSInt :=
  fun h ↦ (show (0 : ℤ) ≠ 1 by decide) (h (show FlatStrongWSInt from (1 : ℤ)))

theorem FlatStrongWSInt.isStrong (x : FlatStrongWSInt) :
    qwsPos x = qwsImp qwsZero (qwsPos x) ∧ qwsNegPart x = qwsImp qwsZero (qwsNegPart x) :=
  ⟨rfl, rfl⟩

/-- Flat non-strong quasi-Wajsberg* algebra on `ℤ` (`a → b = 0`, `¬a = -a`, `a⁺ = a`, `a⁻ = a`). -/
def FlatNonStrongWSInt : Type := ℤ

/-- Nontriviality witness for `FlatNonStrongWSInt`. -/
instance FlatNonStrongWSInt.instNontrivial : Nontrivial FlatNonStrongWSInt :=
  inferInstanceAs (Nontrivial ℤ)

/-- Canonical flat non-strong `QuasiWajsbergStarAlgebra` instance on `FlatNonStrongWSInt`. -/
instance FlatNonStrongWSInt.instQuasiWajsbergStarAlgebra :
    QuasiWajsbergStarAlgebra FlatNonStrongWSInt :=
  ofFlat (α := ℤ) 0 (-·) _root_.id _root_.id neg_zero neg_neg rfl rfl

theorem FlatNonStrongWSInt.isFlat : IsFlat FlatNonStrongWSInt := rfl

theorem FlatNonStrongWSInt.not_isRegularAlgebra : ¬ IsRegularAlgebra FlatNonStrongWSInt :=
  fun h ↦ (show (0 : ℤ) ≠ 1 by decide) (h (show FlatNonStrongWSInt from (1 : ℤ)))

theorem FlatNonStrongWSInt.not_strong : ∃ x : FlatNonStrongWSInt,
    qwsPos x ≠ qwsImp qwsZero (qwsPos x) ∧ qwsNegPart x ≠ qwsImp qwsZero (qwsNegPart x) :=
  ⟨show FlatNonStrongWSInt from (1 : ℤ),
    fun h ↦ (show (1 : ℤ) ≠ 0 by decide) h, fun h ↦ (show (1 : ℤ) ≠ 0 by decide) h⟩

theorem FlatNonStrongWSInt.muCon_ne_tauCon :
    (muCon FlatNonStrongWSInt).r (show FlatNonStrongWSInt from (0 : ℤ))
      (show FlatNonStrongWSInt from (1 : ℤ)) ∧
    ¬ (tauCon FlatNonStrongWSInt).r (show FlatNonStrongWSInt from (0 : ℤ))
      (show FlatNonStrongWSInt from (1 : ℤ)) :=
  ⟨(muCon_iff_zero_imp_eq _ _).mpr rfl, fun h ↦ by
    rcases h with h1 | ⟨_, h2⟩ <;> exact (show (0 : ℤ) ≠ 1 by decide) ‹_›⟩

/-- Diamond consistency on `M₁ × M₂`, `∀ i, M i`, and `ULift M` (all hold definitionally). -/
theorem prod_toQuasiWajsbergStarAlgebra_eq {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] :
    WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra (M₁ × M₂) = Prod.instQuasiWajsbergStarAlgebra :=
  rfl

theorem pi_toQuasiWajsbergStarAlgebra_eq {ι : Type*} {M : ι → Type*}
    [∀ i, WajsbergStarAlgebra (M i)] :
    WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra (∀ i, M i) = Pi.instQuasiWajsbergStarAlgebra :=
  rfl

theorem ulift_toQuasiWajsbergStarAlgebra_eq {M : Type*} [WajsbergStarAlgebra M] :
    WajsbergStarAlgebra.toQuasiWajsbergStarAlgebra (ULift M) = ULift.instQuasiWajsbergStarAlgebra :=
  rfl
end Witnesses
