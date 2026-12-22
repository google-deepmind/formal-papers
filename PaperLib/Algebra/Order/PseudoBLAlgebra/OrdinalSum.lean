module

public import PaperLib.Algebra.Order.PseudoBLAlgebra.Defs

/-!
# Prelinear Pseudo-Hoops and Glued-Top Hoop Ordinal Sums

This module develops prelinear pseudo-hoops (`PaperLib.PrelinearPseudoHoop`) and the glued-top
hoop ordinal sum (`PaperLib.PseudoBLAlgebra.HoopOrdinalSum`) of a pseudo BL-algebra below a
prelinear pseudo-hoop:

- Every `PaperLib.PseudoBLAlgebra L` forgets `0` to a `PaperLib.PrelinearPseudoHoop L`
  (`PaperLib.PseudoBLAlgebra.toPrelinearPseudoHoop`), and its left and right dense filters
  `denseSetL L` and `denseSetR L` inherit `PrelinearPseudoHoop` structures
  (`instPrelinearPseudoHoopDenseSetL`, `instPrelinearPseudoHoopDenseSetR`).
- For any `PseudoBLAlgebra B` and `PrelinearPseudoHoop D`, `HoopOrdinalSum B D` identifies `1 : B`
  with `1 : D` and places `B \ {1}` strictly below `D`, carrying a canonical `PseudoBLAlgebra`
  structure (`pseudoBLAlgebraOfSupEqOne`) whenever `B` is nontrivial and `1 : B` is join-prime
  (`∀ a b : B, a ⊔ b = 1 → a = 1 ∨ b = 1`, in particular whenever `B` is linearly ordered).

## Main definitions

- `PaperLib.PrelinearPseudoHoop`, `PaperLib.PseudoBLAlgebra.toPrelinearPseudoHoop`,
  `PaperLib.PseudoBLAlgebra.instPrelinearPseudoHoopDenseSetL`,
  `PaperLib.PseudoBLAlgebra.instPrelinearPseudoHoopDenseSetR`.
- `PaperLib.PseudoBLAlgebra.HoopOrdinalSum`, `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.inl`,
  `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.inr`,
  `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.latticeOfSupEqOne`,
  `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.pseudoBLAlgebraOfSupEqOne`.

## Main results

- `PaperLib.PrelinearPseudoHoop.le_iff_impL_eq_one`,
  `PaperLib.PrelinearPseudoHoop.le_iff_impR_eq_one`,
  `PaperLib.PseudoBLAlgebra.impL_mem_denseSetL`,
  `PaperLib.PseudoBLAlgebra.impR_mem_denseSetR`.
- `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.inl_one_eq_inr_one`,
  `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.lower_le_upper`,
  `PaperLib.PseudoBLAlgebra.HoopOrdinalSum.not_upper_le_lower`.

## References

- P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra 181 (2003), 105–129, DOI `10.1016/s0022-4049(02)00329-8`.
- A. Dvurečenskij, *Aglianò–Montagna type decomposition of linear pseudo hoops and its
  applications*, Journal of Pure and Applied Algebra 211 (2007), 851–861,
  DOI `10.1016/j.jpaa.2007.03.011`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics 151, Elsevier,
  Amsterdam, 2007, DOI `10.1016/s0049-237x(07)x8002-9`.
- A. Dvurečenskij and S. Pulmannová, *New Trends in Quantum Structures*, Mathematics and Its
  Applications 516, Kluwer Academic Publishers, Dordrecht, 2000, DOI `10.1007/978-94-017-2422-7`.
* Surdive Atamewoue Tsafack, Arnaud Fobasso Tchinda, Yuming Feng, Selestin Ndjeya, *A non
  commutative generalization BL-rings*, arXiv:2104.08907 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

section PrelinearPseudoHoops

/-- A *prelinear pseudo-hoop* `(H, ⊓, ⊔, *, impL, impR, 1)` is a `0`-free integral residuated
lattice satisfying two-sided divisibility and two-sided prelinearity, with greatest element `1`. -/
class PrelinearPseudoHoop (H : Type*) where
  /-- Underlying `Lattice` structure. -/
  toLattice : Lattice H := by infer_instance
  /-- Underlying `OrderTop` structure. -/
  toOrderTop : @OrderTop H toLattice.toPartialOrder.toLE := by infer_instance
  /-- Underlying `Monoid` structure. -/
  toMonoid : Monoid H := by infer_instance
  /-- The multiplicative identity `1` is the greatest element `⊤` of the lattice. -/
  one_eq_top :
    @OfNat.ofNat H (nat_lit 1) (@One.toOfNat1 H toMonoid.toOne) =
      @Top.top H toOrderTop.toTop
  /-- Left implication `impL a b`, adjoint to right multiplication `· * a`. -/
  impL : H → H → H
  /-- Right implication `impR a b`, adjoint to left multiplication `a * ·`. -/
  impR : H → H → H
  /-- Left residuation adjunction: `c ≤ impL a b ↔ c * a ≤ b`. -/
  le_impL_iff :
    ∀ a b c : H,
      @LE.le H toLattice.toPartialOrder.toLE c (impL a b) ↔
        @LE.le H toLattice.toPartialOrder.toLE (@HMul.hMul H H H (@instHMul H toMonoid.toMul) c a) b
  /-- Right residuation adjunction: `c ≤ impR a b ↔ a * c ≤ b`. -/
  le_impR_iff :
    ∀ a b c : H,
      @LE.le H toLattice.toPartialOrder.toLE c (impR a b) ↔
        @LE.le H toLattice.toPartialOrder.toLE (@HMul.hMul H H H (@instHMul H toMonoid.toMul) a c) b
  /-- Left divisibility: `a ⊓ b = impL a b * a`. -/
  inf_eq_impL_mul :
    ∀ a b : H,
      @Min.min H toLattice.toSemilatticeInf.toMin a b =
        @HMul.hMul H H H (@instHMul H toMonoid.toMul) (impL a b) a
  /-- Right divisibility: `a ⊓ b = a * impR a b`. -/
  inf_eq_mul_impR :
    ∀ a b : H,
      @Min.min H toLattice.toSemilatticeInf.toMin a b =
        @HMul.hMul H H H (@instHMul H toMonoid.toMul) a (impR a b)
  /-- Left prelinearity: `impL a b ⊔ impL b a = 1`. -/
  impL_sup_impL :
    ∀ a b : H,
      @Max.max H toLattice.toSemilatticeSup.toMax (impL a b) (impL b a) =
        @OfNat.ofNat H (nat_lit 1) (@One.toOfNat1 H toMonoid.toOne)
  /-- Right prelinearity: `impR a b ⊔ impR b a = 1`. -/
  impR_sup_impR :
    ∀ a b : H,
      @Max.max H toLattice.toSemilatticeSup.toMax (impR a b) (impR b a) =
        @OfNat.ofNat H (nat_lit 1) (@One.toOfNat1 H toMonoid.toOne)

/-- Underlying `Lattice` of a `PrelinearPseudoHoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instLatticeOfPrelinearPseudoHoop {H : Type*}
    [h : PrelinearPseudoHoop H] : Lattice H :=
  h.toLattice

/-- Underlying `OrderTop` of a `PrelinearPseudoHoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instOrderTopOfPrelinearPseudoHoop {H : Type*}
    [h : PrelinearPseudoHoop H] : OrderTop H :=
  h.toOrderTop

/-- Underlying `Monoid` of a `PrelinearPseudoHoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instMonoidOfPrelinearPseudoHoop {H : Type*}
    [h : PrelinearPseudoHoop H] : Monoid H :=
  h.toMonoid

namespace PrelinearPseudoHoop

variable {H : Type*} [PrelinearPseudoHoop H]

@[simp] lemma le_one (a : H) : a ≤ 1 := one_eq_top (H := H) ▸ le_top

@[simp, grind =] lemma one_le_iff {a : H} : 1 ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

lemma impL_mul_le (a b : H) : impL a b * a ≤ b := (le_impL_iff a b (impL a b)).mp le_rfl

lemma mul_impR_le (a b : H) : a * impR a b ≤ b := (le_impR_iff a b (impR a b)).mp le_rfl

lemma le_impL_mul (a b : H) : a ≤ impL b (a * b) := (le_impL_iff b (a * b) a).mpr le_rfl

lemma le_impR_mul (a b : H) : a ≤ impR b (b * a) := (le_impR_iff b (b * a) a).mpr le_rfl

lemma le_iff_impL_eq_one {a b : H} : a ≤ b ↔ impL a b = 1 := by
  rw [← one_le_iff, le_impL_iff, one_mul]

lemma impL_eq_one_iff {a b : H} : impL a b = 1 ↔ a ≤ b := le_iff_impL_eq_one.symm

lemma le_iff_impR_eq_one {a b : H} : a ≤ b ↔ impR a b = 1 := by
  rw [← one_le_iff, le_impR_iff, mul_one]

lemma impR_eq_one_iff {a b : H} : impR a b = 1 ↔ a ≤ b := le_iff_impR_eq_one.symm

lemma mul_le_mul_right {a b : H} (h : a ≤ b) (c : H) : a * c ≤ b * c :=
  (le_impL_iff c (b * c) a).mp (h.trans (le_impL_mul b c))

lemma mul_le_mul_left {a b : H} (h : a ≤ b) (c : H) : c * a ≤ c * b :=
  (le_impR_iff c (c * b) a).mp (h.trans (le_impR_mul b c))

lemma mul_le_left (a b : H) : a * b ≤ a := (mul_le_mul_left (le_one b) a).trans_eq (mul_one a)

lemma mul_le_right (a b : H) : a * b ≤ b := (mul_le_mul_right (le_one a) b).trans_eq (one_mul b)

@[simp, grind =] lemma one_impL (a : H) : impL 1 a = a :=
  le_antisymm ((mul_one (impL 1 a)).symm.trans_le (impL_mul_le 1 a))
    ((le_impL_iff 1 a a).mpr (mul_one a).le)

@[simp, grind =] lemma one_impR (a : H) : impR 1 a = a :=
  le_antisymm ((one_mul (impR 1 a)).symm.trans_le (mul_impR_le 1 a))
    ((le_impR_iff 1 a a).mpr (one_mul a).le)

@[simp, grind =] lemma impL_one (a : H) : impL a 1 = 1 := impL_eq_one_iff.mpr (le_one a)

@[simp, grind =] lemma impR_one (a : H) : impR a 1 = 1 := impR_eq_one_iff.mpr (le_one a)

end PrelinearPseudoHoop

namespace PseudoBLAlgebra

/-- Every `PseudoBLAlgebra L` forgets `0` to a `PrelinearPseudoHoop L` sharing `Lattice`,
`OrderTop`, and `Monoid` definitionally. -/
@[expose, instance_reducible]
def toPrelinearPseudoHoop (L : Type*) [PseudoBLAlgebra L] : PrelinearPseudoHoop L where
  one_eq_top := PseudoBLAlgebra.one_eq_top
  impL := PseudoBLAlgebra.impL
  impR := PseudoBLAlgebra.impR
  le_impL_iff := PseudoBLAlgebra.le_impL_iff
  le_impR_iff := PseudoBLAlgebra.le_impR_iff
  inf_eq_impL_mul := PseudoBLAlgebra.inf_eq_impL_mul
  inf_eq_mul_impR := PseudoBLAlgebra.inf_eq_mul_impR
  impL_sup_impL := PseudoBLAlgebra.impL_sup_impL
  impR_sup_impR := PseudoBLAlgebra.impR_sup_impR

section DenseSubhoops

variable {L : Type*} [PseudoBLAlgebra L]

lemma sup_mem_denseSetL {a b : L} (ha : a ∈ denseSetL L) (_hb : b ∈ denseSetL L) :
    a ⊔ b ∈ denseSetL L := mem_denseSetL_of_le ha le_sup_left

lemma sup_mem_denseSetR {a b : L} (ha : a ∈ denseSetR L) (_hb : b ∈ denseSetR L) :
    a ⊔ b ∈ denseSetR L := mem_denseSetR_of_le ha le_sup_left

lemma impL_mem_denseSetL (a : L) {b : L} (hb : b ∈ denseSetL L) :
    impL a b ∈ denseSetL L :=
  mem_denseSetL_of_le hb ((le_impL_iff a b b).mpr (mul_le_left b a))

lemma impR_mem_denseSetL (a : L) {b : L} (hb : b ∈ denseSetL L) :
    impR a b ∈ denseSetL L :=
  mem_denseSetL_of_le hb ((le_impR_iff a b b).mpr (mul_le_right a b))

lemma impL_mem_denseSetR (a : L) {b : L} (hb : b ∈ denseSetR L) :
    impL a b ∈ denseSetR L :=
  mem_denseSetR_of_le hb ((le_impL_iff a b b).mpr (mul_le_left b a))

lemma impR_mem_denseSetR (a : L) {b : L} (hb : b ∈ denseSetR L) :
    impR a b ∈ denseSetR L :=
  mem_denseSetR_of_le hb ((le_impR_iff a b b).mpr (mul_le_right a b))

/-- Canonical `PrelinearPseudoHoop` structure on the left-dense filter `denseSetL L`. -/
instance instPrelinearPseudoHoopDenseSetL : PrelinearPseudoHoop (denseSetL L) where
  toLattice :=
    { sup x y := ⟨x.val ⊔ y.val, sup_mem_denseSetL x.property y.property⟩
      inf x y := ⟨x.val ⊓ y.val, inf_mem_denseSetL x.property y.property⟩
      le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
      le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
      sup_le _ _ _ := sup_le
      inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
      inf_le_right x y := inf_le_right (a := x.val) (b := y.val)
      le_inf _ _ _ := le_inf }
  toOrderTop :=
    { top := ⟨1, one_mem_denseSetL⟩
      le_top x := le_one x.val }
  toMonoid :=
    { one := ⟨1, one_mem_denseSetL⟩
      mul x y := ⟨x.val * y.val, mul_mem_denseSetL x.property y.property⟩
      mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
      one_mul x := Subtype.ext (one_mul x.val)
      mul_one x := Subtype.ext (mul_one x.val)
      npow n x := ⟨x.val ^ n, by induction n with
        | zero => rw [pow_zero]; exact one_mem_denseSetL
        | succ k ih => rw [pow_succ]; exact mul_mem_denseSetL ih x.property⟩
      npow_zero x := Subtype.ext (pow_zero x.val)
      npow_succ n x := Subtype.ext (pow_succ x.val n) }
  one_eq_top := rfl
  impL x y := ⟨impL x.val y.val, impL_mem_denseSetL x.val y.property⟩
  impR x y := ⟨impR x.val y.val, impR_mem_denseSetL x.val y.property⟩
  le_impL_iff x y z := le_impL_iff x.val y.val z.val
  le_impR_iff x y z := le_impR_iff x.val y.val z.val
  inf_eq_impL_mul x y := Subtype.ext (inf_eq_impL_mul x.val y.val)
  inf_eq_mul_impR x y := Subtype.ext (inf_eq_mul_impR x.val y.val)
  impL_sup_impL x y := Subtype.ext (impL_sup_impL x.val y.val)
  impR_sup_impR x y := Subtype.ext (impR_sup_impR x.val y.val)

/-- Canonical `PrelinearPseudoHoop` structure on the right-dense filter `denseSetR L`. -/
instance instPrelinearPseudoHoopDenseSetR : PrelinearPseudoHoop (denseSetR L) where
  toLattice :=
    { sup x y := ⟨x.val ⊔ y.val, sup_mem_denseSetR x.property y.property⟩
      inf x y := ⟨x.val ⊓ y.val, inf_mem_denseSetR x.property y.property⟩
      le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
      le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
      sup_le _ _ _ := sup_le
      inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
      inf_le_right x y := inf_le_right (a := x.val) (b := y.val)
      le_inf _ _ _ := le_inf }
  toOrderTop :=
    { top := ⟨1, one_mem_denseSetR⟩
      le_top x := le_one x.val }
  toMonoid :=
    { one := ⟨1, one_mem_denseSetR⟩
      mul x y := ⟨x.val * y.val, mul_mem_denseSetR x.property y.property⟩
      mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
      one_mul x := Subtype.ext (one_mul x.val)
      mul_one x := Subtype.ext (mul_one x.val)
      npow n x := ⟨x.val ^ n, by induction n with
        | zero => rw [pow_zero]; exact one_mem_denseSetR
        | succ k ih => rw [pow_succ]; exact mul_mem_denseSetR ih x.property⟩
      npow_zero x := Subtype.ext (pow_zero x.val)
      npow_succ n x := Subtype.ext (pow_succ x.val n) }
  one_eq_top := rfl
  impL x y := ⟨impL x.val y.val, impL_mem_denseSetR x.val y.property⟩
  impR x y := ⟨impR x.val y.val, impR_mem_denseSetR x.val y.property⟩
  le_impL_iff x y z := le_impL_iff x.val y.val z.val
  le_impR_iff x y z := le_impR_iff x.val y.val z.val
  inf_eq_impL_mul x y := Subtype.ext (inf_eq_impL_mul x.val y.val)
  inf_eq_mul_impR x y := Subtype.ext (inf_eq_mul_impR x.val y.val)
  impL_sup_impL x y := Subtype.ext (impL_sup_impL x.val y.val)
  impR_sup_impR x y := Subtype.ext (impR_sup_impR x.val y.val)

end DenseSubhoops

end PseudoBLAlgebra

end PrelinearPseudoHoops

section HoopOrdinalSum

namespace PseudoBLAlgebra

/-- The glued-top *hoop ordinal sum* `HoopOrdinalSum B D` (`B ⊕ D`) of a lower component `B`
(`One B`) and an upper component `D`, placing non-unit elements `{b : B // b ≠ 1}` strictly below
all elements of `D` so that `1 : B` is identified with `1 : D`. -/
inductive HoopOrdinalSum (B D : Type*) [One B] : Type _
  /-- Non-unit element `b ≠ 1` of the lower component `B`. -/
  | lower (b : B) (hb : b ≠ 1) : HoopOrdinalSum B D
  /-- Element `d` of the upper component `D` (with `upper 1` serving as the shared unit `1`). -/
  | upper (d : D) : HoopOrdinalSum B D

namespace HoopOrdinalSum

section CarrierAndOrder

variable {B D : Type*} [PseudoBLAlgebra B] [PrelinearPseudoHoop D]

/-- Canonical embedding of the lower `PseudoBLAlgebra B` into `HoopOrdinalSum B D`, sending `1 : B`
to `upper 1`. -/
@[expose] noncomputable def inl (b : B) : HoopOrdinalSum B D := by
  classical
  exact if hb : b = 1 then upper 1 else lower b hb

/-- Canonical embedding of the upper `PrelinearPseudoHoop D` into `HoopOrdinalSum B D`. -/
@[expose] def inr (d : D) : HoopOrdinalSum B D := upper d

@[simp, grind =] lemma inl_one : (inl (1 : B) : HoopOrdinalSum B D) = upper 1 := by
  classical simp [inl]

lemma inl_of_ne_one {b : B} (hb : b ≠ 1) : (inl b : HoopOrdinalSum B D) = lower b hb := by
  classical exact dite_eq_right_of_eq_false (eq_false hb)

@[simp, grind =] lemma inr_one : (inr (1 : D) : HoopOrdinalSum B D) = upper 1 := rfl

lemma inl_one_eq_inr_one : (inl (1 : B) : HoopOrdinalSum B D) = inr (1 : D) := inl_one

theorem inl_injective : Function.Injective (inl (B := B) (D := D)) := by
  intro a b hab
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · exact ha.trans hb.symm
  · rw [ha, inl_one, inl_of_ne_one hb] at hab; cases hab
  · rw [hb, inl_one, inl_of_ne_one ha] at hab; cases hab
  · rw [inl_of_ne_one ha, inl_of_ne_one hb] at hab; injection hab

omit [PseudoBLAlgebra B] [PrelinearPseudoHoop D] in
theorem inr_injective {B' D' : Type*} [One B'] :
    Function.Injective (fun d : D' ↦ (upper d : HoopOrdinalSum B' D')) :=
  fun _ _ h ↦ by injection h

/-- Order relation on `HoopOrdinalSum B D`: `lower a _ ≤ lower b _` iff `a ≤ b`, every `lower a _`
is strictly below every `upper d`, and `upper d₁ ≤ upper d₂` iff `d₁ ≤ d₂`. -/
@[expose] protected def Le : HoopOrdinalSum B D → HoopOrdinalSum B D → Prop
  | lower a _, lower b _ => a ≤ b
  | lower _ _, upper _ => True
  | upper _, lower _ _ => False
  | upper d₁, upper d₂ => d₁ ≤ d₂

instance instPartialOrder : PartialOrder (HoopOrdinalSum B D) where
  le := HoopOrdinalSum.Le
  le_refl x := by cases x with | lower a _ => exact le_rfl | upper d => exact le_rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact le_trans hxy hyz
    · trivial
    · cases hyz
    · trivial
    · cases hxy
    · cases hxy
    · cases hyz
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · congr 1; exact le_antisymm hxy hyx
    · cases hyx
    · cases hxy
    · congr 1; exact le_antisymm hxy hyx

@[simp, grind =] lemma lower_le_lower {a b : B} {ha : a ≠ 1} {hb : b ≠ 1} :
    (lower a ha : HoopOrdinalSum B D) ≤ lower b hb ↔ a ≤ b := Iff.rfl

@[simp] lemma lower_le_upper (a : B) (ha : a ≠ 1) (d : D) :
    (lower a ha : HoopOrdinalSum B D) ≤ upper d := trivial

@[simp] lemma not_upper_le_lower (d : D) (a : B) (ha : a ≠ 1) :
    ¬ ((upper d : HoopOrdinalSum B D) ≤ lower a ha) := id

@[simp, grind =] lemma upper_le_upper {d₁ d₂ : D} :
    (upper d₁ : HoopOrdinalSum B D) ≤ upper d₂ ↔ d₁ ≤ d₂ := Iff.rfl

@[simp, grind =] lemma inl_le_inl {a b : B} :
    (inl a : HoopOrdinalSum B D) ≤ inl b ↔ a ≤ b := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · subst ha hb; simp
  · subst ha; rw [inl_one, inl_of_ne_one hb]
    exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hb (one_le_iff.mp h))⟩
  · subst hb; rw [inl_of_ne_one ha, inl_one]; exact ⟨fun _ ↦ le_one a, fun _ ↦ trivial⟩
  · rw [inl_of_ne_one ha, inl_of_ne_one hb]; rfl

/-- Join on `HoopOrdinalSum B D` when `1 : B` is join-prime (`∀ a b : B, a ⊔ b = 1 → a = 1 ∨ b = 1`,
which holds whenever `B` is linearly ordered): `B \ {1}` is closed under `⊔`. -/
@[expose] protected def sup (hsup : ∀ a b : B, a ⊔ b = 1 → a = 1 ∨ b = 1) :
    HoopOrdinalSum B D → HoopOrdinalSum B D → HoopOrdinalSum B D
  | lower a ha, lower b hb =>
      lower (a ⊔ b) (fun h ↦ (hsup a b h).elim ha hb)
  | lower _ _, upper d => upper d
  | upper d, lower _ _ => upper d
  | upper d₁, upper d₂ => upper (d₁ ⊔ d₂)

/-- Canonical `Lattice` structure on `HoopOrdinalSum B D` when `1 : B` is join-prime. -/
@[expose, instance_reducible]
def latticeOfSupEqOne (hsup : ∀ a b : B, a ⊔ b = 1 → a = 1 ∨ b = 1) :
    Lattice (HoopOrdinalSum B D) where
  sup := HoopOrdinalSum.sup hsup
  inf x y := match x, y with
    | lower a ha, lower b _ => lower (a ⊓ b) (fun h ↦ ha (one_le_iff.mp (h ▸ inf_le_left)))
    | lower a ha, upper _ => lower a ha
    | upper _, lower b hb => lower b hb
    | upper d₁, upper d₂ => upper (d₁ ⊓ d₂)
  le_sup_left x y := by
    cases x with
    | lower a ha => cases y with | lower b _ => exact le_sup_left | upper _ => trivial
    | upper d₁ => cases y with | lower _ _ => exact le_rfl | upper _ => exact le_sup_left
  le_sup_right x y := by
    cases x with
    | lower _ _ => cases y with | lower b hb => exact le_sup_right | upper _ => exact le_rfl
    | upper _ => cases y with | lower _ _ => trivial | upper _ => exact le_sup_right
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z
    · exact sup_le hxz hyz
    · trivial
    · cases hyz
    · exact hyz
    · cases hxz
    · exact hxz
    · cases hxz
    · exact sup_le hxz hyz
  inf_le_left x y := by
    cases x <;> cases y
    · exact inf_le_left
    · exact le_rfl
    · trivial
    · exact inf_le_left
  inf_le_right x y := by
    cases x <;> cases y
    · exact inf_le_right
    · trivial
    · exact le_rfl
    · exact inf_le_right
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z
    · exact le_inf hxy hxz
    · exact hxy
    · exact hxz
    · trivial
    · cases hxy
    · cases hxy
    · cases hxz
    · exact le_inf hxy hxz

instance instOrderTop : OrderTop (HoopOrdinalSum B D) where
  top := upper 1
  le_top x := by
    cases x with
    | lower _ _ => trivial
    | upper d => exact PrelinearPseudoHoop.le_one d

noncomputable instance instBoundedOrder [Nontrivial B] : BoundedOrder (HoopOrdinalSum B D) where
  __ := instOrderTop
  bot := lower 0 zero_ne_one_of_nontrivial
  bot_le x := by
    cases x with
    | lower a _ => exact zero_le a
    | upper _ => trivial

/-- Multiplication on `HoopOrdinalSum B D`: inside `B \ {1}` uses `B`-multiplication, inside `D`
uses `D`-multiplication, and cross-products `lower a ha * upper d` and `upper d * lower a ha` act
absorptively as `lower a ha`. -/
@[expose] protected def mul : HoopOrdinalSum B D → HoopOrdinalSum B D → HoopOrdinalSum B D
  | lower a ha, lower b _ =>
      lower (a * b) (fun h ↦ ha (one_le_iff.mp (h ▸ mul_le_left a b)))
  | lower a ha, upper _ => lower a ha
  | upper _, lower b hb => lower b hb
  | upper d₁, upper d₂ => upper (d₁ * d₂)

omit [PrelinearPseudoHoop D] in
private lemma lower_eq_of_eq {a₁ a₂ : B} {h₁ : a₁ ≠ 1} {h₂ : a₂ ≠ 1} (h : a₁ = a₂) :
    (lower a₁ h₁ : HoopOrdinalSum B D) = lower a₂ h₂ := by subst h; rfl

instance instMonoid : Monoid (HoopOrdinalSum B D) where
  mul := HoopOrdinalSum.mul
  one := upper 1
  mul_assoc x y z := by
    cases x with
    | lower a ha => cases y with
      | lower b hb => cases z with
        | lower c hc => exact lower_eq_of_eq (mul_assoc a b c)
        | upper _ => rfl
      | upper _ => cases z with
        | lower c hc => rfl
        | upper _ => rfl
    | upper d₁ => cases y with
      | lower b hb => cases z with
        | lower c hc => rfl
        | upper _ => rfl
      | upper d₂ => cases z with
        | lower c hc => rfl
        | upper d₃ => exact congrArg upper (mul_assoc d₁ d₂ d₃)
  one_mul x := by cases x with | lower _ _ => rfl | upper d => exact congrArg upper (one_mul d)
  mul_one x := by cases x with | lower _ _ => rfl | upper d => exact congrArg upper (mul_one d)

/-- Left implication on `HoopOrdinalSum B D`. -/
@[expose] protected noncomputable def impL :
    HoopOrdinalSum B D → HoopOrdinalSum B D → HoopOrdinalSum B D
  | lower a _, lower b _ => inl (PseudoBLAlgebra.impL a b)
  | lower _ _, upper _ => upper 1
  | upper _, lower b hb => lower b hb
  | upper d₁, upper d₂ => upper (PrelinearPseudoHoop.impL d₁ d₂)

/-- Right implication on `HoopOrdinalSum B D`. -/
@[expose] protected noncomputable def impR :
    HoopOrdinalSum B D → HoopOrdinalSum B D → HoopOrdinalSum B D
  | lower a _, lower b _ => inl (PseudoBLAlgebra.impR a b)
  | lower _ _, upper _ => upper 1
  | upper _, lower b hb => lower b hb
  | upper d₁, upper d₂ => upper (PrelinearPseudoHoop.impR d₁ d₂)

/-- Canonical `PseudoBLAlgebra` structure on the glued-top hoop ordinal sum `HoopOrdinalSum B D`
for any nontrivial `PseudoBLAlgebra B` whose top `1` is join-prime (`∀ a b : B, a ⊔ b = 1 →
a = 1 ∨ b = 1`, in particular any linearly ordered `B`) and any `PrelinearPseudoHoop D`. -/
@[expose, instance_reducible]
noncomputable def pseudoBLAlgebraOfSupEqOne [Nontrivial B]
    (hsup : ∀ a b : B, a ⊔ b = 1 → a = 1 ∨ b = 1) :
    PseudoBLAlgebra (HoopOrdinalSum B D) where
  toLattice := latticeOfSupEqOne hsup
  toBoundedOrder := instBoundedOrder
  toMonoid := instMonoid
  toZero := ⟨lower 0 zero_ne_one_of_nontrivial⟩
  zero_eq_bot := rfl
  one_eq_top := rfl
  impL := HoopOrdinalSum.impL
  impR := HoopOrdinalSum.impR
  le_impL_iff x y z := by
    cases x with
    | lower a ha => cases y with
      | lower b hb => cases z with
        | lower c hc =>
          change lower c hc ≤ inl (PseudoBLAlgebra.impL a b) ↔ lower (c * a) _ ≤ lower b hb
          rw [← inl_of_ne_one hc, inl_le_inl, lower_le_lower]
          exact PseudoBLAlgebra.le_impL_iff a b c
        | upper d =>
          change upper d ≤ inl (PseudoBLAlgebra.impL a b) ↔ lower a ha ≤ lower b hb
          by_cases hab : a ≤ b
          · rw [(PseudoBLAlgebra.le_iff_impL_eq_one (a := a) (b := b)).mp hab, inl_one]
            exact ⟨fun _ ↦ hab, fun _ ↦ PrelinearPseudoHoop.le_one d⟩
          · have hne : PseudoBLAlgebra.impL a b ≠ 1 :=
              fun h1 ↦ hab ((PseudoBLAlgebra.impL_eq_one_iff (a := a) (b := b)).mp h1)
            rw [inl_of_ne_one hne]
            exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hab h)⟩
      | upper d => cases z <;> exact ⟨fun _ ↦ trivial, fun _ ↦ by
          first | trivial | exact PrelinearPseudoHoop.le_one _⟩
    | upper d₁ => cases y with
      | lower b hb => cases z with
        | lower c hc => exact Iff.rfl
        | upper d₂ =>
          change upper d₂ ≤ lower b hb ↔ upper (d₂ * d₁) ≤ lower b hb
          exact Iff.rfl
      | upper d₂ => cases z with
        | lower c hc => exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
        | upper d₃ => exact PrelinearPseudoHoop.le_impL_iff d₁ d₂ d₃
  le_impR_iff x y z := by
    cases x with
    | lower a ha => cases y with
      | lower b hb => cases z with
        | lower c hc =>
          change lower c hc ≤ inl (PseudoBLAlgebra.impR a b) ↔ lower (a * c) _ ≤ lower b hb
          rw [← inl_of_ne_one hc, inl_le_inl, lower_le_lower]
          exact PseudoBLAlgebra.le_impR_iff a b c
        | upper d =>
          change upper d ≤ inl (PseudoBLAlgebra.impR a b) ↔ lower a ha ≤ lower b hb
          by_cases hab : a ≤ b
          · rw [(PseudoBLAlgebra.le_iff_impR_eq_one (a := a) (b := b)).mp hab, inl_one]
            exact ⟨fun _ ↦ hab, fun _ ↦ PrelinearPseudoHoop.le_one d⟩
          · have hne : PseudoBLAlgebra.impR a b ≠ 1 :=
              fun h1 ↦ hab ((PseudoBLAlgebra.impR_eq_one_iff (a := a) (b := b)).mp h1)
            rw [inl_of_ne_one hne]
            exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hab h)⟩
      | upper d => cases z <;> exact ⟨fun _ ↦ trivial, fun _ ↦ by
          first | trivial | exact PrelinearPseudoHoop.le_one _⟩
    | upper d₁ => cases y with
      | lower b hb => cases z with
        | lower c hc => exact Iff.rfl
        | upper d₂ =>
          change upper d₂ ≤ lower b hb ↔ upper (d₁ * d₂) ≤ lower b hb
          exact Iff.rfl
      | upper d₂ => cases z with
        | lower c hc => exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
        | upper d₃ => exact PrelinearPseudoHoop.le_impR_iff d₁ d₂ d₃
  inf_eq_impL_mul x y := by
    cases x with
    | lower a ha => cases y with
      | lower b hb =>
        by_cases hab : a ≤ b
        · change lower (a ⊓ b) _ = HoopOrdinalSum.mul (inl (PseudoBLAlgebra.impL a b)) (lower a ha)
          rw [(PseudoBLAlgebra.le_iff_impL_eq_one (a := a) (b := b)).mp hab, inl_one]
          congr 1; exact inf_eq_left.mpr hab
        · have hne : PseudoBLAlgebra.impL a b ≠ 1 :=
            fun h1 ↦ hab ((PseudoBLAlgebra.impL_eq_one_iff (a := a) (b := b)).mp h1)
          change lower (a ⊓ b) _ = HoopOrdinalSum.mul (inl (PseudoBLAlgebra.impL a b)) (lower a ha)
          rw [inl_of_ne_one hne]
          congr 1; exact PseudoBLAlgebra.inf_eq_impL_mul a b
      | upper _ => rfl
    | upper d₁ => cases y with
      | lower b hb => rfl
      | upper d₂ => exact congrArg upper (PrelinearPseudoHoop.inf_eq_impL_mul d₁ d₂)
  inf_eq_mul_impR x y := by
    cases x with
    | lower a ha => cases y with
      | lower b hb =>
        by_cases hab : a ≤ b
        · change lower (a ⊓ b) _ = HoopOrdinalSum.mul (lower a ha) (inl (PseudoBLAlgebra.impR a b))
          rw [(PseudoBLAlgebra.le_iff_impR_eq_one (a := a) (b := b)).mp hab, inl_one]
          congr 1; exact inf_eq_left.mpr hab
        · have hne : PseudoBLAlgebra.impR a b ≠ 1 :=
            fun h1 ↦ hab ((PseudoBLAlgebra.impR_eq_one_iff (a := a) (b := b)).mp h1)
          change lower (a ⊓ b) _ = HoopOrdinalSum.mul (lower a ha) (inl (PseudoBLAlgebra.impR a b))
          rw [inl_of_ne_one hne]
          congr 1; exact PseudoBLAlgebra.inf_eq_mul_impR a b
      | upper _ => rfl
    | upper d₁ => cases y with
      | lower b hb => rfl
      | upper d₂ => exact congrArg upper (PrelinearPseudoHoop.inf_eq_mul_impR d₁ d₂)
  impL_sup_impL x y := by
    cases x with
    | lower a ha => cases y with
      | lower b hb =>
        rcases hsup _ _ (PseudoBLAlgebra.impL_sup_impL a b) with h1 | h2
        · change HoopOrdinalSum.sup hsup (inl (PseudoBLAlgebra.impL a b))
            (inl (PseudoBLAlgebra.impL b a)) = upper 1
          rw [h1, inl_one]
          by_cases h2 : PseudoBLAlgebra.impL b a = 1
          · rw [h2, inl_one]; exact congrArg upper (sup_idem 1)
          · rw [inl_of_ne_one h2]; rfl
        · change HoopOrdinalSum.sup hsup (inl (PseudoBLAlgebra.impL a b))
            (inl (PseudoBLAlgebra.impL b a)) = upper 1
          rw [h2, inl_one]
          by_cases h1 : PseudoBLAlgebra.impL a b = 1
          · rw [h1, inl_one]; exact congrArg upper (sup_idem 1)
          · rw [inl_of_ne_one h1]; rfl
      | upper _ => rfl
    | upper d₁ => cases y with
      | lower _ _ => rfl
      | upper d₂ => exact congrArg upper (PrelinearPseudoHoop.impL_sup_impL d₁ d₂)
  impR_sup_impR x y := by
    cases x with
    | lower a ha => cases y with
      | lower b hb =>
        rcases hsup _ _ (PseudoBLAlgebra.impR_sup_impR a b) with h1 | h2
        · change HoopOrdinalSum.sup hsup (inl (PseudoBLAlgebra.impR a b))
            (inl (PseudoBLAlgebra.impR b a)) = upper 1
          rw [h1, inl_one]
          by_cases h2 : PseudoBLAlgebra.impR b a = 1
          · rw [h2, inl_one]; exact congrArg upper (sup_idem 1)
          · rw [inl_of_ne_one h2]; rfl
        · change HoopOrdinalSum.sup hsup (inl (PseudoBLAlgebra.impR a b))
            (inl (PseudoBLAlgebra.impR b a)) = upper 1
          rw [h2, inl_one]
          by_cases h1 : PseudoBLAlgebra.impR a b = 1
          · rw [h1, inl_one]; exact congrArg upper (sup_idem 1)
          · rw [inl_of_ne_one h1]; rfl
      | upper _ => rfl
    | upper d₁ => cases y with
      | lower _ _ => rfl
      | upper d₂ => exact congrArg upper (PrelinearPseudoHoop.impR_sup_impR d₁ d₂)

end CarrierAndOrder
end HoopOrdinalSum
end PseudoBLAlgebra
end HoopOrdinalSum

end PaperLib
