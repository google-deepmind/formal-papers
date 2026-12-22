module

public import PaperLib.Algebra.PseudoMVAlgebra.Basic

/-!
# Principal Lower and Upper Interval Pseudo MV-Algebras and Boolean Decomposition

This module constructs the principal lower interval pseudo MV-algebra $[0, a]$
(`PseudoMVAlgebra.IntervalZero`) at any element $a \in M$, the principal upper interval pseudo
MV-algebra $[e, 1]$ (`PseudoMVAlgebra.IntervalOne`) above any Boolean element
$e \in \mathcal{B}(M)$, the canonical isomorphism $[e, 1] \simeq [0, e^-]$
(`PseudoMVAlgebra.IntervalOne.equivIntervalZeroPNegL`), and the Boolean direct-product
decomposition $M \simeq [0, e] \times [0, e^-]$
(`PseudoMVAlgebra.IsBooleanElement.prodIntervalZeroEquiv`).

## Main declarations

- `PseudoMVAlgebra.IntervalZero`, `PseudoMVAlgebra.IntervalZero.instPseudoMVAlgebra`,
  `PseudoMVAlgebra.IntervalZero.val_pMul`,
  `PseudoMVAlgebra.IntervalZero.val_pMul_eq_pMul_pNegL_add`,
  `PseudoMVAlgebra.IntervalZero.val_pNegL_of_pMul_comm`,
  `PseudoMVAlgebra.IntervalZero.val_pNegR_of_pMul_comm`,
  `PseudoMVAlgebra.IntervalZero.val_add_of_isBooleanElement`,
  `PseudoMVAlgebra.IntervalZero.val_pMul_of_isBooleanElement`: principal lower interval $[0, a]$
  for any $a \in M$ together with its induced `PseudoMVAlgebra` structure, strong conjunction
  formulas, and specializations for $\odot$-central and Boolean upper bounds.
- `PseudoMVAlgebra.IntervalOne`, `PseudoMVAlgebra.IntervalOne.instPseudoMVAlgebraOfBoolean`,
  `PseudoMVAlgebra.IntervalOne.instPseudoMVAlgebraFactBoolean`,
  `PseudoMVAlgebra.IntervalOne.val_pNegL_eq_sup`, `PseudoMVAlgebra.IntervalOne.val_pNegR_eq_sup`,
  `PseudoMVAlgebra.IntervalOne.val_pMul`, `PseudoMVAlgebra.IntervalOne.val_add_eq_add_pMul_pNegL`,
  `PseudoMVAlgebra.IntervalOne.equivIntervalZeroPNegL`: principal upper interval $[e, 1]$ above a
  Boolean element $e \in \mathcal{B}(M)$ together with its induced `PseudoMVAlgebra` structure and
  canonical isomorphism $[e, 1] \simeq [0, e^-]$.
- `PseudoMVAlgebra.IsBooleanElement.prodIntervalZeroEquiv`: canonical direct-product decomposition
  $M \simeq [0, e] \times [0, e^-]$ along any Boolean element $e \in \mathcal{B}(M)$.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section IntervalAlgebras

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

variable (M) in
/-- Principal lower interval $[0, a] = \{x \in M \mid x \le a\}$ of a pseudo MV-algebra `M` at any
element `a : M`, equipped with its induced `PseudoMVAlgebra` structure
($x \oplus_a y = (x \oplus y) \sqcap a$, $x^{-_a} = a \odot x^-$,
$x^{\sim_a} = x^\sim \odot a$, $0_a = 0$, $1_a = a$). -/
structure IntervalZero (a : M) where
  /-- Underlying element in `M`. -/
  val : M
  /-- Proof that `val ≤ a`. -/
  val_le : val ≤ a

namespace IntervalZero

variable {a : M}

attribute [simp] val_le

/-- Extensionality for `IntervalZero M a`. -/
@[ext]
lemma ext {x y : IntervalZero M a} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- Inherited distributive lattice structure on `IntervalZero M a`. -/
instance : DistribLattice (IntervalZero M a) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)
  sup x y := ⟨x.val ⊔ y.val, sup_le x.val_le y.val_le⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, inf_le_of_left_le x.val_le⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf x y z := le_sup_inf (x := x.val) (y := y.val) (z := z.val)

/-- Order comparison on `IntervalZero M a` is inherited from `M`. -/
@[simp, grind =] lemma le_def {x y : IntervalZero M a} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Underlying value of a join in `IntervalZero M a`. -/
@[simp, grind =] lemma val_sup (x y : IntervalZero M a) : (x ⊔ y).val = x.val ⊔ y.val := rfl

/-- Underlying value of a meet in `IntervalZero M a`. -/
@[simp, grind =] lemma val_inf (x y : IntervalZero M a) : (x ⊓ y).val = x.val ⊓ y.val := rfl

private lemma pMul_pNegR_inf_pMul_pNegL_eq {x y : M} (hy : y ≤ a) :
    pMul (pNegR (((pMul a (pNegL y)) + (pMul a (pNegL x))) ⊓ a)) a =
      pMul (x + pNegR a) y := by
  rw [pNegR_inf, sup_pMul, pNegR_pMul_self, sup_eq_left.mpr (zero_le _), pNegR_add,
    pNegR_pMul, pNegR_pMul, pNegR_pNegL_eq, pNegR_pNegL_eq, pMul_assoc,
    ← inf_eq_add_pNegR_pMul y a, inf_eq_left.mpr hy]

private lemma pMul_pNegL_inf_pMul_pNegR_eq {x y : M} (hx : x ≤ a) :
    pMul a (pNegL (((pMul (pNegR y) a) + (pMul (pNegR x) a)) ⊓ a)) =
      pMul x (pNegL a + y) := by
  rw [pNegL_inf, pMul_sup, pMul_pNegL_self, sup_eq_left.mpr (zero_le _), pNegL_add,
    pNegL_pMul, pNegL_pMul, pNegL_pNegR_eq, pNegL_pNegR_eq, ← pMul_assoc,
    ← inf_eq_pMul_pNegL_add a x, inf_eq_right.mpr hx]

/-- Induced `PseudoMVAlgebra` instance on the principal lower interval $[0, a]$ for any `a : M`. -/
instance instPseudoMVAlgebra : PseudoMVAlgebra (IntervalZero M a) :=
  let zeroElt : IntervalZero M a := ⟨0, zero_le a⟩
  let oneElt : IntervalZero M a := ⟨a, le_rfl⟩
  let addFn (x y : IntervalZero M a) : IntervalZero M a := ⟨(x.val + y.val) ⊓ a, inf_le_right⟩
  let negLFn (x : IntervalZero M a) : IntervalZero M a :=
    ⟨pMul a (pNegL x.val), pMul_le_left a _⟩
  let negRFn (x : IntervalZero M a) : IntervalZero M a :=
    ⟨pMul (pNegR x.val) a, pMul_le_right _ a⟩
  let addMon : AddMonoid (IntervalZero M a) :=
    { add := addFn
      zero := zeroElt
      add_assoc x y z := ext <| by
        change (((x.val + y.val) ⊓ a) + z.val) ⊓ a = (x.val + ((y.val + z.val) ⊓ a)) ⊓ a
        rw [inf_add_pMV, add_inf_pMV, inf_assoc, inf_assoc, add_assoc]
        congr 1
        rw [inf_eq_right.mpr (le_add_right a z.val), inf_eq_right.mpr (le_add_left x.val a)]
      zero_add x := ext <| by
        change (0 + x.val) ⊓ a = x.val; rw [zero_add, inf_eq_left.mpr x.val_le]
      add_zero x := ext <| by
        change (x.val + 0) ⊓ a = x.val; rw [add_zero, inf_eq_left.mpr x.val_le]
      nsmul := @nsmulRec _ ⟨zeroElt⟩ ⟨addFn⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  { toAddMonoid := addMon
    toDistribLattice := inferInstance
    one := oneElt
    bot := zeroElt
    top := oneElt
    le_top x := x.val_le
    bot_le x := zero_le x.val
    pNegL := negLFn
    pNegR := negRFn
    add_one x := ext <| inf_eq_right.mpr (le_add_left x.val a)
    one_add x := ext <| inf_eq_right.mpr (le_add_right a x.val)
    pNegL_one := ext (pMul_pNegL_self a)
    pNegR_one := ext (pNegR_pMul_self a)
    pNegR_pNegL_add x y := ext <| by
      change pMul (pNegR (((pMul a (pNegL x.val)) + (pMul a (pNegL y.val))) ⊓ a)) a =
        pMul a (pNegL (((pMul (pNegR x.val) a) + (pMul (pNegR y.val) a)) ⊓ a))
      rw [pMul_pNegR_inf_pMul_pNegL_eq x.val_le, pMul_pNegL_inf_pMul_pNegR_eq y.val_le,
        pMul_add_pNegR_eq_pMul_pNegL_add y.val_le x.val_le]
    lukasiewicz_sup_comm x y := ext <| by
      have hsup (u v : IntervalZero M a) :
          (u.val + pMul (pNegR (((pMul a (pNegL v.val)) +
            (pMul a (pNegL (pMul (pNegR u.val) a)))) ⊓ a)) a) ⊓ a = u.val ⊔ v.val := by
        rw [pMul_pNegR_inf_pMul_pNegL_eq v.val_le, pMul_pNegR_add_pNegR_of_le u.val_le,
          ← sup_eq_add_pMul_pNegR, inf_eq_left.mpr (sup_le u.val_le v.val_le)]
      exact (hsup x y).trans ((sup_comm x.val y.val).trans (hsup y x).symm)
    lukasiewicz_sup_bridge x y := ext <| by
      have h1 : (x.val + pMul (pNegR (((pMul a (pNegL y.val)) +
          (pMul a (pNegL (pMul (pNegR x.val) a)))) ⊓ a)) a) ⊓ a = x.val ⊔ y.val := by
        rw [pMul_pNegR_inf_pMul_pNegL_eq y.val_le, pMul_pNegR_add_pNegR_of_le x.val_le,
          ← sup_eq_add_pMul_pNegR, inf_eq_left.mpr (sup_le x.val_le y.val_le)]
      have h2 : (pMul (pNegR (((pMul a (pNegL (pMul a (pNegL y.val)))) +
          (pMul a (pNegL x.val))) ⊓ a)) a + y.val) ⊓ a = x.val ⊔ y.val := by
        rw [pMul_pNegR_inf_pMul_pNegL_eq (pMul_le_left a _),
          pMul_add_pNegR_eq_pMul_pNegL_add x.val_le (pMul_le_left a _),
          pNegL_add_pMul_pNegL_of_le y.val_le, ← sup_eq_pMul_pNegL_add,
          inf_eq_left.mpr (sup_le x.val_le y.val_le)]
      exact h1.trans h2.symm
    lukasiewicz_inf x y := ext <| by
      change pMul (pNegR (((pMul a (pNegL (((pMul a (pNegL x.val)) + y.val) ⊓ a))) +
          (pMul a (pNegL x.val))) ⊓ a)) a =
        pMul (pNegR (((pMul a (pNegL y.val)) +
          (pMul a (pNegL ((x.val + (pMul (pNegR y.val) a)) ⊓ a)))) ⊓ a)) a
      rw [pMul_pNegR_inf_pMul_pNegL_eq inf_le_right,
        pMul_add_pNegR_eq_pMul_pNegL_add x.val_le inf_le_right,
        pMul_pNegR_inf_pMul_pNegL_eq y.val_le]
      have hl : pNegL a + ((pMul a (pNegL x.val) + y.val) ⊓ a) = pNegL x.val + y.val := by
        rw [add_inf_pMV, pNegL_add_self, inf_eq_left.mpr (le_one _), ← add_assoc,
          pNegL_add_pMul_pNegL_of_le x.val_le]
      have hr : ((x.val + pMul (pNegR y.val) a) ⊓ a) + pNegR a = x.val + pNegR y.val := by
        rw [inf_add_pMV, add_pNegR_self, inf_eq_left.mpr (le_one _), add_assoc,
          pMul_pNegR_add_pNegR_of_le y.val_le]
      rw [hl, hr, pMul_pNegL_add_eq_add_pNegR_pMul]
    pNegR_pNegL x := ext <| by
      change pMul (pNegR (pMul a (pNegL x.val))) a = x.val
      rw [pNegR_pMul, pNegR_pNegL_eq, ← inf_eq_add_pNegR_pMul, inf_eq_left.mpr x.val_le]
    le_iff_pNegL_add_eq_one x y := by
      rw [le_def, IntervalZero.ext_iff]
      change x.val ≤ y.val ↔ (pMul a (pNegL x.val) + y.val) ⊓ a = a
      rw [inf_eq_right]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · calc
          a = pMul a (pNegL y.val) + (y.val ⊓ a) := (pMul_pNegL_add_inf y.val a).symm
          _ = pMul a (pNegL y.val) + y.val := by rw [inf_eq_left.mpr y.val_le]
          _ ≤ pMul a (pNegL x.val) + y.val :=
            add_mono (pMul_mono le_rfl ((pNegL_le_pNegL_iff x.val y.val).mpr h)) le_rfl
      · have h1 := add_mono (le_rfl : pNegL a ≤ pNegL a) h
        rw [pNegL_add_self, ← add_assoc, pNegL_add_pMul_pNegL_of_le x.val_le, one_le_iff] at h1
        exact (PseudoMVAlgebra.le_iff_pNegL_add_eq_one x.val y.val).mpr h1 }

/-- Underlying value of `0` in `IntervalZero M a` is `0`. -/
@[simp, grind =] lemma val_zero : (0 : IntervalZero M a).val = 0 := rfl

/-- Underlying value of `1` in `IntervalZero M a` is `a`. -/
@[simp, grind =] lemma val_one : (1 : IntervalZero M a).val = a := rfl

/-- Underlying value of truncated addition in `IntervalZero M a` is `(x.val + y.val) ⊓ a`. -/
@[simp, grind =] lemma val_add (x y : IntervalZero M a) : (x + y).val = (x.val + y.val) ⊓ a := rfl

/-- Underlying value of left negation in `IntervalZero M a` is `pMul a (pNegL x.val)`. -/
@[simp, grind =] lemma val_pNegL (x : IntervalZero M a) :
    (pNegL x).val = pMul a (pNegL x.val) := rfl

/-- Underlying value of right negation in `IntervalZero M a` is `pMul (pNegR x.val) a`. -/
@[simp, grind =] lemma val_pNegR (x : IntervalZero M a) :
    (pNegR x).val = pMul (pNegR x.val) a := rfl

/-- In the principal lower interval $[0, a]$, strong conjunction satisfies
$x \odot_a y = (x \oplus a^\sim) \odot y$. -/
@[simp, grind =]
lemma val_pMul (x y : IntervalZero M a) :
    (pMul x y).val = pMul (x.val + pNegR a) y.val :=
  pMul_pNegR_inf_pMul_pNegL_eq y.val_le

/-- Dual strong conjunction formula on $[0, a]$: for $x, y \in [0, a]$,
$x \odot_a y = x \odot (a^- \oplus y)$. -/
lemma val_pMul_eq_pMul_pNegL_add (x y : IntervalZero M a) :
    (pMul x y).val = pMul x.val (pNegL a + y.val) := by
  rw [val_pMul, pMul_add_pNegR_eq_pMul_pNegL_add x.val_le y.val_le]

/-- When $a \in M$ commutes with every element under $\odot$, left negation on $[0, a]$ satisfies
$x^{-_a} = x^- \odot a$. -/
lemma val_pNegL_of_pMul_comm (ha : ∀ z : M, pMul a z = pMul z a) (x : IntervalZero M a) :
    (pNegL x).val = pMul (pNegL x.val) a := ha (pNegL x.val)

/-- When $a \in M$ commutes with every element under $\odot$, right negation on $[0, a]$ satisfies
$x^{\sim_a} = a \odot x^\sim$. -/
lemma val_pNegR_of_pMul_comm (ha : ∀ z : M, pMul a z = pMul z a) (x : IntervalZero M a) :
    (pNegR x).val = pMul a (pNegR x.val) := (ha (pNegR x.val)).symm

/-- When $a \in \mathcal{B}(M)$ is a Boolean element, truncated addition on $[0, a]$ agrees with
ambient addition $x \oplus y$ in $M$. -/
lemma val_add_of_isBooleanElement (ha : IsBooleanElement a) (x y : IntervalZero M a) :
    (x + y).val = x.val + y.val :=
  inf_eq_left.mpr ((add_mono x.val_le y.val_le).trans_eq ha)

/-- When $a \in \mathcal{B}(M)$ is a Boolean element, strong conjunction on $[0, a]$ agrees with
ambient strong conjunction $x \odot y$ in $M$. -/
lemma val_pMul_of_isBooleanElement (ha : IsBooleanElement a) (x y : IntervalZero M a) :
    (pMul x y).val = pMul x.val y.val := by
  rw [val_pMul, ha.pNegR.add_eq_sup_right, sup_pMul, ha.pNegR.pMul_eq_inf_left]
  have h0 : PseudoMVAlgebra.pNegR a ⊓ y.val = 0 := by
    rw [← ha.pNegL_eq_pNegR, inf_comm]
    exact le_antisymm ((inf_le_inf_right _ y.val_le).trans_eq
      ((isBooleanElement_iff_inf_pNegL_eq_zero a).mp ha)) (zero_le _)
  rw [h0, sup_eq_left.mpr (zero_le _)]

end IntervalZero

variable (M) in
/-- Carrier structure for the principal upper interval $[e, 1] = \{x \in M \mid e \le x\}$ of a
pseudo MV-algebra `M` (`[PseudoMVAlgebra M]`) above an arbitrary lower bound `e : M`. When `e` is a
Boolean element (`IsBooleanElement e` / `[Fact (IsBooleanElement e)]`),
`PseudoMVAlgebra.IntervalOne.instPseudoMVAlgebraOfBoolean` equips this carrier with its induced
`PseudoMVAlgebra` structure ($x \oplus^e y = x \oplus y$, $x^{-^e} = e \oplus x^-$,
$x^{\sim^e} = x^\sim \oplus e$, $0^e = e$, $1^e = 1$). -/
structure IntervalOne (e : M) where
  /-- Underlying element in `M`. -/
  val : M
  /-- Proof that `e ≤ val`. -/
  le_val : e ≤ val

namespace IntervalOne

variable {e : M}

attribute [simp] le_val

/-- Extensionality for `IntervalOne M e`. -/
@[ext]
lemma ext {x y : IntervalOne M e} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- Inherited distributive lattice structure on `IntervalOne M e`. -/
instance : DistribLattice (IntervalOne M e) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)
  sup x y := ⟨x.val ⊔ y.val, le_sup_of_le_left x.le_val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, le_inf x.le_val y.le_val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf x y z := le_sup_inf (x := x.val) (y := y.val) (z := z.val)

/-- Order comparison on `IntervalOne M e` is inherited from `M`. -/
@[simp, grind =] lemma le_def {x y : IntervalOne M e} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Underlying value of a join in `IntervalOne M e`. -/
@[simp, grind =] lemma val_sup (x y : IntervalOne M e) : (x ⊔ y).val = x.val ⊔ y.val := rfl

/-- Underlying value of a meet in `IntervalOne M e`. -/
@[simp, grind =] lemma val_inf (x y : IntervalOne M e) : (x ⊓ y).val = x.val ⊓ y.val := rfl

private lemma pNegR_add_pNegL_eq_sup_pMul (he : IsBooleanElement e) (u v : M) :
    pNegR ((e + pNegL v) + (e + pNegL u)) + e = e ⊔ pMul u v := by
  have hsum : (e + pNegL v) + (e + pNegL u) = e + (pNegL v + pNegL u) :=
    calc
      (e + pNegL v) + (e + pNegL u) = e + (pNegL v + e) + pNegL u := by simp only [add_assoc]
      _ = e + (e + pNegL v) + pNegL u := by rw [← he.add_comm (pNegL v)]
      _ = e + (pNegL v + pNegL u) := by rw [← add_assoc e e _, he, add_assoc]
  rw [hsum, pNegR_add, ← pMul_def, he.pNegR.pMul_eq_inf_right, he.add_eq_sup_right,
    sup_inf_right, ← he.pNegL_eq_pNegR, sup_comm (pNegL e) e,
    (isBooleanElement_iff_sup_pNegL_eq_one e).mp he, inf_eq_left.mpr (le_one _), sup_comm]

/-- Induced `PseudoMVAlgebra` structure on $[e, 1]$ when `he : IsBooleanElement e`. -/
@[instance_reducible]
def instPseudoMVAlgebraOfBoolean (he : IsBooleanElement e) :
    PseudoMVAlgebra (IntervalOne M e) :=
  let zeroElt : IntervalOne M e := ⟨e, le_rfl⟩
  let oneElt : IntervalOne M e := ⟨1, le_one e⟩
  let addFn (x y : IntervalOne M e) : IntervalOne M e :=
    ⟨x.val + y.val, x.le_val.trans (le_add_right x.val y.val)⟩
  let negLFn (x : IntervalOne M e) : IntervalOne M e := ⟨e + pNegL x.val, le_add_right e _⟩
  let negRFn (x : IntervalOne M e) : IntervalOne M e := ⟨pNegR x.val + e, le_add_left _ e⟩
  let addMon : AddMonoid (IntervalOne M e) :=
    { add := addFn
      zero := zeroElt
      add_assoc x y z := ext (add_assoc x.val y.val z.val)
      zero_add x := ext <| by
        change e + x.val = x.val; rw [he.add_eq_sup_left, sup_eq_right.mpr x.le_val]
      add_zero x := ext <| by
        change x.val + e = x.val; rw [he.add_eq_sup_right, sup_eq_left.mpr x.le_val]
      nsmul := @nsmulRec _ ⟨zeroElt⟩ ⟨addFn⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  have hsL (u v : IntervalOne M e) :
      u.val + (pNegR ((e + pNegL v.val) + (e + pNegL (pNegR u.val + e))) + e) =
        u.val ⊔ v.val := by
    rw [pNegR_add_pNegL_eq_sup_pMul he (pNegR u.val + e) v.val, he.add_eq_sup_right, sup_pMul,
      he.pMul_eq_inf_left, inf_eq_left.mpr v.le_val, ← sup_assoc, sup_comm e _, sup_assoc,
      sup_idem, add_sup_pMV, ← sup_eq_add_pMul_pNegR, he.add_eq_sup_right,
      sup_eq_left.mpr u.le_val, sup_eq_left.mpr le_sup_left]
  { toAddMonoid := addMon
    toDistribLattice := inferInstance
    one := oneElt
    bot := zeroElt
    top := oneElt
    le_top x := le_one x.val
    bot_le x := x.le_val
    pNegL := negLFn
    pNegR := negRFn
    add_one x := ext (add_one_eq_one x.val)
    one_add x := ext (one_add_eq_one x.val)
    pNegL_one := ext <| by change e + pNegL 1 = e; rw [pNegL_one_eq_zero, add_zero]
    pNegR_one := ext <| by change pNegR 1 + e = e; rw [pNegR_one_eq_zero, zero_add]
    pNegR_pNegL_add x y := ext <| by
      change pNegR ((e + pNegL x.val) + (e + pNegL y.val)) + e =
        e + pNegL ((pNegR x.val + e) + (pNegR y.val + e))
      have hsumR : (pNegR x.val + e) + (pNegR y.val + e) = (pNegR x.val + pNegR y.val) + e :=
        calc
          (pNegR x.val + e) + (pNegR y.val + e) = pNegR x.val + (e + pNegR y.val) + e := by
            simp only [add_assoc]
          _ = pNegR x.val + (pNegR y.val + e) + e := by rw [he.add_comm (pNegR y.val)]
          _ = (pNegR x.val + pNegR y.val) + e := by
            rw [add_assoc (pNegR x.val) (pNegR y.val + e) e, add_assoc (pNegR y.val) e e, he,
              ← add_assoc]
      rw [pNegR_add_pNegL_eq_sup_pMul he y.val x.val, hsumR, pNegL_add, ← pMul_eq_pNegL_add_pNegR,
        he.pNegL.pMul_eq_inf_left, he.add_eq_sup_left, sup_inf_left,
        (isBooleanElement_iff_sup_pNegL_eq_one e).mp he, inf_eq_right.mpr (le_one _)]
    lukasiewicz_sup_comm x y := ext <|
      (hsL x y).trans ((sup_comm x.val y.val).trans (hsL y x).symm)
    lukasiewicz_sup_bridge x y := ext <| by
      have hsR : (pNegR ((e + pNegL (e + pNegL y.val)) + (e + pNegL x.val)) + e) + y.val =
          x.val ⊔ y.val := by
        rw [pNegR_add_pNegL_eq_sup_pMul he x.val (e + pNegL y.val), he.add_eq_sup_left,
          pMul_sup, he.pMul_eq_inf_right,
          inf_eq_right.mpr x.le_val, ← sup_assoc, sup_idem, sup_add_pMV,
          ← sup_eq_pMul_pNegL_add, he.add_eq_sup_left, sup_eq_right.mpr y.le_val,
          sup_eq_right.mpr le_sup_right]
      exact (hsL x y).trans hsR.symm
    lukasiewicz_inf x y := ext <| by
      change pNegR ((e + pNegL ((e + pNegL x.val) + y.val)) + (e + pNegL x.val)) + e =
        pNegR ((e + pNegL y.val) + (e + pNegL (x.val + (pNegR y.val + e)))) + e
      rw [pNegR_add_pNegL_eq_sup_pMul he x.val ((e + pNegL x.val) + y.val),
        pNegR_add_pNegL_eq_sup_pMul he (x.val + (pNegR y.val + e)) y.val]
      have hl : e ⊔ pMul x.val ((e + pNegL x.val) + y.val) = x.val ⊓ y.val := by
        rw [add_assoc, he.add_eq_sup_left, pMul_sup, ← inf_eq_pMul_pNegL_add,
          he.pMul_eq_inf_right, inf_eq_right.mpr x.le_val, ← sup_assoc, sup_idem,
          sup_eq_right.mpr (le_inf x.le_val y.le_val)]
      have hr : e ⊔ pMul (x.val + (pNegR y.val + e)) y.val = x.val ⊓ y.val := by
        rw [← add_assoc, he.add_eq_sup_right, sup_pMul, ← inf_eq_add_pNegR_pMul,
          he.pMul_eq_inf_left, inf_eq_left.mpr y.le_val, sup_comm _ e, ← sup_assoc, sup_idem,
          sup_eq_right.mpr (le_inf x.le_val y.le_val)]
      exact hl.trans hr.symm
    pNegR_pNegL x := ext <| by
      change pNegR (e + pNegL x.val) + e = x.val
      rw [pNegR_add, pNegR_pNegL_eq, he.pNegR.pMul_eq_inf_right, he.add_eq_sup_right,
        sup_inf_right, ← he.pNegL_eq_pNegR, sup_comm (pNegL e) e,
        (isBooleanElement_iff_sup_pNegL_eq_one e).mp he, inf_eq_left.mpr (le_one _),
        sup_eq_left.mpr x.le_val]
    le_iff_pNegL_add_eq_one x y := by
      rw [le_def, IntervalOne.ext_iff]
      change x.val ≤ y.val ↔ (e + pNegL x.val) + y.val = 1
      rw [add_assoc, he.add_eq_sup_left, sup_eq_right.mpr (y.le_val.trans (le_add_left _ _)),
        ← PseudoMVAlgebra.le_iff_pNegL_add_eq_one] }

/-- Typeclass-search `PseudoMVAlgebra` instance on `IntervalOne M e` given
`[Fact (IsBooleanElement e)]`. -/
instance instPseudoMVAlgebraFactBoolean [Fact (IsBooleanElement e)] :
    PseudoMVAlgebra (IntervalOne M e) :=
  instPseudoMVAlgebraOfBoolean Fact.out

end IntervalOne

private lemma inf_add_inf_inf_self (u v b : M) :
    ((u ⊓ b) + (v ⊓ b)) ⊓ b = (u + v) ⊓ b := by
  rw [PseudoMVAlgebra.inf_add_pMV, inf_assoc,
    inf_eq_right.mpr (PseudoMVAlgebra.le_add_right _ _), PseudoMVAlgebra.add_inf_pMV, inf_assoc,
    inf_eq_right.mpr (PseudoMVAlgebra.le_add_left _ _)]

end PseudoMVAlgebra

end IntervalAlgebras

section IntervalOneBooleanAPI

variable {M : Type*} [PseudoMVAlgebra M] {e : M} [Fact (IsBooleanElement e)]

namespace PseudoMVAlgebra

namespace IntervalOne

/-- Underlying value of `0` in `IntervalOne M e` is `e`. -/
@[simp, grind =] lemma val_zero : (0 : IntervalOne M e).val = e := rfl

/-- Underlying value of `1` in `IntervalOne M e` is `1`. -/
@[simp, grind =] lemma val_one : (1 : IntervalOne M e).val = 1 := rfl

/-- Underlying value of addition in `IntervalOne M e` agrees with addition in `M`. -/
@[simp, grind =] lemma val_add (x y : IntervalOne M e) : (x + y).val = x.val + y.val := rfl

/-- Underlying value of left negation in `IntervalOne M e` is `e + pNegL x.val`. -/
@[simp, grind =] lemma val_pNegL (x : IntervalOne M e) : (pNegL x).val = e + pNegL x.val := rfl

/-- Underlying value of right negation in `IntervalOne M e` is `pNegR x.val + e`. -/
@[simp, grind =] lemma val_pNegR (x : IntervalOne M e) : (pNegR x).val = pNegR x.val + e := rfl

/-- On $[e, 1]$ for a Boolean element $e \in \mathcal{B}(M)$, left negation equals the join
$x^{-^e} = x^- \sqcup e$. -/
lemma val_pNegL_eq_sup (x : IntervalOne M e) :
    (pNegL x).val = PseudoMVAlgebra.pNegL x.val ⊔ e := by
  have he : IsBooleanElement e := Fact.out
  rw [val_pNegL, he.add_eq_sup_left, sup_comm]

/-- On $[e, 1]$ for a Boolean element $e \in \mathcal{B}(M)$, right negation equals the join
$x^{\sim^e} = x^\sim \sqcup e$. -/
lemma val_pNegR_eq_sup (x : IntervalOne M e) :
    (pNegR x).val = PseudoMVAlgebra.pNegR x.val ⊔ e := by
  have he : IsBooleanElement e := Fact.out
  rw [val_pNegR, he.add_eq_sup_right]

/-- On $[e, 1]$ for a Boolean element $e \in \mathcal{B}(M)$, strong conjunction agrees with
ambient strong conjunction $x \odot y$ in $M$. -/
@[simp, grind =]
lemma val_pMul (x y : IntervalOne M e) : (pMul x y).val = pMul x.val y.val := by
  have he : IsBooleanElement e := Fact.out
  have hle : e ≤ pMul x.val y.val := by
    simpa [he.pMul_eq_inf_left] using pMul_mono x.le_val y.le_val
  change PseudoMVAlgebra.pNegR ((e + PseudoMVAlgebra.pNegL y.val) +
    (e + PseudoMVAlgebra.pNegL x.val)) + e = pMul x.val y.val
  exact (pNegR_add_pNegL_eq_sup_pMul he x.val y.val).trans (sup_eq_right.mpr hle)

/-- On $[e, 1]$ for a Boolean element $e \in \mathcal{B}(M)$, addition satisfies
$x \oplus^e y = x \oplus (e^- \odot y)$. -/
lemma val_add_eq_add_pMul_pNegL (x y : IntervalOne M e) :
    (x + y).val = x.val + pMul (PseudoMVAlgebra.pNegL e) y.val := by
  have he : IsBooleanElement e := Fact.out
  have hxe : x.val + e = x.val := by
    rw [he.add_eq_sup_right, sup_eq_left.mpr x.le_val]
  rw [val_add, he.pNegL.pMul_eq_inf_left]
  calc
    x.val + y.val = (x.val + e) + y.val := by rw [hxe]
    _ = x.val + (e + y.val) := add_assoc _ _ _
    _ = x.val + ((e + PseudoMVAlgebra.pNegL e) ⊓ (e + y.val)) := by
        rw [he.add_eq_sup_left (PseudoMVAlgebra.pNegL e),
          (isBooleanElement_iff_sup_pNegL_eq_one e).mp he, inf_eq_right.mpr (le_one _)]
    _ = x.val + (e + (PseudoMVAlgebra.pNegL e ⊓ y.val)) := by rw [← add_inf_pMV]
    _ = (x.val + e) + (PseudoMVAlgebra.pNegL e ⊓ y.val) := (add_assoc _ _ _).symm
    _ = x.val + (PseudoMVAlgebra.pNegL e ⊓ y.val) := by rw [hxe]

/-- Canonical isomorphism of pseudo MV-algebras $[e, 1] \simeq [0, e^-]$ for any Boolean element
`e`, sending $x \mapsto x \sqcap e^-$ with inverse $y \mapsto e \oplus y$. -/
def equivIntervalZeroPNegL :
    PseudoMVEquiv (IntervalOne M e) (IntervalZero M (PseudoMVAlgebra.pNegL e)) where
  toFun x := ⟨x.val ⊓ PseudoMVAlgebra.pNegL e, inf_le_right⟩
  invFun y := ⟨e + y.val, le_add_right e y.val⟩
  left_inv x := ext <| by
    have he : IsBooleanElement e := Fact.out
    dsimp only
    rw [he.add_eq_sup_left, sup_inf_left, (isBooleanElement_iff_sup_pNegL_eq_one e).mp he,
      inf_eq_left.mpr (le_one _), sup_eq_right.mpr x.le_val]
  right_inv y := IntervalZero.ext <| by
    have he : IsBooleanElement e := Fact.out
    dsimp only
    rw [he.add_eq_sup_left, inf_sup_right, (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
      sup_eq_right.mpr (zero_le _), inf_eq_left.mpr y.val_le]
  map_add' x y := by exact IntervalZero.ext (inf_add_inf_inf_self x.val y.val _).symm
  map_pNegL' x := IntervalZero.ext <| by
    have he : IsBooleanElement e := Fact.out
    have hnn : PseudoMVAlgebra.pNegL (PseudoMVAlgebra.pNegL e) = e := by
      rw [he.pNegL_eq_pNegR, pNegL_pNegR_eq]
    dsimp only [val_pNegL, IntervalZero.val_pNegL]
    rw [he.add_eq_sup_left, inf_sup_right, (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
      sup_eq_right.mpr (zero_le _), pNegL_inf, hnn, he.pNegL.pMul_eq_inf_left, inf_sup_left,
      inf_comm (PseudoMVAlgebra.pNegL e) e,
      (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he, sup_eq_left.mpr (zero_le _), inf_comm]
  map_pNegR' x := IntervalZero.ext <| by
    have he : IsBooleanElement e := Fact.out
    dsimp only [val_pNegR, IntervalZero.val_pNegR]
    rw [he.add_eq_sup_right, inf_sup_right, (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
      sup_eq_left.mpr (zero_le _), pNegR_inf, pNegR_pNegL_eq, he.pNegL.pMul_eq_inf_right,
      inf_sup_right, (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
      sup_eq_left.mpr (zero_le _)]

/-- Underlying value of `equivIntervalZeroPNegL x` is `x.val ⊓ pNegL e`. -/
@[simp, grind =]
lemma val_equivIntervalZeroPNegL (x : IntervalOne M e) :
    (equivIntervalZeroPNegL x).val = x.val ⊓ PseudoMVAlgebra.pNegL e := rfl

/-- Definitional formula for `equivIntervalZeroPNegL`. -/
lemma equivIntervalZeroPNegL_def (x : IntervalOne M e) :
    equivIntervalZeroPNegL x = ⟨x.val ⊓ PseudoMVAlgebra.pNegL e, inf_le_right⟩ := rfl

/-- Underlying value of `equivIntervalZeroPNegL.symm y` is `e + y.val`. -/
@[simp, grind =]
lemma val_equivIntervalZeroPNegL_symm (y : IntervalZero M (PseudoMVAlgebra.pNegL e)) :
    (equivIntervalZeroPNegL.symm y).val = e + y.val := rfl

end IntervalOne

end PseudoMVAlgebra

end IntervalOneBooleanAPI

section BooleanProductDecomposition

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Direct-product decomposition of a pseudo MV-algebra along a Boolean element `e`:
$M \simeq [0, e] \times [0, e^-]$ via $x \mapsto (x \sqcap e,\, x \sqcap e^-)$ with inverse
$(u, v) \mapsto u \oplus v = u \sqcup v$. -/
def IsBooleanElement.prodIntervalZeroEquiv {e : M} (he : IsBooleanElement e) :
    PseudoMVEquiv M (IntervalZero M e × IntervalZero M (PseudoMVAlgebra.pNegL e)) where
  toFun x := (⟨x ⊓ e, inf_le_right⟩, ⟨x ⊓ PseudoMVAlgebra.pNegL e, inf_le_right⟩)
  invFun p := p.1.val ⊔ p.2.val
  left_inv x := by
    dsimp only
    rw [← inf_sup_left, (isBooleanElement_iff_sup_pNegL_eq_one e).mp he,
      inf_eq_left.mpr (le_one x)]
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have huv0 : u ⊓ PseudoMVAlgebra.pNegL e = 0 :=
      le_antisymm ((inf_le_inf_right _ hu).trans_eq
        ((isBooleanElement_iff_inf_pNegL_eq_zero e).mp he)) (zero_le _)
    have hvu0 : v ⊓ e = 0 :=
      le_antisymm ((inf_le_inf_right _ hv).trans_eq
        (inf_comm e (PseudoMVAlgebra.pNegL e) ▸
          (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he)) (zero_le _)
    ext <;> dsimp only
    · rw [inf_sup_right, inf_eq_left.mpr hu, hvu0, sup_eq_left.mpr (zero_le u)]
    · rw [inf_sup_right, huv0, inf_eq_left.mpr hv, sup_eq_right.mpr (zero_le v)]
  map_add' x y := by
    exact Prod.ext (IntervalZero.ext (inf_add_inf_inf_self x y e).symm)
      (IntervalZero.ext (inf_add_inf_inf_self x y (PseudoMVAlgebra.pNegL e)).symm)
  map_pNegL' x := by
    ext <;> dsimp only [Prod.fst_pNegL, Prod.snd_pNegL, IntervalZero.val_pNegL]
    · rw [he.pMul_eq_inf_left, pNegL_inf, inf_sup_left,
        (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
        sup_eq_left.mpr (zero_le _), inf_comm]
    · rw [he.pNegL.pMul_eq_inf_left, pNegL_inf, he.pNegL.pNegL_eq_pNegR, pNegR_pNegL_eq,
        inf_sup_left, inf_comm (PseudoMVAlgebra.pNegL e) e,
        (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
        sup_eq_left.mpr (zero_le _), inf_comm]
  map_pNegR' x := by
    ext <;> dsimp only [Prod.fst_pNegR, Prod.snd_pNegR, IntervalZero.val_pNegR]
    · rw [he.pMul_eq_inf_right, pNegR_inf, ← he.pNegL_eq_pNegR, inf_sup_right,
        inf_comm (PseudoMVAlgebra.pNegL e) e,
        (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he,
        sup_eq_left.mpr (zero_le _)]
    · rw [he.pNegL.pMul_eq_inf_right, pNegR_inf, pNegR_pNegL_eq, inf_sup_right,
        (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he, sup_eq_left.mpr (zero_le _)]

/-- Definitional formula for `IsBooleanElement.prodIntervalZeroEquiv`. -/
lemma IsBooleanElement.prodIntervalZeroEquiv_def {e : M} (he : IsBooleanElement e) (x : M) :
    he.prodIntervalZeroEquiv x =
      (⟨x ⊓ e, inf_le_right⟩, ⟨x ⊓ PseudoMVAlgebra.pNegL e, inf_le_right⟩) := rfl

/-- First coordinate of the Boolean product decomposition `x ↦ (x ⊓ e, x ⊓ e^-)`. -/
@[simp, grind =]
theorem IsBooleanElement.fst_val_prodIntervalZeroEquiv {e : M} (he : IsBooleanElement e) (x : M) :
    (he.prodIntervalZeroEquiv x).1.val = x ⊓ e := rfl

/-- Second coordinate of the Boolean product decomposition `x ↦ (x ⊓ e, x ⊓ e^-)`. -/
@[simp, grind =]
theorem IsBooleanElement.snd_val_prodIntervalZeroEquiv {e : M} (he : IsBooleanElement e) (x : M) :
    (he.prodIntervalZeroEquiv x).2.val = x ⊓ PseudoMVAlgebra.pNegL e := rfl

/-- Inverse of the Boolean product decomposition sends `(u, v)` to `u + v = u ⊔ v`. -/
@[simp, grind =]
theorem IsBooleanElement.prodIntervalZeroEquiv_symm_apply {e : M} (he : IsBooleanElement e)
    (p : IntervalZero M e × IntervalZero M (PseudoMVAlgebra.pNegL e)) :
    he.prodIntervalZeroEquiv.symm p = p.1.val + p.2.val := by
  have h0 : p.1.val ⊓ p.2.val = 0 :=
    le_antisymm ((inf_le_inf p.1.val_le p.2.val_le).trans_eq
      ((isBooleanElement_iff_inf_pNegL_eq_zero e).mp he)) (zero_le _)
  exact (add_eq_sup_of_inf_eq_zero h0).symm

end PseudoMVAlgebra

export PseudoMVAlgebra (IntervalZero IntervalOne)

end BooleanProductDecomposition
