module

public import PaperLib.Algebra.MVAlgebra.Defs.Wajsberg
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra

/-!
# Wajsberg Equivalences with Join-Commutative BE/BCK/QW and MV Algebras

This module establishes the structural passages and bundled definitional equivalences connecting
Mordchaj Wajsberg's implication-negation algebras (`WajsbergAlgebra`) with join-commutative bounded
and involutive BE algebras, join-commutative bounded BCK algebras, self-distributive involutive BE
algebras, Chang's `MVAlgebra`, left- and right-MV algebras (`LeftMVAlgebra`, `RightMVAlgebra`), and
join-commutative quantum-Wajsberg algebras (`QuantumWajsbergAlgebra`), together with the canonical
embedding `WajsbergAlgebra.toQuantumWajsbergAlgebra` and the Hilbert-space non-Wajsberg corollary
on `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- `BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm`,
  `InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSelfDistributive`: Wajsberg algebra structures induced
  by join-commutative bounded BE algebras and by self-distributive involutive BE algebras.
- `WajsbergAlgebra.toBoundedBCKAlgebra`, `WajsbergAlgebra.toInvolutiveBEAlgebra`,
  `WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra`: canonical bounded BCK and join-commutative
  involutive BE algebra structures induced by a Wajsberg algebra.
- `WajsbergAlgebra.equivSupCommInvolutiveBEAlgebra`,
  `WajsbergAlgebra.equivSupCommBoundedBEAlgebra`,
  `WajsbergAlgebra.equivSupCommBoundedBCKAlgebra`: bundled definitional equivalences between
  Wajsberg algebras and join-commutative involutive BE, bounded BE, and bounded BCK algebras on a
  carrier `X`.
- `WajsbergAlgebra.equivMVAlgebra`, `WajsbergAlgebra.equivLeftMVAlgebra`,
  `WajsbergAlgebra.equivRightMVAlgebra`: bundled definitional equivalences between Wajsberg
  algebras and Chang, left-, and right-MV algebras on `X`.
- `WajsbergAlgebra.toQuantumWajsbergAlgebra`,
  `WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra`: canonical quantum-Wajsberg structure on any
  Wajsberg algebra and bundled equivalence with join-commutative quantum-Wajsberg algebras on `X`.
- `ClosedSubmodule.not_exists_wajsbergAlgebra_euclideanFin2`: concrete separation showing that the
  infinite orthomodular quantum-Wajsberg algebra `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`
  does not arise from any Wajsberg algebra.

## References

* Lavinia Corina Ciungu (2023), "Quantum-Wajsberg algebras", arXiv:2303.16481 — originating
  paper for QuantumWajsbergAlgebra, m-BE equivalences, and Wajsberg/QMV structural bridges;
  completely uncited in PaperLib and annotations.
* Roberto Giuntini (1995/1996) & Stanley Gudder — classical literature for quantum-MV (QMV)
  algebras and supplement (S-)algebras named in QuantumMVAlgebra.lean docstrings with empty
  annotation metadata.
* Afrodita Iorgulescu (2008), Andrzej Walendziak (2008), & Wolfgang Rump / Y. C. Yang (2014) —
  classical sources for BE/BCK characterizations, join-commutative BE algebras, and quantum
  B-algebras named in BCKAlgebra.lean without annotation citations.
-/

@[expose] public section

/-! ### Passages Between Join-Commutative BE/BCK Algebras and Wajsberg Algebras -/

section BEAndBCKBridges

namespace BoundedBEAlgebra

/-- Every join-commutative bounded BE algebra induces a Wajsberg algebra with implication
`BEAlgebra.imp`, negation `BoundedBEAlgebra.bCompl`, and top element `1`. -/
@[instance_reducible]
def toWajsbergAlgebraOfIsSupComm {X : Type*} [BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) : WajsbergAlgebra X :=
  let B : BCKAlgebra X := BEAlgebra.toBCKAlgebraOfIsSupComm h
  let I : InvolutiveBEAlgebra X := toInvolutiveBEAlgebraOfIsSupComm h
  { wImp := BEAlgebra.imp
    wNeg := BoundedBEAlgebra.bCompl
    wOne := 1
    one_wImp := BEAlgebra.one_imp
    wImp_trans := @BCKAlgebra.bckImp_trans X B
    wImp_comm_sup x y := by
      rw [← BEAlgebra.cup_def, ← BEAlgebra.cup_def]
      exact (BEAlgebra.isSupComm_iff.mp h) x y
    wImp_wNeg x y := by
      rw [@InvolutiveBEAlgebra.bCompl_imp_bCompl X I x y, BEAlgebra.imp_self] }

@[simp] theorem toWajsbergAlgebraOfIsSupComm_wImp {X : Type*} [BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) (x y : X) :
    @WajsbergAlgebra.wImp X (toWajsbergAlgebraOfIsSupComm h) x y = BEAlgebra.imp x y := rfl

@[simp] theorem toWajsbergAlgebraOfIsSupComm_wNeg {X : Type*} [BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) (x : X) :
    @WajsbergAlgebra.wNeg X (toWajsbergAlgebraOfIsSupComm h) x = BoundedBEAlgebra.bCompl x := rfl

@[simp] theorem toWajsbergAlgebraOfIsSupComm_wOne {X : Type*} [BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) :
    @WajsbergAlgebra.wOne X (toWajsbergAlgebraOfIsSupComm h) = (1 : X) := rfl

end BoundedBEAlgebra

namespace InvolutiveBEAlgebra

/-- Every self-distributive involutive BE algebra is join-commutative and therefore induces a
Wajsberg algebra. -/
@[instance_reducible]
def toWajsbergAlgebraOfIsSelfDistributive {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) : WajsbergAlgebra X :=
  BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm (isSupComm_of_isSelfDistributive h)

@[simp] theorem toWajsbergAlgebraOfIsSelfDistributive_wImp {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) (x y : X) :
    @WajsbergAlgebra.wImp X (toWajsbergAlgebraOfIsSelfDistributive h) x y = BEAlgebra.imp x y := rfl

@[simp] theorem toWajsbergAlgebraOfIsSelfDistributive_wNeg {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) (x : X) :
    @WajsbergAlgebra.wNeg X (toWajsbergAlgebraOfIsSelfDistributive h) x =
      BoundedBEAlgebra.bCompl x := rfl

@[simp] theorem toWajsbergAlgebraOfIsSelfDistributive_wOne {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) :
    @WajsbergAlgebra.wOne X (toWajsbergAlgebraOfIsSelfDistributive h) = (1 : X) := rfl

end InvolutiveBEAlgebra

namespace WajsbergAlgebra

/-- Every Wajsberg algebra $(X, \to, \neg, 1)$ is canonically a bounded BCK algebra with top
element $\mathrm{wOne}$, bottom element $\neg\mathrm{wOne}$, order $\mathrm{wLe}$, and implication
$\mathrm{wImp}$. -/
@[instance_reducible]
def toBoundedBCKAlgebra (X : Type*) [WajsbergAlgebra X] : BoundedBCKAlgebra X where
  one := wOne
  zero := wNeg wOne
  le := wLe
  bckImp := wImp
  bckImp_trans := wImp_trans
  one_bckImp := one_wImp
  bckImp_one := wImp_one
  bckImp_antisymm {x y} hxy hyx :=
    wLe_antisymm ((wLe_def x y).2 hxy) ((wLe_def y x).2 hyx)
  le_iff_bckImp_eq_one := wLe_def
  zero_le x := (wLe_def (wNeg wOne) x).2 (wNeg_one_wImp x)

@[simp] theorem toBoundedBCKAlgebra_one (X : Type*) [WajsbergAlgebra X] :
    @One.one X (toBoundedBCKAlgebra X).toOne = wOne := rfl

@[simp] theorem toBoundedBCKAlgebra_zero (X : Type*) [WajsbergAlgebra X] :
    @Zero.zero X (toBoundedBCKAlgebra X).toZero = wNeg wOne := rfl

@[simp] theorem toBoundedBCKAlgebra_bckImp (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @BCKAlgebra.bckImp X (toBoundedBCKAlgebra X).toBCKAlgebra x y = wImp x y := rfl

@[simp] theorem toBoundedBCKAlgebra_le (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @LE.le X (toBoundedBCKAlgebra X).toLE x y ↔ wLe x y := Iff.rfl

/-- In the bounded BE algebra induced by a Wajsberg algebra, `BoundedBEAlgebra.bCompl` agrees
with Wajsberg negation `wNeg`. -/
@[simp]
theorem toBoundedBCKAlgebra_bCompl (X : Type*) [WajsbergAlgebra X] (x : X) :
    @BoundedBEAlgebra.bCompl X
      (@BoundedBCKAlgebra.toBoundedBEAlgebra X (toBoundedBCKAlgebra X)) x = wNeg x := by
  rw [@BoundedBEAlgebra.bCompl_def X
    (@BoundedBCKAlgebra.toBoundedBEAlgebra X (toBoundedBCKAlgebra X))]
  exact (wNeg_eq_wImp_wNeg_one x).symm

/-- Every Wajsberg algebra induces an involutive BE algebra sharing `1`, `0`, `≤`, and `imp` with
`WajsbergAlgebra.toBoundedBCKAlgebra`. -/
@[instance_reducible]
def toInvolutiveBEAlgebra (X : Type*) [WajsbergAlgebra X] : InvolutiveBEAlgebra X where
  toBoundedBEAlgebra := @BoundedBCKAlgebra.toBoundedBEAlgebra X (toBoundedBCKAlgebra X)
  bCompl_bCompl x := by
    rw [toBoundedBCKAlgebra_bCompl, toBoundedBCKAlgebra_bCompl, wNeg_wNeg]

@[simp] theorem toInvolutiveBEAlgebra_one (X : Type*) [WajsbergAlgebra X] :
    @One.one X (toInvolutiveBEAlgebra X).toOne = wOne := rfl

@[simp] theorem toInvolutiveBEAlgebra_zero (X : Type*) [WajsbergAlgebra X] :
    @Zero.zero X (toInvolutiveBEAlgebra X).toZero = wNeg wOne := rfl

@[simp] theorem toInvolutiveBEAlgebra_imp (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @BEAlgebra.imp X (toInvolutiveBEAlgebra X).toBEAlgebra x y = wImp x y := rfl

/-- The order of `toInvolutiveBEAlgebra X` agrees with `wLe`. -/
theorem toInvolutiveBEAlgebra_le (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @LE.le X (toInvolutiveBEAlgebra X).toLE x y ↔ wLe x y := Iff.rfl

/-- Complementation `bCompl` in `toInvolutiveBEAlgebra X` agrees with `wNeg`. -/
theorem toInvolutiveBEAlgebra_bCompl (X : Type*) [WajsbergAlgebra X] (x : X) :
    @BoundedBEAlgebra.bCompl X (toInvolutiveBEAlgebra X).toBoundedBEAlgebra x = wNeg x :=
  toBoundedBCKAlgebra_bCompl X x

/-- The involutive BE algebra induced by a Wajsberg algebra is join-commutative. -/
theorem isSupComm_toInvolutiveBEAlgebra (X : Type*) [WajsbergAlgebra X] :
    @BEAlgebra.IsSupComm X (toInvolutiveBEAlgebra X).toBEAlgebra := by
  rw [@BEAlgebra.isSupComm_iff X (toInvolutiveBEAlgebra X).toBEAlgebra]
  intro x y
  rw [@BEAlgebra.cup_def X (toInvolutiveBEAlgebra X).toBEAlgebra,
    @BEAlgebra.cup_def X (toInvolutiveBEAlgebra X).toBEAlgebra]
  exact wImp_comm_sup x y

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative involutive BE algebra structures on `X`. -/
def equivSupCommInvolutiveBEAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : InvolutiveBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } where
  toFun W := ⟨@toInvolutiveBEAlgebra X W, @isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A := @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.val.toBoundedBEAlgebra A.property
  left_inv W :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @toInvolutiveBEAlgebra_bCompl X W x) rfl
  right_inv A :=
    Subtype.ext <|
      InvolutiveBEAlgebra.ext rfl
        (@BoundedBEAlgebra.bCompl_one X A.val.toBoundedBEAlgebra) (fun _ _ ↦ rfl)

@[simp]
theorem equivSupCommInvolutiveBEAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivSupCommInvolutiveBEAlgebra X W =
      ⟨@toInvolutiveBEAlgebra X W, @isSupComm_toInvolutiveBEAlgebra X W⟩ :=
  rfl

@[simp]
theorem equivSupCommInvolutiveBEAlgebra_symm_apply {X : Type*}
    (A : { A : InvolutiveBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra }) :
    (equivSupCommInvolutiveBEAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.val.toBoundedBEAlgebra A.property :=
  rfl

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative bounded BE algebra structures on `X`. -/
def equivSupCommBoundedBEAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : BoundedBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } where
  toFun W :=
    ⟨(@toInvolutiveBEAlgebra X W).toBoundedBEAlgebra, @isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A := @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.val A.property
  left_inv W :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @toInvolutiveBEAlgebra_bCompl X W x) rfl
  right_inv A :=
    Subtype.ext <|
      BoundedBEAlgebra.ext rfl (@BoundedBEAlgebra.bCompl_one X A.val) (fun _ _ ↦ rfl)

@[simp]
theorem equivSupCommBoundedBEAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivSupCommBoundedBEAlgebra X W =
      ⟨(@toInvolutiveBEAlgebra X W).toBoundedBEAlgebra, @isSupComm_toInvolutiveBEAlgebra X W⟩ :=
  rfl

@[simp]
theorem equivSupCommBoundedBEAlgebra_symm_apply {X : Type*}
    (A : { A : BoundedBEAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra }) :
    (equivSupCommBoundedBEAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.val A.property :=
  rfl

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative bounded BCK algebra structures on `X`. -/
def equivSupCommBoundedBCKAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : BoundedBCKAlgebra X //
        @BEAlgebra.IsSupComm X (@BCKAlgebra.toBEAlgebra X A.toBCKAlgebra) } where
  toFun W := ⟨@toBoundedBCKAlgebra X W, @isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A :=
    @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X
      (@BoundedBCKAlgebra.toBoundedBEAlgebra X A.val) A.property
  left_inv W :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @toBoundedBCKAlgebra_bCompl X W x) rfl
  right_inv A :=
    Subtype.ext <|
      BoundedBCKAlgebra.ext rfl
        (@BoundedBEAlgebra.bCompl_one X (@BoundedBCKAlgebra.toBoundedBEAlgebra X A.val))
        (fun _ _ ↦ rfl)

@[simp]
theorem equivSupCommBoundedBCKAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivSupCommBoundedBCKAlgebra X W =
      ⟨@toBoundedBCKAlgebra X W, @isSupComm_toInvolutiveBEAlgebra X W⟩ :=
  rfl

@[simp]
theorem equivSupCommBoundedBCKAlgebra_symm_apply {X : Type*}
    (A : { A : BoundedBCKAlgebra X //
      @BEAlgebra.IsSupComm X (@BCKAlgebra.toBEAlgebra X A.toBCKAlgebra) }) :
    (equivSupCommBoundedBCKAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X
        (@BoundedBCKAlgebra.toBoundedBEAlgebra X A.val) A.property :=
  rfl

end WajsbergAlgebra

end BEAndBCKBridges

/-! ### Equivalences with MV-Algebras and Quantum-Wajsberg Algebras -/

section MVAndQuantumWajsbergBridges

namespace WajsbergAlgebra

@[simp] theorem toMVAlgebra_mvAdd (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @MVAlgebra.mvAdd X (toMVAlgebra X) x y = wImp (wNeg x) y := rfl

@[simp] theorem toMVAlgebra_mvNeg (X : Type*) [WajsbergAlgebra X] (x : X) :
    @MVAlgebra.mvNeg X (toMVAlgebra X) x = wNeg x := rfl

@[simp] theorem toMVAlgebra_mvZero (X : Type*) [WajsbergAlgebra X] :
    @MVAlgebra.mvZero X (toMVAlgebra X) = wNeg wOne := rfl

@[simp] theorem toMVAlgebra_mvOne (X : Type*) [WajsbergAlgebra X] :
    @MVAlgebra.mvOne X (toMVAlgebra X) = wOne := by
  rw [@MVAlgebra.mvOne_def X (toMVAlgebra X), toMVAlgebra_mvNeg, toMVAlgebra_mvZero, wNeg_wNeg]

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and Chang
`MVAlgebra` structures on `X`. -/
def equivMVAlgebra (X : Type*) : WajsbergAlgebra X ≃ MVAlgebra X where
  toFun W := @WajsbergAlgebra.toMVAlgebra X W
  invFun M := @MVAlgebra.toWajsbergAlgebra X M
  left_inv W := @WajsbergAlgebra.toWajsbergAlgebra_toMVAlgebra X W
  right_inv M := @MVAlgebra.toMVAlgebra_toWajsbergAlgebra X M

@[simp] theorem equivMVAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivMVAlgebra X W = @WajsbergAlgebra.toMVAlgebra X W := rfl

@[simp] theorem equivMVAlgebra_symm_apply {X : Type*} (M : MVAlgebra X) :
    (equivMVAlgebra X).symm M = @MVAlgebra.toWajsbergAlgebra X M := rfl

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and left-MV
algebra structures on `X`. -/
def equivLeftMVAlgebra (X : Type*) : WajsbergAlgebra X ≃ LeftMVAlgebra X :=
  (equivMVAlgebra X).trans (LeftMVAlgebra.equivMVAlgebra X).symm

@[simp] theorem equivLeftMVAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivLeftMVAlgebra X W = (@WajsbergAlgebra.toMVAlgebra X W).toRightMVAlgebra.toLeftMVAlgebra :=
  rfl

@[simp] theorem equivLeftMVAlgebra_symm_apply {X : Type*} (A : LeftMVAlgebra X) :
    (equivLeftMVAlgebra X).symm A =
      @MVAlgebra.toWajsbergAlgebra X A.toRightMVAlgebra.toMVAlgebra :=
  rfl

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and right-MV
algebra structures on `X`. -/
def equivRightMVAlgebra (X : Type*) : WajsbergAlgebra X ≃ RightMVAlgebra X :=
  (equivMVAlgebra X).trans (RightMVAlgebra.equivMVAlgebra X).symm

@[simp] theorem equivRightMVAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivRightMVAlgebra X W = (@WajsbergAlgebra.toMVAlgebra X W).toRightMVAlgebra := rfl

@[simp] theorem equivRightMVAlgebra_symm_apply {X : Type*} (A : RightMVAlgebra X) :
    (equivRightMVAlgebra X).symm A = @MVAlgebra.toWajsbergAlgebra X A.toMVAlgebra := rfl

/-- Every Wajsberg algebra is canonically a quantum-Wajsberg algebra sharing its underlying
involutive BE algebra structure `WajsbergAlgebra.toInvolutiveBEAlgebra X`. -/
@[instance_reducible]
def toQuantumWajsbergAlgebra (X : Type*) [W : WajsbergAlgebra X] : QuantumWajsbergAlgebra X where
  toInvolutiveBEAlgebra := toInvolutiveBEAlgebra X
  imp_cap_cap x y z := by
    let M : MVAlgebra X := WajsbergAlgebra.toMVAlgebra X
    let L : LeftMVAlgebra X := (LeftMVAlgebra.equivMVAlgebra X).symm M
    let Q : QuantumWajsbergAlgebra X :=
      (@LeftMVAlgebra.toLeftQuantumMVAlgebra X L).toQuantumWajsbergAlgebra
    have hI : Q.toInvolutiveBEAlgebra = toInvolutiveBEAlgebra X := by
      refine InvolutiveBEAlgebra.ext ?_ ?_ fun a b ↦ ?_
      · rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_one,
          LeftMVAlgebra.equivMVAlgebra_symm_one, toMVAlgebra_mvOne, toInvolutiveBEAlgebra_one]
      · rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_zero,
          LeftMVAlgebra.equivMVAlgebra_symm_zero, toMVAlgebra_mvZero, toInvolutiveBEAlgebra_zero]
      · rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_imp,
          LeftMVAlgebra.equivMVAlgebra_symm_mCompl, LeftMVAlgebra.equivMVAlgebra_symm_mOdot,
          LeftMVAlgebra.equivMVAlgebra_symm_mCompl, @MVAlgebra.mvNeg_mvMul X M,
          @MVAlgebra.mvNeg_neg X M, toMVAlgebra_mvAdd, toMVAlgebra_mvNeg, wNeg_wNeg,
          toInvolutiveBEAlgebra_imp]
    have hqw := Q.imp_cap_cap x y z
    rwa [hI] at hqw

@[simp] theorem toQuantumWajsbergAlgebra_one (X : Type*) [WajsbergAlgebra X] :
    @One.one X (toQuantumWajsbergAlgebra X).toOne = wOne := rfl

@[simp] theorem toQuantumWajsbergAlgebra_zero (X : Type*) [WajsbergAlgebra X] :
    @Zero.zero X (toQuantumWajsbergAlgebra X).toZero = wNeg wOne := rfl

@[simp] theorem toQuantumWajsbergAlgebra_imp (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @BEAlgebra.imp X (toQuantumWajsbergAlgebra X).toBEAlgebra x y = wImp x y := rfl

/-- The order of `toQuantumWajsbergAlgebra X` agrees with `wLe`. -/
theorem toQuantumWajsbergAlgebra_le (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @LE.le X (toQuantumWajsbergAlgebra X).toLE x y ↔ wLe x y := Iff.rfl

/-- Complementation `bCompl` in `toQuantumWajsbergAlgebra X` agrees with `wNeg`. -/
theorem toQuantumWajsbergAlgebra_bCompl (X : Type*) [WajsbergAlgebra X] (x : X) :
    @BoundedBEAlgebra.bCompl X (toQuantumWajsbergAlgebra X).toBoundedBEAlgebra x = wNeg x :=
  toInvolutiveBEAlgebra_bCompl X x

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative quantum-Wajsberg algebra structures on `X`. -/
def equivSupCommQuantumWajsbergAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : QuantumWajsbergAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra } where
  toFun W := ⟨@toQuantumWajsbergAlgebra X W, @isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A := @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.val.toBoundedBEAlgebra A.property
  left_inv W :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @toInvolutiveBEAlgebra_bCompl X W x) rfl
  right_inv A :=
    Subtype.ext <|
      QuantumWajsbergAlgebra.ext rfl
        (@BoundedBEAlgebra.bCompl_one X A.val.toBoundedBEAlgebra) (fun _ _ ↦ rfl)

@[simp] theorem equivSupCommQuantumWajsbergAlgebra_apply {X : Type*} (W : WajsbergAlgebra X) :
    equivSupCommQuantumWajsbergAlgebra X W =
      ⟨@toQuantumWajsbergAlgebra X W, @isSupComm_toInvolutiveBEAlgebra X W⟩ := rfl

@[simp] theorem equivSupCommQuantumWajsbergAlgebra_symm_apply {X : Type*}
    (A : { A : QuantumWajsbergAlgebra X // @BEAlgebra.IsSupComm X A.toBEAlgebra }) :
    (equivSupCommQuantumWajsbergAlgebra X).symm A =
      @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.val.toBoundedBEAlgebra A.property := rfl

end WajsbergAlgebra

namespace ClosedSubmodule

/-- The infinite orthomodular quantum-Wajsberg algebra
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` does not arise from any Wajsberg algebra structure
on the same carrier. -/
theorem not_exists_wajsbergAlgebra_euclideanFin2 :
    ¬ ∃ W : WajsbergAlgebra (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))),
      @WajsbergAlgebra.toQuantumWajsbergAlgebra _ W =
        ComplOrthomodularLattice.toQuantumWajsbergAlgebra _ := by
  rintro ⟨W, hW⟩
  have hsup : @BEAlgebra.IsSupComm _
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra _ W).toBEAlgebra :=
    @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra _ W
  rw [hW] at hsup
  exact not_isSupComm_closedSubmodule_euclideanFin2 hsup

end ClosedSubmodule

end MVAndQuantumWajsbergBridges

end
