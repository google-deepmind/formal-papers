module

public import PaperLib.SetTheory.IteratedProperForcing.BoundedForcing

/-!
# Transparent Properness Formula and Internal Forced Properness

This file defines a concrete, transparent `Language.set.Formula (Fin 3)` `fProperCore` expressing
internal properness and builds the uniformly definable ground-model predicate `IsForcedProper` (and
its transitive-class counterpart `IsClassForcedProper`):

- Concrete bounded-formula builders `fSub`, `fPair`, `fPairMem`, `fIsFunc`, `fIsInj`,
  `fIsCountable`, `fIsClub`, `fIsDense`, `fIsGenCond`, `fProperCore`, with exact realization on
  every transitive class `C`.
- `properSliceOrd`, `properSliceSet`, `IsForcedProper`, `IsClassForcedProper`,
  `uDef_isClassForcedProper`, `isClassForcedProper_iff_isForcedProper`,
  `isClassForcedProper_rankSlice_iff`, `UltCollapse.isClassForcedProper_N_of_sub`,
  `UltCollapse.isClassForcedProper_jApp_iff`.
- Soundness (`IsForcedProper.isModelProper_nameVal`), completeness from a generic filter
  (`exists_forces_fProperCore_of_isModelProper`), and `mixNameLe` congruence/mixing lemmas.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

open PaperLib.SetTheory

section ForcedProper

/-- Free variable term in `Language.set.Term (Fin k ⊕ Fin m)`. -/
abbrev fVar {k m : ℕ} (i : Fin k) : Language.set.Term (Fin k ⊕ Fin m) :=
  Term.var (Sum.inl i)

/-- Bound variable term in `Language.set.Term (Fin k ⊕ Fin m)`. -/
abbrev bVar {k m : ℕ} (j : Fin m) : Language.set.Term (Fin k ⊕ Fin m) :=
  Term.var (Sum.inr j)

/-- Lifts a `Language.set.Term (Fin k ⊕ Fin m)` past one inner quantifier. -/
abbrev liftT {k m : ℕ} (t : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.Term (Fin k ⊕ Fin (m + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

@[simp]
theorem evalSetTerm_liftT {k m : ℕ} (t : Language.set.Term (Fin k ⊕ Fin m))
    (v : Fin k → ZFSet.{u}) (xs : Fin m → ZFSet.{u}) (τ : ZFSet.{u}) :
    evalSetTerm (liftT t) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
  cases t with
  | var x => cases x <;> simp [liftT]
  | func f _ => exact Empty.elim f

theorem realize_liftT {M : Type*} [Language.set.Structure M] {k m : ℕ}
    (t : Language.set.Term (Fin k ⊕ Fin m))
    (v : Fin k → M) (xs : Fin m → M) (a : M) :
    (liftT t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  cases t with
  | var x => cases x <;> simp [liftT]
  | func f _ => exact Empty.elim f

/-- Subset formula `t₁ ⊆ t₂`. -/
def fSub {k m : ℕ} (t₁ t₂ : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  ((bVar (Fin.last m)).bdMem (liftT t₁)).imp ((bVar (Fin.last m)).bdMem (liftT t₂)) |>.all

/-- Kuratowski pair formula `t₃ = ZFSet.pair t₁ t₂`, exact on every transitive class. -/
def fPair {k m : ℕ} (t₁ t₂ t₃ : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let u := bVar (k := k) (Fin.last m).castSucc
  let v := bVar (k := k) (Fin.last (m + 1))
  let t₁' := liftT (liftT t₁); let t₂' := liftT (liftT t₂); let t₃' := liftT (liftT t₃)
  ((isUpairBForm t₁' t₁' u ⊓ isUpairBForm t₁' t₂' v) ⊓ isUpairBForm u v t₃').ex.ex

/-- Pair membership formula `ZFSet.pair t₁ t₂ ∈ t₃`, exact on every transitive class. -/
def fPairMem {k m : ℕ} (t₁ t₂ t₃ : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  ((bVar (Fin.last m)).bdMem (liftT t₃) ⊓
    fPair (liftT t₁) (liftT t₂) (bVar (Fin.last m))).ex

/-- Function formula `ZFSet.IsFunc tA tB tf`, exact on every transitive class. -/
def fIsFunc {k m : ℕ} (tA tB tf : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let w := bVar (k := k) (Fin.last m)
  let a1 := bVar (k := k) (Fin.last (m + 1))
  let b1 := bVar (k := k) (Fin.last (m + 2))
  let hsub := ((w.bdMem (liftT tf)).imp <|
    ((a1.bdMem (liftT (liftT tA))) ⊓
      ((b1.bdMem (liftT (liftT (liftT tB)))) ⊓
        fPair (liftT a1) b1 (liftT (liftT w))).ex).ex).all
  let a := bVar (k := k) (Fin.last m)
  let b := bVar (k := k) (Fin.last (m + 1))
  let b' := bVar (k := k) (Fin.last (m + 2))
  let htot := ((a.bdMem (liftT tA)).imp <|
    ((b.bdMem (liftT (liftT tB))) ⊓
      (fPairMem (liftT a) b (liftT (liftT tf)) ⊓
        ((fPairMem (liftT (liftT a)) b' (liftT (liftT (liftT tf)))).imp
          (b'.bdEqual (liftT b))).all)).ex).all
  hsub ⊓ htot

/-- Injection formula `ZFSet.IsZFInjection tA tB tf`, exact on every transitive class. -/
def fIsInj {k m : ℕ} (tA tB tf : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let a1 := bVar (k := k) (Fin.last m)
  let a2 := bVar (k := k) (Fin.last (m + 1))
  let b := bVar (k := k) (Fin.last (m + 2))
  fIsFunc tA tB tf ⊓
    ((a1.bdMem (liftT tA)).imp <|
      ((a2.bdMem (liftT (liftT tA))).imp <|
        ((fPairMem (liftT (liftT a1)) b (liftT (liftT (liftT tf)))).imp <|
          (fPairMem (liftT a2) b (liftT (liftT (liftT tf)))).imp
            ((liftT (liftT a1)).bdEqual (liftT a2))).all).all).all

/-- Countability formula `∃ f, ZFSet.IsZFInjection tX tom f`. -/
def fIsCountable {k m : ℕ} (tX tom : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  (fIsInj (liftT tX) (liftT tom) (bVar (Fin.last m))).ex

/-- Club formula `IsClassClub C H K` with explicit parameter `tom = ω`. -/
def fIsClub {k m : ℕ} (tH tK tom : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let X := bVar (k := k) (Fin.last m)
  let h1 := ((X.bdMem (liftT tK)).imp
    (fSub X (liftT tH) ⊓ fIsCountable X (liftT tom))).all
  let Y := bVar (k := k) (Fin.last m)
  let X2 := bVar (k := k) (Fin.last (m + 1))
  let h2 := ((fSub Y (liftT tH)).imp <| (fIsCountable Y (liftT tom)).imp <|
    (X2.bdMem (liftT (liftT tK)) ⊓ fSub (liftT Y) X2).ex).all
  let f := bVar (k := k) (Fin.last m)
  let m1 := bVar (k := k) (Fin.last (m + 1))
  let n1 := bVar (k := k) (Fin.last (m + 2))
  let X3 := bVar (k := k) (Fin.last (m + 3))
  let Y3 := bVar (k := k) (Fin.last (m + 4))
  let hmon :=
    ((m1.bdMem (liftT (liftT tom))).imp <|
      ((n1.bdMem (liftT (liftT (liftT tom)))).imp <|
        (((liftT m1).bdMem n1 ⊔ (liftT m1).bdEqual n1).imp <|
          ((fPairMem (liftT (liftT m1)) X3 (liftT (liftT (liftT f)))).imp <|
            ((fPairMem (liftT (liftT n1)) Y3 (liftT (liftT (liftT (liftT f))))).imp <|
              fSub (liftT X3) Y3).all).all)).all).all
  let U := bVar (k := k) (Fin.last (m + 1))
  let z := bVar (k := k) (Fin.last (m + 2))
  let n2 := bVar (k := k) (Fin.last (m + 3))
  let X4 := bVar (k := k) (Fin.last (m + 4))
  let hunion :=
    ((z.bdMem (liftT U)).iff <|
      z.bdMem (liftT (liftT (liftT tH))) ⊓
        (n2.bdMem (liftT (liftT (liftT (liftT tom)))) ⊓
          (fPairMem (liftT n2) X4 (liftT (liftT (liftT (liftT f)))) ⊓
            (liftT (liftT z)).bdMem X4).ex).ex).all
  let h3 := ((fIsFunc (liftT tom) (liftT tK) f).imp <|
    hmon.imp ((U.bdMem (liftT (liftT tK)) ⊓ hunion).ex)).all
  h1 ⊓ (h2 ⊓ h3)

/-- Dense subset formula `IsModelDenseSubset tQ tle tD`. -/
def fIsDense {k m : ℕ} (tQ tle tD : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let p := bVar (k := k) (Fin.last m)
  let d := bVar (k := k) (Fin.last (m + 1))
  fSub tD tQ ⊓
    ((p.bdMem (liftT tQ)).imp
      ((d.bdMem (liftT (liftT tD)) ⊓ fPairMem d (liftT p) (liftT (liftT tle))).ex)).all

/-- Generic condition formula `IsModelGenericCond tQ tle tX tq`. -/
def fIsGenCond {k m : ℕ} (tQ tle tX tq : Language.set.Term (Fin k ⊕ Fin m)) :
    Language.set.BoundedFormula (Fin k) m :=
  let D := bVar (k := k) (Fin.last m)
  let r := bVar (k := k) (Fin.last (m + 1))
  let d := bVar (k := k) (Fin.last (m + 2))
  let s := bVar (k := k) (Fin.last (m + 3))
  ((D.bdMem (liftT tX)).imp <|
    (fIsDense (liftT tQ) (liftT tle) D).imp <|
      ((r.bdMem (liftT (liftT tQ))).imp <|
        (fPairMem r (liftT (liftT tq)) (liftT (liftT tle))).imp <|
          (d.bdMem (liftT (liftT D)) ⊓
            (d.bdMem (liftT (liftT (liftT tX))) ⊓
              (s.bdMem (liftT (liftT (liftT (liftT tQ)))) ⊓
                (fPairMem s (liftT (liftT r)) (liftT (liftT (liftT (liftT tle)))) ⊓
                  fPairMem s (liftT d) (liftT (liftT (liftT (liftT tle)))))).ex)).ex).all).all

/-- Concrete, transparent properness core formula in 3 free variables `(0 = Q, 1 = leQ, 2 = om)`. -/
def fProperCore : Language.set.Formula (Fin 3) :=
  let Q0 := fVar (k := 3) (m := 0) 0
  let le0 := fVar (k := 3) (m := 0) 1
  let om0 := fVar (k := 3) (m := 0) 2
  let H := bVar (k := 3) (Fin.last 0)
  let z := bVar (k := 3) (Fin.last 1)
  let hHspec :=
    ((z.bdMem (liftT H)).iff (z.bdMem (liftT (liftT Q0)) ⊔ fSub z (liftT (liftT Q0)))).all
  let K := bVar (k := 3) (Fin.last 1)
  let X := bVar (k := 3) (Fin.last 2)
  let p := bVar (k := 3) (Fin.last 3)
  let q := bVar (k := 3) (Fin.last 4)
  let hGen :=
    ((X.bdMem (liftT K)).imp <|
      ((p.bdMem (liftT X)).imp <|
        (p.bdMem (liftT (liftT (liftT (liftT Q0))))).imp <|
          (q.bdMem (liftT (liftT (liftT (liftT (liftT Q0))))) ⊓
            (fPairMem q (liftT p) (liftT (liftT (liftT (liftT (liftT le0))))) ⊓
              fIsGenCond (liftT (liftT (liftT (liftT (liftT Q0)))))
                (liftT (liftT (liftT (liftT (liftT le0)))))
                (liftT (liftT X)) q)).ex).all).all
  (hHspec ⊓ (fIsClub (liftT H) K (liftT (liftT om0)) ⊓ hGen).ex).ex

@[simp]
theorem realize_fSub {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (t₁ t₂ : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fSub t₁ t₂).Realize v xs ↔
      (t₁.realize (Sum.elim v xs)).val ⊆ (t₂.realize (Sum.elim v xs)).val := by
  simp only [fSub, BoundedFormula.realize_all, BoundedFormula.realize_imp, Term.realize_bdMem,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_liftT]
  exact ⟨fun h z hz ↦ h ⟨z, htr.mem_of_mem (t₁.realize (Sum.elim v xs)).property hz⟩ hz,
    fun h z hz ↦ h hz⟩

@[simp]
theorem realize_fPair {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (t₁ t₂ t₃ : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fPair t₁ t₂ t₃).Realize v xs ↔
      (t₃.realize (Sum.elim v xs)).val =
        ZFSet.pair (t₁.realize (Sum.elim v xs)).val (t₂.realize (Sum.elim v xs)).val := by
  simp only [fPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isUpairBForm htr, realize_liftT, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc]
  set a := (t₁.realize (Sum.elim v xs)).val
  set b := (t₂.realize (Sum.elim v xs)).val
  set c := t₃.realize (Sum.elim v xs)
  have haa : ({a, a} : ZFSet.{u}) = {a} := by ext z; simp
  constructor
  · rintro ⟨u, v', ⟨hu, hv'⟩, hc⟩
    rw [hc, hu, hv', haa]; rfl
  · intro hc
    have h1 : ({a} : ZFSet.{u}) ∈ c.val := by
      rw [hc]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
    have h2 : ({a, b} : ZFSet.{u}) ∈ c.val := by
      rw [hc]; exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))
    exact ⟨⟨{a}, htr.mem_of_mem c.property h1⟩, ⟨{a, b}, htr.mem_of_mem c.property h2⟩, ⟨haa.symm,
        rfl⟩, hc⟩

@[simp]
theorem realize_fPairMem {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (t₁ t₂ t₃ : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fPairMem t₁ t₂ t₃).Realize v xs ↔
      ZFSet.pair (t₁.realize (Sum.elim v xs)).val (t₂.realize (Sum.elim v xs)).val ∈
        (t₃.realize (Sum.elim v xs)).val := by
  simp only [fPairMem, BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
    realize_fPair htr, realize_liftT, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  exact ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ hw,
    fun hmem ↦ ⟨⟨_, htr.mem_of_mem (t₃.realize (Sum.elim v xs)).property hmem⟩, hmem, rfl⟩⟩

@[simp]
theorem realize_fIsFunc {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tA tB tf : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fIsFunc tA tB tf).Realize v xs ↔
      ZFSet.IsFunc (tA.realize (Sum.elim v xs)).val (tB.realize (Sum.elim v xs)).val
        (tf.realize (Sum.elim v xs)).val := by
  simp only [fIsFunc, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_bdMem, realize_fPair htr, realize_fPairMem htr, realize_liftT,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Subtype.ext_iff]
  set A := tA.realize (Sum.elim v xs)
  set B := tB.realize (Sum.elim v xs)
  set f := tf.realize (Sum.elim v xs)
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hweq⟩ := hsub ⟨w, htr.mem_of_mem f.property hw⟩ hw
      have hweq' : w = ZFSet.pair a.val b.val := hweq
      rw [hweq']
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
    · obtain ⟨b, _, hab, huniq⟩ := htot ⟨a, htr.mem_of_mem A.property ha⟩ ha
      exact ⟨b.val, hab, fun b' hb' ↦ huniq ⟨b', pfa_pairR_mem htr
          (htr.mem_of_mem f.property hb')⟩ hb'⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hweq⟩ := ZFSet.mem_prod.mp (hsub hw)
      exact ⟨⟨a, htr.mem_of_mem A.property ha⟩, ha, ⟨b, htr.mem_of_mem B.property hb⟩, hb, hweq⟩
    · obtain ⟨b, hab, huniq⟩ := htot a.val ha
      have hbB : b ∈ B.val := (ZFSet.pair_mem_prod.mp (hsub hab)).2
      exact ⟨⟨b, htr.mem_of_mem B.property hbB⟩, hbB, hab, fun b' hb' ↦ huniq b'.val hb'⟩

@[simp]
theorem realize_fIsInj {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tA tB tf : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fIsInj tA tB tf).Realize v xs ↔
      ZFSet.IsZFInjection (tA.realize (Sum.elim v xs)).val (tB.realize (Sum.elim v xs)).val
        (tf.realize (Sum.elim v xs)).val := by
  simp only [fIsInj, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
    realize_fIsFunc htr, realize_fPairMem htr, realize_liftT, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Subtype.ext_iff]
  set A := tA.realize (Sum.elim v xs)
  set f := tf.realize (Sum.elim v xs)
  refine and_congr_right fun _ ↦ ⟨fun h a₁ ha₁ a₂ ha₂ b h1 h2 ↦
    h ⟨a₁, htr.mem_of_mem A.property ha₁⟩ ha₁ ⟨a₂, htr.mem_of_mem A.property ha₂⟩ ha₂
      ⟨b, pfa_pairR_mem htr (htr.mem_of_mem f.property h1)⟩ h1 h2,
    fun h a₁ ha₁ a₂ ha₂ b h1 h2 ↦ h a₁.val ha₁ a₂.val ha₂ b.val h1 h2⟩

@[simp]
theorem realize_fIsCountable {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tX tom : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fIsCountable tX tom).Realize v xs ↔
      ∃ f ∈ C, ZFSet.IsZFInjection (tX.realize (Sum.elim v xs)).val
        (tom.realize (Sum.elim v xs)).val f := by
  simp only [fIsCountable, BoundedFormula.realize_ex, realize_fIsInj htr, realize_liftT,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.val, f.property, hf⟩, fun ⟨f, hfC, hf⟩ ↦ ⟨⟨f, hfC⟩, hf⟩⟩

theorem realize_fIsDense {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tQ tle tD : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fIsDense tQ tle tD).Realize v xs ↔
      IsModelDenseSubset (tQ.realize (Sum.elim v xs)).val (tle.realize (Sum.elim v xs)).val
        (tD.realize (Sum.elim v xs)).val := by
  simp only [fIsDense, isModelDenseSubset_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    Term.realize_bdMem, realize_fSub htr, realize_fPairMem htr, realize_liftT,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  set Q := tQ.realize (Sum.elim v xs)
  set D := tD.realize (Sum.elim v xs)
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨d, hdD, hdp⟩ := h ⟨p, htr.mem_of_mem Q.property hp⟩ hp
    exact ⟨d.val, hdD, hdp⟩
  · obtain ⟨d, hdD, hdp⟩ := h p.val hp
    exact ⟨⟨d, htr.mem_of_mem D.property hdD⟩, hdD, hdp⟩

theorem realize_fIsGenCond {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tQ tle tX tq : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C) :
    (fIsGenCond tQ tle tX tq).Realize v xs ↔
      IsModelGenericCond (tQ.realize (Sum.elim v xs)).val (tle.realize (Sum.elim v xs)).val
        (tX.realize (Sum.elim v xs)).val (tq.realize (Sum.elim v xs)).val := by
  simp only [fIsGenCond, isModelGenericCond_iff, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Term.realize_bdMem, realize_fIsDense htr, realize_fPairMem htr, realize_liftT,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  set Q := tQ.realize (Sum.elim v xs)
  set X := tX.realize (Sum.elim v xs)
  constructor
  · intro h D hDX hD r hr hrq
    obtain ⟨d, hdD, hdX, s, hsQ, hsr, hsd⟩ :=
      h ⟨D, htr.mem_of_mem X.property hDX⟩ hDX hD ⟨r, htr.mem_of_mem Q.property hr⟩ hr hrq
    exact ⟨d.val, hdD, hdX, s.val, hsQ, hsr, hsd⟩
  · intro h D hDX hD r hr hrq
    obtain ⟨d, hdD, hdX, s, hsQ, hsr, hsd⟩ := h D.val hDX hD r.val hr hrq
    exact ⟨⟨d, htr.mem_of_mem X.property hdX⟩, hdD, hdX, ⟨s, htr.mem_of_mem Q.property hsQ⟩, hsQ,
        hsr, hsd⟩

theorem realize_fIsClub {C : ZFClass.{u}} (htr : C.IsTransitiveClass) {k m : ℕ}
    (tH tK tom : Language.set.Term (Fin k ⊕ Fin m)) (v : Fin k → C) (xs : Fin m → C)
    (hom : (tom.realize (Sum.elim v xs)).val = Ordinal.omega0.toZFSet) :
    (fIsClub tH tK tom).Realize v xs ↔
      IsClassClub C (tH.realize (Sum.elim v xs)).val (tK.realize (Sum.elim v xs)).val := by
  simp only [fIsClub, isClassClub_iff, isClassCountable_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    Term.realize_bdMem, realize_fSub htr, realize_fIsCountable htr, realize_fIsFunc htr,
    realize_fPairMem htr, realize_liftT, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Subtype.ext_iff]
  set H := tH.realize (Sum.elim v xs)
  set K := tK.realize (Sum.elim v xs)
  set om := tom.realize (Sum.elim v xs)
  have hcnt : ∀ X ∈ C, (∃ f ∈ C, ZFSet.IsZFInjection X om.val f) ↔
      (X ∈ C ∧ ∃ om' ∈ C, om' = Ordinal.omega0.toZFSet ∧ ∃ f ∈ C, ZFSet.IsZFInjection X om' f) :=
    fun X hXC ↦ ⟨fun ⟨f, hfC, hf⟩ ↦ ⟨hXC, om.val, om.property, hom, f, hfC, hf⟩,
      fun ⟨_, om', _, hom', f, hfC, hf⟩ ↦ ⟨f, hfC, (hom'.trans hom.symm) ▸ hf⟩⟩
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h X hXK ↦ let ⟨hsub, hfc⟩ := h ⟨X, htr.mem_of_mem K.property hXK⟩ hXK
        ⟨hsub, (hcnt X (htr.mem_of_mem K.property hXK)).mp hfc⟩,
      fun h X hXK ↦ by
        obtain ⟨hsub, hfc⟩ := h X.val hXK
        exact ⟨hsub, (hcnt X.val X.property).mpr hfc⟩⟩
  · exact ⟨fun h Y hYC hYH hYcnt ↦ let ⟨X, hXK, hYX⟩ := h ⟨Y, hYC⟩ hYH ((hcnt Y hYC).mpr hYcnt)
        ⟨X.val, hXK, hYX⟩,
      fun h Y hYH hYcnt ↦ by
        obtain ⟨X, hXK, hYX⟩ := h Y.val Y.property hYH ((hcnt Y.val Y.property).mp hYcnt)
        exact ⟨⟨X, htr.mem_of_mem K.property hXK⟩, hXK, hYX⟩⟩
  · constructor
    · intro h om' _ hom' f hfC hfFunc hmon
      have homEq : om' = om.val := hom'.trans hom.symm
      subst homEq
      obtain ⟨U, hUK, hUiff⟩ := h ⟨f, hfC⟩ hfFunc fun m hm n hn hmn X hmX Y hnY ↦
        hmon m.val hm n.val hn hmn X.val Y.val hmX hnY
      refine ⟨U.val, hUK, fun z ↦ ⟨fun hzU ↦ ?_, fun ⟨hzH, n, hn, X, hnX, hzX⟩ ↦ ?_⟩⟩
      · obtain ⟨hzH, n, hn, X, hnX, hzX⟩ := (hUiff ⟨z, htr.mem_of_mem U.property hzU⟩).mp hzU
        exact ⟨hzH, n.val, hn, X.val, hnX, hzX⟩
      · exact (hUiff ⟨z, htr.mem_of_mem H.property hzH⟩).mpr
          ⟨hzH, ⟨n, htr.mem_of_mem om.property hn⟩, hn,
            ⟨X, pfa_pairR_mem htr (htr.mem_of_mem hfC hnX)⟩, hnX, hzX⟩
    · intro h f hfFunc hmon
      have hmon' : ∀ m ∈ om.val, ∀ n ∈ om.val, (m ∈ n ∨ m = n) → ∀ X Y,
          ZFSet.pair m X ∈ f.val → ZFSet.pair n Y ∈ f.val → X ⊆ Y := fun m hm n hn hmn X Y hmX hnY ↦
        hmon ⟨m, htr.mem_of_mem om.property hm⟩ hm ⟨n, htr.mem_of_mem om.property hn⟩ hn hmn
          ⟨X, pfa_pairR_mem htr (htr.mem_of_mem f.property hmX)⟩ hmX
          ⟨Y, pfa_pairR_mem htr (htr.mem_of_mem f.property hnY)⟩ hnY
      obtain ⟨U, hUK, hUiff⟩ := h om.val om.property hom f.val f.property hfFunc hmon'
      refine ⟨⟨U, htr.mem_of_mem K.property hUK⟩, hUK, fun z ↦ ?_⟩
      change z.val ∈ U ↔ z.val ∈ H.val ∧
        ∃ a : C, a.val ∈ om.val ∧ ∃ a₁ : C, ZFSet.pair a.val a₁.val ∈ f.val ∧ z.val ∈ a₁.val
      rw [hUiff z.val]
      refine and_congr_right fun _ ↦
        ⟨fun ⟨n, hn, X, hnX, hzX⟩ ↦
            ⟨⟨n, htr.mem_of_mem om.property hn⟩, hn,
              ⟨X, pfa_pairR_mem htr (htr.mem_of_mem f.property hnX)⟩, hnX, hzX⟩,
          fun ⟨n, hn, X, hnX, hzX⟩ ↦ ⟨n.val, hn, X.val, hnX, hzX⟩⟩

/-- Exact realization of `fProperCore` in ANY transitive class `C` (with `om = ω`). -/
theorem realize_fProperCore {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {Q leQ om : ZFSet.{u}} (hQC : Q ∈ C) (hleC : leQ ∈ C) (homC : om ∈ C)
    (hom : om = Ordinal.omega0.toZFSet) :
    fProperCore.Realize (M := C) ![⟨Q, hQC⟩, ⟨leQ, hleC⟩, ⟨om, homC⟩] ↔
      ∃ H ∈ C, (∀ z ∈ C, z ∈ H ↔ z ∈ Q ∨ z ⊆ Q) ∧
        ∃ K ∈ C, IsClassClub C H K ∧
          ∀ X ∈ K, ∀ p ∈ X, p ∈ Q →
            ∃ q ∈ Q, ZFSet.pair q p ∈ leQ ∧ IsModelGenericCond Q leQ X q := by
  change BoundedFormula.Realize fProperCore (M := C) ![⟨Q, hQC⟩, ⟨leQ, hleC⟩, ⟨om, homC⟩]
    default ↔ _
  simp only [fProperCore, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_imp, Term.realize_bdMem, realize_fSub htr, realize_fPairMem htr,
    realize_fIsGenCond htr, realize_liftT, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨H, hHspec, K, hKclub, hKgen⟩
    have hKclub' : IsClassClub C H.val K.val :=
      (realize_fIsClub htr _ _ _ _ _ (by simp [hom])).mp hKclub
    refine ⟨H.val, H.property, fun z hzC ↦ hHspec ⟨z, hzC⟩, K.val, K.property, hKclub', fun X hXK
        p hpX hpQ ↦ ?_⟩
    have hXC : X ∈ C := htr.mem_of_mem K.property hXK
    obtain ⟨q, hqQ, hqp, hgen⟩ := hKgen ⟨X, hXC⟩ hXK ⟨p, htr.mem_of_mem hXC hpX⟩ hpX hpQ
    exact ⟨q.val, hqQ, hqp, hgen⟩
  · rintro ⟨H, hHC, hHspec, K, hKC, hKclub, hKgen⟩
    refine ⟨⟨H, hHC⟩, fun z ↦ hHspec z.val z.property, ⟨K, hKC⟩, ?_, fun X hXK p hpX hpQ ↦ ?_⟩
    · exact (realize_fIsClub htr _ _ _ _ _ (by simp [hom])).mpr hKclub
    · obtain ⟨q, hqQ, hqp, hgen⟩ := hKgen X.val hXK p.val hpX hpQ
      exact ⟨⟨q, htr.mem_of_mem hQC hqQ⟩, hqQ, hqp, hgen⟩

/-- On any transitive class `C` containing `(Q, leQ, ∅, ω)` with `ZFSet.IsZFForcingPoset Q leQ ∅`,
`fProperCore` is equivalent to `IsClassProper C Q leQ ∅`. -/
theorem realize_fProperCore_iff_isClassProper {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {Q leQ : ZFSet.{u}} (hQP : ZFSet.IsZFForcingPoset Q leQ ∅)
    (hQC : Q ∈ C) (hleC : leQ ∈ C) (hωC : Ordinal.omega0.toZFSet ∈ C) :
    fProperCore.Realize (M := C) ![⟨Q, hQC⟩, ⟨leQ, hleC⟩, ⟨Ordinal.omega0.toZFSet, hωC⟩] ↔
      IsClassProper C Q leQ ∅ := by
  have heC : (∅ : ZFSet.{u}) ∈ C := htr.mem_of_mem hQC hQP.1
  rw [realize_fProperCore htr hQC hleC hωC rfl, isClassProper_iff]
  simp only [hQP, hQC, hleC, heC, true_and]

/-- Iterated ordinal successor `x ↦ insert x x` applied `n` times. -/
def succIter : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, x => x
  | n + 1, x => insert (succIter n x) (succIter n x)

@[simp]
theorem succIter_zero (x : ZFSet.{u}) : succIter 0 x = x := rfl

@[simp]
theorem succIter_succ (n : ℕ) (x : ZFSet.{u}) :
    succIter (n + 1) x = insert (succIter n x) (succIter n x) := rfl

theorem succIter_toZFSet (n : ℕ) (γ : Ordinal.{u}) :
    succIter n γ.toZFSet = (γ + n).toZFSet := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succIter_succ, ih, ← Ordinal.toZFSet_add_one, add_assoc]
    simp

theorem IsRudimentaryClosed.succIter_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed) :
    ∀ (n : ℕ) {x : ZFSet.{u}}, x ∈ M → succIter n x ∈ M
  | 0, _, hx => hx
  | n + 1, _, hx => hrud.insert_mem (hrud.succIter_mem n hx) (hrud.succIter_mem n hx)

/-- `succIter n` is uniformly first-order definable across all transitive classes. -/
theorem uDef_succIter : ∀ n : ℕ,
    UniformDef IsTransitiveClass.{u} 2 (fun _ xs ↦ (xs 1).val = succIter n (xs 0).val)
  | 0 => UniformDef.congr (fun _ _ xs ↦ by simp [Subtype.ext_iff]) (UniformDef.of_eq 1 0)
  | n + 1 =>
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [succIter_succ, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro h
        have hw : succIter n (xs 0).val ∈ (xs 1).val := h ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
        exact ⟨⟨succIter n (xs 0).val, htr.mem_of_mem (xs 1).property hw⟩, rfl, h⟩
      · rintro ⟨w, hw, h⟩
        exact h.trans (by rw [hw])) <|
      UniformDef.ex (((uDef_succIter n).relabel ![1, 0]).and (uDef_isInsert.relabel ![0, 0, 2]))

/-- Name-slice ordinal height sufficient to hold all properness witnesses for a forcing poset on
carrier `Q`: `max Q.rank Ordinal.omega0 + 10`. -/
noncomputable def properSliceOrd (Q : ZFSet.{u}) : Ordinal.{u} :=
  max Q.rank Ordinal.omega0 + 10

/-- The ordinal `properSliceOrd Q` represented as a `ZFSet`. -/
noncomputable def properSliceSet (Q : ZFSet.{u}) : ZFSet.{u} :=
  (properSliceOrd Q).toZFSet

theorem properSliceSet_eq_succIter {Q : ZFSet.{u}} (hQ : Q.IsOrdinal) :
    properSliceSet Q = succIter 10 (Q ∪ Ordinal.omega0.toZFSet) := by
  have hU : Q ∪ Ordinal.omega0.toZFSet = (max Q.rank Ordinal.omega0).toZFSet := by
    conv_lhs => rw [← hQ.toZFSet_rank_eq]
    rcases le_total Q.rank Ordinal.omega0 with h | h
    · rw [max_eq_right h]
      ext z; simp only [ZFSet.mem_union, or_iff_right_iff_imp]
      exact fun hz ↦ Ordinal.toZFSet_subset_toZFSet_iff.mpr h hz
    · rw [max_eq_left h]
      ext z; simp only [ZFSet.mem_union, or_iff_left_iff_imp]
      exact fun hz ↦ Ordinal.toZFSet_subset_toZFSet_iff.mpr h hz
  rw [hU, succIter_toZFSet]; rfl

theorem properSliceSet_mem_of_isOrdinal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {Q : ZFSet.{u}} (hQ : Q.IsOrdinal) (hQM : Q ∈ M) :
    properSliceSet Q ∈ M := by
  rw [properSliceSet_eq_succIter hQ]
  exact hM.isRudimentaryClosed.succIter_mem 10
    (hM.isRudimentaryClosed.union_mem hQM hM.pfa_omega0_mem)

/-- Internal forced-properness predicate in a ground class `M` for an ordinal-carrier canonical
`P`-name forcing poset `(Q, leDot, ∅)`. -/
def IsForcedProper (M : ZFClass.{u}) (pSet leSet Q leDot : ZFSet.{u}) : Prop :=
  Q.IsOrdinal ∧
  IsNamePoset pSet leSet Q leDot ∧
  PfaForces (setClass (nameSlice M pSet (properSliceOrd Q))) pSet leSet ∅ fProperCore
    ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default

theorem isForcedProper_iff {M : ZFClass.{u}} {pSet leSet Q leDot : ZFSet.{u}} :
    IsForcedProper M pSet leSet Q leDot ↔
      Q.IsOrdinal ∧
      IsNamePoset pSet leSet Q leDot ∧
      PfaForces (setClass (nameSlice M pSet (properSliceOrd Q))) pSet leSet ∅ fProperCore
        ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default := Iff.rfl

@[simp]
theorem not_isForcedProper_empty {M : ZFClass.{u}} {pSet leSet leDot : ZFSet.{u}} :
    ¬ IsForcedProper M pSet leSet ∅ leDot :=
  fun h ↦ ZFSet.notMem_empty _ h.2.1.1

/-- Transitive-class uniform formulation of `IsForcedProper`. -/
def IsClassForcedProper (C : ZFClass.{u}) (pSet leSet Q leDot : ZFSet.{u}) : Prop :=
  Q.IsOrdinal ∧
  IsClassNamePoset C pSet leSet Q leDot ∧
  ∃ om ∈ C, om = Ordinal.omega0.toZFSet ∧
  ∃ s ∈ C, s = properSliceSet Q ∧
  ∃ K ∈ C, HasNameSlice C pSet s K ∧
  ∃ cQ ∈ C, HasCheckName C Q cQ ∧
  ∃ cOm ∈ C, HasCheckName C om cOm ∧
  ClassForces C K pSet leSet ∅ fProperCore ![cQ, leDot, cOm] default

theorem isClassForcedProper_iff {C : ZFClass.{u}} {pSet leSet Q leDot : ZFSet.{u}} :
    IsClassForcedProper C pSet leSet Q leDot ↔
      Q.IsOrdinal ∧
      IsClassNamePoset C pSet leSet Q leDot ∧
      ∃ om ∈ C, om = Ordinal.omega0.toZFSet ∧
      ∃ s ∈ C, s = properSliceSet Q ∧
      ∃ K ∈ C, HasNameSlice C pSet s K ∧
      ∃ cQ ∈ C, HasCheckName C Q cQ ∧
      ∃ cOm ∈ C, HasCheckName C om cOm ∧
      ClassForces C K pSet leSet ∅ fProperCore ![cQ, leDot, cOm] default := Iff.rfl

@[simp]
theorem not_isClassForcedProper_empty {C : ZFClass.{u}} {pSet leSet leDot : ZFSet.{u}} :
    ¬ IsClassForcedProper C pSet leSet ∅ leDot :=
  fun h ↦ not_isClassNamePoset_empty h.2.1

/-- `IsClassForcedProper` is uniformly first-order definable across all transitive classes. -/
theorem uDef_isClassForcedProper :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsClassForcedProper C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) := by
  have hProperSet : UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ (xs 0).val.IsOrdinal ∧ (xs 1).val = Ordinal.omega0.toZFSet ∧
        (xs 2).val = properSliceSet (xs 0).val) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun hQ ↦ and_congr_right fun hom ↦ ?_
      rw [properSliceSet_eq_succIter hQ, ← hom]
      constructor
      · intro hs
        have hmem : ∀ n : ℕ, ∀ x, x ∈ succIter (n + 1) x := by
          intro n
          induction n with
          | zero => intro x; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
          | succ n ih => intro x; exact ZFSet.mem_insert_iff.mpr (.inr (ih x))
        have huMem : (xs 0).val ∪ (xs 1).val ∈ (xs 2).val := hs ▸ hmem 9 _
        exact ⟨⟨(xs 0).val ∪ (xs 1).val, htr.mem_of_mem (xs 2).property huMem⟩, rfl, hs⟩
      · rintro ⟨u, hu, hs⟩
        exact hs.trans (by rw [hu])) <|
      (uDef_isOrd.relabel ![0]).and <| (uDef_isOmega.relabel ![1]).and <|
        UniformDef.ex ((uDef_isUnion.relabel ![1, 2, 0]).and ((uDef_succIter 10).relabel ![0, 3]))
  have hCF : UniformDef IsTransitiveClass.{u} 7
      (fun C xs ↦ ClassForces C (xs 0).val (xs 1).val (xs 2).val (xs 3).val fProperCore
        ![(xs 4).val, (xs 5).val, (xs 6).val] default) := by
    refine UniformDef.congr (fun _ _ xs ↦ ?_) (uDef_classForces fProperCore)
    have hv : (fun i : Fin 3 ↦ (xs ⟨4 + i.val, by omega⟩).val) =
        ![(xs 4).val, (xs 5).val, (xs 6).val] := by
      ext i; fin_cases i <;> rfl
    have hxs : (fun j : Fin 0 ↦ (xs ⟨4 + 3 + j.val, by omega⟩).val) = default :=
        Subsingleton.elim _ _
    rw [hv, hxs]; rfl
  exact UniformDef.congr (fun C htr xs ↦ by
    simp only [isClassForcedProper_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨hQ, hNP, om, homC, hom, s, hsC, hs, K, hKC, hK, cQ, hcQC, hcQ, cOm, hcOmC, hcOm, hcf⟩
      exact ⟨hQ, hNP, ⟨om, homC⟩, ⟨s, hsC⟩, ⟨hQ, hom, hs⟩, ⟨K, hKC⟩, hK,
        ⟨cQ, hcQC⟩, hcQ, ⟨cOm, hcOmC⟩, hcOm,
        ⟨∅, htr.mem_of_mem (xs 2).property hNP.1⟩, rfl, hcf⟩
    · rintro ⟨hQ, hNP, om, s, ⟨_, hom, hs⟩, K, hK, cQ, hcQ, cOm, hcOm, e, he, hcf⟩
      exact ⟨hQ, hNP, om.val, om.property, hom, s.val, s.property, hs, K.val, K.property, hK,
        cQ.val, cQ.property, hcQ, cOm.val, cOm.property, hcOm, he ▸ hcf⟩) <|
    (uDef_isOrd.relabel ![2]).and <| uDef_isClassNamePoset.and <|
    UniformDef.ex <| UniformDef.ex <|
      (hProperSet.relabel ![4, 1, 0]).and <|
    UniformDef.ex <| (uDef_hasNameSlice.relabel ![3, 1, 0]).and <|
    UniformDef.ex <| (uDef_hasCheckName.relabel ![6, 0]).and <|
    UniformDef.ex <| (uDef_hasCheckName.relabel ![4, 0]).and <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and
      (hCF.relabel ![3, 6, 7, 0, 2, 9, 1])

private lemma isClassForcedProper_iff_of_exact {C M : ZFClass.{u}}
    {pSet leSet Q leDot : ZFSet.{u}}
    (hNP : IsClassNamePoset C pSet leSet Q leDot ↔ IsNamePoset pSet leSet Q leDot)
    (hωC : Ordinal.omega0.toZFSet ∈ C)
    (hsC : Q.IsOrdinal → properSliceSet Q ∈ C)
    (hKC : Q.IsOrdinal → nameSlice M pSet (properSliceOrd Q) ∈ C)
    (hNS : Q.IsOrdinal → ∀ K, HasNameSlice C pSet (properSliceSet Q) K ↔
      K = nameSlice M pSet (properSliceOrd Q))
    (hcQC : Q.IsOrdinal → ZFSet.checkName ∅ Q ∈ C)
    (hcQ : Q.IsOrdinal → ∀ c, HasCheckName C Q c ↔ c = ZFSet.checkName ∅ Q)
    (hcOmC : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ C)
    (hcOm : ∀ c, HasCheckName C Ordinal.omega0.toZFSet c ↔
      c = ZFSet.checkName ∅ Ordinal.omega0.toZFSet)
    (hCF : Q.IsOrdinal →
      (ClassForces C (nameSlice M pSet (properSliceOrd Q)) pSet leSet ∅ fProperCore
          ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default ↔
       PfaForces (setClass (nameSlice M pSet (properSliceOrd Q))) pSet leSet ∅ fProperCore
          ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default)) :
    IsClassForcedProper C pSet leSet Q leDot ↔ IsForcedProper M pSet leSet Q leDot := by
  rw [isClassForcedProper_iff, isForcedProper_iff, hNP]
  refine and_congr_right fun hQ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨om, _, rfl, s, _, rfl, K, _, hK, cQ, _, hcq, cOm, _, hcom, hcf⟩
    rw [(hNS hQ K).mp hK, (hcQ hQ cQ).mp hcq, (hcOm cOm).mp hcom] at hcf
    exact (hCF hQ).mp hcf
  · intro hfor
    exact ⟨Ordinal.omega0.toZFSet, hωC, rfl, properSliceSet Q, hsC hQ, rfl,
      nameSlice M pSet (properSliceOrd Q), hKC hQ, (hNS hQ _).mpr rfl,
      ZFSet.checkName ∅ Q, hcQC hQ, (hcQ hQ _).mpr rfl,
      ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcOmC, (hcOm _).mpr rfl,
      (hCF hQ).mpr hfor⟩

/-- On any transitive `ZF`-model `M`, `IsClassForcedProper M` agrees with `IsForcedProper M`. -/
theorem isClassForcedProper_iff_isForcedProper {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M) :
    IsClassForcedProper M pSet leSet Q leDot ↔ IsForcedProper M pSet leSet Q leDot := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hM.pfa_check_mem hrud.empty_mem hQM
  have hcOmM : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ M :=
    hM.pfa_check_mem hrud.empty_mem hM.pfa_omega0_mem
  refine isClassForcedProper_iff_of_exact
    (isClassNamePoset_iff_isNamePoset hM hpM hleM hQM hleDotM)
    hM.pfa_omega0_mem
    (fun hQ ↦ properSliceSet_mem_of_isOrdinal hM hQ hQM)
    (fun hQ ↦ hM.nameSlice_mem hpM (properSliceSet_mem_of_isOrdinal hM hQ hQM))
    (fun hQ _ ↦ hasNameSlice_iff_eq hM hpM (properSliceSet_mem_of_isOrdinal hM hQ hQM))
    (fun _ ↦ hcQM) (fun _ _ ↦ hasCheckName_iff_eq hM hQM)
    hcOmM (fun _ ↦ hasCheckName_iff_eq hM hM.pfa_omega0_mem)
    (fun hQ ↦ classForces_iff_forces fProperCore (S := {z | z ∈ M})
      (fun τ hτ ↦ htr.mem_of_mem
        (hM.nameSlice_mem hpM (properSliceSet_mem_of_isOrdinal hM hQ hQM)) hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesEq_iff_forcesEq hM hpM hleM hσ hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesMem_iff_forcesMem hM hpM hleM hσ hτ)
      (fun i ↦ by fin_cases i <;> assumption) (fun j ↦ Fin.elim0 j))

/-- On `setClass (rankSlice M θ)` (`ω < θ` an `M`-cardinal), `IsClassForcedProper` equals
`IsForcedProper M` whenever `nameSlice M pSet (properSliceOrd Q) ∈ rankSlice M θ`. -/
theorem isClassForcedProper_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hQθ : Q ∈ rankSlice M θ) (hleDotθ : leDot ∈ rankSlice M θ)
    (hKθ : nameSlice M pSet (properSliceOrd Q) ∈ rankSlice M θ) :
    IsClassForcedProper (setClass (rankSlice M θ)) pSet leSet Q leDot ↔
      IsForcedProper M pSet leSet Q leDot := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hωθR : Ordinal.omega0.toZFSet ∈ rankSlice M θ :=
    ord_mem_rankSlice hzf.pfa_omega0_mem hωθ
  have hsθ : Q.IsOrdinal → properSliceSet Q ∈ rankSlice M θ := fun hQ ↦ by
    have hQrk : Q.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hQθ).1
    have h10ω : (10 : Ordinal.{u}) < Ordinal.omega0 := by
      exact_mod_cast Ordinal.natCast_lt_omega0 10
    have hordlt : properSliceOrd Q < θ :=
      hM.add_lt_of_isInnerModelCardinal hωθ.le hθ (max_lt hQrk hωθ) (h10ω.trans hωθ)
    exact ord_mem_rankSlice
      (properSliceSet_mem_of_isOrdinal hzf hQ (mem_rankSlice_iff.mp hQθ).2) hordlt
  have hcQθ : ZFSet.checkName ∅ Q ∈ rankSlice M θ := checkName_mem_rankSlice hM hωθ hθ hQθ
  have hcOmθ : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ rankSlice M θ :=
    checkName_mem_rankSlice hM hωθ hθ hωθR
  refine isClassForcedProper_iff_of_exact
    (isClassNamePoset_rankSlice_iff hM hωθ hθ hpθ hleθ hQθ hleDotθ)
    hωθR hsθ (fun _ ↦ hKθ)
    (fun hQ _ ↦ hasNameSlice_rankSlice_iff hM hωθ hθ hpθ (hsθ hQ) hKθ)
    (fun _ ↦ hcQθ) (fun _ _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ hQθ)
    hcOmθ (fun _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ hωθR)
    (fun _ ↦ classForces_iff_forces fProperCore (S := {z | z ∈ rankSlice M θ})
      (fun τ hτ ↦ hVtr _ hKθ hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesEq_rankSlice_iff hM hωθ hθ hpθ hleθ hσ hτ)
      (fun _ _ _ hσ hτ ↦ hasForcesMem_rankSlice_iff hM hωθ hθ hpθ hleθ hσ hτ)
      (fun i ↦ by fin_cases i <;> assumption) (fun j ↦ Fin.elim0 j))

end ForcedProper

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section ForcedProper

/-- Downward transfer of `IsForcedProper M` into `uc.N` when the forcing poset and its name-slice
witness `F` already belong to `uc.N ⊆ M`. -/
theorem UltCollapse.isClassForcedProper_N_of_sub {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    (hNsub : ∀ z ∈ uc.N, z ∈ M)
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpN : pSet ∈ uc.N) (hleN : leSet ∈ uc.N) (hQN : Q ∈ uc.N) (hleDotN : leDot ∈ uc.N)
    (hωN : Ordinal.omega0.toZFSet ∈ uc.N)
    (hsN : properSliceSet Q ∈ uc.N)
    (hs1N : (properSliceOrd Q + 1).toZFSet ∈ uc.N)
    (hKN : nameSlice M pSet (properSliceOrd Q) ∈ uc.N)
    (hFN : ∀ F ∈ M, ZFSet.IsZFPartialFunc F → ZFSet.pfaDm F = (properSliceOrd Q + 1).toZFSet →
      (∀ β < properSliceOrd Q + 1, ZFSet.zfApp F β.toZFSet = nameSlice M pSet β) → F ∈ uc.N)
    (hFP : IsForcedProper M pSet leSet Q leDot) :
    IsClassForcedProper (setClass uc.N) pSet leSet Q leDot := by
  let hzf := hM.isZFModel
  obtain ⟨hQ, hNP, hfor⟩ := hFP
  have hNP_N : IsClassNamePoset (setClass uc.N) pSet leSet Q leDot :=
    (uc.isClassNamePoset_N_iff hM hU hωθ hθ hpN hleN hQN hleDotN).mpr hNP
  obtain ⟨F, hFM, hFpf, hFdom, hxy, hFapp, hstep⟩ :=
    hzf.exists_nameSlice_witness (hNsub _ hpN) (hNsub _ hsN)
  have hNS_N : HasNameSlice (setClass uc.N) pSet (properSliceSet Q)
      (nameSlice M pSet (properSliceOrd Q)) :=
    HasNameSlice.of_sub hNsub hpN hsN hKN (ZFSet.isOrdinal_toZFSet _)
      hs1N (Ordinal.toZFSet_add_one _) (hFN F hFM hFpf hFdom hFapp) hFpf hFdom hxy hstep
  have hcQN := uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hQN
  have hcOmN := uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hωN
  have hcf := (classForces_iff_forces fProperCore (S := {z | z ∈ uc.N})
      (fun τ hτ ↦ uc.hNtr _ hKN hτ)
      (fun _ _ _ hσ hτ ↦ uc.hasForcesEq_N_iff hM hU hωθ hθ hpN hleN hσ hτ)
      (fun _ _ _ hσ hτ ↦ uc.hasForcesMem_N_iff hM hU hωθ hθ hpN hleN hσ hτ)
      (fun i ↦ by
        fin_cases i
        · exact hcQN.1
        · exact hleDotN
        · exact hcOmN.1)
      (fun j ↦ Fin.elim0 j)).mpr hfor
  exact ⟨hQ, hNP_N, Ordinal.omega0.toZFSet, hωN, rfl, properSliceSet Q, hsN, rfl,
    nameSlice M pSet (properSliceOrd Q), hKN, hNS_N,
    ZFSet.checkName ∅ Q, hcQN.1, (hcQN.2 _).mpr rfl,
    ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcOmN.1, (hcOmN.2 _).mpr rfl, hcf⟩

/-- Preservation of `IsForcedProper` by `uc.jApp` into `IsClassForcedProper (setClass uc.N)`. -/
theorem UltCollapse.isClassForcedProper_jApp_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet Q leDot : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hQθ : Q ∈ rankSlice M θ) (hleDotθ : leDot ∈ rankSlice M θ)
    (hKθ : nameSlice M pSet (properSliceOrd Q) ∈ rankSlice M θ) :
    IsForcedProper M pSet leSet Q leDot ↔
      IsClassForcedProper (setClass uc.N) (uc.jApp pSet) (uc.jApp leSet)
        (uc.jApp Q) (uc.jApp leDot) := by
  rw [← isClassForcedProper_rankSlice_iff hM hωθ hθ hpθ hleθ hQθ hleDotθ hKθ]
  exact uc.elementary_rankSlice hM hU hωθ hθ uDef_isClassForcedProper
    ![⟨pSet, hpθ⟩, ⟨leSet, hleθ⟩, ⟨Q, hQθ⟩, ⟨leDot, hleDotθ⟩]

end ForcedProper

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

section ForcedProper

private lemma properSliceOrd_bounds {N : ZFClass.{u}} (hN : N.IsZFCModel)
    {Q leQ : ZFSet.{u}} (hQP : ZFSet.IsZFForcingPoset Q leQ ∅) (hQM : Q ∈ N) (hleM : leQ ∈ N) :
    leQ ∈ rankSlice N (properSliceOrd Q) ∧
    (∅ : ZFSet.{u}) ∈ rankSlice N (properSliceOrd Q) ∧
    Ordinal.omega0.toZFSet ∈ rankSlice N (properSliceOrd Q) ∧
    Q ∈ rankSlice N (properSliceOrd Q) ∧
    (properBase N Q).rank + 4 ≤ properSliceOrd Q ∧
    Ordinal.omega0 + 4 ≤ properSliceOrd Q := by
  let α := max Q.rank Ordinal.omega0
  have hle_le : leQ.rank ≤ Q.rank + 2 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hQP.2.1 hw)
    have haR : a ∈ rankSlice N Q.rank := mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem ha),
        hN.isZFModel.isTransitiveClass.mem_of_mem hQM ha⟩
    have hbR : b ∈ rankSlice N Q.rank := mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hb),
        hN.isZFModel.isTransitiveClass.mem_of_mem hQM hb⟩
    exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hN.isZFModel haR hbR)).1
  have hBaseRk : (properBase N Q).rank ≤ Q.rank + 1 := ZFSet.subset_vonNeumann.mp fun z hz ↦ by
    rw [ZFSet.mem_vonNeumann]
    rcases mem_properBase_iff.mp hz with hzQ | ⟨hzsub, _⟩
    · exact (ZFSet.rank_lt_of_mem hzQ).trans (Order.lt_succ Q.rank)
    · have hzr : z.rank ≤ Q.rank := ZFSet.subset_vonNeumann.mp fun u hu ↦
        ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hzsub hu))
      exact Order.lt_succ_of_le hzr
  have hlt10 : ∀ n : ℕ, n < 10 → α + (n : Ordinal.{u}) < α + 10 := fun n hn ↦
    add_lt_add_right (by exact_mod_cast hn) α
  have h0lt10 : α < α + 10 := by
    have h := hlt10 0 (by decide)
    simpa only [Nat.cast_zero, add_zero] using h
  have hQlt : Q.rank < α + 10 := (le_max_left _ _).trans_lt h0lt10
  have hωlt : Ordinal.omega0 < α + 10 := (le_max_right _ _).trans_lt h0lt10
  have hleLt : leQ.rank < α + 10 :=
    (hle_le.trans (add_le_add_left (le_max_left _ _) 2)).trans_lt (hlt10 2 (by decide))
  have h0lt : (0 : Ordinal.{u}) < α + 10 := (Ordinal.omega0_pos).trans hωlt
  have hBase4 : (properBase N Q).rank + 4 ≤ α + 10 := by
    calc (properBase N Q).rank + 4 ≤ (Q.rank + 1) + 4 := add_le_add_left hBaseRk 4
      _ = Q.rank + 5 := by rw [add_assoc]; congr 1; exact_mod_cast (by decide : 1 + 4 = 5)
      _ ≤ α + 5 := add_le_add_left (le_max_left _ _) 5
      _ ≤ α + 10 := add_le_add_right (by exact_mod_cast (by decide : 5 ≤ 10)) α
  have hω4 : Ordinal.omega0 + 4 ≤ α + 10 :=
    (add_le_add_left (le_max_right _ _) 4).trans
      (add_le_add_right (by exact_mod_cast (by decide : 4 ≤ 10)) α)
  exact ⟨mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hleLt, hleM⟩,
    empty_mem_rankSlice hN.isZFModel h0lt,
    ord_mem_rankSlice hN.isZFModel.pfa_omega0_mem hωlt,
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hQlt, hQM⟩,
    hBase4, hω4⟩

/-- **Soundness of `IsForcedProper`**: if `IsForcedProper M pSet leSet Q leDot`, then in EVERY
`M`-generic extension `M[G]`, `(Q, nameVal G leDot, ∅)` is `M[G]`-proper. -/
theorem IsForcedProper.isModelProper_nameVal {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M)
    (hFP : IsForcedProper M pSet leSet Q leDot)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G) :
    (M.genericExtension G).IsModelProper Q (ZFSet.nameVal G leDot) ∅ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let MG := M.genericExtension G
  have hMG : MG.IsZFCModel := genericExtension_isZFCModel hM hP hpM hleM hG
  have hMGtr : MG.IsTransitiveClass := hMG.isZFModel.isTransitiveClass
  obtain ⟨hQ, hNP, hfor⟩ := hFP
  have hQP : ZFSet.IsZFForcingPoset Q (ZFSet.nameVal G leDot) ∅ :=
    hNP.isZFForcingPoset_nameVal hzf hP hpM hleM hQM hleDotM hG
  have hQM_G : Q ∈ MG := pfa_subset_genExt hzf hrud.empty_mem hG hQM
  have hleG : ZFSet.nameVal G leDot ∈ MG := ⟨leDot, hleDotM, rfl⟩
  have hpsM : (properSliceOrd Q).toZFSet ∈ M := properSliceSet_mem_of_isOrdinal hzf hQ hQM
  have hKM : nameSlice M pSet (properSliceOrd Q) ∈ M := hzf.nameSlice_mem hpM hpsM
  have hKnameM : (nameSlice M pSet (properSliceOrd Q)).prod {∅} ∈ M :=
    hrud.prod_mem hKM (hrud.singleton_mem hrud.empty_mem)
  have hforRel := (forces_setClass_iff_relativize htr hP hKM fProperCore).mp hfor
  let v : Fin 4 → M :=
    ![⟨(nameSlice M pSet (properSliceOrd Q)).prod {∅}, hKnameM⟩,
      ⟨ZFSet.checkName ∅ Q, hzf.pfa_check_mem hrud.empty_mem hQM⟩,
      ⟨leDot, hleDotM⟩,
      ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet,
        hzf.pfa_check_mem hrud.empty_mem hzf.pfa_omega0_mem⟩]
  have hvEq : (fun a : Fin 4 ↦ (v a).val) =
      Matrix.vecCons ((nameSlice M pSet (properSliceOrd Q)).prod {∅})
        ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] := by
    ext i; fin_cases i <;> rfl
  have hReal := (forces_formula_truth_iff hzf hP hpM hleM hG v (relativizeBounded fProperCore)).mpr
    ⟨∅, hG.2.1, hvEq ▸ hforRel⟩
  have hKval : ZFSet.nameVal G ((nameSlice M pSet (properSliceOrd Q)).prod {∅}) =
      rankSlice MG (properSliceOrd Q) :=
    nameVal_nameSlice_prod_singleton hzf hP hpM hleM hG hpsM
  obtain ⟨hleR, heR, hωR, hQR, hBase4, hω4⟩ := properSliceOrd_bounds hMG hQP hQM_G hleG
  let KMG : MG := ⟨rankSlice MG (properSliceOrd Q), hKval ▸ ⟨_, hKnameM, rfl⟩⟩
  let xs : Fin 3 → MG :=
    ![⟨Q, hQM_G⟩, ⟨ZFSet.nameVal G leDot, hleG⟩,
      ⟨Ordinal.omega0.toZFSet, hMG.isZFModel.pfa_omega0_mem⟩]
  have hvVal : (fun a : Fin 4 ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val,
      (v a).property, rfl⟩⟩ : MG)) =
      Matrix.vecCons KMG xs := by
    funext i; fin_cases i
    · exact Subtype.ext (by simpa [v, KMG] using hKval)
    · exact Subtype.ext (by simpa [v, xs] using ZFSet.nameVal_checkName hG.2.1 Q)
    · rfl
    · exact Subtype.ext
        (by simpa [v, xs] using ZFSet.nameVal_checkName hG.2.1 Ordinal.omega0.toZFSet)
  rw [hvVal] at hReal
  have hxsK : ∀ i : Fin 3, (xs i).val ∈ KMG.val := fun i ↦ by fin_cases i <;> assumption
  have hCore := (relativizeBounded_realize hMGtr KMG fProperCore xs default hxsK
    (fun j ↦ Fin.elim0 j)).mp hReal
  have hVtr := rankSlice_isTransitive hMGtr (properSliceOrd Q)
  have hxsEq : (fun i : Fin 3 ↦ (⟨(xs i).val, hxsK i⟩ : setClass (rankSlice MG
      (properSliceOrd Q)))) =
      ![⟨Q, hQR⟩, ⟨ZFSet.nameVal G leDot, hleR⟩, ⟨Ordinal.omega0.toZFSet, hωR⟩] := by
    ext i; fin_cases i <;> rfl
  rw [hxsEq] at hCore
  exact (hMG.isClassProper_rankSlice_iff hQM_G hleR heR hBase4 hω4).mp
    ((realize_fProperCore_iff_isClassProper hVtr hQP hQR hleR hωR).mp hCore)

/-- **Completeness of `fProperCore` from a generic filter `G`**: if `(Q, nameVal G leRaw, ∅)` is
`M[G]`-proper (with `Q` an ordinal in `M`), then some condition `p₀ ∈ G` forces `fProperCore` over
`nameSlice M pSet (properSliceOrd Q)`. -/
theorem exists_forces_fProperCore_of_isModelProper {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leRaw : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal) (hleRawM : leRaw ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet ∅ G)
    (hProp : (M.genericExtension G).IsModelProper Q (ZFSet.nameVal G leRaw) ∅) :
    ∃ p₀ ∈ G, PfaForces (setClass (nameSlice M pSet (properSliceOrd Q))) pSet leSet p₀ fProperCore
      ![ZFSet.checkName ∅ Q, leRaw, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let MG := M.genericExtension G
  have hMG : MG.IsZFCModel := genericExtension_isZFCModel hM hP hpM hleM hG
  have hMGtr : MG.IsTransitiveClass := hMG.isZFModel.isTransitiveClass
  have hQP : ZFSet.IsZFForcingPoset Q (ZFSet.nameVal G leRaw) ∅ := hProp.1
  have hQM_G : Q ∈ MG := pfa_subset_genExt hzf hrud.empty_mem hG hQM
  have hleG : ZFSet.nameVal G leRaw ∈ MG := ⟨leRaw, hleRawM, rfl⟩
  have hpsM : (properSliceOrd Q).toZFSet ∈ M := properSliceSet_mem_of_isOrdinal hzf hQ hQM
  have hKM : nameSlice M pSet (properSliceOrd Q) ∈ M := hzf.nameSlice_mem hpM hpsM
  have hKnameM : (nameSlice M pSet (properSliceOrd Q)).prod {∅} ∈ M :=
    hrud.prod_mem hKM (hrud.singleton_mem hrud.empty_mem)
  have hKval : ZFSet.nameVal G ((nameSlice M pSet (properSliceOrd Q)).prod {∅}) =
      rankSlice MG (properSliceOrd Q) :=
    nameVal_nameSlice_prod_singleton hzf hP hpM hleM hG hpsM
  obtain ⟨hleR, heR, hωR, hQR, hBase4, hω4⟩ := properSliceOrd_bounds hMG hQP hQM_G hleG
  have hVtr := rankSlice_isTransitive hMGtr (properSliceOrd Q)
  have hCore := (realize_fProperCore_iff_isClassProper hVtr hQP hQR hleR hωR).mpr
    ((hMG.isClassProper_rankSlice_iff hQM_G hleR heR hBase4 hω4).mpr hProp)
  let KMG : MG := ⟨rankSlice MG (properSliceOrd Q), hKval ▸ ⟨_, hKnameM, rfl⟩⟩
  let xs : Fin 3 → MG :=
    ![⟨Q, hQM_G⟩, ⟨ZFSet.nameVal G leRaw, hleG⟩,
      ⟨Ordinal.omega0.toZFSet, hMG.isZFModel.pfa_omega0_mem⟩]
  have hxsK : ∀ i : Fin 3, (xs i).val ∈ KMG.val := fun i ↦ by fin_cases i <;> assumption
  have hxsEq : (fun i : Fin 3 ↦ (⟨(xs i).val, hxsK i⟩ : setClass (rankSlice MG
      (properSliceOrd Q)))) =
      ![⟨Q, hQR⟩, ⟨ZFSet.nameVal G leRaw, hleR⟩, ⟨Ordinal.omega0.toZFSet, hωR⟩] := by
    ext i; fin_cases i <;> rfl
  have hReal : (relativizeBounded fProperCore).Realize (Matrix.vecCons KMG xs) default :=
    (relativizeBounded_realize hMGtr KMG fProperCore xs default hxsK
      (fun j ↦ Fin.elim0 j)).mpr (hxsEq ▸ hCore)
  let v : Fin 4 → M :=
    ![⟨(nameSlice M pSet (properSliceOrd Q)).prod {∅}, hKnameM⟩,
      ⟨ZFSet.checkName ∅ Q, hzf.pfa_check_mem hrud.empty_mem hQM⟩,
      ⟨leRaw, hleRawM⟩,
      ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet,
        hzf.pfa_check_mem hrud.empty_mem hzf.pfa_omega0_mem⟩]
  have hvVal : (fun a : Fin 4 ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val,
      (v a).property, rfl⟩⟩ : MG)) =
      Matrix.vecCons KMG xs := by
    funext i; fin_cases i
    · exact Subtype.ext (by simpa [v, KMG] using hKval)
    · exact Subtype.ext (by simpa [v, xs] using ZFSet.nameVal_checkName hG.2.1 Q)
    · rfl
    · exact Subtype.ext
        (by simpa [v, xs] using ZFSet.nameVal_checkName hG.2.1 Ordinal.omega0.toZFSet)
  rw [← hvVal] at hReal
  obtain ⟨p₀, hp₀G, hforRel⟩ :=
    (forces_formula_truth_iff hzf hP hpM hleM hG v (relativizeBounded fProperCore)).mp hReal
  have hvEq : (fun a : Fin 4 ↦ (v a).val) =
      Matrix.vecCons ((nameSlice M pSet (properSliceOrd Q)).prod {∅})
        ![ZFSet.checkName ∅ Q, leRaw, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] := by
    ext i; fin_cases i <;> rfl
  rw [hvEq] at hforRel
  exact ⟨p₀, hp₀G, (forces_setClass_iff_relativize htr hP hKM fProperCore).mpr hforRel⟩

/-- Below `p₀`, `mixNameLe pSet leSet Q p₀ leRaw` is forced equal to `leRaw` whenever `p₀` forces
`leRaw ⊆ (Q × Q)̌`. -/
theorem forcesEq_mixNameLe_below {pSet leSet Q p₀ leRaw : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hp₀ : p₀ ∈ pSet)
    (hsub : ForcesSub pSet leSet p₀ leRaw (ZFSet.checkName ∅ (Q.prod Q))) :
    ForcesEq pSet leSet p₀ (mixNameLe pSet leSet Q p₀ leRaw) leRaw := by
  refine ⟨forcesSub_iff.mpr ⟨hp₀, fun π s hπs hs q hq hqp₀ hqs ↦ ?_⟩,
    forcesSub_iff.mpr ⟨hp₀, fun π s hπs hs q hq hqp₀ hqs ↦ ?_⟩⟩
  · obtain ⟨a, ha, b, hb, s', _, hEq, hcond⟩ := mem_mixNameLe_iff.mp hπs
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rcases hcond with ⟨_, hraw⟩ | hinc
    · have hfm := ForcesMem.mono hP hq hqs hraw
      obtain ⟨r, hr, hrq, π', s'', hπ's'', hs'', hrs'', hEq'⟩ := hfm.2 q hq (hP.2.2.1 q hq)
      exact ⟨r, hr, hrq, π', s'', hπ's'', hs'', hrs'', hEq'.1, hEq'.2⟩
    · exact (hinc ⟨hs, hp₀, q, hq, hqs, hqp₀⟩).elim
  · have hmemRaw : ForcesMem pSet leSet q π leRaw := forcesMem_of_pair_mem hP hq hs hqs hπs
    have hmemProd : ForcesMem pSet leSet q π (ZFSet.checkName ∅ (Q.prod Q)) :=
      ForcesMem.congr_right hP (ForcesSub.mono hP hq hqp₀ hsub) hmemRaw
    obtain ⟨r, hr, hrq, w, hw, hEq⟩ := forcesMem_checkName_left hmemProd q hq (hP.2.2.1 q hq)
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
    have hrp₀ : ZFSet.pair r p₀ ∈ leSet := hP.2.2.2.1 r hr q hq p₀ hp₀ hrq hqp₀
    have hrawR : ForcesMem pSet leSet r (ZFSet.checkName ∅ (ZFSet.pair a b)) leRaw :=
      ForcesMem.congr_left hP hEq (ForcesMem.mono hP hr hrq hmemRaw)
    exact ⟨r, hr, hrq, ZFSet.checkName ∅ (ZFSet.pair a b), r,
      mem_mixNameLe_iff.mpr ⟨a, ha, b, hb, r, hr, rfl, .inl ⟨hrp₀, hrawR⟩⟩,
      hr, hP.2.2.1 r hr, hEq.1, hEq.2⟩

/-- On any condition `r` incompatible with `p₀`, `mixNameLe pSet leSet Q p₀ leRaw` is forced equal
to `trivNameLe Q`. -/
theorem forcesEq_mixNameLe_incompat {pSet leSet Q p₀ leRaw r : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hp₀ : p₀ ∈ pSet) (hr : r ∈ pSet)
    (hinc : ¬ IsModelCompat pSet leSet r p₀) :
    ForcesEq pSet leSet r (mixNameLe pSet leSet Q p₀ leRaw) (trivNameLe Q) := by
  refine ⟨forcesSub_iff.mpr ⟨hr, fun π s hπs _ q hq hqr _ ↦ ?_⟩,
    forcesSub_iff.mpr ⟨hr, fun π s hπs _ q hq hqr _ ↦ ?_⟩⟩
  · obtain ⟨a, ha, b, hb, _, _, hEq, _⟩ := mem_mixNameLe_iff.mp hπs
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName ∅ (ZFSet.pair a b), ∅,
      mem_trivNameLe_iff.mpr ⟨a, ha, b, hb, rfl⟩, hP.1, hP.2.2.2.2 q hq,
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩
  · obtain ⟨a, ha, b, hb, hEq⟩ := mem_trivNameLe_iff.mp hπs
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hincQ : ¬ IsModelCompat pSet leSet q p₀ := fun ⟨_, _, u, hu, huq, hup₀⟩ ↦
      hinc ⟨hr, hp₀, u, hu, hP.2.2.2.1 u hu q hq r hr huq hqr, hup₀⟩
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName ∅ (ZFSet.pair a b), q,
      mem_mixNameLe_iff.mpr ⟨a, ha, b, hb, q, hq, rfl, .inr hincQ⟩, hq, hP.2.2.1 q hq,
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩

/-- Mixing lemma for `IsForcedProper`: given `p₀` forcing `leRaw` to be a proper poset on `Q`
(and assuming `trivNameLe Q` is `IsForcedProper`), `mixNameLe pSet leSet Q p₀ leRaw` is globally
`IsForcedProper`. -/
theorem isForcedProper_mixNameLe_of_triv {M : ZFClass.{u}} {pSet leSet Q p₀ leRaw : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hp₀ : p₀ ∈ pSet)
    (hTriv : IsForcedProper M pSet leSet Q (trivNameLe Q))
    (hNPmix : IsNamePoset pSet leSet Q (mixNameLe pSet leSet Q p₀ leRaw))
    (hsub : ForcesSub pSet leSet p₀ leRaw (ZFSet.checkName ∅ (Q.prod Q)))
    (hfor : PfaForces (setClass (nameSlice M pSet (properSliceOrd Q))) pSet leSet p₀ fProperCore
      ![ZFSet.checkName ∅ Q, leRaw, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default) :
    IsForcedProper M pSet leSet Q (mixNameLe pSet leSet Q p₀ leRaw) := by
  refine ⟨hTriv.1, hNPmix, forces_of_dense hP hP.1 fun q hq _ ↦ ?_⟩
  by_cases hcomp : IsModelCompat pSet leSet q p₀
  · obtain ⟨_, _, r, hr, hrq, hrp₀⟩ := hcomp
    have hEq := ForcesEq.mono hP hr hrp₀ (forcesEq_mixNameLe_below hP hp₀ hsub)
    refine ⟨r, hr, hrq, (hfor.mono hP hr hrp₀).congr_eq hP (fun i ↦ ?_) (fun j ↦ Fin.elim0 j)⟩
    fin_cases i
    · exact forcesEq_refl hP hr
    · exact hEq.symm
    · exact forcesEq_refl hP hr
  · have hEq := forcesEq_mixNameLe_incompat (Q := Q) (leRaw := leRaw) hP hp₀ hq hcomp
    refine ⟨q, hq, hP.2.2.1 q hq,
      (hTriv.2.2.mono hP hq (hP.2.2.2.2 q hq)).congr_eq hP (fun i ↦ ?_) (fun j ↦ Fin.elim0 j)⟩
    fin_cases i
    · exact forcesEq_refl hP hq
    · exact hEq.symm
    · exact forcesEq_refl hP hq

end ForcedProper

end ZFClass
