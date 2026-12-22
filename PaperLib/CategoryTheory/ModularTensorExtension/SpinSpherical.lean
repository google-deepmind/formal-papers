module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
public import PaperLib.CategoryTheory.ModularTensorExtension.SpinBraiding

/-!
# Rigid, Pivotal, and Spherical Structure on the Spin-Model Temperley--Lieb Category

Equips `CategoryTheory.SpinTL A` with self-dual rigidity (`nestedCup`/`nestedCap`), the pseudoreal
pivotal structure `φ_n = (-1)^n • 𝟙 n`, sphericality, the algebra map from `TauCeti.TemperleyLieb`
matching `spinRep` and `markovTrace`, and the Drinfeld isomorphism on the generating object `1`.

## Main declarations

* `CategoryTheory.SpinTL.instRigidCategory`, `CategoryTheory.SpinTL.instPivotalCategory`,
  `CategoryTheory.SpinTL.instSphericalCategory`: rigid, pivotal, and spherical instances.
* `CategoryTheory.SpinTL.rightTrace_val_eq_spinWeight`: concrete matrix-trace formula.
* `CategoryTheory.SpinTL.tlToSpinTL`, `CategoryTheory.SpinTL.rightTrace_tlToSpinTL_eq_markovTrace`.
* `CategoryTheory.SpinTL.drinfeldIso_one_inv`: `(drinfeldIso (of A 1)).inv = (-(A : ℂ) ^ 3) • 𝟙 _`.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory ExactPairing TauCeti TauCeti.TemperleyLieb
open scoped Matrix

namespace SpinTL

/-! ### Rigid, Pivotal, and Spherical Structure -/

/-- Nested cup matrix `0 ⟶ n + n` pairing strand `i` with strand `n + i.rev`. -/
def nestedCupMat (q : ℂˣ) (n : ℕ) : Matrix (Fin (n + n) → Bool) (Fin 0 → Bool) ℂ :=
  Matrix.of fun s _ ↦ ∏ i : Fin n, spinCup q (s (Fin.castAdd n i)) (s (Fin.natAdd n i.rev))

/-- Nested cap matrix `n + n ⟶ 0` pairing strand `i` with strand `n + i.rev`. -/
def nestedCapMat (q : ℂˣ) (n : ℕ) : Matrix (Fin 0 → Bool) (Fin (n + n) → Bool) ℂ :=
  Matrix.of fun _ t ↦ ∏ i : Fin n, spinCap q (t (Fin.castAdd n i)) (t (Fin.natAdd n i.rev))

lemma nestedCupMat_succ (q : ℂˣ) (n : ℕ) :
    nestedCupMat q (n + 1) =
      matCast (show n + 2 + n = n + 1 + (n + 1) by omega) *
        (cupAt q n n * nestedCupMat q n) := by
  rw [matCast_mul]
  ext s t
  simp only [Matrix.of_apply, Matrix.mul_apply, nestedCupMat]
  simp only [cupAt_def, matTensor_apply, Matrix.one_apply, cupMat_apply]
  let u0 : Fin (n + n) → Bool := Fin.addCases
    (fun i : Fin n ↦ s (Fin.castAdd (n + 1) i.castSucc))
    (fun j : Fin n ↦ s (Fin.natAdd (n + 1) j.succ))
  rw [Finset.sum_eq_single u0]
  · have h1 : (fun i : Fin n ↦ s (Fin.cast (show n + 2 + n = n + 1 + (n + 1) by omega)
          (Fin.castAdd n (Fin.castAdd 2 i)))) =
        (fun i : Fin n ↦ u0 (Fin.castAdd n (Fin.castAdd 0 i))) := by
      ext i
      have hi : Fin.castAdd n (Fin.castAdd 0 i) = Fin.castAdd n i := Fin.ext (by simp)
      rw [hi]; dsimp only [u0]; rw [Fin.addCases_left]; exact congrArg s (Fin.ext (by simp))
    have h2 : (fun j : Fin n ↦ s (Fin.cast (show n + 2 + n = n + 1 + (n + 1) by omega)
          (Fin.natAdd (n + 2) j))) = (fun j : Fin n ↦ u0 (Fin.natAdd (n + 0) j)) := by
      ext j
      have hj : Fin.natAdd (n + 0) j = Fin.natAdd n j := Fin.ext (by simp)
      rw [hj]; dsimp only [u0]; rw [Fin.addCases_right]
      exact congrArg s (Fin.ext (by simp; omega))
    simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · exact congrArg₂ (spinCup q)
        (congrArg s (Fin.ext (by simp [Fin.last])))
        (congrArg s (Fin.ext (by simp [Fin.rev, Fin.last])))
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [u0]; rw [Fin.addCases_left, Fin.addCases_right]
      exact congrArg₂ (spinCup q) rfl (congrArg s (Fin.ext (by simp [Fin.rev]; omega)))
  · intro u _ hu
    split_ifs with h1 h2
    · exfalso; apply hu; apply (spinSplitEquiv n n).injective
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · change u (Fin.castAdd n i) = u0 (Fin.castAdd n i)
        have hi : Fin.castAdd n i = Fin.castAdd n (Fin.castAdd 0 i) := Fin.ext (by simp)
        dsimp only [u0]; rw [Fin.addCases_left, hi, ← congr_fun h1 i]
        exact congrArg s (Fin.ext (by simp))
      · change u (Fin.natAdd n j) = u0 (Fin.natAdd n j)
        have hj : Fin.natAdd n j = Fin.natAdd (n + 0) j := Fin.ext (by simp)
        dsimp only [u0]; rw [Fin.addCases_right, hj, ← congr_fun h2 j]
        exact congrArg s (Fin.ext (by simp; omega))
    · ring
    · ring
    · ring
  · simp

lemma nestedCapMat_succ (q : ℂˣ) (n : ℕ) :
    nestedCapMat q (n + 1) =
      (nestedCapMat q n * capAt q n n) *
        matCast (show n + 1 + (n + 1) = n + 2 + n by omega) := by
  rw [mul_matCast]
  ext s t
  simp only [Matrix.of_apply, Matrix.mul_apply, nestedCapMat]
  simp only [capAt_def, matTensor_apply, Matrix.one_apply, capMat_apply]
  let u0 : Fin (n + n) → Bool := Fin.addCases
    (fun i : Fin n ↦ t (Fin.castAdd (n + 1) i.castSucc))
    (fun j : Fin n ↦ t (Fin.natAdd (n + 1) j.succ))
  rw [Finset.sum_eq_single u0]
  · have h1 : (fun i : Fin n ↦ u0 (Fin.castAdd n (Fin.castAdd 0 i))) =
        (fun i : Fin n ↦ t (Fin.cast (show n + 1 + (n + 1) = n + 2 + n by omega).symm
          (Fin.castAdd n (Fin.castAdd 2 i)))) := by
      ext i
      have hi : Fin.castAdd n (Fin.castAdd 0 i) = Fin.castAdd n i := Fin.ext (by simp)
      rw [hi]; dsimp only [u0]; rw [Fin.addCases_left]; exact congrArg t (Fin.ext (by simp))
    have h2 : (fun j : Fin n ↦ u0 (Fin.natAdd (n + 0) j)) =
        (fun j : Fin n ↦ t (Fin.cast (show n + 1 + (n + 1) = n + 2 + n by omega).symm
          (Fin.natAdd (n + 2) j))) := by
      ext j
      have hj : Fin.natAdd (n + 0) j = Fin.natAdd n j := Fin.ext (by simp)
      rw [hj]; dsimp only [u0]; rw [Fin.addCases_right]
      exact congrArg t (Fin.ext (by simp; omega))
    simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [u0]; rw [Fin.addCases_left, Fin.addCases_right]
      exact congrArg₂ (spinCap q) rfl (congrArg t (Fin.ext (by simp [Fin.rev]; omega)))
    · exact congrArg₂ (spinCap q)
        (congrArg t (Fin.ext (by simp [Fin.last])))
        (congrArg t (Fin.ext (by simp [Fin.rev, Fin.last])))
  · intro u _ hu
    split_ifs with h1 h2
    · exfalso; apply hu; apply (spinSplitEquiv n n).injective
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · change u (Fin.castAdd n i) = u0 (Fin.castAdd n i)
        have hi : Fin.castAdd n i = Fin.castAdd n (Fin.castAdd 0 i) := Fin.ext (by simp)
        dsimp only [u0]; rw [Fin.addCases_left, hi, congr_fun h1 i]
        exact congrArg t (Fin.ext (by simp))
      · change u (Fin.natAdd n j) = u0 (Fin.natAdd n j)
        have hj : Fin.natAdd n j = Fin.natAdd (n + 0) j := Fin.ext (by simp)
        dsimp only [u0]; rw [Fin.addCases_right, hj, congr_fun h2 j]
        exact congrArg t (Fin.ext (by simp; omega))
    · ring
    · ring
    · ring
  · simp

lemma nestedCupMat_mem (q : ℂˣ) : ∀ n, TLMem q (nestedCupMat q n)
  | 0 => by
    have h : nestedCupMat q 0 = (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) := by
      ext s t
      have hst : s = t := funext fun i ↦ Fin.elim0 i
      simp [nestedCupMat, Matrix.one_apply, hst]
    rw [h]; exact TLMem.id 0
  | n + 1 => by
    rw [nestedCupMat_succ]
    have hcast : ∀ {a b : ℕ} (h : a = b) {f : Matrix (Fin a → Bool) (Fin 0 → Bool) ℂ},
        TLMem q f → TLMem q (matCast h * f) := by
      intro a b h f hf; subst h; simpa using hf
    exact hcast _ (TLMem.comp (nestedCupMat_mem q n)
      (TLMem.tensor (TLMem.tensor (TLMem.id n) TLMem.cup) (TLMem.id n)))

lemma nestedCapMat_mem (q : ℂˣ) : ∀ n, TLMem q (nestedCapMat q n)
  | 0 => by
    have h : nestedCapMat q 0 = (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) := by
      ext s t
      have hst : s = t := funext fun i ↦ Fin.elim0 i
      simp [nestedCapMat, Matrix.one_apply, hst]
    rw [h]; exact TLMem.id 0
  | n + 1 => by
    rw [nestedCapMat_succ]
    have hcast : ∀ {a b : ℕ} (h : a = b) {f : Matrix (Fin 0 → Bool) (Fin b → Bool) ℂ},
        TLMem q f → TLMem q (f * matCast h) := by
      intro a b h f hf; subst h; simpa using hf
    exact hcast _ (TLMem.comp
      (TLMem.tensor (TLMem.tensor (TLMem.id n) TLMem.cap) (TLMem.id n)) (nestedCapMat_mem q n))

/-- Nested coevaluation `𝟙_ (SpinTL A) ⟶ X ⊗ X` for `X : SpinTL A`. -/
def nestedCup (A : ℂˣ) (X : SpinTL A) : 𝟙_ (SpinTL A) ⟶ X ⊗ X :=
  ⟨nestedCupMat (A ^ 2) X.len, nestedCupMat_mem (A ^ 2) X.len⟩

/-- Nested evaluation `X ⊗ X ⟶ 𝟙_ (SpinTL A)` for `X : SpinTL A`. -/
def nestedCap (A : ℂˣ) (X : SpinTL A) : X ⊗ X ⟶ 𝟙_ (SpinTL A) :=
  ⟨nestedCapMat (A ^ 2) X.len, nestedCapMat_mem (A ^ 2) X.len⟩

lemma sum_spinCap_mul_spinCup_left (q : ℂˣ) (x y : Bool) :
    ∑ b : Bool, spinCap q b y * spinCup q x b = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp

lemma sum_spinCap_mul_spinCup_right (q : ℂˣ) (x y : Bool) :
    ∑ b : Bool, spinCap q y b * spinCup q b x = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp

/-- Self-dual exact pairing on every object of `SpinTL A` via nested cups and caps. -/
@[instance_reducible]
def spinTLExactPairing (A : ℂˣ) (X : SpinTL A) : ExactPairing X X where
  coevaluation' := nestedCup A X
  evaluation' := nestedCap A X
  coevaluation_evaluation' := by
    ext : 1
    simp only [comp_val, whiskerRight_val, whiskerLeft_val]
    change matTensor (nestedCapMat (A ^ 2) X.len) (1 : Matrix (Fin X.len → Bool) _ ℂ) *
        (eqToHom (SpinTL.ext (Nat.add_assoc X.len X.len X.len).symm) :
          X ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ X).val *
        matTensor (1 : Matrix (Fin X.len → Bool) _ ℂ) (nestedCupMat (A ^ 2) X.len) =
      (eqToHom (SpinTL.ext (Nat.zero_add X.len).symm) : X ⟶ 𝟙_ (SpinTL A) ⊗ X).val *
        (eqToHom (SpinTL.ext (Nat.add_zero X.len)) : X ⊗ 𝟙_ (SpinTL A) ⟶ X).val
    rw [eqToHom_val, eqToHom_val, eqToHom_val, matCast_mul_matCast, mul_matCast]
    ext s t
    simp only [Matrix.mul_apply, Matrix.of_apply, matTensor_apply, Matrix.one_apply,
      nestedCapMat, nestedCupMat, matCast_apply]
    dsimp only [tensorObj_len, tensorUnit_len]
    rw [Fintype.sum_equiv (spinSplitEquiv X.len (X.len + X.len)) _ (fun p ↦
      ((∏ i : Fin X.len, spinCap (A ^ 2) (p.1 i) (p.2 (Fin.castAdd X.len i.rev))) *
        (if (fun j : Fin X.len ↦ s (Fin.natAdd 0 j)) =
            (fun j : Fin X.len ↦ p.2 (Fin.natAdd X.len j)) then (1 : ℂ) else 0)) *
      ((if p.1 = (fun i : Fin X.len ↦ t (Fin.castAdd 0 i)) then (1 : ℂ) else 0) *
        (∏ i : Fin X.len, spinCup (A ^ 2) (p.2 (Fin.castAdd X.len i))
          (p.2 (Fin.natAdd X.len i.rev)))))
      (fun u ↦ by
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
        · refine Finset.prod_congr rfl fun i _ ↦ congrArg₂ (spinCap (A ^ 2))
            (congrArg u (Fin.ext (by simp)))
            (congrArg u (Fin.ext (by simp [Fin.castAdd, Fin.natAdd])))
        · refine congrArg (fun b ↦
            if (fun j : Fin X.len ↦ s (Fin.natAdd 0 j)) = b then (1 : ℂ) else 0) ?_
          ext j; exact congrArg u (Fin.ext (by simp [Fin.natAdd]; omega))
        · refine congrArg (fun a ↦
            if a = (fun i : Fin X.len ↦ t (Fin.castAdd 0 i)) then (1 : ℂ) else 0) ?_
          ext i; exact congrArg u (Fin.ext (by simp))
        · refine Finset.prod_congr rfl fun i _ ↦ congrArg₂ (spinCup (A ^ 2))
            (congrArg u (Fin.ext (by simp [Fin.castAdd, Fin.natAdd])))
            (congrArg u (Fin.ext (by simp [Fin.natAdd]))))]
    rw [Fintype.sum_prod_type]
    set t0 : Fin X.len → Bool := fun i ↦ t (Fin.castAdd 0 i)
    set s0 : Fin X.len → Bool := fun j ↦ s (Fin.natAdd 0 j)
    rw [Finset.sum_eq_single t0]
    · simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_equiv (spinSplitEquiv X.len X.len) _ (fun p ↦
        ((∏ i : Fin X.len, spinCap (A ^ 2) (t0 i) (p.1 i.rev)) *
          (if s0 = p.2 then (1 : ℂ) else 0)) *
        (∏ i : Fin X.len, spinCup (A ^ 2) (p.1 i) (p.2 i.rev)))
        (fun _ ↦ by rfl)]
      rw [Fintype.sum_prod_type]
      have hsum2 : ∀ p1 : Fin X.len → Bool,
          (∑ p2 : Fin X.len → Bool,
            ((∏ i : Fin X.len, spinCap (A ^ 2) (t0 i) (p1 i.rev)) *
              (if s0 = p2 then (1 : ℂ) else 0)) *
            (∏ i : Fin X.len, spinCup (A ^ 2) (p1 i) (p2 i.rev))) =
          (∏ i : Fin X.len, spinCap (A ^ 2) (t0 i) (p1 i.rev)) *
            (∏ i : Fin X.len, spinCup (A ^ 2) (p1 i) (s0 i.rev)) := by
        intro p1
        rw [Finset.sum_eq_single s0]
        · simp
        · intro p2 _ hp2
          simp [Ne.symm hp2]
        · simp
      simp_rw [hsum2]
      have hrev : ∀ u : Fin X.len → Bool,
          (∏ i : Fin X.len, spinCap (A ^ 2) (t0 i) (u i.rev)) *
          (∏ i : Fin X.len, spinCup (A ^ 2) (u i) (s0 i.rev)) =
          ∏ i : Fin X.len,
            (spinCap (A ^ 2) (t0 i.rev) (u i) * spinCup (A ^ 2) (u i) (s0 i.rev)) := by
        intro u
        have h1 : (∏ i : Fin X.len, spinCap (A ^ 2) (t0 i) (u i.rev)) =
            ∏ i : Fin X.len, spinCap (A ^ 2) (t0 i.rev) (u i) :=
          (Equiv.prod_comp Fin.revPerm (fun i ↦ spinCap (A ^ 2) (t0 i) (u i.rev))).symm.trans
            (Finset.prod_congr rfl fun i _ ↦ by simp [Fin.revPerm])
        rw [h1, ← Finset.prod_mul_distrib]
      simp_rw [hrev]
      rw [← Fintype.prod_sum (fun (i : Fin X.len) (b : Bool) ↦
        spinCap (A ^ 2) (t0 i.rev) b * spinCup (A ^ 2) b (s0 i.rev))]
      simp_rw [sum_spinCap_mul_spinCup_right]
      have hst : (fun i : Fin X.len ↦ s (Fin.cast (show X.len + 0 = 0 + X.len by omega) i)) = t ↔
          ∀ i : Fin X.len, s0 i.rev = t0 i.rev := by
        constructor
        · intro h i
          have := congr_fun h (Fin.castAdd 0 i.rev)
          dsimp only [s0, t0]
          rw [← this]
          congr 1; exact Fin.ext (by simp)
        · intro h; ext i
          have := h i.rev
          simp only [Fin.rev_rev, s0, t0] at this
          have ht : Fin.castAdd 0 i = i := Fin.ext (by simp)
          rw [ht] at this
          rw [← this]
          congr 1; exact Fin.ext (by simp)
      by_cases h : ∀ i : Fin X.len, s0 i.rev = t0 i.rev
      · simp [h, hst.mpr h]
      · push Not at h
        obtain ⟨i₀, hi₀⟩ := h
        have hne : (fun i : Fin X.len ↦ s (Fin.cast (show X.len + 0 = 0 + X.len by omega) i)) ≠ t :=
          fun heq ↦ hi₀ (hst.mp heq i₀)
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).trans
          (ite_eq_right hne).symm
    · intro p1 _ hp1
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hp1]
    · simp
  evaluation_coevaluation' := by
    ext : 1
    simp only [comp_val, whiskerRight_val, whiskerLeft_val]
    change matTensor (1 : Matrix (Fin X.len → Bool) _ ℂ) (nestedCapMat (A ^ 2) X.len) *
        (eqToHom (SpinTL.ext (Nat.add_assoc X.len X.len X.len)) :
          (X ⊗ X) ⊗ X ⟶ X ⊗ (X ⊗ X)).val *
        matTensor (nestedCupMat (A ^ 2) X.len) (1 : Matrix (Fin X.len → Bool) _ ℂ) =
      (eqToHom (SpinTL.ext (Nat.add_zero X.len).symm) : X ⟶ X ⊗ 𝟙_ (SpinTL A)).val *
        (eqToHom (SpinTL.ext (Nat.zero_add X.len)) : 𝟙_ (SpinTL A) ⊗ X ⟶ X).val
    rw [eqToHom_val, eqToHom_val, eqToHom_val, matCast_mul_matCast, mul_matCast]
    ext s t
    simp only [Matrix.mul_apply, Matrix.of_apply, matTensor_apply, Matrix.one_apply,
      nestedCapMat, nestedCupMat, matCast_apply]
    dsimp only [tensorObj_len, tensorUnit_len]
    rw [Fintype.sum_equiv (spinSplitEquiv (X.len + X.len) X.len) _ (fun p ↦
      ((if (fun i : Fin X.len ↦ s (Fin.castAdd 0 i)) =
            (fun i : Fin X.len ↦ p.1 (Fin.castAdd X.len i)) then (1 : ℂ) else 0) *
        (∏ i : Fin X.len, spinCap (A ^ 2) (p.1 (Fin.natAdd X.len i)) (p.2 i.rev))) *
      ((∏ i : Fin X.len, spinCup (A ^ 2) (p.1 (Fin.castAdd X.len i))
          (p.1 (Fin.natAdd X.len i.rev))) *
        (if p.2 = (fun j : Fin X.len ↦ t (Fin.natAdd 0 j)) then (1 : ℂ) else 0)))
      (fun u ↦ by
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
        · refine congrArg (fun b ↦
            if (fun i : Fin X.len ↦ s (Fin.castAdd 0 i)) = b then (1 : ℂ) else 0) ?_
          ext i; exact congrArg u (Fin.ext (by simp [Fin.castAdd]))
        · refine Finset.prod_congr rfl fun i _ ↦ congrArg₂ (spinCap (A ^ 2))
            (congrArg u (Fin.ext (by simp [Fin.castAdd, Fin.natAdd])))
            (congrArg u (Fin.ext (by simp [Fin.natAdd]; omega)))
        · refine Finset.prod_congr rfl fun i _ ↦ congrArg₂ (spinCup (A ^ 2))
            (congrArg u (Fin.ext (by simp [Fin.castAdd])))
            (congrArg u (Fin.ext (by simp [Fin.castAdd, Fin.natAdd])))
        · refine congrArg (fun a ↦
            if a = (fun j : Fin X.len ↦ t (Fin.natAdd 0 j)) then (1 : ℂ) else 0) ?_
          ext j; exact congrArg u (Fin.ext (by simp)))]
    rw [Fintype.sum_prod_type]
    set s0 : Fin X.len → Bool := fun i ↦ s (Fin.castAdd 0 i)
    set t0 : Fin X.len → Bool := fun j ↦ t (Fin.natAdd 0 j)
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t0]
    · simp only [↓reduceIte, mul_one]
      rw [Fintype.sum_equiv (spinSplitEquiv X.len X.len) _ (fun p ↦
        ((if s0 = p.1 then (1 : ℂ) else 0) *
          (∏ i : Fin X.len, spinCap (A ^ 2) (p.2 i) (t0 i.rev))) *
        (∏ i : Fin X.len, spinCup (A ^ 2) (p.1 i) (p.2 i.rev)))
        (fun _ ↦ by rfl)]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s0]
      · simp only [↓reduceIte, one_mul]
        let revEquiv : (Fin X.len → Bool) ≃ (Fin X.len → Bool) :=
          Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)
        rw [Fintype.sum_equiv revEquiv _ (fun u ↦
          ∏ i : Fin X.len, (spinCap (A ^ 2) (u i) (t0 i) * spinCup (A ^ 2) (s0 i) (u i)))
          (fun u ↦ by
            have h1 : (∏ i : Fin X.len, spinCap (A ^ 2) (u i) (t0 i.rev)) =
                ∏ i : Fin X.len, spinCap (A ^ 2) (u i.rev) (t0 i) :=
              (Equiv.prod_comp Fin.revPerm (fun i ↦ spinCap (A ^ 2) (u i) (t0 i.rev))).symm.trans
                (Finset.prod_congr rfl fun i _ ↦ by simp [Fin.revPerm])
            rw [h1, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ ↦ by simp [revEquiv, Fin.revPerm])]
        rw [← Fintype.prod_sum (fun (i : Fin X.len) (b : Bool) ↦
          spinCap (A ^ 2) b (t0 i) * spinCup (A ^ 2) (s0 i) b)]
        simp_rw [sum_spinCap_mul_spinCup_left]
        have hst : (fun i : Fin (0 + X.len) ↦
              s (Fin.cast (show 0 + X.len = X.len + 0 by omega) i)) = t ↔
            ∀ i : Fin X.len, s0 i = t0 i := by
          constructor
          · intro h i
            dsimp only [s0, t0]
            rw [← congr_fun h (Fin.natAdd 0 i)]
            congr 1; exact Fin.ext (by simp)
          · intro h; ext i
            have := h ⟨i.val, by omega⟩
            dsimp only [s0, t0] at this
            have ht : Fin.natAdd 0 (⟨i.val, by omega⟩ : Fin X.len) = i := Fin.ext (by simp)
            rw [ht] at this
            rw [← this]
            congr 1
        by_cases h : ∀ i : Fin X.len, s0 i = t0 i
        · simp [h, hst.mpr h]
        · push Not at h
          obtain ⟨i₀, hi₀⟩ := h
          have hne : (fun i : Fin (0 + X.len) ↦
                s (Fin.cast (show 0 + X.len = X.len + 0 by omega) i)) ≠ t :=
            fun heq ↦ hi₀ (hst.mp heq i₀)
          simp only [hne, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      · intro p1 _ hp1
        refine Finset.sum_eq_zero fun p2 _ ↦ ?_
        simp [Ne.symm hp1]
      · simp
    · intro p2 _ hp2
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hp2]
    · simp

instance instHasRightDual (A : ℂˣ) (X : SpinTL A) : HasRightDual X where
  rightDual := X
  exact := spinTLExactPairing A X

instance instHasLeftDual (A : ℂˣ) (X : SpinTL A) : HasLeftDual X where
  leftDual := X
  exact := spinTLExactPairing A X

instance instRigidCategory (A : ℂˣ) : RigidCategory (SpinTL A) where

@[simp] lemma rightDual_eq {A : ℂˣ} (X : SpinTL A) : (Xᘁ : SpinTL A) = X := rfl

@[simp] lemma leftDual_eq {A : ℂˣ} (X : SpinTL A) : (ᘁX : SpinTL A) = X := rfl

lemma rightDualTensorIso_eq (A : ℂˣ) (X Y : SpinTL A) :
    rightDualTensorIso X Y = eqToIso (SpinTL.ext (Nat.add_comm X.len Y.len)) := by
  apply Iso.ext
  apply ExactPairing.rightHom_ext (X := X ⊗ Y) (Y := (Yᘁ : SpinTL A) ⊗ (Xᘁ : SpinTL A))
  rw [TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation]
  symm
  have hlhs : (eqToIso (SpinTL.ext (Nat.add_comm X.len Y.len))).hom ▷ (X ⊗ Y) ≫
      ε_ (X ⊗ Y) ((Yᘁ : SpinTL A) ⊗ (Xᘁ : SpinTL A)) =
      (eqToHom (SpinTL.ext (Nat.add_comm X.len Y.len)) ▷ (X ⊗ Y)) ≫
        (α_ (Yᘁ : SpinTL A) (Xᘁ : SpinTL A) (X ⊗ Y)).hom ≫
        ((Yᘁ : SpinTL A) ◁ (α_ (Xᘁ : SpinTL A) X Y).inv) ≫
        ((Yᘁ : SpinTL A) ◁ (ε_ X (Xᘁ : SpinTL A) ▷ Y)) ≫
        ((Yᘁ : SpinTL A) ◁ (λ_ Y).hom) ≫
        ε_ Y (Yᘁ : SpinTL A) := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [hlhs]
  change ((eqToHom (SpinTL.ext (Nat.add_comm X.len Y.len)) ▷ (X ⊗ Y)) ≫
      eqToHom (SpinTL.ext (Nat.add_assoc Y.len X.len (X.len + Y.len))) ≫
      (Y ◁ eqToHom (SpinTL.ext (Nat.add_assoc X.len X.len Y.len).symm)) ≫
      (Y ◁ (nestedCap A X ▷ Y)) ≫
      (Y ◁ eqToHom (SpinTL.ext (Nat.zero_add Y.len))) ≫
      nestedCap A Y) = nestedCap A (X ⊗ Y)
  ext : 1
  simp only [comp_val, eqToHom_whiskerRight, whiskerLeft_val, whiskerRight_val, eqToHom_val]
  ext s t
  have hdirect :
      (nestedCapMat (A ^ 2) Y.len *
        matTensor (1 : Matrix (Fin Y.len → Bool) (Fin Y.len → Bool) ℂ)
          (matCast (Nat.zero_add Y.len)) *
        matTensor (1 : Matrix (Fin Y.len → Bool) (Fin Y.len → Bool) ℂ)
          (matTensor (nestedCapMat (A ^ 2) X.len)
            (1 : Matrix (Fin Y.len → Bool) (Fin Y.len → Bool) ℂ)) *
        matTensor (1 : Matrix (Fin Y.len → Bool) (Fin Y.len → Bool) ℂ)
          (matCast (Nat.add_assoc X.len X.len Y.len).symm) *
        matCast (Nat.add_assoc Y.len X.len (X.len + Y.len)) *
        matCast (show X.len + Y.len + (X.len + Y.len) = Y.len + X.len + (X.len + Y.len) by omega))
        s t =
      ∏ i : Fin (X.len + Y.len),
        spinCap (A ^ 2) (t (Fin.castAdd (X.len + Y.len) i))
          (t (Fin.natAdd (X.len + Y.len) i.rev)) := by
    rw [Matrix.mul_assoc (nestedCapMat (A ^ 2) Y.len),
      Matrix.mul_assoc (nestedCapMat (A ^ 2) Y.len),
      Matrix.mul_assoc (nestedCapMat (A ^ 2) Y.len),
      Matrix.mul_assoc (nestedCapMat (A ^ 2) Y.len)]
    rw [matTensor_mul, one_mul, matTensor_mul, one_mul]
    rw [mul_matCast, mul_matCast]
    simp only [Matrix.mul_apply, Matrix.of_apply, matTensor_apply, Matrix.one_apply, nestedCapMat,
      matCast_mul, mul_matCast]
    let u0 : Fin (Y.len + Y.len) → Bool := Fin.addCases
      (fun j : Fin Y.len ↦ t (Fin.castAdd (X.len + Y.len) ⟨j.val, by dsimp; omega⟩))
      (fun j : Fin Y.len ↦ t (Fin.natAdd (X.len + Y.len) (Fin.natAdd X.len j)))
    rw [Finset.sum_eq_single u0]
    · split_ifs with h1 h2
      · simp only [one_mul, mul_one]
        have hsplit : (∏ i : Fin (X.len + Y.len),
            spinCap (A ^ 2) (t (Fin.castAdd (X.len + Y.len) i))
              (t (Fin.natAdd (X.len + Y.len) i.rev))) =
            (∏ j : Fin Y.len,
              spinCap (A ^ 2) (t (Fin.castAdd (X.len + Y.len) ⟨j.val, by dsimp; omega⟩))
                (t (Fin.natAdd (X.len + Y.len) (Fin.natAdd X.len j.rev)))) *
            (∏ i : Fin X.len,
              spinCap (A ^ 2) (t (Fin.castAdd (X.len + Y.len) ⟨Y.len + i.val, by dsimp; omega⟩))
                (t (Fin.natAdd (X.len + Y.len) (Fin.castAdd Y.len i.rev)))) := by
          rw [← (Fin.castOrderIso (Nat.add_comm Y.len X.len)).toEquiv.prod_comp,
            Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            congr 2; exact Fin.ext (by simp [Fin.rev]; omega)
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            congr 2; exact Fin.ext (by simp [Fin.rev]; omega)
        rw [hsplit]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [u0]; rw [Fin.addCases_left, Fin.addCases_right]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 1; congr 1; exact Fin.ext (by simp; omega)
      · exfalso; apply h2
        ext j; dsimp only [u0]
        have : Fin.natAdd Y.len (Fin.cast (Nat.zero_add Y.len) (Fin.natAdd 0 j)) =
            Fin.natAdd Y.len j := Fin.ext (by simp)
        rw [this, Fin.addCases_right]; congr 1; exact Fin.ext (by simp; omega)
      · exfalso; apply h1
        ext i; dsimp only [u0]; rw [Fin.addCases_left]; congr 1
      · exfalso; apply h1
        ext i; dsimp only [u0]; rw [Fin.addCases_left]; congr 1
    · intro u _ hu
      split_ifs with h1 h2
      · exfalso; apply hu; apply (spinSplitEquiv Y.len Y.len).injective
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · change u (Fin.castAdd Y.len i) = u0 (Fin.castAdd Y.len i)
          dsimp only [u0]; rw [Fin.addCases_left, congr_fun h1 i]
          congr 1
        · change u (Fin.natAdd Y.len j) = u0 (Fin.natAdd Y.len j)
          dsimp only [u0]; rw [Fin.addCases_right]
          have := congr_fun h2 j
          convert this using 1
          · congr 1; exact Fin.ext (by simp)
          · congr 1; exact Fin.ext (by simp; omega)
      · ring
      · ring
      · ring
    · simp
  exact hdirect

lemma doubleRightDualFunctor_μ_eq (A : ℂˣ) (X Y : SpinTL A) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor (SpinTL A)) X Y = 𝟙 (X ⊗ Y) := by
  rw [TauCeti.doubleRightDualFunctor_μ, rightDualTensorIso_eq, rightDualTensorIso_eq]
  have hmate : (eqToHom (SpinTL.ext (Nat.add_comm X.len Y.len)) : X ⊗ Y ⟶ Y ⊗ X)ᘁ =
      eqToHom (SpinTL.ext (Nat.add_comm Y.len X.len)) := by
    have h : ∀ {U V : SpinTL A} (e : U = V), (eqToHom e)ᘁ = eqToHom e.symm := by
      intro U V e; subst e; simp
    exact h (SpinTL.ext (Nat.add_comm X.len Y.len))
  simp [hmate]; rfl

lemma doubleRightDualFunctor_ε_eq (A : ℂˣ) :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor (SpinTL A)) = 𝟙 (𝟙_ (SpinTL A)) := by
  rw [TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
  have h1 : (rightDualIso (RightRigidCategory.rightDual (𝟙_ (SpinTL A))).exact
      exactPairingUnit).hom = 𝟙 (𝟙_ (SpinTL A)) := by
    apply ExactPairing.rightHom_ext (X := 𝟙_ (SpinTL A)) (Y := 𝟙_ (SpinTL A))
    rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation]
    change nestedCap A (𝟙_ (SpinTL A)) =
      (𝟙 (𝟙_ (SpinTL A)) ▷ 𝟙_ (SpinTL A)) ≫ (λ_ (𝟙_ (SpinTL A))).hom
    rw [id_whiskerRight, Category.id_comp]
    ext : 1; ext s t
    change nestedCapMat (A ^ 2) 0 s t = (eqToHom (SpinTL.ext (Nat.zero_add 0)) :
      𝟙_ (SpinTL A) ⊗ 𝟙_ (SpinTL A) ⟶ 𝟙_ (SpinTL A)).val s t
    rw [eqToHom_val]
    simp only [nestedCapMat, matCast_apply, Matrix.of_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    exact (ite_eq_left (funext fun i ↦ Fin.elim0 i)).symm
  have h2 : (rightDualIso (RightRigidCategory.rightDual (𝟙_ (SpinTL A))).exact
      exactPairingUnit).inv = 𝟙 (𝟙_ (SpinTL A)) := by
    ext : 1
    have h := congrArg Hom.val (rightDualIso (RightRigidCategory.rightDual (𝟙_ (SpinTL A))).exact
      exactPairingUnit).hom_inv_id
    rw [comp_val, h1] at h
    simpa only [id_val, Matrix.mul_one] using h
  rw [h1, h2, Category.id_comp]
  exact rightAdjointMate_id

lemma rightAdjointMate_cup (A : ℂˣ) : (cup A)ᘁ = cap A := by
  apply ExactPairing.rightHom_ext (X := of A 0) (Y := ((of A 0)ᘁ : SpinTL A))
  rw [rightAdjointMate_comp_evaluation]
  change (of A 2 ◁ cup A) ≫ nestedCap A (of A 2) = (cap A ▷ of A 0) ≫ nestedCap A (of A 0)
  ext : 1
  simp only [comp_val, whiskerRight_val, whiskerLeft_val, nestedCap, cup_val, cap_val]
  change nestedCapMat (A ^ 2) 2 *
      matTensor (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (cupMat (A ^ 2)) =
    nestedCapMat (A ^ 2) 0 * matTensor (capMat (A ^ 2)) (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
  ext s t
  simp only [Matrix.mul_apply, Matrix.of_apply, matTensor_apply, Matrix.one_apply,
    nestedCapMat, capMat_apply, cupMat_apply]
  have hL : (∑ u : Fin (0 + 0) → Bool,
      (∏ i : Fin 0, spinCap (A ^ 2) (u (Fin.castAdd 0 i)) (u (Fin.natAdd 0 i.rev))) *
      (spinCap (A ^ 2) (t (Fin.castAdd 0 0)) (t (Fin.castAdd 0 1)) *
        (if (fun j : Fin 0 ↦ u (Fin.natAdd 0 j)) = (fun j : Fin 0 ↦ t (Fin.natAdd 2 j))
          then (1 : ℂ) else 0))) =
      spinCap (A ^ 2) (t 0) (t 1) := by
    rw [Finset.sum_eq_single (fun _ ↦ false)
      (fun u _ hu ↦ absurd (funext fun i ↦ Fin.elim0 i) hu)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [ite_eq_left (funext fun j ↦ Fin.elim0 j), mul_one]
    rfl
  have hR : (∑ u : Fin (2 + 2) → Bool,
      (∏ i : Fin 2, spinCap (A ^ 2) (u (Fin.castAdd 2 i)) (u (Fin.natAdd 2 i.rev))) *
      ((if (fun i : Fin 2 ↦ u (Fin.castAdd 2 i)) = (fun i : Fin 2 ↦ t (Fin.castAdd 0 i))
          then (1 : ℂ) else 0) *
        spinCup (A ^ 2) (u (Fin.natAdd 2 0)) (u (Fin.natAdd 2 1)))) =
      spinCap (A ^ 2) (t 0) (t 1) := by
    rw [Fintype.sum_equiv (spinSplitEquiv 2 2) _ (fun p ↦
      (∏ i : Fin 2, spinCap (A ^ 2) (p.1 i) (p.2 i.rev)) *
      ((if p.1 = (fun i : Fin 2 ↦ t (Fin.castAdd 0 i)) then (1 : ℂ) else 0) *
        spinCup (A ^ 2) (p.2 0) (p.2 1)))
      (fun _ ↦ by rfl)]
    rw [Fintype.sum_prod_type]
    set t0 : Fin 2 → Bool := fun i ↦ t (Fin.castAdd 0 i)
    rw [Finset.sum_eq_single t0 (fun p1 _ hp1 ↦ by simp [hp1]) (by simp)]
    simp only [↓reduceIte, one_mul, Fin.prod_univ_two]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun u ↦ (u 0, u 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦
      (spinCap (A ^ 2) (t0 0) p.2 * spinCap (A ^ 2) (t0 1) p.1) * spinCup (A ^ 2) p.1 p.2)
      (fun _ ↦ by rfl)]
    rw [Fintype.sum_prod_type]
    cases h0 : t 0 <;> cases h1 : t 1 <;>
      simp [t0, Fin.castAdd, h0, h1]
  exact hR.trans hL.symm

lemma rightAdjointMate_cap (A : ℂˣ) : (cap A)ᘁ = cup A := by
  apply ExactPairing.rightHom_ext (X := of A 2) (Y := ((of A 2)ᘁ : SpinTL A))
  rw [rightAdjointMate_comp_evaluation]
  change (of A 0 ◁ cap A) ≫ nestedCap A (of A 0) = (cup A ▷ of A 2) ≫ nestedCap A (of A 2)
  symm
  ext : 1
  simp only [comp_val, whiskerRight_val, whiskerLeft_val, nestedCap, cup_val, cap_val]
  change nestedCapMat (A ^ 2) 2 *
      matTensor (cupMat (A ^ 2)) (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
    nestedCapMat (A ^ 2) 0 * matTensor (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) (capMat (A ^ 2))
  ext s t
  simp only [Matrix.mul_apply, Matrix.of_apply, matTensor_apply, Matrix.one_apply,
    nestedCapMat, capMat_apply, cupMat_apply]
  have hL : (∑ u : Fin (2 + 2) → Bool,
      (∏ i : Fin 2, spinCap (A ^ 2) (u (Fin.castAdd 2 i)) (u (Fin.natAdd 2 i.rev))) *
      (spinCup (A ^ 2) (u (Fin.castAdd 2 0)) (u (Fin.castAdd 2 1)) *
        (if (fun j : Fin 2 ↦ u (Fin.natAdd 2 j)) = (fun j : Fin 2 ↦ t (Fin.natAdd 0 j))
          then (1 : ℂ) else 0))) =
      spinCap (A ^ 2) (t 0) (t 1) := by
    rw [Fintype.sum_equiv (spinSplitEquiv 2 2) _ (fun p ↦
      (∏ i : Fin 2, spinCap (A ^ 2) (p.1 i) (p.2 i.rev)) *
      (spinCup (A ^ 2) (p.1 0) (p.1 1) *
        (if p.2 = (fun j : Fin 2 ↦ t (Fin.natAdd 0 j)) then (1 : ℂ) else 0)))
      (fun _ ↦ by rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    set t0 : Fin 2 → Bool := fun j ↦ t (Fin.natAdd 0 j)
    rw [Finset.sum_eq_single t0 (fun p2 _ hp2 ↦ by simp [hp2]) (by simp)]
    simp only [↓reduceIte, mul_one, Fin.prod_univ_two]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun u ↦ (u 0, u 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦
      (spinCap (A ^ 2) p.1 (t0 1) * spinCap (A ^ 2) p.2 (t0 0)) * spinCup (A ^ 2) p.1 p.2)
      (fun _ ↦ by rfl)]
    rw [Fintype.sum_prod_type]
    cases h0 : t 0 <;> cases h1 : t 1 <;>
      simp [t0, Fin.natAdd, h0, h1]
  have hR : (∑ u : Fin (0 + 0) → Bool,
      (∏ i : Fin 0, spinCap (A ^ 2) (u (Fin.castAdd 0 i)) (u (Fin.natAdd 0 i.rev))) *
      ((if (fun i : Fin 0 ↦ u (Fin.castAdd 0 i)) = (fun i : Fin 0 ↦ t (Fin.castAdd 2 i))
          then (1 : ℂ) else 0) *
        spinCap (A ^ 2) (t (Fin.natAdd 0 0)) (t (Fin.natAdd 0 1)))) =
      spinCap (A ^ 2) (t 0) (t 1) := by
    rw [Finset.sum_eq_single (fun _ ↦ false)
      (fun u _ hu ↦ absurd (funext fun i ↦ Fin.elim0 i) hu)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [ite_eq_left (funext fun i ↦ Fin.elim0 i), one_mul]
    rfl
  exact hL.trans hR.symm

lemma rightAdjointMate_zero {A : ℂˣ} {X Y : SpinTL A} :
    (0 : X ⟶ Y)ᘁ = (0 : Y ⟶ X) := by
  apply ExactPairing.rightHom_ext (X := X) (Y := (Xᘁ : SpinTL A))
  rw [rightAdjointMate_comp_evaluation]
  simp

lemma rightAdjointMate_add {A : ℂˣ} {X Y : SpinTL A} (f g : X ⟶ Y) :
    (f + g)ᘁ = fᘁ + gᘁ := by
  apply ExactPairing.rightHom_ext (X := X) (Y := (Xᘁ : SpinTL A))
  rw [rightAdjointMate_comp_evaluation, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.add_comp,
    rightAdjointMate_comp_evaluation, rightAdjointMate_comp_evaluation]

lemma rightAdjointMate_smul {A : ℂˣ} {X Y : SpinTL A} (c : ℂ) (f : X ⟶ Y) :
    (c • f)ᘁ = c • fᘁ := by
  apply ExactPairing.rightHom_ext (X := X) (Y := (Xᘁ : SpinTL A))
  rw [rightAdjointMate_comp_evaluation, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.smul_comp,
    rightAdjointMate_comp_evaluation]

private def doubleMate {A : ℂˣ} {X Y : SpinTL A} (f : X ⟶ Y) : X ⟶ Y := (fᘁ)ᘁ

lemma double_rightAdjointMate_eq {A : ℂˣ} {X Y : SpinTL A} (f : X ⟶ Y) :
    (fᘁ)ᘁ = f := by
  have hmain : ∀ {n m : ℕ} (M : Matrix (Fin m → Bool) (Fin n → Bool) ℂ)
      (hM : TLMem (A ^ 2) M),
      doubleMate (⟨M, hM⟩ : of A n ⟶ of A m) = ⟨M, hM⟩ := by
    intro n m M hM
    induction hM with
    | id n =>
      change doubleMate (𝟙 (of A n)) = 𝟙 (of A n)
      rw [doubleMate]
      have h1 : (𝟙 (of A n))ᘁ = 𝟙 (of A n) := rightAdjointMate_id (X := of A n)
      exact (congrArg (fun g : of A n ⟶ of A n ↦ gᘁ) h1).trans h1
    | cup =>
      change doubleMate (cup A) = cup A
      rw [doubleMate, rightAdjointMate_cup, rightAdjointMate_cap]
    | cap =>
      change doubleMate (cap A) = cap A
      rw [doubleMate, rightAdjointMate_cap, rightAdjointMate_cup]
    | zero =>
      change doubleMate (0 : of A _ ⟶ of A _) = 0
      rw [doubleMate, rightAdjointMate_zero, rightAdjointMate_zero]
    | @add n m f₁ f₂ hf₁ hf₂ ih1 ih2 =>
      let F₁ : of A n ⟶ of A m := ⟨f₁, hf₁⟩
      let F₂ : of A n ⟶ of A m := ⟨f₂, hf₂⟩
      change doubleMate (F₁ + F₂) = F₁ + F₂
      rw [doubleMate, rightAdjointMate_add, rightAdjointMate_add]
      exact congrArg₂ (· + ·) ih1 ih2
    | @smul n m c f₁ hf₁ ih =>
      let F₁ : of A n ⟶ of A m := ⟨f₁, hf₁⟩
      change doubleMate (c • F₁) = c • F₁
      rw [doubleMate, rightAdjointMate_smul, rightAdjointMate_smul]
      exact congrArg (c • ·) ih
    | @comp n m p f₁ f₂ hf₁ hf₂ ih1 ih2 =>
      let F₁ : of A n ⟶ of A m := ⟨f₁, hf₁⟩
      let F₂ : of A m ⟶ of A p := ⟨f₂, hf₂⟩
      change doubleMate (F₁ ≫ F₂) = F₁ ≫ F₂
      rw [doubleMate, comp_rightAdjointMate, comp_rightAdjointMate]
      exact congrArg₂ (· ≫ ·) ih1 ih2
    | @tensor n₁ m₁ n₂ m₂ f₁ f₂ hf₁ hf₂ ih1 ih2 =>
      let F₁ : of A n₁ ⟶ of A m₁ := ⟨f₁, hf₁⟩
      let F₂ : of A n₂ ⟶ of A m₂ := ⟨f₂, hf₂⟩
      change doubleMate (F₁ ⊗ₘ F₂) = F₁ ⊗ₘ F₂
      rw [doubleMate]
      have hnat := Functor.LaxMonoidal.μ_natural (doubleRightDualFunctor (SpinTL A)) F₁ F₂
      simp only [doubleRightDualFunctor_map, doubleRightDualFunctor_μ_eq] at hnat
      change (F₁ᘁᘁ ⊗ₘ F₂ᘁᘁ) ≫ 𝟙 _ = 𝟙 _ ≫ (F₁ ⊗ₘ F₂)ᘁᘁ at hnat
      rw [Category.comp_id, Category.id_comp] at hnat
      rw [← hnat]
      exact congrArg₂ (· ⊗ₘ ·) ih1 ih2
  rcases X with ⟨n⟩; rcases Y with ⟨m⟩; rcases f with ⟨M, hM⟩
  exact hmain M hM

/-- The pseudoreal pivotal isomorphism `φ_n = (-1)^n • 𝟙 n : n ≅ nᘁᘁ` on `SpinTL A`. -/
noncomputable def pivotalIsoSpinTL (A : ℂˣ) :
    𝟭 (SpinTL A) ≅ doubleRightDualFunctor (SpinTL A) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ((-1 : ℂ) ^ X.len) • 𝟙 X
        inv := ((-1 : ℂ) ^ X.len) • 𝟙 X
        hom_inv_id := by
          change (((-1 : ℂ) ^ X.len) • 𝟙 X) ≫ (((-1 : ℂ) ^ X.len) • 𝟙 X) = 𝟙 X
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← mul_pow]
          simp
        inv_hom_id := by
          change (((-1 : ℂ) ^ X.len) • 𝟙 X) ≫ (((-1 : ℂ) ^ X.len) • 𝟙 X) = 𝟙 X
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← mul_pow]
          simp })
    (fun {X Y} f ↦ by
      change f ≫ (((-1 : ℂ) ^ Y.len) • 𝟙 Y) = (((-1 : ℂ) ^ X.len) • 𝟙 X) ≫ (fᘁ)ᘁ
      rw [double_rightAdjointMate_eq, Linear.comp_smul, Linear.smul_comp,
        Category.comp_id, Category.id_comp]
      by_cases hf : f = 0
      · simp [hf]
      · have hne : f.val ≠ 0 := fun h0 ↦ hf (by ext : 1; exact h0)
        obtain ⟨r, hr⟩ := f.mem.even_add_of_ne_zero hne
        have hpow : (-1 : ℂ) ^ Y.len = (-1 : ℂ) ^ X.len := by
          have h1 : (-1 : ℂ) ^ (X.len + Y.len) = 1 := by
            rw [hr, ← two_mul, pow_mul]; norm_num
          have h2 : (-1 : ℂ) ^ X.len * (-1 : ℂ) ^ Y.len = 1 := by rwa [← pow_add]
          calc (-1 : ℂ) ^ Y.len = ((-1 : ℂ) ^ X.len * (-1 : ℂ) ^ X.len) * (-1 : ℂ) ^ Y.len := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
            _ = (-1 : ℂ) ^ X.len * ((-1 : ℂ) ^ X.len * (-1 : ℂ) ^ Y.len) := by ring
            _ = (-1 : ℂ) ^ X.len := by rw [h2, mul_one]
        rw [hpow])

noncomputable instance instPivotalCategory (A : ℂˣ) : PivotalCategory (SpinTL A) where
  pivotalIso := pivotalIsoSpinTL A
  pivotalIso_isMonoidal :=
    { unit := by
        change 𝟙 (𝟙_ (SpinTL A)) ≫ (((-1 : ℂ) ^ 0) • 𝟙 (𝟙_ (SpinTL A))) =
          Functor.LaxMonoidal.ε (doubleRightDualFunctor (SpinTL A))
        rw [doubleRightDualFunctor_ε_eq]; simp
      tensor := fun X Y ↦ by
        rw [doubleRightDualFunctor_μ_eq]
        change 𝟙 (X ⊗ Y) ≫ (((-1 : ℂ) ^ (X.len + Y.len)) • 𝟙 (X ⊗ Y)) =
          ((((-1 : ℂ) ^ X.len) • 𝟙 X) ⊗ₘ (((-1 : ℂ) ^ Y.len) • 𝟙 Y)) ≫ 𝟙 (X ⊗ Y)
        rw [Category.id_comp, Category.comp_id,
          tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp, Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.comp_id,
          smul_smul, pow_add] }

lemma sum_spinCap_mul_spinCup_markov (q : ℂˣ) (x y : Bool) :
    ∑ b : Bool, spinCap q y b * spinCup q x b = if y = x then markovWeight q x else 0 := by
  cases x <;> cases y <;> simp

/-- Concrete matrix-trace formula for `rightTrace` in `SpinTL A`. -/
theorem rightTrace_val_eq_spinWeight {A : ℂˣ} {X : SpinTL A} (f : X ⟶ X) :
    (TauCeti.rightTrace f).val Fin.elim0 Fin.elim0 =
      (-1 : ℂ) ^ X.len * Matrix.trace (Matrix.diagonal (spinWeight (A ^ 2)) * f.val) := by
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, ← TauCeti.pivotalIso_hom_app]
  simp only [comp_val, whiskerRight_val]
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  change (nestedCapMat (A ^ 2) X.len *
    (matTensor (((-1 : ℂ) ^ X.len) • (1 : Matrix (Fin X.len → Bool) (Fin X.len → Bool) ℂ))
      (1 : Matrix (Fin X.len → Bool) (Fin X.len → Bool) ℂ) *
    (matTensor f.val (1 : Matrix (Fin X.len → Bool) (Fin X.len → Bool) ℂ) *
      nestedCupMat (A ^ 2) X.len))) Fin.elim0 Fin.elim0 = _
  rw [matTensor_smul_left, matTensor_one_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, nestedCapMat, nestedCupMat, matTensor_apply, Matrix.one_apply,
    Matrix.of_apply]
  rw [Fintype.sum_equiv (spinSplitEquiv X.len X.len) _ (fun p ↦
    (∏ i : Fin X.len, spinCap (A ^ 2) (p.1 i) (p.2 i.rev)) *
    ∑ v : Fin (X.len + X.len) → Bool,
      (f.val p.1 (fun i ↦ v (Fin.castAdd X.len i)) *
        (if p.2 = (fun j : Fin X.len ↦ v (Fin.natAdd X.len j)) then (1 : ℂ) else 0)) *
      (∏ i : Fin X.len, spinCup (A ^ 2) (v (Fin.castAdd X.len i)) (v (Fin.natAdd X.len i.rev))))
    (fun _ ↦ by rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p1 p2 : Fin X.len → Bool,
      (∑ v : Fin (X.len + X.len) → Bool,
        (f.val p1 (fun i ↦ v (Fin.castAdd X.len i)) *
          (if p2 = (fun j : Fin X.len ↦ v (Fin.natAdd X.len j)) then (1 : ℂ) else 0)) *
        (∏ i : Fin X.len, spinCup (A ^ 2) (v (Fin.castAdd X.len i))
          (v (Fin.natAdd X.len i.rev)))) =
      ∑ s : Fin X.len → Bool,
        f.val p1 s * ∏ i : Fin X.len, spinCup (A ^ 2) (s i) (p2 i.rev) := by
    intro p1 p2
    rw [Fintype.sum_equiv (spinSplitEquiv X.len X.len) _ (fun q ↦
      (f.val p1 q.1 * (if p2 = q.2 then (1 : ℂ) else 0)) *
      (∏ i : Fin X.len, spinCup (A ^ 2) (q.1 i) (q.2 i.rev))) (fun _ ↦ by rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single p2 (fun q2 _ hq2 ↦ by simp [Ne.symm hq2]) (by simp)]
    simp
  simp_rw [hinner, Finset.mul_sum]
  conv_lhs => arg 2; ext p1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ p1 : Fin X.len → Bool,
      (∑ p2 : Fin X.len → Bool,
        (∏ i : Fin X.len, spinCap (A ^ 2) (p1 i) (p2 i.rev)) *
        (f.val p1 s * ∏ i : Fin X.len, spinCup (A ^ 2) (s i) (p2 i.rev))) =
      if p1 = s then spinWeight (A ^ 2) s * f.val s s else 0 := by
    intro p1
    have hpull : ∀ p2 : Fin X.len → Bool,
        (∏ i : Fin X.len, spinCap (A ^ 2) (p1 i) (p2 i.rev)) *
        (f.val p1 s * ∏ i : Fin X.len, spinCup (A ^ 2) (s i) (p2 i.rev)) =
        f.val p1 s * ∏ i : Fin X.len,
          (spinCap (A ^ 2) (p1 i) (p2 i.rev) * spinCup (A ^ 2) (s i) (p2 i.rev)) := by
      intro p2; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    let revEquiv : (Fin X.len → Bool) ≃ (Fin X.len → Bool) :=
      Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)
    rw [Fintype.sum_equiv revEquiv _ (fun u ↦
      ∏ i : Fin X.len, (spinCap (A ^ 2) (p1 i) (u i) * spinCup (A ^ 2) (s i) (u i)))
      (fun u ↦ Finset.prod_congr rfl fun i _ ↦ by simp [revEquiv, Fin.revPerm])]
    rw [← Fintype.prod_sum (fun (i : Fin X.len) (b : Bool) ↦
      spinCap (A ^ 2) (p1 i) b * spinCup (A ^ 2) (s i) b)]
    simp_rw [sum_spinCap_mul_spinCup_markov]
    by_cases hps : p1 = s
    · subst hps
      simp [spinWeight_def, mul_comm]
    · simp only [hps, ↓reduceIte]
      have hne : ∃ i : Fin X.len, p1 i ≠ s i := by
        by_contra hall; push Not at hall; exact hps (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single s (fun p1 _ hp1 ↦ by simp [hp1]) (by simp)]
  simp

/-! ### Drinfeld Isomorphism, Ribbon Structure, and Sphericality -/

lemma nestedCap_one (A : ℂˣ) : nestedCap A (of A 1) = cap A := by
  ext : 1
  change (nestedCapMat (A ^ 2) 1 : Matrix (Fin 0 → Bool) (Fin 2 → Bool) ℂ) = capMat (A ^ 2)
  ext s t
  simp only [nestedCapMat, capMat_apply, Matrix.of_apply, Fin.prod_univ_one]
  rfl

lemma nestedCup_one (A : ℂˣ) : nestedCup A (of A 1) = cup A := by
  ext : 1
  change (nestedCupMat (A ^ 2) 1 : Matrix (Fin 2 → Bool) (Fin 0 → Bool) ℂ) = cupMat (A ^ 2)
  ext s t
  simp only [nestedCupMat, cupMat_apply, Matrix.of_apply, Fin.prod_univ_one]
  rfl

/-- The Drinfeld isomorphism on the generating object `1` is scalar `-A⁻³`. -/
theorem drinfeldIso_one_hom (A : ℂˣ) :
    (TauCeti.drinfeldIso (of A 1)).hom = (-(((A⁻¹ : ℂˣ) : ℂ) ^ 3)) • 𝟙 (of A 1) := by
  apply ExactPairing.rightHom_ext (X := ((of A 1)ᘁ : SpinTL A))
  rw [TauCeti.drinfeldIso_hom_comp_evaluation]
  change (β_ (of A 1) (of A 1)).hom ≫ nestedCap A (of A 1) =
    (((-(((A⁻¹ : ℂˣ) : ℂ) ^ 3)) • 𝟙 (of A 1)) ▷ of A 1) ≫ nestedCap A (of A 1)
  rw [nestedCap_one, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  have hβ : (β_ (of A 1) (of A 1)).hom = braid11 A := by
    ext : 1
    have h := congrArg Hom.val (braiding_one_one A)
    simp only [comp_val, eqToHom_val] at h
    rw [h]
    ext s t
    simp only [matCast_mul, mul_matCast, Matrix.of_apply]
    rfl
  rw [hβ]
  change braid11 A ≫ cap A = ((-(((A⁻¹ : ℂˣ) : ℂ) ^ 3)) • 𝟙 (of A 2)) ≫ cap A
  rw [Linear.smul_comp, Category.id_comp, braid11_def, Preadditive.add_comp, Linear.smul_comp,
    Linear.smul_comp, Category.id_comp, gen2_comp_cap, smul_smul, ← add_smul, delta_eq_neg_A_sq]
  congr 1
  have hA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
  calc (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
      = (A : ℂ) - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) * (A : ℂ) - ((A⁻¹ : ℂˣ) : ℂ) ^ 3 := by ring
    _ = -(((A⁻¹ : ℂˣ) : ℂ) ^ 3) := by rw [hA]; ring

/-- The inverse Drinfeld isomorphism on the generating object `1` is scalar `-A³`. -/
theorem drinfeldIso_one_inv (A : ℂˣ) :
    (TauCeti.drinfeldIso (of A 1)).inv = (-((A : ℂ) ^ 3)) • 𝟙 (of A 1) := by
  rw [← cancel_epi (TauCeti.drinfeldIso (of A 1)).hom, Iso.hom_inv_id, drinfeldIso_one_hom,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  have hA : ((A⁻¹ : ℂˣ) : ℂ) * (A : ℂ) = 1 := Units.inv_mul A
  have h1 : (-(((A⁻¹ : ℂˣ) : ℂ) ^ 3)) * (-((A : ℂ) ^ 3)) = 1 := by
    calc (-(((A⁻¹ : ℂˣ) : ℂ) ^ 3)) * (-((A : ℂ) ^ 3))
        = (((A⁻¹ : ℂˣ) : ℂ) * (A : ℂ)) ^ 3 := by ring
      _ = 1 := by rw [hA, one_pow]
  rw [h1, one_smul]

/-- The induced balanced twist on the generating object `1` is scalar `A³`. -/
theorem balancedOfBraidedPivotal_twist_one (A : ℂˣ) :
    (TauCeti.balancedOfBraidedPivotal (SpinTL A)).twist.hom.app (of A 1) =
      ((A : ℂ) ^ 3) • 𝟙 (of A 1) := by
  rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app, drinfeldIso_one_inv,
    ← TauCeti.pivotalIso_hom_app]
  change (((-1 : ℂ) ^ (1 : ℕ)) • 𝟙 (of A 1)) ≫ ((-((A : ℂ) ^ 3)) • 𝟙 (of A 1)) = _
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  simp

private lemma whiskerLeft_tensorHom_comp_tensor_evaluation
    {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]
    {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (f ⊗ₘ g) ≫ ε_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) =
      (gᘁ ⊗ₘ fᘁ) ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
  rw [ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((Xᘁ : C) ◁ f ▷ Y ≫ (α_ (Xᘁ : C) X Y).inv ≫
          (((Xᘁ : C) ⊗ X) ◁ g ≫ ε_ X (Xᘁ : C) ▷ Y) ≫ (λ_ Y).hom) ⊗≫ ε_ Y (Yᘁ : C) := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((Xᘁ : C) ◁ f ▷ Y ≫ (α_ (Xᘁ : C) X Y).inv ≫
          (ε_ X (Xᘁ : C) ▷ Y ≫ 𝟙_ C ◁ g) ≫ (λ_ Y).hom) ⊗≫ ε_ Y (Yᘁ : C) := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (((Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)) ▷ Y ≫ (λ_ Y).hom ≫ g) ⊗≫
          ε_ Y (Yᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((fᘁ ▷ X ≫ ε_ X (Xᘁ : C)) ▷ Y ≫ (λ_ Y).hom ≫ g) ⊗≫
          ε_ Y (Yᘁ : C) := by
      rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ fᘁ) ▷ (X ⊗ Y) ⊗≫
          (Yᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y ≫ (λ_ Y).hom) ≫ ((Yᘁ : C) ◁ g ≫ ε_ Y (Yᘁ : C)) := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ fᘁ) ▷ (X ⊗ Y) ⊗≫
          ((Yᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y ≫ (λ_ Y).hom) ≫ gᘁ ▷ Y) ≫ ε_ Y (Yᘁ : C) := by
      rw [← rightAdjointMate_comp_evaluation, Category.assoc]
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ fᘁ) ▷ (X ⊗ Y) ⊗≫
          (gᘁ ▷ (((Xᘁ : C) ⊗ X) ⊗ Y) ≫ (Yᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y ≫ (λ_ Y).hom)) ≫
          ε_ Y (Yᘁ : C) := by
      rw [← whisker_exchange]
    _ = _ := by
      rw [tensorHom_def']; monoidal

private lemma ribbon_twist_tensor
    {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [BalancedCategory C] {X Y : C}
    (hX : BalancedCategory.twist.hom.app (Xᘁ : C) = (BalancedCategory.twist.hom.app X)ᘁ)
    (hY : BalancedCategory.twist.hom.app (Yᘁ : C) = (BalancedCategory.twist.hom.app Y)ᘁ) :
    BalancedCategory.twist.hom.app ((X ⊗ Y)ᘁ : C) =
      (BalancedCategory.twist.hom.app (X ⊗ Y))ᘁ := by
  have hnat := BalancedCategory.twist.hom.naturality (rightDualTensorIso X Y).inv
  simp only [Functor.id_obj, Functor.id_map] at hnat
  dsimp only [Functor.id_obj]
  rw [← cancel_epi (rightDualTensorIso X Y).inv, hnat]
  apply ExactPairing.rightHom_ext (X := X ⊗ Y)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation,
    BalancedCategory.twist_tensor X Y, BalancedCategory.twist_tensor (Yᘁ : C) (Xᘁ : C),
    whiskerLeft_comp, Category.assoc,
    TauCeti.whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation]
  dsimp only [Functor.id_obj]
  rw [whisker_exchange_assoc, whiskerLeft_tensorHom_comp_tensor_evaluation, ← hX, ← hY,
    ← comp_whiskerRight_assoc]
  congr 2
  rw [braiding_naturality_assoc, braiding_naturality, Category.assoc]

lemma ribbonCategory_spinTL (A : ℂˣ) :
    @TauCeti.RibbonCategory (SpinTL A) _ _ _ _ (TauCeti.balancedOfBraidedPivotal (SpinTL A)) := by
  let _ : BalancedCategory (SpinTL A) := TauCeti.balancedOfBraidedPivotal (SpinTL A)
  refine ⟨fun X ↦ ?_⟩
  rcases X with ⟨n⟩
  induction n with
  | zero =>
    change BalancedCategory.twist.hom.app (𝟙_ (SpinTL A)) =
      (BalancedCategory.twist.hom.app (𝟙_ (SpinTL A)))ᘁ
    rw [BalancedCategory.twist_hom_app_unit]
    exact rightAdjointMate_id.symm
  | succ n ih =>
    exact ribbon_twist_tensor (X := of A n) (Y := of A 1) ih (by
      change BalancedCategory.twist.hom.app (of A 1) = (BalancedCategory.twist.hom.app (of A 1))ᘁ
      rw [balancedOfBraidedPivotal_twist_one, rightAdjointMate_smul]
      exact congrArg (((A : ℂ) ^ 3) • ·) rightAdjointMate_id.symm)

instance instSphericalCategory (A : ℂˣ) : SphericalCategory (SpinTL A) :=
  TauCeti.sphericalCategory_of_ribbonCategory (ribbonCategory_spinTL A)

/-! ### Temperley--Lieb Algebra Homomorphism into `End (of A n)` -/

lemma delta_eq_spin (A : ℂˣ) :
    delta A = -(((A ^ 2 : ℂˣ) : ℂ) + ((((A ^ 2 : ℂˣ)⁻¹ : ℂˣ)) : ℂ)) := rfl

/-- The `i`-th Temperley--Lieb generator `e_i` as an endomorphism of `of A n`. -/
def genAt (A : ℂˣ) (n : ℕ) (i : Fin (n - 1)) : of A n ⟶ of A n :=
  eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of]; omega)) ≫
    ((of A i.val ◁ gen2 A) ▷ of A (n - 2 - i.val)) ≫
    eqToHom (SpinTL.ext (by simp only [tensorObj_len, len_of]; omega))

lemma genAt_val (A : ℂˣ) (n : ℕ) (i : Fin (n - 1)) :
    ((genAt A n i).val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      spinGenerator (n := n) (A ^ 2) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  have hi : i.val + 1 < n := by omega
  have hsum : i.val + 2 + (n - 2 - i.val) = n := by omega
  simp only [genAt, gen2_def, comp_val, whiskerRight_val, whiskerLeft_val, eqToHom_val,
    cup_val, cap_val]
  change (matCast hsum * matTensor (matTensor (1 : Matrix (Fin i.val → Bool) (Fin i.val → Bool) ℂ)
      (cupMat (A ^ 2) * capMat (A ^ 2)))
      (1 : Matrix (Fin (n - 2 - i.val) → Bool) (Fin (n - 2 - i.val) → Bool) ℂ)) *
      matCast hsum.symm =
    spinGenerator (n := n) (A ^ 2) ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩
  rw [matCast_mul, mul_matCast]
  ext s t
  simp only [Matrix.of_apply, matTensor_apply, Matrix.one_apply, Matrix.mul_apply,
    cupMat_apply, capMat_apply, spinGenerator_apply]
  have hsub : (∑ u : Fin 0 → Bool,
      spinCup (A ^ 2) (s (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.natAdd i.val 0))))
        (s (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.natAdd i.val 1)))) *
      spinCap (A ^ 2) (t (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.natAdd i.val 0))))
        (t (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.natAdd i.val 1))))) =
      spinCup (A ^ 2) (s ⟨i.val, by omega⟩) (s ⟨i.val + 1, hi⟩) *
        spinCap (A ^ 2) (t ⟨i.val, by omega⟩) (t ⟨i.val + 1, hi⟩) := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact congrArg₂ (· * ·)
      (congrArg₂ (spinCup (A ^ 2))
        (congrArg s (Fin.ext (by simp))) (congrArg s (Fin.ext (by simp))))
      (congrArg₂ (spinCap (A ^ 2))
        (congrArg t (Fin.ext (by simp))) (congrArg t (Fin.ext (by simp))))
  rw [hsub]
  have hiff :
      ((fun j : Fin i.val ↦ s (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.castAdd 2 j)))) =
          (fun j : Fin i.val ↦ t (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.castAdd 2 j)))) ∧
        (fun j : Fin (n - 2 - i.val) ↦ s (Fin.cast hsum (Fin.natAdd (i.val + 2) j))) =
          (fun j : Fin (n - 2 - i.val) ↦ t (Fin.cast hsum (Fin.natAdd (i.val + 2) j)))) ↔
      (∀ l ∉ ({(⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, hi⟩} : Finset (Fin n)), s l = t l) := by
    constructor
    · rintro ⟨h1, h2⟩ l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have hl1 : l.val ≠ i.val := fun h ↦ hl.1 (Fin.ext h)
      have hl2 : l.val ≠ i.val + 1 := fun h ↦ hl.2 (Fin.ext h)
      by_cases hlt : l.val < i.val
      · have h := congr_fun h1 ⟨l.val, hlt⟩
        convert h using 2 <;> exact Fin.ext (by simp)
      · have hgt : i.val + 2 ≤ l.val := by omega
        have h := congr_fun h2 ⟨l.val - (i.val + 2), by omega⟩
        convert h using 2 <;> exact Fin.ext (by simp; omega)
    · intro h
      refine ⟨funext fun j ↦ h _ ?_, funext fun j ↦ h _ ?_⟩
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
  by_cases hall : ∀ l ∉ ({(⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, hi⟩} : Finset (Fin n)), s l = t l
  · obtain ⟨h1, h2⟩ := hiff.mpr hall
    simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
    exact (ite_eq_left hall).symm
  · have hnot : ¬ ((fun j : Fin i.val ↦
          s (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.castAdd 2 j)))) =
        (fun j : Fin i.val ↦ t (Fin.cast hsum (Fin.castAdd (n - 2 - i.val) (Fin.castAdd 2 j)))) ∧
        (fun j : Fin (n - 2 - i.val) ↦ s (Fin.cast hsum (Fin.natAdd (i.val + 2) j))) =
        (fun j : Fin (n - 2 - i.val) ↦ t (Fin.cast hsum (Fin.natAdd (i.val + 2) j)))) :=
      fun hp ↦ hall (hiff.mp hp)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · simp only [h1, ↓reduceIte, zero_mul]
      exact (ite_eq_right hall).symm
    · simp only [h2, ↓reduceIte, mul_zero]
      exact (ite_eq_right hall).symm

lemma spinRep_mem_TLMem (A : ℂˣ) (n : ℕ) (x : TemperleyLieb ℂ (delta A) n) :
    TLMem (A ^ 2) (spinRep (A ^ 2) (delta_eq_spin A) x) := by
  let S : Subalgebra ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    { carrier := {M | TLMem (A ^ 2) M}
      mul_mem' := fun {M N} hM hN ↦ TLMem.comp hN hM
      one_mem' := TLMem.id n
      add_mem' := fun hM hN ↦ TLMem.add hM hN
      zero_mem' := TLMem.zero
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact TLMem.smul c (TLMem.id n) }
  have hle : (spinRep (n := n) (A ^ 2) (delta_eq_spin A)).range ≤ S := by
    rw [← Algebra.map_top, ← adjoin_range_e, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, spinRep_e]
    change TLMem (A ^ 2) (spinGenerator (A ^ 2) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
    rw [← genAt_val A n i]
    exact (genAt A n i).mem
  exact hle ⟨x, rfl⟩

/-- The algebra homomorphism from `TemperleyLieb ℂ (delta A) n` into `End (of A n)` whose
underlying matrix is `spinRep (A ^ 2)`. -/
def tlToSpinTL (A : ℂˣ) (n : ℕ) : TemperleyLieb ℂ (delta A) n →ₐ[ℂ] End (of A n) where
  toFun x := End.of ⟨spinRep (A ^ 2) (delta_eq_spin A) x, spinRep_mem_TLMem A n x⟩
  map_one' := by
    apply End.ext; ext : 1; exact (spinRep (A ^ 2) (delta_eq_spin A)).map_one
  map_mul' x y := by
    apply End.ext; ext : 1; exact (spinRep (A ^ 2) (delta_eq_spin A)).map_mul x y
  map_zero' := by
    apply End.ext; ext : 1; exact (spinRep (A ^ 2) (delta_eq_spin A)).map_zero
  map_add' x y := by
    apply End.ext; ext : 1; exact (spinRep (A ^ 2) (delta_eq_spin A)).map_add x y
  commutes' c := by
    apply End.ext; ext : 1
    change spinRep (A ^ 2) (delta_eq_spin A) (algebraMap ℂ _ c) = c • 1
    rw [(spinRep (A ^ 2) (delta_eq_spin A)).commutes, Algebra.algebraMap_eq_smul_one]

@[simp]
lemma tlToSpinTL_val (A : ℂˣ) (n : ℕ) (x : TemperleyLieb ℂ (delta A) n) :
    (tlToSpinTL A n x).asHom.val = spinRep (A ^ 2) (delta_eq_spin A) x := rfl

lemma tlToSpinTL_e (A : ℂˣ) (n : ℕ) (i : Fin (n - 1)) :
    (tlToSpinTL A n (e (delta A) i)).asHom = genAt A n i := by
  ext : 1
  rw [tlToSpinTL_val, spinRep_e, genAt_val]

lemma tlToSpinTL_strandIncl (A : ℂˣ) (n : ℕ) (x : TemperleyLieb ℂ (delta A) (n + 1)) :
    (tlToSpinTL A (n + 2) (strandIncl x)).asHom = (tlToSpinTL A (n + 1) x).asHom ▷ of A 1 := by
  ext : 1
  rw [tlToSpinTL_val, spinRep_strandIncl, whiskerRight_val, tlToSpinTL_val]
  change Matrix.extendLast (spinRep (A ^ 2) (delta_eq_spin A) x) =
    matTensor (spinRep (A ^ 2) (delta_eq_spin A) x) (1 : Matrix (Fin 1 → Bool) _ ℂ)
  ext s t
  simp only [Matrix.extendLast_apply, matTensor_apply, Matrix.one_apply]
  have hlast : (fun j : Fin 1 ↦ s (Fin.natAdd (n + 1) j)) =
      (fun j : Fin 1 ↦ t (Fin.natAdd (n + 1) j)) ↔
      s (Fin.last (n + 1)) = t (Fin.last (n + 1)) := by
    constructor
    · intro h; exact congr_fun h 0
    · intro h; ext j; fin_cases j; exact h
  have hinit : (fun i : Fin (n + 1) ↦ s (Fin.castAdd 1 i)) = Fin.init s ∧
      (fun i : Fin (n + 1) ↦ t (Fin.castAdd 1 i)) = Fin.init t := ⟨rfl, rfl⟩
  by_cases hl : s (Fin.last (n + 1)) = t (Fin.last (n + 1))
  · simp [hl, hlast.mpr hl, hinit.1, hinit.2]
  · have hnl : (fun j : Fin 1 ↦ s (Fin.natAdd (n + 1) j)) ≠
        (fun j : Fin 1 ↦ t (Fin.natAdd (n + 1) j)) :=
      fun h ↦ hl (hlast.mp h)
    simp [hl, hnl]

/-- The categorical right trace of `tlToSpinTL A n x` agrees with the Markov trace up to
`(-1)^n`. -/
theorem rightTrace_tlToSpinTL_eq_markovTrace (A : ℂˣ) (n : ℕ)
    (x : TemperleyLieb ℂ (delta A) n) :
    (TauCeti.rightTrace (tlToSpinTL A n x).asHom).val Fin.elim0 Fin.elim0 =
      (-1 : ℂ) ^ n * markovTrace (A ^ 2) (delta_eq_spin A) x := by
  rw [rightTrace_val_eq_spinWeight, tlToSpinTL_val]
  exact congrArg ((-1 : ℂ) ^ n * ·) (markovTrace_apply (A ^ 2) (delta_eq_spin A) x).symm

/-! ### General Pivotal Right Partial Trace -/

/-- The right partial trace `Tr_W : Hom(X ⊗ W, Y ⊗ W) → Hom(X, Y)` in any pivotal category. -/
noncomputable def rightPartialTrace {C : Type*} [Category C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X Y W : C} (h : X ⊗ W ⟶ Y ⊗ W) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ W (Wᘁ : C) ≫ (α_ X W (Wᘁ : C)).inv ≫ h ▷ (Wᘁ : C) ≫
    (α_ Y W (Wᘁ : C)).hom ≫ Y ◁ @ExactPairing.evaluation C _ _ (Wᘁ : C) W (pivotalExactPairing W) ≫
      (ρ_ Y).hom

lemma rightTrace_rightPartialTrace {C : Type*} [Category C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X W : C} (h : X ⊗ W ⟶ X ⊗ W) :
    TauCeti.rightTrace (rightPartialTrace h) = TauCeti.rightTrace h :=
  (TauCeti.rightTrace_tensorObj h).symm

lemma rightPartialTrace_whiskerRight_comp {C : Type*} [Category C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X Y Z W : C} (f : X ⟶ Y) (h : Y ⊗ W ⟶ Z ⊗ W) :
    rightPartialTrace (f ▷ W ≫ h) = f ≫ rightPartialTrace h := by
  unfold rightPartialTrace
  rw [comp_whiskerRight]
  calc
    _ = (ρ_ X).inv ≫ (f ▷ (𝟙_ C) ≫ Y ◁ η_ W (Wᘁ : C)) ≫ (α_ Y W (Wᘁ : C)).inv ≫ h ▷ (Wᘁ : C) ≫
          (α_ Z W (Wᘁ : C)).hom ≫
          Z ◁ @ExactPairing.evaluation C _ _ (Wᘁ : C) W (pivotalExactPairing W) ≫
            (ρ_ Z).hom := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      simp only [← Category.assoc, MonoidalCategory.rightUnitor_inv_naturality]

lemma rightPartialTrace_comp_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X Y Z W : C} (h : X ⊗ W ⟶ Y ⊗ W) (g : Y ⟶ Z) :
    rightPartialTrace (h ≫ g ▷ W) = rightPartialTrace h ≫ g := by
  unfold rightPartialTrace
  rw [comp_whiskerRight]
  calc
    _ = (ρ_ X).inv ≫ X ◁ η_ W (Wᘁ : C) ≫ (α_ X W (Wᘁ : C)).inv ≫ h ▷ (Wᘁ : C) ≫
          (α_ Y W (Wᘁ : C)).hom ≫
          (Y ◁ @ExactPairing.evaluation C _ _ (Wᘁ : C) W (pivotalExactPairing W) ≫ g ▷ (𝟙_ C)) ≫
            (ρ_ Z).hom := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      simp only [Category.assoc, MonoidalCategory.rightUnitor_naturality]

lemma rightPartialTrace_zero {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]
    (X Y W : C) :
    rightPartialTrace (0 : X ⊗ W ⟶ Y ⊗ W) = 0 := by
  simp [rightPartialTrace]

lemma rightPartialTrace_add {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]
    {X Y W : C} (h₁ h₂ : X ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace (h₁ + h₂) = rightPartialTrace h₁ + rightPartialTrace h₂ := by
  simp [rightPartialTrace]

lemma rightPartialTrace_smul {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {R : Type*} [CommSemiring R] [Linear R C]
    [MonoidalLinear R C] [RigidCategory C] [PivotalCategory C]
    {X Y W : C} (c : R) (h : X ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace (c • h) = c • rightPartialTrace h := by
  simp [rightPartialTrace]

lemma rightPartialTrace_tensorHom {C : Type*} [Category C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X Y W : C} (f : X ⟶ Y) (g : W ⟶ W) :
    rightPartialTrace (f ⊗ₘ g) = f ≫ (ρ_ Y).inv ≫ Y ◁ TauCeti.rightTrace g ≫ (ρ_ Y).hom := by
  rw [tensorHom_def, rightPartialTrace_whiskerRight_comp]
  unfold rightPartialTrace
  rw [TauCeti.rightTrace_def]
  monoidal

end SpinTL
end CategoryTheory
