module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Shuffle

/-!
# `(p, q)`-Shuffles, Ordinal Concatenation, and Unique Shuffle-Concatenation Splitting

This module develops the theory of $(p, q)$-shuffle permutations on `Fin (p + q)`, ordinal block
concatenation `concatPerm`, the unique shuffle-concatenation factorization
$\tau = (\tau_1 \times \tau_2) \cdot w^{-1}$, 3-block shuffles `IsShufflePermThree`, and 4-block
spliced shuffles `spliceShuffle` under standard Lean axioms.

## Main declarations

- `Equiv.Perm.IsShufflePerm`, `Equiv.Perm.shufflesFinset`, `Equiv.Perm.card_shufflesFinset`:
  $(p, q)$-shuffles and their $\binom{p + q}{p}$ binomial enumeration.
- `Equiv.Perm.concatPerm`, `Equiv.Perm.concatPerm_mul`, `Equiv.Perm.concatPerm_inv`,
  `Equiv.Perm.concatPerm_assoc`: ordinal block concatenation $\rho \times \sigma$ and its
  multiplicative, inverse, and associativity laws.
- `Equiv.Perm.shuffleSplitShuffle`, `Equiv.Perm.shuffleSplitLeft`,
  `Equiv.Perm.shuffleSplitRight`, `Equiv.Perm.concatPerm_shuffleSplit_mul_inv`,
  `Equiv.Perm.eq_shuffleSplit_of_mul_inv`, `Equiv.Perm.existsUnique_shuffleSplit`:
  existence and uniqueness of the factorization $\tau = (\tau_1 \times \tau_2) \cdot w^{-1}$.
- `Equiv.Perm.IsShufflePermThree`, `Equiv.Perm.shufflesThreeFinset`,
  `Equiv.Perm.isShufflePermThree_left`, `Equiv.Perm.exists_shufThree_left`,
  `Equiv.Perm.isShufflePermThree_right`, `Equiv.Perm.exists_shufThree_right`:
  3-block shuffles and their left/right iterated splitting bijections.
- `Equiv.Perm.spliceShuffle`, `Equiv.Perm.isShufflePerm_spliceShuffle`,
  `Equiv.Perm.spliceShuffle_inj`, `Equiv.Perm.shuffleSplit_spliceShuffle`,
  `Equiv.Perm.card_lt_spliceShuffle`, `Equiv.Perm.exists_spliceShuffle_of_threshold`:
  4-block spliced shuffles and their threshold reconstruction.

## References

* João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*, arXiv:2109.09680 (2021)
  (source licensed under CC BY 4.0).
-/

public section
namespace Equiv.Perm

/-! ### 1. `(p, q)`-shuffles and ordinal concatenation -/

/-- A permutation `w : Equiv.Perm (Fin (p + q))` is a `(p, q)`-shuffle if it is strictly
increasing on the first `p` indices `Fin.castAdd q i` and strictly increasing on the last `q`
indices `Fin.natAdd p j`. -/
def IsShufflePerm (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ ⦃i j : Fin p⦄, i < j → w (Fin.castAdd q i) < w (Fin.castAdd q j)) ∧
    (∀ ⦃i j : Fin q⦄, i < j → w (Fin.natAdd p i) < w (Fin.natAdd p j))

/-- Definitional expansion of `Equiv.Perm.IsShufflePerm`. -/
theorem isShufflePerm_def (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    IsShufflePerm p q w =
      ((∀ ⦃i j : Fin p⦄, i < j → w (Fin.castAdd q i) < w (Fin.castAdd q j)) ∧
      (∀ ⦃i j : Fin q⦄, i < j → w (Fin.natAdd p i) < w (Fin.natAdd p j))) := by rfl

@[simp, grind =] theorem isShufflePerm_iff {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} :
    IsShufflePerm p q w ↔
      (∀ ⦃i j : Fin p⦄, i < j → w (Fin.castAdd q i) < w (Fin.castAdd q j)) ∧
      (∀ ⦃i j : Fin q⦄, i < j → w (Fin.natAdd p i) < w (Fin.natAdd p j)) := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsShufflePerm`. -/
instance instDecidablePredIsShufflePerm (p q : ℕ) : DecidablePred (IsShufflePerm p q) :=
  fun _ ↦ decidable_of_iff' _ isShufflePerm_iff

/-- The identity equivalence `Equiv.refl (Fin (p + q))` is a `(p, q)`-shuffle. -/
theorem isShufflePerm_refl (p q : ℕ) : IsShufflePerm p q (Equiv.refl (Fin (p + q))) :=
  ⟨fun _ _ h ↦ (Fin.castAddOrderEmb q).strictMono h,
   fun _ _ h ↦ (Fin.natAddOrderEmb p).strictMono h⟩

/-- The unit permutation `1 : Equiv.Perm (Fin (p + q))` is a `(p, q)`-shuffle. -/
theorem isShufflePerm_one (p q : ℕ) : IsShufflePerm p q 1 := isShufflePerm_refl p q

private lemma eq_one_of_strictMono {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : StrictMono w) :
    w = 1 := by
  have huniq : hw.orderIsoOfSurjective w w.surjective = OrderIso.refl (Fin n) :=
    Subsingleton.elim _ _
  ext i; exact congrArg (fun e : Fin n ≃o Fin n ↦ (e i).val) huniq

/-- A `(0, q)`-shuffle is necessarily the identity permutation `1`. -/
theorem isShufflePerm_zero_left {q : ℕ} {w : Equiv.Perm (Fin (0 + q))} :
    IsShufflePerm 0 q w ↔ w = 1 := by
  refine ⟨fun hw ↦ eq_one_of_strictMono fun a b hab ↦ ?_, fun h ↦ h ▸ isShufflePerm_one 0 q⟩
  have ha : Fin.natAdd 0 (⟨a.val, by omega⟩ : Fin q) = a := by ext; simp
  have hb : Fin.natAdd 0 (⟨b.val, by omega⟩ : Fin q) = b := by ext; simp
  rw [← ha, ← hb]; exact hw.2 (show (⟨a.val, _⟩ : Fin q) < ⟨b.val, _⟩ from hab)

/-- A `(p, 0)`-shuffle is necessarily the identity permutation `1`. -/
theorem isShufflePerm_zero_right {p : ℕ} {w : Equiv.Perm (Fin (p + 0))} :
    IsShufflePerm p 0 w ↔ w = 1 :=
  ⟨fun hw ↦ eq_one_of_strictMono fun _ _ hab ↦ hw.1 hab, fun h ↦ h ▸ isShufflePerm_one p 0⟩

/-- The finite set of `(p, q)`-shuffles in `Equiv.Perm (Fin (p + q))`. -/
def shufflesFinset (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter (IsShufflePerm p q)

/-- Definitional expansion of `Equiv.Perm.shufflesFinset`. -/
theorem shufflesFinset_def (p q : ℕ) :
    shufflesFinset p q = Finset.univ.filter (IsShufflePerm p q) := by rfl

@[simp, grind =] theorem mem_shufflesFinset {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} :
    w ∈ shufflesFinset p q ↔ IsShufflePerm p q w := by
  rw [shufflesFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ w)]

@[simp, grind =] theorem shufflesFinset_zero_left (q : ℕ) : shufflesFinset 0 q = {1} := by
  ext w; rw [mem_shufflesFinset, isShufflePerm_zero_left, Finset.mem_singleton]

@[simp, grind =] theorem shufflesFinset_zero_right (p : ℕ) : shufflesFinset p 0 = {1} := by
  ext w; rw [mem_shufflesFinset, isShufflePerm_zero_right, Finset.mem_singleton]

private lemma shufflePerm_castAdd {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p)
    (i : Fin p) : S.shufflePerm (Fin.castAdd q i) = S.orderEmbOfFin hS i := by
  have hcast : Fin.cast (by rw [Finset.card_add_card_compl, Fintype.card_fin])
      (Fin.castAdd Sᶜ.card (i.cast hS.symm)) = Fin.castAdd q i := by ext; rfl
  rw [← hcast, Finset.shufflePerm_cast_castAdd]
  have hfun : (fun k : Fin p ↦ S.orderEmbOfFin rfl (k.cast hS.symm)) = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique hS (fun k ↦ Finset.orderEmbOfFin_mem S rfl _)
      fun _ _ h ↦ (S.orderEmbOfFin rfl).strictMono h
  exact congrFun hfun i

private lemma shufflePerm_natAdd {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = p)
    (j : Fin q) : S.shufflePerm (Fin.natAdd p j) =
      Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) j := by
  have hSc : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hcast : Fin.cast (by rw [Finset.card_add_card_compl, Fintype.card_fin])
      (Fin.natAdd S.card (j.cast hSc.symm)) = Fin.natAdd p j := by ext; simp [hS]
  rw [← hcast, Finset.shufflePerm_cast_natAdd]
  have hfun : (fun k : Fin q ↦ Sᶜ.orderEmbOfFin rfl (k.cast hSc.symm)) = Sᶜ.orderEmbOfFin hSc :=
    Finset.orderEmbOfFin_unique hSc (fun k ↦ Finset.orderEmbOfFin_mem Sᶜ rfl _)
      fun _ _ h ↦ (Sᶜ.orderEmbOfFin rfl).strictMono h
  exact congrFun hfun j

private lemma isShufflePerm_shufflePerm {p q : ℕ} (S : Finset (Fin (p + q)))
    (hS : S.card = p) : IsShufflePerm p q S.shufflePerm :=
  ⟨fun i₁ i₂ h ↦ (Finset.shufflePerm_lt_shufflePerm_iff S
      (by rw [hS, Fin.val_castAdd, Fin.val_castAdd]; exact iff_of_true i₁.isLt i₂.isLt)).mpr
      ((Fin.castAddOrderEmb q).strictMono h),
   fun _ _ h ↦ (Finset.shufflePerm_lt_shufflePerm_iff S
      (by rw [hS, Fin.val_natAdd, Fin.val_natAdd]; omega)).mpr
      ((Fin.natAddOrderEmb p).strictMono h)⟩

private lemma card_image_castAdd {p q : ℕ} (w : Equiv.Perm (Fin (p + q))) :
    (Finset.univ.image (fun i : Fin p ↦ w (Fin.castAdd q i))).card = p := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castAdd_injective p q (w.injective h)),
    Finset.card_univ, Fintype.card_fin]

private lemma image_castAdd_shufflePerm {p q : ℕ} (S : Finset (Fin (p + q)))
    (hS : S.card = p) :
    Finset.univ.image (fun i : Fin p ↦ S.shufflePerm (Fin.castAdd q i)) = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hS, card_image_castAdd])
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.shufflePerm_apply_mem_iff, hS, Fin.val_castAdd]; exact i.isLt

private lemma eq_shufflePerm_of_isShufflePerm {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : IsShufflePerm p q w) :
    w = (Finset.univ.image (fun i : Fin p ↦ w (Fin.castAdd q i))).shufflePerm := by
  set S := Finset.univ.image (fun i : Fin p ↦ w (Fin.castAdd q i))
  have hS : S.card = p := card_image_castAdd w
  have hSc : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hL : (fun i : Fin p ↦ w (Fin.castAdd q i)) = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique hS
      (fun i ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) fun _ _ h ↦ hw.1 h
  have hR : (fun j : Fin q ↦ w (Fin.natAdd p j)) = Sᶜ.orderEmbOfFin hSc :=
    Finset.orderEmbOfFin_unique hSc (fun j ↦ by
      rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨i, _, hij⟩
      have hval := congrArg Fin.val (w.injective hij)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega) fun _ _ h ↦ hw.2 h
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · rw [shufflePerm_castAdd S hS, ← congrFun hL i]
  · rw [shufflePerm_natAdd S hS, ← congrFun hR j]

/-- The number of `(p, q)`-shuffles is `(p + q).choose p`. -/
theorem card_shufflesFinset (p q : ℕ) : (shufflesFinset p q).card = (p + q).choose p := by
  rw [Finset.card_bij (t := (Finset.univ : Finset (Fin (p + q))).powersetCard p)
    (fun w _ ↦ Finset.univ.image (fun i : Fin p ↦ w (Fin.castAdd q i)))
    (fun w _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_image_castAdd w⟩)
    (fun w₁ hw₁ w₂ hw₂ hEq ↦ by
      rw [eq_shufflePerm_of_isShufflePerm (mem_shufflesFinset.mp hw₁),
        eq_shufflePerm_of_isShufflePerm (mem_shufflesFinset.mp hw₂), hEq])
    (fun S hS ↦ ⟨S.shufflePerm,
      mem_shufflesFinset.mpr (isShufflePerm_shufflePerm S (Finset.mem_powersetCard.mp hS).2),
      image_castAdd_shufflePerm S (Finset.mem_powersetCard.mp hS).2⟩),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Ordinal concatenation `ρ × σ` of `ρ : Equiv.Perm (Fin p)` and `σ : Equiv.Perm (Fin q)` on
`Fin (p + q)`, acting as `ρ` on the first `p` indices and shifted `σ` on the last `q` indices. -/
def concatPerm {p q : ℕ} (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr ρ σ).trans finSumFinEquiv)

/-- Definitional expansion of `Equiv.Perm.concatPerm`. -/
theorem concatPerm_def {p q : ℕ} (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) :
    concatPerm ρ σ = finSumFinEquiv.symm.trans ((Equiv.sumCongr ρ σ).trans finSumFinEquiv) := by
  rfl

@[simp, grind =] theorem concatPerm_castAdd {p q : ℕ} (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) (i : Fin p) :
    concatPerm ρ σ (Fin.castAdd q i) = Fin.castAdd q (ρ i) := by simp [concatPerm_def]

@[simp, grind =] theorem concatPerm_natAdd {p q : ℕ} (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) (j : Fin q) :
    concatPerm ρ σ (Fin.natAdd p j) = Fin.natAdd p (σ j) := by simp [concatPerm_def]

@[simp, grind =] theorem concatPerm_one_one (p q : ℕ) :
    concatPerm (1 : Equiv.Perm (Fin p)) (1 : Equiv.Perm (Fin q)) = 1 := by
  ext x; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x

@[simp, grind =] theorem concatPerm_mul {p q : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin p))
    (σ₁ σ₂ : Equiv.Perm (Fin q)) :
    concatPerm (ρ₁ * ρ₂) (σ₁ * σ₂) = concatPerm ρ₁ σ₁ * concatPerm ρ₂ σ₂ := by
  ext x; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x

@[simp, grind =] theorem concatPerm_inv {p q : ℕ} (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) : (concatPerm ρ σ)⁻¹ = concatPerm ρ⁻¹ σ⁻¹ := by
  apply mul_left_cancel (a := concatPerm ρ σ)
  rw [mul_inv_cancel, ← concatPerm_mul, mul_inv_cancel, mul_inv_cancel, concatPerm_one_one]

@[simp, grind =] theorem concatPerm_inj {p q : ℕ} {ρ₁ ρ₂ : Equiv.Perm (Fin p)}
    {σ₁ σ₂ : Equiv.Perm (Fin q)} : concatPerm ρ₁ σ₁ = concatPerm ρ₂ σ₂ ↔ ρ₁ = ρ₂ ∧ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · ext i; simpa [Fin.val_castAdd] using
      congrArg (fun f : Equiv.Perm (Fin (p + q)) ↦ (f (Fin.castAdd q i)).val) h
  · ext j; simpa [Fin.val_natAdd] using
      congrArg (fun f : Equiv.Perm (Fin (p + q)) ↦ (f (Fin.natAdd p j)).val) h

/-! ### 2. Unique shuffle-concatenation decomposition -/

private def preimageInitFinset (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q)) :=
  Finset.univ.image (fun i : Fin p ↦ τ⁻¹ (Fin.castAdd q i))

private lemma card_preimageInitFinset (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    (preimageInitFinset p q τ).card = p := by
  rw [preimageInitFinset, Finset.card_image_of_injective _
    (fun _ _ h ↦ Fin.castAdd_injective p q (τ⁻¹.injective h)), Finset.card_univ, Fintype.card_fin]

private lemma mem_preimageInitFinset_iff {p q : ℕ} {τ : Equiv.Perm (Fin (p + q))}
    {x : Fin (p + q)} : x ∈ preimageInitFinset p q τ ↔ (τ x).val < p := by
  simp only [preimageInitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨i, rfl⟩; simp [i.isLt], fun hx ↦ ⟨⟨(τ x).val, hx⟩, ?_⟩⟩
  rw [show Fin.castAdd q ⟨(τ x).val, hx⟩ = τ x from rfl]; exact τ.symm_apply_apply x

/-- The `(p, q)`-shuffle `w` in the unique factorization `τ = concatPerm τ₁ τ₂ * w⁻¹`. -/
def shuffleSplitShuffle (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    Equiv.Perm (Fin (p + q)) :=
  (preimageInitFinset p q τ).shufflePerm

/-- `Equiv.Perm.shuffleSplitShuffle p q τ` is a `(p, q)`-shuffle. -/
theorem isShufflePerm_shuffleSplitShuffle (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    IsShufflePerm p q (shuffleSplitShuffle p q τ) :=
  isShufflePerm_shufflePerm _ (card_preimageInitFinset p q τ)

/-- `Equiv.Perm.shuffleSplitShuffle p q τ` belongs to `Equiv.Perm.shufflesFinset p q`. -/
theorem shuffleSplitShuffle_mem (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    shuffleSplitShuffle p q τ ∈ shufflesFinset p q :=
  mem_shufflesFinset.mpr (isShufflePerm_shuffleSplitShuffle p q τ)

private lemma apply_shuffleSplitShuffle_castAdd_lt (p q : ℕ) (τ : Equiv.Perm (Fin (p + q)))
    (i : Fin p) : (τ (shuffleSplitShuffle p q τ (Fin.castAdd q i))).val < p := by
  rw [← mem_preimageInitFinset_iff, shuffleSplitShuffle, Finset.shufflePerm_apply_mem_iff,
    card_preimageInitFinset, Fin.val_castAdd]
  exact i.isLt

private lemma le_apply_shuffleSplitShuffle_natAdd (p q : ℕ) (τ : Equiv.Perm (Fin (p + q)))
    (j : Fin q) : p ≤ (τ (shuffleSplitShuffle p q τ (Fin.natAdd p j))).val := by
  rw [← not_lt, ← mem_preimageInitFinset_iff, shuffleSplitShuffle, Finset.shufflePerm_apply_mem_iff,
    card_preimageInitFinset, Fin.val_natAdd]
  omega

/-- Left factor `τ₁ : Equiv.Perm (Fin p)` in the unique factorization
`τ = concatPerm τ₁ τ₂ * w⁻¹` (`w ∈ shufflesFinset p q`). -/
noncomputable def shuffleSplitLeft (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    Equiv.Perm (Fin p) :=
  Equiv.ofBijective (fun i ↦ ⟨(τ (shuffleSplitShuffle p q τ (Fin.castAdd q i))).val,
      apply_shuffleSplitShuffle_castAdd_lt p q τ i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ Fin.castAdd_injective p q
      ((shuffleSplitShuffle p q τ).injective (τ.injective (Fin.ext (Fin.mk.inj h)))))

/-- Right factor `τ₂ : Equiv.Perm (Fin q)` in the unique factorization
`τ = concatPerm τ₁ τ₂ * w⁻¹` (`w ∈ shufflesFinset p q`). -/
noncomputable def shuffleSplitRight (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    Equiv.Perm (Fin q) :=
  Equiv.ofBijective (fun j ↦ ⟨(τ (shuffleSplitShuffle p q τ (Fin.natAdd p j))).val - p, by
      have := le_apply_shuffleSplitShuffle_natAdd p q τ j
      have := (τ (shuffleSplitShuffle p q τ (Fin.natAdd p j))).isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ by
      have := Fin.mk.inj h; have := le_apply_shuffleSplitShuffle_natAdd p q τ j₁
      have := le_apply_shuffleSplitShuffle_natAdd p q τ j₂
      exact Fin.natAdd_injective q p
        ((shuffleSplitShuffle p q τ).injective (τ.injective (Fin.ext (by omega)))))

/-- Right-multiplied factorization identity
`concatPerm (shuffleSplitLeft p q τ) (shuffleSplitRight p q τ) = τ * shuffleSplitShuffle p q τ`. -/
theorem concatPerm_shuffleSplit (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    concatPerm (shuffleSplitLeft p q τ) (shuffleSplitRight p q τ) =
      τ * shuffleSplitShuffle p q τ := by
  ext x; refine Fin.addCases (fun _ ↦ by simp [shuffleSplitLeft]) (fun j ↦ ?_) x
  have := le_apply_shuffleSplitShuffle_natAdd p q τ j
  simp only [concatPerm_natAdd, Fin.val_natAdd, shuffleSplitRight, ofBijective_apply, mul_apply]
  omega

@[simp, grind =] theorem concatPerm_shuffleSplit_mul_inv (p q : ℕ)
    (τ : Equiv.Perm (Fin (p + q))) :
    concatPerm (shuffleSplitLeft p q τ) (shuffleSplitRight p q τ) *
      (shuffleSplitShuffle p q τ)⁻¹ = τ := by rw [concatPerm_shuffleSplit, mul_inv_cancel_right]

/-- Uniqueness of the `(p, q)`-shuffle-concatenation decomposition: if `w ∈ shufflesFinset p q`
and `concatPerm τ₁ τ₂ * w⁻¹ = τ`, then `(τ₁, τ₂, w)` equals the canonical split of `τ`. -/
theorem eq_shuffleSplit_of_mul_inv {p q : ℕ} {τ : Equiv.Perm (Fin (p + q))}
    {τ₁ : Equiv.Perm (Fin p)} {τ₂ : Equiv.Perm (Fin q)} {w : Equiv.Perm (Fin (p + q))}
    (hw : w ∈ shufflesFinset p q) (hτ : concatPerm τ₁ τ₂ * w⁻¹ = τ) :
    τ₁ = shuffleSplitLeft p q τ ∧ τ₂ = shuffleSplitRight p q τ ∧
      w = shuffleSplitShuffle p q τ := by
  have hmul : concatPerm τ₁ τ₂ = τ * w := by rw [← hτ, inv_mul_cancel_right]
  have hS : Finset.univ.image (fun i : Fin p ↦ w (Fin.castAdd q i)) =
      preimageInitFinset p q τ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [card_preimageInitFinset, card_image_castAdd])
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [mem_preimageInitFinset_iff]
    have hval := congrArg (fun f : Equiv.Perm (Fin (p + q)) ↦ (f (Fin.castAdd q i)).val) hmul
    simp only [concatPerm_castAdd, Fin.val_castAdd, mul_apply] at hval; exact hval ▸ (τ₁ i).isLt
  have hw_eq : w = shuffleSplitShuffle p q τ := by
    rw [eq_shufflePerm_of_isShufflePerm (mem_shufflesFinset.mp hw), shuffleSplitShuffle, hS]
  rw [hw_eq, ← concatPerm_shuffleSplit, concatPerm_inj] at hmul; exact ⟨hmul.1, hmul.2, hw_eq⟩

/-- Existence and uniqueness of the `(p, q)`-shuffle-concatenation factorization
`τ = concatPerm τ₁ τ₂ * w⁻¹` with `w ∈ shufflesFinset p q`. -/
theorem existsUnique_shuffleSplit (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) :
    ∃! t : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) × Equiv.Perm (Fin (p + q)),
      t.2.2 ∈ shufflesFinset p q ∧ concatPerm t.1 t.2.1 * t.2.2⁻¹ = τ :=
  ⟨⟨shuffleSplitLeft p q τ, shuffleSplitRight p q τ, shuffleSplitShuffle p q τ⟩,
    ⟨shuffleSplitShuffle_mem p q τ, concatPerm_shuffleSplit_mul_inv p q τ⟩,
    fun ⟨_, _, _⟩ ⟨hw, hτ⟩ ↦ by obtain ⟨rfl, rfl, rfl⟩ := eq_shuffleSplit_of_mul_inv hw hτ; rfl⟩

@[grind =] theorem shuffleSplitLeft_mul_inv {p q : ℕ} (τ₁ : Equiv.Perm (Fin p))
    (τ₂ : Equiv.Perm (Fin q)) {w : Equiv.Perm (Fin (p + q))} (hw : IsShufflePerm p q w) :
    shuffleSplitLeft p q (concatPerm τ₁ τ₂ * w⁻¹) = τ₁ :=
  (eq_shuffleSplit_of_mul_inv (mem_shufflesFinset.mpr hw) rfl).1.symm

@[grind =] theorem shuffleSplitRight_mul_inv {p q : ℕ} (τ₁ : Equiv.Perm (Fin p))
    (τ₂ : Equiv.Perm (Fin q)) {w : Equiv.Perm (Fin (p + q))} (hw : IsShufflePerm p q w) :
    shuffleSplitRight p q (concatPerm τ₁ τ₂ * w⁻¹) = τ₂ :=
  (eq_shuffleSplit_of_mul_inv (mem_shufflesFinset.mpr hw) rfl).2.1.symm

@[grind =] theorem shuffleSplitShuffle_mul_inv {p q : ℕ} (τ₁ : Equiv.Perm (Fin p))
    (τ₂ : Equiv.Perm (Fin q)) {w : Equiv.Perm (Fin (p + q))} (hw : IsShufflePerm p q w) :
    shuffleSplitShuffle p q (concatPerm τ₁ τ₂ * w⁻¹) = w :=
  (eq_shuffleSplit_of_mul_inv (mem_shufflesFinset.mpr hw) rfl).2.2.symm

@[simp, grind =] theorem shuffleSplitLeft_zero_left (q : ℕ) (τ : Equiv.Perm (Fin (0 + q))) :
    shuffleSplitLeft 0 q τ = 1 := Subsingleton.elim _ _

@[simp, grind =] theorem shuffleSplitRight_zero_left (q : ℕ) (τ : Equiv.Perm (Fin (0 + q))) :
    shuffleSplitRight 0 q τ = (finCongr (Nat.zero_add q)).permCongr τ := by
  refine (eq_shuffleSplit_of_mul_inv (mem_shufflesFinset.mpr (isShufflePerm_one 0 q))
    (τ₁ := 1) ?_).2.1.symm
  ext x; refine Fin.addCases (fun i ↦ Fin.elim0 i) (fun j ↦ ?_) x
  simp only [inv_one, mul_one, concatPerm_natAdd, Fin.val_natAdd, Nat.zero_add,
    Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
  exact congrArg (fun y : Fin (0 + q) ↦ (τ y).val) (by ext; simp)

@[simp, grind =] theorem shuffleSplitLeft_zero_right (p : ℕ) (τ : Equiv.Perm (Fin (p + 0))) :
    shuffleSplitLeft p 0 τ = τ := by
  refine (eq_shuffleSplit_of_mul_inv (mem_shufflesFinset.mpr (isShufflePerm_one p 0))
    (τ₂ := 1) ?_).1.symm
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) x
  simp only [inv_one, mul_one, concatPerm_castAdd, Fin.val_castAdd]
  exact congrArg (fun y : Fin (p + 0) ↦ (τ y).val) (by ext; simp)

@[simp, grind =] theorem shuffleSplitRight_zero_right (p : ℕ) (τ : Equiv.Perm (Fin (p + 0))) :
    shuffleSplitRight p 0 τ = 1 := Subsingleton.elim _ _

/-! ### 3. Three-block shuffles and spliced four-block shuffles -/

private lemma strictMono_of_comp {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Preorder γ]
    {g : β → γ} {f : α → β} (hg : StrictMono g) (hf : Function.Injective f)
    (hgf : StrictMono (g ∘ f)) : StrictMono f := fun _ _ hab ↦ by
  by_contra! hle; rcases eq_or_lt_of_le hle with heq | hlt
  · exact hab.ne (hf heq.symm)
  · exact lt_asymm (hgf hab) (hg hlt)

/-- A permutation `w : Equiv.Perm (Fin (p + q + r))` is a `(p, q, r)`-shuffle if it is strictly
increasing separately on the three contiguous blocks of sizes `p`, `q`, and `r`. -/
def IsShufflePermThree (p q r : ℕ) (w : Equiv.Perm (Fin (p + q + r))) : Prop :=
  (∀ ⦃i₁ i₂ : Fin p⦄, i₁ < i₂ →
    w (Fin.castAdd r (Fin.castAdd q i₁)) < w (Fin.castAdd r (Fin.castAdd q i₂))) ∧
  (∀ ⦃j₁ j₂ : Fin q⦄, j₁ < j₂ →
    w (Fin.castAdd r (Fin.natAdd p j₁)) < w (Fin.castAdd r (Fin.natAdd p j₂))) ∧
  (∀ ⦃k₁ k₂ : Fin r⦄, k₁ < k₂ → w (Fin.natAdd (p + q) k₁) < w (Fin.natAdd (p + q) k₂))

/-- Definitional expansion of `Equiv.Perm.IsShufflePermThree`. -/
theorem isShufflePermThree_def (p q r : ℕ) (w : Equiv.Perm (Fin (p + q + r))) :
    IsShufflePermThree p q r w =
      ((∀ ⦃i₁ i₂ : Fin p⦄, i₁ < i₂ →
        w (Fin.castAdd r (Fin.castAdd q i₁)) < w (Fin.castAdd r (Fin.castAdd q i₂))) ∧
      (∀ ⦃j₁ j₂ : Fin q⦄, j₁ < j₂ →
        w (Fin.castAdd r (Fin.natAdd p j₁)) < w (Fin.castAdd r (Fin.natAdd p j₂))) ∧
      (∀ ⦃k₁ k₂ : Fin r⦄, k₁ < k₂ →
        w (Fin.natAdd (p + q) k₁) < w (Fin.natAdd (p + q) k₂))) := by rfl

@[simp, grind =] theorem isShufflePermThree_iff {p q r : ℕ}
    {w : Equiv.Perm (Fin (p + q + r))} :
    IsShufflePermThree p q r w ↔
      (∀ ⦃i₁ i₂ : Fin p⦄, i₁ < i₂ →
        w (Fin.castAdd r (Fin.castAdd q i₁)) < w (Fin.castAdd r (Fin.castAdd q i₂))) ∧
      (∀ ⦃j₁ j₂ : Fin q⦄, j₁ < j₂ →
        w (Fin.castAdd r (Fin.natAdd p j₁)) < w (Fin.castAdd r (Fin.natAdd p j₂))) ∧
      (∀ ⦃k₁ k₂ : Fin r⦄, k₁ < k₂ →
        w (Fin.natAdd (p + q) k₁) < w (Fin.natAdd (p + q) k₂)) := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsShufflePermThree`. -/
instance instDecidablePredIsShufflePermThree (p q r : ℕ) :
    DecidablePred (IsShufflePermThree p q r) :=
  fun _ ↦ decidable_of_iff' _ isShufflePermThree_iff

private lemma finCongr_add_assoc_cast_cast (p q r : ℕ) (i : Fin p) :
    finCongr (add_assoc p q r) (Fin.castAdd r (Fin.castAdd q i)) = Fin.castAdd (q + r) i := by
  ext; rfl

private lemma finCongr_add_assoc_cast_nat (p q r : ℕ) (j : Fin q) :
    finCongr (add_assoc p q r) (Fin.castAdd r (Fin.natAdd p j)) =
      Fin.natAdd p (Fin.castAdd r j) := by ext; rfl

private lemma finCongr_add_assoc_nat (p q r : ℕ) (k : Fin r) :
    finCongr (add_assoc p q r) (Fin.natAdd (p + q) k) = Fin.natAdd p (Fin.natAdd q k) := by
  ext; exact add_assoc p q k.val

/-- The finite set of `(p, q, r)`-shuffles in `Equiv.Perm (Fin (p + q + r))`. -/
def shufflesThreeFinset (p q r : ℕ) : Finset (Equiv.Perm (Fin (p + q + r))) :=
  Finset.univ.filter (IsShufflePermThree p q r)

/-- Definitional expansion of `Equiv.Perm.shufflesThreeFinset`. -/
theorem shufflesThreeFinset_def (p q r : ℕ) :
    shufflesThreeFinset p q r = Finset.univ.filter (IsShufflePermThree p q r) := by rfl

@[simp, grind =] theorem mem_shufflesThreeFinset {p q r : ℕ}
    {w : Equiv.Perm (Fin (p + q + r))} :
    w ∈ shufflesThreeFinset p q r ↔ IsShufflePermThree p q r w := by
  rw [shufflesThreeFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ w)]

/-- Associativity of ordinal concatenation `concatPerm` along `finCongr (add_assoc p q r)`. -/
theorem concatPerm_assoc {p q r : ℕ} (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q))
    (τ : Equiv.Perm (Fin r)) :
    (finCongr (add_assoc p q r)).permCongr (concatPerm (concatPerm ρ σ) τ) =
      concatPerm ρ (concatPerm σ τ) := by
  let e := finCongr (add_assoc p q r)
  have hcomm (x : Fin (p + q + r)) :
      e (concatPerm (concatPerm ρ σ) τ x) = concatPerm ρ (concatPerm σ τ) (e x) := by
    refine Fin.addCases (Fin.addCases
      (fun i ↦ by
        rw [concatPerm_castAdd, concatPerm_castAdd, finCongr_add_assoc_cast_cast,
          finCongr_add_assoc_cast_cast, concatPerm_castAdd])
      (fun j ↦ by
        rw [concatPerm_castAdd, concatPerm_natAdd, finCongr_add_assoc_cast_nat,
          finCongr_add_assoc_cast_nat, concatPerm_natAdd, concatPerm_castAdd]))
      (fun k ↦ by
        rw [concatPerm_natAdd, finCongr_add_assoc_nat, finCongr_add_assoc_nat, concatPerm_natAdd,
          concatPerm_natAdd]) x
  ext y; change (e (concatPerm (concatPerm ρ σ) τ (e.symm y))).val = _
  rw [hcomm, e.apply_symm_apply]

/-- Left-associated composition `β * concatPerm α 1` of a `(p, q)`-shuffle `α` and a
`(p + q, r)`-shuffle `β` is a `(p, q, r)`-shuffle. -/
theorem isShufflePermThree_left {p q r : ℕ} {α : Equiv.Perm (Fin (p + q))}
    {β : Equiv.Perm (Fin (p + q + r))} (hα : IsShufflePerm p q α)
    (hβ : IsShufflePerm (p + q) r β) : IsShufflePermThree p q r (β * concatPerm α 1) :=
  ⟨fun _ _ h ↦ by simpa using hβ.1 (hα.1 h), fun _ _ h ↦ by simpa using hβ.1 (hα.2 h),
   fun _ _ h ↦ by simpa using hβ.2 h⟩

/-- Every `(p, q, r)`-shuffle factors as `β * concatPerm α 1` with `α ∈ shufflesFinset p q` and
`β ∈ shufflesFinset (p + q) r`. -/
theorem exists_shufThree_left {p q r : ℕ} {w : Equiv.Perm (Fin (p + q + r))}
    (hw : IsShufflePermThree p q r w) :
    ∃ α ∈ shufflesFinset p q, ∃ β ∈ shufflesFinset (p + q) r, β * concatPerm α 1 = w := by
  let σ₁ := shuffleSplitLeft (p + q) r w⁻¹; let σ₂ := shuffleSplitRight (p + q) r w⁻¹
  let β := shuffleSplitShuffle (p + q) r w⁻¹
  have hβ : IsShufflePerm (p + q) r β := isShufflePerm_shuffleSplitShuffle (p + q) r w⁻¹
  have hfac : β * concatPerm σ₁⁻¹ σ₂⁻¹ = w := by
    have h := congrArg Inv.inv (concatPerm_shuffleSplit_mul_inv (p + q) r w⁻¹)
    rwa [mul_inv_rev, inv_inv, concatPerm_inv, inv_inv] at h
  have hσ₂ : σ₂⁻¹ = 1 := eq_one_of_strictMono <|
    strictMono_of_comp (fun _ _ h ↦ hβ.2 h) σ₂⁻¹.injective fun _ _ hk ↦ by
      simpa [← hfac] using hw.2.2 hk
  have hσ₁ : IsShufflePerm p q σ₁⁻¹ :=
    ⟨strictMono_of_comp (fun _ _ h ↦ hβ.1 h) (σ₁⁻¹.injective.comp (Fin.castAdd_injective p q))
      fun _ _ hi ↦ by simpa [Function.comp_def, ← hfac] using hw.1 hi,
     strictMono_of_comp (fun _ _ h ↦ hβ.1 h) (σ₁⁻¹.injective.comp (Fin.natAdd_injective q p))
      fun _ _ hj ↦ by simpa [Function.comp_def, ← hfac] using hw.2.1 hj⟩
  exact ⟨σ₁⁻¹, mem_shufflesFinset.mpr hσ₁, β, mem_shufflesFinset.mpr hβ, hσ₂ ▸ hfac⟩

/-- Right-associated composition `(finCongr (add_assoc p q r)).symm.permCongr (δ * concatPerm 1 γ)`
of a `(q, r)`-shuffle `γ` and a `(p, q + r)`-shuffle `δ` is a `(p, q, r)`-shuffle. -/
theorem isShufflePermThree_right {p q r : ℕ} {γ : Equiv.Perm (Fin (q + r))}
    {δ : Equiv.Perm (Fin (p + (q + r)))} (hγ : IsShufflePerm q r γ)
    (hδ : IsShufflePerm p (q + r) δ) :
    IsShufflePermThree p q r
      ((finCongr (add_assoc p q r)).symm.permCongr (δ * concatPerm 1 γ)) := by
  let e := finCongr (add_assoc p q r)
  have hlt {x y : Fin (p + (q + r))} (h : x < y) : e.symm x < e.symm y := h
  refine ⟨fun i₁ i₂ h ↦ ?_, fun j₁ j₂ h ↦ ?_, fun k₁ k₂ h ↦ ?_⟩ <;>
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, mul_apply] <;>
    apply hlt
  · rw [finCongr_add_assoc_cast_cast, finCongr_add_assoc_cast_cast, concatPerm_castAdd,
      concatPerm_castAdd, one_apply]
    exact hδ.1 h
  · rw [finCongr_add_assoc_cast_nat, finCongr_add_assoc_cast_nat, concatPerm_natAdd,
      concatPerm_natAdd]
    exact hδ.2 (hγ.1 h)
  · rw [finCongr_add_assoc_nat, finCongr_add_assoc_nat, concatPerm_natAdd, concatPerm_natAdd]
    exact hδ.2 (hγ.2 h)

/-- Every `(p, q, r)`-shuffle factors as
`(finCongr (add_assoc p q r)).symm.permCongr (δ * concatPerm 1 γ)` with `γ ∈ shufflesFinset q r`
and `δ ∈ shufflesFinset p (q + r)`. -/
theorem exists_shufThree_right {p q r : ℕ} {w : Equiv.Perm (Fin (p + q + r))}
    (hw : IsShufflePermThree p q r w) : ∃ γ ∈ shufflesFinset q r, ∃ δ ∈ shufflesFinset p (q + r),
      (finCongr (add_assoc p q r)).symm.permCongr (δ * concatPerm 1 γ) = w := by
  let e := finCongr (add_assoc p q r); let w' : Equiv.Perm (Fin (p + (q + r))) := e.permCongr w
  have hw'_apply (x : Fin (p + q + r)) : w' (e x) = e (w x) := by simp [w']
  have he_lt {x y : Fin (p + q + r)} (h : w x < w y) : e (w x) < e (w y) := h
  let τ₁ := shuffleSplitLeft p (q + r) w'⁻¹; let τ₂ := shuffleSplitRight p (q + r) w'⁻¹
  let δ := shuffleSplitShuffle p (q + r) w'⁻¹
  have hδ : IsShufflePerm p (q + r) δ := isShufflePerm_shuffleSplitShuffle p (q + r) w'⁻¹
  have hfac : δ * concatPerm τ₁⁻¹ τ₂⁻¹ = w' := by
    have h := congrArg Inv.inv (concatPerm_shuffleSplit_mul_inv p (q + r) w'⁻¹)
    rwa [mul_inv_rev, inv_inv, concatPerm_inv, inv_inv] at h
  have hτ₁ : τ₁⁻¹ = 1 := eq_one_of_strictMono <|
    strictMono_of_comp (fun _ _ h ↦ hδ.1 h) τ₁⁻¹.injective fun i₁ i₂ hi ↦ by
      have hw' : w' (Fin.castAdd (q + r) i₁) < w' (Fin.castAdd (q + r) i₂) := by
        rw [← finCongr_add_assoc_cast_cast, hw'_apply, ← finCongr_add_assoc_cast_cast, hw'_apply]
        exact he_lt (hw.1 hi)
      simpa [Function.comp_def, ← hfac] using hw'
  have hτ₂ : IsShufflePerm q r τ₂⁻¹ :=
    ⟨strictMono_of_comp (fun _ _ h ↦ hδ.2 h) (τ₂⁻¹.injective.comp (Fin.castAdd_injective q r))
      fun j₁ j₂ hj ↦ by
        have hw' : w' (Fin.natAdd p (Fin.castAdd r j₁)) <
            w' (Fin.natAdd p (Fin.castAdd r j₂)) := by
          rw [← finCongr_add_assoc_cast_nat, hw'_apply, ← finCongr_add_assoc_cast_nat, hw'_apply]
          exact he_lt (hw.2.1 hj)
        simpa [Function.comp_def, ← hfac] using hw',
     strictMono_of_comp (fun _ _ h ↦ hδ.2 h) (τ₂⁻¹.injective.comp (Fin.natAdd_injective r q))
      fun k₁ k₂ hk ↦ by
        have hw' : w' (Fin.natAdd p (Fin.natAdd q k₁)) <
            w' (Fin.natAdd p (Fin.natAdd q k₂)) := by
          rw [← finCongr_add_assoc_nat, hw'_apply, ← finCongr_add_assoc_nat, hw'_apply]
          exact he_lt (hw.2.2 hk)
        simpa [Function.comp_def, ← hfac] using hw'⟩
  refine ⟨τ₂⁻¹, mem_shufflesFinset.mpr hτ₂, δ, mem_shufflesFinset.mpr hδ, ?_⟩
  rw [← hτ₁, hfac]; ext x; change (e.symm (w' (e x))).val = (w x).val
  rw [hw'_apply, e.symm_apply_apply]

private def swapMid (p₁ p₂ q₁ q₂ : ℕ) :
    Fin ((p₁ + p₂) + (q₁ + q₂)) ≃ Fin ((p₁ + q₁) + (p₂ + q₂)) :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
    (Equiv.sumSumSumComm (Fin p₁) (Fin p₂) (Fin q₁) (Fin q₂)).trans <|
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

@[simp] private lemma swapMid_cast_cast (p₁ p₂ q₁ q₂ : ℕ) (i₁ : Fin p₁) :
    swapMid p₁ p₂ q₁ q₂ (Fin.castAdd (q₁ + q₂) (Fin.castAdd p₂ i₁)) =
      Fin.castAdd (p₂ + q₂) (Fin.castAdd q₁ i₁) := by simp [swapMid]

@[simp] private lemma swapMid_cast_nat (p₁ p₂ q₁ q₂ : ℕ) (i₂ : Fin p₂) :
    swapMid p₁ p₂ q₁ q₂ (Fin.castAdd (q₁ + q₂) (Fin.natAdd p₁ i₂)) =
      Fin.natAdd (p₁ + q₁) (Fin.castAdd q₂ i₂) := by simp [swapMid]

@[simp] private lemma swapMid_nat_cast (p₁ p₂ q₁ q₂ : ℕ) (j₁ : Fin q₁) :
    swapMid p₁ p₂ q₁ q₂ (Fin.natAdd (p₁ + p₂) (Fin.castAdd q₂ j₁)) =
      Fin.castAdd (p₂ + q₂) (Fin.natAdd p₁ j₁) := by simp [swapMid]

@[simp] private lemma swapMid_nat_nat (p₁ p₂ q₁ q₂ : ℕ) (j₂ : Fin q₂) :
    swapMid p₁ p₂ q₁ q₂ (Fin.natAdd (p₁ + p₂) (Fin.natAdd q₁ j₂)) =
      Fin.natAdd (p₁ + q₁) (Fin.natAdd p₂ j₂) := by simp [swapMid]

private lemma swapMid_symm (p₁ p₂ q₁ q₂ : ℕ) :
    (swapMid p₁ p₂ q₁ q₂).symm = swapMid p₁ q₁ p₂ q₂ :=
  Equiv.ext fun u ↦ (swapMid p₁ p₂ q₁ q₂).symm_apply_eq.mpr <|
    Fin.addCases (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
      (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) u

private def splicePerm {p₁ p₂ q₁ q₂ : ℕ} (α₁ : Equiv.Perm (Fin (p₁ + q₁)))
    (α₂ : Equiv.Perm (Fin (p₂ + q₂))) : Equiv.Perm (Fin ((p₁ + p₂) + (q₁ + q₂))) :=
  (swapMid p₁ p₂ q₁ q₂).trans <|
    (concatPerm α₁ α₂).trans (finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂))

@[simp] private lemma val_splicePerm_cast_cast {p₁ p₂ q₁ q₂ : ℕ}
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) (i₁ : Fin p₁) :
    (splicePerm α₁ α₂ (Fin.castAdd (q₁ + q₂) (Fin.castAdd p₂ i₁))).val =
      (α₁ (Fin.castAdd q₁ i₁)).val := by simp [splicePerm]

@[simp] private lemma val_splicePerm_cast_nat {p₁ p₂ q₁ q₂ : ℕ}
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) (i₂ : Fin p₂) :
    (splicePerm α₁ α₂ (Fin.castAdd (q₁ + q₂) (Fin.natAdd p₁ i₂))).val =
      (p₁ + q₁) + (α₂ (Fin.castAdd q₂ i₂)).val := by simp [splicePerm]

@[simp] private lemma val_splicePerm_nat_cast {p₁ p₂ q₁ q₂ : ℕ}
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) (j₁ : Fin q₁) :
    (splicePerm α₁ α₂ (Fin.natAdd (p₁ + p₂) (Fin.castAdd q₂ j₁))).val =
      (α₁ (Fin.natAdd p₁ j₁)).val := by simp [splicePerm]

@[simp] private lemma val_splicePerm_nat_nat {p₁ p₂ q₁ q₂ : ℕ}
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) (j₂ : Fin q₂) :
    (splicePerm α₁ α₂ (Fin.natAdd (p₁ + p₂) (Fin.natAdd q₁ j₂))).val =
      (p₁ + q₁) + (α₂ (Fin.natAdd p₂ j₂)).val := by simp [splicePerm]

private lemma isShufflePerm_splicePerm {p₁ p₂ q₁ q₂ : ℕ}
    {α₁ : Equiv.Perm (Fin (p₁ + q₁))} {α₂ : Equiv.Perm (Fin (p₂ + q₂))}
    (h₁ : IsShufflePerm p₁ q₁ α₁) (h₂ : IsShufflePerm p₂ q₂ α₂) :
    IsShufflePerm (p₁ + p₂) (q₁ + q₂) (splicePerm α₁ α₂) := by
  constructor
  · intro x y; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) x <;>
      refine Fin.addCases (fun i₁' ↦ ?_) (fun i₂' ↦ ?_) y <;> intro hxy
    · rw [Fin.lt_def, val_splicePerm_cast_cast, val_splicePerm_cast_cast]
      exact h₁.1 (by rw [Fin.lt_def] at hxy ⊢; simpa using hxy)
    · rw [Fin.lt_def, val_splicePerm_cast_cast, val_splicePerm_cast_nat]
      have := (α₁ (Fin.castAdd q₁ i₁)).isLt; omega
    · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy; have := i₁'.isLt; omega
    · rw [Fin.lt_def, val_splicePerm_cast_nat, val_splicePerm_cast_nat]
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hxy
      have : (α₂ (Fin.castAdd q₂ i₂)).val < (α₂ (Fin.castAdd q₂ i₂')).val :=
        h₂.1 (by rw [Fin.lt_def]; omega)
      omega
  · intro x y; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) x <;>
      refine Fin.addCases (fun j₁' ↦ ?_) (fun j₂' ↦ ?_) y <;> intro hxy
    · rw [Fin.lt_def, val_splicePerm_nat_cast, val_splicePerm_nat_cast]
      exact h₁.2 (by rw [Fin.lt_def] at hxy ⊢; simpa using hxy)
    · rw [Fin.lt_def, val_splicePerm_nat_cast, val_splicePerm_nat_nat]
      have := (α₁ (Fin.natAdd p₁ j₁)).isLt; omega
    · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy; have := j₁'.isLt; omega
    · rw [Fin.lt_def, val_splicePerm_nat_nat, val_splicePerm_nat_nat]
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hxy
      have : (α₂ (Fin.natAdd p₂ j₂)).val < (α₂ (Fin.natAdd p₂ j₂')).val :=
        h₂.2 (by rw [Fin.lt_def]; omega)
      omega

private lemma permCongr_splicePerm_mul {p₁ p₂ q₁ q₂ : ℕ}
    (ρ₁ : Equiv.Perm (Fin p₁)) (ρ₂ : Equiv.Perm (Fin p₂))
    (σ₁ : Equiv.Perm (Fin q₁)) (σ₂ : Equiv.Perm (Fin q₂))
    (w₁ : Equiv.Perm (Fin (p₁ + p₂))) (w₂ : Equiv.Perm (Fin (q₁ + q₂)))
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) :
    (finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂)).symm.permCongr
        (splicePerm α₁ α₂ * concatPerm (concatPerm ρ₁ ρ₂ * w₁⁻¹) (concatPerm σ₁ σ₂ * w₂⁻¹)) =
      concatPerm (α₁ * concatPerm ρ₁ σ₁) (α₂ * concatPerm ρ₂ σ₂) * (splicePerm w₁ w₂)⁻¹ := by
  refine eq_mul_inv_of_mul_eq ?_; ext u
  exact Fin.addCases (Fin.addCases (fun _ ↦ by simp [splicePerm]) (fun _ ↦ by simp [splicePerm]))
    (Fin.addCases (fun _ ↦ by simp [splicePerm]) (fun _ ↦ by simp [splicePerm])) u

/-- Four-block spliced permutation `(α₁ × α₂) ∘ χ` on `Fin (p + q)` built from
`α₁ : Equiv.Perm (Fin (p₁ + q₁))` and `α₂ : Equiv.Perm (Fin (p₂ + q₂))` along decompositions
`p₁ + p₂ = p` and `q₁ + q₂ = q`. -/
def spliceShuffle {p₁ p₂ p q₁ q₂ q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) :
    Equiv.Perm (Fin (p + q)) :=
  (finCongr (by omega : (p₁ + p₂) + (q₁ + q₂) = p + q)).permCongr (splicePerm α₁ α₂)

/-- Splicing a `(p₁, q₁)`-shuffle and a `(p₂, q₂)`-shuffle yields a `(p, q)`-shuffle. -/
theorem isShufflePerm_spliceShuffle {p₁ p₂ p q₁ q₂ q : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) {α₁ : Equiv.Perm (Fin (p₁ + q₁))} {α₂ : Equiv.Perm (Fin (p₂ + q₂))}
    (h₁ : IsShufflePerm p₁ q₁ α₁) (h₂ : IsShufflePerm p₂ q₂ α₂) :
    IsShufflePerm p q (spliceShuffle hp hq α₁ α₂) := by
  subst hp; subst hq; simpa [spliceShuffle] using isShufflePerm_splicePerm h₁ h₂

/-- Injectivity of `spliceShuffle hp hq` in the pair `(α₁, α₂)`. -/
theorem spliceShuffle_inj {p₁ p₂ p q₁ q₂ q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    {α₁ α₁' : Equiv.Perm (Fin (p₁ + q₁))} {α₂ α₂' : Equiv.Perm (Fin (p₂ + q₂))}
    (h : spliceShuffle hp hq α₁ α₂ = spliceShuffle hp hq α₁' α₂') : α₁ = α₁' ∧ α₂ = α₂' := by
  subst hp; subst hq
  have hsp : splicePerm α₁ α₂ = splicePerm α₁' α₂' := by simpa [spliceShuffle] using h
  refine concatPerm_inj.mp (Equiv.ext fun u ↦ ?_)
  simpa [splicePerm] using congrArg (fun f : Equiv.Perm _ ↦
    (finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂)).symm (f ((swapMid p₁ p₂ q₁ q₂).symm u))) hsp

/-- Shuffle-concatenation splitting of a spliced shuffle product
`spliceShuffle hp hq α₁ α₂ * concatPerm ρ σ` at degree `(p₁ + q₁, p₂ + q₂)`. -/
theorem shuffleSplit_spliceShuffle {p₁ p₂ p q₁ q₂ q : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q))
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂)))
    (hab : (p₁ + q₁) + (p₂ + q₂) = p + q) :
    let τ' := (finCongr hab.symm).permCongr (spliceShuffle hp hq α₁ α₂ * concatPerm ρ σ)
    shuffleSplitLeft (p₁ + q₁) (p₂ + q₂) τ' =
      α₁ * concatPerm (shuffleSplitLeft p₁ p₂ ((finCongr hp.symm).permCongr ρ))
        (shuffleSplitLeft q₁ q₂ ((finCongr hq.symm).permCongr σ)) ∧
    shuffleSplitRight (p₁ + q₁) (p₂ + q₂) τ' =
      α₂ * concatPerm (shuffleSplitRight p₁ p₂ ((finCongr hp.symm).permCongr ρ))
        (shuffleSplitRight q₁ q₂ ((finCongr hq.symm).permCongr σ)) := by
  subst hp; subst hq
  have hperm : (finCongr hab.symm).permCongr (spliceShuffle rfl rfl α₁ α₂ * concatPerm ρ σ) =
      (finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂)).symm.permCongr
        (splicePerm α₁ α₂ * concatPerm
          (concatPerm (shuffleSplitLeft p₁ p₂ ρ) (shuffleSplitRight p₁ p₂ ρ) *
            (shuffleSplitShuffle p₁ p₂ ρ)⁻¹)
          (concatPerm (shuffleSplitLeft q₁ q₂ σ) (shuffleSplitRight q₁ q₂ σ) *
            (shuffleSplitShuffle q₁ q₂ σ)⁻¹)) := by
    rw [concatPerm_shuffleSplit_mul_inv, concatPerm_shuffleSplit_mul_inv]
    ext u; simp [spliceShuffle]
  have hshuf := isShufflePerm_splicePerm (isShufflePerm_shuffleSplitShuffle p₁ p₂ ρ)
    (isShufflePerm_shuffleSplitShuffle q₁ q₂ σ)
  dsimp only; rw [hperm, permCongr_splicePerm_mul]
  have heq1 : (finCongr (rfl : p₁ + p₂ = p₁ + p₂)).permCongr ρ = ρ := by ext; rfl
  have heq2 : (finCongr (rfl : q₁ + q₂ = q₁ + q₂)).permCongr σ = σ := by ext; rfl
  rw [heq1, heq2]; exact ⟨shuffleSplitLeft_mul_inv _ _ hshuf, shuffleSplitRight_mul_inv _ _ hshuf⟩

/-- Number of initial-block indices mapped strictly below `p₁ + q₁` by `spliceShuffle hp hq α₁ α₂`
equals `p₁`. -/
theorem card_lt_spliceShuffle {p₁ p₂ p q₁ q₂ q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (α₁ : Equiv.Perm (Fin (p₁ + q₁))) (α₂ : Equiv.Perm (Fin (p₂ + q₂))) :
    (Finset.univ.filter fun i : Fin p ↦
      (spliceShuffle hp hq α₁ α₂ (Fin.castAdd q i)).val < p₁ + q₁).card = p₁ := by
  subst hp; subst hq
  have hiff (x : Fin (p₁ + p₂)) :
      (spliceShuffle rfl rfl α₁ α₂ (Fin.castAdd (q₁ + q₂) x)).val < p₁ + q₁ ↔ x.val < p₁ := by
    change (splicePerm α₁ α₂ (Fin.castAdd (q₁ + q₂) x)).val < p₁ + q₁ ↔ x.val < p₁
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) x
    · rw [val_splicePerm_cast_cast, Fin.val_castAdd]
      exact ⟨fun _ ↦ i₁.isLt, fun _ ↦ (α₁ (Fin.castAdd q₁ i₁)).isLt⟩
    · rw [val_splicePerm_cast_nat, Fin.val_natAdd]; omega
  have hset : (Finset.univ.filter fun x : Fin (p₁ + p₂) ↦
      (spliceShuffle rfl rfl α₁ α₂ (Fin.castAdd (q₁ + q₂) x)).val < p₁ + q₁) =
      Finset.univ.image (Fin.castAdd p₂) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, by ext; rfl⟩, by rintro ⟨i₁, rfl⟩; exact i₁.isLt⟩
  rw [hset, Finset.card_image_of_injective _ (Fin.castAdd_injective p₁ p₂), Finset.card_univ,
    Fintype.card_fin]

/-- For a strictly increasing map `f : Fin p → ℕ`, `f i < a` iff `i.val` is below the count of
indices `k` with `f k < a`. -/
theorem lt_card_filter_of_strictMono {p : ℕ} {f : Fin p → ℕ} (hf : StrictMono f)
    (a : ℕ) (i : Fin p) :
    f i < a ↔ i.val < (Finset.univ.filter fun k : Fin p ↦ f k < a).card := by
  let F := Finset.univ.filter fun k : Fin p ↦ f k < a; change f i < a ↔ i.val < F.card
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_contra! hle
    have := Finset.card_le_card (s := Finset.Iic i) (t := F) fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_lt (hf.monotone (Finset.mem_Iic.mp hk)) hi⟩
    rw [Fin.card_Iic] at this; omega
  · by_contra! hge
    have := Finset.card_le_card (s := F) (t := Finset.Iio i) fun k hk ↦ Finset.mem_Iio.mpr <| by
      by_contra! hik; exact not_lt_of_ge (hge.trans (hf.monotone hik)) (Finset.mem_filter.mp hk).2
    rw [Fin.card_Iio] at this; omega

/-- Splitting the preimage of `{0, ..., a - 1}` under a permutation `α : Equiv.Perm (Fin (p + q))`
across the left `p` and right `q` blocks sums to `a` whenever `a ≤ p + q`. -/
theorem card_filter_castAdd_add_natAdd {p q a : ℕ} (α : Equiv.Perm (Fin (p + q)))
    (hle : a ≤ p + q) :
    (Finset.univ.filter fun i : Fin p ↦ (α (Fin.castAdd q i)).val < a).card +
      (Finset.univ.filter fun j : Fin q ↦ (α (Fin.natAdd p j)).val < a).card = a := by
  let S := Finset.univ.filter fun x : Fin (p + q) ↦ (α x).val < a
  let SL := (Finset.univ.filter fun i : Fin p ↦ (α (Fin.castAdd q i)).val < a).map
    (Fin.castAddEmb q)
  let SR := (Finset.univ.filter fun j : Fin q ↦ (α (Fin.natAdd p j)).val < a).map
    (Fin.natAddEmb p)
  have hunion : SL ∪ SR = S := by
    ext x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;>
      simp only [SL, SR, S, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    · exact ⟨by rintro (⟨_, hi', hEq⟩ | ⟨_, _, hEq⟩)
                · exact Fin.castAdd_injective p q hEq ▸ hi'
                · have hv := congrArg Fin.val hEq; simp at hv; omega,
        fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
    · exact ⟨by rintro (⟨_, _, hEq⟩ | ⟨_, hj', hEq⟩)
                · have hv := congrArg Fin.val hEq; simp at hv; omega
                · exact Fin.natAdd_injective q p hEq ▸ hj',
        fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
  have hdisj : _root_.Disjoint SL SR := Finset.disjoint_left.mpr fun _ hxL hxR ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxL; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hxR
    have hv := congrArg Fin.val hj; simp at hv; omega
  have hScard : S.card = a := by
    have hbij : S.card = (Finset.univ : Finset (Fin a)).card := Finset.card_bij
      (fun x hx ↦ ⟨(α x).val, (Finset.mem_filter.mp hx).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ α.injective (Fin.ext (Fin.mk.inj h)))
      (fun k _ ↦ ⟨α⁻¹ ⟨k.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [k.isLt]⟩, by ext; simp⟩)
    rwa [Finset.card_univ, Fintype.card_fin] at hbij
  have hcards := Finset.card_union_of_disjoint hdisj
  rw [hunion, hScard, Finset.card_map, Finset.card_map] at hcards; exact hcards.symm

/-- Threshold reconstruction of a `(p, q)`-shuffle `α` as `spliceShuffle hp hq α₁ α₂` with
`α₁ ∈ shufflesFinset p₁ q₁` and `α₂ ∈ shufflesFinset p₂ q₂`. -/
theorem exists_spliceShuffle_of_threshold {p₁ p₂ p q₁ q₂ q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) {α : Equiv.Perm (Fin (p + q))}
    (hα : IsShufflePerm p q α)
    (hL : ∀ i : Fin p, (α (Fin.castAdd q i)).val < p₁ + q₁ ↔ i.val < p₁)
    (hR : ∀ j : Fin q, (α (Fin.natAdd p j)).val < p₁ + q₁ ↔ j.val < q₁) :
    ∃ α₁ ∈ shufflesFinset p₁ q₁, ∃ α₂ ∈ shufflesFinset p₂ q₂,
      spliceShuffle hp hq α₁ α₂ = α := by
  subst hp; subst hq; let e := finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂)
  let π : Equiv.Perm (Fin ((p₁ + q₁) + (p₂ + q₂))) :=
    (swapMid p₁ p₂ q₁ q₂).symm.trans (α.trans e.symm)
  have hπ_init (u : Fin (p₁ + q₁)) : (π (Fin.castAdd (p₂ + q₂) u)).val < p₁ + q₁ := by
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) u
    · change (e.symm (α ((swapMid p₁ p₂ q₁ q₂).symm _))).val < p₁ + q₁
      rw [swapMid_symm, swapMid_cast_cast]; exact (hL _).mpr i₁.isLt
    · change (e.symm (α ((swapMid p₁ p₂ q₁ q₂).symm _))).val < p₁ + q₁
      rw [swapMid_symm, swapMid_cast_nat]; exact (hR _).mpr j₁.isLt
  let α₁ := shuffleSplitLeft (p₁ + q₁) (p₂ + q₂) π
  let α₂ := shuffleSplitRight (p₁ + q₁) (p₂ + q₂) π
  have hw1 : shuffleSplitShuffle (p₁ + q₁) (p₂ + q₂) π = 1 := by
    have hpre : preimageInitFinset (p₁ + q₁) (p₂ + q₂) π = Finset.univ.image
        (fun u : Fin (p₁ + q₁) ↦
          (1 : Equiv.Perm (Fin ((p₁ + q₁) + (p₂ + q₂)))) (Fin.castAdd (p₂ + q₂) u)) := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [card_preimageInitFinset, card_image_castAdd])).symm
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact mem_preimageInitFinset_iff.mpr (hπ_init u)
    rw [shuffleSplitShuffle, hpre, ← eq_shufflePerm_of_isShufflePerm (isShufflePerm_one _ _)]
  have hπ : concatPerm α₁ α₂ = π := by
    have h := concatPerm_shuffleSplit (p₁ + q₁) (p₂ + q₂) π; rwa [hw1, mul_one] at h
  have hsp : splicePerm α₁ α₂ = α := by
    ext x; change (e (concatPerm α₁ α₂ (swapMid p₁ p₂ q₁ q₂ x))).val = (α x).val
    rw [hπ]; simp [π, e]
  have hα' : IsShufflePerm (p₁ + p₂) (q₁ + q₂) (splicePerm α₁ α₂) := hsp.symm ▸ hα
  have hα₁ : IsShufflePerm p₁ q₁ α₁ :=
    ⟨fun i₁ i₁' hi ↦ by
      have h := hα'.1 (show Fin.castAdd p₂ i₁ < Fin.castAdd p₂ i₁' from hi)
      rwa [Fin.lt_def, val_splicePerm_cast_cast, val_splicePerm_cast_cast] at h,
     fun j₁ j₁' hj ↦ by
      have h := hα'.2 (show Fin.castAdd q₂ j₁ < Fin.castAdd q₂ j₁' from hj)
      rwa [Fin.lt_def, val_splicePerm_nat_cast, val_splicePerm_nat_cast] at h⟩
  have hα₂ : IsShufflePerm p₂ q₂ α₂ :=
    ⟨fun i₂ i₂' hi ↦ by
      have h := hα'.1 (show Fin.natAdd p₁ i₂ < Fin.natAdd p₁ i₂' by
        rw [Fin.lt_def] at hi ⊢; simp [hi])
      rw [Fin.lt_def, val_splicePerm_cast_nat, val_splicePerm_cast_nat] at h
      rw [Fin.lt_def]; omega,
     fun j₂ j₂' hj ↦ by
      have h := hα'.2 (show Fin.natAdd q₁ j₂ < Fin.natAdd q₁ j₂' by
        rw [Fin.lt_def] at hj ⊢; simp [hj])
      rw [Fin.lt_def, val_splicePerm_nat_nat, val_splicePerm_nat_nat] at h
      rw [Fin.lt_def]; omega⟩
  refine ⟨α₁, mem_shufflesFinset.mpr hα₁, α₂, mem_shufflesFinset.mpr hα₂, ?_⟩
  ext x; simpa [spliceShuffle] using congrArg (fun f : Equiv.Perm _ ↦ (f x).val) hsp

end Equiv.Perm
