module

public import PaperLib.CategoryTheory.Garside.CyclicSystem
public import PaperLib.CategoryTheory.Garside.Complemented
public import PaperLib.CategoryTheory.Garside.LeftComplemented
public import PaperLib.CategoryTheory.Garside.Family
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Co-Initial RC-Calculus and Co-Terminal LC-Calculus via Opposite Duality

Formalization of Dehornoy's co-initial RC-calculus (`Ω`, `Δ`) and dual co-terminal LC-calculus
(`Ω̃`, `Δ̃`) via opposite-quiver duality (`bulletOp (lstarToBullet lstar)`), permutation invariance
of `omega`/`deltaPath`/`tildeOmega`/`tildeDeltaPath`, finset-LCM realizations `finsetDelta` and
`finsetTildeDelta`, and vertex-cardinal length evaluations (Dehornoy et al., Chapter XIII §2.2).

## Main declarations

* `extendPerm`, `extendStartPerm`, `dropPenult`, `dropSecond`, `moveToEndFun`, `moveToStartFun`,
  `prefixTuple`, `suffixTuple`, `equivFin_inj`, `finset_enum_perm_eq`, `finset_univ_image_equivFin`,
  `IsSomeOnDistinct`, `IsSomeOnDistinctCo`, `isSomeOnDistinct_bulletOp_iff`
* `omega`, `deltaPath`, `deltaPath_length`, `omega_isSome_iff_deltaPath_isSome`,
  `omega_eq_of_deltaPath_init`, `deltaPath_eq_some_of_omega`, `deltaPath_isSome_of_injective`,
  `omega_isSome_of_injective`, `omega_ne_of_snoc`, `omega_perm`, `deltaPath_quotient_perm`,
  `finsetDeltaTarget`, `finsetDelta`, `finsetDelta_eq_of_injective`, `quotientLength_finsetDelta`,
  `finsetDelta_empty`, `isFinsetRightLcm_finsetDelta`
* `costarEquivStarOp`, `costarRevOp`, `tildeOmega`, `tildeOmega_eq_op_omega`, `pathLStar`,
  `tildeDeltaPath`, `tildeDeltaPath_eq_pathUnop_deltaPath`, `tildeDeltaPath_length`,
  `tildeDeltaPath_isSome_of_injective`, `tildeOmega_isSome_of_injective`,
  `tildeDeltaPath_eq_some_of_tildeOmega`, `tildeOmega_perm`, `tildeDeltaPath_quotient_perm`,
  `finsetTildeDeltaSource`, `finsetTildeDelta`, `finsetTildeDelta_eq_of_injective`,
  `quotientLength_finsetTildeDelta`, `finsetTildeDelta_empty`, `isFinsetLeftLcm_finsetTildeDelta`

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

public section

namespace CategoryTheory.Garside

open CategoryTheory Opposite

universe u v

/-! ### Section 0: Finite-Tuple Index Operations and Distinctness Predicates -/

section TupleHelpers
/-- Extend a permutation of `Fin n` to `Fin (n + 1)` by fixing `Fin.last n`. -/
def extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) fun j ↦ (π j).castSucc
  invFun := Fin.lastCases (Fin.last n) fun j ↦ (π.symm j).castSucc
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

theorem extendPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) : (extendPerm π : Fin (n + 1) →
    Fin (n + 1)) = Fin.lastCases (Fin.last n) fun j ↦ (π j).castSucc := by rfl

@[simp, grind =] theorem extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extendPerm π (Fin.last n) = Fin.last n := by simp [extendPerm]

@[simp, grind =] theorem extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    extendPerm π j.castSucc = (π j).castSucc := by simp [extendPerm]

@[simp] theorem extendPerm_one (n : ℕ) : extendPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; induction i using Fin.lastCases <;> simp

theorem extendPerm_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    extendPerm (π₁ * π₂) = extendPerm π₁ * extendPerm π₂ := by
  ext i; induction i using Fin.lastCases <;> simp

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` by fixing `0`. -/
def extendStartPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun j ↦ (π j).succ
  invFun := Fin.cases 0 fun j ↦ (π.symm j).succ
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

theorem extendStartPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) : (extendStartPerm π : Fin (n + 1) →
    Fin (n + 1)) = Fin.cases 0 fun j ↦ (π j).succ := by rfl

@[simp, grind =] theorem extendStartPerm_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extendStartPerm π 0 = 0 := by simp [extendStartPerm]

@[simp, grind =] theorem extendStartPerm_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    extendStartPerm π j.succ = (π j).succ := by simp [extendStartPerm]

/-- Drop the penultimate entry (index `n`) from a tuple on `Fin (n + 2)`. -/
def dropPenult {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) : Fin (n + 1) → α :=
  Fin.removeNth (Fin.castSucc (Fin.last n)) xs

theorem dropPenult_def {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) :
    dropPenult xs = Fin.removeNth (Fin.castSucc (Fin.last n)) xs := by rfl

@[simp, grind =] theorem dropPenult_apply {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α)
    (i : Fin (n + 1)) : dropPenult xs i = xs ((Fin.castSucc (Fin.last n)).succAbove i) := by rfl

theorem dropPenult_last {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) :
    dropPenult xs (Fin.last n) = xs (Fin.last (n + 1)) := by
  rw [dropPenult_apply, Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl

theorem dropPenult_castSucc {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) (j : Fin n) :
    dropPenult xs j.castSucc = xs j.castSucc.castSucc := congrArg xs
  (Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j)))

theorem init_dropPenult {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) :
    Fin.init (dropPenult xs) = Fin.init (Fin.init xs) := funext (dropPenult_castSucc xs)

/-- Drop the second entry (index `1`) from a tuple on `Fin (n + 2)`. -/
def dropSecond {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) : Fin (n + 1) → α :=
  Fin.removeNth (Fin.succ 0) xs

theorem dropSecond_def {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) :
    dropSecond xs = Fin.removeNth (Fin.succ 0) xs := by rfl

@[simp, grind =] theorem dropSecond_apply {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α)
    (i : Fin (n + 1)) : dropSecond xs i = xs ((Fin.succ 0).succAbove i) := by rfl

theorem dropSecond_zero {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) :
    dropSecond xs 0 = xs 0 := by
  rw [dropSecond_apply, Fin.succAbove_of_castSucc_lt (Fin.succ 0) (0 : Fin (n + 1))
    (Fin.lt_def.mpr (Nat.zero_lt_succ 0))]; rfl

theorem dropSecond_succ {α : Sort*} {n : ℕ} (xs : Fin (n + 2) → α) (j : Fin n) :
    dropSecond xs j.succ = xs j.succ.succ :=
  congrArg xs (Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp)))

/-- Move index `i` to `Fin.last n` preserving relative order of remaining entries. -/
def moveToEndFun {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) := Fin.snoc i.succAbove i

theorem moveToEndFun_def {n : ℕ} (i : Fin (n + 1)) :
    moveToEndFun i = Fin.snoc i.succAbove i := by rfl

@[simp, grind =] theorem moveToEndFun_castSucc {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    moveToEndFun i j.castSucc = i.succAbove j := by simp [moveToEndFun]

@[simp, grind =] theorem moveToEndFun_last {n : ℕ} (i : Fin (n + 1)) :
    moveToEndFun i (Fin.last n) = i := by simp [moveToEndFun]

theorem moveToEndFun_injective {n : ℕ} (i : Fin (n + 1)) : Function.Injective (moveToEndFun i) :=
  fun a b h ↦ by
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp only [moveToEndFun_last, moveToEndFun_castSucc] at h
  · rfl
  · exact absurd h.symm (Fin.succAbove_ne i _)
  · exact absurd h (Fin.succAbove_ne i _)
  · exact congrArg Fin.castSucc (Fin.succAbove_right_injective h)

/-- Move index `i` to `0` preserving relative order of remaining entries. -/
def moveToStartFun {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) := Fin.cons i i.succAbove

theorem moveToStartFun_def {n : ℕ} (i : Fin (n + 1)) :
    moveToStartFun i = Fin.cons i i.succAbove := by rfl

@[simp, grind =] theorem moveToStartFun_zero {n : ℕ} (i : Fin (n + 1)) :
    moveToStartFun i 0 = i := by simp [moveToStartFun]

@[simp, grind =] theorem moveToStartFun_succ {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    moveToStartFun i j.succ = i.succAbove j := by simp [moveToStartFun]

theorem moveToStartFun_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (moveToStartFun i) := fun a b h ↦ by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp only [moveToStartFun_zero, moveToStartFun_succ] at h
  · rfl
  · exact absurd h.symm (Fin.succAbove_ne i _)
  · exact absurd h (Fin.succAbove_ne i _)
  · exact congrArg Fin.succ (Fin.succAbove_right_injective h)

/-- Restrict a tuple of length `n` to its prefix of length `k ≤ n`. -/
def prefixTuple {α : Sort*} {n : ℕ} (xs : Fin n → α) (k : ℕ) (hk : k ≤ n) : Fin k → α :=
  fun j ↦ xs (Fin.castLE hk j)

theorem prefixTuple_def {α : Sort*} {n : ℕ} (xs : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    prefixTuple xs k hk = fun j ↦ xs (Fin.castLE hk j) := by rfl

@[simp, grind =] theorem prefixTuple_apply {α : Sort*} {n : ℕ} (xs : Fin n → α) (k : ℕ)
    (hk : k ≤ n) (j : Fin k) : prefixTuple xs k hk j = xs (Fin.castLE hk j) := by rfl

/-- Restrict a tuple of length `n` to its suffix starting at index `k ≤ n`. -/
def suffixTuple {α : Sort*} {n : ℕ} (xs : Fin n → α) (k : ℕ) (hk : k ≤ n) : Fin (n - k) → α :=
  fun j ↦ xs ⟨k + j.val, by omega⟩

theorem suffixTuple_def {α : Sort*} {n : ℕ} (xs : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    suffixTuple xs k hk = fun j ↦ xs ⟨k + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem suffixTuple_apply {α : Sort*} {n : ℕ} (xs : Fin n → α) (k : ℕ)
    (hk : k ≤ n) (j : Fin (n - k)) : suffixTuple xs k hk j = xs ⟨k + j.val, by omega⟩ := by rfl

private lemma perm_eq_extendPerm_of_last {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hl : τ (Fin.last n) = Fin.last n) : ∃ π : Equiv.Perm (Fin n), extendPerm π = τ := by
  have hc : ∀ j : Fin n, τ j.castSucc ≠ Fin.last n :=
    fun j h ↦ Fin.castSucc_ne_last j (τ.injective (h.trans hl.symm))
  have hcS : ∀ j : Fin n, τ.symm j.castSucc ≠ Fin.last n := fun j h ↦
    Fin.castSucc_ne_last j (τ.symm.injective (h.trans (τ.symm_apply_eq.mpr hl.symm).symm))
  refine ⟨⟨fun j ↦ (τ j.castSucc).castPred (hc j), fun j ↦ (τ.symm j.castSucc).castPred (hcS j),
    fun _ ↦ Fin.castSucc_injective _ (by simp), fun _ ↦ Fin.castSucc_injective _ (by simp)⟩,
    Equiv.ext fun i ↦ by induction i using Fin.lastCases <;> simp [hl, Fin.castSucc_castPred]⟩

private lemma perm_factor_swap_last {m : ℕ} (π : Equiv.Perm (Fin (m + 2)))
    (hl : π (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    ∃ σ₁ τ : Equiv.Perm (Fin (m + 2)), σ₁ (Fin.last (m + 1)) = Fin.last (m + 1) ∧
      τ (Fin.last (m + 1)) = Fin.last (m + 1) ∧
      π = σ₁ * Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) * τ := by
  let k₀ := (π (Fin.last (m + 1))).castPred hl; let σ₁ := extendPerm (Equiv.swap k₀ (Fin.last m))
  let sw₀ := Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
  refine ⟨σ₁, sw₀ * σ₁ * π, by simp [σ₁], ?_, ?_⟩
  · change sw₀ (σ₁ (π (Fin.last (m + 1)))) = Fin.last (m + 1); rw [← Fin.castSucc_castPred _ hl]
    change sw₀ (extendPerm _ k₀.castSucc) = _
    rw [extendPerm_castSucc, Equiv.swap_apply_left]; exact Equiv.swap_apply_left _ _
  · have hσ : σ₁ * σ₁ = 1 := by
      dsimp [σ₁]; rw [← extendPerm_mul, Equiv.swap_mul_self, extendPerm_one]
    calc π = σ₁ * (σ₁ * π) := by rw [← mul_assoc, hσ, one_mul]
      _ = σ₁ * (sw₀ * (sw₀ * (σ₁ * π))) := by rw [← mul_assoc sw₀, Equiv.swap_mul_self, one_mul]
      _ = σ₁ * sw₀ * (sw₀ * σ₁ * π) := by simp [mul_assoc]

private lemma extendStartPerm_conj_rev {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin (n + 1), (extendStartPerm π i.rev).rev = extendPerm σ i :=
  ⟨⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ * π * ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩,
    fun i ↦ by induction i using Fin.lastCases <;>
      simp [Fin.rev_last, Fin.rev_castSucc, extendStartPerm_succ, Fin.rev_succ]⟩

theorem equivFin_inj {α : Type*} (I : Finset α) :
    Function.Injective (fun i : Fin I.card ↦ ((Finset.equivFin I).symm i).val) :=
  Subtype.val_injective.comp (Finset.equivFin I).symm.injective

theorem finset_enum_perm_eq {α : Type*} {n : ℕ} {I : Finset α} {xs : Fin n → α}
    (hxs : Function.Injective xs) (himg : ∀ z, z ∈ I ↔ z ∈ Set.range xs) :
    ∃ hn : n = I.card, ∃ π : Equiv.Perm (Fin I.card),
      (fun i ↦ ((Finset.equivFin I).symm (π i)).val) = fun i ↦ xs (Fin.cast hn.symm i) := by
  classical
  have hn : n = I.card := by rw [← (by ext z; simp [himg] : Finset.univ.image xs = I),
    Finset.card_image_of_injective _ hxs, Finset.card_fin]
  subst hn; let e₀ := (Finset.equivFin I).symm
  refine ⟨rfl, Equiv.ofBijective (fun i ↦ e₀.symm ⟨xs i, (himg _).mpr ⟨i, rfl⟩⟩)
    (Finite.injective_iff_bijective.mp fun _ _ hij ↦ hxs (congrArg Subtype.val
      (e₀.symm.injective hij))), funext fun i ↦ congrArg Subtype.val (e₀.apply_symm_apply _)⟩

theorem finset_univ_image_equivFin {α β : Type*} [DecidableEq β] (I : Finset α) (f : α → β) :
    Finset.univ.image (fun i : Fin I.card ↦ f ((Finset.equivFin I).symm i).val) = I.image f := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ((Finset.equivFin I).symm i).property, hi⟩, fun ⟨x, hx, hzx⟩ ↦
    ⟨Finset.equivFin I ⟨x, hx⟩, by
      rwa [congrArg Subtype.val ((Finset.equivFin I).symm_apply_apply ⟨x, hx⟩)]⟩⟩
end TupleHelpers

section Distinctness
variable {V : Type u} [Quiver.{v} V]
/-- `IsSomeOnDistinct star`: `(star x y).isSome` whenever `x ≠ y` in `Quiver.Star a`. -/
def IsSomeOnDistinct (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : Prop :=
  ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), Quiver.Star.mk x ≠ Quiver.Star.mk y → (star x y).isSome

theorem isSomeOnDistinct_def (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) :
    IsSomeOnDistinct star ↔ ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c),
      Quiver.Star.mk x ≠ Quiver.Star.mk y → (star x y).isSome := by rfl

@[simp, grind =] theorem isSomeOnDistinct_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : IsSomeOnDistinct star ↔
    ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c),
      Quiver.Star.mk x ≠ Quiver.Star.mk y → (star x y).isSome := by rfl

/-- `IsSomeOnDistinctCo bullet`: `(bullet x y).isSome` whenever `x ≠ y` in `Quiver.Costar c`. -/
def IsSomeOnDistinctCo (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    Prop := ∀ ⦃a b c : V⦄ (x : a ⟶ c) (y : b ⟶ c),
  Quiver.Costar.mk x ≠ Quiver.Costar.mk y → (bullet x y).isSome

theorem isSomeOnDistinctCo_def
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    IsSomeOnDistinctCo bullet ↔ ∀ ⦃a b c : V⦄ (x : a ⟶ c) (y : b ⟶ c),
      Quiver.Costar.mk x ≠ Quiver.Costar.mk y → (bullet x y).isSome := by rfl

@[simp, grind =] theorem isSomeOnDistinctCo_iff
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    IsSomeOnDistinctCo bullet ↔ ∀ ⦃a b c : V⦄ (x : a ⟶ c) (y : b ⟶ c),
      Quiver.Costar.mk x ≠ Quiver.Costar.mk y → (bullet x y).isSome := by rfl

theorem isSomeOnDistinct_bulletOp_iff
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) :
    IsSomeOnDistinct (bulletOp bullet) ↔ IsSomeOnDistinctCo bullet := by
  constructor <;> intro h a b c x y hne
  · simpa [bulletOp_apply] using h x.op y.op fun heq ↦ hne (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj heq; obtain rfl := Opposite.op_injective h1
      rw [Quiver.Hom.op_inj (eq_of_heq h2)])
  · simpa [bulletOp_apply] using h x.unop y.unop fun heq ↦ hne (by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj heq; obtain rfl := Opposite.unop_injective h1
      rw [Quiver.Hom.unop_inj (eq_of_heq h2)])
end Distinctness

/-! ### Section 1: Co-Initial RC-Calculus (`omega`, `deltaPath`, `finsetDelta`) -/

section RCCalculus
variable {V : Type u} [Quiver.{v} V]
private abbrev qMap (R : HomRel (Paths V)) {a b : V} (p : Quiver.Path a b) :
    (Quotient.functor R).obj ((Paths.of V).obj a) ⟶
      (Quotient.functor R).obj ((Paths.of V).obj b) :=
  (Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)

private lemma qMap_comp (R : HomRel (Paths V)) {a b c : V} (p : Quiver.Path a b)
    (q : Quiver.Path b c) : qMap R (p.comp q) = qMap R p ≫ qMap R q :=
  (Quotient.functor R).map_comp (p : (Paths.of V).obj a ⟶ _) (q : (Paths.of V).obj b ⟶ _)
variable (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))

/-- Dehornoy's co-initial RC-calculus arrow `Ω_{n+1}(x_0, …, x_n)` in `Quiver.Total V`. -/
noncomputable def omega : ∀ {a : V} {n : ℕ}, (Fin (n + 1) → Quiver.Star a) → Option (Quiver.Total V)
  | a, 0, xs => some (Quiver.Total.mk a (xs 0).1 (xs 0).2)
  | _, _ + 1, xs => match omega (Fin.init xs), omega (dropPenult xs) with
    | some t₁, some t₂ => let _ := Classical.propDecidable (t₁.left = t₂.left)
      if h : t₁.left = t₂.left then
        (star t₁.hom (h ▸ t₂.hom)).map fun r ↦ Quiver.Total.mk t₁.right r.1 r.2
      else none
    | _, _ => none

@[simp] theorem omega_zero {a : V} (xs : Fin 1 → Quiver.Star a) :
    omega star xs = some (Quiver.Total.mk a (xs 0).1 (xs 0).2) := by rfl

theorem omega_succ {a : V} {n : ℕ} (xs : Fin (n + 2) → Quiver.Star a) :
    omega star xs = match omega star (Fin.init xs), omega star (dropPenult xs) with
      | some t₁, some t₂ => let _ := Classical.propDecidable (t₁.left = t₂.left)
        if h : t₁.left = t₂.left then
          (star t₁.hom (h ▸ t₂.hom)).map fun r ↦ Quiver.Total.mk t₁.right r.1 r.2
        else none
      | _, _ => none := by rfl

theorem omega_one {a : V} (xs : Fin 2 → Quiver.Star a) :
    omega star xs = (star (xs 0).2 (xs 1).2).map fun r ↦ Quiver.Total.mk (xs 0).1 r.1 r.2 := by
  rw [omega_succ, show Fin.init xs = fun _ ↦ xs 0 from funext fun i ↦ by rw [Fin.eq_zero i]; rfl,
    show dropPenult xs = fun _ ↦ xs 1 from funext fun i ↦ by
      rw [Fin.eq_zero i, show (0 : Fin 1) = Fin.last 0 from rfl, dropPenult_last]; rfl,
    omega_zero, omega_zero]; simp

/-- Path `Δ_n(x_0, …, x_{n-1}) = [Ω_1(x_0) | Ω_2(x_0, x_1) | … | Ω_n(x_0, …, x_{n-1})]` built
iteratively via `pathStar`. -/
def deltaPath [IsWeakRC star] :
    ∀ {a : V} {n : ℕ}, (Fin n → Quiver.Star a) → Option (Quiver.PathStar a)
  | a, 0, _ => some ⟨a, .nil⟩
  | _, _ + 1, xs => (deltaPath (Fin.init xs)).bind fun r₀ ↦
      (pathStar star r₀.2 (xs (Fin.last _)).2.toPath).map fun r₁ ↦ ⟨r₁.1, r₀.2.comp r₁.2⟩

@[simp] theorem deltaPath_zero [IsWeakRC star] (a : V) (xs : Fin 0 → Quiver.Star a) :
    deltaPath star xs = some ⟨a, .nil⟩ := by rfl

theorem deltaPath_succ [IsWeakRC star] {a : V} {n : ℕ} (xs : Fin (n + 1) → Quiver.Star a) :
    deltaPath star xs = (deltaPath star (Fin.init xs)).bind fun r₀ ↦
      (pathStar star r₀.2 (xs (Fin.last n)).2.toPath).map fun r₁ ↦ ⟨r₁.1, r₀.2.comp r₁.2⟩ := by rfl

theorem deltaPath_one [IsWeakRC star] {a : V} (xs : Fin 1 → Quiver.Star a) :
    deltaPath star xs = some ⟨(xs 0).1, (xs 0).2.toPath⟩ := by
  rw [deltaPath_succ]; simp [pathStar_nil_left]

private def singleArrowTotal {u v : V} : Quiver.Path u v → Option (Quiver.Total V)
  | .cons .nil e => some (Quiver.Total.mk u v e) | _ => none

private lemma pathStar_arrow_inv [IsWeakRC star] {a b c : V} {p : Quiver.Path a b}
    {x : a ⟶ c} {r : Quiver.PathStar b} (h : pathStar star p x.toPath = some r) :
    ∃ (w : V) (e : b ⟶ w), r = ⟨w, e.toPath⟩ := by
  rcases r with ⟨v, q⟩; have hl : q.length = 1 := by simpa using pathStar_length star h
  cases q with | nil => simp at hl | cons q' e => cases q' with
    | nil => exact ⟨v, e, rfl⟩ | cons => simp at hl

theorem pathStar_toPath_arrow_eq [IsWeakRC star] {a b c d : V} (x : a ⟶ b) (y : a ⟶ c)
    (e : b ⟶ d) (h : pathStar star x.toPath y.toPath = some ⟨d, e.toPath⟩) :
    star x y = some ⟨d, e⟩ := by
  rw [pathStar_toPath, Option.map_eq_some_iff] at h; obtain ⟨⟨_, _⟩, hs, he⟩ := h
  obtain ⟨rfl, heq⟩ := Sigma.mk.inj he
  obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq heq)); exact hs

theorem deltaPath_succ_some_inv [IsWeakRC star] {a v : V} {n : ℕ}
    {xs : Fin (n + 1) → Quiver.Star a} {p : Quiver.Path a v}
    (hp : deltaPath star xs = some ⟨v, p⟩) : ∃ (u₀ : V) (p₀ : Quiver.Path a u₀) (e : u₀ ⟶ v),
      deltaPath star (Fin.init xs) = some ⟨u₀, p₀⟩ ∧
      pathStar star p₀ (xs (Fin.last n)).2.toPath = some ⟨v, e.toPath⟩ ∧ p = p₀.comp e.toPath := by
  rw [deltaPath_succ] at hp; obtain ⟨⟨u₀, p₀⟩, hΔ₀, hr⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨r, hps, hc⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨_, e, rfl⟩ := pathStar_arrow_inv star hps
  obtain ⟨rfl, hp_eq⟩ := Sigma.mk.inj hc; exact ⟨u₀, p₀, e, hΔ₀, hps, (eq_of_heq hp_eq).symm⟩

theorem deltaPath_length [IsWeakRC star] {a : V} {n : ℕ} {xs : Fin n → Quiver.Star a}
    {v : V} {p : Quiver.Path a v} (h : deltaPath star xs = some ⟨v, p⟩) : p.length = n := by
  induction n generalizing v with
  | zero => rw [deltaPath_zero] at h; cases h; rfl
  | succ _ ih => obtain ⟨_, _, _, hΔ₀, _, rfl⟩ := deltaPath_succ_some_inv star h
                 rw [Quiver.Path.length_comp, ih hΔ₀, Quiver.Path.length_toPath]

private noncomputable def starPairTotal (t₁ t₂ : Option (Quiver.Total V)) :
    Option (Quiver.Total V) :=
  match t₁, t₂ with
  | some s₁, some s₂ => let _ := Classical.propDecidable (s₁.left = s₂.left)
    if h : s₁.left = s₂.left then
      (star s₁.hom (h ▸ s₂.hom)).map fun r ↦ Quiver.Total.mk s₁.right r.1 r.2
    else none
  | _, _ => none

private lemma starPairTotal_mk {u v₁ v₂ : V} (f₁ : u ⟶ v₁) (f₂ : u ⟶ v₂) :
    starPairTotal star (some (Quiver.Total.mk u v₁ f₁)) (some (Quiver.Total.mk u v₂ f₂)) =
      (star f₁ f₂).map fun r ↦ Quiver.Total.mk v₁ r.1 r.2 := by
  dsimp [starPairTotal]; split_ifs <;> first | rfl | exact absurd rfl ‹_›

private lemma omega_eq_bind_deltaPath [IsWeakRC star] {a : V} {n : ℕ}
    (xs : Fin (n + 1) → Quiver.Star a) : omega star xs = (deltaPath star (Fin.init xs)).bind
      fun r₀ ↦ (pathStar star r₀.2 (xs (Fin.last n)).2.toPath).bind
        fun r₁ ↦ singleArrowTotal r₁.2 := by
  induction n with
  | zero => rw [omega_zero, deltaPath_zero, Option.bind_some, pathStar_nil_left]; rfl
  | succ m ih =>
    rw [omega_succ, ih (Fin.init xs), ih (dropPenult xs), init_dropPenult xs, dropPenult_last xs]
    change starPairTotal star _ _ = _; have hmid : Fin.init xs (Fin.last m) = xs _ := rfl
    rw [hmid]; rcases hΔ₀ : deltaPath star (Fin.init (Fin.init xs)) with _ | ⟨u, p₀⟩
    · simp [deltaPath_succ, hΔ₀, starPairTotal]
    · simp only [Option.bind_some]
      rcases h₁ : pathStar star p₀ (xs (Fin.castSucc (Fin.last m))).2.toPath with _ | r₁
      · rw [deltaPath_succ, hΔ₀, Option.bind_some, hmid, h₁]; simp [starPairTotal]
      · obtain ⟨_, e₁, rfl⟩ := pathStar_arrow_inv star h₁; rw [deltaPath_succ, hΔ₀]
        simp only [Option.bind_some]; rw [hmid, h₁, Option.map_some, Option.bind_some,
          pathStar_comp_left]
        rcases h₂ : pathStar star p₀ (xs (Fin.last (m + 1))).2.toPath with _ | r₂
        · simp [starPairTotal, singleArrowTotal]
        · obtain ⟨_, e₂, rfl⟩ := pathStar_arrow_inv star h₂; simp only [Option.bind_some]
          rw [pathStar_toPath]; dsimp only [Quiver.Hom.toPath, singleArrowTotal]
          rw [starPairTotal_mk star e₁ e₂]; cases star e₁ e₂ <;> rfl

theorem omega_isSome_iff_deltaPath_isSome [IsWeakRC star] {a : V} {n : ℕ}
    (xs : Fin (n + 1) → Quiver.Star a) : (omega star xs).isSome ↔ (deltaPath star xs).isSome := by
  rw [omega_eq_bind_deltaPath, deltaPath_succ]
  rcases deltaPath star (Fin.init xs) with _ | ⟨v, p⟩; · simp
  simp only [Option.bind_some]; rcases hps : pathStar star p (xs (Fin.last n)).2.toPath with _ | _
  · simp
  · obtain ⟨_, _, rfl⟩ := pathStar_arrow_inv star hps; rfl

theorem omega_eq_of_deltaPath_init [IsWeakRC star] {a : V} {n : ℕ}
    {xs : Fin (n + 1) → Quiver.Star a} {v : V} {p : Quiver.Path a v}
    (hΔ : deltaPath star (Fin.init xs) = some ⟨v, p⟩) {w : V} (e : v ⟶ w) :
    omega star xs = some (Quiver.Total.mk v w e) ↔
      pathStar star p (xs (Fin.last n)).2.toPath = some ⟨w, e.toPath⟩ := by
  rw [omega_eq_bind_deltaPath, hΔ, Option.bind_some]; dsimp only; constructor <;> intro h
  · rcases hps : pathStar star p (xs (Fin.last n)).2.toPath with _ | r; · simp [hps] at h
    obtain ⟨w', _, rfl⟩ := pathStar_arrow_inv star hps; rw [hps] at h
    dsimp only [Option.bind, Quiver.Hom.toPath, singleArrowTotal] at h
    obtain ⟨_, hw, he⟩ := Quiver.Total.ext_iff.mp (Option.some.inj h); dsimp at hw he
    obtain rfl : w' = w := hw; rw [eq_of_heq he]
  · rw [h]; simp [Quiver.Hom.toPath, singleArrowTotal]

theorem deltaPath_eq_some_of_omega [IsWeakRC star] {a : V} {n : ℕ}
    {xs : Fin (n + 1) → Quiver.Star a} {v : V} {p : Quiver.Path a v}
    (hΔ : deltaPath star (Fin.init xs) = some ⟨v, p⟩) {t : Quiver.Total V}
    (ht : omega star xs = some t) : ∃ e : v ⟶ t.right, t = Quiver.Total.mk v t.right e ∧
      pathStar star p (xs (Fin.last n)).2.toPath = some ⟨t.right, e.toPath⟩ ∧
      deltaPath star xs = some ⟨t.right, p.comp e.toPath⟩ := by
  rcases t with ⟨u, w, e⟩
  have hu : u = v := by
    have ht' := ht; rw [omega_eq_bind_deltaPath, hΔ, Option.bind_some] at ht'; dsimp only at ht'
    rcases hps : pathStar star p (xs (Fin.last n)).2.toPath with _ | r₁; · simp [hps] at ht'
    obtain ⟨_, _, rfl⟩ := pathStar_arrow_inv star hps; rw [hps] at ht'; cases ht'; rfl
  subst hu; have hps' := (omega_eq_of_deltaPath_init star hΔ e).mp ht
  exact ⟨e, rfl, hps', by rw [deltaPath_succ, hΔ, Option.bind_some, hps', Option.map_some]⟩

private lemma pathStar_toPath_inj [IsWeakRC star] [IsLeftInjectiveWeakRC star] :
    ∀ {a b : V} (p : Quiver.Path a b) {c₁ c₂ v₁ v₂ : V} {x : a ⟶ c₁} {y : a ⟶ c₂}
      {e₁ : b ⟶ v₁} {e₂ : b ⟶ v₂}, pathStar star p x.toPath = some ⟨v₁, e₁.toPath⟩ →
      pathStar star p y.toPath = some ⟨v₂, e₂.toPath⟩ →
      Quiver.Star.mk x ≠ Quiver.Star.mk y → Quiver.Star.mk e₁ ≠ Quiver.Star.mk e₂ := by
  intro a b p; induction p with
  | nil => intro _ _ _ _ x y e₁ e₂ hx hy hne; rw [pathStar_nil_left] at hx hy
           obtain ⟨rfl, he₁⟩ := Sigma.mk.inj (Option.some.inj hx)
           obtain ⟨rfl, he₂⟩ := Sigma.mk.inj (Option.some.inj hy)
           obtain rfl := (Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq he₁)).symm
           obtain rfl := (Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq he₂)).symm; exact hne
  | cons p₀ f ih =>
    intro _ _ _ _ x y e₁ e₂ hx hy hne heq
    rw [← Quiver.Path.comp_toPath_eq_cons, pathStar_comp_left] at hx hy
    obtain ⟨_, hpx, hfx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_, hpy, hfy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨_, e₁', rfl⟩ := pathStar_arrow_inv star hpx
    obtain ⟨_, e₂', rfl⟩ := pathStar_arrow_inv star hpy
    obtain ⟨rfl, he'⟩ := Sigma.mk.inj heq; obtain rfl : e₁ = e₂ := eq_of_heq he'
    exact ih hpx hpy hne (IsLeftInjectiveWeakRC.left_inj f
      (pathStar_toPath_arrow_eq star f e₁' e₁ hfx) (pathStar_toPath_arrow_eq star f e₂' e₁ hfy))

private lemma deltaPath_and_pathStar_isSome_aux [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) : ∀ {n : ℕ} {a : V} (ys : Fin n → Quiver.Star a),
      Function.Injective ys → ∃ v p, deltaPath star ys = some ⟨v, p⟩ ∧
        ∀ z : Quiver.Star a, z ∉ Set.range ys → (pathStar star p z.2.toPath).isSome := by
  intro n; induction n with
  | zero => intro a ys _; exact ⟨a, .nil, deltaPath_zero star a ys, fun _ _ ↦ by simp⟩
  | succ m ih =>
    intro a ys hys
    obtain ⟨u, p₀, hΔ₀, hnext⟩ := ih (Fin.init ys) (fun i j h ↦ Fin.castSucc_injective _ (hys h))
    obtain ⟨_, hlast⟩ := Option.isSome_iff_exists.mp
      (hnext _ fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j (hys hj))
    obtain ⟨v, e_last, rfl⟩ := pathStar_arrow_inv star hlast
    refine ⟨v, p₀.comp e_last.toPath,
      by rw [deltaPath_succ, hΔ₀, Option.bind_some, hlast, Option.map_some], fun z hz ↦ ?_⟩
    obtain ⟨_, hqz⟩ := Option.isSome_iff_exists.mp (hnext z fun ⟨j, hj⟩ ↦ hz ⟨j.castSucc, hj⟩)
    obtain ⟨_, e_z, rfl⟩ := pathStar_arrow_inv star hqz
    rw [pathStar_comp_left, hqz, Option.bind_some, pathStar_toPath, Option.isSome_map]
    exact hdef e_last e_z (pathStar_toPath_inj star p₀ hlast hqz fun heq ↦ hz ⟨Fin.last m, heq⟩)

theorem deltaPath_isSome_of_injective [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {a : V} {n : ℕ} {xs : Fin n → Quiver.Star a}
    (hxs : Function.Injective xs) : (deltaPath star xs).isSome :=
  let ⟨_, _, hΔ, _⟩ := deltaPath_and_pathStar_isSome_aux star hdef xs hxs; by simp [hΔ]

theorem omega_isSome_of_injective [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {a : V} {n : ℕ} {xs : Fin (n + 1) → Quiver.Star a}
    (hxs : Function.Injective xs) : (omega star xs).isSome :=
  (omega_isSome_iff_deltaPath_isSome star xs).mpr (deltaPath_isSome_of_injective star hdef hxs)

theorem omega_ne_of_snoc [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {a : V} {n : ℕ} {ys : Fin n → Quiver.Star a}
    (hys : Function.Injective ys) {x y : Quiver.Star a} (hx : x ∉ Set.range ys)
    (hy : y ∉ Set.range ys) (hxy : x ≠ y) : ∃ tx ty : Quiver.Total V,
      omega star (Fin.snoc ys x) = some tx ∧ omega star (Fin.snoc ys y) = some ty ∧
      tx.left = ty.left ∧ tx ≠ ty := by
  obtain ⟨v, p, hΔ, hnext⟩ := deltaPath_and_pathStar_isSome_aux star hdef ys hys
  obtain ⟨_, hqx⟩ := Option.isSome_iff_exists.mp (hnext x hx)
  obtain ⟨wx, ex, rfl⟩ := pathStar_arrow_inv star hqx
  obtain ⟨_, hqy⟩ := Option.isSome_iff_exists.mp (hnext y hy)
  obtain ⟨wy, ey, rfl⟩ := pathStar_arrow_inv star hqy
  have hix : Fin.init (Fin.snoc (α := fun _ ↦ Quiver.Star a) ys x) = ys := funext fun _ ↦ by simp
  have hiy : Fin.init (Fin.snoc (α := fun _ ↦ Quiver.Star a) ys y) = ys := funext fun _ ↦ by simp
  refine ⟨Quiver.Total.mk v wx ex, Quiver.Total.mk v wy ey,
    (omega_eq_of_deltaPath_init star (by rw [hix]; exact hΔ) ex).mpr
      (by rw [Fin.snoc_last]; exact hqx),
    (omega_eq_of_deltaPath_init star (by rw [hiy]; exact hΔ) ey).mpr
      (by rw [Fin.snoc_last]; exact hqy), rfl, fun heq ↦ ?_⟩
  obtain ⟨_, h2, h3⟩ := Quiver.Total.ext_iff.mp heq
  exact pathStar_toPath_inj star p hqx hqy hxy (Sigma.ext h2 h3)

theorem omega_left_eq_of_init [IsWeakRC star] {a : V} {n : ℕ}
    {y₁ y₂ : Fin (n + 1) → Quiver.Star a} (h : Fin.init y₁ = Fin.init y₂)
    {s₁ s₂ : Quiver.Total V} (h₁ : omega star y₁ = some s₁) (h₂ : omega star y₂ = some s₂) :
    s₁.left = s₂.left := by
  have aux : ∀ {y : Fin (n + 1) → Quiver.Star a} {s : Quiver.Total V} {v} {p : Quiver.Path a v},
      deltaPath star (Fin.init y) = some ⟨v, p⟩ → omega star y = some s → s.left = v := by
    intro y s v p hΔ hs; rw [omega_eq_bind_deltaPath, hΔ, Option.bind_some] at hs
    rcases hps : pathStar star p (y (Fin.last n)).2.toPath with _ | r; · simp [hps] at hs
    obtain ⟨_, _, rfl⟩ := pathStar_arrow_inv star hps; rw [hps] at hs; cases hs; rfl
  have h1' := h₁; rw [omega_eq_bind_deltaPath] at h1'
  rcases hΔ : deltaPath star (Fin.init y₁) with _ | ⟨v, p⟩; · simp [hΔ] at h1'
  exact (aux hΔ h₁).trans (aux (h ▸ hΔ) h₂).symm

private lemma starPairTotal_triple [IsWeakRC star] (t₀ t₁ t₂ : Option (Quiver.Total V))
    (h01 : ∀ s₀ ∈ t₀, ∀ s₁ ∈ t₁, s₀.left = s₁.left)
    (h02 : ∀ s₀ ∈ t₀, ∀ s₂ ∈ t₂, s₀.left = s₂.left) :
    starPairTotal star (starPairTotal star t₀ t₁) (starPairTotal star t₀ t₂) =
      starPairTotal star (starPairTotal star t₁ t₀) (starPairTotal star t₁ t₂) := by
  rcases t₀ with _ | ⟨u₀, v₀, e₀⟩; · rcases t₁ <;> rfl
  rcases t₁ with _ | ⟨u₁, v₁, e₁⟩; · rfl
  rcases t₂ with _ | ⟨u₂, v₂, e₂⟩; · simp [starPairTotal]
  obtain rfl : u₀ = u₁ := h01 _ rfl _ rfl; obtain rfl : u₀ = u₂ := h02 _ rfl _ rfl
  simp only [starPairTotal_mk]
  have half : ∀ {b₀ b₁ b₂ : V} (f₀ : u₀ ⟶ b₀) (f₁ : u₀ ⟶ b₁) (f₂ : u₀ ⟶ b₂) (t : Quiver.Total V),
      starPairTotal star ((star f₀ f₁).map fun r ↦ Quiver.Total.mk b₀ r.1 r.2)
          ((star f₀ f₂).map fun r ↦ Quiver.Total.mk b₀ r.1 r.2) = some t →
        starPairTotal star ((star f₁ f₀).map fun r ↦ Quiver.Total.mk b₁ r.1 r.2)
          ((star f₁ f₂).map fun r ↦ Quiver.Total.mk b₁ r.1 r.2) = some t := by
    intro b₀ b₁ b₂ f₀ f₁ f₂ t ht
    rcases h01 : star f₀ f₁ with _ | xy; · simp [starPairTotal, h01] at ht
    rcases h02 : star f₀ f₂ with _ | xz; · simp [starPairTotal, h01, h02] at ht
    rw [h01, h02, Option.map_some, Option.map_some, starPairTotal_mk star xy.2 xz.2] at ht
    obtain ⟨lhs, hlhs, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨yz, yx, rhs, hyz, hyx, hrhs, heq⟩ := IsWeakRC.rc_law h01 h02 hlhs
    rw [hyx, hyz, Option.map_some, Option.map_some, starPairTotal_mk star yx.2 yz.2, hrhs,
      Option.map_some]; exact congrArg some heq.symm
  rcases hL : starPairTotal star ((star e₀ e₁).map fun r ↦ Quiver.Total.mk v₀ r.1 r.2)
      ((star e₀ e₂).map fun r ↦ Quiver.Total.mk v₀ r.1 r.2) with _ | t
  · rcases hR : starPairTotal star ((star e₁ e₀).map fun r ↦ Quiver.Total.mk v₁ r.1 r.2)
        ((star e₁ e₂).map fun r ↦ Quiver.Total.mk v₁ r.1 r.2) with _ | t'
    exacts [hL.trans hR.symm, absurd ((half e₁ e₀ e₂ t' hR).symm.trans hL) (by simp)]
  · exact hL.trans (half e₀ e₁ e₂ t hL).symm

private lemma omega_swap_last_two [IsWeakRC star] {a : V} {m : ℕ}
    (xs : Fin (m + 3) → Quiver.Star a) : omega star (fun i ↦
        xs (extendPerm (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))) i)) =
      omega star xs := by
  let sw := extendPerm (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)))
  let xs' : Fin (m + 3) → Quiver.Star a := fun i ↦ xs (sw i)
  have hne (l : Fin m) : sw l.castSucc.castSucc.castSucc = l.castSucc.castSucc.castSucc := by
    simp [sw, Equiv.swap_apply_of_ne_of_ne
      (Fin.castSucc_injective _ |>.ne (Fin.castSucc_ne_last l)) (Fin.castSucc_ne_last _)]
  have h1 : Fin.init (Fin.init xs') = dropPenult (Fin.init xs) := funext <| Fin.lastCases
    (by rw [dropPenult_last]; simp [xs', sw, Fin.init])
    fun l ↦ by rw [dropPenult_castSucc]; exact congrArg xs (hne l)
  have h2 : dropPenult (Fin.init xs') = Fin.init (Fin.init xs) := funext <| Fin.lastCases
    (by rw [dropPenult_last]; simp [xs', sw, Fin.init])
    fun l ↦ by rw [dropPenult_castSucc]; exact congrArg xs (hne l)
  have h3 : dropPenult (dropPenult xs') = dropPenult (dropPenult xs) := funext <| Fin.lastCases
    (by simp only [dropPenult_last]; simp [xs', sw])
    fun l ↦ by simp only [dropPenult_castSucc]; exact congrArg xs (hne l)
  change omega star xs' = omega star xs
  rw [omega_succ, omega_succ star (Fin.init xs'), omega_succ star (dropPenult xs'), init_dropPenult,
    h1, h2, h3, omega_succ, omega_succ star (Fin.init xs), omega_succ star (dropPenult xs),
    init_dropPenult]
  exact (starPairTotal_triple star _ _ _
    (fun _ h₀ _ h₁ ↦ omega_left_eq_of_init star (init_dropPenult (Fin.init xs)).symm h₀ h₁)
    (fun _ h₀ _ h₂ ↦ omega_left_eq_of_init star (by rw [init_dropPenult, init_dropPenult]) h₀ h₂)
    ).symm

/-- Permutation invariance (`eq:omegapermutation`): `Ω_{n+1}(x_{π(0)}, …, x_{π(n-1)}, x_n) =
Ω_{n+1}(x_0, …, x_{n-1}, x_n)` for any `π : Equiv.Perm (Fin n)`. -/
theorem omega_perm [IsWeakRC star] :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) {a : V} (xs : Fin (n + 1) → Quiver.Star a),
      omega star (fun i ↦ xs (extendPerm π i)) = omega star xs := by
  intro n; induction n with
  | zero => intro π _ _; rw [Subsingleton.elim π 1]; simp
  | succ k ih => cases k with
    | zero => intro π _ _; obtain rfl : π = 1 := Equiv.ext fun i ↦ Fin.ext (by omega); simp
    | succ m =>
      intro π a xs
      have hfix (τ : Equiv.Perm (Fin (m + 2))) (ys : Fin (m + 3) → Quiver.Star a)
          (hlast : τ (Fin.last (m + 1)) = Fin.last (m + 1)) :
          omega star (fun i ↦ ys (extendPerm τ i)) = omega star ys := by
        obtain ⟨τ₀, rfl⟩ := perm_eq_extendPerm_of_last τ hlast
        have hL := omega_succ star (fun i ↦ ys (extendPerm (extendPerm τ₀) i))
        rw [show Fin.init (fun i ↦ ys (extendPerm (extendPerm τ₀) i)) =
            fun j ↦ (Fin.init ys) (extendPerm τ₀ j) from funext fun j ↦ by simp [Fin.init],
          show dropPenult (fun i ↦ ys (extendPerm (extendPerm τ₀) i)) =
            fun j ↦ (dropPenult ys) (extendPerm τ₀ j) from funext <| Fin.lastCases
              (by rw [dropPenult_last]; simp) fun l ↦ by
                simp only [dropPenult_castSucc, extendPerm_castSucc],
          ih τ₀ (Fin.init ys), ih τ₀ (dropPenult ys)] at hL; exact hL
      by_cases hlast : π (Fin.last (m + 1)) = Fin.last (m + 1); · exact hfix π xs hlast
      obtain ⟨σ₁, τ, hσ₁, hτ, hfac⟩ := perm_factor_swap_last π hlast
      let ys' := fun l ↦ xs (extendPerm σ₁ l)
      let zs' := fun j ↦ ys' (extendPerm (Equiv.swap (Fin.castSucc (Fin.last m))
        (Fin.last (m + 1))) j)
      calc omega star (fun i ↦ xs (extendPerm π i)) = omega star (fun i ↦ zs' (extendPerm τ i)) :=
            by congr 1; funext i; rw [hfac, extendPerm_mul, extendPerm_mul]; rfl
        _ = omega star zs' := hfix τ zs' hτ
        _ = omega star ys' := omega_swap_last_two star ys'
        _ = omega star xs := hfix σ₁ xs hσ₁

private lemma deltaPath_swap_last_two [IsWeakRC star] {R : HomRel (Paths V)}
    (hR : ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d),
      star x y = some ⟨d, xy⟩ → star y x = some ⟨d, yx⟩ →
      qMap R (x.toPath.comp xy.toPath) = qMap R (y.toPath.comp yx.toPath))
    {a : V} {m : ℕ} {xs : Fin (m + 2) → Quiver.Star a} {v : V} {p : Quiver.Path a v}
    (hp : deltaPath star xs = some ⟨v, p⟩) : ∃ p' : Quiver.Path a v,
      deltaPath star
          (fun i ↦ xs (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) i)) =
        some ⟨v, p'⟩ ∧ qMap R p = qMap R p' := by
  let sw := Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
  have hinit2 : Fin.init (Fin.init fun i ↦ xs (sw i)) = Fin.init (Fin.init xs) := funext fun j ↦ by
    change xs (sw j.castSucc.castSucc) = _; rw [Equiv.swap_apply_of_ne_of_ne
      (Fin.castSucc_injective _ |>.ne (Fin.castSucc_ne_last j)) (Fin.castSucc_ne_last _)]; rfl
  have ha : (Fin.init fun i ↦ xs (sw i)) (Fin.last m) = xs (Fin.last (m + 1)) := by
    change xs (sw (Fin.castSucc (Fin.last m))) = _; simp [sw]
  have hb : xs (sw (Fin.last (m + 1))) = xs (Fin.castSucc (Fin.last m)) := by simp [sw]
  obtain ⟨_, _, f, hΔ₁, hstar₁, rfl⟩ := deltaPath_succ_some_inv star hp
  obtain ⟨_, p₀, eu, hΔ₀, hps₁, rfl⟩ := deltaPath_succ_some_inv star hΔ₁
  change pathStar star p₀ (xs (Fin.castSucc (Fin.last m))).2.toPath = some ⟨_, eu.toPath⟩ at hps₁
  rw [pathStar_comp_left] at hstar₁; obtain ⟨_, hps₂, hstar₂⟩ := Option.bind_eq_some_iff.mp hstar₁
  obtain ⟨_, ev, rfl⟩ := pathStar_arrow_inv star hps₂
  have hstar_f := pathStar_toPath_arrow_eq star eu ev f hstar₂
  obtain ⟨⟨_, g⟩, hstar_g, hwt⟩ := IsWeakRC.exists_symm hstar_f; dsimp at hwt; subst hwt
  refine ⟨(p₀.comp ev.toPath).comp g.toPath, ?_, ?_⟩
  · rw [deltaPath_succ, deltaPath_succ, hinit2, hΔ₀, Option.bind_some, ha, hps₂, Option.map_some,
      Option.bind_some]; dsimp only
    rw [hb, pathStar_comp_left, hps₁, Option.bind_some, pathStar_toPath, hstar_g,
      Option.map_some, Option.map_some]
  · rw [Quiver.Path.comp_assoc, Quiver.Path.comp_assoc, qMap_comp, qMap_comp]
    exact congrArg (qMap R p₀ ≫ ·) (hR eu ev f g hstar_f hstar_g)

/-- Quotient invariance of `deltaPath` (`Δ_n`) under arbitrary permutations of its input tuple. -/
theorem deltaPath_quotient_perm [IsWeakRC star] {R : HomRel (Paths V)}
    (hR : ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d),
      star x y = some ⟨d, xy⟩ → star y x = some ⟨d, yx⟩ →
      (Quotient.functor R).map ((x.toPath.comp xy.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ _) =
        (Quotient.functor R).map ((y.toPath.comp yx.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ _)) :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) {a : V} {xs : Fin n → Quiver.Star a} {v : V}
      {p : Quiver.Path a v}, deltaPath star xs = some ⟨v, p⟩ → ∃ p' : Quiver.Path a v,
        deltaPath star (fun i ↦ xs (π i)) = some ⟨v, p'⟩ ∧
        (Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj v) =
          (Quotient.functor R).map (p' : (Paths.of V).obj a ⟶ (Paths.of V).obj v) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ hp; rw [deltaPath_zero] at hp; cases hp; exact ⟨.nil, rfl, rfl⟩
  | succ k ih => cases k with
    | zero => intro π _ _ _ p hp
              obtain rfl : π = 1 := Equiv.ext fun i ↦ Fin.ext (by omega); exact ⟨p, hp, rfl⟩
    | succ m =>
      intro π a xs v p hp
      have hfix (τ : Equiv.Perm (Fin (m + 2))) (ys : Fin (m + 2) → Quiver.Star a) {w : V}
          (q : Quiver.Path a w) (hlast : τ (Fin.last (m + 1)) = Fin.last (m + 1))
          (hq : deltaPath star ys = some ⟨w, q⟩) : ∃ q' : Quiver.Path a w,
            deltaPath star (fun i ↦ ys (τ i)) = some ⟨w, q'⟩ ∧ qMap R q = qMap R q' := by
        obtain ⟨τ₀, rfl⟩ := perm_eq_extendPerm_of_last τ hlast
        obtain ⟨u₀, q₀, e, hq₀, hps, rfl⟩ := deltaPath_succ_some_inv star hq
        have hom_perm : omega star (fun i ↦ ys (extendPerm τ₀ i)) = some ⟨u₀, w, e⟩ := by
          rw [omega_perm]; exact (omega_eq_of_deltaPath_init star hq₀ e).mpr hps
        obtain ⟨q₀', hq₀', hmap₀⟩ := ih τ₀ hq₀
        obtain ⟨e', he', _, hΔ'⟩ := deltaPath_eq_some_of_omega star
          (by rw [show Fin.init (fun i ↦ ys (extendPerm τ₀ i)) = fun j ↦ (Fin.init ys) (τ₀ j)
            from funext fun j ↦ by simp [Fin.init]]; exact hq₀') hom_perm
        obtain ⟨_, _, hee'⟩ := Quiver.Total.ext_iff.mp he'; obtain rfl : e = e' := eq_of_heq hee'
        refine ⟨q₀'.comp e.toPath, hΔ', ?_⟩; rw [qMap_comp R q₀ e.toPath, qMap_comp R q₀' e.toPath]
        exact congrArg (· ≫ qMap R e.toPath) hmap₀
      by_cases hlast : π (Fin.last (m + 1)) = Fin.last (m + 1); · exact hfix π xs p hlast hp
      obtain ⟨σ₁, τ, hσ₁, hτ, hfac⟩ := perm_factor_swap_last π hlast
      obtain ⟨p₁, hp₁, hm₁⟩ := hfix σ₁ xs p hσ₁ hp
      obtain ⟨p₂, hp₂, hm₂⟩ := deltaPath_swap_last_two star hR hp₁
      obtain ⟨p₃, hp₃, hm₃⟩ := hfix τ _ p₂ hτ hp₂
      exact ⟨p₃, by convert hp₃ using 2; funext i; rw [hfac]; rfl, hm₁.trans (hm₂.trans hm₃)⟩

/-- Canonical target vertex `Δ_I.target` in `V` of `finsetDelta` for `I`. -/
noncomputable def finsetDeltaTarget [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {a : V} (I : Finset (Quiver.Star a)) : V :=
  (Option.get _ (deltaPath_isSome_of_injective star hdef (equivFin_inj I))).1

/-- Canonical morphism `Δ_I` in `Quotient R` associated to `I : Finset (Quiver.Star a)`. -/
noncomputable def finsetDelta [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) (R : HomRel (Paths V)) {a : V} (I : Finset (Quiver.Star a)) :
    Quiver.Star ((Quotient.functor R).obj ((Paths.of V).obj a)) :=
  let r := Option.get _ (deltaPath_isSome_of_injective star hdef (equivFin_inj I))
  Quiver.Star.mk ((Quotient.functor R).map (r.2 : (Paths.of V).obj a ⟶ (Paths.of V).obj r.1))

theorem finsetDelta_eq_of_injective [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {R : HomRel (Paths V)}
    (hR : ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d),
      star x y = some ⟨d, xy⟩ → star y x = some ⟨d, yx⟩ →
      (Quotient.functor R).map ((x.toPath.comp xy.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ _) =
        (Quotient.functor R).map ((y.toPath.comp yx.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ _))
    {a : V} {n : ℕ} {I : Finset (Quiver.Star a)} {xs : Fin n → Quiver.Star a}
    (hxs : Function.Injective xs) (himg : ∀ z, z ∈ I ↔ z ∈ Set.range xs)
    {v : V} {p : Quiver.Path a v} (hp : deltaPath star xs = some ⟨v, p⟩) :
    finsetDeltaTarget star hdef I = v ∧ finsetDelta star hdef R I = Quiver.Star.mk
      ((Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj v)) := by
  obtain ⟨rfl, π, hπ⟩ := finset_enum_perm_eq hxs himg
  let hr₀ := deltaPath_isSome_of_injective star hdef (equivFin_inj I)
  obtain ⟨p', hp', hmap⟩ := deltaPath_quotient_perm star hR π (Option.some_get hr₀).symm
  change deltaPath star (fun i ↦ ((Finset.equivFin I).symm (π i)).val) = _ at hp'
  rw [hπ] at hp'; obtain ⟨rfl, hp_eq⟩ := Sigma.mk.inj (Option.some.inj (hp'.symm.trans hp))
  cases eq_of_heq hp_eq; exact ⟨rfl, congrArg Quiver.Star.mk hmap⟩

theorem quotientLength_finsetDelta [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {R : HomRel (Paths V)} (hR : IsHomogeneousRel R) {a : V}
    (I : Finset (Quiver.Star a)) : quotientLength hR (finsetDelta star hdef R I).2 = I.card :=
  let hr₀ := deltaPath_isSome_of_injective star hdef (equivFin_inj I)
  (quotientLength_mk hR (Option.get _ hr₀).2).trans
    (deltaPath_length star (Option.some_get hr₀).symm)

theorem finsetDelta_empty [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) (R : HomRel (Paths V)) (a : V) :
    finsetDelta star hdef R (∅ : Finset (Quiver.Star a)) =
      Quiver.Star.mk (𝟙 ((Quotient.functor R).obj ((Paths.of V).obj a))) := by
  let hr₀ := deltaPath_isSome_of_injective star hdef (equivFin_inj (∅ : Finset (Quiver.Star a)))
  have h := (Option.some_get hr₀).symm; change deltaPath star (fun _ : Fin 0 ↦ _) = some _ at h
  rw [deltaPath_zero] at h; cases h
  change Quiver.Star.mk ((Quotient.functor R).map (𝟙 ((Paths.of V).obj a))) = _
  rw [(Quotient.functor R).map_id]

private lemma varthetaStar_deltaPath_eq_pathStar {θ : RightComplFn V}
    (hθm : IsShortRightComplMap θ) (hθ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c),
      Quiver.Star.mk x ≠ Quiver.Star.mk y → θ x y = (star x y).map fun r ↦ ⟨r.1, r.2.toPath⟩)
    [IsWeakRC star] [IsLeftInjectiveWeakRC star] :
    ∀ {n : ℕ} {a v : V} (ys : Fin n → Quiver.Star a) {p : Quiver.Path a v},
      Function.Injective ys → deltaPath star ys = some ⟨v, p⟩ → ∀ z : Quiver.Star a,
      z ∉ Set.range ys → varthetaStar θ p z.2.toPath = pathStar star p z.2.toPath := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ hp _ _; rw [deltaPath_zero] at hp; cases hp; simp
  | succ m ih =>
    intro a v ys p hys hp z hz; obtain ⟨_, p₀, _, hΔ₀, hps, rfl⟩ := deltaPath_succ_some_inv star hp
    rw [varthetaStar_comp_left hθm, pathStar_comp_left, ih (Fin.init ys)
      (fun i j h ↦ Fin.castSucc_injective _ (hys h)) hΔ₀ z fun ⟨j, hj⟩ ↦ hz ⟨j.castSucc, hj⟩]
    rcases hqz : pathStar star p₀ z.2.toPath with _ | r_z; · rfl
    obtain ⟨_, _, rfl⟩ := pathStar_arrow_inv star hqz; simp only [Option.bind_some]
    rw [varthetaStar_toPath_toPath hθm.2.1, pathStar_toPath,
      hθ _ _ (pathStar_toPath_inj star p₀ hps hqz fun heq ↦ hz ⟨Fin.last m, heq⟩)]

private lemma isFinsetRightLcm_deltaPath_aux {R : HomRel (Paths V)} {θ : RightComplFn V}
    (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ)
    (hθ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c),
      Quiver.Star.mk x ≠ Quiver.Star.mk y → θ x y = (star x y).map fun r ↦ ⟨r.1, r.2.toPath⟩)
    [IsWeakRC star] [IsLeftInjectiveWeakRC star] : ∀ {n : ℕ} {a v : V}
      [DecidableEq (Quiver.Star ((Quotient.functor R).obj ((Paths.of V).obj a)))]
      (xs : Fin n → Quiver.Star a) {p : Quiver.Path a v}, Function.Injective xs →
      deltaPath star xs = some ⟨v, p⟩ → IsFinsetRightLcm
        (Finset.univ.image fun i : Fin n ↦ Quiver.Star.mk (qMap R (xs i).2.toPath)) (qMap R p) := by
  intro n; induction n with
  | zero =>
    intro a v _ xs p _ hp; rw [deltaPath_zero] at hp; cases hp
    rw [show (Finset.univ.image fun i : Fin 0 ↦ Quiver.Star.mk (qMap R (xs i).2.toPath)) = ∅
      by ext; simp]
    change IsFinsetRightLcm ∅ ((Quotient.functor R).map (𝟙 ((Paths.of V).obj a)))
    rw [(Quotient.functor R).map_id]; exact isFinsetRightLcm_empty _
  | succ m ih =>
    intro a v _ xs p hxs hp; obtain ⟨_, p₀, e, hΔ₀, hps, rfl⟩ := deltaPath_succ_some_inv star hp
    have hinit : Function.Injective (Fin.init xs) := fun i j h ↦ Fin.castSucc_injective _ (hxs h)
    have hvth : varthetaStar θ p₀ (xs (Fin.last m)).2.toPath = some ⟨v, e.toPath⟩ := by
      rw [varthetaStar_deltaPath_eq_pathStar star hR.toIsShortRightComplMap hθ (Fin.init xs)
        hinit hΔ₀ _ fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j (hxs hj), hps]
    have hlcm : IsRightLcm (qMap R p₀) (qMap R (xs (Fin.last m)).2.toPath)
        (qMap R (p₀.comp e.toPath)) := by
      rw [qMap_comp R p₀ e.toPath]; exact (isRightCompl_iff _ _ _).mp
        (isRightCompl_quotient_of_varthetaStar hR hcube p₀ (xs (Fin.last m)).2.toPath hvth)
    have hunion : (Finset.univ.image fun i : Fin (m + 1) ↦ Quiver.Star.mk (qMap R (xs i).2.toPath))
        = (Finset.univ.image fun j : Fin m ↦ Quiver.Star.mk (qMap R (Fin.init xs j).2.toPath)) ∪
          {Quiver.Star.mk (qMap R (xs (Fin.last m)).2.toPath)} := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h.symm) (fun j h ↦ Or.inl ⟨j, h⟩) i hi,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun h ↦ ⟨Fin.last m, h.symm⟩)⟩
    rw [hunion]; exact isFinsetRightLcm_union (ih (Fin.init xs) hinit hΔ₀)
      (isFinsetRightLcm_singleton _) hlcm

/-- In a short right-complemented presentation satisfying the sharp arrow-cube condition and
matching `star` on distinct co-initial arrows, `finsetDelta star hdef R I` is the right-lcm in
`Quotient R` of the image of `I`. -/
theorem isFinsetRightLcm_finsetDelta [IsWeakRC star] [IsLeftInjectiveWeakRC star]
    (hdef : IsSomeOnDistinct star) {R : HomRel (Paths V)} {θ : RightComplFn V}
    (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ)
    (hθ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c),
      Quiver.Star.mk x ≠ Quiver.Star.mk y → θ x y = (star x y).map fun r ↦ ⟨r.1, r.2.toPath⟩)
    {a : V} [DecidableEq (Quiver.Star ((Quotient.functor R).obj ((Paths.of V).obj a)))]
    (I : Finset (Quiver.Star a)) : IsFinsetRightLcm
      (I.image fun x ↦ Quiver.Star.mk ((Quotient.functor R).map ((Paths.of V).map x.2)))
      (finsetDelta star hdef R I).2 := by
  have hr₀ := deltaPath_isSome_of_injective star hdef (equivFin_inj I)
  have hlcm := isFinsetRightLcm_deltaPath_aux star hR hcube hθ _ (equivFin_inj I)
    (Option.some_get hr₀).symm
  rwa [finset_univ_image_equivFin I (fun x ↦ Quiver.Star.mk (qMap R x.2.toPath))] at hlcm
end RCCalculus

/-! ### Section 2: Co-Terminal LC-Calculus via Opposite Duality (`tildeOmega`, `tildeDeltaPath`)
-/

section LCCalculus
variable {V : Type u} [Quiver.{v} V]
/-- Equivalence between incoming arrows `Quiver.Costar c` on `V` and outgoing arrows
`Quiver.Star (op c)` on `Vᵒᵖ`. -/
@[expose] def costarEquivStarOp (c : V) : Quiver.Costar c ≃ Quiver.Star (op c) where
  toFun p := ⟨op p.1, p.2.op⟩; invFun p := ⟨p.1.unop, p.2.unop⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl

/-- Reverse a tuple of co-terminal arrows in `Quiver.Costar c` into co-initial arrows in
`Quiver.Star (Opposite.op c)`. -/
def costarRevOp {c : V} {n : ℕ} (ys : Fin n → Quiver.Costar c) : Fin n → Quiver.Star (op c) :=
  fun i ↦ ⟨op (ys i.rev).1, (ys i.rev).2.op⟩

theorem costarRevOp_def {c : V} {n : ℕ} (ys : Fin n → Quiver.Costar c) :
    costarRevOp ys = fun i ↦ ⟨op (ys i.rev).1, (ys i.rev).2.op⟩ := by rfl

@[simp, grind =] theorem costarRevOp_apply {c : V} {n : ℕ} (ys : Fin n → Quiver.Costar c)
    (i : Fin n) : costarRevOp ys i = ⟨op (ys i.rev).1, (ys i.rev).2.op⟩ := by rfl

theorem costarRevOp_injective {c : V} {n : ℕ} {ys : Fin n → Quiver.Costar c}
    (hys : Function.Injective ys) : Function.Injective (costarRevOp ys) :=
  (costarEquivStarOp c).injective.comp (hys.comp Fin.rev_injective)

theorem init_costarRevOp {c : V} {n : ℕ} (ys : Fin (n + 1) → Quiver.Costar c) :
    Fin.init (costarRevOp ys) = costarRevOp (Fin.tail ys) :=
  funext fun j ↦ congrArg (costarEquivStarOp c) (congrArg ys (Fin.rev_castSucc j))

theorem dropPenult_costarRevOp {c : V} {n : ℕ} (ys : Fin (n + 2) → Quiver.Costar c) :
    dropPenult (costarRevOp ys) = costarRevOp (dropSecond ys) := funext fun i ↦ by
  induction i using Fin.lastCases with
  | last => rw [dropPenult_last]; change costarEquivStarOp c (ys _) = costarEquivStarOp c _
            rw [Fin.rev_last, Fin.rev_last, dropSecond_zero]
  | cast j => rw [dropPenult_castSucc]; change costarEquivStarOp c (ys _) = costarEquivStarOp c _
              rw [Fin.rev_castSucc, Fin.rev_castSucc, dropSecond_succ]
variable (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b))
/-- Dehornoy's co-terminal LC-calculus arrow `Ω̃_{n+1}(y_0, …, y_n)` in `Quiver.Total V`. -/
noncomputable def tildeOmega :
    ∀ {c : V} {n : ℕ}, (Fin (n + 1) → Quiver.Costar c) → Option (Quiver.Total V)
  | c, 0, ys => some (Quiver.Total.mk (ys 0).1 c (ys 0).2)
  | _, _ + 1, ys => match tildeOmega (dropSecond ys), tildeOmega (Fin.tail ys) with
    | some t₁, some t₂ => let _ := Classical.propDecidable (t₁.right = t₂.right)
      if h : t₁.right = t₂.right then
        (lstar t₁.hom (h ▸ t₂.hom)).map fun r ↦ Quiver.Total.mk r.1 t₂.left r.2
      else none
    | _, _ => none

@[simp] theorem tildeOmega_zero {c : V} (ys : Fin 1 → Quiver.Costar c) :
    tildeOmega lstar ys = some (Quiver.Total.mk (ys 0).1 c (ys 0).2) := by rfl

theorem tildeOmega_succ {c : V} {n : ℕ} (ys : Fin (n + 2) → Quiver.Costar c) :
    tildeOmega lstar ys =
      match tildeOmega lstar (dropSecond ys), tildeOmega lstar (Fin.tail ys) with
      | some t₁, some t₂ => let _ := Classical.propDecidable (t₁.right = t₂.right)
        if h : t₁.right = t₂.right then
          (lstar t₁.hom (h ▸ t₂.hom)).map fun r ↦ Quiver.Total.mk r.1 t₂.left r.2
        else none
      | _, _ => none := by rfl

theorem tildeOmega_one {c : V} (ys : Fin 2 → Quiver.Costar c) : tildeOmega lstar ys =
    (lstar (ys 0).2 (ys 1).2).map fun r ↦ Quiver.Total.mk r.1 (ys 1).1 r.2 := by
  rw [tildeOmega_succ, show dropSecond ys = fun _ ↦ ys 0 from funext fun i ↦ by
    rw [Fin.eq_zero i]; exact dropSecond_zero ys,
    show Fin.tail ys = fun _ ↦ ys 1 from funext fun i ↦ by rw [Fin.eq_zero i]; rfl,
    tildeOmega_zero, tildeOmega_zero]; simp

/-- Opposite-quiver duality identifying `tildeOmega lstar ys` with `omega` on `Vᵒᵖ`. -/
theorem tildeOmega_eq_op_omega {c : V} {n : ℕ} (ys : Fin (n + 1) → Quiver.Costar c) :
    (tildeOmega lstar ys).map (fun t ↦ Quiver.Total.mk (op t.right) (op t.left) t.hom.op) =
      omega (bulletOp (lstarToBullet lstar)) (costarRevOp ys) := by
  induction n with
  | zero => rw [tildeOmega_zero, omega_zero]; rfl
  | succ m ih =>
    rw [tildeOmega_succ, omega_succ, init_costarRevOp, dropPenult_costarRevOp,
      ← ih (Fin.tail ys), ← ih (dropSecond ys)]
    rcases tildeOmega lstar (dropSecond ys) with _ | ⟨u₁, d₁, e₁⟩ <;>
      rcases tildeOmega lstar (Fin.tail ys) with _ | ⟨u₂, d₂, e₂⟩
    · rfl
    · simp
    · rfl
    · simp only [Option.map_some]; by_cases h1 : d₁ = d₂
      · subst h1; simp [bulletOp_apply]; cases lstar e₁ e₂ <;> rfl
      · have h2 : op d₂ ≠ op d₁ := fun heq ↦ h1 (Opposite.op_injective heq).symm; simp [h1, h2]

/-- Dual path-star extension along `bulletOp (lstarToBullet lstar)` for co-terminal paths. -/
def pathLStar [IsWeakLC lstar] {a b c : V} (p : Quiver.Path b a) (q : Quiver.Path c a) :
    Option (Σ d : V, Quiver.Path d b) :=
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  (pathStar (bulletOp (lstarToBullet lstar)) (pathOp p) (pathOp q)).map
    fun r ↦ ⟨r.1.unop, pathUnop r.2⟩

@[simp] theorem pathLStar_nil_left [IsWeakLC lstar] {a c : V} (q : Quiver.Path c a) :
    pathLStar lstar (.nil : Quiver.Path a a) q = some ⟨c, q⟩ := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance; dsimp [pathLStar]; simp

theorem pathLStar_toPath [IsWeakLC lstar] {a b c : V} (x : b ⟶ a) (y : c ⟶ a) :
    pathLStar lstar x.toPath y.toPath = (lstar y x).map fun r ↦ ⟨r.1, r.2.toPath⟩ := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  dsimp [pathLStar]; rw [pathOp_toPath, pathOp_toPath, pathStar_toPath, bulletOp_apply]
  simp only [Quiver.Hom.unop_op, lstarToBullet_apply, Option.map_map]
  cases lstar y x <;> simp [Function.comp_def, pathUnop_toPath]

theorem pathLStar_length [IsWeakLC lstar] {a b c d : V} {p : Quiver.Path b a} {q : Quiver.Path c a}
    {r : Quiver.Path d b} (h : pathLStar lstar p q = some ⟨d, r⟩) : r.length = q.length := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance; dsimp [pathLStar] at h
  obtain ⟨⟨_, r'⟩, hr', heq⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, hr⟩ := Sigma.mk.inj heq
  rw [← eq_of_heq hr, pathUnop_length]; simpa using pathStar_length _ hr'

/-- Dual path `Δ̃_n(y_0, …, y_{n-1}) = [Ω̃_n(y_0, …, y_{n-1}) | … | Ω̃_1(y_{n-1})]` built
iteratively via `pathLStar`. -/
def tildeDeltaPath [IsWeakLC lstar] :
    ∀ {c : V} {n : ℕ}, (Fin n → Quiver.Costar c) → Option (Σ u : V, Quiver.Path u c)
  | c, 0, _ => some ⟨c, .nil⟩
  | _, _ + 1, ys => (tildeDeltaPath (Fin.tail ys)).bind fun r₀ ↦
      (pathLStar lstar r₀.2 (ys 0).2.toPath).map fun r₁ ↦ ⟨r₁.1, r₁.2.comp r₀.2⟩

@[simp] theorem tildeDeltaPath_zero [IsWeakLC lstar] (c : V) (ys : Fin 0 → Quiver.Costar c) :
    tildeDeltaPath lstar ys = some ⟨c, .nil⟩ := by rfl

theorem tildeDeltaPath_succ [IsWeakLC lstar] {c : V} {n : ℕ}
    (ys : Fin (n + 1) → Quiver.Costar c) : tildeDeltaPath lstar ys =
      (tildeDeltaPath lstar (Fin.tail ys)).bind fun r₀ ↦
        (pathLStar lstar r₀.2 (ys 0).2.toPath).map fun r₁ ↦ ⟨r₁.1, r₁.2.comp r₀.2⟩ := by rfl

theorem tildeDeltaPath_one [IsWeakLC lstar] {c : V} (ys : Fin 1 → Quiver.Costar c) :
    tildeDeltaPath lstar ys = some ⟨(ys 0).1, (ys 0).2.toPath⟩ := by
  rw [tildeDeltaPath_succ]; simp [Quiver.Path.comp_nil]

/-- Opposite-quiver duality identifying `tildeDeltaPath lstar ys` with `deltaPath` on `Vᵒᵖ`. -/
theorem tildeDeltaPath_eq_pathUnop_deltaPath [IsWeakLC lstar] {c : V} {n : ℕ}
    (ys : Fin n → Quiver.Costar c) : tildeDeltaPath lstar ys =
      (let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
       deltaPath (bulletOp (lstarToBullet lstar)) (costarRevOp ys)).map
        fun r ↦ ⟨r.1.unop, pathUnop r.2⟩ := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance; induction n with
  | zero => rw [tildeDeltaPath_zero, deltaPath_zero]; rfl
  | succ m ih =>
    rw [tildeDeltaPath_succ, deltaPath_succ, init_costarRevOp, ih (Fin.tail ys)]
    rcases deltaPath (bulletOp (lstarToBullet lstar)) (costarRevOp (Fin.tail ys)) with _ | ⟨u', p'⟩
    · rfl
    · have hlast : costarRevOp ys (Fin.last m) = ⟨op (ys 0).1, (ys 0).2.op⟩ :=
        congrArg (costarEquivStarOp c) (congrArg ys (Fin.rev_last m))
      simp only [Option.map_some, Option.bind_some, pathLStar, pathOp_pathUnop, pathOp_toPath]
      rw [hlast]
      rcases pathStar (bulletOp (lstarToBullet lstar)) p' (ys 0).2.op.toPath with _ | ⟨_, _⟩ <;>
        simp [pathUnop_comp]

theorem tildeDeltaPath_eq_some_iff_deltaPath [IsWeakLC lstar] {c u : V} {n : ℕ}
    (ys : Fin n → Quiver.Costar c) (p : Quiver.Path u c) : tildeDeltaPath lstar ys = some ⟨u, p⟩ ↔
      (let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
       deltaPath (bulletOp (lstarToBullet lstar)) (costarRevOp ys) = some ⟨op u, pathOp p⟩) := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  rw [tildeDeltaPath_eq_pathUnop_deltaPath]
  rcases hΔ : deltaPath (bulletOp (lstarToBullet lstar)) (costarRevOp ys) with _ | ⟨⟨u'⟩, p'⟩
  · simp [hΔ]
  · simp only [Option.map_some, Option.some.injEq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨rfl, hp⟩ := Sigma.mk.inj h; rw [← eq_of_heq hp, pathOp_pathUnop]; exact hΔ
    · rw [hΔ, Option.some.injEq] at h; obtain ⟨h1, hp⟩ := Sigma.mk.inj h
      obtain rfl := Opposite.op_injective h1; cases eq_of_heq hp; simp [pathUnop_pathOp]

theorem tildeDeltaPath_length [IsWeakLC lstar] {c : V} {n : ℕ} {ys : Fin n → Quiver.Costar c}
    {u : V} {p : Quiver.Path u c} (h : tildeDeltaPath lstar ys = some ⟨u, p⟩) : p.length = n := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  simpa using deltaPath_length _ ((tildeDeltaPath_eq_some_iff_deltaPath lstar ys p).mp h)

theorem tildeDeltaPath_succ_some_inv [IsWeakLC lstar] {c u : V} {n : ℕ}
    {ys : Fin (n + 1) → Quiver.Costar c} {p : Quiver.Path u c}
    (hp : tildeDeltaPath lstar ys = some ⟨u, p⟩) : ∃ (v₀ : V) (p₀ : Quiver.Path v₀ c) (e : u ⟶ v₀),
      tildeDeltaPath lstar (Fin.tail ys) = some ⟨v₀, p₀⟩ ∧
      pathLStar lstar p₀ (ys 0).2.toPath = some ⟨u, e.toPath⟩ ∧ p = e.toPath.comp p₀ := by
  rw [tildeDeltaPath_succ] at hp; obtain ⟨⟨v₀, p₀⟩, hΔ₀, hrest⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨_, r⟩, hps, hcomp⟩ := Option.map_eq_some_iff.mp hrest
  obtain ⟨rfl, hp_eq⟩ := Sigma.mk.inj hcomp
  have hlen : r.length = 1 := by simpa using pathLStar_length lstar hps
  cases r with | nil => simp at hlen | cons r' e => cases r' with
    | nil => exact ⟨v₀, p₀, e, hΔ₀, hps, (eq_of_heq hp_eq).symm⟩ | cons => simp at hlen

theorem tildeDeltaPath_isSome_of_injective [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {c : V} {n : ℕ}
    {ys : Fin n → Quiver.Costar c} (hys : Function.Injective ys) :
    (tildeDeltaPath lstar ys).isSome := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  let _ := (isLeftInjectiveWeakCoRC_iff_op (lstarToBullet lstar)).mp inferInstance
  rw [tildeDeltaPath_eq_pathUnop_deltaPath, Option.isSome_map]
  exact deltaPath_isSome_of_injective (bulletOp (lstarToBullet lstar))
    ((isSomeOnDistinct_bulletOp_iff (lstarToBullet lstar)).mpr hdef) (costarRevOp_injective hys)

theorem tildeOmega_isSome_of_injective [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {c : V} {n : ℕ}
    {ys : Fin (n + 1) → Quiver.Costar c} (hys : Function.Injective ys) :
    (tildeOmega lstar ys).isSome := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  let _ := (isLeftInjectiveWeakCoRC_iff_op (lstarToBullet lstar)).mp inferInstance
  rw [← Option.isSome_map (f := fun t : Quiver.Total V ↦
      Quiver.Total.mk (op t.right) (op t.left) t.hom.op), tildeOmega_eq_op_omega]
  exact omega_isSome_of_injective (bulletOp (lstarToBullet lstar))
    ((isSomeOnDistinct_bulletOp_iff (lstarToBullet lstar)).mpr hdef) (costarRevOp_injective hys)

theorem tildeDeltaPath_eq_some_of_tildeOmega [IsWeakLC lstar] {c : V} {n : ℕ}
    {ys : Fin (n + 1) → Quiver.Costar c} {v : V} {p : Quiver.Path v c}
    (hΔ : tildeDeltaPath lstar (Fin.tail ys) = some ⟨v, p⟩) {t : Quiver.Total V}
    (ht : tildeOmega lstar ys = some t) : ∃ e : t.left ⟶ v, t = Quiver.Total.mk t.left v e ∧
      pathLStar lstar p (ys 0).2.toPath = some ⟨t.left, e.toPath⟩ ∧
      tildeDeltaPath lstar ys = some ⟨t.left, e.toPath.comp p⟩ := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance; rcases t with ⟨u, w, e⟩
  have hΔ' := (tildeDeltaPath_eq_some_iff_deltaPath lstar _ p).mp hΔ; rw [← init_costarRevOp] at hΔ'
  have hom' : omega (bulletOp (lstarToBullet lstar)) (costarRevOp ys) =
      some ⟨op w, op u, e.op⟩ := by rw [← tildeOmega_eq_op_omega, ht, Option.map_some]
  obtain ⟨e', he', hps', hΔres⟩ := deltaPath_eq_some_of_omega _ hΔ' hom'
  obtain ⟨h1, _, h3⟩ := Quiver.Total.ext_iff.mp he'; dsimp at h1 h3
  obtain rfl : w = v := Opposite.op_injective h1; obtain rfl : e.op = e' := eq_of_heq h3
  have hlast : costarRevOp ys (Fin.last n) = ⟨op (ys 0).1, (ys 0).2.op⟩ :=
    congrArg (costarEquivStarOp c) (congrArg ys (Fin.rev_last n))
  rw [hlast] at hps'
  have hps : pathLStar lstar p (ys 0).2.toPath = some ⟨u, e.toPath⟩ := by
    dsimp [pathLStar]; rw [pathOp_toPath, hps']; rfl
  exact ⟨e, rfl, hps, (tildeDeltaPath_eq_some_iff_deltaPath lstar ys _).mpr
    (by rw [pathOp_comp, pathOp_toPath]; exact hΔres)⟩

/-- Permutation invariance for `tildeOmega`: permuting all entries after index `0` preserves
`tildeOmega`. -/
theorem tildeOmega_perm [IsWeakLC lstar] :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) {c : V} (ys : Fin (n + 1) → Quiver.Costar c),
      tildeOmega lstar (fun i ↦ ys (extendStartPerm π i)) = tildeOmega lstar ys := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance; intro n π c ys
  obtain ⟨σ, hσ⟩ := extendStartPerm_conj_rev π
  have heq : (tildeOmega lstar (fun i ↦ ys (extendStartPerm π i))).map
        (fun t ↦ Quiver.Total.mk (op t.right) (op t.left) t.hom.op) =
      (tildeOmega lstar ys).map (fun t ↦ Quiver.Total.mk (op t.right) (op t.left) t.hom.op) := by
    rw [tildeOmega_eq_op_omega, tildeOmega_eq_op_omega, show costarRevOp (fun i ↦
      ys (extendStartPerm π i)) = fun i ↦ costarRevOp ys (extendPerm σ i) from funext fun i ↦ by
        simp only [costarRevOp_apply]; rw [← hσ i, Fin.rev_rev], omega_perm]
  cases h₁ : tildeOmega lstar (fun i ↦ ys (extendStartPerm π i)) <;>
    cases h₂ : tildeOmega lstar ys <;> simp only [h₁, h₂, Option.map_some, Option.map_none] at heq
  · rfl
  · simp at heq
  · simp at heq
  · rename_i t₁ t₂; rcases t₁ with ⟨_, _, _⟩; rcases t₂ with ⟨_, _, _⟩
    obtain ⟨h1, h2, h3⟩ := Quiver.Total.ext_iff.mp (Option.some.inj heq); dsimp at h1 h2 h3
    obtain rfl := Opposite.op_injective h2; obtain rfl := Opposite.op_injective h1
    exact congrArg some (Quiver.Total.ext rfl rfl (heq_of_eq (Quiver.Hom.op_inj (eq_of_heq h3))))

private def pathsToOp (V : Type u) [Quiver.{v} V] : Paths Vᵒᵖ ⥤ (Paths V)ᵒᵖ where
  obj a := op ((Paths.of V).obj (show Vᵒᵖ from a).unop)
  map p := Quiver.Hom.op (show (Paths.of V).obj _ ⟶ _ from pathUnop (show Quiver.Path _ _ from p))
  map_id _ := rfl; map_comp _ q := congrArg Quiver.Hom.op (pathUnop_comp _ q)

private def pathsOfOp (V : Type u) [Quiver.{v} V] : Paths V ⥤ (Paths Vᵒᵖ)ᵒᵖ where
  obj a := op ((Paths.of Vᵒᵖ).obj (op (show V from a)))
  map p := Quiver.Hom.op (show (Paths.of Vᵒᵖ).obj _ ⟶ _ from pathOp (show Quiver.Path _ _ from p))
  map_id _ := rfl; map_comp _ q := congrArg Quiver.Hom.op (pathOp_comp _ q)

private lemma qMap_homRelOp_pathOp_eq_iff (R : HomRel (Paths V)) {a b : V}
    (p q : Quiver.Path a b) :
    qMap (homRelOp R) (pathOp p) = qMap (homRelOp R) (pathOp q) ↔ qMap R p = qMap R q := by
  constructor <;> intro h
  · have hF : ∀ (x y : Paths Vᵒᵖ) (f₁ f₂ : x ⟶ y), homRelOp R f₁ f₂ →
        (pathsToOp V ⋙ (Quotient.functor R).op).map f₁ =
          (pathsToOp V ⋙ (Quotient.functor R).op).map f₂ :=
      fun _ _ _ _ hr ↦ congrArg Quiver.Hom.op (Quotient.sound R hr)
    let F := CategoryTheory.Quotient.lift (homRelOp R) (pathsToOp V ⋙ (Quotient.functor R).op) hF
    have h₁ := Functor.congr_hom (CategoryTheory.Quotient.lift_spec (homRelOp R)
      (pathsToOp V ⋙ (Quotient.functor R).op) hF) (pathOp p : (Paths.of Vᵒᵖ).obj (op b) ⟶ _)
    have h₂ := Functor.congr_hom (CategoryTheory.Quotient.lift_spec (homRelOp R)
      (pathsToOp V ⋙ (Quotient.functor R).op) hF) (pathOp q : (Paths.of Vᵒᵖ).obj (op b) ⟶ _)
    erw [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂
    have h' := h₁.symm.trans ((congrArg F.map h).trans h₂)
    change Quiver.Hom.op (qMap R (pathUnop (pathOp p))) =
      Quiver.Hom.op (qMap R (pathUnop (pathOp q))) at h'
    rw [pathUnop_pathOp, pathUnop_pathOp] at h'; exact Quiver.Hom.op_inj h'
  · have hG : ∀ (x y : Paths V) (r₁ r₂ : x ⟶ y), R r₁ r₂ →
        (pathsOfOp V ⋙ (Quotient.functor (homRelOp R)).op).map r₁ =
          (pathsOfOp V ⋙ (Quotient.functor (homRelOp R)).op).map r₂ :=
      fun _ _ r₁ r₂ hr ↦ congrArg Quiver.Hom.op (Quotient.sound (homRelOp R)
        ((homRelOp_pathOp_iff R (show Quiver.Path _ _ from r₁) r₂).mpr hr))
    let G := CategoryTheory.Quotient.lift R (pathsOfOp V ⋙ (Quotient.functor (homRelOp R)).op) hG
    have h₁ := Functor.congr_hom (CategoryTheory.Quotient.lift_spec R
      (pathsOfOp V ⋙ (Quotient.functor (homRelOp R)).op) hG) (p : (Paths.of V).obj a ⟶ _)
    have h₂ := Functor.congr_hom (CategoryTheory.Quotient.lift_spec R
      (pathsOfOp V ⋙ (Quotient.functor (homRelOp R)).op) hG) (q : (Paths.of V).obj a ⟶ _)
    erw [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂
    exact Quiver.Hom.op_inj (h₁.symm.trans ((congrArg G.map h).trans h₂))

/-- Quotient invariance of `tildeDeltaPath` (`Δ̃_n`) under arbitrary permutations of its input. -/
theorem tildeDeltaPath_quotient_perm [IsWeakLC lstar] {R : HomRel (Paths V)}
    (hR : ∀ ⦃a b c w : V⦄ (x : a ⟶ c) (y : b ⟶ c) (xy : w ⟶ b) (yx : w ⟶ a),
      lstar x y = some ⟨w, xy⟩ → lstar y x = some ⟨w, yx⟩ →
      (Quotient.functor R).map ((xy.toPath.comp y.toPath : Quiver.Path w c) :
          (Paths.of V).obj w ⟶ _) =
        (Quotient.functor R).map ((yx.toPath.comp x.toPath : Quiver.Path w c) :
          (Paths.of V).obj w ⟶ _)) :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) {c : V} {ys : Fin n → Quiver.Costar c} {u : V}
      {p : Quiver.Path u c}, tildeDeltaPath lstar ys = some ⟨u, p⟩ → ∃ p' : Quiver.Path u c,
        tildeDeltaPath lstar (fun i ↦ ys (π i)) = some ⟨u, p'⟩ ∧
        (Quotient.functor R).map (p : (Paths.of V).obj u ⟶ _) =
          (Quotient.functor R).map (p' : (Paths.of V).obj u ⟶ _) := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  intro n π c ys u p hp; have hp' := (tildeDeltaPath_eq_some_iff_deltaPath lstar ys p).mp hp
  have hR' : ∀ ⦃a b c' d : Vᵒᵖ⦄ (x : a ⟶ b) (y : a ⟶ c') (xy : b ⟶ d) (yx : c' ⟶ d),
      bulletOp (lstarToBullet lstar) x y = some ⟨d, xy⟩ →
      bulletOp (lstarToBullet lstar) y x = some ⟨d, yx⟩ →
      qMap (homRelOp R) (x.toPath.comp xy.toPath) =
        qMap (homRelOp R) (y.toPath.comp yx.toPath) := by
    intro a b c' d x y xy yx hxy hyx
    simp only [bulletOp_apply, lstarToBullet_apply, Option.map_eq_some_iff] at hxy hyx
    obtain ⟨⟨w₁, xy₀⟩, h1, he1⟩ := hxy; obtain ⟨hw1, hxy_eq⟩ := Sigma.mk.inj he1
    obtain rfl : d = op w₁ := hw1.symm; obtain rfl : xy = xy₀.op := (eq_of_heq hxy_eq).symm
    obtain ⟨⟨w₂, yx₀⟩, h2, he2⟩ := hyx; obtain ⟨hw2, hyx_eq⟩ := Sigma.mk.inj he2
    obtain rfl := Opposite.op_injective hw2; obtain rfl : yx = yx₀.op := (eq_of_heq hyx_eq).symm
    rw [show x.toPath.comp xy₀.op.toPath = pathOp (xy₀.toPath.comp x.unop.toPath) by
        rw [pathOp_comp, pathOp_toPath, pathOp_toPath]; rfl,
      show y.toPath.comp yx₀.op.toPath = pathOp (yx₀.toPath.comp y.unop.toPath) by
        rw [pathOp_comp, pathOp_toPath, pathOp_toPath]; rfl,
      qMap_homRelOp_pathOp_eq_iff]; exact hR y.unop x.unop xy₀ yx₀ h1 h2
  let revP : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  obtain ⟨q', hq', hm⟩ :=
    deltaPath_quotient_perm (bulletOp (lstarToBullet lstar)) hR' (revP * π * revP) hp'
  refine ⟨pathUnop q', ?_, ?_⟩
  · rw [tildeDeltaPath_eq_pathUnop_deltaPath, show costarRevOp (fun i ↦ ys (π i)) =
      fun i ↦ costarRevOp ys ((revP * π * revP) i) from funext fun i ↦
        congrArg (costarEquivStarOp c) (congrArg ys (Fin.rev_rev (π i.rev)).symm), hq']; simp
  · change qMap R p = qMap R (pathUnop q'); rw [← qMap_homRelOp_pathOp_eq_iff, pathOp_pathUnop]
    exact hm

/-- Canonical source vertex `Δ̃_I.source` in `V` of `finsetTildeDelta`. -/
noncomputable def finsetTildeDeltaSource [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {c : V}
    (I : Finset (Quiver.Costar c)) : V :=
  (Option.get _ (tildeDeltaPath_isSome_of_injective lstar hdef (equivFin_inj I))).1

/-- Canonical morphism `Δ̃_I` in `Quotient R` associated to `I : Finset (Quiver.Costar c)`. -/
noncomputable def finsetTildeDelta [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) (R : HomRel (Paths V)) {c : V}
    (I : Finset (Quiver.Costar c)) :
    Quiver.Costar ((Quotient.functor R).obj ((Paths.of V).obj c)) :=
  let r := Option.get _ (tildeDeltaPath_isSome_of_injective lstar hdef (equivFin_inj I))
  Quiver.Costar.mk ((Quotient.functor R).map (r.2 : (Paths.of V).obj r.1 ⟶ (Paths.of V).obj c))

theorem finsetTildeDelta_eq_of_injective [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {R : HomRel (Paths V)}
    (hR : ∀ ⦃a b c w : V⦄ (x : a ⟶ c) (y : b ⟶ c) (xy : w ⟶ b) (yx : w ⟶ a),
      lstar x y = some ⟨w, xy⟩ → lstar y x = some ⟨w, yx⟩ →
      (Quotient.functor R).map ((xy.toPath.comp y.toPath : Quiver.Path w c) :
          (Paths.of V).obj w ⟶ _) =
        (Quotient.functor R).map ((yx.toPath.comp x.toPath : Quiver.Path w c) :
          (Paths.of V).obj w ⟶ _))
    {c : V} {n : ℕ} {I : Finset (Quiver.Costar c)} {ys : Fin n → Quiver.Costar c}
    (hys : Function.Injective ys) (himg : ∀ z, z ∈ I ↔ z ∈ Set.range ys)
    {u : V} {p : Quiver.Path u c} (hp : tildeDeltaPath lstar ys = some ⟨u, p⟩) :
    finsetTildeDeltaSource lstar hdef I = u ∧ finsetTildeDelta lstar hdef R I =
      Quiver.Costar.mk ((Quotient.functor R).map (p : (Paths.of V).obj u ⟶ _)) := by
  obtain ⟨rfl, π, hπ⟩ := finset_enum_perm_eq hys himg
  let hr₀ := tildeDeltaPath_isSome_of_injective lstar hdef (equivFin_inj I)
  obtain ⟨p', hp', hmap⟩ := tildeDeltaPath_quotient_perm lstar hR π (Option.some_get hr₀).symm
  change tildeDeltaPath lstar (fun i ↦ ((Finset.equivFin I).symm (π i)).val) = _ at hp'
  rw [hπ] at hp'; obtain ⟨rfl, hp_eq⟩ := Sigma.mk.inj (Option.some.inj (hp'.symm.trans hp))
  cases eq_of_heq hp_eq; exact ⟨rfl, congrArg Quiver.Costar.mk hmap⟩

theorem quotientLength_finsetTildeDelta [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {R : HomRel (Paths V)}
    (hR : IsHomogeneousRel R) {c : V} (I : Finset (Quiver.Costar c)) :
    quotientLength hR (finsetTildeDelta lstar hdef R I).2 = I.card :=
  let hr₀ := tildeDeltaPath_isSome_of_injective lstar hdef (equivFin_inj I)
  (quotientLength_mk hR (Option.get _ hr₀).2).trans
    (tildeDeltaPath_length lstar (Option.some_get hr₀).symm)

theorem finsetTildeDelta_empty [IsWeakLC lstar] [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) (R : HomRel (Paths V)) (c : V) :
    finsetTildeDelta lstar hdef R (∅ : Finset (Quiver.Costar c)) =
      Quiver.Costar.mk (𝟙 ((Quotient.functor R).obj ((Paths.of V).obj c))) := by
  let hr₀ := tildeDeltaPath_isSome_of_injective lstar hdef
    (equivFin_inj (∅ : Finset (Quiver.Costar c)))
  have h := (Option.some_get hr₀).symm
  change tildeDeltaPath lstar (fun _ : Fin 0 ↦ _) = some _ at h
  rw [tildeDeltaPath_zero] at h; cases h
  change Quiver.Costar.mk ((Quotient.functor R).map (𝟙 ((Paths.of V).obj c))) = _
  rw [(Quotient.functor R).map_id]

private lemma varthetaStarLeft_tildeDeltaPath_eq_pathLStar {θ : LeftComplFn V}
    (hθm : IsShortLeftComplMap θ) (hθ : ∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a),
      Quiver.Costar.mk x ≠ Quiver.Costar.mk y → θ x y = (lstar y x).map fun r ↦ ⟨r.1, r.2.toPath⟩)
    [IsWeakLC lstar] [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)] {n : ℕ} {c u : V}
    (ys : Fin n → Quiver.Costar c) {p : Quiver.Path u c} (hys : Function.Injective ys)
    (hp : tildeDeltaPath lstar ys = some ⟨u, p⟩) (z : Quiver.Costar c) (hz : z ∉ Set.range ys) :
    varthetaStarLeft θ p z.2.toPath = pathLStar lstar p z.2.toPath := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  let _ := (isLeftInjectiveWeakCoRC_iff_op (lstarToBullet lstar)).mp inferInstance
  have hθ' : ∀ ⦃a b c' : Vᵒᵖ⦄ (x : a ⟶ b) (y : a ⟶ c'), Quiver.Star.mk x ≠ Quiver.Star.mk y →
      rightComplOp θ x y =
        (bulletOp (lstarToBullet lstar) x y).map fun r ↦ ⟨r.1, r.2.toPath⟩ := by
    intro a ⟨b⟩ ⟨c'⟩ x y hne
    have hne' : Quiver.Costar.mk x.unop ≠ Quiver.Costar.mk y.unop := fun heq ↦ hne (by
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj heq; rw [Quiver.Hom.unop_inj (eq_of_heq h2)])
    rw [rightComplOp_def, hθ x.unop y.unop hne', bulletOp_apply, lstarToBullet_apply]
    cases lstar y.unop x.unop <;> simp [pathOp_toPath]
  have hv := varthetaStar_deltaPath_eq_pathStar (bulletOp (lstarToBullet lstar))
    ((isShortRightComplMap_rightComplOp_iff θ).mpr hθm) hθ' (costarRevOp ys)
    (costarRevOp_injective hys) ((tildeDeltaPath_eq_some_iff_deltaPath lstar ys p).mp hp)
    ⟨op z.1, z.2.op⟩ fun ⟨i, hi⟩ ↦ hz ⟨i.rev, (costarEquivStarOp c).injective hi⟩
  rw [varthetaStarLeft_def]; dsimp only [pathLStar]; rw [pathOp_toPath, hv]

private lemma isFinsetLeftLcm_tildeDeltaPath_aux {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ)
    (hθ : ∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), Quiver.Costar.mk x ≠ Quiver.Costar.mk y →
      θ x y = (lstar y x).map fun r ↦ ⟨r.1, r.2.toPath⟩)
    [IsWeakLC lstar] [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)] : ∀ {n : ℕ} {c u : V}
      [DecidableEq (Quiver.Costar ((Quotient.functor R).obj ((Paths.of V).obj c)))]
      (ys : Fin n → Quiver.Costar c) {p : Quiver.Path u c}, Function.Injective ys →
      tildeDeltaPath lstar ys = some ⟨u, p⟩ → IsFinsetLeftLcm
        (Finset.univ.image fun i : Fin n ↦ Quiver.Costar.mk (qMap R (ys i).2.toPath))
        (qMap R p) := by
  intro n; induction n with
  | zero =>
    intro c u _ ys p _ hp; rw [tildeDeltaPath_zero] at hp; cases hp
    rw [show (Finset.univ.image fun i : Fin 0 ↦ Quiver.Costar.mk (qMap R (ys i).2.toPath)) = ∅
      by ext; simp]
    change IsFinsetLeftLcm ∅ ((Quotient.functor R).map (𝟙 ((Paths.of V).obj c)))
    rw [(Quotient.functor R).map_id]; exact isFinsetLeftLcm_empty _
  | succ m ih =>
    intro c u _ ys p hys hp
    obtain ⟨_, p₀, e, hΔ₀, hps, rfl⟩ := tildeDeltaPath_succ_some_inv lstar hp
    have htail : Function.Injective (Fin.tail ys) := fun i j h ↦ Fin.succ_injective _ (hys h)
    have hvth : varthetaStarLeft θ p₀ (ys 0).2.toPath = some ⟨u, e.toPath⟩ := by
      rw [varthetaStarLeft_tildeDeltaPath_eq_pathLStar lstar hR.toIsShortLeftComplMap hθ
        (Fin.tail ys) htail hΔ₀ _ fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j (hys hj), hps]
    have hlcm : IsLeftLcm (qMap R p₀) (qMap R (ys 0).2.toPath) (qMap R (e.toPath.comp p₀)) := by
      rw [qMap_comp R e.toPath p₀]; exact (isLeftCompl_iff _ _ _).mp
        (isLeftCompl_quotient_of_varthetaStarLeft hR hcube p₀ (ys 0).2.toPath hvth)
    have hunion :
        (Finset.univ.image fun i : Fin (m + 1) ↦ Quiver.Costar.mk (qMap R (ys i).2.toPath)) =
        (Finset.univ.image fun j : Fin m ↦ Quiver.Costar.mk (qMap R (Fin.tail ys j).2.toPath)) ∪
          {Quiver.Costar.mk (qMap R (ys 0).2.toPath)} := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h ↦ Or.inr h.symm) (fun j h ↦ Or.inl ⟨j, h⟩) i hi,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩) (fun h ↦ ⟨0, h.symm⟩)⟩
    rw [hunion]; exact isFinsetLeftLcm_union (ih (Fin.tail ys) htail hΔ₀)
      (isFinsetLeftLcm_singleton _) hlcm

/-- In a short left-complemented presentation satisfying the dual sharp arrow-cube condition and
matching `lstar` on distinct co-terminal arrows, `finsetTildeDelta lstar hdef R I` is the left-lcm
in `Quotient R` of the image of `I`. -/
theorem isFinsetLeftLcm_finsetTildeDelta [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ)
    (hθ : ∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), Quiver.Costar.mk x ≠ Quiver.Costar.mk y →
      θ x y = (lstar y x).map fun r ↦ ⟨r.1, r.2.toPath⟩)
    {c : V} [DecidableEq (Quiver.Costar ((Quotient.functor R).obj ((Paths.of V).obj c)))]
    (I : Finset (Quiver.Costar c)) : IsFinsetLeftLcm
      (I.image fun x ↦ Quiver.Costar.mk ((Quotient.functor R).map ((Paths.of V).map x.2)))
      (finsetTildeDelta lstar hdef R I).2 := by
  have hr₀ := tildeDeltaPath_isSome_of_injective lstar hdef (equivFin_inj I)
  have hlcm := isFinsetLeftLcm_tildeDeltaPath_aux lstar hR hcube hθ _ (equivFin_inj I)
    (Option.some_get hr₀).symm
  rwa [finset_univ_image_equivFin I (fun x ↦ Quiver.Costar.mk (qMap R x.2.toPath))] at hlcm
end LCCalculus

end CategoryTheory.Garside
