module

public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.Induction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cherkashin–Kulikov–Raigorodskii Bound for Ternary Norm-Three Families

Defines `(k, F)`-forbidden ternary vector families `IsTernaryForbiddenDot` over arbitrary finite
index types `ι : Type*` together with the CKR offset `ckrOffset` and bound `ckrBound`, establishes
the unconditional small-dimension bounds (`1 ≤ n ≤ 4`, with tightness at `n = 3` and `n = 4`) and
forbidden-value `0` sharpness counterexamples (`n = 3` and all `n ≥ 10`), and proves the full
Cherkashin–Kulikov–Raigorodskii (2018) upper bound unconditionally under standard Lean axioms.

## Main declarations

- `Combinatorics.ckrOffset`, `Combinatorics.ckrBound`: periodic offset `c(n)` and upper bound
  `max (6n - 28) (4n - 4c(n))`.
- `Combinatorics.IsTernaryForbiddenDot`: predicate for finite ternary families `V ⊆ {0, ±1}^ι`
  with constant squared norm `k` and distinct pairwise inner products outside `F`.
- `Combinatorics.card_le_ckrBound_of_le_four`, `Combinatorics.card_le_ckrBound_of_card_le_four`,
  `Combinatorics.exists_ternaryForbiddenDot_three_one_three_card_eq_four`,
  `Combinatorics.exists_ternaryForbiddenDot_three_one_four_card_eq_sixteen`: base cases and
  tightness witnesses under standard Lean axioms.
- `Combinatorics.exists_forbidZero_three_gt_ckrBound`,
  `Combinatorics.exists_forbidZero_gt_ckrBound_of_ten_le`: sharpness counterexamples under
  standard Lean axioms showing `{1}` cannot be replaced by `{0}`.
- `Combinatorics.cherkashin_kulikov_raigorodskii_card_le`: unconditional proof of the
  Cherkashin–Kulikov–Raigorodskii (2018) upper bound over arbitrary nonempty finite index types.
- `Combinatorics.card_le_ckrBound_fin`: coordinate-indexed `Fin n` specialization.

## References

* Ilya Lobatskii, Yakov Shubin, *On the maximum number of vectors in $\{0,\pm1\}^n$ with
  forbidden inner products*, arXiv:2606.12178 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### CKR offset, upper bound, and forbidden-inner-product ternary families -/

/-- Periodic offset `c(n)` in the Cherkashin–Kulikov–Raigorodskii bound: `0` if `4 ∣ n`, `1` if
`n ≡ 1 (mod 4)`, and `2` otherwise. -/
def ckrOffset (n : ℕ) : ℕ :=
  if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else 2

/-- Definitional unfolding of `Combinatorics.ckrOffset`. -/
theorem ckrOffset_def (n : ℕ) :
    ckrOffset n = if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else 2 := by rfl

/-- The CKR offset `ckrOffset n` never exceeds `2`. -/
theorem ckrOffset_le_two (n : ℕ) : ckrOffset n ≤ 2 := by
  rw [ckrOffset_def]; split_ifs <;> omega

@[simp] theorem ckrOffset_one : ckrOffset 1 = 1 := by rw [ckrOffset_def]; decide

@[simp] theorem ckrOffset_two : ckrOffset 2 = 2 := by rw [ckrOffset_def]; decide

@[simp] theorem ckrOffset_three : ckrOffset 3 = 2 := by rw [ckrOffset_def]; decide

@[simp] theorem ckrOffset_four : ckrOffset 4 = 0 := by rw [ckrOffset_def]; decide

/-- The Cherkashin–Kulikov–Raigorodskii upper bound `max (6n - 28) (4n - 4c(n))`. -/
def ckrBound (n : ℕ) : ℤ :=
  max (6 * (n : ℤ) - 28) (4 * (n : ℤ) - 4 * (ckrOffset n : ℤ))

/-- Definitional unfolding of `Combinatorics.ckrBound`. -/
theorem ckrBound_def (n : ℕ) :
    ckrBound n = max (6 * (n : ℤ) - 28) (4 * (n : ℤ) - 4 * (ckrOffset n : ℤ)) := by rfl

@[simp] theorem ckrBound_one : ckrBound 1 = 0 := by rw [ckrBound_def, ckrOffset_one]; norm_num

@[simp] theorem ckrBound_two : ckrBound 2 = 0 := by rw [ckrBound_def, ckrOffset_two]; norm_num

@[simp] theorem ckrBound_three : ckrBound 3 = 4 := by rw [ckrBound_def, ckrOffset_three]; norm_num

@[simp] theorem ckrBound_four : ckrBound 4 = 16 := by rw [ckrBound_def, ckrOffset_four]; norm_num

/-- Coarse upper bound `ckrBound n ≤ max (6n - 28) (4n)`. -/
theorem ckrBound_le_max_four_mul (n : ℕ) :
    ckrBound n ≤ max (6 * (n : ℤ) - 28) (4 * (n : ℤ)) := by
  rw [ckrBound_def]; exact max_le_max_left _ (by omega)

/-- A finite ternary vector family `V ⊆ {0, ±1}^ι` is `(k, F)`-forbidden if every vector has
squared norm `k` and distinct vectors never have inner product in `F`. -/
def IsTernaryForbiddenDot {ι : Type*} [Fintype ι] (k : ℤ) (F : Set ℤ)
    (V : Finset (ι → ℤ)) : Prop :=
  (∀ v ∈ V, IsTernarySeq v ∧ v ⬝ᵥ v = k) ∧
    (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → v₁ ⬝ᵥ v₂ ∉ F)

/-- Definitional unfolding of `Combinatorics.IsTernaryForbiddenDot`. -/
theorem isTernaryForbiddenDot_def {ι : Type*} [Fintype ι] (k : ℤ) (F : Set ℤ)
    (V : Finset (ι → ℤ)) :
    IsTernaryForbiddenDot k F V =
      ((∀ v ∈ V, IsTernarySeq v ∧ v ⬝ᵥ v = k) ∧
        (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → v₁ ⬝ᵥ v₂ ∉ F)) := by rfl

/-- Characterization of `Combinatorics.IsTernaryForbiddenDot`. -/
theorem isTernaryForbiddenDot_iff {ι : Type*} [Fintype ι] {k : ℤ} {F : Set ℤ}
    {V : Finset (ι → ℤ)} :
    IsTernaryForbiddenDot k F V ↔
      (∀ v ∈ V, IsTernarySeq v ∧ v ⬝ᵥ v = k) ∧
        (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → v₁ ⬝ᵥ v₂ ∉ F) := by rfl

/-- Every vector in a `(k, F)`-forbidden ternary family is ternary. -/
theorem IsTernaryForbiddenDot.isTernarySeq {ι : Type*} [Fintype ι] {k : ℤ} {F : Set ℤ}
    {V : Finset (ι → ℤ)} (hV : IsTernaryForbiddenDot k F V) {v : ι → ℤ} (hv : v ∈ V) :
    IsTernarySeq v :=
  (hV.1 v hv).1

/-- Every vector in a `(k, F)`-forbidden ternary family has squared norm `k`. -/
theorem IsTernaryForbiddenDot.dotProduct_self {ι : Type*} [Fintype ι] {k : ℤ} {F : Set ℤ}
    {V : Finset (ι → ℤ)} (hV : IsTernaryForbiddenDot k F V) {v : ι → ℤ} (hv : v ∈ V) :
    v ⬝ᵥ v = k :=
  (hV.1 v hv).2

/-- Distinct vectors in a `(k, F)`-forbidden ternary family avoid inner products in `F`. -/
theorem IsTernaryForbiddenDot.dotProduct_notMem {ι : Type*} [Fintype ι] {k : ℤ} {F : Set ℤ}
    {V : Finset (ι → ℤ)} (hV : IsTernaryForbiddenDot k F V) {v₁ v₂ : ι → ℤ}
    (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (hne : v₁ ≠ v₂) : v₁ ⬝ᵥ v₂ ∉ F :=
  hV.2 v₁ hv₁ v₂ hv₂ hne

/-- Subfamilies inherit `IsTernaryForbiddenDot`. -/
theorem IsTernaryForbiddenDot.subset {ι : Type*} [Fintype ι] {k : ℤ} {F : Set ℤ}
    {V W : Finset (ι → ℤ)} (hV : IsTernaryForbiddenDot k F V) (hsub : W ⊆ V) :
    IsTernaryForbiddenDot k F W :=
  ⟨fun v hv ↦ hV.1 v (hsub hv), fun v₁ hv₁ v₂ hv₂ hne ↦ hV.2 v₁ (hsub hv₁) v₂ (hsub hv₂) hne⟩

/-- Enlarging the forbidden set preserves `IsTernaryForbiddenDot` contravariantly. -/
theorem IsTernaryForbiddenDot.mono_forbid {ι : Type*} [Fintype ι] {k : ℤ} {F₁ F₂ : Set ℤ}
    {V : Finset (ι → ℤ)} (hsub : F₁ ⊆ F₂) (hV : IsTernaryForbiddenDot k F₂ V) :
    IsTernaryForbiddenDot k F₁ V :=
  ⟨hV.1, fun v₁ hv₁ v₂ hv₂ hne hmem ↦ hV.2 v₁ hv₁ v₂ hv₂ hne (hsub hmem)⟩

/-! ### Unconditional small-dimension bounds and tightness (`1 ≤ n ≤ 4`) -/

private def vecSupp {ι : Type*} [Fintype ι] (v : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ v i ≠ 0

private theorem mem_vecSupp {ι : Type*} [Fintype ι] {v : ι → ℤ} {i : ι} :
    i ∈ vecSupp v ↔ v i ≠ 0 := by
  simp [vecSupp]

private theorem card_vecSupp_eq_three {ι : Type*} [Fintype ι] {V : Finset (ι → ℤ)}
    (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) {v : ι → ℤ} (hv : v ∈ V) :
    (vecSupp v).card = 3 := by
  have ht : ∀ i : ι, v i * v i = if v i ≠ 0 then 1 else 0 := fun i ↦ by
    rcases (hV.isTernarySeq hv) i with h | h | h <;> simp [h]
  have hsum : v ⬝ᵥ v = ((vecSupp v).card : ℤ) := by
    calc
      v ⬝ᵥ v = ∑ i : ι, v i * v i := rfl
      _ = ∑ i : ι, (if v i ≠ 0 then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ ht i
      _ = ((vecSupp v).card : ℤ) := by simp [vecSupp, Finset.sum_ite]
  have h3 := hV.dotProduct_self hv
  omega

private def flipCoord {n : ℕ} (j : Fin n) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if i = j then -v j else v i

private theorem two_mul_card_le_of_piFinset {n : ℕ} {W : Finset (Fin n → ℤ)}
    (hW : IsTernaryForbiddenDot 3 ({1} : Set ℤ) W) (F : Fin n → Finset ℤ) (j : Fin n)
    (hFj : F j = {-1, 1}) (hsub : W ⊆ Fintype.piFinset F) :
    2 * W.card ≤ (Fintype.piFinset F).card := by
  have hvj : ∀ v ∈ W, v j = -1 ∨ v j = 1 := fun v hv ↦ by
    simpa [hFj] using Fintype.mem_piFinset.mp (hsub hv) j
  have hflip : ∀ v ∈ W, flipCoord j v ∈ Fintype.piFinset F := fun v hv ↦
    Fintype.mem_piFinset.mpr fun i ↦ by
      have hvS := Fintype.mem_piFinset.mp (hsub hv)
      by_cases hij : i = j
      · subst hij; rcases hvj v hv with h | h <;> simp [flipCoord, hFj, h]
      · simp only [flipCoord, hij, ↓reduceIte]; exact hvS i
  have hdisj : Disjoint W (W.image (flipCoord j)) := by
    rw [Finset.disjoint_left]; intro u huW huIm
    rcases Finset.mem_image.mp huIm with ⟨v, hvW, rfl⟩
    have hvj' := hvj v hvW
    have hne : v ≠ flipCoord j v := fun h ↦ by
      have hj := congrFun h j; simp only [flipCoord, ↓reduceIte] at hj
      rcases hvj' with h' | h' <;> omega
    have hsq : v j * v j = 1 := by rcases hvj' with h | h <;> simp [h]
    have hsum : v ⬝ᵥ flipCoord j v = ∑ i : Fin n, (v i * v i - if i = j then (2 : ℤ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = j <;> [ (simp [flipCoord, hi]; linarith); simp [flipCoord, hi] ]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq'] at hsum
    have hself := hW.dotProduct_self hvW
    exact hW.dotProduct_notMem hvW huW hne (by simp_all [dotProduct])
  have hinj : Function.Injective (flipCoord j : (Fin n → ℤ) → Fin n → ℤ) := fun _ _ h ↦ by
    ext i; have hi := congrFun h i; by_cases hij : i = j <;> simp_all [flipCoord]
  have hle := Finset.card_le_card (Finset.union_subset hsub (Finset.image_subset_iff.mpr hflip))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective W hinj] at hle; omega

private theorem card_le_four_of_forbidOne_three {V : Finset (Fin 3 → ℤ)}
    (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) : V.card ≤ 4 := by
  let F : Fin 3 → Finset ℤ := fun _ ↦ ({-1, 1} : Finset ℤ)
  have hScard : (Fintype.piFinset F).card = 8 := by rw [Fintype.card_piFinset]; simp [F]
  have hmemS : V ⊆ Fintype.piFinset F := fun v hv ↦ by
    have hsupp := Finset.eq_univ_of_card (vecSupp v) (by simpa using card_vecSupp_eq_three hV hv)
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    have hne : v i ≠ 0 := by rw [← mem_vecSupp, hsupp]; exact Finset.mem_univ i
    rcases (hV.isTernarySeq hv) i with h | h | h <;> simp [F, h] at hne ⊢
  have := two_mul_card_le_of_piFinset hV F 0 rfl hmemS; omega

private theorem card_le_sixteen_of_forbidOne_four {V : Finset (Fin 4 → ℤ)}
    (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) : V.card ≤ 16 := by
  have hfiber : ∀ i₀ : Fin 4, (V.filter fun v ↦ v i₀ = 0).card ≤ 4 := fun i₀ ↦ by
    let j₀ : Fin 4 := if i₀ = 0 then 1 else 0
    have hj₀ : j₀ ≠ i₀ := by
      dsimp [j₀]; split_ifs with h <;> [exact h ▸ (by decide); exact Ne.symm h]
    let F : Fin 4 → Finset ℤ := fun i ↦ if i = i₀ then ({0} : Finset ℤ) else {-1, 1}
    have hScard : (Fintype.piFinset F).card = 8 := by
      rw [Fintype.card_piFinset]; fin_cases i₀ <;> simp [F, Fin.prod_univ_four]
    have hmemS : V.filter (fun v ↦ v i₀ = 0) ⊆ Fintype.piFinset F := fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hvV, hvi₀⟩
      have hsupp : vecSupp v = Finset.univ.erase i₀ := Finset.eq_of_subset_of_card_le
        (fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ (mem_vecSupp.mp hk) (h ▸ hvi₀),
          Finset.mem_univ k⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          card_vecSupp_eq_three hV hvV])
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_; dsimp [F]; split_ifs with hi
      · subst hi; simp [hvi₀]
      · have hne : v i ≠ 0 := by rw [← mem_vecSupp, hsupp]; simp [hi]
        rcases (hV.isTernarySeq hvV) i with h | h | h <;> simp [h] at hne ⊢
    have := two_mul_card_le_of_piFinset (hV.subset (Finset.filter_subset _ _)) F j₀
      (by dsimp [F]; simp [hj₀]) hmemS; omega
  calc
    V.card ≤ (Finset.univ.biUnion (fun i₀ : Fin 4 ↦ V.filter fun v ↦ v i₀ = 0)).card :=
      Finset.card_le_card fun v hv ↦ by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (vecSupp v).card < (Finset.univ : Finset (Fin 4)).card by
            simp [card_vecSupp_eq_three hV hv])
        exact Finset.mem_biUnion.mpr
          ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv, by simpa [mem_vecSupp] using hi₀⟩⟩
    _ ≤ ∑ i₀ : Fin 4, (V.filter fun v ↦ v i₀ = 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _i₀ : Fin 4, 4 := Finset.sum_le_sum fun i₀ _ ↦ hfiber i₀
    _ = 16 := by simp

/-- Unconditional small-dimension case (`1 ≤ n ≤ 4`) of the Cherkashin–Kulikov–Raigorodskii
bound on `Fin n → ℤ`. -/
theorem card_le_ckrBound_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {V : Finset (Fin n → ℤ)} (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) :
    (V.card : ℤ) ≤ ckrBound n := by
  have hle2 {m : ℕ} (hm : m ≤ 2) {W : Finset (Fin m → ℤ)}
      (hW : IsTernaryForbiddenDot 3 ({1} : Set ℤ) W) : W = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have := card_vecSupp_eq_three hW hv
      have := (Finset.card_le_card (Finset.subset_univ (vecSupp v))).trans (Finset.card_fin m).le
      omega
  match n with
  | 0 => omega
  | 1 => rw [hle2 (by omega) hV, Finset.card_empty, ckrBound_one]; simp
  | 2 => rw [hle2 (by omega) hV, Finset.card_empty, ckrBound_two]; simp
  | 3 => rw [ckrBound_three]; exact_mod_cast card_le_four_of_forbidOne_three hV
  | 4 => rw [ckrBound_four]; exact_mod_cast card_le_sixteen_of_forbidOne_four hV
  | _ + 5 => omega

/-- Unconditional small-dimension case (`1 ≤ Fintype.card ι ≤ 4`) over an arbitrary finite index
type `ι : Type*`. -/
theorem card_le_ckrBound_of_card_le_four {ι : Type*} [Fintype ι]
    (h1 : 1 ≤ Fintype.card ι) (h4 : Fintype.card ι ≤ 4) {V : Finset (ι → ℤ)}
    (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) :
    (V.card : ℤ) ≤ ckrBound (Fintype.card ι) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let V' : Finset (Fin (Fintype.card ι) → ℤ) := V.image (· ∘ e)
  have hinj : Function.Injective (fun v : ι → ℤ ↦ v ∘ e) := fun _ _ h ↦
    funext fun x ↦ by simpa [e] using congrFun h (e.symm x)
  have hV' : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V' := by
    rw [isTernaryForbiddenDot_iff]
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      refine ⟨fun i ↦ (hV.isTernarySeq hv) (e i), ?_⟩
      change (∑ i : Fin (Fintype.card ι), v (e i) * v (e i)) = 3
      rw [Fintype.sum_equiv e _ (fun j ↦ v j * v j) (fun _ ↦ rfl)]
      exact hV.dotProduct_self hv
    · rcases Finset.mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
      have hv_ne : v₁ ≠ v₂ := fun heq ↦ hne (by rw [heq])
      have hdot : (v₁ ∘ e) ⬝ᵥ (v₂ ∘ e) = v₁ ⬝ᵥ v₂ :=
        Fintype.sum_equiv e _ (fun j ↦ v₁ j * v₂ j) (fun _ ↦ rfl)
      rw [hdot]
      exact hV.dotProduct_notMem hv₁ hv₂ hv_ne
  have hcard : V'.card = V.card := Finset.card_image_of_injective V hinj
  rw [← hcard]
  exact card_le_ckrBound_of_le_four h1 h4 hV'

private def witnessThreeVec (p : Bool × Bool) : Fin 3 → ℤ :=
  let s₁ : ℤ := if p.1 then 1 else -1
  let s₂ : ℤ := if p.2 then 1 else -1
  fun i ↦ if i = 0 then s₁ else if i = 1 then s₂ else s₁ * s₂

private theorem witnessThreeVec_dot (a₁ b₁ a₂ b₂ : Bool) :
    witnessThreeVec (a₁, b₁) ⬝ᵥ witnessThreeVec (a₂, b₂) =
      if a₁ = a₂ ∧ b₁ = b₂ then 3 else -1 := by
  rw [dotProduct, Fin.sum_univ_three]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [witnessThreeVec]

/-- Tightness at `n = 3`: there exists a `(3, {1})`-forbidden ternary family in `Fin 3 → ℤ`
of cardinality `4 = ckrBound 3`. -/
theorem exists_ternaryForbiddenDot_three_one_three_card_eq_four :
    ∃ V : Finset (Fin 3 → ℤ),
      IsTernaryForbiddenDot 3 ({1} : Set ℤ) V ∧ (V.card : ℤ) = ckrBound 3 := by
  let V : Finset (Fin 3 → ℤ) := (Finset.univ : Finset (Bool × Bool)).image witnessThreeVec
  have hinj : Function.Injective witnessThreeVec := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hdot : witnessThreeVec (a₁, b₁) ⬝ᵥ witnessThreeVec (a₂, b₂) = 3 := by
      rw [h]; simpa using witnessThreeVec_dot a₂ b₂ a₂ b₂
    rw [witnessThreeVec_dot] at hdot
    split_ifs at hdot with hab
    simp [hab.1, hab.2]
  refine ⟨V, isTernaryForbiddenDot_iff.mpr ⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hne ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hv with ⟨⟨a, b⟩, _, rfl⟩
    refine ⟨fun i ↦ ?_, by simpa using witnessThreeVec_dot a b a b⟩
    cases a <;> cases b <;> fin_cases i <;> simp [witnessThreeVec]
  · rcases Finset.mem_image.mp hv₁ with ⟨⟨a₁, b₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨⟨a₂, b₂⟩, _, rfl⟩
    rw [witnessThreeVec_dot]
    split_ifs with h
    · exact absurd (by simp [h.1, h.2]) hne
    · simp
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, ckrBound_three]
    norm_num

private def witnessFourVec (p : Fin 4 × Bool × Bool) : Fin 4 → ℤ :=
  let i₀ := p.1
  let s₁ : ℤ := if p.2.1 then 1 else -1
  let s₂ : ℤ := if p.2.2 then 1 else -1
  fun i ↦ if i = i₀ then 0 else if i = i₀ + 1 then s₁ else if i = i₀ + 2 then s₂ else s₁ * s₂

private theorem witnessFourVec_zero (i₀ : Fin 4) (b₁ b₂ : Bool) :
    witnessFourVec (i₀, b₁, b₂) i₀ = 0 := by simp [witnessFourVec]

private theorem witnessFourVec_ne_zero {i₀ : Fin 4} {b₁ b₂ : Bool} {i : Fin 4} (hi : i ≠ i₀) :
    witnessFourVec (i₀, b₁, b₂) i = -1 ∨ witnessFourVec (i₀, b₁, b₂) i = 1 := by
  cases b₁ <;> cases b₂ <;> dsimp [witnessFourVec] <;> split_ifs with h0 <;> simp_all

private theorem witnessFourVec_dot_same (i₀ : Fin 4) (a₁ b₁ a₂ b₂ : Bool) :
    witnessFourVec (i₀, a₁, b₁) ⬝ᵥ witnessFourVec (i₀, a₂, b₂) =
      if a₁ = a₂ ∧ b₁ = b₂ then 3 else -1 := by
  have hshift (f : Fin 4 → ℤ) :
      ∑ i : Fin 4, f i = f i₀ + f (i₀ + 1) + f (i₀ + 2) + f (i₀ + 3) := by
    fin_cases i₀ <;> simp [Fin.sum_univ_four] <;> omega
  have h0 : i₀ + 1 ≠ i₀ ∧ i₀ + 2 ≠ i₀ ∧ i₀ + 3 ≠ i₀ ∧ i₀ + 2 ≠ i₀ + 1 ∧ i₀ + 3 ≠ i₀ + 1 ∧
      i₀ + 3 ≠ i₀ + 2 := by fin_cases i₀ <;> decide
  rw [dotProduct, hshift]; simp only [witnessFourVec, ↓reduceIte, h0.1, h0.2.1, h0.2.2.1,
    h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num

private theorem witnessFourVec_injective : Function.Injective witnessFourVec := by
  rintro ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ h
  have hi₀ : i₁ = i₂ := by
    by_contra hne; have hval := congrFun h i₁; rw [witnessFourVec_zero] at hval
    rcases witnessFourVec_ne_zero (i₀ := i₂) (b₁ := a₂) (b₂ := b₂) hne with h' | h' <;> omega
  subst hi₀
  have hdot : witnessFourVec (i₁, a₁, b₁) ⬝ᵥ witnessFourVec (i₁, a₂, b₂) =
      witnessFourVec (i₁, a₁, b₁) ⬝ᵥ witnessFourVec (i₁, a₁, b₁) := by rw [h]
  rw [witnessFourVec_dot_same, witnessFourVec_dot_same] at hdot
  simp only [and_self, ↓reduceIte] at hdot; split_ifs at hdot with hab; simp [hab.1, hab.2]

/-- Tightness at `n = 4`: there exists a `(3, {1})`-forbidden ternary family in `Fin 4 → ℤ`
of cardinality `16 = ckrBound 4`. -/
theorem exists_ternaryForbiddenDot_three_one_four_card_eq_sixteen :
    ∃ V : Finset (Fin 4 → ℤ),
      IsTernaryForbiddenDot 3 ({1} : Set ℤ) V ∧ (V.card : ℤ) = ckrBound 4 := by
  let V : Finset (Fin 4 → ℤ) := (Finset.univ : Finset (Fin 4 × Bool × Bool)).image witnessFourVec
  refine ⟨V, isTernaryForbiddenDot_iff.mpr ⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hne ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hv with ⟨⟨i₀, b₁, b₂⟩, _, rfl⟩
    refine ⟨fun i ↦ ?_, by simpa using witnessFourVec_dot_same i₀ b₁ b₂ b₁ b₂⟩
    by_cases hi : i = i₀; · subst hi; exact Or.inr (Or.inl (witnessFourVec_zero i b₁ b₂))
    · rcases witnessFourVec_ne_zero (i₀ := i₀) (b₁ := b₁) (b₂ := b₂) hi with h | h <;>
        [exact Or.inr (Or.inr h); exact Or.inl h]
  · rcases Finset.mem_image.mp hv₁ with ⟨⟨i₁, a₁, b₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨⟨i₂, a₂, b₂⟩, _, rfl⟩
    rw [Set.mem_singleton_iff]
    by_cases hi : i₁ = i₂
    · subst hi; rw [witnessFourVec_dot_same]
      simp [show ¬ (a₁ = a₂ ∧ b₁ = b₂) from fun ⟨ha, hb⟩ ↦ hne (by simp [ha, hb])]
    · let U := (Finset.univ.erase i₁).erase i₂
      have hUcard : U.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rcases Finset.card_eq_two.mp hUcard with ⟨c, d, hcd, hset⟩
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₂⟩)]
      simp only [witnessFourVec_zero, zero_mul, mul_zero, zero_add]
      change ∑ i ∈ U, _ ≠ 1; rw [hset, Finset.sum_pair hcd]
      have hodd (x : Fin 4) (hx : x ∈ U) :
          (witnessFourVec (i₁, a₁, b₁) x * witnessFourVec (i₂, a₂, b₂) x) % 2 = 1 := by
        have hx2 := Finset.mem_erase.mp hx; have hx1 := Finset.mem_erase.mp hx2.2
        rcases witnessFourVec_ne_zero (i₀ := i₁) (b₁ := a₁) (b₂ := b₁) hx1.1 with h1 | h1 <;>
          rcases witnessFourVec_ne_zero (i₀ := i₂) (b₁ := a₂) (b₂ := b₂) hx2.1 with h2 | h2 <;>
          simp [h1, h2]
      have := hodd c (hset ▸ Finset.mem_insert_self c {d})
      have := hodd d (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)); omega
  · rw [Finset.card_image_of_injective _ witnessFourVec_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ckrBound_four]
    norm_num

/-! ### Unconditional sharpness counterexamples for forbidding `0` instead of `1` -/

/-- Sharpness at `n = 3`: replacing the forbidden inner product `1` by `0` fails `ckrBound 3`,
witnessed by `{-1, 1}^3` of cardinality `8 > 4`. -/
theorem exists_forbidZero_three_gt_ckrBound :
    ∃ V : Finset (Fin 3 → ℤ),
      IsTernaryForbiddenDot 3 ({0} : Set ℤ) V ∧ ckrBound 3 < (V.card : ℤ) := by
  let V : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦ ({-1, 1} : Finset ℤ)
  have hmem {v : Fin 3 → ℤ} : v ∈ V ↔ ∀ i : Fin 3, v i = -1 ∨ v i = 1 := by simp [V]
  refine ⟨V, isTernaryForbiddenDot_iff.mpr ⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ _ ↦ ?_⟩, ?_⟩
  · have hv' := hmem.mp hv
    have hsq (i : Fin 3) : v i * v i = 1 := by rcases hv' i with h | h <;> simp [h]
    refine ⟨fun i ↦ by rcases hv' i with h | h <;> [exact Or.inr (Or.inr h); exact Or.inl h], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, hsq 0, hsq 1, hsq 2]
  · have hodd (i : Fin 3) : (v₁ i * v₂ i) % 2 = 1 := by
      rcases hmem.mp hv₁ i with h1 | h1 <;> rcases hmem.mp hv₂ i with h2 | h2 <;> simp [h1, h2]
    have := hodd 0; have := hodd 1; have := hodd 2
    rw [Set.mem_singleton_iff]
    simp only [dotProduct, Fin.sum_univ_three]; omega
  · have hcard : V.card = 8 := by rw [Fintype.card_piFinset]; norm_num
    rw [hcard, ckrBound_three]; norm_num

private def stdBasis {n : ℕ} (i : Fin n) : Fin n → ℤ := fun j ↦ if j = i then 1 else 0

private def forbidZeroPairFamily (n : ℕ) : Finset (Fin n → ℤ) :=
  if hn : 1 ≤ n then
    (Finset.univ.filter fun p : Fin n × Fin n ↦ 0 < p.1.val ∧ p.1 < p.2).image
      fun p ↦ stdBasis ⟨0, hn⟩ + stdBasis p.1 + stdBasis p.2
  else ∅

/-- Sharpness for all `n ≥ 10`: replacing the forbidden inner product `1` by `0` fails
`ckrBound n`, witnessed by `{e₀ + eᵢ + eⱼ : 0 < i < j < n}` of cardinality `(n - 1).choose 2`. -/
theorem exists_forbidZero_gt_ckrBound_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ∃ V : Finset (Fin n → ℤ),
      IsTernaryForbiddenDot 3 ({0} : Set ℤ) V ∧ ckrBound n < (V.card : ℤ) := by
  have hn1 : 1 ≤ n := by omega
  have hcoord : ∀ {v : Fin n → ℤ}, v ∈ forbidZeroPairFamily n →
      (∀ k : Fin n, 0 ≤ v k) ∧ v ⟨0, hn1⟩ = 1 ∧ IsTernarySeq v ∧ v ⬝ᵥ v = 3 := by
    intro v hv; dsimp only [forbidZeroPairFamily] at hv; split_ifs at hv
    rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, hp, rfl⟩
    dsimp only at *; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h0i : (⟨0, hn1⟩ : Fin n) ≠ i := Fin.ne_of_lt hp.1
    have h0j : (⟨0, hn1⟩ : Fin n) ≠ j := Fin.ne_of_lt (lt_trans hp.1 hp.2)
    have hij : i ≠ j := ne_of_lt hp.2
    have h01 (k : Fin n) : (stdBasis ⟨0, hn1⟩ + stdBasis i + stdBasis j) k = 0 ∨
        (stdBasis ⟨0, hn1⟩ + stdBasis i + stdBasis j) k = 1 := by
      simp only [Pi.add_apply, stdBasis]
      by_cases hk0 : k = ⟨0, hn1⟩; · simp [hk0, h0i, h0j]
      · by_cases hki : k = i; · simp [hki, h0i.symm, hij]
        · by_cases hkj : k = j <;> simp [hk0, hki, hkj, h0j.symm, hij.symm]
    refine ⟨fun k ↦ by rcases h01 k with h | h <;> omega, by simp [stdBasis, h0i, h0j],
      fun k ↦ by rcases h01 k with h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h], ?_⟩
    simp only [add_dotProduct, dotProduct_add]
    have hdot_sb (a b : Fin n) : stdBasis a ⬝ᵥ stdBasis b = if a = b then 1 else 0 := by
      rw [dotProduct, Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [stdBasis, hab]
      · intro c _ hca; simp [stdBasis, hca]
      · intro hna; exact absurd (Finset.mem_univ a) hna
    simp [hdot_sb, h0i, h0j, hij, h0i.symm, h0j.symm, hij.symm]
  have hcard : (forbidZeroPairFamily n).card = (n - 1).choose 2 := by
    have hbij : ((Finset.univ.erase (⟨0, hn1⟩ : Fin n)).powersetCard 2).card =
        (forbidZeroPairFamily n).card := by
      refine Finset.card_bij (fun s _ ↦ stdBasis ⟨0, hn1⟩ + ∑ i ∈ s, stdBasis i) ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
        have ha0 := (Finset.mem_erase.mp (hs.1 (Finset.mem_insert_self a {b}))).1
        have hb0 := (Finset.mem_erase.mp (hs.1 (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self b)))).1
        dsimp only [forbidZeroPairFamily]; split_ifs
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact Finset.mem_image.mpr ⟨(a, b), by simp [Nat.pos_of_ne_zero fun h ↦
            ha0 (Fin.ext h), hlt], by simp [Finset.sum_pair hab, add_assoc]⟩
        · exact Finset.mem_image.mpr ⟨(b, a), by simp [Nat.pos_of_ne_zero fun h ↦
            hb0 (Fin.ext h), hlt], by rw [Finset.sum_pair hab, add_comm (stdBasis a), ← add_assoc]⟩
      · intro s₁ _ s₂ _ heq; ext x; have hx := congrFun (add_left_cancel heq) x
        simp only [Finset.sum_apply, stdBasis, Finset.sum_ite_eq] at hx
        split_ifs at hx <;> simp_all
      · intro v hv; dsimp only [forbidZeroPairFamily] at hv; split_ifs at hv
        rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, hp, rfl⟩
        dsimp only at *; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
          Finset.card_pair (ne_of_lt hp.2)⟩, by simp [Finset.sum_pair (ne_of_lt hp.2), add_assoc]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_erase.mpr
          ⟨by first | exact Fin.ne_of_gt hp.1 | exact Fin.ne_of_gt (lt_trans hp.1 hp.2),
            Finset.mem_univ _⟩
    rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  refine ⟨forbidZeroPairFamily n, isTernaryForbiddenDot_iff.mpr
      ⟨fun v hv ↦ ⟨(hcoord hv).2.2.1, (hcoord hv).2.2.2⟩, fun v₁ hv₁ v₂ hv₂ _ ↦ ?_⟩, ?_⟩
  · rcases hcoord hv₁ with ⟨h1nn, h1z, _, _⟩; rcases hcoord hv₂ with ⟨h2nn, h2z, _, _⟩
    have hsingle : v₁ ⟨0, hn1⟩ * v₂ ⟨0, hn1⟩ ≤ ∑ k : Fin n, v₁ k * v₂ k :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (h1nn k) (h2nn k)) (Finset.mem_univ _)
    rw [h1z, h2z, mul_one] at hsingle
    change (1 : ℤ) ≤ v₁ ⬝ᵥ v₂ at hsingle
    rw [Set.mem_singleton_iff]; omega
  · rw [hcard]
    have hchoose_int : 2 * (((n - 1).choose 2 : ℕ) : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
      have h2 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
        rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self (n - 1) with ⟨k, hk⟩
        rw [hk, show k + k = 2 * k by omega, Nat.mul_div_right _ (by omega),
          show 2 * k = k + k by omega, ← hk, Nat.sub_sub]
      have hcast := congrArg (Nat.cast (R := ℤ)) h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
      exact hcast
    by_cases hn10 : n = 10
    · subst hn10; rw [ckrBound_def, ckrOffset_def]; decide
    · have hn11 : (11 : ℤ) ≤ n := by omega
      have h1 : 6 * (n : ℤ) - 28 < (((n - 1).choose 2 : ℕ) : ℤ) := by nlinarith
      have h2 : 4 * (n : ℤ) < (((n - 1).choose 2 : ℕ) : ℤ) := by nlinarith
      have hbound := ckrBound_le_max_four_mul n; omega

/-! ### Cherkashin–Kulikov–Raigorodskii theorem and coordinate specialization -/

/-- **Cherkashin–Kulikov–Raigorodskii theorem** (`Discrete Appl. Math.` 243, 2018, Theorem 1):
for every nonempty finite index set `ι` (`1 ≤ Fintype.card ι`) and every ternary family
`V ⊆ {0, ±1}^ι` of norm-`√3` vectors (`(v, v) = 3`) avoiding pairwise inner product `1`,
`|V| ≤ max (6|ι| - 28) (4|ι| - 4c(|ι|))`. -/
theorem cherkashin_kulikov_raigorodskii_card_le
    {ι : Type*} [Fintype ι] (hι : 1 ≤ Fintype.card ι) {V : Finset (ι → ℤ)}
    (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) :
    (V.card : ℤ) ≤ ckrBound (Fintype.card ι) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let V' : Finset (Fin (Fintype.card ι) → ℤ) := V.image (· ∘ e)
  have hinj : Function.Injective (fun v : ι → ℤ ↦ v ∘ e) := fun _ _ h ↦
    funext fun x ↦ by simpa [e] using congrFun h (e.symm x)
  have hV' : CKR.IsCKRFamily V' := by
    rw [CKR.isCKRFamily_iff]
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      refine ⟨fun i ↦ (hV.isTernarySeq hv) (e i), ?_⟩
      change (∑ i : Fin (Fintype.card ι), v (e i) * v (e i)) = 3
      rw [Fintype.sum_equiv e _ (fun j ↦ v j * v j) (fun _ ↦ rfl)]
      exact hV.dotProduct_self hv
    · rcases Finset.mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
      have hv_ne : v₁ ≠ v₂ := fun heq ↦ hne (by rw [heq])
      have hdot : (v₁ ∘ e) ⬝ᵥ (v₂ ∘ e) = v₁ ⬝ᵥ v₂ :=
        Fintype.sum_equiv e _ (fun j ↦ v₁ j * v₂ j) (fun _ ↦ rfl)
      rw [hdot]
      exact hV.dotProduct_notMem hv₁ hv₂ hv_ne
  have hcard : V'.card = V.card := Finset.card_image_of_injective V hinj
  have hbound : CKR.ckrFormula (Fintype.card ι) = ckrBound (Fintype.card ι) := by
    rw [CKR.ckrFormula_def, ckrBound_def, ckrOffset_def]; split_ifs <;> rfl
  rw [← hcard, ← hbound]
  exact CKR.card_le_ckrFormula hι hV'

/-- Coordinate-indexed `Fin n` specialization of the Cherkashin–Kulikov–Raigorodskii bound. -/
theorem card_le_ckrBound_fin {n : ℕ} (hn : 1 ≤ n) {V : Finset (Fin n → ℤ)}
    (hV : IsTernaryForbiddenDot 3 ({1} : Set ℤ) V) : (V.card : ℤ) ≤ ckrBound n := by
  simpa using cherkashin_kulikov_raigorodskii_card_le (ι := Fin n) (by simpa using hn) hV

end Combinatorics
