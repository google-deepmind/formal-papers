module

public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Intercalate Matrices and Consistent Signings

An $r \times s$ matrix $M$ with entries (colors) in $\gamma$ is an *intercalate matrix* if entries
are distinct along each row and along each column, and $M_{i,j} = M_{i',j'}$ implies
$M_{i,j'} = M_{i',j}$ (the intercalacy condition). A sign table $\varepsilon : \alpha \to \beta \to
\mathbb{Z}$ with entries in $\{\pm 1\}$ is a *consistent signing* of $M$ if every $2 \times 2$
monochromatic rectangle $M_{i,j} = M_{i',j'}$ ($i \ne i'$, $j \ne j'$) satisfies
$\varepsilon_{i,j} \varepsilon_{i,j'} \varepsilon_{i',j} \varepsilon_{i',j'} = -1$.

Consistently signed $r \times s$ intercalate matrices with $n$ colors correspond precisely to
integer composition formulas $[r, s, n]_{\mathbb{Z}}$ of quadratic forms (Yuzvinsky 1981, Yiu 1987,
Shapiro 2000).

## Main declarations

* `Matrix.IsIntercalate`, `Matrix.isIntercalate_def`, `Matrix.isIntercalate_iff`: the intercalate
  predicate for matrices `Matrix α β γ`, with invariance under injective submatrix extraction,
  injective color relabeling, and transposition.
* `Matrix.IsIntercalate.even_card_rowInter`: any two rows of a finite intercalate matrix share an
  even number of colors.
* `Matrix.colorCount`, `Matrix.colorCount_def`: number of distinct colors appearing in a finite
  matrix, with submatrix, map, transpose, and row-size lower bounds.
* `Matrix.IsConsistentlySigned`, `Matrix.isConsistentlySigned_def`,
  `Matrix.isConsistentlySigned_iff`: consistent signing predicate with submatrix, relabeling,
  transposition, and row/column/color sign-flip invariance (`IsConsistentlySigned.signFlip`).
* `Matrix.quaternionIntercalateMatrix`, `Matrix.quaternionIntercalateSign`: the canonical
  `4 × 4` quaternion `[4, 4, 4]_ℤ` consistently signed intercalate matrix.
* `Matrix.yiuIntercalateMatrix`, `Matrix.yiuIntercalateSign`: Yiu's canonical `10 × 10`
  consistently signed intercalate matrix with `16` colors (`[10, 10, 16]_ℤ`).

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

/-! ### Intercalate matrices and color counts -/

section Intercalate

variable {α β γ : Type*}

/-- A matrix `M : Matrix α β γ` is an *intercalate matrix* if entries are distinct along every row
and every column, and `M i j = M i' j'` implies `M i j' = M i' j`. -/
@[expose] def IsIntercalate (M : Matrix α β γ) : Prop :=
  (∀ i, Function.Injective (M i)) ∧
    (∀ j, Function.Injective (fun i ↦ M i j)) ∧
    (∀ i j i' j', M i j = M i' j' → M i j' = M i' j)

/-- Definitional unfolding of `Matrix.IsIntercalate`. -/
theorem isIntercalate_def (M : Matrix α β γ) :
    M.IsIntercalate =
      ((∀ i, Function.Injective (M i)) ∧
        (∀ j, Function.Injective (fun i ↦ M i j)) ∧
        (∀ i j i' j', M i j = M i' j' → M i j' = M i' j)) := rfl

/-- Characterization of `Matrix.IsIntercalate`. -/
@[grind =]
theorem isIntercalate_iff {M : Matrix α β γ} :
    M.IsIntercalate ↔
      (∀ i, Function.Injective (M i)) ∧
        (∀ j, Function.Injective (fun i ↦ M i j)) ∧
        (∀ i j i' j', M i j = M i' j' → M i j' = M i' j) := Iff.rfl

theorem IsIntercalate.inj_row {M : Matrix α β γ} (hM : M.IsIntercalate) (i : α) :
    Function.Injective (M i) := hM.1 i

theorem IsIntercalate.inj_col {M : Matrix α β γ} (hM : M.IsIntercalate) (j : β) :
    Function.Injective (fun i ↦ M i j) := hM.2.1 j

theorem IsIntercalate.intercalate {M : Matrix α β γ} (hM : M.IsIntercalate)
    {i i' : α} {j j' : β} (h : M i j = M i' j') : M i j' = M i' j :=
  hM.2.2 i j i' j' h

/-- Any submatrix indexed by injective row and column embeddings of an intercalate matrix is
intercalate. -/
theorem IsIntercalate.submatrix {α' β' : Type*} {M : Matrix α β γ} (hM : M.IsIntercalate)
    {e₁ : α' → α} (he₁ : Function.Injective e₁)
    {e₂ : β' → β} (he₂ : Function.Injective e₂) :
    (M.submatrix e₁ e₂).IsIntercalate := by
  refine ⟨fun i j₁ j₂ h ↦ he₂ (hM.inj_row (e₁ i) h),
    fun j i₁ i₂ h ↦ he₁ (hM.inj_col (e₂ j) h),
    fun _ _ _ _ h ↦ hM.intercalate h⟩

/-- Relabeling colors by an injective map preserves `Matrix.IsIntercalate`. -/
theorem IsIntercalate.map {γ' : Type*} {M : Matrix α β γ} (hM : M.IsIntercalate)
    {f : γ → γ'} (hf : Function.Injective f) :
    (M.map f).IsIntercalate := by
  refine ⟨fun i j₁ j₂ h ↦ hM.inj_row i (hf h),
    fun j i₁ i₂ h ↦ hM.inj_col j (hf h),
    fun _ _ _ _ h ↦ congrArg f (hM.intercalate (hf h))⟩

/-- Injectivity-preserving color relabeling preserves and reflects `Matrix.IsIntercalate`. -/
theorem isIntercalate_map_iff {γ' : Type*} {M : Matrix α β γ} {f : γ → γ'}
    (hf : Function.Injective f) :
    (M.map f).IsIntercalate ↔ M.IsIntercalate := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map hf⟩
  refine ⟨fun i j₁ j₂ h₁ ↦ h.inj_row i (congrArg f h₁),
    fun j i₁ i₂ h₁ ↦ h.inj_col j (congrArg f h₁),
    fun _ _ _ _ h₁ ↦ hf (h.intercalate (congrArg f h₁))⟩

/-- Transposition preserves `Matrix.IsIntercalate`. -/
theorem IsIntercalate.transpose {M : Matrix α β γ} (hM : M.IsIntercalate) :
    Mᵀ.IsIntercalate :=
  ⟨fun j _ _ h ↦ hM.inj_col j h,
    fun i _ _ h ↦ hM.inj_row i h,
    fun _ _ _ _ h ↦ (hM.intercalate h).symm⟩

/-- Transposition preserves and reflects `Matrix.IsIntercalate`. -/
@[simp]
theorem isIntercalate_transpose_iff {M : Matrix α β γ} :
    Mᵀ.IsIntercalate ↔ M.IsIntercalate :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

private lemma even_card_of_fixedPointFree_invol {β : Type*}
    (s : Finset β) (τ : β → β)
    (hmem : ∀ b ∈ s, τ b ∈ s)
    (hinvol : ∀ b ∈ s, τ (τ b) = b)
    (hne : ∀ b ∈ s, τ b ≠ b) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨b, hb⟩
    · rw [Finset.card_empty] at hn
      subst hn
      exact ⟨0, rfl⟩
    · let s' := (s.erase b).erase (τ b)
      have htb_mem : τ b ∈ s := hmem b hb
      have htb_ne : τ b ≠ b := hne b hb
      have htb_erase : τ b ∈ s.erase b := Finset.mem_erase.mpr ⟨htb_ne, htb_mem⟩
      have hs'_card : s'.card + 2 = s.card := by
        have h1 : (s.erase b).card + 1 = s.card := Finset.card_erase_add_one hb
        have h2 : s'.card + 1 = (s.erase b).card := Finset.card_erase_add_one htb_erase
        omega
      have hs'_mem : ∀ x ∈ s', τ x ∈ s' := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hx_ne_tb, hx_er⟩
        rcases Finset.mem_erase.mp hx_er with ⟨hx_ne_b, hx_s⟩
        refine Finset.mem_erase.mpr ⟨fun htx ↦ hx_ne_b ?_, Finset.mem_erase.mpr
          ⟨fun htx ↦ hx_ne_tb ?_, hmem x hx_s⟩⟩
        · have h1 := congrArg τ htx
          rw [hinvol x hx_s, hinvol b hb] at h1
          exact h1
        · have h1 := congrArg τ htx
          rw [hinvol x hx_s] at h1
          exact h1
      have heven : Even s'.card :=
        ih s'.card (by omega) s' hs'_mem
          (fun x hx ↦ hinvol x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx ↦ hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
      rw [← hn, ← hs'_card]
      exact heven.add (by decide)

/-- Any two distinct rows of a finite intercalate matrix share an even number of colors. -/
theorem IsIntercalate.even_card_rowInter [Fintype β] [DecidableEq γ]
    {M : Matrix α β γ} (hM : M.IsIntercalate) {i₁ i₂ : α} (hi : i₁ ≠ i₂) :
    Even ((Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card) := by
  classical
  let J : Finset β := Finset.univ.filter fun j ↦ M i₁ j ∈ Finset.univ.image (M i₂)
  have hbij : J.card = (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card := by
    refine Finset.card_bij (fun j _ ↦ M i₁ j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h
      exact hM.inj_row i₁ h
    · intro c hc
      rcases Finset.mem_inter.mp hc with ⟨hc₁, hc₂⟩
      rcases Finset.mem_image.mp hc₁ with ⟨j, _, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc₂⟩, rfl⟩
  rw [← hbij]
  let τ : β → β := fun j ↦
    if h : ∃ j', M i₁ j = M i₂ j' then h.choose else j
  have hτ_eq : ∀ j ∈ J, M i₂ (τ j) = M i₁ j := by
    intro j hj
    have hex : ∃ j', M i₁ j = M i₂ j' := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨j', _, hj'⟩
      exact ⟨j', hj'.symm⟩
    change M i₂ (if h : ∃ j', M i₁ j = M i₂ j' then h.choose else j) = M i₁ j
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec.symm
  refine even_card_of_fixedPointFree_invol J τ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact hM.intercalate (hτ_eq j hj)
  · intro j hj
    have hmem : τ j ∈ J := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
      exact hM.intercalate (hτ_eq j hj)
    have heq : M i₂ (τ (τ j)) = M i₂ j := by
      rw [hτ_eq (τ j) hmem]
      exact (hM.intercalate (hτ_eq j hj)).symm
    exact hM.inj_row i₂ heq
  · intro j hj hfix
    have h1 := hτ_eq j hj
    rw [hfix] at h1
    exact hi (hM.inj_col j h1.symm)

/-- Number of distinct colors appearing in a finite matrix `M : Matrix α β γ`. -/
@[expose] def colorCount [Fintype α] [Fintype β] [DecidableEq γ] (M : Matrix α β γ) : ℕ :=
  (Finset.univ.image (fun p : α × β ↦ M p.1 p.2)).card

/-- Definitional unfolding of `Matrix.colorCount`. -/
theorem colorCount_def [Fintype α] [Fintype β] [DecidableEq γ] (M : Matrix α β γ) :
    M.colorCount = (Finset.univ.image (fun p : α × β ↦ M p.1 p.2)).card := rfl

theorem colorCount_le_card_prod [Fintype α] [Fintype β] [DecidableEq γ]
    (M : Matrix α β γ) : M.colorCount ≤ Fintype.card α * Fintype.card β := by
  rw [colorCount_def]
  calc
    (Finset.univ.image (fun p : α × β ↦ M p.1 p.2)).card ≤ (Finset.univ : Finset (α × β)).card :=
      Finset.card_image_le
    _ = Fintype.card α * Fintype.card β := by simp

theorem colorCount_submatrix_le {α' β' : Type*} [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [DecidableEq γ]
    (M : Matrix α β γ) (e₁ : α' → α) (e₂ : β' → β) :
    (M.submatrix e₁ e₂).colorCount ≤ M.colorCount := by
  rw [colorCount_def, colorCount_def]
  refine Finset.card_le_card fun c hc ↦ ?_
  rcases Finset.mem_image.mp hc with ⟨p, _, rfl⟩
  exact Finset.mem_image.mpr ⟨(e₁ p.1, e₂ p.2), Finset.mem_univ _, rfl⟩

theorem colorCount_map_le {γ' : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    [DecidableEq γ'] (M : Matrix α β γ) (f : γ → γ') :
    (M.map f).colorCount ≤ M.colorCount := by
  rw [colorCount_def, colorCount_def]
  have himg : Finset.univ.image (fun p : α × β ↦ (M.map f) p.1 p.2) =
      (Finset.univ.image (fun p : α × β ↦ M p.1 p.2)).image f := by
    ext c
    simp [Matrix.map_apply]
  rw [himg]
  exact Finset.card_image_le

theorem colorCount_map_of_injective {γ' : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    [DecidableEq γ'] (M : Matrix α β γ) {f : γ → γ'} (hf : Function.Injective f) :
    (M.map f).colorCount = M.colorCount := by
  rw [colorCount_def, colorCount_def]
  have himg : Finset.univ.image (fun p : α × β ↦ (M.map f) p.1 p.2) =
      (Finset.univ.image (fun p : α × β ↦ M p.1 p.2)).image f := by
    ext c
    simp [Matrix.map_apply]
  rw [himg, Finset.card_image_of_injective _ hf]

@[simp]
theorem colorCount_transpose [Fintype α] [Fintype β] [DecidableEq γ]
    (M : Matrix α β γ) : Mᵀ.colorCount = M.colorCount := by
  rw [colorCount_def, colorCount_def]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Matrix.transpose_apply]
  exact ⟨fun ⟨j, i, h⟩ ↦ ⟨i, j, h⟩, fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩⟩

theorem card_le_colorCount_of_nonempty [Nonempty α] [Fintype α] [Fintype β] [DecidableEq γ]
    {M : Matrix α β γ} (hM : M.IsIntercalate) : Fintype.card β ≤ M.colorCount := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  rw [colorCount_def, ← Finset.card_univ (α := β),
    ← Finset.card_image_of_injective (Finset.univ : Finset β) (hM.inj_row i₀)]
  refine Finset.card_le_card fun c hc ↦ ?_
  rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
  exact Finset.mem_image.mpr ⟨(i₀, j), Finset.mem_univ _, rfl⟩

end Intercalate

/-! ### Consistent signings -/

section ConsistentSigning

variable {α β γ : Type*}

/-- A sign table `ε : α → β → ℤ` is a *consistent signing* of `M : Matrix α β γ` if each entry
is `±1` and every `2 × 2` monochromatic rectangle (`M i j = M i' j'` with `i ≠ i'` and `j ≠ j'`)
satisfies `ε i j * ε i j' * ε i' j * ε i' j' = -1`. -/
@[expose] def IsConsistentlySigned (M : Matrix α β γ) (ε : α → β → ℤ) : Prop :=
  (∀ i j, ε i j = 1 ∨ ε i j = -1) ∧
    ∀ i j i' j', i ≠ i' → j ≠ j' → M i j = M i' j' →
      ε i j * ε i j' * ε i' j * ε i' j' = -1

/-- Definitional unfolding of `Matrix.IsConsistentlySigned`. -/
theorem isConsistentlySigned_def (M : Matrix α β γ) (ε : α → β → ℤ) :
    M.IsConsistentlySigned ε =
      ((∀ i j, ε i j = 1 ∨ ε i j = -1) ∧
        ∀ i j i' j', i ≠ i' → j ≠ j' → M i j = M i' j' →
          ε i j * ε i j' * ε i' j * ε i' j' = -1) := rfl

/-- Characterization of `Matrix.IsConsistentlySigned`. -/
@[grind =]
theorem isConsistentlySigned_iff {M : Matrix α β γ} {ε : α → β → ℤ} :
    M.IsConsistentlySigned ε ↔
      (∀ i j, ε i j = 1 ∨ ε i j = -1) ∧
        ∀ i j i' j', i ≠ i' → j ≠ j' → M i j = M i' j' →
          ε i j * ε i j' * ε i' j * ε i' j' = -1 := Iff.rfl

theorem IsConsistentlySigned.pm_one {M : Matrix α β γ} {ε : α → β → ℤ}
    (hε : M.IsConsistentlySigned ε) (i : α) (j : β) : ε i j = 1 ∨ ε i j = -1 :=
  hε.1 i j

theorem IsConsistentlySigned.rect_neg_one {M : Matrix α β γ} {ε : α → β → ℤ}
    (hε : M.IsConsistentlySigned ε) {i i' : α} {j j' : β}
    (hi : i ≠ i') (hj : j ≠ j') (hM : M i j = M i' j') :
    ε i j * ε i j' * ε i' j * ε i' j' = -1 :=
  hε.2 i j i' j' hi hj hM

/-- Submatrix extraction along injective maps preserves `Matrix.IsConsistentlySigned`. -/
theorem IsConsistentlySigned.submatrix {α' β' : Type*} {M : Matrix α β γ} {ε : α → β → ℤ}
    (hε : M.IsConsistentlySigned ε) {e₁ : α' → α} (he₁ : Function.Injective e₁)
    {e₂ : β' → β} (he₂ : Function.Injective e₂) :
    (M.submatrix e₁ e₂).IsConsistentlySigned (fun i j ↦ ε (e₁ i) (e₂ j)) :=
  ⟨fun i j ↦ hε.pm_one (e₁ i) (e₂ j),
    fun _ _ _ _ hi hj h ↦ hε.rect_neg_one (he₁.ne hi) (he₂.ne hj) h⟩

/-- Injective color relabeling preserves `Matrix.IsConsistentlySigned`. -/
theorem IsConsistentlySigned.map {γ' : Type*} {M : Matrix α β γ} {ε : α → β → ℤ}
    (hε : M.IsConsistentlySigned ε) {f : γ → γ'} (hf : Function.Injective f) :
    (M.map f).IsConsistentlySigned ε :=
  ⟨hε.1, fun _ _ _ _ hi hj h ↦ hε.rect_neg_one hi hj (hf h)⟩

/-- Transposition preserves `Matrix.IsConsistentlySigned`. -/
theorem IsConsistentlySigned.transpose {M : Matrix α β γ} {ε : α → β → ℤ}
    (hε : M.IsConsistentlySigned ε) :
    Mᵀ.IsConsistentlySigned (fun j i ↦ ε i j) := by
  refine ⟨fun j i ↦ hε.pm_one i j, fun j i j' i' hj hi h ↦ ?_⟩
  have hrect := hε.rect_neg_one hi hj h
  rw [← hrect]
  ring

private lemma pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma pm_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x ^ 2 = 1 := by
  rcases hx with rfl | rfl <;> rfl

/-- Row, column, and color sign flips preserve `Matrix.IsConsistentlySigned` on any intercalate
matrix. -/
theorem IsConsistentlySigned.signFlip {M : Matrix α β γ} (hI : M.IsIntercalate)
    {ε : α → β → ℤ} (hε : M.IsConsistentlySigned ε)
    (σr : α → ℤ) (hσr : ∀ i, σr i = 1 ∨ σr i = -1)
    (σc : β → ℤ) (hσc : ∀ j, σc j = 1 ∨ σc j = -1)
    (σk : γ → ℤ) (hσk : ∀ c, σk c = 1 ∨ σk c = -1) :
    M.IsConsistentlySigned (fun i j ↦ σr i * σc j * σk (M i j) * ε i j) := by
  refine ⟨fun i j ↦ pm_mul (pm_mul (pm_mul (hσr i) (hσc j)) (hσk (M i j))) (hε.pm_one i j),
    fun i j i' j' hi hj hM ↦ ?_⟩
  have hM' : M i j' = M i' j := hI.intercalate hM
  have hrect := hε.rect_neg_one hi hj hM
  dsimp only
  rw [hM, hM']
  have h1 : σr i ^ 2 = 1 := pm_sq (hσr i)
  have h2 : σr i' ^ 2 = 1 := pm_sq (hσr i')
  have h3 : σc j ^ 2 = 1 := pm_sq (hσc j)
  have h4 : σc j' ^ 2 = 1 := pm_sq (hσc j')
  have h5 : σk (M i' j') ^ 2 = 1 := pm_sq (hσk _)
  have h6 : σk (M i' j) ^ 2 = 1 := pm_sq (hσk _)
  calc
    (σr i * σc j * σk (M i' j') * ε i j) * (σr i * σc j' * σk (M i' j) * ε i j') *
        (σr i' * σc j * σk (M i' j) * ε i' j) * (σr i' * σc j' * σk (M i' j') * ε i' j')
        = σr i ^ 2 * σr i' ^ 2 * σc j ^ 2 * σc j' ^ 2 *
            σk (M i' j') ^ 2 * σk (M i' j) ^ 2 * (ε i j * ε i j' * ε i' j * ε i' j') := by
          ring
    _ = -1 := by rw [h1, h2, h3, h4, h5, h6, hrect]; ring

end ConsistentSigning

/-! ### Canonical `[4, 4, 4]_ℤ` quaternion and `[10, 10, 16]_ℤ` Yiu matrices -/

section CanonicalMatrices

/-- The canonical `4 × 4` quaternion intercalate matrix (`[4, 4, 4]_ℤ`), defined by bitwise XOR
`i ^^^ j` on `Fin 4`. -/
@[expose] def quaternionIntercalateMatrix : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  Matrix.of fun i j ↦ ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 2) i.isLt j.isLt⟩

@[simp]
theorem quaternionIntercalateMatrix_val (i j : Fin 4) :
    (quaternionIntercalateMatrix i j).val = i.val ^^^ j.val := rfl

/-- Consistent `±1` signing of `Matrix.quaternionIntercalateMatrix`. -/
@[expose] def quaternionIntercalateSign : Fin 4 → Fin 4 → ℤ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1

theorem quaternionIntercalateSign_apply (i j : Fin 4) :
    quaternionIntercalateSign i j = match i, j with
      | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
      | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
      | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
      | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma xor_inj_left {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

private lemma xor_inj_right {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h' := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using h'

/-- `Matrix.quaternionIntercalateMatrix` is an intercalate matrix. -/
theorem isIntercalate_quaternionIntercalateMatrix :
    quaternionIntercalateMatrix.IsIntercalate := by
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
  · exact Fin.ext (xor_inj_left (by simpa using congrArg Fin.val h))
  · exact Fin.ext (xor_inj_right (by simpa using congrArg Fin.val h))
  · have h' : i.val ^^^ j.val = i'.val ^^^ j'.val := by simpa using congrArg Fin.val h
    refine Fin.ext ?_
    simp only [quaternionIntercalateMatrix_val]
    calc
      i.val ^^^ j'.val = (i.val ^^^ j.val) ^^^ (j.val ^^^ j'.val) := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc j.val, Nat.xor_self, Nat.zero_xor]
      _ = (i'.val ^^^ j'.val) ^^^ (j.val ^^^ j'.val) := by rw [h']
      _ = i'.val ^^^ j.val := by
        rw [Nat.xor_comm j.val j'.val, Nat.xor_assoc, ← Nat.xor_assoc j'.val,
          Nat.xor_self, Nat.zero_xor]

/-- `Matrix.quaternionIntercalateMatrix` uses exactly `4` colors. -/
theorem colorCount_quaternionIntercalateMatrix :
    quaternionIntercalateMatrix.colorCount = 4 := by
  rw [colorCount_def]
  have himg : Finset.univ.image
      (fun p : Fin 4 × Fin 4 ↦ quaternionIntercalateMatrix p.1 p.2) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
    refine Finset.mem_image.mpr ⟨(0, k), Finset.mem_univ _, ?_⟩
    ext
    simp
  rw [himg, Finset.card_univ, Fintype.card_fin]

/-- `Matrix.quaternionIntercalateSign` is a consistent signing of
`Matrix.quaternionIntercalateMatrix`. -/
theorem isConsistentlySigned_quaternionIntercalateMatrix :
    quaternionIntercalateMatrix.IsConsistentlySigned quaternionIntercalateSign := by
  refine ⟨fun i j ↦ ?_, fun i j i' j' hii' hjj' h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · have hval : i.val ^^^ j.val = i'.val ^^^ j'.val := by simpa using congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
      | exact absurd rfl hii'
      | exact absurd rfl hjj'
      | exact absurd hval (by decide)
      | decide

/-- Yiu's canonical `10 × 10` intercalate matrix with `16` colors (`[10, 10, 16]_ℤ`), defined as
the `(Fin 10) × (Fin 10)` XOR submatrix `i.val ^^^ j.val` in `Fin 16`. -/
@[expose] def yiuIntercalateMatrix : Matrix (Fin 10) (Fin 10) (Fin 16) :=
  Matrix.of fun i j ↦ ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 4) (by omega) (by omega)⟩

@[simp]
theorem yiuIntercalateMatrix_val (i j : Fin 10) :
    (yiuIntercalateMatrix i j).val = i.val ^^^ j.val := rfl

/-- Yiu's consistent `±1` signing of `Matrix.yiuIntercalateMatrix`. -/
@[expose] def yiuIntercalateSign (i j : Fin 10) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => 1
  | 0, 5 => 1  | 0, 6 => 1  | 0, 7 => 1  | 0, 8 => 1  | 0, 9 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1 | 1, 4 => 1
  | 1, 5 => -1 | 1, 6 => -1 | 1, 7 => 1  | 1, 8 => 1  | 1, 9 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1  | 2, 4 => 1
  | 2, 5 => 1  | 2, 6 => -1 | 2, 7 => -1 | 2, 8 => 1  | 2, 9 => 1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1 | 3, 4 => 1
  | 3, 5 => -1 | 3, 6 => 1  | 3, 7 => -1 | 3, 8 => 1  | 3, 9 => -1
  | 4, 0 => 1  | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => -1
  | 4, 5 => 1  | 4, 6 => 1  | 4, 7 => 1  | 4, 8 => 1  | 4, 9 => 1
  | 5, 0 => 1  | 5, 1 => 1  | 5, 2 => -1 | 5, 3 => 1  | 5, 4 => -1
  | 5, 5 => -1 | 5, 6 => -1 | 5, 7 => 1  | 5, 8 => 1  | 5, 9 => -1
  | 6, 0 => 1  | 6, 1 => 1  | 6, 2 => 1  | 6, 3 => -1 | 6, 4 => -1
  | 6, 5 => 1  | 6, 6 => -1 | 6, 7 => -1 | 6, 8 => 1  | 6, 9 => -1
  | 7, 0 => 1  | 7, 1 => -1 | 7, 2 => 1  | 7, 3 => 1  | 7, 4 => -1
  | 7, 5 => -1 | 7, 6 => 1  | 7, 7 => -1 | 7, 8 => 1  | 7, 9 => 1
  | 8, 0 => 1  | 8, 1 => -1 | 8, 2 => -1 | 8, 3 => -1 | 8, 4 => -1
  | 8, 5 => -1 | 8, 6 => -1 | 8, 7 => -1 | 8, 8 => -1 | 8, 9 => 1
  | 9, 0 => 1  | 9, 1 => 1  | 9, 2 => -1 | 9, 3 => 1  | 9, 4 => -1
  | 9, 5 => 1  | 9, 6 => 1  | 9, 7 => -1 | 9, 8 => -1 | 9, 9 => -1
  | _, _ => 1

/-- Explicit evaluation of `Matrix.yiuIntercalateSign` by finite table lookup. -/
theorem yiuIntercalateSign_apply (i j : Fin 10) :
    yiuIntercalateSign i j =
      match i.val, j.val with
      | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => 1
      | 0, 5 => 1  | 0, 6 => 1  | 0, 7 => 1  | 0, 8 => 1  | 0, 9 => 1
      | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1 | 1, 4 => 1
      | 1, 5 => -1 | 1, 6 => -1 | 1, 7 => 1  | 1, 8 => 1  | 1, 9 => -1
      | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1  | 2, 4 => 1
      | 2, 5 => 1  | 2, 6 => -1 | 2, 7 => -1 | 2, 8 => 1  | 2, 9 => 1
      | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => -1 | 3, 4 => 1
      | 3, 5 => -1 | 3, 6 => 1  | 3, 7 => -1 | 3, 8 => 1  | 3, 9 => -1
      | 4, 0 => 1  | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => -1
      | 4, 5 => 1  | 4, 6 => 1  | 4, 7 => 1  | 4, 8 => 1  | 4, 9 => 1
      | 5, 0 => 1  | 5, 1 => 1  | 5, 2 => -1 | 5, 3 => 1  | 5, 4 => -1
      | 5, 5 => -1 | 5, 6 => -1 | 5, 7 => 1  | 5, 8 => 1  | 5, 9 => -1
      | 6, 0 => 1  | 6, 1 => 1  | 6, 2 => 1  | 6, 3 => -1 | 6, 4 => -1
      | 6, 5 => 1  | 6, 6 => -1 | 6, 7 => -1 | 6, 8 => 1  | 6, 9 => -1
      | 7, 0 => 1  | 7, 1 => -1 | 7, 2 => 1  | 7, 3 => 1  | 7, 4 => -1
      | 7, 5 => -1 | 7, 6 => 1  | 7, 7 => -1 | 7, 8 => 1  | 7, 9 => 1
      | 8, 0 => 1  | 8, 1 => -1 | 8, 2 => -1 | 8, 3 => -1 | 8, 4 => -1
      | 8, 5 => -1 | 8, 6 => -1 | 8, 7 => -1 | 8, 8 => -1 | 8, 9 => 1
      | 9, 0 => 1  | 9, 1 => 1  | 9, 2 => -1 | 9, 3 => 1  | 9, 4 => -1
      | 9, 5 => 1  | 9, 6 => 1  | 9, 7 => -1 | 9, 8 => -1 | 9, 9 => -1
      | _, _ => 1 := rfl

/-- `Matrix.yiuIntercalateMatrix` is an intercalate matrix. -/
theorem isIntercalate_yiuIntercalateMatrix : yiuIntercalateMatrix.IsIntercalate := by
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
  · exact Fin.ext (xor_inj_left (by simpa using congrArg Fin.val h))
  · exact Fin.ext (xor_inj_right (by simpa using congrArg Fin.val h))
  · have h' : i.val ^^^ j.val = i'.val ^^^ j'.val := by simpa using congrArg Fin.val h
    refine Fin.ext ?_
    simp only [yiuIntercalateMatrix_val]
    calc
      i.val ^^^ j'.val = (i.val ^^^ j.val) ^^^ (j.val ^^^ j'.val) := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc j.val, Nat.xor_self, Nat.zero_xor]
      _ = (i'.val ^^^ j'.val) ^^^ (j.val ^^^ j'.val) := by rw [h']
      _ = i'.val ^^^ j.val := by
        rw [Nat.xor_comm j.val j'.val, Nat.xor_assoc, ← Nat.xor_assoc j'.val,
          Nat.xor_self, Nat.zero_xor]

private theorem xor_eight_lt_ten : ∀ k : Fin 16, 10 ≤ k.val → k.val ^^^ 8 < 10 := by decide

/-- `Matrix.yiuIntercalateMatrix` uses all `16` colors. -/
theorem colorCount_yiuIntercalateMatrix : yiuIntercalateMatrix.colorCount = 16 := by
  rw [colorCount_def]
  have himg : Finset.univ.image (fun p : Fin 10 × Fin 10 ↦ yiuIntercalateMatrix p.1 p.2) =
      Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
    by_cases hk : k.val < 10
    · refine Finset.mem_image.mpr ⟨(0, ⟨k.val, hk⟩), Finset.mem_univ _, ?_⟩
      ext; simp
    · have hk10 : 10 ≤ k.val := Nat.le_of_not_lt hk
      refine Finset.mem_image.mpr
        ⟨(⟨k.val ^^^ 8, xor_eight_lt_ten k hk10⟩, 8), Finset.mem_univ _, ?_⟩
      ext
      simp [Nat.xor_assoc]
  rw [himg, Finset.card_univ, Fintype.card_fin]

private def yiuSignPmCheck : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦
    yiuIntercalateSign i j == 1 || yiuIntercalateSign i j == -1

private def yiuSignRectCheck : Bool :=
  (List.finRange 10).all fun i ↦
    (List.finRange 10).all fun i' ↦
      i.val ≥ i'.val ||
      ((List.finRange 10).all fun j ↦
        (List.finRange 10).all fun j' ↦
          j.val ≥ j'.val ||
          (((i.val ^^^ j.val) != (i'.val ^^^ j'.val) ||
              yiuIntercalateSign i j * yiuIntercalateSign i j' *
                yiuIntercalateSign i' j * yiuIntercalateSign i' j' == -1) &&
           ((i.val ^^^ j'.val) != (i'.val ^^^ j.val) ||
              yiuIntercalateSign i j * yiuIntercalateSign i j' *
                yiuIntercalateSign i' j * yiuIntercalateSign i' j' == -1)))

private theorem yiuSignPmCheck_true : yiuSignPmCheck = true := by decide

private theorem yiuSignRectCheck_true : yiuSignRectCheck = true := by decide

/-- `Matrix.yiuIntercalateSign` is a consistent signing of `Matrix.yiuIntercalateMatrix`. -/
theorem isConsistentlySigned_yiuIntercalateMatrix :
    yiuIntercalateMatrix.IsConsistentlySigned yiuIntercalateSign := by
  have hpm := yiuSignPmCheck_true
  simp only [yiuSignPmCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, beq_iff_eq,
    forall_true_left] at hpm
  have hr := yiuSignRectCheck_true
  simp only [yiuSignRectCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, forall_true_left] at hr
  refine ⟨hpm, fun i j i' j' hii' hjj' heq ↦ ?_⟩
  have heq' : i.val ^^^ j.val = i'.val ^^^ j'.val := by simpa using congrArg Fin.val heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hi1 | hi2 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj') with hj1 | hj2
  · have hc := ((hr i i').resolve_left (not_le_of_gt hi1) j j').resolve_left (not_le_of_gt hj1)
    exact hc.1.resolve_left (not_not.mpr heq')
  · have hc := ((hr i i').resolve_left (not_le_of_gt hi1) j' j).resolve_left (not_le_of_gt hj2)
    have hp := hc.2.resolve_left (not_not.mpr heq')
    rw [← hp]; ring
  · have hc := ((hr i' i).resolve_left (not_le_of_gt hi2) j j').resolve_left (not_le_of_gt hj1)
    have hp := hc.2.resolve_left (not_not.mpr heq'.symm)
    rw [← hp]; ring
  · have hc := ((hr i' i).resolve_left (not_le_of_gt hi2) j' j).resolve_left (not_le_of_gt hj2)
    have hp := hc.1.resolve_left (not_not.mpr heq'.symm)
    rw [← hp]; ring

end CanonicalMatrices

end Matrix

end
