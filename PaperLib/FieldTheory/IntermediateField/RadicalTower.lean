module

public import PaperLib.FieldTheory.Galois.TranscendentalBaseChange
public import Mathlib.FieldTheory.AbelRuffini

import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Radical and Quadratic Intermediate Field Towers, Chains, and Solvability

Building on `PaperLib.FieldTheory.Galois.TranscendentalBaseChange`, this module develops single
radical and quadratic steps, finite tower chains and their exact equivalence with inductive towers,
standalone radical and quadratic-tower field extensions, tower transitivity and two-sided compositum
stability, homomorphism functoriality, subfield pullbacks, scalar restriction/extension
equivalences, the unconditional equivalence with `solvableByRad F E` and finite-dimensionality, and
concrete positive and negative witnesses in univariate rational function fields `RatFunc F`.

## Main declarations

- `IntermediateField.IsRadicalStep`, `IntermediateField.IsQuadraticStep`,
  `IntermediateField.IsRadicalTowerChain`, `IntermediateField.IsQuadraticTowerChain`,
  `IntermediateField.isRadicalTower_iff_exists_isRadicalTowerChain`,
  `IntermediateField.isQuadraticTower_iff_exists_isQuadraticTowerChain`.
- `Algebra.IsRadicalExtension`, `Algebra.IsQuadraticTowerExtension`,
  `Algebra.IsQuadraticTowerExtension.toIsRadicalExtension`.
- `IntermediateField.IsRadicalTower.trans`, `IntermediateField.IsQuadraticTower.trans`,
  `IntermediateField.IsRadicalTower.sup_left`, `IntermediateField.IsQuadraticTower.sup_left`,
  `IntermediateField.isRadicallySolvable_iff_of_le`,
  `IntermediateField.isQuadraticallySolvable_iff_of_le`.
- `IntermediateField.IsRadicalTower.map`, `IntermediateField.IsQuadraticTower.map`,
  `IntermediateField.IsRadicalTower.comap_val`, `IntermediateField.IsQuadraticTower.comap_val`,
  `IntermediateField.isRadicalTower_restrictScalars_iff`,
  `IntermediateField.isQuadraticTower_restrictScalars_iff`,
  `IntermediateField.isRadicallySolvable_restrictScalars_iff`,
  `IntermediateField.isQuadraticallySolvable_restrictScalars_iff`.
- `IntermediateField.mem_solvableByRad_iff_isRadicallySolvable`,
  `IntermediateField.isRadicallySolvable_bot_iff`,
  `IntermediateField.isRadicallySolvable_bot_iff_le_solvableByRad`,
  `IntermediateField.IsRadicallySolvable.of_algHom`,
  `IntermediateField.IsQuadraticallySolvable.of_algHom`.
- `IntermediateField.ratFunc_finrank_adjoin_X_sq`,
  `IntermediateField.instNontrivialIntermediateFieldRatFunc`,
  `IntermediateField.exists_lt_isQuadraticTower_ratFunc`,
  `IntermediateField.instIsQuadraticTowerExtensionRatFuncAdjoinXSq`,
  `IntermediateField.not_isRadicalExtension_ratFunc`,
  `IntermediateField.not_isQuadraticTowerExtension_ratFunc`.
-/

@[expose] public section

namespace Algebra

/-- `E / F` is a radical extension if `IsRadicalTower ⊥ ⊤` in `IntermediateField F E`. -/
class IsRadicalExtension (F E : Type*) [Field F] [Field E] [Algebra F E] : Prop where
  /-- `⊤` is a radical tower over `⊥` inside `IntermediateField F E`. -/
  isRadicalTower_bot_top : IntermediateField.IsRadicalTower (⊥ : IntermediateField F E) ⊤

/-- Propositional unfolding equation for `Algebra.IsRadicalExtension`. -/
lemma isRadicalExtension_def (F E : Type*) [Field F] [Field E] [Algebra F E] :
    IsRadicalExtension F E = IntermediateField.IsRadicalTower (⊥ : IntermediateField F E) ⊤ :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `Algebra.IsRadicalExtension`. -/
@[simp, grind =] lemma isRadicalExtension_iff {F E : Type*} [Field F] [Field E] [Algebra F E] :
    IsRadicalExtension F E ↔ IntermediateField.IsRadicalTower (⊥ : IntermediateField F E) ⊤ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- `E / F` is a quadratic tower extension if `IsQuadraticTower ⊥ ⊤` in `IntermediateField F E`. -/
class IsQuadraticTowerExtension (F E : Type*) [Field F] [Field E] [Algebra F E] : Prop where
  /-- `⊤` is a quadratic tower over `⊥` inside `IntermediateField F E`. -/
  isQuadraticTower_bot_top : IntermediateField.IsQuadraticTower (⊥ : IntermediateField F E) ⊤

/-- Propositional unfolding equation for `Algebra.IsQuadraticTowerExtension`. -/
lemma isQuadraticTowerExtension_def (F E : Type*) [Field F] [Field E] [Algebra F E] :
    IsQuadraticTowerExtension F E =
      IntermediateField.IsQuadraticTower (⊥ : IntermediateField F E) ⊤ :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `Algebra.IsQuadraticTowerExtension`. -/
@[simp, grind =] lemma isQuadraticTowerExtension_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] : IsQuadraticTowerExtension F E ↔
      IntermediateField.IsQuadraticTower (⊥ : IntermediateField F E) ⊤ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Every standalone quadratic tower extension is a standalone radical extension. -/
instance IsQuadraticTowerExtension.toIsRadicalExtension
    (F E : Type*) [Field F] [Field E] [Algebra F E] [h : IsQuadraticTowerExtension F E] :
    IsRadicalExtension F E :=
  ⟨h.isQuadraticTower_bot_top.isRadicalTower⟩

end Algebra

namespace IntermediateField

/-! ### Radical and quadratic steps, finite chains, and chain equivalences -/

section StepsAndChains

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `IsRadicalStep K L x n` states that `0 < n`, `x ^ n ∈ K`, and `L = K ⊔ F⟮x⟯`. -/
def IsRadicalStep (K L : IntermediateField F E) (x : E) (n : ℕ) : Prop :=
  0 < n ∧ x ^ n ∈ K ∧ L = K ⊔ F⟮x⟯

/-- Propositional unfolding equation for `IntermediateField.IsRadicalStep`. -/
lemma isRadicalStep_def (K L : IntermediateField F E) (x : E) (n : ℕ) :
    IsRadicalStep K L x n = (0 < n ∧ x ^ n ∈ K ∧ L = K ⊔ F⟮x⟯) := rfl

/-- Unfolding equivalence for `IntermediateField.IsRadicalStep`. -/
@[simp, grind =] lemma isRadicalStep_iff {K L : IntermediateField F E} {x : E} {n : ℕ} :
    IsRadicalStep K L x n ↔ 0 < n ∧ x ^ n ∈ K ∧ L = K ⊔ F⟮x⟯ := Iff.rfl

/-- `IsQuadraticStep K L x` states that `x ^ 2 ∈ K` and `L = K ⊔ F⟮x⟯`. -/
def IsQuadraticStep (K L : IntermediateField F E) (x : E) : Prop :=
  x ^ 2 ∈ K ∧ L = K ⊔ F⟮x⟯

/-- Propositional unfolding equation for `IntermediateField.IsQuadraticStep`. -/
lemma isQuadraticStep_def (K L : IntermediateField F E) (x : E) :
    IsQuadraticStep K L x = (x ^ 2 ∈ K ∧ L = K ⊔ F⟮x⟯) := rfl

/-- Unfolding equivalence for `IntermediateField.IsQuadraticStep`. -/
@[simp, grind =] lemma isQuadraticStep_iff {K L : IntermediateField F E} {x : E} :
    IsQuadraticStep K L x ↔ x ^ 2 ∈ K ∧ L = K ⊔ F⟮x⟯ := Iff.rfl

/-- Every quadratic step over `K` with generator `x` is a radical step with exponent `2`. -/
theorem IsQuadraticStep.isRadicalStep {K L : IntermediateField F E} {x : E}
    (h : IsQuadraticStep K L x) : IsRadicalStep K L x 2 :=
  ⟨two_pos, h.1, h.2⟩

/-- Adjoining `x : E` with `x ^ 2 ∈ K` to `K` forms a quadratic step `K ⊔ F⟮x⟯` over `K`. -/
theorem isQuadraticStep_sup_adjoin_simple_of_sq_mem {K : IntermediateField F E} {x : E}
    (hx : x ^ 2 ∈ K) : IsQuadraticStep K (K ⊔ F⟮x⟯) x :=
  ⟨hx, rfl⟩

/-- `IsRadicalTowerChain K L M` states that `M 0 = K`, `M (Fin.last t) = L`, and each `M i.succ` is
a radical step over `M i.castSucc`. -/
def IsRadicalTowerChain {t : ℕ} (K L : IntermediateField F E)
    (M : Fin (t + 1) → IntermediateField F E) : Prop :=
  M 0 = K ∧ M (Fin.last t) = L ∧
    ∀ i : Fin t, ∃ x : E, ∃ n : ℕ, IsRadicalStep (M i.castSucc) (M i.succ) x n

/-- Propositional unfolding equation for `IntermediateField.IsRadicalTowerChain`. -/
lemma isRadicalTowerChain_def {t : ℕ} (K L : IntermediateField F E)
    (M : Fin (t + 1) → IntermediateField F E) :
    IsRadicalTowerChain K L M = (M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ x : E, ∃ n : ℕ, IsRadicalStep (M i.castSucc) (M i.succ) x n) := rfl

/-- Unfolding equivalence for `IntermediateField.IsRadicalTowerChain`. -/
@[simp, grind =] lemma isRadicalTowerChain_iff {t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} :
    IsRadicalTowerChain K L M ↔ M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ x : E, ∃ n : ℕ, IsRadicalStep (M i.castSucc) (M i.succ) x n := Iff.rfl

/-- `IsQuadraticTowerChain K L M` states that `M 0 = K`, `M (Fin.last t) = L`, and each `M i.succ`
is a quadratic step over `M i.castSucc`. -/
def IsQuadraticTowerChain {t : ℕ} (K L : IntermediateField F E)
    (M : Fin (t + 1) → IntermediateField F E) : Prop :=
  M 0 = K ∧ M (Fin.last t) = L ∧
    ∀ i : Fin t, ∃ x : E, IsQuadraticStep (M i.castSucc) (M i.succ) x

/-- Propositional unfolding equation for `IntermediateField.IsQuadraticTowerChain`. -/
lemma isQuadraticTowerChain_def {t : ℕ} (K L : IntermediateField F E)
    (M : Fin (t + 1) → IntermediateField F E) :
    IsQuadraticTowerChain K L M = (M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ x : E, IsQuadraticStep (M i.castSucc) (M i.succ) x) := rfl

/-- Unfolding equivalence for `IntermediateField.IsQuadraticTowerChain`. -/
@[simp, grind =] lemma isQuadraticTowerChain_iff {t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} :
    IsQuadraticTowerChain K L M ↔ M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ x : E, IsQuadraticStep (M i.castSucc) (M i.succ) x := Iff.rfl

/-- Every quadratic tower chain from `K` to `L` is a radical tower chain from `K` to `L`. -/
theorem IsQuadraticTowerChain.isRadicalTowerChain {t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (h : IsQuadraticTowerChain K L M) :
    IsRadicalTowerChain K L M :=
  ⟨h.1, h.2.1, fun i ↦ let ⟨x, hx⟩ := h.2.2 i; ⟨x, 2, hx.isRadicalStep⟩⟩

private lemma exists_snoc_chain (P : IntermediateField F E → IntermediateField F E → Prop)
    {K N L : IntermediateField F E} {t : ℕ} {M : Fin (t + 1) → IntermediateField F E}
    (h0 : M 0 = K) (hlast : M (Fin.last t) = N)
    (hstep : ∀ i : Fin t, P (M i.castSucc) (M i.succ)) (hNL : P N L) :
    Fin.snoc (α := fun _ ↦ IntermediateField F E) M L 0 = K ∧
      Fin.snoc (α := fun _ ↦ IntermediateField F E) M L (Fin.last (t + 1)) = L ∧
      ∀ i : Fin (t + 1), P (Fin.snoc (α := fun _ ↦ IntermediateField F E) M L i.castSucc)
        (Fin.snoc (α := fun _ ↦ IntermediateField F E) M L i.succ) := by
  refine ⟨by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using h0, Fin.snoc_last _ _,
    fun i ↦ ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hstep j
  · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast] using hNL

private lemma tower_of_chain (T P : IntermediateField F E → IntermediateField F E → Prop)
    (hrefl : ∀ K, T K K) (hstepT : ∀ {K N L}, T K N → P N L → T K L) :
    ∀ {t : ℕ} {K L : IntermediateField F E} (M : Fin (t + 1) → IntermediateField F E),
      M 0 = K → M (Fin.last t) = L → (∀ i : Fin t, P (M i.castSucc) (M i.succ)) → T K L
  | 0, _, _, M, h0, hlast, _ => by
    have h0' : (Fin.last 0 : Fin 1) = 0 := rfl; rw [← hlast, h0', h0]; exact hrefl _
  | t + 1, _, _, M, h0, hlast, hstep => by
    have ih := tower_of_chain T P hrefl hstepT (fun j : Fin (t + 1) ↦ M j.castSucc) h0 rfl
      (fun j ↦ hstep j.castSucc)
    have hlast' : Fin.last (t + 1) = (Fin.last t).succ := rfl
    rw [← hlast, hlast']; exact hstepT ih (hstep (Fin.last t))

/-- `IsRadicalTower K L` holds iff there exists a finite radical tower chain from `K` to `L`. -/
theorem isRadicalTower_iff_exists_isRadicalTowerChain {K L : IntermediateField F E} :
    IsRadicalTower K L ↔
      ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E), IsRadicalTowerChain K L M := by
  refine ⟨fun h ↦ ?_, fun ⟨t, M, h0, hlast, hstep⟩ ↦ ?_⟩
  · induction h with
    | refl => exact ⟨0, fun _ ↦ K, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @step N x n hn hx _ ih =>
      rcases ih with ⟨t, M, h0, hlast, hstep⟩
      exact ⟨t + 1, Fin.snoc M (N ⊔ F⟮x⟯),
        exists_snoc_chain (fun A B ↦ ∃ y m, IsRadicalStep A B y m) h0 hlast hstep
          ⟨x, n, hn, hx, rfl⟩⟩
  · exact tower_of_chain IsRadicalTower (fun A B ↦ ∃ y m, IsRadicalStep A B y m) (fun _ ↦ .refl)
      (fun hT ⟨x, _, hn, hx, hL⟩ ↦ hL ▸ .step x hn hx hT) M h0 hlast hstep

/-- `IsQuadraticTower K L` holds iff there exists a finite quadratic tower chain from `K` to `L`. -/
theorem isQuadraticTower_iff_exists_isQuadraticTowerChain {K L : IntermediateField F E} :
    IsQuadraticTower K L ↔
      ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E), IsQuadraticTowerChain K L M := by
  refine ⟨fun h ↦ ?_, fun ⟨t, M, h0, hlast, hstep⟩ ↦ ?_⟩
  · induction h with
    | refl => exact ⟨0, fun _ ↦ K, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @step N x hx _ ih =>
      rcases ih with ⟨t, M, h0, hlast, hstep⟩
      exact ⟨t + 1, Fin.snoc M (N ⊔ F⟮x⟯),
        exists_snoc_chain (fun A B ↦ ∃ y, IsQuadraticStep A B y) h0 hlast hstep ⟨x, hx, rfl⟩⟩
  · exact tower_of_chain IsQuadraticTower (fun A B ↦ ∃ y, IsQuadraticStep A B y) (fun _ ↦ .refl)
      (fun hT ⟨x, hx, hL⟩ ↦ hL ▸ .step x hx hT) M h0 hlast hstep

/-- Appending a single radical step `x ^ n ∈ L` (`0 < n`) to a radical tower `L` over `K`. -/
theorem IsRadicalTower.snoc {K L : IntermediateField F E} (h : IsRadicalTower K L)
    {x : E} {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ L) : IsRadicalTower K (L ⊔ F⟮x⟯) :=
  .step x hn hx h

/-- Appending a single quadratic step `x ^ 2 ∈ L` to a quadratic tower `L` over `K`. -/
theorem IsQuadraticTower.snoc {K L : IntermediateField F E} (h : IsQuadraticTower K L)
    {x : E} (hx : x ^ 2 ∈ L) : IsQuadraticTower K (L ⊔ F⟮x⟯) :=
  .step x hx h

/-- Every intermediate field `K` of `E / F` is radically solvable over itself. -/
theorem isRadicallySolvable_refl (K : IntermediateField F E) : IsRadicallySolvable K K :=
  IsRadicalTower.refl.isRadicallySolvable

/-- Every intermediate field `K` of `E / F` is quadratically solvable over itself. -/
theorem isQuadraticallySolvable_refl (K : IntermediateField F E) :
    IsQuadraticallySolvable K K := IsQuadraticTower.refl.isQuadraticallySolvable

end StepsAndChains

/-! ### Transitivity and two-sided compositum stability -/

section TransitivityAndCompositum

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Transitivity of radical towers along `K`, `L`, and `M`. -/
theorem IsRadicalTower.trans {K L M : IntermediateField F E}
    (hKL : IsRadicalTower K L) (hLM : IsRadicalTower L M) : IsRadicalTower K M := by
  induction hLM with | refl => exact hKL | step x hn hx _ ih => exact .step x hn hx ih

/-- Transitivity of quadratic towers along `K`, `L`, and `M`. -/
theorem IsQuadraticTower.trans {K L M : IntermediateField F E}
    (hKL : IsQuadraticTower K L) (hLM : IsQuadraticTower L M) : IsQuadraticTower K M := by
  induction hLM with | refl => exact hKL | step x hx _ ih => exact .step x hx ih

/-- Left compositum stability: `IsRadicalTower K L` implies `IsRadicalTower (M ⊔ K) (M ⊔ L)`. -/
theorem IsRadicalTower.sup_left {K L : IntermediateField F E} (M : IntermediateField F E)
    (h : IsRadicalTower K L) : IsRadicalTower (M ⊔ K) (M ⊔ L) := by
  induction h with
  | refl => exact .refl
  | @step N x n hn hx _ ih => rw [← sup_assoc]; exact .step x hn (le_sup_right (a := M) hx) ih

/-- Left compositum stability: `IsQuadraticTower K L` implies `IsQuadraticTower (M ⊔ K) (M ⊔ L)`. -/
theorem IsQuadraticTower.sup_left {K L : IntermediateField F E} (M : IntermediateField F E)
    (h : IsQuadraticTower K L) : IsQuadraticTower (M ⊔ K) (M ⊔ L) := by
  induction h with
  | refl => exact .refl
  | @step N x hx _ ih => rw [← sup_assoc]; exact .step x (le_sup_right (a := M) hx) ih

/-- Right compositum stability for `IsRadicalTower`. -/
theorem IsRadicalTower.sup_right {K L : IntermediateField F E} (M : IntermediateField F E)
    (h : IsRadicalTower K L) : IsRadicalTower (K ⊔ M) (L ⊔ M) := by
  rw [sup_comm K M, sup_comm L M]; exact h.sup_left M

/-- Right compositum stability for `IsQuadraticTower`. -/
theorem IsQuadraticTower.sup_right {K L : IntermediateField F E} (M : IntermediateField F E)
    (h : IsQuadraticTower K L) : IsQuadraticTower (K ⊔ M) (L ⊔ M) := by
  rw [sup_comm K M, sup_comm L M]; exact h.sup_left M

/-- Enlarging the base field from `K` to `L ≥ K` preserves `IsRadicallySolvable`. -/
theorem IsRadicallySolvable.of_le_right {K L M : IntermediateField F E}
    (hKL : K ≤ L) (hKM : IsRadicallySolvable K M) : IsRadicallySolvable L M := by
  rcases isRadicallySolvable_iff _ _ |>.mp hKM with ⟨N, hMN, hKN⟩
  have hLN := hKN.sup_left L; rw [sup_eq_left.mpr hKL] at hLN
  exact isRadicallySolvable_iff _ _ |>.mpr ⟨L ⊔ N, hMN.trans le_sup_right, hLN⟩

/-- Enlarging the base field from `K` to `L ≥ K` preserves `IsQuadraticallySolvable`. -/
theorem IsQuadraticallySolvable.of_le_right {K L M : IntermediateField F E}
    (hKL : K ≤ L) (hKM : IsQuadraticallySolvable K M) : IsQuadraticallySolvable L M := by
  rcases isQuadraticallySolvable_iff _ _ |>.mp hKM with ⟨N, hMN, hKN⟩
  have hLN := hKN.sup_left L; rw [sup_eq_left.mpr hKL] at hLN
  exact isQuadraticallySolvable_iff _ _ |>.mpr ⟨L ⊔ N, hMN.trans le_sup_right, hLN⟩

/-- Transitivity of `IsRadicallySolvable` along intermediate fields. -/
theorem IsRadicallySolvable.trans {K L M : IntermediateField F E}
    (hKL : IsRadicallySolvable K L) (hLM : IsRadicallySolvable L M) :
    IsRadicallySolvable K M := by
  rcases isRadicallySolvable_iff _ _ |>.mp hKL with ⟨N₁, hLN₁, hKN₁⟩
  rcases isRadicallySolvable_iff _ _ |>.mp hLM with ⟨N₂, hMN₂, hLN₂⟩
  have hN := hLN₂.sup_left N₁; rw [sup_eq_left.mpr hLN₁] at hN
  exact isRadicallySolvable_iff _ _ |>.mpr ⟨N₁ ⊔ N₂, hMN₂.trans le_sup_right, hKN₁.trans hN⟩

/-- Transitivity of `IsQuadraticallySolvable` along intermediate fields. -/
theorem IsQuadraticallySolvable.trans {K L M : IntermediateField F E}
    (hKL : IsQuadraticallySolvable K L) (hLM : IsQuadraticallySolvable L M) :
    IsQuadraticallySolvable K M := by
  rcases isQuadraticallySolvable_iff _ _ |>.mp hKL with ⟨N₁, hLN₁, hKN₁⟩
  rcases isQuadraticallySolvable_iff _ _ |>.mp hLM with ⟨N₂, hMN₂, hLN₂⟩
  have hN := hLN₂.sup_left N₁; rw [sup_eq_left.mpr hLN₁] at hN
  exact isQuadraticallySolvable_iff _ _ |>.mpr ⟨N₁ ⊔ N₂, hMN₂.trans le_sup_right, hKN₁.trans hN⟩

/-- For `K ≤ L ≤ M`, `IsRadicallySolvable K M` iff both `L / K` and `M / L` are radically
solvable. -/
theorem isRadicallySolvable_iff_of_le {K L M : IntermediateField F E}
    (hKL : K ≤ L) (hLM : L ≤ M) :
    IsRadicallySolvable K M ↔ IsRadicallySolvable K L ∧ IsRadicallySolvable L M :=
  ⟨fun h ↦ ⟨h.mono_right hLM, h.of_le_right hKL⟩, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩

/-- For `K ≤ L ≤ M`, `IsQuadraticallySolvable K M` iff both `L / K` and `M / L` are quadratically
solvable. -/
theorem isQuadraticallySolvable_iff_of_le {K L M : IntermediateField F E}
    (hKL : K ≤ L) (hLM : L ≤ M) :
    IsQuadraticallySolvable K M ↔ IsQuadraticallySolvable K L ∧ IsQuadraticallySolvable L M :=
  ⟨fun h ↦ ⟨h.mono_right hLM, h.of_le_right hKL⟩, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩

end TransitivityAndCompositum

/-! ### Homomorphism functoriality, subfield pullback, and scalar restriction/extension -/

section MapComapAndScalars

variable {F E E' : Type*} [Field F] [Field E] [Field E'] [Algebra F E] [Algebra F E']

/-- Image of a radical tower under an `F`-algebra homomorphism `f : E →ₐ[F] E'`. -/
theorem IsRadicalTower.map {K L : IntermediateField F E} (h : IsRadicalTower K L)
    (f : E →ₐ[F] E') : IsRadicalTower (K.map f) (L.map f) := by
  induction h with
  | refl => exact .refl
  | @step N x n hn hx _ ih =>
    rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]
    exact .step (f x) hn ⟨x ^ n, hx, map_pow f x n⟩ ih

/-- Image of a quadratic tower under an `F`-algebra homomorphism `f : E →ₐ[F] E'`. -/
theorem IsQuadraticTower.map {K L : IntermediateField F E} (h : IsQuadraticTower K L)
    (f : E →ₐ[F] E') : IsQuadraticTower (K.map f) (L.map f) := by
  induction h with
  | refl => exact .refl
  | step x hx _ ih =>
    rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]
    exact .step (f x) ⟨x ^ 2, hx, map_pow f x 2⟩ ih

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `IsRadicalTower`. -/
theorem isRadicalTower_map_iff_of_algEquiv {K L : IntermediateField F E} (e : E ≃ₐ[F] E') :
    IsRadicalTower (K.map e.toAlgHom) (L.map e.toAlgHom) ↔ IsRadicalTower K L :=
  ⟨fun h ↦ by simpa only [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id]
    using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `IsQuadraticTower`. -/
theorem isQuadraticTower_map_iff_of_algEquiv {K L : IntermediateField F E} (e : E ≃ₐ[F] E') :
    IsQuadraticTower (K.map e.toAlgHom) (L.map e.toAlgHom) ↔ IsQuadraticTower K L :=
  ⟨fun h ↦ by simpa only [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id]
    using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

/-- Image of a radically solvable intermediate field under an `F`-algebra homomorphism. -/
theorem IsRadicallySolvable.map {K L : IntermediateField F E} (h : IsRadicallySolvable K L)
    (f : E →ₐ[F] E') : IsRadicallySolvable (K.map f) (L.map f) := by
  rcases isRadicallySolvable_iff _ _ |>.mp h with ⟨M, hLM, hKM⟩
  exact isRadicallySolvable_iff _ _ |>.mpr ⟨M.map f, map_mono f hLM, hKM.map f⟩

/-- Image of a quadratically solvable intermediate field under an `F`-algebra homomorphism. -/
theorem IsQuadraticallySolvable.map {K L : IntermediateField F E} (h : IsQuadraticallySolvable K L)
    (f : E →ₐ[F] E') : IsQuadraticallySolvable (K.map f) (L.map f) := by
  rcases isQuadraticallySolvable_iff _ _ |>.mp h with ⟨M, hLM, hKM⟩
  exact isQuadraticallySolvable_iff _ _ |>.mpr ⟨M.map f, map_mono f hLM, hKM.map f⟩

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `IsRadicallySolvable`. -/
theorem isRadicallySolvable_map_iff_of_algEquiv {K L : IntermediateField F E} (e : E ≃ₐ[F] E') :
    IsRadicallySolvable (K.map e.toAlgHom) (L.map e.toAlgHom) ↔ IsRadicallySolvable K L :=
  ⟨fun h ↦ by simpa only [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id]
    using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `IsQuadraticallySolvable`. -/
theorem isQuadraticallySolvable_map_iff_of_algEquiv {K L : IntermediateField F E} (e : E ≃ₐ[F] E') :
    IsQuadraticallySolvable (K.map e.toAlgHom) (L.map e.toAlgHom) ↔ IsQuadraticallySolvable K L :=
  ⟨fun h ↦ by simpa only [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id]
    using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

/-- Mapping `P.comap M.val` forward along `M.val` recovers `P` whenever `P ≤ M`. -/
theorem map_val_comap_val_eq_of_le {P M : IntermediateField F E} (hPM : P ≤ M) :
    (P.comap M.val).map M.val = P :=
  map_comap_eq_self (M.fieldRange_val.symm ▸ hPM)

/-- Pulling back `P ⊔ F⟮x⟯` along `M.val` when `P ≤ M` and `x ∈ M` yields
`P.comap M.val ⊔ F⟮⟨x, hxM⟩⟯`. -/
theorem comap_val_sup_adjoin_singleton {P M : IntermediateField F E} {x : E}
    (hPM : P ≤ M) (hxM : x ∈ M) :
    (P ⊔ F⟮x⟯).comap M.val = P.comap M.val ⊔ F⟮(⟨x, hxM⟩ : M)⟯ := by
  have hle : P ⊔ F⟮x⟯ ≤ M := sup_le hPM (adjoin_simple_le_iff.mpr hxM)
  refine map_injective M.val ?_
  rw [map_val_comap_val_eq_of_le hle, IntermediateField.map_sup, map_val_comap_val_eq_of_le hPM,
    IntermediateField.adjoin_map, Set.image_singleton]
  rfl

private lemma comap_val_self_eq_top (M : IntermediateField F E) :
    M.comap M.val = (⊤ : IntermediateField F M) := by
  ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ y.property⟩

private lemma comap_val_bot_eq_bot (M : IntermediateField F E) :
    (⊥ : IntermediateField F E).comap M.val = ⊥ :=
  map_injective M.val (by rw [map_val_comap_val_eq_of_le bot_le, IntermediateField.map_bot])

/-- If `M` is a radical tower over `K` in `E`, then `⊤ : IntermediateField F M` is a radical tower
over `K.comap M.val` inside `M`. -/
theorem IsRadicalTower.comap_val {K M : IntermediateField F E} (h : IsRadicalTower K M) :
    IsRadicalTower (K.comap M.val) (⊤ : IntermediateField F M) := by
  suffices ∀ {N : IntermediateField F E}, IsRadicalTower K N → N ≤ M →
      IsRadicalTower (K.comap M.val) (N.comap M.val) from
    comap_val_self_eq_top M ▸ this h le_rfl
  intro N hN; induction hN with
  | refl => exact fun _ ↦ .refl
  | @step P x n hn hx _ ih =>
    intro hPM
    have hxM : x ∈ M := hPM (le_sup_right (a := P) (b := F⟮x⟯) (mem_adjoin_simple_self F x))
    have hxn : (⟨x, hxM⟩ : M) ^ n ∈ P.comap M.val := hx
    rw [comap_val_sup_adjoin_singleton (le_sup_left.trans hPM) hxM]
    exact IsRadicalTower.step (⟨x, hxM⟩ : M) hn hxn (ih (le_sup_left.trans hPM))

/-- If `M` is a quadratic tower over `K` in `E`, then `⊤ : IntermediateField F M` is a quadratic
tower over `K.comap M.val` inside `M`. -/
theorem IsQuadraticTower.comap_val {K M : IntermediateField F E} (h : IsQuadraticTower K M) :
    IsQuadraticTower (K.comap M.val) (⊤ : IntermediateField F M) := by
  suffices ∀ {N : IntermediateField F E}, IsQuadraticTower K N → N ≤ M →
      IsQuadraticTower (K.comap M.val) (N.comap M.val) from
    comap_val_self_eq_top M ▸ this h le_rfl
  intro N hN; induction hN with
  | refl => exact fun _ ↦ .refl
  | @step P x hx _ ih =>
    intro hPM
    have hxM : x ∈ M := hPM (le_sup_right (a := P) (b := F⟮x⟯) (mem_adjoin_simple_self F x))
    have hx2 : (⟨x, hxM⟩ : M) ^ 2 ∈ P.comap M.val := hx
    rw [comap_val_sup_adjoin_singleton (le_sup_left.trans hPM) hxM]
    exact IsQuadraticTower.step (⟨x, hxM⟩ : M) hx2 (ih (le_sup_left.trans hPM))

/-- `IsRadicalTower ⊥ M` in `E / F` implies `IsRadicalTower ⊥ ⊤` in `M / F`. -/
theorem isRadicalTower_top_of_bot {M : IntermediateField F E}
    (h : IsRadicalTower (⊥ : IntermediateField F E) M) :
    IsRadicalTower (⊥ : IntermediateField F M) (⊤ : IntermediateField F M) :=
  comap_val_bot_eq_bot M ▸ h.comap_val

/-- `Algebra.IsRadicalExtension F M` holds iff `M` is a radical tower over `⊥` inside `E`. -/
theorem algebra_isRadicalExtension_iff_isRadicalTower_bot (M : IntermediateField F E) :
    Algebra.IsRadicalExtension F M ↔ IsRadicalTower (⊥ : IntermediateField F E) M := by
  rw [Algebra.isRadicalExtension_iff]
  refine ⟨fun h ↦ ?_, isRadicalTower_top_of_bot⟩
  rw [← M.fieldRange_val, AlgHom.fieldRange_eq_map]
  simpa only [IntermediateField.map_bot] using h.map M.val

/-- `IsQuadraticTower ⊥ M` in `E / F` implies `IsQuadraticTower ⊥ ⊤` in `M / F`. -/
theorem isQuadraticTower_top_of_bot {M : IntermediateField F E}
    (h : IsQuadraticTower (⊥ : IntermediateField F E) M) :
    IsQuadraticTower (⊥ : IntermediateField F M) (⊤ : IntermediateField F M) :=
  comap_val_bot_eq_bot M ▸ h.comap_val

/-- `Algebra.IsQuadraticTowerExtension F M` holds iff `M` is a quadratic tower over `⊥` in `E`. -/
theorem algebra_isQuadraticTowerExtension_iff_isQuadraticTower_bot (M : IntermediateField F E) :
    Algebra.IsQuadraticTowerExtension F M ↔ IsQuadraticTower (⊥ : IntermediateField F E) M := by
  rw [Algebra.isQuadraticTowerExtension_iff]
  refine ⟨fun h ↦ ?_, isQuadraticTower_top_of_bot⟩
  rw [← M.fieldRange_val, AlgHom.fieldRange_eq_map]
  simpa only [IntermediateField.map_bot] using h.map M.val

/-- For `K : IntermediateField F E` and `M : IntermediateField K E`, `K ≤ M.restrictScalars F`. -/
theorem le_restrictScalars (K : IntermediateField F E) (M : IntermediateField K E) :
    K ≤ M.restrictScalars F :=
  fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩

/-- Restricting scalars of `M ⊔ adjoin K S` to `F` equals `M.restrictScalars F ⊔ adjoin F S`. -/
theorem restrictScalars_sup_adjoin (K : IntermediateField F E) (M : IntermediateField K E)
    (S : Set E) :
    (M ⊔ adjoin K S).restrictScalars F = M.restrictScalars F ⊔ adjoin F S := by
  rw [← IntermediateField.restrictScalars_sup, restrictScalars_adjoin_eq_sup, ← sup_assoc,
    sup_eq_left.mpr (le_restrictScalars K M)]

/-- Restricting scalars from `K` to `F` preserves `IsRadicalTower`. -/
theorem IsRadicalTower.restrictScalars {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} (h : IsRadicalTower M₁ M₂) :
    IsRadicalTower (M₁.restrictScalars F) (M₂.restrictScalars F) := by
  induction h with
  | refl => exact .refl
  | step x hn hx _ ih => rw [restrictScalars_sup_adjoin]; exact .step x hn hx ih

/-- Restricting scalars from `K` to `F` preserves `IsQuadraticTower`. -/
theorem IsQuadraticTower.restrictScalars {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} (h : IsQuadraticTower M₁ M₂) :
    IsQuadraticTower (M₁.restrictScalars F) (M₂.restrictScalars F) := by
  induction h with
  | refl => exact .refl
  | step x hx _ ih => rw [restrictScalars_sup_adjoin]; exact .step x hx ih

private lemma extendScalars_sup_adjoin_simple {K N : IntermediateField F E} (hKN : K ≤ N) (x : E) :
    IntermediateField.extendScalars (hKN.trans (le_sup_left (b := F⟮x⟯))) =
      IntermediateField.extendScalars hKN ⊔ K⟮x⟯ :=
  restrictScalars_injective F (by
    rw [extendScalars_restrictScalars, restrictScalars_sup_adjoin, extendScalars_restrictScalars])

/-- Extending scalars from `F` to `K ≤ L₁` preserves `IsRadicalTower`. -/
theorem IsRadicalTower.extendScalars {K L₁ L₂ : IntermediateField F E}
    (h₁ : K ≤ L₁) (h : IsRadicalTower L₁ L₂) :
    IsRadicalTower (IntermediateField.extendScalars h₁)
      (IntermediateField.extendScalars (h₁.trans h.le)) := by
  induction h with
  | refl => exact .refl
  | @step N x n hn hx hN ih =>
    exact extendScalars_sup_adjoin_simple (h₁.trans hN.le) x ▸ .step x hn hx ih

/-- Extending scalars from `F` to `K ≤ L₁` preserves `IsQuadraticTower`. -/
theorem IsQuadraticTower.extendScalars {K L₁ L₂ : IntermediateField F E}
    (h₁ : K ≤ L₁) (h : IsQuadraticTower L₁ L₂) :
    IsQuadraticTower (IntermediateField.extendScalars h₁)
      (IntermediateField.extendScalars (h₁.trans h.le)) := by
  induction h with
  | refl => exact .refl
  | @step N x hx hN ih =>
    exact extendScalars_sup_adjoin_simple (h₁.trans hN.le) x ▸ .step x hx ih

/-- Scalar restriction from `K` to `F` preserves and reflects `IsRadicalTower`. -/
theorem isRadicalTower_restrictScalars_iff {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsRadicalTower (M₁.restrictScalars F) (M₂.restrictScalars F) ↔ IsRadicalTower M₁ M₂ :=
  ⟨fun h ↦ h.extendScalars (le_restrictScalars K M₁), fun h ↦ h.restrictScalars⟩

/-- Scalar restriction from `K` to `F` preserves and reflects `IsQuadraticTower`. -/
theorem isQuadraticTower_restrictScalars_iff {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsQuadraticTower (M₁.restrictScalars F) (M₂.restrictScalars F) ↔ IsQuadraticTower M₁ M₂ :=
  ⟨fun h ↦ h.extendScalars (le_restrictScalars K M₁), fun h ↦ h.restrictScalars⟩

/-- Scalar restriction from `K` to `F` preserves and reflects `IsRadicallySolvable`. -/
theorem isRadicallySolvable_restrictScalars_iff {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsRadicallySolvable (M₁.restrictScalars F) (M₂.restrictScalars F) ↔
      IsRadicallySolvable M₁ M₂ := by
  simp only [isRadicallySolvable_iff]
  exact ⟨fun ⟨_, hN, hM₁N⟩ ↦
    ⟨IntermediateField.extendScalars ((le_restrictScalars K M₁).trans hM₁N.le), hN,
      hM₁N.extendScalars (le_restrictScalars K M₁)⟩,
   fun ⟨N, hN, hM₁N⟩ ↦ ⟨N.restrictScalars F, hN, hM₁N.restrictScalars⟩⟩

/-- Scalar restriction from `K` to `F` preserves and reflects `IsQuadraticallySolvable`. -/
theorem isQuadraticallySolvable_restrictScalars_iff {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsQuadraticallySolvable (M₁.restrictScalars F) (M₂.restrictScalars F) ↔
      IsQuadraticallySolvable M₁ M₂ := by
  simp only [isQuadraticallySolvable_iff]
  exact ⟨fun ⟨_, hN, hM₁N⟩ ↦
    ⟨IntermediateField.extendScalars ((le_restrictScalars K M₁).trans hM₁N.le), hN,
      hM₁N.extendScalars (le_restrictScalars K M₁)⟩,
   fun ⟨N, hN, hM₁N⟩ ↦ ⟨N.restrictScalars F, hN, hM₁N.restrictScalars⟩⟩

end MapComapAndScalars

/-! ### Bridge to `solvableByRad F E`, finite-dimensionality, and homomorphism transport -/

section SolvableByRadAndTransport

variable {F E E' : Type*} [Field F] [Field E] [Field E'] [Algebra F E] [Algebra F E']

/-- Every radical tower over `⊥ : IntermediateField F E` is contained in `solvableByRad F E`. -/
theorem IsRadicalTower.le_solvableByRad {M : IntermediateField F E}
    (h : IsRadicalTower (⊥ : IntermediateField F E) M) : M ≤ solvableByRad F E := by
  induction h with
  | refl => exact bot_le
  | step _ hn hx _ ih =>
    exact sup_le ih (adjoin_simple_le_iff.mpr (solvableByRad.rad_mem hn.ne' (ih hx)))

/-- Every intermediate field radically solvable over `⊥` is contained in `solvableByRad F E`. -/
theorem IsRadicallySolvable.le_solvableByRad {L : IntermediateField F E}
    (h : IsRadicallySolvable (⊥ : IntermediateField F E) L) : L ≤ solvableByRad F E := by
  rcases isRadicallySolvable_iff _ _ |>.mp h with ⟨_, hLM, hM⟩
  exact hLM.trans hM.le_solvableByRad

/-- For every `x ∈ solvableByRad F E`, `F⟮x⟯` is radically solvable over `⊥`. -/
theorem isRadicallySolvable_adjoin_simple_of_mem_solvableByRad {x : E}
    (hx : x ∈ solvableByRad F E) :
    IsRadicallySolvable (⊥ : IntermediateField F E) F⟮x⟯ := by
  induction hx using solvableByRad.induction with
  | mem a =>
    exact isRadicallySolvable_iff _ _ |>.mpr
      ⟨⊥, adjoin_simple_le_iff.mpr (IntermediateField.algebraMap_mem ⊥ a), .refl⟩
  | add x y _ _ ihx ihy =>
    rcases isRadicallySolvable_iff _ _ |>.mp ihx with ⟨Mx, hMx, hTx⟩
    rcases isRadicallySolvable_iff _ _ |>.mp ihy with ⟨My, hMy, hTy⟩
    exact isRadicallySolvable_iff _ _ |>.mpr ⟨Mx ⊔ My, adjoin_simple_le_iff.mpr
      (add_mem (le_sup_left (a := Mx) (hMx (mem_adjoin_simple_self F x)))
        (le_sup_right (b := My) (hMy (mem_adjoin_simple_self F y)))), hTx.sup hTy⟩
  | mul x y _ _ ihx ihy =>
    rcases isRadicallySolvable_iff _ _ |>.mp ihx with ⟨Mx, hMx, hTx⟩
    rcases isRadicallySolvable_iff _ _ |>.mp ihy with ⟨My, hMy, hTy⟩
    exact isRadicallySolvable_iff _ _ |>.mpr ⟨Mx ⊔ My, adjoin_simple_le_iff.mpr
      (mul_mem (le_sup_left (a := Mx) (hMx (mem_adjoin_simple_self F x)))
        (le_sup_right (b := My) (hMy (mem_adjoin_simple_self F y)))), hTx.sup hTy⟩
  | rad n x hn _ ih =>
    rcases isRadicallySolvable_iff _ _ |>.mp ih with ⟨M, hM, hTM⟩
    exact isRadicallySolvable_iff _ _ |>.mpr ⟨M ⊔ F⟮x⟯, le_sup_right,
      .step x (Nat.pos_of_ne_zero hn) (hM (mem_adjoin_simple_self F (x ^ n))) hTM⟩

/-- An element `x : E` lies in `solvableByRad F E` iff `F⟮x⟯` is radically solvable over `⊥`. -/
theorem mem_solvableByRad_iff_isRadicallySolvable {x : E} :
    x ∈ solvableByRad F E ↔ IsRadicallySolvable (⊥ : IntermediateField F E) F⟮x⟯ :=
  ⟨isRadicallySolvable_adjoin_simple_of_mem_solvableByRad,
    fun h ↦ h.le_solvableByRad (mem_adjoin_simple_self F x)⟩

/-- Every radical tower over `⊥ : IntermediateField F E` is finite-dimensional over `F`. -/
theorem IsRadicalTower.finiteDimensional_of_bot {M : IntermediateField F E}
    (h : IsRadicalTower (⊥ : IntermediateField F E) M) : FiniteDimensional F M := by
  let B : IntermediateField F E := ⊥
  have : FiniteDimensional ↥B ↥(IntermediateField.extendScalars h.le) := h.finiteDimensional
  exact FiniteDimensional.trans F ↥B ↥(IntermediateField.extendScalars h.le)

/-- Every intermediate field `L` radically solvable over `⊥` is finite-dimensional over `F`. -/
theorem IsRadicallySolvable.finiteDimensional_of_bot {L : IntermediateField F E}
    (h : IsRadicallySolvable (⊥ : IntermediateField F E) L) : FiniteDimensional F L := by
  let B : IntermediateField F E := ⊥
  have : FiniteDimensional ↥B ↥(IntermediateField.extendScalars (bot_le : B ≤ L)) :=
    h.finiteDimensional bot_le
  exact FiniteDimensional.trans F ↥B ↥(IntermediateField.extendScalars (bot_le : B ≤ L))

/-- Every intermediate field `L` quadratically solvable over `⊥` is finite-dimensional over `F`. -/
theorem IsQuadraticallySolvable.finiteDimensional_of_bot {L : IntermediateField F E}
    (h : IsQuadraticallySolvable (⊥ : IntermediateField F E) L) : FiniteDimensional F L :=
  h.isRadicallySolvable.finiteDimensional_of_bot

/-- Every `L ≥ K` quadratically solvable over `K` is finite-dimensional over `K`. -/
theorem IsQuadraticallySolvable.finiteDimensional {K L : IntermediateField F E}
    (hKL : K ≤ L) (h : IsQuadraticallySolvable K L) :
    FiniteDimensional K ↥(IntermediateField.extendScalars hKL) :=
  h.isRadicallySolvable.finiteDimensional hKL

/-- For finite-dimensional `L` over `F`, `IsRadicallySolvable ⊥ L ↔ L ≤ solvableByRad F E`. -/
theorem isRadicallySolvable_bot_iff_le_solvableByRad {L : IntermediateField F E}
    [FiniteDimensional F L] :
    IsRadicallySolvable (⊥ : IntermediateField F E) L ↔ L ≤ solvableByRad F E := by
  refine ⟨fun h ↦ h.le_solvableByRad, fun hL ↦ ?_⟩
  let b := Module.Free.chooseBasis F L
  have hb : ∀ i, ∃ M : IntermediateField F E, F⟮(b i : E)⟯ ≤ M ∧ IsRadicalTower ⊥ M :=
    fun i ↦ isRadicallySolvable_iff _ _ |>.mp
      (isRadicallySolvable_adjoin_simple_of_mem_solvableByRad (hL (b i).property))
  choose M hM hTM using hb
  refine isRadicallySolvable_iff _ _ |>.mpr
    ⟨⊥ ⊔ Finset.univ.sup M, fun y hy ↦ ?_,
      IsRadicalTower.sup_finsetSup Finset.univ ⊥ fun i _ ↦ hTM i⟩
  have hy' := congr_arg (Subtype.val : L → E) (b.sum_repr ⟨y, hy⟩)
  dsimp only at hy'; rw [← hy', AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun i _ ↦ ?_
  rw [SetLike.val_smul]
  refine Subalgebra.smul_mem (⊥ ⊔ Finset.univ.sup M).toSubalgebra ?_ (b.repr ⟨y, hy⟩ i)
  exact le_sup_right (a := (⊥ : IntermediateField F E)) (b := Finset.univ.sup M)
    (Finset.le_sup (f := M) (Finset.mem_univ i) (hM i (mem_adjoin_simple_self F (b i : E))))

/-- Unconditional radical closure equivalence: `IsRadicallySolvable ⊥ L` holds iff `L` is
finite-dimensional over `F` and `L ≤ solvableByRad F E`. -/
theorem isRadicallySolvable_bot_iff {L : IntermediateField F E} :
    IsRadicallySolvable (⊥ : IntermediateField F E) L ↔
      FiniteDimensional F L ∧ L ≤ solvableByRad F E :=
  ⟨fun h ↦ ⟨h.finiteDimensional_of_bot, h.le_solvableByRad⟩, fun ⟨hfin, hL⟩ ↦ by
    have := hfin; exact isRadicallySolvable_bot_iff_le_solvableByRad.mpr hL⟩

/-- In a tower `K₁ ≤ K₂ ≤ K₃`, `[K₃ : K₁] < ∞` implies `[K₂ : K₁] < ∞`. -/
theorem finiteDimensional_extendScalars_left {K₁ K₂ K₃ : IntermediateField F E}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃)
    [FiniteDimensional K₁ ↥(IntermediateField.extendScalars (h₁₂.trans h₂₃))] :
    FiniteDimensional K₁ ↥(IntermediateField.extendScalars h₁₂) := by
  let E_mid : IntermediateField K₁ E := IntermediateField.extendScalars h₁₂
  let E_top : IntermediateField K₁ E := IntermediateField.extendScalars (h₁₂.trans h₂₃)
  let : Algebra E_mid E_top := (IntermediateField.extendScalars h₂₃).algebra
  have : IsScalarTower K₁ E_mid E_top := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact FiniteDimensional.left K₁ E_mid E_top

/-- In a tower `K₁ ≤ K₂ ≤ K₃`, `[K₃ : K₁] < ∞` implies `[K₃ : K₂] < ∞`. -/
theorem finiteDimensional_extendScalars_right {K₁ K₂ K₃ : IntermediateField F E}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃)
    [FiniteDimensional K₁ ↥(IntermediateField.extendScalars (h₁₂.trans h₂₃))] :
    FiniteDimensional K₂ ↥(IntermediateField.extendScalars h₂₃) := by
  let E_mid : IntermediateField K₁ E := IntermediateField.extendScalars h₁₂
  let E_top : IntermediateField K₁ E := IntermediateField.extendScalars (h₁₂.trans h₂₃)
  let : Algebra E_mid E_top := (IntermediateField.extendScalars h₂₃).algebra
  have : IsScalarTower K₁ E_mid E_top := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact FiniteDimensional.right K₁ E_mid E_top

/-- Any `f : L₁ →ₐ[F] E'` into `[IsAlgClosed E']` extends to `ψ : M →ₐ[F] E'` on any `M ≥ L₁`
finite-dimensional over `K₁ ≤ L₁`. -/
theorem exists_algHom_extend_of_finiteDimensional [IsAlgClosed E']
    {K₁ L₁ M : IntermediateField F E} (hKL : K₁ ≤ L₁) (hLM : L₁ ≤ M)
    [FiniteDimensional K₁ ↥(IntermediateField.extendScalars (hKL.trans hLM))]
    (f : L₁ →ₐ[F] E') :
    ∃ ψ : M →ₐ[F] E', ∀ x : L₁, ψ ⟨x.val, hLM x.property⟩ = f x := by
  have : FiniteDimensional L₁ ↥(IntermediateField.extendScalars hLM) :=
    finiteDimensional_extendScalars_right hKL hLM
  have : Algebra.IsAlgebraic L₁ ↥(IntermediateField.extendScalars hLM) :=
    Algebra.IsAlgebraic.of_finite L₁ ↥(IntermediateField.extendScalars hLM)
  let : Algebra L₁ E' := f.toRingHom.toAlgebra
  let ψ_L₁ : ↥(IntermediateField.extendScalars hLM) →ₐ[L₁] E' := IsAlgClosed.lift
  have : IsScalarTower F L₁ ↥(IntermediateField.extendScalars hLM) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L₁ E' := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact ⟨ψ_L₁.restrictScalars F, fun x ↦ ψ_L₁.commutes x⟩

private lemma exists_algHom_map_comap_and_le [IsAlgClosed E']
    {K₁ L₁ M : IntermediateField F E} {K₂ L₂ : IntermediateField F E'}
    (hKL₁ : K₁ ≤ L₁) (f : L₁ →ₐ[F] E')
    (hK : (K₁.comap L₁.val).map f = K₂) (hL : (⊤ : IntermediateField F L₁).map f = L₂)
    (hLM : L₁ ≤ M) (hKM : K₁ ≤ M)
    [hfin : FiniteDimensional K₁ ↥(IntermediateField.extendScalars hKM)] :
    ∃ ψ : M →ₐ[F] E',
      (K₁.comap M.val).map ψ = K₂ ∧ L₂ ≤ (⊤ : IntermediateField F M).map ψ := by
  have : FiniteDimensional K₁ ↥(IntermediateField.extendScalars (hKL₁.trans hLM)) := hfin
  obtain ⟨ψ, hψ⟩ := exists_algHom_extend_of_finiteDimensional hKL₁ hLM f
  refine ⟨ψ, ?_, ?_⟩
  · rw [← hK]; ext z; simp only [IntermediateField.mem_map]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨⟨y.val, hKL₁ hy⟩, hy, hyz.symm ▸ (hψ ⟨y.val, hKL₁ hy⟩).symm⟩,
      fun ⟨y, hy, hyz⟩ ↦ ⟨⟨y.val, hLM y.property⟩, hy, hyz.symm ▸ hψ y⟩⟩
  · rw [← hL]; rintro _ ⟨y, _, rfl⟩; exact ⟨⟨y.val, hLM y.property⟩, trivial, hψ y⟩

/-- Transport of `IsRadicallySolvable` along `f : L₁ →ₐ[F] E'` into `[IsAlgClosed E']` mapping
`K₁` onto `K₂` and `L₁` onto `L₂`. -/
theorem IsRadicallySolvable.of_algHom [IsAlgClosed E']
    {K₁ L₁ : IntermediateField F E} {K₂ L₂ : IntermediateField F E'}
    (hKL₁ : K₁ ≤ L₁) (f : L₁ →ₐ[F] E')
    (hK : (K₁.comap L₁.val).map f = K₂) (hL : (⊤ : IntermediateField F L₁).map f = L₂)
    (h : IsRadicallySolvable K₁ L₁) :
    IsRadicallySolvable K₂ L₂ := by
  rcases isRadicallySolvable_iff _ _ |>.mp h with ⟨M, hLM, hKM⟩
  have := hKM.finiteDimensional
  obtain ⟨ψ, hK_eq, hL_le⟩ := exists_algHom_map_comap_and_le hKL₁ f hK hL hLM hKM.le
  exact isRadicallySolvable_iff _ _ |>.mpr
    ⟨(⊤ : IntermediateField F M).map ψ, hL_le, hK_eq ▸ hKM.comap_val.map ψ⟩

/-- Transport of `IsQuadraticallySolvable` along `f : L₁ →ₐ[F] E'` into `[IsAlgClosed E']` mapping
`K₁` onto `K₂` and `L₁` onto `L₂`. -/
theorem IsQuadraticallySolvable.of_algHom [IsAlgClosed E']
    {K₁ L₁ : IntermediateField F E} {K₂ L₂ : IntermediateField F E'}
    (hKL₁ : K₁ ≤ L₁) (f : L₁ →ₐ[F] E')
    (hK : (K₁.comap L₁.val).map f = K₂) (hL : (⊤ : IntermediateField F L₁).map f = L₂)
    (h : IsQuadraticallySolvable K₁ L₁) :
    IsQuadraticallySolvable K₂ L₂ := by
  rcases isQuadraticallySolvable_iff _ _ |>.mp h with ⟨M, hLM, hKM⟩
  have := hKM.isRadicalTower.finiteDimensional
  obtain ⟨ψ, hK_eq, hL_le⟩ := exists_algHom_map_comap_and_le hKL₁ f hK hL hLM hKM.le
  exact isQuadraticallySolvable_iff _ _ |>.mpr
    ⟨(⊤ : IntermediateField F M).map ψ, hL_le, hK_eq ▸ hKM.comap_val.map ψ⟩

end SolvableByRadAndTransport

/-! ### Rational function field witnesses -/

section RatFuncWitnesses

variable {F : Type*} [Field F]

/-- In `RatFunc F` over any field `F`, `[RatFunc F : F⟮X ^ 2⟯] = 2`. -/
theorem ratFunc_finrank_adjoin_X_sq :
    Module.finrank ↥F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (RatFunc F) = 2 := by
  rw [RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_one, Nat.max_zero]

/-- In `RatFunc F`, the intermediate field `F⟮X ^ 2⟯` is distinct from `⊤`. -/
theorem ratFunc_adjoin_X_sq_ne_top :
    F⟮(RatFunc.X : RatFunc F) ^ 2⟯ ≠ (⊤ : IntermediateField F (RatFunc F)) := by
  intro h; have hfin := ratFunc_finrank_adjoin_X_sq (F := F)
  rw [h, IntermediateField.finrank_top] at hfin; omega

/-- In `RatFunc F`, the intermediate field `F⟮X ^ 2⟯` is strictly smaller than `⊤`. -/
theorem ratFunc_adjoin_X_sq_lt_top :
    F⟮(RatFunc.X : RatFunc F) ^ 2⟯ < (⊤ : IntermediateField F (RatFunc F)) :=
  lt_top_iff_ne_top.mpr ratFunc_adjoin_X_sq_ne_top

/-- The lattice `IntermediateField F (RatFunc F)` is nontrivial over every field `F`. -/
instance instNontrivialIntermediateFieldRatFunc :
    Nontrivial (IntermediateField F (RatFunc F)) :=
  ⟨⟨F⟮(RatFunc.X : RatFunc F) ^ 2⟯, ⊤, ratFunc_adjoin_X_sq_ne_top⟩⟩

/-- Adjoining `RatFunc.X` to `F⟮X ^ 2⟯` in `RatFunc F` is a single quadratic step to `⊤`. -/
theorem isQuadraticStep_ratFunc_adjoin_X_sq_top :
    IsQuadraticStep F⟮(RatFunc.X : RatFunc F) ^ 2⟯
      (⊤ : IntermediateField F (RatFunc F)) (RatFunc.X : RatFunc F) :=
  ⟨mem_adjoin_simple_self F ((RatFunc.X : RatFunc F) ^ 2), by rw [RatFunc.adjoin_X, sup_top_eq]⟩

/-- In `RatFunc F`, the two-term chain `(F⟮X ^ 2⟯, ⊤)` is a quadratic tower chain. -/
theorem isQuadraticTowerChain_ratFunc_adjoin_X_sq_top :
    IsQuadraticTowerChain F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (⊤ : IntermediateField F (RatFunc F))
      (Fin.snoc (fun _ : Fin 1 ↦ F⟮(RatFunc.X : RatFunc F) ^ 2⟯) ⊤) := by
  refine ⟨Fin.snoc_castSucc _ _ 0, Fin.snoc_last _ _, fun i ↦ ⟨RatFunc.X, ?_⟩⟩
  have hi : i = Fin.last 0 := Subsingleton.elim _ _
  rw [hi, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  exact isQuadraticStep_ratFunc_adjoin_X_sq_top (F := F)

/-- In `RatFunc F`, the two-term chain `(F⟮X ^ 2⟯, ⊤)` is a radical tower chain. -/
theorem isRadicalTowerChain_ratFunc_adjoin_X_sq_top :
    IsRadicalTowerChain F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (⊤ : IntermediateField F (RatFunc F))
      (Fin.snoc (fun _ : Fin 1 ↦ F⟮(RatFunc.X : RatFunc F) ^ 2⟯) ⊤) :=
  isQuadraticTowerChain_ratFunc_adjoin_X_sq_top.isRadicalTowerChain

/-- In `RatFunc F`, the top intermediate field `⊤` is a quadratic tower over `F⟮X ^ 2⟯`. -/
theorem isQuadraticTower_ratFunc_adjoin_X_sq_top :
    IsQuadraticTower F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (⊤ : IntermediateField F (RatFunc F)) :=
  isQuadraticTower_iff_exists_isQuadraticTowerChain.mpr
    ⟨1, _, isQuadraticTowerChain_ratFunc_adjoin_X_sq_top⟩

variable (F) in
/-- Over any field `F`, there exist intermediate fields `K < L` in `IntermediateField F (RatFunc F)`
forming a quadratic tower `IsQuadraticTower K L`. -/
theorem exists_lt_isQuadraticTower_ratFunc :
    ∃ (K L : IntermediateField F (RatFunc F)) (_ : K < L), IsQuadraticTower K L :=
  ⟨F⟮(RatFunc.X : RatFunc F) ^ 2⟯, ⊤, ratFunc_adjoin_X_sq_lt_top,
    isQuadraticTower_ratFunc_adjoin_X_sq_top⟩

/-- Over any field `F`, `RatFunc F` is a standalone quadratic tower extension of `F⟮X ^ 2⟯`. -/
instance instIsQuadraticTowerExtensionRatFuncAdjoinXSq :
    Algebra.IsQuadraticTowerExtension ↥F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (RatFunc F) := by
  rw [Algebra.isQuadraticTowerExtension_iff]
  exact isQuadraticTower_restrictScalars_iff.mp (by
    simpa only [restrictScalars_bot_eq_self, restrictScalars_top] using
      isQuadraticTower_ratFunc_adjoin_X_sq_top (F := F))

/-- Over any field `F`, `RatFunc F` is a standalone radical extension of `F⟮X ^ 2⟯`. -/
instance instIsRadicalExtensionRatFuncAdjoinXSq :
    Algebra.IsRadicalExtension ↥F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (RatFunc F) :=
  inferInstance

variable (F) in
/-- Transcendental negative witness: `¬ IsQuadraticallySolvable ⊥ ⊤` on `RatFunc F / F`. -/
theorem not_isQuadraticallySolvable_top_ratFunc :
    ¬ IsQuadraticallySolvable (⊥ : IntermediateField F (RatFunc F)) ⊤ :=
  fun h ↦ not_isRadicallySolvable_top_ratFunc F h.isRadicallySolvable

variable (F) in
/-- Transcendental negative witness: `¬ IsRadicalTower ⊥ ⊤` on `RatFunc F / F`. -/
theorem not_isRadicalTower_top_ratFunc :
    ¬ IsRadicalTower (⊥ : IntermediateField F (RatFunc F)) ⊤ :=
  fun h ↦ not_isRadicallySolvable_top_ratFunc F h.isRadicallySolvable

variable (F) in
/-- Transcendental negative witness: `¬ IsQuadraticTower ⊥ ⊤` on `RatFunc F / F`. -/
theorem not_isQuadraticTower_top_ratFunc :
    ¬ IsQuadraticTower (⊥ : IntermediateField F (RatFunc F)) ⊤ :=
  fun h ↦ not_isQuadraticallySolvable_top_ratFunc F h.isQuadraticallySolvable

/-- In `RatFunc F`, no finite chain is a radical tower chain from `⊥` to `⊤`. -/
theorem not_isRadicalTowerChain_ratFunc_bot_top {t : ℕ}
    (M : Fin (t + 1) → IntermediateField F (RatFunc F)) :
    ¬ IsRadicalTowerChain (⊥ : IntermediateField F (RatFunc F)) ⊤ M :=
  fun h ↦ not_isRadicalTower_top_ratFunc F
    (isRadicalTower_iff_exists_isRadicalTowerChain.mpr ⟨t, M, h⟩)

/-- In `RatFunc F`, no finite chain is a quadratic tower chain from `⊥` to `⊤`. -/
theorem not_isQuadraticTowerChain_ratFunc_bot_top {t : ℕ}
    (M : Fin (t + 1) → IntermediateField F (RatFunc F)) :
    ¬ IsQuadraticTowerChain (⊥ : IntermediateField F (RatFunc F)) ⊤ M :=
  fun h ↦ not_isQuadraticTower_top_ratFunc F
    (isQuadraticTower_iff_exists_isQuadraticTowerChain.mpr ⟨t, M, h⟩)

/-- In `RatFunc F`, `⊤` is not a single radical step over `⊥` for any generator and exponent. -/
theorem not_isRadicalStep_ratFunc_bot_top (x : RatFunc F) (n : ℕ) :
    ¬ IsRadicalStep (⊥ : IntermediateField F (RatFunc F)) ⊤ x n := by
  rintro ⟨hn, hx, htop⟩
  exact not_isRadicalTower_top_ratFunc F (htop ▸ IsRadicalTower.step x hn hx .refl)

/-- In `RatFunc F`, `⊤` is not a single quadratic step over `⊥` for any generator. -/
theorem not_isQuadraticStep_ratFunc_bot_top (x : RatFunc F) :
    ¬ IsQuadraticStep (⊥ : IntermediateField F (RatFunc F)) ⊤ x :=
  fun h ↦ not_isRadicalStep_ratFunc_bot_top x 2 h.isRadicalStep

variable (F) in
/-- Over any field `F`, `RatFunc F` is not a standalone radical extension of `F`. -/
theorem not_isRadicalExtension_ratFunc : ¬ Algebra.IsRadicalExtension F (RatFunc F) :=
  fun h ↦ not_isRadicalTower_top_ratFunc F h.isRadicalTower_bot_top

variable (F) in
/-- Over any field `F`, `RatFunc F` is not a standalone quadratic tower extension of `F`. -/
theorem not_isQuadraticTowerExtension_ratFunc :
    ¬ Algebra.IsQuadraticTowerExtension F (RatFunc F) :=
  fun h ↦ not_isQuadraticTower_top_ratFunc F h.isQuadraticTower_bot_top

end RatFuncWitnesses

end IntermediateField
