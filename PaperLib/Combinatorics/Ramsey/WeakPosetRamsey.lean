module

public import PaperLib.Combinatorics.Ramsey.BinaryPosetRamsey
public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet

/-!
# Weak Poset Ramsey Numbers and Boolean-Lattice Poset Ramsey Conjectures

This module develops canonical infrastructure for multicolor, diagonal, and binary weak poset
Ramsey numbers in Boolean lattices together with open conjectures on Boolean-lattice poset Ramsey
numbers under standard Lean axioms:

1. **Weak copies and weak poset Ramsey numbers (`Order.weakPosetRamsey`,
   `Order.weakPosetRamsey2`)**: monochromatic weak copies `Order.HasMonoWeakPosetCopy` built on
   `Order.IsWeakSubposet`, multicolor, diagonal, and binary weak poset Ramsey predicates and
   numbers, finiteness, threshold characterizations, and comparison bounds
   $\mathrm{R}^{\mathrm{w}} \le R$.
2. **Boolean-lattice poset Ramsey open conjectures**: `Order.LuThompsonCubeRamseyConjecture`,
   `Order.StrongOffDiagCubeRamseyConjecture`, `Order.FixedCubeRamseyConjecture`, and
   `Order.WeakInducedCubeRamseyGapConjecture`, together with conditional implications, asymptotic
   equivalences, and the exact evaluation $\mathrm{R}^{\mathrm{w}}(V_1, V_1) = 2$.

## Main declarations

* `Order.HasMonoWeakPosetCopy`, `Order.IsWeakPosetRamseyOn`, `Order.IsWeakPosetRamsey`,
  `Order.weakPosetRamsey`, `Order.weakPosetRamseyDiag`, `Order.IsWeakPosetRamsey2On`,
  `Order.IsWeakPosetRamsey2`, `Order.weakPosetRamsey2`, `Order.weakPosetRamsey2_self`,
  `Order.weakPosetRamsey_le_posetRamsey`, `Order.weakPosetRamseyDiag_le_posetRamseyDiag`,
  `Order.weakPosetRamsey2_le_posetRamsey2`.
* `Order.LuThompsonCubeRamseyConjecture`, `Order.StrongOffDiagCubeRamseyConjecture`,
  `Order.luThompsonCubeRamseyConjecture_of_strongOffDiagCubeRamseyConjecture`,
  `Order.FixedCubeRamseyConjecture`, `Order.WeakInducedCubeRamseyGapConjecture`,
  `Order.weakInducedCubeRamseyGapConjecture_iff_isBigO`.
* `Order.weakPosetRamsey2_coFanPoset_one`: exact evaluation
  $\mathrm{R}^{\mathrm{w}}(V_1, V_1) = 2$.

## References

* Maria Axenovich, Christian Winter, *Diagonal poset Ramsey numbers*, arXiv:2402.13423 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### 1. Weak Copies and Weak Poset Ramsey Numbers $\mathrm{R}^{\mathrm{w}}(P, Q)$ -/

section WeakPosetRamsey

private def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := i.val == 1
  invFun b := cond b 1 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- A coloring `χ : H → κ` contains a monochromatic weak copy of `P` in color `c : κ` if `P` is a
weak subposet (`Order.IsWeakSubposet`) of the color fiber `{x : H // χ x = c}`. -/
def HasMonoWeakPosetCopy (P : Type*) [Preorder P] {H κ : Type*} [Preorder H]
    (χ : H → κ) (c : κ) : Prop := IsWeakSubposet P {x : H // χ x = c}

lemma hasMonoWeakPosetCopy_def (P : Type*) [Preorder P] {H κ : Type*} [Preorder H]
    (χ : H → κ) (c : κ) : HasMonoWeakPosetCopy P χ c = IsWeakSubposet P {x : H // χ x = c} := by
  rfl

@[grind =] theorem hasMonoWeakPosetCopy_iff {P H κ : Type*} [Preorder P] [Preorder H]
    {χ : H → κ} {c : κ} : HasMonoWeakPosetCopy P χ c ↔
      ∃ ψ : P → H, Function.Injective ψ ∧ Monotone ψ ∧ ∀ x, χ (ψ x) = c := by
  rw [hasMonoWeakPosetCopy_def, isWeakSubposet_iff]
  exact ⟨fun ⟨f, hfinj, hfmono⟩ ↦
      ⟨fun x ↦ (f x).val, fun a b h ↦ hfinj (Subtype.ext h), hfmono, fun x ↦ (f x).property⟩,
    fun ⟨ψ, hψinj, hψmono, hχ⟩ ↦
      ⟨fun x ↦ ⟨ψ x, hχ x⟩, fun a b h ↦ hψinj (congrArg Subtype.val h), hψmono⟩⟩

/-- Every monochromatic induced copy is in particular a monochromatic weak copy. -/
theorem HasMonoPosetCopy.to_hasMonoWeakPosetCopy {P H κ : Type*} [Preorder P] [Preorder H]
    {χ : H → κ} {c : κ} (h : HasMonoPosetCopy P χ c) : HasMonoWeakPosetCopy P χ c := by
  rw [hasMonoPosetCopy_iff] at h
  obtain ⟨f, hf⟩ := h
  exact hasMonoWeakPosetCopy_iff.mpr ⟨f, f.injective, f.monotone, hf⟩

/-- Contravariance of `HasMonoWeakPosetCopy` along `IsWeakSubposet` on the pattern poset. -/
theorem HasMonoWeakPosetCopy.of_isWeakSubposet_left {P₁ P₂ H κ : Type*}
    [Preorder P₁] [Preorder P₂] [Preorder H] {χ : H → κ} {c : κ}
    (g : IsWeakSubposet P₁ P₂) (h : HasMonoWeakPosetCopy P₂ χ c) :
    HasMonoWeakPosetCopy P₁ χ c := g.trans h

/-- Pushforward of `HasMonoWeakPosetCopy` along an injective monotone map on the host poset. -/
theorem HasMonoWeakPosetCopy.of_injective_monotone_right {P H₁ H₂ κ : Type*}
    [Preorder P] [Preorder H₁] [Preorder H₂] {χ : H₂ → κ} {c : κ} {g : H₁ → H₂}
    (hginj : Function.Injective g) (hgmono : Monotone g)
    (h : HasMonoWeakPosetCopy P (χ ∘ g) c) : HasMonoWeakPosetCopy P χ c := by
  obtain ⟨ψ, hψinj, hψmono, hχ⟩ := hasMonoWeakPosetCopy_iff.mp h
  exact hasMonoWeakPosetCopy_iff.mpr ⟨g ∘ ψ, hginj.comp hψinj, hgmono.comp hψmono, hχ⟩

/-- Pushforward of `HasMonoWeakPosetCopy` along an order embedding on the host poset. -/
theorem HasMonoWeakPosetCopy.of_orderEmbedding_right {P H₁ H₂ κ : Type*}
    [Preorder P] [Preorder H₁] [Preorder H₂] {χ : H₂ → κ} {c : κ}
    (g : H₁ ↪o H₂) (h : HasMonoWeakPosetCopy P (χ ∘ g) c) : HasMonoWeakPosetCopy P χ c :=
  h.of_injective_monotone_right g.injective g.monotone

/-- Invariance of `HasMonoWeakPosetCopy` under order isomorphism of the pattern poset. -/
theorem HasMonoWeakPosetCopy.congr_left {P₁ P₂ H κ : Type*}
    [Preorder P₁] [Preorder P₂] [Preorder H] {χ : H → κ} {c : κ} (e : P₁ ≃o P₂) :
    HasMonoWeakPosetCopy P₁ χ c ↔ HasMonoWeakPosetCopy P₂ χ c :=
  isWeakSubposet_congr e (OrderIso.refl _)

/-- Invariance of `HasMonoWeakPosetCopy` under order isomorphism of the host poset. -/
theorem HasMonoWeakPosetCopy.congr_right {P H₁ H₂ κ : Type*}
    [Preorder P] [Preorder H₁] [Preorder H₂] (e : H₁ ≃o H₂) (χ : H₂ → κ) (c : κ) :
    HasMonoWeakPosetCopy P (χ ∘ e) c ↔ HasMonoWeakPosetCopy P χ c :=
  ⟨fun h ↦ h.of_orderEmbedding_right e.toOrderEmbedding, fun h ↦ by
    obtain ⟨ψ, hψinj, hψmono, hχ⟩ := hasMonoWeakPosetCopy_iff.mp h
    exact hasMonoWeakPosetCopy_iff.mpr
      ⟨e.symm ∘ ψ, e.symm.injective.comp hψinj, e.symm.monotone.comp hψmono,
        fun x ↦ by simpa [Function.comp_apply] using hχ x⟩⟩

/-- A host preorder `H` is weak poset-Ramsey for a `κ`-indexed family `P` if every coloring
`χ : H → κ` yields a color `c : κ` with a monochromatic weak copy of `P c`. -/
def IsWeakPosetRamseyOn (H : Type*) [Preorder H] {κ : Type*}
    (P : κ → Type*) [∀ c, Preorder (P c)] : Prop :=
  ∀ χ : H → κ, ∃ c : κ, HasMonoWeakPosetCopy (P c) χ c

lemma isWeakPosetRamseyOn_def (H : Type*) [Preorder H] {κ : Type*}
    (P : κ → Type*) [∀ c, Preorder (P c)] :
    IsWeakPosetRamseyOn H P = (∀ χ : H → κ, ∃ c : κ, HasMonoWeakPosetCopy (P c) χ c) := by rfl

@[grind =] lemma isWeakPosetRamseyOn_iff {H : Type*} [Preorder H] {κ : Type*}
    {P : κ → Type*} [∀ c, Preorder (P c)] :
    IsWeakPosetRamseyOn H P ↔ ∀ χ : H → κ, ∃ c : κ, HasMonoWeakPosetCopy (P c) χ c := by rfl

/-- Induced poset-Ramsey implies weak poset-Ramsey on any host preorder. -/
theorem IsPosetRamseyOn.to_isWeakPosetRamseyOn {H : Type*} [Preorder H] {κ : Type*}
    {P : κ → Type*} [∀ c, Preorder (P c)] (h : IsPosetRamseyOn H P) :
    IsWeakPosetRamseyOn H P := fun χ ↦ let ⟨c, hc⟩ := h χ; ⟨c, hc.to_hasMonoWeakPosetCopy⟩

/-- Covariance of `IsWeakPosetRamseyOn` under injective monotone maps of the host preorder. -/
theorem IsWeakPosetRamseyOn.of_injective_monotone {H₁ H₂ κ : Type*} [Preorder H₁] [Preorder H₂]
    {P : κ → Type*} [∀ c, Preorder (P c)] {g : H₁ → H₂}
    (hginj : Function.Injective g) (hgmono : Monotone g) (h : IsWeakPosetRamseyOn H₁ P) :
    IsWeakPosetRamseyOn H₂ P := fun χ ↦
  let ⟨c, hc⟩ := h (χ ∘ g); ⟨c, hc.of_injective_monotone_right hginj hgmono⟩

/-- Covariance of `IsWeakPosetRamseyOn` under order embeddings of the host preorder. -/
theorem IsWeakPosetRamseyOn.of_orderEmbedding {H₁ H₂ κ : Type*} [Preorder H₁] [Preorder H₂]
    {P : κ → Type*} [∀ c, Preorder (P c)] (g : H₁ ↪o H₂) (h : IsWeakPosetRamseyOn H₁ P) :
    IsWeakPosetRamseyOn H₂ P := h.of_injective_monotone g.injective g.monotone

/-- Invariance of `IsWeakPosetRamseyOn` under order isomorphism of the host preorder. -/
theorem isWeakPosetRamseyOn_congr_host {H₁ H₂ κ : Type*} [Preorder H₁] [Preorder H₂]
    {P : κ → Type*} [∀ c, Preorder (P c)] (e : H₁ ≃o H₂) :
    IsWeakPosetRamseyOn H₁ P ↔ IsWeakPosetRamseyOn H₂ P :=
  ⟨fun h ↦ h.of_orderEmbedding e.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding⟩

/-- Invariance of `IsWeakPosetRamseyOn` under reindexing colors by `σ : κ' ≃ κ`. -/
theorem isWeakPosetRamseyOn_comp_equiv {H κ κ' : Type*} [Preorder H]
    {P : κ → Type*} [∀ c, Preorder (P c)] (σ : κ' ≃ κ) :
    IsWeakPosetRamseyOn H (fun c' ↦ P (σ c')) ↔ IsWeakPosetRamseyOn H P := by
  constructor
  · intro h χ
    obtain ⟨c', hc'⟩ := h (σ.symm ∘ χ)
    obtain ⟨ψ, hψinj, hψmono, hχ⟩ := hasMonoWeakPosetCopy_iff.mp hc'
    exact ⟨σ c', hasMonoWeakPosetCopy_iff.mpr
      ⟨ψ, hψinj, hψmono, fun x ↦ σ.symm_apply_eq.mp (hχ x)⟩⟩
  · intro h χ
    obtain ⟨c, hc⟩ := h (σ ∘ χ)
    obtain ⟨c', rfl⟩ := σ.surjective c
    obtain ⟨ψ, hψinj, hψmono, hχ⟩ := hasMonoWeakPosetCopy_iff.mp hc
    exact ⟨c', hasMonoWeakPosetCopy_iff.mpr ⟨ψ, hψinj, hψmono, fun x ↦ σ.injective (hχ x)⟩⟩

/-- Contravariance of `IsWeakPosetRamseyOn` under fiberwise weak subposet inclusions. -/
theorem isWeakPosetRamseyOn_of_isWeakSubposet {H κ : Type*} [Preorder H]
    {P₁ P₂ : κ → Type*} [∀ c, Preorder (P₁ c)] [∀ c, Preorder (P₂ c)]
    (f : ∀ c, IsWeakSubposet (P₁ c) (P₂ c)) (h : IsWeakPosetRamseyOn H P₂) :
    IsWeakPosetRamseyOn H P₁ := fun χ ↦ let ⟨c, hc⟩ := h χ; ⟨c, hc.of_isWeakSubposet_left (f c)⟩

/-- Invariance of `IsWeakPosetRamseyOn` under fiberwise order isomorphisms of target posets. -/
theorem isWeakPosetRamseyOn_congr_poset {H κ : Type*} [Preorder H]
    {P₁ P₂ : κ → Type*} [∀ c, Preorder (P₁ c)] [∀ c, Preorder (P₂ c)] (e : ∀ c, P₁ c ≃o P₂ c) :
    IsWeakPosetRamseyOn H P₁ ↔ IsWeakPosetRamseyOn H P₂ :=
  ⟨fun h χ ↦ let ⟨c, hc⟩ := h χ; ⟨c, (HasMonoWeakPosetCopy.congr_left (e c)).mp hc⟩,
   fun h χ ↦ let ⟨c, hc⟩ := h χ; ⟨c, (HasMonoWeakPosetCopy.congr_left (e c)).mpr hc⟩⟩

/-- The `N`-dimensional Boolean lattice `Finset (Fin N)` is weak poset-Ramsey for `P`. -/
def IsWeakPosetRamsey (N : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, Preorder (P c)] : Prop :=
  IsWeakPosetRamseyOn (Finset (Fin N)) P

lemma isWeakPosetRamsey_def (N : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, Preorder (P c)] :
    IsWeakPosetRamsey N P = IsWeakPosetRamseyOn (Finset (Fin N)) P := by rfl

@[grind =] lemma isWeakPosetRamsey_iff {N : ℕ} {κ : Type*} {P : κ → Type*} [∀ c, Preorder (P c)] :
    IsWeakPosetRamsey N P ↔
      ∀ χ : Finset (Fin N) → κ, ∃ c : κ, HasMonoWeakPosetCopy (P c) χ c := by rfl

/-- Any finite Boolean lattice `Finset α` of dimension `Fintype.card α = N` has the same weak
poset Ramsey property as `Finset (Fin N)`. -/
theorem isWeakPosetRamsey_iff_finset_card {α κ : Type*} [Fintype α] {N : ℕ}
    (h : Fintype.card α = N) {P : κ → Type*} [∀ c, Preorder (P c)] :
    IsWeakPosetRamseyOn (Finset α) P ↔ IsWeakPosetRamsey N P :=
  isWeakPosetRamseyOn_congr_host (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq h))

/-- Upward monotonicity of `IsWeakPosetRamsey` in the Boolean lattice dimension `N`. -/
theorem IsWeakPosetRamsey.mono {M N : ℕ} {κ : Type*} {P : κ → Type*} [∀ c, Preorder (P c)]
    (hMN : M ≤ N) (h : IsWeakPosetRamsey M P) : IsWeakPosetRamsey N P :=
  IsWeakPosetRamseyOn.of_orderEmbedding (finsetFinCastLE hMN) h

/-- Induced `IsPosetRamsey` implies `IsWeakPosetRamsey` at the same dimension `N`. -/
theorem IsPosetRamsey.to_isWeakPosetRamsey {N : ℕ} {κ : Type*}
    {P : κ → Type*} [∀ c, Preorder (P c)] (h : IsPosetRamsey N P) : IsWeakPosetRamsey N P :=
  IsPosetRamseyOn.to_isWeakPosetRamseyOn h

/-- The multicolor Boolean-lattice weak poset Ramsey number `weakPosetRamsey P`: the least `N : ℕ`
such that `Finset (Fin N)` is weak poset-Ramsey for `P`. -/
noncomputable def weakPosetRamsey {κ : Type*} (P : κ → Type*) [∀ c, Preorder (P c)] : ℕ :=
  sInf {N : ℕ | IsWeakPosetRamsey N P}

lemma weakPosetRamsey_def {κ : Type*} (P : κ → Type*) [∀ c, Preorder (P c)] :
    weakPosetRamsey P = sInf {N : ℕ | IsWeakPosetRamsey N P} := by rfl

/-- Color-bijection invariance of `Order.weakPosetRamsey`. -/
theorem weakPosetRamsey_comp_equiv {κ κ' : Type*} {P : κ → Type*} [∀ c, Preorder (P c)]
    (σ : κ' ≃ κ) : weakPosetRamsey (fun c' ↦ P (σ c')) = weakPosetRamsey P := by
  rw [weakPosetRamsey_def, weakPosetRamsey_def]; congr 1; ext N
  exact isWeakPosetRamseyOn_comp_equiv σ

/-- Fiberwise order-isomorphism invariance of `Order.weakPosetRamsey`. -/
theorem weakPosetRamsey_congr_poset {κ : Type*} {P₁ P₂ : κ → Type*}
    [∀ c, Preorder (P₁ c)] [∀ c, Preorder (P₂ c)] (e : ∀ c, P₁ c ≃o P₂ c) :
    weakPosetRamsey P₁ = weakPosetRamsey P₂ := by
  rw [weakPosetRamsey_def, weakPosetRamsey_def]; congr 1; ext N
  exact isWeakPosetRamseyOn_congr_poset e

/-- The `k`-color diagonal Boolean-lattice weak poset Ramsey number of `P`. -/
noncomputable def weakPosetRamseyDiag (k : ℕ) (P : Type*) [Preorder P] : ℕ :=
  weakPosetRamsey (fun _ : Fin k ↦ P)

lemma weakPosetRamseyDiag_def (k : ℕ) (P : Type*) [Preorder P] :
    weakPosetRamseyDiag k P = weakPosetRamsey (fun _ : Fin k ↦ P) := by rfl

/-- Order-isomorphism invariance of `Order.weakPosetRamseyDiag`. -/
theorem weakPosetRamseyDiag_congr (k : ℕ) {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]
    (e : P₁ ≃o P₂) : weakPosetRamseyDiag k P₁ = weakPosetRamseyDiag k P₂ :=
  weakPosetRamsey_congr_poset (fun _ : Fin k ↦ e)

/-- A host preorder `H` is binary weak poset-Ramsey for `(P, Q)` if every blue/red coloring
`χ : H → Bool` yields either a blue (`false`) weak copy of `P` or a red (`true`) weak copy of
`Q`. -/
def IsWeakPosetRamsey2On (H P Q : Type*) [Preorder H] [Preorder P] [Preorder Q] : Prop :=
  ∀ χ : H → Bool, HasMonoWeakPosetCopy P χ false ∨ HasMonoWeakPosetCopy Q χ true

lemma isWeakPosetRamsey2On_def (H P Q : Type*) [Preorder H] [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2On H P Q =
      (∀ χ : H → Bool, HasMonoWeakPosetCopy P χ false ∨ HasMonoWeakPosetCopy Q χ true) := by rfl

@[grind =] lemma isWeakPosetRamsey2On_iff {H P Q : Type*} [Preorder H] [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2On H P Q ↔
      ∀ χ : H → Bool, HasMonoWeakPosetCopy P χ false ∨ HasMonoWeakPosetCopy Q χ true := by rfl

/-- Induced `IsPosetRamsey2On` implies `IsWeakPosetRamsey2On`. -/
theorem IsPosetRamsey2On.to_isWeakPosetRamsey2On {H P Q : Type*}
    [Preorder H] [Preorder P] [Preorder Q] (h : IsPosetRamsey2On H P Q) :
    IsWeakPosetRamsey2On H P Q :=
  isWeakPosetRamsey2On_iff.mpr fun χ ↦ (isPosetRamsey2On_iff.mp h χ).imp
    HasMonoPosetCopy.to_hasMonoWeakPosetCopy HasMonoPosetCopy.to_hasMonoWeakPosetCopy

/-- Covariance of `IsWeakPosetRamsey2On` under order embeddings of the host preorder. -/
theorem IsWeakPosetRamsey2On.of_orderEmbedding {H₁ H₂ P Q : Type*}
    [Preorder H₁] [Preorder H₂] [Preorder P] [Preorder Q]
    (g : H₁ ↪o H₂) (h : IsWeakPosetRamsey2On H₁ P Q) : IsWeakPosetRamsey2On H₂ P Q := fun χ ↦
  (h (χ ∘ g)).imp (fun hc ↦ hc.of_orderEmbedding_right g) (fun hc ↦ hc.of_orderEmbedding_right g)

/-- Invariance of `IsWeakPosetRamsey2On` under order isomorphism of the host preorder. -/
theorem isWeakPosetRamsey2On_congr_host {H₁ H₂ P Q : Type*}
    [Preorder H₁] [Preorder H₂] [Preorder P] [Preorder Q] (e : H₁ ≃o H₂) :
    IsWeakPosetRamsey2On H₁ P Q ↔ IsWeakPosetRamsey2On H₂ P Q :=
  ⟨fun h ↦ h.of_orderEmbedding e.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding⟩

private lemma isWeakPosetRamsey2On_symm_aux {H P Q : Type*} [Preorder H] [Preorder P] [Preorder Q]
    (h : IsWeakPosetRamsey2On H P Q) : IsWeakPosetRamsey2On H Q P := fun χ ↦ by
  rcases h (fun x ↦ !χ x) with hc | hc
  · obtain ⟨ψ, hψinj, hψmono, hχ⟩ := hasMonoWeakPosetCopy_iff.mp hc
    exact Or.inr (hasMonoWeakPosetCopy_iff.mpr ⟨ψ, hψinj, hψmono, fun x ↦ by simpa using hχ x⟩)
  · obtain ⟨ψ, hψinj, hψmono, hχ⟩ := hasMonoWeakPosetCopy_iff.mp hc
    exact Or.inl (hasMonoWeakPosetCopy_iff.mpr ⟨ψ, hψinj, hψmono, fun x ↦ by simpa using hχ x⟩)

/-- Symmetry of `IsWeakPosetRamsey2On` in `(P, Q)` via swapping blue and red colors. -/
theorem isWeakPosetRamsey2On_symm {H P Q : Type*} [Preorder H] [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2On H P Q ↔ IsWeakPosetRamsey2On H Q P :=
  ⟨isWeakPosetRamsey2On_symm_aux, isWeakPosetRamsey2On_symm_aux⟩

/-- Invariance of `IsWeakPosetRamsey2On` under order isomorphisms of the target preorders. -/
theorem isWeakPosetRamsey2On_congr_poset {H P₁ P₂ Q₁ Q₂ : Type*}
    [Preorder H] [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) :
    IsWeakPosetRamsey2On H P₁ Q₁ ↔ IsWeakPosetRamsey2On H P₂ Q₂ :=
  ⟨fun h χ ↦ (h χ).imp (HasMonoWeakPosetCopy.congr_left eP).mp
      (HasMonoWeakPosetCopy.congr_left eQ).mp,
   fun h χ ↦ (h χ).imp (HasMonoWeakPosetCopy.congr_left eP).mpr
      (HasMonoWeakPosetCopy.congr_left eQ).mpr⟩

/-- The `N`-dimensional Boolean lattice `Finset (Fin N)` is binary weak poset-Ramsey for
`(P, Q)`. -/
def IsWeakPosetRamsey2 (N : ℕ) (P Q : Type*) [Preorder P] [Preorder Q] : Prop :=
  IsWeakPosetRamsey2On (Finset (Fin N)) P Q

lemma isWeakPosetRamsey2_def (N : ℕ) (P Q : Type*) [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2 N P Q = IsWeakPosetRamsey2On (Finset (Fin N)) P Q := by rfl

@[grind =] lemma isWeakPosetRamsey2_iff {N : ℕ} {P Q : Type*} [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2 N P Q ↔ ∀ χ : Finset (Fin N) → Bool,
      HasMonoWeakPosetCopy P χ false ∨ HasMonoWeakPosetCopy Q χ true := by rfl

/-- Any finite Boolean lattice `Finset α` of dimension `Fintype.card α = N` has the same binary
weak poset Ramsey property as `Finset (Fin N)`. -/
theorem isWeakPosetRamsey2_iff_finset_card {α : Type*} [Fintype α] {N : ℕ}
    (h : Fintype.card α = N) {P Q : Type*} [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2On (Finset α) P Q ↔ IsWeakPosetRamsey2 N P Q :=
  isWeakPosetRamsey2On_congr_host (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq h))

/-- Upward monotonicity of `IsWeakPosetRamsey2` in the Boolean lattice dimension `N`. -/
theorem IsWeakPosetRamsey2.mono {M N : ℕ} {P Q : Type*} [Preorder P] [Preorder Q]
    (hMN : M ≤ N) (h : IsWeakPosetRamsey2 M P Q) : IsWeakPosetRamsey2 N P Q :=
  IsWeakPosetRamsey2On.of_orderEmbedding (finsetFinCastLE hMN) h

/-- Induced `IsPosetRamsey2` implies `IsWeakPosetRamsey2`. -/
theorem IsPosetRamsey2.to_isWeakPosetRamsey2 {N : ℕ} {P Q : Type*} [Preorder P] [Preorder Q]
    (h : IsPosetRamsey2 N P Q) : IsWeakPosetRamsey2 N P Q := by
  rw [isWeakPosetRamsey2_def]; rw [isPosetRamsey2_def] at h; exact h.to_isWeakPosetRamsey2On

/-- Symmetry of `IsWeakPosetRamsey2` in `(P, Q)`. -/
theorem isWeakPosetRamsey2_symm {N : ℕ} {P Q : Type*} [Preorder P] [Preorder Q] :
    IsWeakPosetRamsey2 N P Q ↔ IsWeakPosetRamsey2 N Q P := isWeakPosetRamsey2On_symm

/-- Diagonal `IsWeakPosetRamsey2 N P P` coincides with `Fin 2`-colored `IsWeakPosetRamsey`. -/
theorem isWeakPosetRamsey2_self_iff {N : ℕ} (P : Type*) [Preorder P] :
    IsWeakPosetRamsey2 N P P ↔ IsWeakPosetRamsey N (fun _ : Fin 2 ↦ P) := by
  rw [isWeakPosetRamsey2_iff, isWeakPosetRamsey_def,
    ← isWeakPosetRamseyOn_comp_equiv finTwoEquivBool.symm, isWeakPosetRamseyOn_iff]
  exact forall_congr' fun _ ↦ Bool.exists_bool.symm

/-- The binary off-diagonal weak poset Ramsey number $\mathrm{R}^{\mathrm{w}}(P, Q)$. -/
noncomputable def weakPosetRamsey2 (P Q : Type*) [Preorder P] [Preorder Q] : ℕ :=
  sInf {N : ℕ | IsWeakPosetRamsey2 N P Q}

lemma weakPosetRamsey2_def (P Q : Type*) [Preorder P] [Preorder Q] :
    weakPosetRamsey2 P Q = sInf {N : ℕ | IsWeakPosetRamsey2 N P Q} := by rfl

/-- Symmetry $\mathrm{R}^{\mathrm{w}}(P, Q) = \mathrm{R}^{\mathrm{w}}(Q, P)$. -/
theorem weakPosetRamsey2_symm (P Q : Type*) [Preorder P] [Preorder Q] :
    weakPosetRamsey2 P Q = weakPosetRamsey2 Q P := by
  rw [weakPosetRamsey2_def, weakPosetRamsey2_def]; congr 1; ext N; exact isWeakPosetRamsey2_symm

/-- Order-isomorphism invariance of `Order.weakPosetRamsey2`. -/
theorem weakPosetRamsey2_congr {P₁ P₂ Q₁ Q₂ : Type*}
    [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) : weakPosetRamsey2 P₁ Q₁ = weakPosetRamsey2 P₂ Q₂ := by
  rw [weakPosetRamsey2_def, weakPosetRamsey2_def]; congr 1; ext N
  exact isWeakPosetRamsey2On_congr_poset eP eQ

/-- Diagonal binary `weakPosetRamsey2 P P` equals `weakPosetRamseyDiag 2 P`. -/
@[simp] theorem weakPosetRamsey2_self (P : Type*) [Preorder P] :
    weakPosetRamsey2 P P = weakPosetRamseyDiag 2 P := by
  rw [weakPosetRamsey2_def, weakPosetRamseyDiag_def, weakPosetRamsey_def]
  congr 1; ext N; exact isWeakPosetRamsey2_self_iff P

section WeakThresholds

variable {κ : Type*} [Finite κ] (P : κ → Type*) [∀ c, PartialOrder (P c)] [∀ c, Finite (P c)]

/-- Finiteness of multicolor weak poset Ramsey numbers for finite partial orders. -/
theorem exists_isWeakPosetRamsey : ∃ N : ℕ, IsWeakPosetRamsey N P :=
  let ⟨N, hN⟩ := exists_isPosetRamsey P; ⟨N, hN.to_isWeakPosetRamsey⟩

/-- Attainment: `Finset (Fin (weakPosetRamsey P))` is weak poset-Ramsey for `P`. -/
theorem isWeakPosetRamsey_weakPosetRamsey : IsWeakPosetRamsey (weakPosetRamsey P) P :=
  Nat.sInf_mem (s := {N : ℕ | IsWeakPosetRamsey N P}) (exists_isWeakPosetRamsey P)

/-- Upper-bound threshold characterization of `Order.weakPosetRamsey`. -/
theorem weakPosetRamsey_le_iff {N : ℕ} : weakPosetRamsey P ≤ N ↔ IsWeakPosetRamsey N P :=
  ⟨fun h ↦ (isWeakPosetRamsey_weakPosetRamsey P).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.weakPosetRamsey`. -/
theorem le_weakPosetRamsey_iff {N : ℕ} :
    N ≤ weakPosetRamsey P ↔ ∀ M < N, ¬ IsWeakPosetRamsey M P :=
  ⟨fun h _ hM hRam ↦
      (Nat.not_lt_of_ge h) (lt_of_le_of_lt ((weakPosetRamsey_le_iff P).mpr hRam) hM),
   fun h ↦ by_contra fun hlt ↦
      h (weakPosetRamsey P) (Nat.lt_of_not_ge hlt) (isWeakPosetRamsey_weakPosetRamsey P)⟩

/-- Any dimension `N` failing `IsWeakPosetRamsey N P` lies strictly below `weakPosetRamsey P`. -/
theorem lt_weakPosetRamsey_of_not_isWeakPosetRamsey {N : ℕ} (h : ¬ IsWeakPosetRamsey N P) :
    N < weakPosetRamsey P :=
  lt_of_not_ge fun hle ↦ h ((weakPosetRamsey_le_iff P).mp hle)

/-- The multicolor weak poset Ramsey number never exceeds the induced poset Ramsey number. -/
theorem weakPosetRamsey_le_posetRamsey : weakPosetRamsey P ≤ posetRamsey P :=
  Nat.sInf_le (isPosetRamsey_posetRamsey P).to_isWeakPosetRamsey

end WeakThresholds

/-- Upper-bound threshold characterization of `Order.weakPosetRamseyDiag`. -/
theorem weakPosetRamseyDiag_le_iff {k N : ℕ} {P : Type*} [PartialOrder P] [Finite P] :
    weakPosetRamseyDiag k P ≤ N ↔ IsWeakPosetRamsey N (fun _ : Fin k ↦ P) :=
  weakPosetRamsey_le_iff (fun _ : Fin k ↦ P)

/-- Positivity `1 ≤ weakPosetRamseyDiag k P` for `1 ≤ k` and nontrivial finite partial orders
`P`. -/
theorem one_le_weakPosetRamseyDiag {k : ℕ} (hk : 1 ≤ k) (P : Type*)
    [PartialOrder P] [Finite P] [Nontrivial P] : 1 ≤ weakPosetRamseyDiag k P := by
  refine lt_weakPosetRamsey_of_not_isWeakPosetRamsey (fun _ : Fin k ↦ P) fun h0 ↦ ?_
  obtain ⟨c, hc⟩ := h0 (fun _ ↦ (⟨0, hk⟩ : Fin k))
  obtain ⟨ψ, hψinj, _, _⟩ := hasMonoWeakPosetCopy_iff.mp hc
  obtain ⟨x₁, x₂, hne⟩ := ‹Nontrivial P›
  exact hne (hψinj (Subsingleton.elim (ψ x₁) (ψ x₂)))

/-- Comparison bound $\mathrm{R}^{\mathrm{w}}_k(P) \le R_k(P)$ for diagonal poset Ramsey
numbers. -/
theorem weakPosetRamseyDiag_le_posetRamseyDiag (k : ℕ) (P : Type*) [PartialOrder P] [Finite P] :
    weakPosetRamseyDiag k P ≤ posetRamseyDiag k P :=
  weakPosetRamsey_le_posetRamsey (fun _ : Fin k ↦ P)

/-- Finiteness of binary off-diagonal weak poset Ramsey numbers across arbitrary universes. -/
theorem exists_isWeakPosetRamsey2 (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] : ∃ N : ℕ, IsWeakPosetRamsey2 N P Q :=
  let ⟨N, hN⟩ := exists_isPosetRamsey2 P Q; ⟨N, hN.to_isWeakPosetRamsey2⟩

/-- Attainment: `Finset (Fin (weakPosetRamsey2 P Q))` is binary weak poset-Ramsey for `(P, Q)`. -/
theorem isWeakPosetRamsey2_weakPosetRamsey2 (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] : IsWeakPosetRamsey2 (weakPosetRamsey2 P Q) P Q :=
  Nat.sInf_mem (s := {N : ℕ | IsWeakPosetRamsey2 N P Q}) (exists_isWeakPosetRamsey2 P Q)

/-- Upper-bound threshold characterization of `Order.weakPosetRamsey2`. -/
theorem weakPosetRamsey2_le_iff {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} : weakPosetRamsey2 P Q ≤ N ↔ IsWeakPosetRamsey2 N P Q :=
  ⟨fun h ↦ (isWeakPosetRamsey2_weakPosetRamsey2 P Q).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.weakPosetRamsey2`. -/
theorem le_weakPosetRamsey2_iff {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} :
    N ≤ weakPosetRamsey2 P Q ↔ ∀ M < N, ¬ IsWeakPosetRamsey2 M P Q :=
  ⟨fun h _ hM hRam ↦ (Nat.not_lt_of_ge h) (lt_of_le_of_lt (weakPosetRamsey2_le_iff.mpr hRam) hM),
   fun h ↦ by_contra fun hlt ↦
     h (weakPosetRamsey2 P Q) (Nat.lt_of_not_ge hlt) (isWeakPosetRamsey2_weakPosetRamsey2 P Q)⟩

/-- Any dimension `N` failing `IsWeakPosetRamsey2 N P Q` lies strictly below
`weakPosetRamsey2 P Q`. -/
theorem lt_weakPosetRamsey2_of_not_isWeakPosetRamsey2 {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} (h : ¬ IsWeakPosetRamsey2 N P Q) :
    N < weakPosetRamsey2 P Q :=
  lt_of_not_ge fun hle ↦ h (weakPosetRamsey2_le_iff.mp hle)

/-- Comparison bound $\mathrm{R}^{\mathrm{w}}(P, Q) \le R(P, Q)$ for all finite partial orders
`P` and `Q`. -/
theorem weakPosetRamsey2_le_posetRamsey2 (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] : weakPosetRamsey2 P Q ≤ posetRamsey2 P Q :=
  Nat.sInf_le (isPosetRamsey2_posetRamsey2 P Q).to_isWeakPosetRamsey2

end WeakPosetRamsey

/-! ### 2. Open Conjectures on Boolean-Lattice Poset Ramsey Numbers -/

section OpenConjectures

/-- Lu–Thompson off-diagonal cube Ramsey conjecture (L. Lu and C. Thompson, *Poset Ramsey Numbers
for Boolean Lattices*, Order 39(2), 171–185, 2022): for every `ε > 0`, there exists `m₀ : ℕ` such
that `R(Q_m, Q_n) ≤ ε n²` for all `n ≥ m ≥ m₀`. -/
def LuThompsonCubeRamseyConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n →
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ ε * (n : ℝ) ^ 2

lemma luThompsonCubeRamseyConjecture_def :
    LuThompsonCubeRamseyConjecture = (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n →
      (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ ε * (n : ℝ) ^ 2) := by rfl

@[simp] lemma luThompsonCubeRamseyConjecture_iff :
    LuThompsonCubeRamseyConjecture ↔ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n →
      (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by rfl

/-- Strong off-diagonal cube Ramsey conjecture (M. Axenovich and C. Winter, *Diagonal poset Ramsey
numbers*, Discrete Mathematics, 2026): for every `ε > 0`, there exists `m₀ : ℕ` such that
`R(Q_m, Q_n) ≤ n m^ε` for all `n ≥ m ≥ m₀`. -/
def StrongOffDiagCubeRamseyConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n →
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ ε

lemma strongOffDiagCubeRamseyConjecture_def :
    StrongOffDiagCubeRamseyConjecture = (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n →
      (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ ε) := by rfl

@[simp] lemma strongOffDiagCubeRamseyConjecture_iff :
    StrongOffDiagCubeRamseyConjecture ↔ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n →
      (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ ε := by rfl

/-- `StrongOffDiagCubeRamseyConjecture` implies `LuThompsonCubeRamseyConjecture` by specializing at
exponent `1 / 2`. -/
theorem luThompsonCubeRamseyConjecture_of_strongOffDiagCubeRamseyConjecture
    (h : StrongOffDiagCubeRamseyConjecture) : LuThompsonCubeRamseyConjecture := by
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := h (1 / 2 : ℝ) (by norm_num)
  refine ⟨max m₀ (max 1 ⌈(1 : ℝ) / ε ^ 2⌉₊), fun m n hm hmn ↦ ?_⟩
  have hm₀' : m₀ ≤ m := (le_max_left _ _).trans hm
  have h1m : 1 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hceil : ⌈(1 : ℝ) / ε ^ 2⌉₊ ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm)).trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h1m.trans hmn)
  have hinv_le : (1 : ℝ) / ε ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  have h_one_le : (1 : ℝ) ≤ (n : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hinv_le
  have hsqrt_n : Real.sqrt (n : ℝ) ≤ ε * (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hε.le hn_pos.le, by nlinarith⟩
  have hsqrt_mn : (m : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)
  calc (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ)
      ≤ (n : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := hm₀ m n hm₀' hmn
    _ ≤ (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_mn hn_pos.le
    _ ≤ (n : ℝ) * (ε * (n : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_n hn_pos.le
    _ = ε * (n : ℝ) ^ 2 := by ring

/-- Fixed-$m$ off-diagonal cube Ramsey conjecture (M. Axenovich and C. Winter, *Poset Ramsey
numbers: large Boolean lattice versus a fixed poset*, Combinatorics, Probability and Computing,
2023): for every fixed `m ≥ 1`, $R(Q_m, Q_n) = n + o(n)$ as $n \to \infty$. -/
def FixedCubeRamseyConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ ↦ (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) - (n : ℝ))
    (fun n : ℕ ↦ (n : ℝ))

lemma fixedCubeRamseyConjecture_def :
    FixedCubeRamseyConjecture = (∀ m : ℕ, 1 ≤ m → Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) - (n : ℝ))
      (fun n : ℕ ↦ (n : ℝ))) := by rfl

@[simp] lemma fixedCubeRamseyConjecture_iff :
    FixedCubeRamseyConjecture ↔ ∀ m : ℕ, 1 ≤ m → Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) - (n : ℝ))
      (fun n : ℕ ↦ (n : ℝ)) := by rfl

/-- Weak-versus-induced diagonal cube Ramsey gap conjecture (M. Axenovich and C. Winter, *Diagonal
poset Ramsey numbers*, Discrete Mathematics, 2026):
$R(Q_n, Q_n) - \Theta(n) \le \mathrm{R}^{\mathrm{w}}(Q_n, Q_n) \le R(Q_n, Q_n)$ for $n \ge 1$. -/
def WeakInducedCubeRamseyGapConjecture : Prop :=
  ∃ f : ℕ → ℝ, Asymptotics.IsTheta Filter.atTop f (fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) - f n ≤
          (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ∧
        (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ≤
          (posetRamseyDiag 2 (Finset (Fin n)) : ℝ)

lemma weakInducedCubeRamseyGapConjecture_def :
    WeakInducedCubeRamseyGapConjecture =
      (∃ f : ℕ → ℝ, Asymptotics.IsTheta Filter.atTop f (fun n : ℕ ↦ (n : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n →
          (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) - f n ≤
              (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ∧
            (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ≤
              (posetRamseyDiag 2 (Finset (Fin n)) : ℝ)) := by rfl

@[simp] lemma weakInducedCubeRamseyGapConjecture_iff :
    WeakInducedCubeRamseyGapConjecture ↔
      ∃ f : ℕ → ℝ, Asymptotics.IsTheta Filter.atTop f (fun n : ℕ ↦ (n : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n →
          (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) - f n ≤
              (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ∧
            (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) ≤
              (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) := by rfl

/-- Equivalence of `WeakInducedCubeRamseyGapConjecture` with the $O(n)$ gap bound
$R(Q_n, Q_n) - \mathrm{R}^{\mathrm{w}}(Q_n, Q_n) = O(n)$ as $n \to \infty$. -/
theorem weakInducedCubeRamseyGapConjecture_iff_isBigO :
    WeakInducedCubeRamseyGapConjecture ↔
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) -
          (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ))
        (fun n : ℕ ↦ (n : ℝ)) := by
  set g : ℕ → ℝ := fun n ↦
    (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) - (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ)
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ sub_nonneg.mpr
    (Nat.cast_le.mpr (weakPosetRamseyDiag_le_posetRamseyDiag 2 (Finset (Fin n))))
  constructor
  · rintro ⟨f, hf, hbound⟩
    have hgf : Asymptotics.IsBigO Filter.atTop g f := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hle : g n ≤ f n := by linarith [(hbound n hn).1]
      simp [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg n),
        abs_of_nonneg ((hg_nonneg n).trans hle), hle]
    exact hgf.trans hf.isBigO
  · intro hg
    refine ⟨fun n ↦ g n + (n : ℝ), ⟨hg.add (Asymptotics.isBigO_refl _ _), ?_⟩, fun n _ ↦ ?_⟩
    · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp only [Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (add_nonneg (hg_nonneg n) hn),
        one_mul]
      linarith [hg_nonneg n]
    · refine ⟨?_, Nat.cast_le.mpr (weakPosetRamseyDiag_le_posetRamseyDiag 2 (Finset (Fin n)))⟩
      linarith [Nat.cast_nonneg (α := ℝ) n, show g n = (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) -
        (weakPosetRamseyDiag 2 (Finset (Fin n)) : ℝ) from rfl]

end OpenConjectures

/-! ### 3. Exact Weak Evaluation for `CoFanPoset 1` -/

section Witnesses

/-- Exact evaluation $\mathrm{R}^{\mathrm{w}}(V_1, V_1) = 2$ for the $2$-element co-fan poset
`CoFanPoset 1`. -/
theorem weakPosetRamsey2_coFanPoset_one :
    weakPosetRamsey2 (CoFanPoset 1) (CoFanPoset 1) = 2 := by
  refine le_antisymm ((weakPosetRamsey2_le_posetRamsey2 _ _).trans posetRamsey2_coFanPoset_one.le)
    (le_weakPosetRamsey2_iff.mpr fun M hM hRam ↦ ?_)
  have hRam1 : IsWeakPosetRamsey2 1 (CoFanPoset 1) (CoFanPoset 1) :=
    hRam.mono (Nat.lt_succ_iff.mp hM)
  let χ : Finset (Fin 1) → Bool := fun A ↦ decide (A = ∅)
  have huniv : ∀ A : Finset (Fin 1), A = ∅ ∨ A = {0} := fun A ↦ by
    by_cases h0 : (0 : Fin 1) ∈ A
    · exact Or.inr (by ext i; fin_cases i; simpa using h0)
    · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by fin_cases i; exact h0 hi)
  rcases isWeakPosetRamsey2_iff.mp hRam1 χ with hc | hc
  · obtain ⟨ψ, hψinj, _, hcol⟩ := hasMonoWeakPosetCopy_iff.mp hc
    have hb : ψ .bot ≠ ∅ := by simpa [χ] using hcol .bot
    have hl : ψ (.leaf 0) ≠ ∅ := by simpa [χ] using hcol (.leaf 0)
    have hb' : ψ .bot = {0} := (huniv _).resolve_left hb
    have hl' : ψ (.leaf 0) = {0} := (huniv _).resolve_left hl
    exact (CoFanPoset.bot_lt_leaf (0 : Fin 1)).ne (hψinj (hb'.trans hl'.symm))
  · obtain ⟨ψ, hψinj, _, hcol⟩ := hasMonoWeakPosetCopy_iff.mp hc
    have hb : ψ .bot = ∅ := by simpa [χ] using hcol .bot
    have hl : ψ (.leaf 0) = ∅ := by simpa [χ] using hcol (.leaf 0)
    exact (CoFanPoset.bot_lt_leaf (0 : Fin 1)).ne (hψinj (hb.trans hl.symm))

end Witnesses

end Order
