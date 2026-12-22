module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Degree
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting

/-!
# Filtered Modules, Associated Graded Modules, and Functorial Filtrations

For an increasing `ℕ`-indexed `R`-algebra filtration `F : ℕ → Submodule R A`
(`[IsRingFiltration F (prev F)]`), this module establishes the foundational API for filtered
`A`-modules `(M, Γ)`:

- Graded module pieces `GradedModulePiece Γ n`, associated graded modules
  `AssociatedGradedModule Γ`, principal symbols `modulePrincipalSymbol Γ n`, homogeneous module
  symbols `moduleSymbol Γ n`, exhaustivity (`IsExhaustiveModule`), shifted filtrations
  (`shiftModuleFiltration`), and bounded domination/equivalence (`IsModuleFiltrationDominated`,
  `AreBoundedlyEquivalent`).
- The canonical `Module (AssociatedGraded F) (AssociatedGradedModule Γ)` action
  (`gradedModuleSMul`, `gradedModuleAction`, `instModuleAssociatedGradedModule`) with
  `symbol_smul_moduleSymbol` and `smul_moduleSymbol_apply_add`.
- Good module filtrations (`IsGoodModuleFiltration`), filtered `A`-linear maps
  (`IsFilteredLinearMap`) with induced graded homomorphisms (`mapGradedModulePiece`,
  `mapAssociatedGradedModule`), and induced pullback/pushforward/subspace/quotient filtrations
  (`pullbackModuleFiltration`, `pushforwardModuleFiltration`, `subspaceFiltration`,
  `quotientFiltration`).

## Main declarations

- `Algebra.Filtration.modulePrev`, `Algebra.Filtration.GradedModulePiece`,
  `Algebra.Filtration.AssociatedGradedModule`, `Algebra.Filtration.modulePrincipalSymbol`,
  `Algebra.Filtration.moduleSymbol`, `Algebra.Filtration.moduleSymbol_congr_deg`,
  `Algebra.Filtration.IsExhaustiveModule`, `Algebra.Filtration.isModuleFiltration`,
  `Algebra.Filtration.gradedModuleSMul`, `Algebra.Filtration.symbol_smul_moduleSymbol`,
  `Algebra.Filtration.smul_moduleSymbol_apply_add`.
- `Algebra.Filtration.shiftModuleFiltration`, `Algebra.Filtration.IsModuleFiltrationDominated`,
  `Algebra.Filtration.AreBoundedlyEquivalent`, `Algebra.Filtration.IsGoodModuleFiltration`,
  `Algebra.Filtration.IsFilteredLinearMap`, `Algebra.Filtration.mapAssociatedGradedModule`,
  `Algebra.Filtration.pullbackModuleFiltration`, `Algebra.Filtration.pushforwardModuleFiltration`,
  `Algebra.Filtration.subspaceFiltration`, `Algebra.Filtration.quotientFiltration`.
-/

public section

open scoped DirectSum

namespace Algebra.Filtration

/-! ### Module filtrations, graded module pieces, and associated graded modules -/
section ModulePieces
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Preceding module filtration step `Γ_{n-1}` of `Γ : ℕ → Submodule R M`, with
`modulePrev Γ 0 = ⊥` and `modulePrev Γ (n + 1) = Γ n`. -/
def modulePrev (Γ : ℕ → Submodule R M) : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => Γ n

/-- Definitional unfolding of `modulePrev Γ n` by case split on `n`. -/
theorem modulePrev_def (Γ : ℕ → Submodule R M) (n : ℕ) :
    modulePrev Γ n = match n with | 0 => ⊥ | k + 1 => Γ k := by rfl

/-- The preceding filtration step at degree `0` is `⊥`. -/
@[simp, grind =]
theorem modulePrev_zero (Γ : ℕ → Submodule R M) : modulePrev Γ 0 = ⊥ := by rfl

/-- The preceding filtration step at degree `n + 1` is `Γ n`. -/
@[simp, grind =]
theorem modulePrev_succ (Γ : ℕ → Submodule R M) (n : ℕ) : modulePrev Γ (n + 1) = Γ n := by rfl

/-- Degree-`n` graded piece `Γ_n M / Γ_{n-1} M` of `Γ : ℕ → Submodule R M`. -/
abbrev GradedModulePiece (Γ : ℕ → Submodule R M) (n : ℕ) : Type _ :=
  Γ n ⧸ (modulePrev Γ n).comap (Γ n).subtype

/-- Associated graded `R`-module `⨁ n : ℕ, GradedModulePiece Γ n` of `Γ : ℕ → Submodule R M`. -/
abbrev AssociatedGradedModule (Γ : ℕ → Submodule R M) : Type _ :=
  ⨁ n : ℕ, GradedModulePiece Γ n

/-- Degree-`n` module principal symbol projection `Γ n →ₗ[R] GradedModulePiece Γ n`. -/
@[expose]
def modulePrincipalSymbol (Γ : ℕ → Submodule R M) (n : ℕ) : Γ n →ₗ[R] GradedModulePiece Γ n :=
  Submodule.mkQ ((modulePrev Γ n).comap (Γ n).subtype)

/-- Definitional unfolding of `modulePrincipalSymbol Γ n` as the quotient map `Submodule.mkQ`. -/
theorem modulePrincipalSymbol_def (Γ : ℕ → Submodule R M) (n : ℕ) :
    modulePrincipalSymbol Γ n = Submodule.mkQ ((modulePrev Γ n).comap (Γ n).subtype) := by rfl

/-- `modulePrincipalSymbol Γ n` is surjective onto `GradedModulePiece Γ n`. -/
theorem modulePrincipalSymbol_surjective (Γ : ℕ → Submodule R M) (n : ℕ) :
    Function.Surjective (modulePrincipalSymbol Γ n) :=
  Submodule.Quotient.mk_surjective _

/-- The degree-`n` module principal symbol of `x : Γ n` vanishes iff `(x : M) ∈ modulePrev Γ n`. -/
@[simp, grind =]
theorem modulePrincipalSymbol_eq_zero_iff (Γ : ℕ → Submodule R M) {n : ℕ} (x : Γ n) :
    modulePrincipalSymbol Γ n x = 0 ↔ (x : M) ∈ modulePrev Γ n := by
  rw [modulePrincipalSymbol_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply]

/-- Homogeneous degree-`n` module symbol map `Γ n →ₗ[R] AssociatedGradedModule Γ`. -/
@[expose]
noncomputable def moduleSymbol (Γ : ℕ → Submodule R M) (n : ℕ) :
    Γ n →ₗ[R] AssociatedGradedModule Γ :=
  DirectSum.lof R ℕ (GradedModulePiece Γ) n ∘ₗ modulePrincipalSymbol Γ n

/-- Definitional unfolding of `moduleSymbol Γ n` as `DirectSum.lof` composed with
`modulePrincipalSymbol Γ n`. -/
theorem moduleSymbol_def (Γ : ℕ → Submodule R M) (n : ℕ) :
    moduleSymbol Γ n =
      DirectSum.lof R ℕ (GradedModulePiece Γ) n ∘ₗ modulePrincipalSymbol Γ n := by rfl

/-- Embedding `modulePrincipalSymbol Γ n x` into `AssociatedGradedModule Γ` via `DirectSum.lof`
yields `moduleSymbol Γ n x`. -/
@[simp]
theorem lof_modulePrincipalSymbol (Γ : ℕ → Submodule R M) (n : ℕ) (x : Γ n) :
    DirectSum.lof R ℕ (GradedModulePiece Γ) n (modulePrincipalSymbol Γ n x) =
      moduleSymbol Γ n x := by rfl

/-- The homogeneous degree-`n` module symbol of `x : Γ n` vanishes iff
`(x : M) ∈ modulePrev Γ n`. -/
@[simp, grind =]
theorem moduleSymbol_eq_zero_iff (Γ : ℕ → Submodule R M) {n : ℕ} (x : Γ n) :
    moduleSymbol Γ n x = 0 ↔ (x : M) ∈ modulePrev Γ n := by
  refine ⟨fun h ↦ (modulePrincipalSymbol_eq_zero_iff Γ x).mp ?_, fun hx ↦ ?_⟩
  · have hn := congrArg (fun z : AssociatedGradedModule Γ ↦ z n) h
    rwa [moduleSymbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.zero_apply] at hn
  · rw [moduleSymbol_def, LinearMap.comp_apply,
      (modulePrincipalSymbol_eq_zero_iff Γ x).mpr hx, map_zero]

/-- Equality of homogeneous module symbols across equal degrees and equal underlying elements. -/
theorem moduleSymbol_congr_deg {Γ : ℕ → Submodule R M} {m n : ℕ} (h : m = n) {x y : M}
    (hx : x ∈ Γ m) (hy : y ∈ Γ n) (hxy : x = y) :
    moduleSymbol Γ m ⟨x, hx⟩ = moduleSymbol Γ n ⟨y, hy⟩ := by subst h; subst hxy; rfl

/-- An `ℕ`-indexed family `Γ : ℕ → Submodule R M` is exhaustive if `(⨆ k : ℕ, Γ k) = ⊤`. -/
class IsExhaustiveModule (Γ : ℕ → Submodule R M) : Prop where
  /-- The module filtration steps span `M`. -/
  iSup_eq_top : (⨆ k : ℕ, Γ k) = ⊤

/-- Characterization of `IsExhaustiveModule Γ` as `(⨆ k : ℕ, Γ k) = ⊤`. -/
theorem isExhaustiveModule_def (Γ : ℕ → Submodule R M) :
    IsExhaustiveModule Γ ↔ (⨆ k : ℕ, Γ k) = ⊤ := ⟨fun h ↦ h.iSup_eq_top, fun h ↦ ⟨h⟩⟩

/-- For an exhaustive module filtration `Γ`, the supremum `⨆ k : ℕ, Γ k` equals `⊤`. -/
@[simp, grind =]
theorem iSup_eq_top_of_isExhaustiveModule (Γ : ℕ → Submodule R M) [IsExhaustiveModule Γ] :
    (⨆ k : ℕ, Γ k) = ⊤ := IsExhaustiveModule.iSup_eq_top

/-- Directedness of a monotone `ℕ`-indexed family `Γ : ℕ → Submodule R M` identifies membership in
`⨆ k, Γ k` with membership in a single step `Γ k`. -/
theorem mem_iSup_module_iff_exists_mem {Γ : ℕ → Submodule R M} (hΓ : Monotone Γ) (m : M) :
    m ∈ (⨆ k : ℕ, Γ k) ↔ ∃ k : ℕ, m ∈ Γ k :=
  Submodule.mem_iSup_of_directed Γ hΓ.directed_le

/-- A monotone family `Γ : ℕ → Submodule R M` is exhaustive iff every element of `M` belongs to
some filtration step `Γ k`. -/
theorem isExhaustiveModule_iff_forall_exists_mem {Γ : ℕ → Submodule R M} (hΓ : Monotone Γ) :
    IsExhaustiveModule Γ ↔ ∀ m : M, ∃ k : ℕ, m ∈ Γ k := by
  rw [isExhaustiveModule_def]
  exact ⟨fun h m ↦ (mem_iSup_module_iff_exists_mem hΓ m).mp (h ▸ Submodule.mem_top),
    fun h ↦ top_unique fun m _ ↦ (mem_iSup_module_iff_exists_mem hΓ m).mpr (h m)⟩

/-- Monotonicity of `Γ` from `[IsFiltration Γ (modulePrev Γ)]`. -/
theorem moduleMono (Γ : ℕ → Submodule R M) [IsFiltration Γ (modulePrev Γ)] : Monotone Γ :=
  IsFiltration.mono (F_lt := modulePrev Γ)

/-- Every element of `M` belongs to some step `Γ k` of an exhaustive filtration. -/
theorem exists_mem_module (Γ : ℕ → Submodule R M) [IsFiltration Γ (modulePrev Γ)]
    [IsExhaustiveModule Γ] (m : M) : ∃ k : ℕ, m ∈ Γ k :=
  (isExhaustiveModule_iff_forall_exists_mem (moduleMono Γ)).mp inferInstance m

/-- Shifted module filtration `(shiftModuleFiltration Γ d) k = Γ (k + d)`. -/
def shiftModuleFiltration (Γ : ℕ → Submodule R M) (d : ℕ) : ℕ → Submodule R M := fun k ↦ Γ (k + d)

/-- Degree-`k` step of `shiftModuleFiltration Γ d` equals `Γ (k + d)`. -/
@[simp, grind =]
theorem shiftModuleFiltration_apply (Γ : ℕ → Submodule R M) (d k : ℕ) :
    shiftModuleFiltration Γ d k = Γ (k + d) := by rfl

/-- Shifting a module filtration by `0` leaves it unchanged. -/
@[simp]
theorem shiftModuleFiltration_zero (Γ : ℕ → Submodule R M) : shiftModuleFiltration Γ 0 = Γ := by
  funext k; simp

/-- Iterated shifting of a module filtration adds the shift offsets. -/
theorem shiftModuleFiltration_shiftModuleFiltration (Γ : ℕ → Submodule R M) (d₁ d₂ : ℕ) :
    shiftModuleFiltration (shiftModuleFiltration Γ d₁) d₂ = shiftModuleFiltration Γ (d₂ + d₁) := by
  funext k; simp [Nat.add_assoc]

/-- `Γ` is dominated by a bounded shift of `Γ'` if `∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d)`. -/
def IsModuleFiltrationDominated (Γ Γ' : ℕ → Submodule R M) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d)

/-- Definitional unfolding of `IsModuleFiltrationDominated Γ Γ'`. -/
theorem isModuleFiltrationDominated_def (Γ Γ' : ℕ → Submodule R M) :
    IsModuleFiltrationDominated Γ Γ' = (∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d)) := by rfl

/-- Equivalence unfolding `IsModuleFiltrationDominated Γ Γ'` into an explicit shift bound. -/
@[grind =]
theorem isModuleFiltrationDominated_iff (Γ Γ' : ℕ → Submodule R M) :
    IsModuleFiltrationDominated Γ Γ' ↔ ∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d) := Iff.rfl

/-- Reflexivity of `IsModuleFiltrationDominated`. -/
theorem IsModuleFiltrationDominated.refl (Γ : ℕ → Submodule R M) :
    IsModuleFiltrationDominated Γ Γ := ⟨0, fun n ↦ by simp⟩

/-- Transitivity of `IsModuleFiltrationDominated`. -/
theorem IsModuleFiltrationDominated.trans {Γ₁ Γ₂ Γ₃ : ℕ → Submodule R M}
    (h₁₂ : IsModuleFiltrationDominated Γ₁ Γ₂) (h₂₃ : IsModuleFiltrationDominated Γ₂ Γ₃) :
    IsModuleFiltrationDominated Γ₁ Γ₃ :=
  let ⟨d₁, hd₁⟩ := h₁₂; let ⟨d₂, hd₂⟩ := h₂₃
  ⟨d₁ + d₂, fun n ↦ (hd₁ n).trans (Nat.add_assoc n d₁ d₂ ▸ hd₂ (n + d₁))⟩

/-- Two `R`-submodule families `Γ` and `Γ'` on `M` are boundedly equivalent if there exists
`d : ℕ` such that `Γ n ≤ Γ' (n + d)` and `Γ' n ≤ Γ (n + d)` for every `n : ℕ`. -/
def AreBoundedlyEquivalent (Γ Γ' : ℕ → Submodule R M) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d) ∧ Γ' n ≤ Γ (n + d)

/-- Definitional unfolding of `AreBoundedlyEquivalent Γ Γ'`. -/
theorem areBoundedlyEquivalent_def (Γ Γ' : ℕ → Submodule R M) :
    AreBoundedlyEquivalent Γ Γ' = (∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d) ∧ Γ' n ≤ Γ (n + d)) := by rfl

/-- Equivalence unfolding `AreBoundedlyEquivalent Γ Γ'` into mutual bounded shift inclusions. -/
@[grind =]
theorem areBoundedlyEquivalent_iff (Γ Γ' : ℕ → Submodule R M) :
    AreBoundedlyEquivalent Γ Γ' ↔ ∃ d : ℕ, ∀ n : ℕ, Γ n ≤ Γ' (n + d) ∧ Γ' n ≤ Γ (n + d) := Iff.rfl

/-- Reflexivity of `AreBoundedlyEquivalent`. -/
theorem AreBoundedlyEquivalent.refl (Γ : ℕ → Submodule R M) : AreBoundedlyEquivalent Γ Γ :=
  ⟨0, fun n ↦ by simp⟩

/-- Symmetry of `AreBoundedlyEquivalent`. -/
theorem AreBoundedlyEquivalent.symm {Γ Γ' : ℕ → Submodule R M}
    (h : AreBoundedlyEquivalent Γ Γ') : AreBoundedlyEquivalent Γ' Γ :=
  let ⟨d, hd⟩ := h; ⟨d, fun n ↦ (hd n).symm⟩

/-- Transitivity of `AreBoundedlyEquivalent`. -/
theorem AreBoundedlyEquivalent.trans {Γ₁ Γ₂ Γ₃ : ℕ → Submodule R M}
    (h₁₂ : AreBoundedlyEquivalent Γ₁ Γ₂) (h₂₃ : AreBoundedlyEquivalent Γ₂ Γ₃) :
    AreBoundedlyEquivalent Γ₁ Γ₃ :=
  let ⟨d₁, hd₁⟩ := h₁₂; let ⟨d₂, hd₂⟩ := h₂₃
  ⟨d₁ + d₂, fun n ↦ ⟨(hd₁ n).1.trans (Nat.add_assoc n d₁ d₂ ▸ (hd₂ (n + d₁)).1),
    (hd₂ n).2.trans (by simpa only [Nat.add_assoc, Nat.add_comm d₂ d₁] using (hd₁ (n + d₂)).2)⟩⟩

/-- For monotone filtrations, `AreBoundedlyEquivalent Γ Γ'` holds iff each dominates the other. -/
theorem areBoundedlyEquivalent_iff_dominated {Γ Γ' : ℕ → Submodule R M}
    (hΓ : Monotone Γ) (hΓ' : Monotone Γ') :
    AreBoundedlyEquivalent Γ Γ' ↔
      IsModuleFiltrationDominated Γ Γ' ∧ IsModuleFiltrationDominated Γ' Γ := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨⟨d, fun n ↦ (hd n).1⟩, ⟨d, fun n ↦ (hd n).2⟩⟩, ?_⟩
  rintro ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
  exact ⟨max d₁ d₂, fun n ↦ ⟨(hd₁ n).trans (hΓ' (Nat.add_le_add_left (le_max_left _ _) n)),
    (hd₂ n).trans (hΓ (Nat.add_le_add_left (le_max_right _ _) n))⟩⟩
end ModulePieces

section ModuleFiltrationConstructor
variable {R A M : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- Any monotone `ℕ`-indexed family `Γ` of `R`-submodules of `M` satisfying
`[SetLike.GradedSMul F Γ]` forms an `IsModuleFiltration F (prev F) Γ (modulePrev Γ)`. -/
theorem isModuleFiltration {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)]
    {Γ : ℕ → Submodule R M} (hΓ : Monotone Γ) [SetLike.GradedSMul F Γ] :
    IsModuleFiltration F (prev F) Γ (modulePrev Γ) where
  mono := hΓ
  is_le {_ j} hij := by cases j with | zero => omega | succ j => exact hΓ (Nat.le_of_lt_succ hij)
  is_sup _ j hB := by
    cases j with | zero => exact bot_le | succ j => exact hB j (Nat.lt_succ_self j)

private lemma smul_mem_modulePrev_left (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    {p q : ℕ} {a : A} {m : M} (ha : a ∈ prev F p) (hm : m ∈ Γ q) :
    a • m ∈ modulePrev Γ (p + q) := by
  cases p with
  | zero => rw [prev_zero, Submodule.mem_bot] at ha; simp [ha]
  | succ p =>
    rw [prev_succ] at ha; rw [Nat.succ_add, modulePrev_succ]
    exact SetLike.GradedSMul.smul_mem ha hm

private lemma smul_mem_modulePrev_right (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    {p q : ℕ} {a : A} {m : M} (ha : a ∈ F p) (hm : m ∈ modulePrev Γ q) :
    a • m ∈ modulePrev Γ (p + q) := by
  cases q with
  | zero => rw [modulePrev_zero, Submodule.mem_bot] at hm; simp [hm]
  | succ q =>
    rw [modulePrev_succ] at hm; rw [Nat.add_succ, modulePrev_succ]
    exact SetLike.GradedSMul.smul_mem ha hm

/-- `SetLike.GradedSMul` instance on `shiftModuleFiltration Γ d`. -/
instance instGradedSMulShiftModuleFiltration (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [hsmul : SetLike.GradedSMul (ιA := ℕ) (ιB := ℕ) F Γ] (d : ℕ) :
    SetLike.GradedSMul (ιA := ℕ) (ιB := ℕ) F (shiftModuleFiltration Γ d) where
  smul_mem {i j a m} ha hm := by
    have hmem : a • m ∈ Γ (i + (j + d)) := hsmul.smul_mem ha hm
    change a • m ∈ Γ ((i + j) + d); rwa [Nat.add_assoc]

/-- `IsModuleFiltration` instance on `shiftModuleFiltration Γ d`. -/
instance instIsModuleFiltrationShiftModuleFiltration (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (d : ℕ) :
    IsModuleFiltration F (prev F) (shiftModuleFiltration Γ d)
      (modulePrev (shiftModuleFiltration Γ d)) :=
  isModuleFiltration fun _ _ hmn ↦ moduleMono Γ (Nat.add_le_add_right hmn d)

/-- `IsExhaustiveModule` instance on `shiftModuleFiltration Γ d`. -/
instance instIsExhaustiveModuleShiftModuleFiltration (Γ : ℕ → Submodule R M)
    [IsFiltration Γ (modulePrev Γ)] [IsExhaustiveModule Γ] (d : ℕ) :
    IsExhaustiveModule (shiftModuleFiltration Γ d) :=
  (isExhaustiveModule_iff_forall_exists_mem fun _ _ hmn ↦
    moduleMono Γ (Nat.add_le_add_right hmn d)).mpr fun m ↦
    let ⟨k, hk⟩ := exists_mem_module Γ m; ⟨k, moduleMono Γ (Nat.le_add_right k d) hk⟩
end ModuleFiltrationConstructor

section FilteredLinearMapDefs
variable {R A M N Q : Type*} [CommRing R] [Ring A]
  [AddCommGroup M] [Module R M] [Module A M]
  [AddCommGroup N] [Module R N] [Module A N]
  [AddCommGroup Q] [Module R Q] [Module A Q]

/-- An `A`-linear map `f : M →ₗ[A] N` is filtered if `f (ΓM n) ⊆ ΓN n` for every `n : ℕ`. -/
def IsFilteredLinearMap (ΓM : ℕ → Submodule R M) (ΓN : ℕ → Submodule R N) (f : M →ₗ[A] N) : Prop :=
  ∀ (n : ℕ) ⦃m : M⦄, m ∈ ΓM n → f m ∈ ΓN n

/-- Definitional unfolding of `IsFilteredLinearMap ΓM ΓN f`. -/
theorem isFilteredLinearMap_def (ΓM : ℕ → Submodule R M) (ΓN : ℕ → Submodule R N)
    (f : M →ₗ[A] N) :
    IsFilteredLinearMap ΓM ΓN f = (∀ (n : ℕ) ⦃m : M⦄, m ∈ ΓM n → f m ∈ ΓN n) := by rfl

/-- Equivalence unfolding `IsFilteredLinearMap ΓM ΓN f` into stepwise filtration preservation. -/
@[grind =]
theorem isFilteredLinearMap_iff (ΓM : ℕ → Submodule R M) (ΓN : ℕ → Submodule R N)
    (f : M →ₗ[A] N) :
    IsFilteredLinearMap ΓM ΓN f ↔ ∀ (n : ℕ) ⦃m : M⦄, m ∈ ΓM n → f m ∈ ΓN n := Iff.rfl

/-- The identity `A`-linear map is filtered. -/
theorem isFilteredLinearMap_id (ΓM : ℕ → Submodule R M) :
    IsFilteredLinearMap ΓM ΓM (LinearMap.id : M →ₗ[A] M) := fun _ _ hm ↦ hm

/-- Composition of filtered `A`-linear maps is filtered. -/
theorem IsFilteredLinearMap.comp {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    {ΓQ : ℕ → Submodule R Q} {g : N →ₗ[A] Q} {f : M →ₗ[A] N}
    (hg : IsFilteredLinearMap ΓN ΓQ g) (hf : IsFilteredLinearMap ΓM ΓN f) :
    IsFilteredLinearMap ΓM ΓQ (g.comp f) := fun n _ hm ↦ hg n (hf n hm)
end FilteredLinearMapDefs

section GradedModuleAction
variable {R A M : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
  [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]

/-- Induced `R`-bilinear scalar multiplication on homogeneous graded pieces
`GradedPiece F p →ₗ[R] GradedModulePiece Γ q →ₗ[R] GradedModulePiece Γ (p + q)`. -/
def gradedModuleSMul (p q : ℕ) :
    GradedPiece F p →ₗ[R] GradedModulePiece Γ q →ₗ[R] GradedModulePiece Γ (p + q) :=
  LinearMap.liftQ₂ ((prev F p).comap (F p).subtype) ((modulePrev Γ q).comap (Γ q).subtype)
    { toFun := fun a ↦
        { toFun := fun m ↦
            modulePrincipalSymbol Γ (p +
                q) ⟨a.val • m.val, SetLike.GradedSMul.smul_mem a.property m.property⟩
          map_add' := fun m₁ m₂ ↦ by
            rw [← map_add]; exact congrArg _ (Subtype.ext (smul_add a.val m₁.val m₂.val))
          map_smul' := fun r m ↦ by
            rw [← map_smul]; exact congrArg _ (Subtype.ext (smul_comm a.val r m.val)) }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        exact congrArg _ (Subtype.ext (add_smul a₁.val a₂.val m.val))
      map_smul' := fun r a ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (smul_assoc r a.val m.val)) }
    (fun _ ha ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun m ↦
      (modulePrincipalSymbol_eq_zero_iff Γ _).mpr (smul_mem_modulePrev_left F Γ ha m.property))
    (fun _ hm ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun a ↦
      (modulePrincipalSymbol_eq_zero_iff Γ _).mpr (smul_mem_modulePrev_right F Γ a.property hm))

/-- Action of `gradedModuleSMul F Γ p q` on principal symbols `principalSymbol F p a` and
`modulePrincipalSymbol Γ q m`. -/
@[simp, grind =]
theorem gradedModuleSMul_principalSymbol (p q : ℕ) (a : F p) (m : Γ q) :
    gradedModuleSMul F Γ p q (principalSymbol F p a) (modulePrincipalSymbol Γ q m) =
      modulePrincipalSymbol Γ (p +
          q) ⟨a.val • m.val, SetLike.GradedSMul.smul_mem a.property m.property⟩ :=
  LinearMap.liftQ₂_mk _ _ a m

/-- `R`-bilinear graded scalar action of `AssociatedGraded F` on `AssociatedGradedModule Γ`. -/
noncomputable def gradedModuleAction :
    AssociatedGraded F →ₗ[R] AssociatedGradedModule Γ →ₗ[R] AssociatedGradedModule Γ :=
  DirectSum.toModule R ℕ _ fun p ↦
    (DirectSum.toModule R ℕ _ fun q ↦
      ((LinearMap.llcomp R (GradedModulePiece Γ q) (GradedModulePiece Γ (p + q))
        (AssociatedGradedModule Γ) (DirectSum.lof R ℕ (GradedModulePiece Γ) (p + q))) ∘ₗ
        gradedModuleSMul F Γ p q).flip).flip

/-- Evaluation of `gradedModuleAction F Γ` on homogeneous elements embedded via `DirectSum.lof`. -/
theorem gradedModuleAction_def (p q : ℕ) (u : GradedPiece F p) (v : GradedModulePiece Γ q) :
    gradedModuleAction F Γ (DirectSum.lof R ℕ (GradedPiece F) p u)
        (DirectSum.lof R ℕ (GradedModulePiece Γ) q v) =
      DirectSum.lof R ℕ (GradedModulePiece Γ) (p + q) (gradedModuleSMul F Γ p q u v) := by
  simp [gradedModuleAction]

/-- Associated graded `Module (AssociatedGraded F) (AssociatedGradedModule Γ)` structure. -/
noncomputable instance instModuleAssociatedGradedModule :
    Module (AssociatedGraded F) (AssociatedGradedModule Γ) where
  smul s x := gradedModuleAction F Γ s x
  one_smul x := by
    change gradedModuleAction F Γ 1 x = x; rw [← symbol_one F]
    induction x using DirectSum.induction_on with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
    | of q v =>
      obtain ⟨m, rfl⟩ := modulePrincipalSymbol_surjective Γ q v
      rw [← DirectSum.lof_eq_of R, symbol_def, LinearMap.comp_apply, gradedModuleAction_def,
        gradedModuleSMul_principalSymbol, lof_modulePrincipalSymbol, lof_modulePrincipalSymbol]
      exact moduleSymbol_congr_deg (Nat.zero_add q) _ _ (one_smul A m.val)
  mul_smul s t x := by
    change gradedModuleAction F Γ (s * t) x = gradedModuleAction F Γ s (gradedModuleAction F Γ t x)
    induction s using DirectSum.induction_on with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [add_mul, map_add, LinearMap.add_apply, ih₁, ih₂]
    | of i u =>
      obtain ⟨a, rfl⟩ := principalSymbol_surjective F i u
      induction t using DirectSum.induction_on with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
      | of j v =>
        obtain ⟨b, rfl⟩ := principalSymbol_surjective F j v
        induction x using DirectSum.induction_on with
        | zero => simp
        | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | of k w =>
          obtain ⟨m, rfl⟩ := modulePrincipalSymbol_surjective Γ k w
          rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
            lof_principalSymbol, lof_principalSymbol, symbol_mul_symbol,
            symbol_def, symbol_def, symbol_def, LinearMap.comp_apply, LinearMap.comp_apply,
            LinearMap.comp_apply, gradedModuleAction_def, gradedModuleAction_def,
            gradedModuleSMul_principalSymbol, gradedModuleAction_def,
            gradedModuleSMul_principalSymbol, gradedModuleSMul_principalSymbol,
            lof_modulePrincipalSymbol, lof_modulePrincipalSymbol]
          exact moduleSymbol_congr_deg (Nat.add_assoc i j k) _ _ (mul_smul a.val b.val m.val)
  smul_zero s := map_zero (gradedModuleAction F Γ s)
  smul_add s x y := map_add (gradedModuleAction F Γ s) x y
  add_smul s t x := by change (gradedModuleAction F Γ (s + t)) x = _; rw [map_add]; rfl
  zero_smul x := by change (gradedModuleAction F Γ 0) x = 0; rw [map_zero]; rfl

/-- Scalar tower `IsScalarTower R (AssociatedGraded F) (AssociatedGradedModule Γ)`. -/
instance instIsScalarTowerAssociatedGradedModule :
    IsScalarTower R (AssociatedGraded F) (AssociatedGradedModule Γ) where
  smul_assoc r s x := by
    change gradedModuleAction F Γ (r • s) x = r • gradedModuleAction F Γ s x
    rw [map_smul, LinearMap.smul_apply]

/-- Scalar multiplication of a homogeneous algebra symbol `symbol F p a` on a homogeneous module
symbol `moduleSymbol Γ q m` yields `moduleSymbol Γ (p + q)` of `a • m`. -/
@[simp, grind =]
theorem symbol_smul_moduleSymbol {p q : ℕ} (a : F p) (m : Γ q) :
    symbol F p a • moduleSymbol Γ q m =
      moduleSymbol Γ (p +
          q) ⟨a.val • m.val, SetLike.GradedSMul.smul_mem a.property m.property⟩ := by
  change gradedModuleAction F Γ (symbol F p a) (moduleSymbol Γ q m) = _
  rw [symbol_def, moduleSymbol_def, LinearMap.comp_apply, LinearMap.comp_apply,
    gradedModuleAction_def, gradedModuleSMul_principalSymbol, lof_modulePrincipalSymbol]

/-- Degree `p + k` component of `s • moduleSymbol Γ k m` equals
`gradedModuleSMul F Γ p k (s p) (modulePrincipalSymbol Γ k m)`. -/
theorem smul_moduleSymbol_apply_add (s : AssociatedGraded F) (p k : ℕ) (m : Γ k) :
    (s • moduleSymbol Γ k m) (p + k) =
      gradedModuleSMul F Γ p k (s p) (modulePrincipalSymbol Γ k m) := by
  induction s using DirectSum.induction_on with
  | zero => simp
  | add u v ih₁ ih₂ =>
    rw [add_smul, DirectSum.add_apply, DirectSum.add_apply, ih₁, ih₂, map_add, LinearMap.add_apply]
  | of j u =>
    obtain ⟨b, rfl⟩ := principalSymbol_surjective F j u
    rw [← DirectSum.lof_eq_of R, lof_principalSymbol, symbol_smul_moduleSymbol, moduleSymbol_def,
      symbol_def, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
      DirectSum.lof_eq_of]
    by_cases hjp : j = p
    · subst hjp; rw [DirectSum.of_eq_same, DirectSum.of_eq_same, gradedModuleSMul_principalSymbol]
    · have hne : j + k ≠ p + k := fun h ↦ hjp (Nat.add_right_cancel h)
      rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjp),
        map_zero, LinearMap.zero_apply]
end GradedModuleAction

/-! ### Good filtrations, functoriality, and induced pullback/pushforward filtrations -/
section GoodAndFilteredMaps
variable {R A M N Q : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]

/-- An `F`-module filtration `Γ` on `M` is a good filtration if `Γ` is exhaustive and
`AssociatedGradedModule Γ` is finitely generated over `AssociatedGraded F`. -/
def IsGoodModuleFiltration (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] : Prop :=
  IsExhaustiveModule Γ ∧ Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ)

/-- Definitional unfolding of `IsGoodModuleFiltration F Γ`. -/
theorem isGoodModuleFiltration_def (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] :
    IsGoodModuleFiltration F Γ =
      (IsExhaustiveModule Γ ∧ Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ)) := by
  rfl

/-- Equivalence unfolding `IsGoodModuleFiltration F Γ` into exhaustivity and finite generation of
`AssociatedGradedModule Γ` over `AssociatedGraded F`. -/
@[grind =]
theorem isGoodModuleFiltration_iff (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] :
    IsGoodModuleFiltration F Γ ↔
      IsExhaustiveModule Γ ∧ Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ) := by
  rfl

/-- Induced `R`-linear map on the `n`-th graded module piece from
`hf : IsFilteredLinearMap ΓM ΓN f`. -/
def mapGradedModulePiece {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N} {f : M →ₗ[A] N}
    (hf : IsFilteredLinearMap ΓM ΓN f) (n : ℕ) :
    GradedModulePiece ΓM n →ₗ[R] GradedModulePiece ΓN n :=
  Submodule.mapQ ((modulePrev ΓM n).comap (ΓM n).subtype)
    ((modulePrev ΓN n).comap (ΓN n).subtype)
    { toFun := fun x ↦ ⟨f x.val, (isFilteredLinearMap_iff ΓM ΓN f).mp hf n x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (f.restrictScalars R) r x.val) }
    (fun x hx ↦ by
      cases n with
      | zero =>
        change x.val ∈ (⊥ : Submodule R M) at hx; rw [Submodule.mem_bot] at hx
        change f x.val ∈ (⊥ : Submodule R N); simp [hx]
      | succ n => exact (isFilteredLinearMap_iff ΓM ΓN f).mp hf n hx)

/-- Action of `mapGradedModulePiece hf n` on the principal symbol `modulePrincipalSymbol ΓM n x`. -/
@[simp, grind =]
theorem mapGradedModulePiece_principalSymbol {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f) (n : ℕ) (x : ΓM n) :
    mapGradedModulePiece hf n (modulePrincipalSymbol ΓM n x) =
      modulePrincipalSymbol ΓN n ⟨f x.val,
          (isFilteredLinearMap_iff ΓM ΓN f).mp hf n x.property⟩ := by rfl

/-- Induced `AssociatedGraded F`-linear homomorphism
`AssociatedGradedModule ΓM →ₗ[AssociatedGraded F] AssociatedGradedModule ΓN` of a filtered
`A`-linear map `f : M →ₗ[A] N`. -/
noncomputable def mapAssociatedGradedModule (F : ℕ → Submodule R A)
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f) :
    AssociatedGradedModule ΓM →ₗ[AssociatedGraded F] AssociatedGradedModule ΓN where
  toAddHom := (DirectSum.lmap (mapGradedModulePiece hf)).toAddHom
  map_smul' s x := by
    let L : AssociatedGradedModule ΓM →ₗ[R] AssociatedGradedModule ΓN :=
      DirectSum.lmap (mapGradedModulePiece hf)
    change L (s • x) = s • L x
    induction s using DirectSum.induction_on with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, add_smul]
    | of p u =>
      obtain ⟨a, rfl⟩ := principalSymbol_surjective F p u
      induction x using DirectSum.induction_on with
      | zero => simp
      | add _ _ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
      | of q v =>
        obtain ⟨m, rfl⟩ := modulePrincipalSymbol_surjective ΓM q v
        have hlM : ∀ (k : ℕ) (z : ΓM k), L (moduleSymbol ΓM k z) =
            moduleSymbol ΓN k ⟨f z.val, (isFilteredLinearMap_iff ΓM ΓN f).mp hf k z.property⟩ :=
                fun k z ↦ by
          change DirectSum.lmap (mapGradedModulePiece hf)
            (DirectSum.lof R ℕ (GradedModulePiece ΓM) k (modulePrincipalSymbol ΓM k z)) = _
          rw [DirectSum.lmap_lof, mapGradedModulePiece_principalSymbol, lof_modulePrincipalSymbol]
        rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, lof_principalSymbol,
          lof_modulePrincipalSymbol, symbol_smul_moduleSymbol, hlM, hlM, symbol_smul_moduleSymbol]
        exact congrArg (moduleSymbol ΓN (p + q)) (Subtype.ext (f.map_smul a.val m.val))

/-- Underlying `R`-linear map of `mapAssociatedGradedModule F hf` equals
`DirectSum.lmap (mapGradedModulePiece hf)`. -/
theorem mapAssociatedGradedModule_def (F : ℕ → Submodule R A)
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f) :
    (mapAssociatedGradedModule F hf).restrictScalars R =
      DirectSum.lmap (mapGradedModulePiece hf) := by rfl

/-- Degree-`k` component of `mapAssociatedGradedModule F hf x` equals
`mapGradedModulePiece hf k (x k)`. -/
@[simp, grind =]
theorem mapAssociatedGradedModule_apply_deg (F : ℕ → Submodule R A)
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f) (x : AssociatedGradedModule ΓM) (k : ℕ) :
    mapAssociatedGradedModule F hf x k = mapGradedModulePiece hf k (x k) := by rfl

/-- Action of `mapAssociatedGradedModule F hf` on a homogeneous module symbol
`moduleSymbol ΓM n x`. -/
@[simp, grind =]
theorem mapAssociatedGradedModule_moduleSymbol (F : ℕ → Submodule R A)
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N}
    [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    {f : M →ₗ[A] N} (hf : IsFilteredLinearMap ΓM ΓN f) {n : ℕ} (x : ΓM n) :
    mapAssociatedGradedModule F hf (moduleSymbol ΓM n x) =
      moduleSymbol ΓN n ⟨f x.val, (isFilteredLinearMap_iff ΓM ΓN f).mp hf n x.property⟩ := by
  change DirectSum.lmap (mapGradedModulePiece hf)
    (DirectSum.lof R ℕ (GradedModulePiece ΓM) n (modulePrincipalSymbol ΓM n x)) = _
  rw [DirectSum.lmap_lof, mapGradedModulePiece_principalSymbol, lof_modulePrincipalSymbol]

/-- The associated graded homomorphism induced by the identity map is `LinearMap.id`. -/
@[simp]
theorem mapAssociatedGradedModule_id (F : ℕ → Submodule R A) (ΓM : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)] :
    mapAssociatedGradedModule F (isFilteredLinearMap_id ΓM) = LinearMap.id := by
  ext x k; rw [mapAssociatedGradedModule_apply_deg, LinearMap.id_apply]
  obtain ⟨m, hm⟩ := modulePrincipalSymbol_surjective ΓM k (x k)
  rw [← hm, mapGradedModulePiece_principalSymbol]; rfl

/-- Functoriality of `mapAssociatedGradedModule` under composition of filtered `A`-linear maps. -/
theorem mapAssociatedGradedModule_comp (F : ℕ → Submodule R A)
    {ΓM : ℕ → Submodule R M} {ΓN : ℕ → Submodule R N} {ΓQ : ℕ → Submodule R Q}
    [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    [IsModuleFiltration F (prev F) ΓQ (modulePrev ΓQ)]
    {g : N →ₗ[A] Q} {f : M →ₗ[A] N}
    (hg : IsFilteredLinearMap ΓN ΓQ g) (hf : IsFilteredLinearMap ΓM ΓN f) :
    mapAssociatedGradedModule F (hg.comp hf) =
      (mapAssociatedGradedModule F hg).comp (mapAssociatedGradedModule F hf) := by
  ext x k
  obtain ⟨m, hm⟩ := modulePrincipalSymbol_surjective ΓM k (x k)
  rw [mapAssociatedGradedModule_apply_deg, LinearMap.comp_apply,
    mapAssociatedGradedModule_apply_deg, mapAssociatedGradedModule_apply_deg, ← hm,
    mapGradedModulePiece_principalSymbol, mapGradedModulePiece_principalSymbol,
    mapGradedModulePiece_principalSymbol]
  rfl

/-- Induced pullback module filtration
`(pullbackModuleFiltration Γ ι) n = (Γ n).comap (ι.restrictScalars R)` along `ι : N →ₗ[A] M`. -/
def pullbackModuleFiltration (Γ : ℕ → Submodule R M) (ι : N →ₗ[A] M) : ℕ → Submodule R N :=
  fun n ↦ (Γ n).comap (ι.restrictScalars R)

/-- Definitional unfolding of `pullbackModuleFiltration Γ ι n` as a submodule comap. -/
theorem pullbackModuleFiltration_def (Γ : ℕ → Submodule R M) (ι : N →ₗ[A] M) (n : ℕ) :
    pullbackModuleFiltration Γ ι n = (Γ n).comap (ι.restrictScalars R) := by rfl

/-- Membership in `pullbackModuleFiltration Γ ι n` holds iff `ι x ∈ Γ n`. -/
@[simp, grind =]
theorem mem_pullbackModuleFiltration_iff (Γ : ℕ → Submodule R M) (ι : N →ₗ[A] M) (n : ℕ) (x : N) :
    x ∈ pullbackModuleFiltration Γ ι n ↔ ι x ∈ Γ n := Iff.rfl

/-- `SetLike.GradedSMul` instance on `pullbackModuleFiltration Γ ι`. -/
instance instGradedSMulPullbackModuleFiltration (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [SetLike.GradedSMul F Γ] (ι : N →ₗ[A] M) :
    SetLike.GradedSMul F (pullbackModuleFiltration Γ ι) where
  smul_mem {_ _ a x} ha hx := by
    rw [mem_pullbackModuleFiltration_iff, ι.map_smul]; exact SetLike.GradedSMul.smul_mem ha hx

/-- `IsModuleFiltration` instance on `pullbackModuleFiltration Γ ι`. -/
instance instIsModuleFiltrationPullbackModuleFiltration (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (ι : N →ₗ[A] M) :
    IsModuleFiltration F (prev F) (pullbackModuleFiltration Γ ι)
      (modulePrev (pullbackModuleFiltration Γ ι)) :=
  isModuleFiltration fun _ _ hmn _ hx ↦ moduleMono Γ hmn hx

/-- `IsExhaustiveModule` instance on `pullbackModuleFiltration Γ ι`. -/
instance instIsExhaustiveModulePullbackModuleFiltration (Γ : ℕ → Submodule R M)
    [IsFiltration Γ (modulePrev Γ)] [IsExhaustiveModule Γ] (ι : N →ₗ[A] M) :
    IsExhaustiveModule (pullbackModuleFiltration Γ ι) :=
  (isExhaustiveModule_iff_forall_exists_mem (Γ := pullbackModuleFiltration Γ ι)
    fun _ _ hmn _ hx ↦ moduleMono Γ hmn hx).mpr fun x ↦ exists_mem_module Γ (ι x)

/-- Every `A`-linear map `ι : N →ₗ[A] M` is filtered from `pullbackModuleFiltration Γ ι` to `Γ`. -/
theorem isFilteredLinearMap_pullback (Γ : ℕ → Submodule R M) (ι : N →ₗ[A] M) :
    IsFilteredLinearMap (pullbackModuleFiltration Γ ι) Γ ι := fun _ _ hx ↦ hx

/-- Induced pushforward module filtration
`(pushforwardModuleFiltration Γ π) n = (Γ n).map (π.restrictScalars R)` along `π : M →ₗ[A] Q`. -/
def pushforwardModuleFiltration (Γ : ℕ → Submodule R M) (π : M →ₗ[A] Q) : ℕ → Submodule R Q :=
  fun n ↦ (Γ n).map (π.restrictScalars R)

/-- Definitional unfolding of `pushforwardModuleFiltration Γ π n` as a submodule map. -/
theorem pushforwardModuleFiltration_def (Γ : ℕ → Submodule R M) (π : M →ₗ[A] Q) (n : ℕ) :
    pushforwardModuleFiltration Γ π n = (Γ n).map (π.restrictScalars R) := by rfl

/-- Membership in `pushforwardModuleFiltration Γ π n` holds iff `q = π m` for some `m ∈ Γ n`. -/
@[grind =]
theorem mem_pushforwardModuleFiltration_iff (Γ : ℕ → Submodule R M) (π : M →ₗ[A] Q) (n : ℕ)
    (q : Q) :
    q ∈ pushforwardModuleFiltration Γ π n ↔ ∃ m ∈ Γ n, π m = q := Iff.rfl

/-- `SetLike.GradedSMul` instance on `pushforwardModuleFiltration Γ π`. -/
instance instGradedSMulPushforwardModuleFiltration (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [SetLike.GradedSMul F Γ] (π : M →ₗ[A] Q) :
    SetLike.GradedSMul F (pushforwardModuleFiltration Γ π) where
  smul_mem {_ _ a _} ha hq := by
    rw [mem_pushforwardModuleFiltration_iff] at hq ⊢
    rcases hq with ⟨m, hm, rfl⟩; exact ⟨a • m, SetLike.GradedSMul.smul_mem ha hm, π.map_smul a m⟩

/-- `IsModuleFiltration` instance on `pushforwardModuleFiltration Γ π`. -/
instance instIsModuleFiltrationPushforwardModuleFiltration (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (π : M →ₗ[A] Q) :
    IsModuleFiltration F (prev F) (pushforwardModuleFiltration Γ π)
      (modulePrev (pushforwardModuleFiltration Γ π)) :=
  isModuleFiltration fun _ _ hmn ↦ Submodule.map_mono (moduleMono Γ hmn)

/-- For surjective `π : M →ₗ[A] Q`, `pushforwardModuleFiltration Γ π` is exhaustive whenever `Γ` is
exhaustive. -/
theorem isExhaustiveModule_pushforward_of_surjective (Γ : ℕ → Submodule R M)
    [IsFiltration Γ (modulePrev Γ)] [IsExhaustiveModule Γ] {π : M →ₗ[A] Q}
    (hπ : Function.Surjective π) :
    IsExhaustiveModule (pushforwardModuleFiltration Γ π) :=
  (isExhaustiveModule_iff_forall_exists_mem (Γ := pushforwardModuleFiltration Γ π) fun _ _ hmn ↦
    Submodule.map_mono (moduleMono Γ hmn)).mpr fun q ↦ by
    obtain ⟨m, rfl⟩ := hπ q; obtain ⟨k, hk⟩ := exists_mem_module Γ m; exact ⟨k, m, hk, rfl⟩

/-- Every `A`-linear map `π : M →ₗ[A] Q` is filtered from `Γ` to
`pushforwardModuleFiltration Γ π`. -/
theorem isFilteredLinearMap_pushforward (Γ : ℕ → Submodule R M) (π : M →ₗ[A] Q) :
    IsFilteredLinearMap Γ (pushforwardModuleFiltration Γ π) π := fun _ m hm ↦ ⟨m, hm, rfl⟩

/-- Induced subspace filtration `Γ|_N` on an `A`-submodule `N : Submodule A M`. -/
abbrev subspaceFiltration (Γ : ℕ → Submodule R M) (N : Submodule A M) : ℕ → Submodule R N :=
  pullbackModuleFiltration Γ N.subtype

/-- Definitional unfolding of `subspaceFiltration Γ N n` as a submodule comap along `N.subtype`. -/
theorem subspaceFiltration_def (Γ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) :
    subspaceFiltration Γ N n = (Γ n).comap (N.subtype.restrictScalars R) := by rfl

/-- Induced quotient filtration `(Γ_n M + N) / N` on `M ⧸ N` for `N : Submodule A M`. -/
abbrev quotientFiltration (Γ : ℕ → Submodule R M) (N : Submodule A M) : ℕ → Submodule R (M ⧸ N) :=
  pushforwardModuleFiltration Γ N.mkQ

/-- Definitional unfolding of `quotientFiltration Γ N n` as a submodule map along `N.mkQ`. -/
theorem quotientFiltration_def (Γ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) :
    quotientFiltration Γ N n = (Γ n).map (N.mkQ.restrictScalars R) := by rfl

/-- `IsExhaustiveModule` instance on `quotientFiltration Γ N`. -/
instance instIsExhaustiveModuleQuotientFiltration (Γ : ℕ → Submodule R M)
    [IsFiltration Γ (modulePrev Γ)] [IsExhaustiveModule Γ] (N : Submodule A M) :
    IsExhaustiveModule (quotientFiltration Γ N) :=
  isExhaustiveModule_pushforward_of_surjective Γ (Submodule.Quotient.mk_surjective N)
end GoodAndFilteredMaps

end Algebra.Filtration
