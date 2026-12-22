module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality

/-!
# Column-Latin Squares, Columnwise Composition, and Transversal Representation Duality

Algebraic and combinatorial theory of column-Latin squares, row-Latin squares, columnwise
composition, orthogonality, and transversal representation pairs (TRPs) over an arbitrary carrier
`α : Type*`, with finite-carrier criteria under `[Finite α]` and sharpness counterexamples on `ℤ`
and `Fin 3`:
1. Unbundled (`IsColLatinSquare`, `IsRowLatinSquare`) and bundled (`ColLatinSquare`) column-Latin
   squares, equivalence `equivColPerm : ColLatinSquare α ≃ (α → Equiv.Perm α)`, and the embedding
   `LatinSquare.toColLatinSquare` characterized by `ColLatinSquare.IsLatin`.
2. Group structure `ColLatinSquare.instGroup` under `(F * G) i j = F (G i j) j` with identity
   `1 i j = i` and column inverse `F⁻¹`, isomorphism `mulEquivColPerm`, identification of
   `(L.toColLatinSquare)⁻¹` with `L.rdiv` and `(0 2)`-parastrophy, and `C⁻¹.IsLatin ↔ C.IsLatin`.
3. Orthogonality (`Orthogonal`, `AreMutuallyOrthogonal`) and TRPs (`IsTransversalRepRow`, `IsTRP`,
   `AreMutualTRP`), four-quantifier column-equality (`orthogonal_iff_col_eq`), unique-column
   solvability (`isTRP_iff_existsUnique_col`), and the transpose-transversal bridge.
4. Right-multiplication invariance of orthogonality, Mann's criterion
   `C.Orthogonal F ↔ (F * C⁻¹).IsLatin`, left-multiplication invariance of `IsTRP`, dual
   factorization `C.IsTRP F ↔ (C⁻¹ * F).IsLatin` under `[Finite α]` (with `ℤ` counterexample), and
   rooted family transformations (`toMutualTRPFamily`, `toMutuallyOrthogonalFamily`) with exact
   `∀ t ≠ i₀, (C t).IsLatin` characterizations and `Fin 3` counterexamples.

## Main declarations

- `LatinSquare.IsColLatinSquare`, `LatinSquare.IsRowLatinSquare`, `LatinSquare.ColLatinSquare`,
  `LatinSquare.ColLatinSquare.equivColPerm`, `LatinSquare.toColLatinSquare`,
  `LatinSquare.ColLatinSquare.IsLatin`, `LatinSquare.ColLatinSquare.instGroup`,
  `LatinSquare.ColLatinSquare.mulEquivColPerm`, `LatinSquare.ColLatinSquare.inv_toColLatinSquare`,
  `LatinSquare.ColLatinSquare.isLatin_inv_iff`.
- `LatinSquare.ColLatinSquare.IsTRP`, `LatinSquare.ColLatinSquare.AreMutualTRP`,
  `LatinSquare.ColLatinSquare.Orthogonal`, `LatinSquare.ColLatinSquare.AreMutuallyOrthogonal`,
  `LatinSquare.ColLatinSquare.orthogonal_iff_exists_isLatin_mul`,
  `LatinSquare.ColLatinSquare.isTRP_iff_exists_isLatin_mul`,
  `LatinSquare.ColLatinSquare.toMutualTRPFamily`,
  `LatinSquare.ColLatinSquare.toMutuallyOrthogonalFamily`,
  `LatinSquare.ColLatinSquare.finThreeSharpnessPair_counterexample`.

## References

* Curtis Bright, Amadou Keita, Brett Stevens, *Myrvold's Results on Orthogonal Triples of $10
  \times 10$ Latin Squares: A SAT Investigation*, arXiv:2503.10504 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace LatinSquare

/-! ### Unbundled column-Latin and row-Latin square predicates -/

section UnbundledPredicates

variable {α : Type*}

/-- A binary table `A : α → α → α` is a column-Latin square when every column `i ↦ A i j` is a
bijection on `α`. -/
def IsColLatinSquare (A : α → α → α) : Prop := ∀ j : α, Function.Bijective (fun i ↦ A i j)

lemma isColLatinSquare_def (A : α → α → α) :
    IsColLatinSquare A = ∀ j : α, Function.Bijective (fun i ↦ A i j) := rfl

@[grind =] lemma isColLatinSquare_iff {A : α → α → α} :
    IsColLatinSquare A ↔ ∀ j : α, Function.Bijective (fun i ↦ A i j) := Iff.rfl

/-- Every column of an `IsColLatinSquare` is injective. -/
theorem IsColLatinSquare.col_injective {A : α → α → α} (hA : IsColLatinSquare A) (j : α) :
    Function.Injective (fun i ↦ A i j) := (hA j).injective

/-- Every column of an `IsColLatinSquare` is surjective. -/
theorem IsColLatinSquare.col_surjective {A : α → α → α} (hA : IsColLatinSquare A) (j : α) :
    Function.Surjective (fun i ↦ A i j) := (hA j).surjective

/-- On a finite carrier `α`, `A` is column-Latin iff every column is injective. -/
theorem isColLatinSquare_iff_injective [Finite α] {A : α → α → α} :
    IsColLatinSquare A ↔ ∀ j : α, Function.Injective (fun i ↦ A i j) := by
  simp [isColLatinSquare_iff, Finite.injective_iff_bijective]

/-- On a finite carrier `α`, `A` is column-Latin iff every column is surjective. -/
theorem isColLatinSquare_iff_surjective [Finite α] {A : α → α → α} :
    IsColLatinSquare A ↔ ∀ j : α, Function.Surjective (fun i ↦ A i j) := by
  simp [isColLatinSquare_iff, Finite.surjective_iff_bijective]

/-- A binary table `A : α → α → α` is a row-Latin square when every row `A i` is bijective. -/
def IsRowLatinSquare (A : α → α → α) : Prop := ∀ i : α, Function.Bijective (A i)

lemma isRowLatinSquare_def (A : α → α → α) :
    IsRowLatinSquare A = ∀ i : α, Function.Bijective (A i) := rfl

@[grind =] lemma isRowLatinSquare_iff {A : α → α → α} :
    IsRowLatinSquare A ↔ ∀ i : α, Function.Bijective (A i) := Iff.rfl

/-- Every row of an `IsRowLatinSquare` is injective. -/
theorem IsRowLatinSquare.row_injective {A : α → α → α} (hA : IsRowLatinSquare A) (i : α) :
    Function.Injective (A i) := (hA i).injective

/-- Every row of an `IsRowLatinSquare` is surjective. -/
theorem IsRowLatinSquare.row_surjective {A : α → α → α} (hA : IsRowLatinSquare A) (i : α) :
    Function.Surjective (A i) := (hA i).surjective

/-- On a finite carrier `α`, `A` is row-Latin iff every row is injective. -/
theorem isRowLatinSquare_iff_injective [Finite α] {A : α → α → α} :
    IsRowLatinSquare A ↔ ∀ i : α, Function.Injective (A i) := by
  simp [isRowLatinSquare_iff, Finite.injective_iff_bijective]

/-- On a finite carrier `α`, `A` is row-Latin iff every row is surjective. -/
theorem isRowLatinSquare_iff_surjective [Finite α] {A : α → α → α} :
    IsRowLatinSquare A ↔ ∀ i : α, Function.Surjective (A i) := by
  simp [isRowLatinSquare_iff, Finite.surjective_iff_bijective]

/-- A binary table `A` is a Latin square iff it is both row-Latin and column-Latin. -/
theorem isLatinSquare_iff_isRowLatinSquare_and_isColLatinSquare {A : α → α → α} :
    IsLatinSquare A ↔ IsRowLatinSquare A ∧ IsColLatinSquare A := by
  rw [isLatinSquare_iff, isRowLatinSquare_iff, isColLatinSquare_iff]

end UnbundledPredicates

/-! ### Bundled `ColLatinSquare` and bridge to `LatinSquare` -/

/-- A bundled column-Latin square on a carrier `α`, whose columns `i ↦ toFun i j` are bijections. -/
structure ColLatinSquare (α : Type*) where
  /-- The underlying binary table `α → α → α`. -/
  toFun : α → α → α
  /-- Every column `i ↦ toFun i j` is a bijection on `α`. -/
  col_bijective : ∀ j : α, Function.Bijective (fun i ↦ toFun i j)

namespace ColLatinSquare

section Basic

variable {α : Type*}

/-- Coercion of a bundled `ColLatinSquare α` to its underlying binary function `α → α → α`. -/
instance instCoeFun : CoeFun (ColLatinSquare α) (fun _ ↦ α → α → α) := ⟨ColLatinSquare.toFun⟩

/-- Two column-Latin squares are equal iff they agree at every row and column entry. -/
@[ext] lemma ext {C₁ C₂ : ColLatinSquare α} (h : ∀ i j, C₁ i j = C₂ i j) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; ext i j; exact h i j

@[simp] lemma mk_apply (f : α → α → α) (hcol : ∀ j, Function.Bijective (fun i ↦ f i j))
    (i j : α) : (⟨f, hcol⟩ : ColLatinSquare α) i j = f i j := rfl

/-- The underlying function of a bundled `ColLatinSquare` satisfies `IsColLatinSquare`. -/
theorem isColLatinSquare (C : ColLatinSquare α) : IsColLatinSquare C := C.col_bijective

/-- Every column of a bundled `ColLatinSquare` is injective. -/
theorem col_injective (C : ColLatinSquare α) (j : α) : Function.Injective (fun i ↦ C i j) :=
  (C.col_bijective j).injective

/-- Every column of a bundled `ColLatinSquare` is surjective. -/
theorem col_surjective (C : ColLatinSquare α) (j : α) : Function.Surjective (fun i ↦ C i j) :=
  (C.col_bijective j).surjective

/-- The `j`-th column of `C` packaged as a permutation of `α`. -/
noncomputable def colEquiv (C : ColLatinSquare α) (j : α) : Equiv.Perm α :=
  Equiv.ofBijective (fun i ↦ C i j) (C.col_bijective j)

lemma colEquiv_def (C : ColLatinSquare α) (j : α) :
    C.colEquiv j = Equiv.ofBijective (fun i ↦ C i j) (C.col_bijective j) := rfl

@[simp, grind =] lemma colEquiv_apply (C : ColLatinSquare α) (j i : α) :
    C.colEquiv j i = C i j := rfl

/-- Bundle an unbundled `IsColLatinSquare` predicate into a `ColLatinSquare α`. -/
def ofIsColLatinSquare {A : α → α → α} (h : IsColLatinSquare A) : ColLatinSquare α := ⟨A, h⟩

lemma ofIsColLatinSquare_def {A : α → α → α} (h : IsColLatinSquare A) :
    ofIsColLatinSquare h = ⟨A, h⟩ := rfl

@[simp, grind =] lemma ofIsColLatinSquare_apply {A : α → α → α} (h : IsColLatinSquare A)
    (i j : α) : ofIsColLatinSquare h i j = A i j := rfl

/-- Bundle a column-injective square table on a finite carrier `α` as a `ColLatinSquare α`. -/
def ofColInjective [Finite α] {A : α → α → α}
    (h : ∀ j : α, Function.Injective (fun i ↦ A i j)) : ColLatinSquare α :=
  ⟨A, isColLatinSquare_iff_injective.mpr h⟩

lemma ofColInjective_def [Finite α] {A : α → α → α}
    (h : ∀ j : α, Function.Injective (fun i ↦ A i j)) :
    ofColInjective h = ⟨A, isColLatinSquare_iff_injective.mpr h⟩ := rfl

@[simp, grind =] lemma ofColInjective_apply [Finite α] {A : α → α → α}
    (h : ∀ j : α, Function.Injective (fun i ↦ A i j)) (i j : α) :
    ofColInjective h i j = A i j := rfl

/-- Canonical equivalence `ColLatinSquare α ≃ (α → Equiv.Perm α)` via column permutations. -/
noncomputable def equivColPerm : ColLatinSquare α ≃ (α → Equiv.Perm α) where
  toFun C := C.colEquiv
  invFun c := ⟨fun i j ↦ c j i, fun j ↦ (c j).bijective⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

lemma equivColPerm_def :
    equivColPerm (α := α) =
      ⟨fun C ↦ C.colEquiv, fun c ↦ ⟨fun i j ↦ c j i, fun j ↦ (c j).bijective⟩,
        fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩ := rfl

@[simp, grind =] lemma equivColPerm_apply (C : ColLatinSquare α) (j : α) :
    equivColPerm C j = C.colEquiv j := rfl

@[simp, grind =] lemma equivColPerm_symm_apply (c : α → Equiv.Perm α) (i j : α) :
    equivColPerm.symm c i j = c j i := rfl

end Basic

end ColLatinSquare

section ToColLatinSquare

variable {α : Type*}

/-- Forget row bijectivity to view a bundled `LatinSquare α` as a `ColLatinSquare α`. -/
def toColLatinSquare (L : LatinSquare α) : ColLatinSquare α := ⟨L, L.col_bijective⟩

lemma toColLatinSquare_def (L : LatinSquare α) : L.toColLatinSquare = ⟨L, L.col_bijective⟩ := rfl

@[simp, grind =] lemma toColLatinSquare_apply (L : LatinSquare α) (i j : α) :
    L.toColLatinSquare i j = L i j := rfl

/-- The canonical inclusion `LatinSquare.toColLatinSquare` is injective. -/
theorem toColLatinSquare_injective : Function.Injective (toColLatinSquare (α := α)) :=
  fun _ _ h ↦ ext fun i j ↦ congrFun (congrFun (congrArg ColLatinSquare.toFun h) i) j

@[simp] lemma toColLatinSquare_inj {L₁ L₂ : LatinSquare α} :
    L₁.toColLatinSquare = L₂.toColLatinSquare ↔ L₁ = L₂ := toColLatinSquare_injective.eq_iff

@[simp] lemma colEquiv_toColLatinSquare (L : LatinSquare α) (j : α) :
    L.toColLatinSquare.colEquiv j = L.colEquiv j := by ext; rfl

end ToColLatinSquare

namespace ColLatinSquare

section IsLatin

variable {α : Type*}

/-- A bundled `ColLatinSquare α` is Latin when its underlying binary table satisfies
`IsLatinSquare`. -/
def IsLatin (C : ColLatinSquare α) : Prop := IsLatinSquare C

lemma isLatin_def (C : ColLatinSquare α) : C.IsLatin = IsLatinSquare C := rfl

@[grind =] lemma isLatin_iff {C : ColLatinSquare α} : C.IsLatin ↔ IsLatinSquare C := Iff.rfl

/-- Since `C` already has bijective columns, `C.IsLatin` holds iff `IsRowLatinSquare C`. -/
theorem isLatin_iff_isRowLatinSquare {C : ColLatinSquare α} :
    C.IsLatin ↔ IsRowLatinSquare C := by
  rw [isLatin_iff, isLatinSquare_iff_isRowLatinSquare_and_isColLatinSquare]
  exact ⟨And.left, fun h ↦ ⟨h, C.col_bijective⟩⟩

/-- Every row of a column-Latin square satisfying `IsLatin` is bijective. -/
theorem IsLatin.row_bijective {C : ColLatinSquare α} (hC : C.IsLatin) (i : α) :
    Function.Bijective (C i) := (isLatin_iff_isRowLatinSquare.mp hC) i

/-- Every row of a column-Latin square satisfying `IsLatin` is injective. -/
theorem IsLatin.row_injective {C : ColLatinSquare α} (hC : C.IsLatin) (i : α) :
    Function.Injective (C i) := (hC.row_bijective i).injective

/-- On a finite carrier `α`, `C.IsLatin` holds iff every row `C i` is injective. -/
theorem isLatin_iff_row_injective [Finite α] {C : ColLatinSquare α} :
    C.IsLatin ↔ ∀ i : α, Function.Injective (C i) :=
  isLatin_iff_isRowLatinSquare.trans isRowLatinSquare_iff_injective

/-- Promote a `ColLatinSquare α` satisfying `IsLatin` to a bundled `LatinSquare α`. -/
def IsLatin.toLatinSquare {C : ColLatinSquare α} (hC : C.IsLatin) : LatinSquare α :=
  ⟨C, hC.row_bijective, C.col_bijective⟩

lemma IsLatin.toLatinSquare_def {C : ColLatinSquare α} (hC : C.IsLatin) :
    hC.toLatinSquare = ⟨C, hC.row_bijective, C.col_bijective⟩ := rfl

@[simp, grind =] lemma IsLatin.toLatinSquare_apply {C : ColLatinSquare α} (hC : C.IsLatin)
    (i j : α) : hC.toLatinSquare i j = C i j := rfl

@[simp] lemma IsLatin.toColLatinSquare_toLatinSquare {C : ColLatinSquare α} (hC : C.IsLatin) :
    hC.toLatinSquare.toColLatinSquare = C := by ext; rfl

/-- Every bundled `LatinSquare α` satisfies `ColLatinSquare.IsLatin`. -/
@[simp] theorem isLatin_toColLatinSquare (L : LatinSquare α) : L.toColLatinSquare.IsLatin :=
  L.isLatinSquare

end IsLatin

/-! ### Group structure under columnwise composition and parastrophy bridge -/

section GroupStructure

variable {α : Type*}

/-- Columnwise composition `(F * G) i j = F (G i j) j` on `ColLatinSquare α`. -/
instance instMul : Mul (ColLatinSquare α) where
  mul F G := ⟨fun i j ↦ F (G i j) j, fun j ↦ (F.col_bijective j).comp (G.col_bijective j)⟩

lemma mul_def (F G : ColLatinSquare α) :
    F * G = ⟨fun i j ↦ F (G i j) j, fun j ↦ (F.col_bijective j).comp (G.col_bijective j)⟩ := rfl

@[simp, grind =] lemma mul_apply (F G : ColLatinSquare α) (i j : α) : (F * G) i j = F (G i j) j :=
  rfl

/-- Identity column-Latin square `1` with `(1 : ColLatinSquare α) i j = i`. -/
instance instOne : One (ColLatinSquare α) where
  one := ⟨fun i _ ↦ i, fun _ ↦ Function.bijective_id⟩

lemma one_def : (1 : ColLatinSquare α) = ⟨fun i _ ↦ i, fun _ ↦ Function.bijective_id⟩ := rfl

@[simp, grind =] lemma one_apply (i j : α) : (1 : ColLatinSquare α) i j = i := rfl

/-- Columnwise inverse `F⁻¹` on `ColLatinSquare α` with `(F⁻¹) k j = (F.colEquiv j).symm k`. -/
noncomputable instance instInv : Inv (ColLatinSquare α) where
  inv F := ⟨fun k j ↦ (F.colEquiv j).symm k, fun j ↦ (F.colEquiv j).symm.bijective⟩

lemma inv_def (F : ColLatinSquare α) :
    F⁻¹ = ⟨fun k j ↦ (F.colEquiv j).symm k, fun j ↦ (F.colEquiv j).symm.bijective⟩ := rfl

lemma inv_apply_def (F : ColLatinSquare α) (k j : α) : F⁻¹ k j = (F.colEquiv j).symm k := rfl

/-- Right-cancellation identity `F (F⁻¹ k j) j = k` in column `j`. -/
@[simp, grind =] theorem apply_inv_self (F : ColLatinSquare α) (k j : α) : F (F⁻¹ k j) j = k :=
  (F.colEquiv j).apply_symm_apply k

/-- Left-cancellation identity `F⁻¹ (F i j) j = i` in column `j`. -/
@[simp, grind =] theorem inv_apply_self (F : ColLatinSquare α) (i j : α) : F⁻¹ (F i j) j = i :=
  (F.colEquiv j).symm_apply_apply i

/-- Entry characterization `F⁻¹ k j = i ↔ F i j = k` of the column inverse. -/
theorem inv_apply_eq_iff {F : ColLatinSquare α} {k j i : α} : F⁻¹ k j = i ↔ F i j = k :=
  ⟨fun h ↦ h ▸ F.apply_inv_self k j, fun h ↦ h ▸ F.inv_apply_self i j⟩

/-- Group structure on `ColLatinSquare α` under columnwise composition. -/
noncomputable instance instGroup : Group (ColLatinSquare α) where
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel F := by ext i j; exact F.inv_apply_self i j

@[simp] lemma colEquiv_one (j : α) : (1 : ColLatinSquare α).colEquiv j = 1 := by ext; rfl

@[simp] lemma colEquiv_mul (F G : ColLatinSquare α) (j : α) :
    (F * G).colEquiv j = F.colEquiv j * G.colEquiv j := by ext; rfl

@[simp] lemma colEquiv_inv (F : ColLatinSquare α) (j : α) :
    F⁻¹.colEquiv j = (F.colEquiv j)⁻¹ := by ext k; exact F.inv_apply_def k j

/-- Canonical group isomorphism `ColLatinSquare α ≃* (α → Equiv.Perm α)`. -/
noncomputable def mulEquivColPerm : ColLatinSquare α ≃* (α → Equiv.Perm α) :=
  { equivColPerm with map_mul' := fun _ _ ↦ by ext; rfl }

lemma mulEquivColPerm_def :
    mulEquivColPerm (α := α) = { equivColPerm with map_mul' := fun _ _ ↦ by ext; rfl } := rfl

@[simp, grind =] lemma mulEquivColPerm_apply (C : ColLatinSquare α) (j : α) :
    mulEquivColPerm C j = C.colEquiv j := rfl

@[simp, grind =] lemma mulEquivColPerm_symm_apply (c : α → Equiv.Perm α) (i j : α) :
    mulEquivColPerm.symm c i j = c j i := rfl

@[simp] lemma coe_mulEquivColPerm :
    (mulEquivColPerm (α := α) : ColLatinSquare α ≃ (α → Equiv.Perm α)) = equivColPerm := rfl

/-- For `L : LatinSquare α`, the column inverse `(L.toColLatinSquare)⁻¹` equals `L.rdiv`. -/
@[simp, grind =] theorem inv_toColLatinSquare_apply (L : LatinSquare α) (z j : α) :
    (L.toColLatinSquare)⁻¹ z j = L.rdiv z j := by
  rw [inv_apply_eq_iff, LatinSquare.toColLatinSquare_apply, L.apply_rdiv]

/-- For `L : LatinSquare α`, `(L.toColLatinSquare)⁻¹` is the `(0 2)`-parastrophe of `L`. -/
theorem inv_toColLatinSquare (L : LatinSquare α) :
    (L.toColLatinSquare)⁻¹ = (L.parastrophy (Equiv.swap 0 2)).toColLatinSquare := by
  ext z j
  rw [inv_toColLatinSquare_apply, LatinSquare.toColLatinSquare_apply,
    LatinSquare.parastrophy_swap_zero_two_apply]

/-- If `C : ColLatinSquare α` is Latin, then its column inverse `C⁻¹` is also Latin. -/
theorem IsLatin.inv {C : ColLatinSquare α} (hC : C.IsLatin) : C⁻¹.IsLatin := by
  rw [isLatin_iff_isRowLatinSquare, isRowLatinSquare_iff]
  intro k
  rw [Function.bijective_iff_existsUnique]
  intro i
  obtain ⟨j, hj, huniq⟩ := (hC.row_bijective i).existsUnique k
  exact ⟨j, inv_apply_eq_iff.mpr hj, fun j' hj' ↦ huniq j' (inv_apply_eq_iff.mp hj')⟩

/-- The column inverse `C⁻¹` is a Latin square if and only if `C` is a Latin square. -/
@[simp] theorem isLatin_inv_iff {C : ColLatinSquare α} : C⁻¹.IsLatin ↔ C.IsLatin :=
  ⟨fun h ↦ inv_inv C ▸ h.inv, IsLatin.inv⟩

/-- On any nontrivial carrier `α`, the identity `1 : ColLatinSquare α` is not Latin. -/
theorem not_isLatin_one [Nontrivial α] : ¬ (1 : ColLatinSquare α).IsLatin := by
  intro h
  obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne α
  exact hj (h.row_injective j₁ ((one_apply j₁ j₁).trans (one_apply j₁ j₂).symm))

end GroupStructure

/-! ### Orthogonality and transversal representation pairs (TRPs) -/

section OrthogonalityAndTRP

variable {ι α : Type*}

/-- Row `i` of `A` represents a generalized transversal of `B` when `A i` never agrees with the
same row `B i'` at two distinct columns `j ≠ j'`. -/
def IsTransversalRepRow (A B : ColLatinSquare α) (i : α) : Prop :=
  ∀ i' j j' : α, A i j = B i' j → A i j' = B i' j' → j = j'

lemma isTransversalRepRow_def (A B : ColLatinSquare α) (i : α) :
    A.IsTransversalRepRow B i = ∀ i' j j' : α, A i j = B i' j → A i j' = B i' j' → j = j' := rfl

@[grind =] lemma isTransversalRepRow_iff {A B : ColLatinSquare α} {i : α} :
    A.IsTransversalRepRow B i ↔ ∀ i' j j' : α, A i j = B i' j → A i j' = B i' j' → j = j' :=
  Iff.rfl

/-- Two column-Latin squares `(A, B)` form a transversal representation pair (TRP) when every row
of `A` represents a generalized transversal of `B`. -/
def IsTRP (A B : ColLatinSquare α) : Prop :=
  ∀ i i' j j' : α, A i j = B i' j → A i j' = B i' j' → j = j'

lemma isTRP_def (A B : ColLatinSquare α) :
    A.IsTRP B = ∀ i i' j j' : α, A i j = B i' j → A i j' = B i' j' → j = j' := rfl

@[grind =] lemma isTRP_iff {A B : ColLatinSquare α} :
    A.IsTRP B ↔ ∀ i i' j j' : α, A i j = B i' j → A i j' = B i' j' → j = j' := Iff.rfl

/-- `A.IsTRP B` holds iff every row `i` of `A` satisfies `A.IsTransversalRepRow B i`. -/
theorem isTRP_iff_forall_isTransversalRepRow {A B : ColLatinSquare α} :
    A.IsTRP B ↔ ∀ i : α, A.IsTransversalRepRow B i := Iff.rfl

/-- The transversal representation pair relation `IsTRP` is symmetric. -/
theorem IsTRP.symm {A B : ColLatinSquare α} (h : A.IsTRP B) : B.IsTRP A :=
  fun i i' j j' h1 h2 ↦ h i' i j j' h1.symm h2.symm

/-- Symmetry equivalence for `ColLatinSquare.IsTRP`. -/
theorem isTRP_comm {A B : ColLatinSquare α} : A.IsTRP B ↔ B.IsTRP A := ⟨IsTRP.symm, IsTRP.symm⟩

/-- On any nontrivial carrier `α`, no column-Latin square forms a TRP with itself. -/
theorem not_isTRP_self [Nontrivial α] (C : ColLatinSquare α) : ¬ C.IsTRP C := by
  intro h
  obtain ⟨j, j', hjj'⟩ := exists_pair_ne α
  exact hjj' (h j j j j' rfl rfl)

/-- An `ι`-indexed family `C` consists of mutual TRPs when `(C s).IsTRP (C t)` for all `s ≠ t`. -/
def AreMutualTRP (C : ι → ColLatinSquare α) : Prop := Pairwise (fun s t ↦ (C s).IsTRP (C t))

lemma areMutualTRP_def (C : ι → ColLatinSquare α) :
    AreMutualTRP C = Pairwise (fun s t ↦ (C s).IsTRP (C t)) := rfl

@[grind =] lemma areMutualTRP_iff {C : ι → ColLatinSquare α} :
    AreMutualTRP C ↔ ∀ ⦃s t⦄, s ≠ t → (C s).IsTRP (C t) := Iff.rfl

/-- Two bundled column-Latin squares `A, B` are orthogonal when `(i, j) ↦ (A i j, B i j)` is a
bijection on `α × α`. -/
def Orthogonal (A B : ColLatinSquare α) : Prop := AreOrthogonalArrays A B

lemma orthogonal_def (A B : ColLatinSquare α) : A.Orthogonal B = AreOrthogonalArrays A B := rfl

@[grind =] lemma orthogonal_iff {A B : ColLatinSquare α} :
    A.Orthogonal B ↔ Function.Bijective (fun p : α × α ↦ (A p.1 p.2, B p.1 p.2)) :=
  areOrthogonalArrays_iff

/-- On a finite carrier `α`, `A.Orthogonal B` holds iff the superposition map is injective. -/
theorem orthogonal_iff_injective [Finite α] {A B : ColLatinSquare α} :
    A.Orthogonal B ↔ Function.Injective (fun p : α × α ↦ (A p.1 p.2, B p.1 p.2)) :=
  areOrthogonalArrays_iff_injective

/-- On a finite carrier `α`, `A.Orthogonal B` holds iff the superposition map is surjective. -/
theorem orthogonal_iff_surjective [Finite α] {A B : ColLatinSquare α} :
    A.Orthogonal B ↔ Function.Surjective (fun p : α × α ↦ (A p.1 p.2, B p.1 p.2)) :=
  areOrthogonalArrays_iff_surjective

/-- Orthogonality of column-Latin squares is symmetric. -/
theorem Orthogonal.symm {A B : ColLatinSquare α} (h : A.Orthogonal B) : B.Orthogonal A :=
  AreOrthogonalArrays.symm h

/-- Symmetry equivalence for `ColLatinSquare.Orthogonal`. -/
theorem orthogonal_comm {A B : ColLatinSquare α} : A.Orthogonal B ↔ B.Orthogonal A :=
  areOrthogonalArrays_comm

/-- On a nontrivial carrier `α`, no column-Latin square is orthogonal to itself. -/
theorem not_orthogonal_self [Nontrivial α] (C : ColLatinSquare α) : ¬ C.Orthogonal C :=
  not_areOrthogonalArrays_self C

/-- Bundled `LatinSquare`s are orthogonal in `ColLatinSquare α` iff so in `LatinSquare α`. -/
@[simp] theorem orthogonal_toColLatinSquare_iff {L₁ L₂ : LatinSquare α} :
    L₁.toColLatinSquare.Orthogonal L₂.toColLatinSquare ↔ L₁.Orthogonal L₂ := by
  rw [orthogonal_iff, LatinSquare.orthogonal_iff]; rfl

/-- An `ι`-indexed family `C` is mutually orthogonal when `(C s).Orthogonal (C t)` for `s ≠ t`. -/
def AreMutuallyOrthogonal (C : ι → ColLatinSquare α) : Prop :=
  Pairwise (fun s t ↦ (C s).Orthogonal (C t))

lemma areMutuallyOrthogonal_def (C : ι → ColLatinSquare α) :
    AreMutuallyOrthogonal C = Pairwise (fun s t ↦ (C s).Orthogonal (C t)) := rfl

@[grind =] lemma areMutuallyOrthogonal_iff {C : ι → ColLatinSquare α} :
    AreMutuallyOrthogonal C ↔ ∀ ⦃s t⦄, s ≠ t → (C s).Orthogonal (C t) := Iff.rfl

/-- Viewing an `ι`-indexed family of `LatinSquare`s in `ColLatinSquare α` preserves mutual
orthogonality. -/
theorem areMutuallyOrthogonal_toColLatinSquare_iff {L : ι → LatinSquare α} :
    AreMutuallyOrthogonal (fun t ↦ (L t).toColLatinSquare) ↔ LatinSquare.AreMutuallyOrthogonal L :=
  forall₃_congr fun _ _ _ ↦ orthogonal_toColLatinSquare_iff

/-- On an arbitrary carrier `α`, the four-quantifier column-equality condition
`A i j = A i' j' → B i j = B i' j' → j = j'` is equivalent to injectivity of
`(i, j) ↦ (A i j, B i j)`. -/
theorem col_eq_forall_iff_injective {A B : ColLatinSquare α} :
    (∀ i i' j j' : α, A i j = A i' j' → B i j = B i' j' → j = j') ↔
      Function.Injective (fun p : α × α ↦ (A p.1 p.2, B p.1 p.2)) := by
  refine ⟨fun h ⟨i, j⟩ ⟨i', j'⟩ hp ↦ ?_, fun hinj i i' j j' hA hB ↦ ?_⟩
  · obtain ⟨hA, hB⟩ := Prod.mk.inj hp
    have hj : j = j' := h i i' j j' hA hB
    subst hj
    exact Prod.ext (A.col_injective j hA) rfl
  · exact (Prod.mk.inj (hinj (Prod.ext hA hB))).2

/-- On a finite carrier `α`, `A.Orthogonal B` holds iff `A i j = A i' j'` and `B i j = B i' j'`
imply `j = j'` for all `i, i', j, j' : α`. -/
theorem orthogonal_iff_col_eq [Finite α] {A B : ColLatinSquare α} :
    A.Orthogonal B ↔ ∀ i i' j j' : α, A i j = A i' j' → B i j = B i' j' → j = j' :=
  orthogonal_iff_injective.trans col_eq_forall_iff_injective.symm

end OrthogonalityAndTRP

/-! ### Composition laws, Mann's criterion, and single-pair TRP duality -/

section CompositionAndDuality

variable {ι α : Type*}

/-- On an arbitrary carrier `α`, `C.Orthogonal 1` holds if and only if `C` is a Latin square. -/
@[simp] theorem orthogonal_one_right {C : ColLatinSquare α} : C.Orthogonal 1 ↔ C.IsLatin := by
  rw [orthogonal_iff, isLatin_iff_isRowLatinSquare, isRowLatinSquare_iff]
  refine ⟨fun hbij i ↦ ?_, fun hrow ↦ ?_⟩
  · rw [Function.bijective_iff_existsUnique]
    intro u
    obtain ⟨⟨i₀, j₀⟩, hp, huniq⟩ := hbij.existsUnique (u, i)
    obtain ⟨hCu, hi₀⟩ := Prod.mk.inj hp
    dsimp only [one_apply] at hi₀; subst hi₀
    exact ⟨j₀, hCu, fun j' hj' ↦ (Prod.mk.inj (huniq (i₀, j') (Prod.ext hj' rfl))).2⟩
  · let L : LatinSquare α := ⟨C, hrow, C.col_bijective⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (q.2, L.ldiv q.2 q.1), ?_, ?_⟩
    · rintro ⟨i, j⟩; exact Prod.ext rfl (L.ldiv_apply i j)
    · rintro ⟨u, i⟩; exact Prod.ext (L.apply_ldiv i u) rfl

/-- On an arbitrary carrier `α`, `(1 : ColLatinSquare α).Orthogonal C` holds iff `C.IsLatin`. -/
@[simp] theorem one_orthogonal_iff {C : ColLatinSquare α} :
    (1 : ColLatinSquare α).Orthogonal C ↔ C.IsLatin :=
  orthogonal_comm.trans orthogonal_one_right

/-- Right multiplication in `ColLatinSquare α` preserves orthogonality on any carrier `α`. -/
theorem Orthogonal.mul_right {C₁ C₂ : ColLatinSquare α} (h : C₁.Orthogonal C₂)
    (G : ColLatinSquare α) : (C₁ * G).Orthogonal (C₂ * G) := by
  rw [orthogonal_iff] at h ⊢
  let γ : α × α ≃ α × α :=
    { toFun := fun p ↦ (G p.1 p.2, p.2)
      invFun := fun q ↦ (G⁻¹ q.1 q.2, q.2)
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (G.inv_apply_self i j) rfl
      right_inv := fun ⟨k, j⟩ ↦ Prod.ext (G.apply_inv_self k j) rfl }
  have hcomp :
      (fun p : α × α ↦ ((C₁ * G) p.1 p.2, (C₂ * G) p.1 p.2)) =
        (fun q : α × α ↦ (C₁ q.1 q.2, C₂ q.1 q.2)) ∘ γ := rfl
  rw [hcomp]
  exact h.comp γ.bijective

/-- Right multiplication by `G : ColLatinSquare α` preserves and reflects orthogonality. -/
@[simp] theorem orthogonal_mul_right_iff {C₁ C₂ : ColLatinSquare α} (G : ColLatinSquare α) :
    (C₁ * G).Orthogonal (C₂ * G) ↔ C₁.Orthogonal C₂ :=
  ⟨fun h ↦ by simpa using h.mul_right G⁻¹, fun h ↦ h.mul_right G⟩

/-- Right multiplication by `G : ColLatinSquare α` preserves mutually orthogonal families. -/
theorem AreMutuallyOrthogonal.mul_right {C : ι → ColLatinSquare α} (h : AreMutuallyOrthogonal C)
    (G : ColLatinSquare α) : AreMutuallyOrthogonal (fun t ↦ C t * G) :=
  fun _ _ hst ↦ (h hst).mul_right G

/-- Right multiplication by `G : ColLatinSquare α` preserves and reflects mutual orthogonality. -/
theorem areMutuallyOrthogonal_mul_right_iff {C : ι → ColLatinSquare α} (G : ColLatinSquare α) :
    AreMutuallyOrthogonal (fun t ↦ C t * G) ↔ AreMutuallyOrthogonal C :=
  forall₃_congr fun _ _ _ ↦ orthogonal_mul_right_iff G

/-- Mann's product-inverse criterion on an arbitrary carrier `α`: `(F * C⁻¹).IsLatin` holds iff
`C.Orthogonal F`. -/
theorem isLatin_mul_inv_iff_orthogonal {C F : ColLatinSquare α} :
    (F * C⁻¹).IsLatin ↔ C.Orthogonal F := by
  rw [← orthogonal_one_right, ← orthogonal_mul_right_iff C, inv_mul_cancel_right, one_mul,
    orthogonal_comm]

/-- Mann's theorem on an arbitrary carrier `α`: `C.Orthogonal F` holds iff `Z * C = F` for some
Latin square `Z : ColLatinSquare α`. -/
theorem orthogonal_iff_exists_isLatin_mul {C F : ColLatinSquare α} :
    C.Orthogonal F ↔ ∃ Z : ColLatinSquare α, Z.IsLatin ∧ Z * C = F :=
  ⟨fun h ↦ ⟨F * C⁻¹, isLatin_mul_inv_iff_orthogonal.mpr h, inv_mul_cancel_right F C⟩,
    fun ⟨Z, hZ, hZC⟩ ↦ isLatin_mul_inv_iff_orthogonal.mp (by rwa [← hZC, mul_inv_cancel_right])⟩

/-- If `C : ColLatinSquare α` is Latin, then `(G, G * C)` is a TRP for every `G` on any `α`. -/
theorem IsLatin.isTRP_mul_right {C : ColLatinSquare α} (hC : C.IsLatin) (G : ColLatinSquare α) :
    G.IsTRP (G * C) := fun _ i' j j' hj hj' ↦
  hC.row_injective i' ((G.col_injective j hj.symm).trans (G.col_injective j' hj'))

/-- Strengthened Mann theorem: if `C.Orthogonal F` and `C.IsLatin`, then `Z = F * C⁻¹` satisfies
`Z.IsLatin` and `Z.IsTRP F`. -/
theorem Orthogonal.isLatin_and_isTRP_mul_inv {C F : ColLatinSquare α} (hCF : C.Orthogonal F)
    (hC : C.IsLatin) : (F * C⁻¹).IsLatin ∧ (F * C⁻¹).IsTRP F := by
  refine ⟨isLatin_mul_inv_iff_orthogonal.mpr hCF, ?_⟩
  have htrp := hC.isTRP_mul_right (F * C⁻¹)
  rwa [inv_mul_cancel_right] at htrp

/-- On an arbitrary carrier `α`, `C.IsTRP 1` holds iff every row `C i` is injective. -/
theorem isTRP_one_right_iff_row_injective {C : ColLatinSquare α} :
    C.IsTRP 1 ↔ ∀ i : α, Function.Injective (C i) := by
  refine ⟨fun h i j j' hij ↦ h i (C i j) j j' rfl hij.symm, fun hinj i i' j j' hj hj' ↦ ?_⟩
  rw [one_apply] at hj hj'; exact hinj i (hj.trans hj'.symm)

/-- On an arbitrary carrier `α`, every Latin square `C : ColLatinSquare α` satisfies `C.IsTRP 1`. -/
theorem IsLatin.isTRP_one_right {C : ColLatinSquare α} (hC : C.IsLatin) : C.IsTRP 1 :=
  isTRP_one_right_iff_row_injective.mpr hC.row_injective

/-- On a finite carrier `α`, `C.IsTRP 1` holds if and only if `C` is a Latin square. -/
@[simp] theorem isTRP_one_right [Finite α] {C : ColLatinSquare α} : C.IsTRP 1 ↔ C.IsLatin :=
  isTRP_one_right_iff_row_injective.trans isLatin_iff_row_injective.symm

/-- On a finite carrier `α`, `(1 : ColLatinSquare α).IsTRP C` holds iff `C.IsLatin`. -/
@[simp] theorem one_isTRP_iff [Finite α] {C : ColLatinSquare α} :
    (1 : ColLatinSquare α).IsTRP C ↔ C.IsLatin :=
  isTRP_comm.trans isTRP_one_right

/-- Left multiplication in `ColLatinSquare α` preserves `IsTRP` on any carrier `α`. -/
theorem IsTRP.mul_left {C₁ C₂ : ColLatinSquare α} (h : C₁.IsTRP C₂) (G : ColLatinSquare α) :
    (G * C₁).IsTRP (G * C₂) :=
  fun i i' j j' hj hj' ↦ h i i' j j' (G.col_injective j hj) (G.col_injective j' hj')

/-- Left multiplication by `G : ColLatinSquare α` preserves and reflects `IsTRP`. -/
@[simp] theorem isTRP_mul_left_iff {C₁ C₂ : ColLatinSquare α} (G : ColLatinSquare α) :
    (G * C₁).IsTRP (G * C₂) ↔ C₁.IsTRP C₂ :=
  ⟨fun h ↦ by simpa using h.mul_left G⁻¹, fun h ↦ h.mul_left G⟩

/-- Left multiplication by `G : ColLatinSquare α` preserves mutual TRP families. -/
theorem AreMutualTRP.mul_left {C : ι → ColLatinSquare α} (h : AreMutualTRP C)
    (G : ColLatinSquare α) : AreMutualTRP (fun t ↦ G * C t) :=
  fun _ _ hst ↦ (h hst).mul_left G

/-- Left multiplication by `G : ColLatinSquare α` preserves and reflects `AreMutualTRP`. -/
theorem areMutualTRP_mul_left_iff {C : ι → ColLatinSquare α} (G : ColLatinSquare α) :
    AreMutualTRP (fun t ↦ G * C t) ↔ AreMutualTRP C :=
  forall₃_congr fun _ _ _ ↦ isTRP_mul_left_iff G

/-- On an arbitrary carrier `α`, `∀ i i', ∃! j, C i j = F i' j` is equivalent to
`(C⁻¹ * F).IsLatin`. -/
theorem existsUnique_col_iff_isLatin_inv_mul {C F : ColLatinSquare α} :
    (∀ i i' : α, ∃! j : α, C i j = F i' j) ↔ (C⁻¹ * F).IsLatin := by
  have heq : ∀ i i' j : α, (C i j = F i' j) ↔ (C⁻¹ * F) i' j = i := fun i i' j ↦ by
    rw [mul_apply, inv_apply_eq_iff, eq_comm]
  simp_rw [heq, isLatin_iff_isRowLatinSquare, isRowLatinSquare_iff,
    Function.bijective_iff_existsUnique]
  exact ⟨fun h i' i ↦ h i i', fun h i i' ↦ h i' i⟩

/-- Dual inverse-product TRP criterion on a finite carrier `α`: `(C⁻¹ * F).IsLatin ↔ C.IsTRP F`. -/
theorem isLatin_inv_mul_iff_isTRP [Finite α] {C F : ColLatinSquare α} :
    (C⁻¹ * F).IsLatin ↔ C.IsTRP F := by
  rw [← one_isTRP_iff, ← isTRP_mul_left_iff C, mul_inv_cancel_left, mul_one]

/-- On a finite carrier `α`, `C.IsTRP F` holds iff `∀ i i', ∃! j, C i j = F i' j`. -/
theorem isTRP_iff_existsUnique_col [Finite α] {C F : ColLatinSquare α} :
    C.IsTRP F ↔ ∀ i i' : α, ∃! j : α, C i j = F i' j :=
  isLatin_inv_mul_iff_isTRP.symm.trans existsUnique_col_iff_isLatin_inv_mul.symm

/-- Dual factorization theorem for TRPs on a finite carrier `α`: `C.IsTRP F` holds iff `C * Z = F`
for some Latin square `Z : ColLatinSquare α`. -/
theorem isTRP_iff_exists_isLatin_mul [Finite α] {C F : ColLatinSquare α} :
    C.IsTRP F ↔ ∃ Z : ColLatinSquare α, Z.IsLatin ∧ C * Z = F :=
  ⟨fun h ↦ ⟨C⁻¹ * F, isLatin_inv_mul_iff_isTRP.mpr h, mul_inv_cancel_left C F⟩,
    fun ⟨Z, hZ, hCZ⟩ ↦ isLatin_inv_mul_iff_isTRP.mp (by rwa [← hCZ, inv_mul_cancel_left])⟩

/-- If `C : ColLatinSquare α` is Latin, then `Z.Orthogonal (C * Z)` holds for every `Z` on any `α`.
-/
theorem IsLatin.orthogonal_of_mul {C : ColLatinSquare α} (hC : C.IsLatin) (Z : ColLatinSquare α) :
    Z.Orthogonal (C * Z) := by simpa using (one_orthogonal_iff.mpr hC).mul_right Z

/-- Strengthened dual TRP factorization on a finite carrier `α`: if `C.IsTRP F` and `C.IsLatin`,
then `Z = C⁻¹ * F` satisfies `Z.IsLatin` and `Z.Orthogonal F`. -/
theorem IsTRP.isLatin_and_orthogonal_inv_mul [Finite α] {C F : ColLatinSquare α}
    (hCF : C.IsTRP F) (hC : C.IsLatin) : (C⁻¹ * F).IsLatin ∧ (C⁻¹ * F).Orthogonal F := by
  refine ⟨isLatin_inv_mul_iff_isTRP.mpr hCF, ?_⟩
  have horth := hC.orthogonal_of_mul (C⁻¹ * F)
  rwa [mul_inv_cancel_left] at horth

/-- On a finite carrier `α`, bundled Latin squares `L₁, L₂` form a TRP in `ColLatinSquare α` iff
for every `i : α`, `j ↦ L₂.rdiv (L₁ i j) j` is a transversal of `L₂.transpose`. -/
theorem isTRP_toColLatinSquare_iff_isTransversal_transpose [Finite α] {L₁ L₂ : LatinSquare α} :
    L₁.toColLatinSquare.IsTRP L₂.toColLatinSquare ↔
      ∀ i : α, L₂.transpose.IsTransversal (fun j ↦ L₂.rdiv (L₁ i j) j) := by
  rw [← isLatin_inv_mul_iff_isTRP, ← isLatin_inv_iff, mul_inv_rev, inv_inv,
    isLatin_iff_isRowLatinSquare, isRowLatinSquare_iff]
  refine forall_congr' fun i ↦ ?_
  have hfun : ((L₂.toColLatinSquare)⁻¹ * L₁.toColLatinSquare) i = fun j ↦ L₂.rdiv (L₁ i j) j := by
    ext j; rw [mul_apply, inv_toColLatinSquare_apply, LatinSquare.toColLatinSquare_apply]
  have hdiag : (fun j ↦ L₂.transpose j (L₂.rdiv (L₁ i j) j)) = L₁ i := by
    ext j; rw [LatinSquare.transpose_apply, L₂.apply_rdiv]
  rw [hfun, LatinSquare.isTransversal_iff, hdiag]
  exact ⟨fun h ↦ ⟨h, L₁.row_bijective i⟩, And.left⟩

/-- Sharpness of `[Finite α]` in `isTRP_one_right` and `isTRP_iff_exists_isLatin_mul`: on `ℤ`,
`C(i, j) = i + 2 * j` satisfies `C.IsTRP 1`, yet `¬ C.IsLatin` and `C * Z = 1` has no Latin
solution `Z`. -/
theorem exists_isTRP_one_right_and_not_isLatin_int :
    ∃ C : ColLatinSquare ℤ,
      C.IsTRP 1 ∧ ¬ C.IsLatin ∧ ¬ ∃ Z : ColLatinSquare ℤ, Z.IsLatin ∧ C * Z = 1 := by
  let C : ColLatinSquare ℤ := ⟨fun i j ↦ i + 2 * j, fun j ↦ (Equiv.addRight (2 * j)).bijective⟩
  have htrp : C.IsTRP 1 := isTRP_one_right_iff_row_injective.mpr fun i j₁ j₂ hj ↦ by
    have h2 : 2 * j₁ = 2 * j₂ := add_left_cancel hj; omega
  have hnot_lat : ¬ C.IsLatin := fun hlat ↦ by
    obtain ⟨j, hj⟩ := (hlat.row_bijective 0).surjective 1
    change (0 : ℤ) + 2 * j = 1 at hj; omega
  refine ⟨C, htrp, hnot_lat, fun ⟨Z, hZ, hCZ⟩ ↦ ?_⟩
  exact hnot_lat (isLatin_inv_iff.mp (eq_inv_of_mul_eq_one_right hCZ ▸ hZ))

end CompositionAndDuality

/-! ### Mutual family duality and `Fin 3` sharpness counterexamples -/

section MutualFamilyDuality

variable {ι α : Type*}

/-- Rooted transformation mapping `C : ι → ColLatinSquare α` (at base `i₀ : ι`) to `C i₀` at
`t = i₀` and `C i₀ * (C t)⁻¹` for `t ≠ i₀`. -/
noncomputable def toMutualTRPFamily (C : ι → ColLatinSquare α) (i₀ : ι) (t : ι) :
    ColLatinSquare α := by
  classical exact if t = i₀ then C i₀ else C i₀ * (C t)⁻¹

lemma toMutualTRPFamily_def (C : ι → ColLatinSquare α) (i₀ t : ι) :
    toMutualTRPFamily C i₀ t =
      @ite _ (t = i₀) (Classical.propDecidable _) (C i₀) (C i₀ * (C t)⁻¹) := rfl

@[simp] lemma toMutualTRPFamily_self (C : ι → ColLatinSquare α) (i₀ : ι) :
    toMutualTRPFamily C i₀ i₀ = C i₀ := by simp [toMutualTRPFamily_def]

lemma toMutualTRPFamily_of_ne (C : ι → ColLatinSquare α) {i₀ t : ι} (ht : t ≠ i₀) :
    toMutualTRPFamily C i₀ t = C i₀ * (C t)⁻¹ := by simp [toMutualTRPFamily_def, ht]

/-- Dual rooted transformation mapping `C : ι → ColLatinSquare α` (at base `i₀ : ι`) to `C i₀` at
`t = i₀` and `(C t)⁻¹ * C i₀` for `t ≠ i₀`. -/
noncomputable def toMutuallyOrthogonalFamily (C : ι → ColLatinSquare α) (i₀ : ι) (t : ι) :
    ColLatinSquare α := by
  classical exact if t = i₀ then C i₀ else (C t)⁻¹ * C i₀

lemma toMutuallyOrthogonalFamily_def (C : ι → ColLatinSquare α) (i₀ t : ι) :
    toMutuallyOrthogonalFamily C i₀ t =
      @ite _ (t = i₀) (Classical.propDecidable _) (C i₀) ((C t)⁻¹ * C i₀) := rfl

@[simp] lemma toMutuallyOrthogonalFamily_self (C : ι → ColLatinSquare α) (i₀ : ι) :
    toMutuallyOrthogonalFamily C i₀ i₀ = C i₀ := by simp [toMutuallyOrthogonalFamily_def]

lemma toMutuallyOrthogonalFamily_of_ne (C : ι → ColLatinSquare α) {i₀ t : ι} (ht : t ≠ i₀) :
    toMutuallyOrthogonalFamily C i₀ t = (C t)⁻¹ * C i₀ := by
  simp [toMutuallyOrthogonalFamily_def, ht]

/-- `toMutuallyOrthogonalFamily · i₀` is a left inverse to `toMutualTRPFamily · i₀`. -/
@[simp] theorem toMutuallyOrthogonalFamily_toMutualTRPFamily (C : ι → ColLatinSquare α) (i₀ : ι) :
    toMutuallyOrthogonalFamily (toMutualTRPFamily C i₀) i₀ = C := by
  ext t i j; by_cases ht : t = i₀
  · subst ht; rw [toMutuallyOrthogonalFamily_self, toMutualTRPFamily_self]
  · rw [toMutuallyOrthogonalFamily_of_ne _ ht, toMutualTRPFamily_self,
      toMutualTRPFamily_of_ne _ ht, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- `toMutualTRPFamily · i₀` is a left inverse to `toMutuallyOrthogonalFamily · i₀`. -/
@[simp] theorem toMutualTRPFamily_toMutuallyOrthogonalFamily (C : ι → ColLatinSquare α) (i₀ : ι) :
    toMutualTRPFamily (toMutuallyOrthogonalFamily C i₀) i₀ = C := by
  ext t i j; by_cases ht : t = i₀
  · subst ht; rw [toMutualTRPFamily_self, toMutuallyOrthogonalFamily_self]
  · rw [toMutualTRPFamily_of_ne _ ht, toMutuallyOrthogonalFamily_self,
      toMutuallyOrthogonalFamily_of_ne _ ht, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- If `C` is mutually orthogonal, then `toMutualTRPFamily C i₀ t` is Latin for every `t ≠ i₀`. -/
theorem AreMutuallyOrthogonal.isLatin_toMutualTRPFamily_of_ne {C : ι → ColLatinSquare α}
    (horth : AreMutuallyOrthogonal C) {i₀ t : ι} (ht : t ≠ i₀) :
    (toMutualTRPFamily C i₀ t).IsLatin := by
  rw [toMutualTRPFamily_of_ne C ht]; exact isLatin_mul_inv_iff_orthogonal.mpr (horth ht)

/-- If `C` is mutually orthogonal, any two distinct non-base members (`t, s ≠ i₀`, `t ≠ s`) of
`toMutualTRPFamily C i₀` form a TRP without any `IsLatin` assumption on `C`. -/
theorem AreMutuallyOrthogonal.isTRP_toMutualTRPFamily_of_ne {C : ι → ColLatinSquare α}
    (horth : AreMutuallyOrthogonal C) {i₀ t s : ι} (ht : t ≠ i₀) (hs : s ≠ i₀) (hts : t ≠ s) :
    (toMutualTRPFamily C i₀ t).IsTRP (toMutualTRPFamily C i₀ s) := by
  rw [toMutualTRPFamily_of_ne C ht, toMutualTRPFamily_of_ne C hs]
  have htrp := (isLatin_mul_inv_iff_orthogonal.mpr (horth hts.symm)).isTRP_mul_right
    (C i₀ * (C t)⁻¹)
  rwa [← mul_assoc, inv_mul_cancel_right] at htrp

/-- On an arbitrary carrier `α`, if `C` is mutually orthogonal and `(C t).IsLatin` holds for all
`t ≠ i₀`, then `toMutualTRPFamily C i₀` consists of mutual TRPs. -/
theorem AreMutuallyOrthogonal.areMutualTRP_toMutualTRPFamily {C : ι → ColLatinSquare α}
    (horth : AreMutuallyOrthogonal C) (i₀ : ι) (hlat : ∀ t, t ≠ i₀ → (C t).IsLatin) :
    AreMutualTRP (toMutualTRPFamily C i₀) := by
  intro t s hts; by_cases ht : t = i₀
  · subst ht; rw [toMutualTRPFamily_self, toMutualTRPFamily_of_ne C hts.symm]
    exact (hlat s hts.symm).inv.isTRP_mul_right (C t)
  · by_cases hs : s = i₀
    · subst hs; rw [toMutualTRPFamily_self, toMutualTRPFamily_of_ne C ht]
      exact ((hlat t ht).inv.isTRP_mul_right (C s)).symm
    · exact horth.isTRP_toMutualTRPFamily_of_ne ht hs hts

/-- On a finite carrier `α`, for any mutually orthogonal family `C`, `toMutualTRPFamily C i₀`
consists of mutual TRPs iff `(C t).IsLatin` holds for every `t ≠ i₀`. -/
theorem AreMutuallyOrthogonal.areMutualTRP_toMutualTRPFamily_iff [Finite α]
    {C : ι → ColLatinSquare α} (horth : AreMutuallyOrthogonal C) (i₀ : ι) :
    AreMutualTRP (toMutualTRPFamily C i₀) ↔ ∀ t, t ≠ i₀ → (C t).IsLatin := by
  refine ⟨fun htrp t ht ↦ ?_, horth.areMutualTRP_toMutualTRPFamily i₀⟩
  have hbase : (toMutualTRPFamily C i₀ i₀).IsTRP (toMutualTRPFamily C i₀ t) := htrp ht.symm
  rw [toMutualTRPFamily_self, toMutualTRPFamily_of_ne C ht] at hbase
  have h1 : (1 : ColLatinSquare α).IsTRP (C t)⁻¹ := by simpa using hbase.mul_left (C i₀)⁻¹
  exact isLatin_inv_iff.mp (one_isTRP_iff.mp h1)

/-- On a finite carrier `α`, if `C` consists of mutual TRPs, `toMutuallyOrthogonalFamily C i₀ t`
is Latin for every `t ≠ i₀`. -/
theorem AreMutualTRP.isLatin_toMutuallyOrthogonalFamily_of_ne [Finite α]
    {C : ι → ColLatinSquare α} (htrp : AreMutualTRP C) {i₀ t : ι} (ht : t ≠ i₀) :
    (toMutuallyOrthogonalFamily C i₀ t).IsLatin := by
  rw [toMutuallyOrthogonalFamily_of_ne C ht]; exact isLatin_inv_mul_iff_isTRP.mpr (htrp ht)

/-- On a finite carrier `α`, if `C` consists of mutual TRPs, any two distinct non-base members
(`t, s ≠ i₀`, `t ≠ s`) of `toMutuallyOrthogonalFamily C i₀` are orthogonal without any `IsLatin`
assumption on `C`. -/
theorem AreMutualTRP.orthogonal_toMutuallyOrthogonalFamily_of_ne [Finite α]
    {C : ι → ColLatinSquare α} (htrp : AreMutualTRP C) {i₀ t s : ι} (ht : t ≠ i₀) (hs : s ≠ i₀)
    (hts : t ≠ s) :
    (toMutuallyOrthogonalFamily C i₀ t).Orthogonal (toMutuallyOrthogonalFamily C i₀ s) := by
  rw [toMutuallyOrthogonalFamily_of_ne C ht, toMutuallyOrthogonalFamily_of_ne C hs]
  have horth := (isLatin_inv_mul_iff_isTRP.mpr (htrp hts.symm)).orthogonal_of_mul ((C t)⁻¹ * C i₀)
  rwa [← mul_assoc, mul_inv_cancel_right] at horth

/-- On an arbitrary carrier `α`, `(C i₀).Orthogonal ((C t)⁻¹ * C i₀)` holds iff `(C t).IsLatin`. -/
theorem orthogonal_inv_mul_self_iff_isLatin {C : ι → ColLatinSquare α} (i₀ t : ι) :
    (C i₀).Orthogonal ((C t)⁻¹ * C i₀) ↔ (C t).IsLatin := by
  rw [orthogonal_comm, ← isLatin_mul_inv_iff_orthogonal, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- On a finite carrier `α`, if `C` consists of mutual TRPs and `(C t).IsLatin` holds for all
`t ≠ i₀`, then `toMutuallyOrthogonalFamily C i₀` is mutually orthogonal. -/
theorem AreMutualTRP.areMutuallyOrthogonal_toMutuallyOrthogonalFamily [Finite α]
    {C : ι → ColLatinSquare α} (htrp : AreMutualTRP C) (i₀ : ι)
    (hlat : ∀ t, t ≠ i₀ → (C t).IsLatin) :
    AreMutuallyOrthogonal (toMutuallyOrthogonalFamily C i₀) := by
  intro t s hts; by_cases ht : t = i₀
  · subst ht; rw [toMutuallyOrthogonalFamily_self, toMutuallyOrthogonalFamily_of_ne C hts.symm]
    exact (orthogonal_inv_mul_self_iff_isLatin t s).mpr (hlat s hts.symm)
  · by_cases hs : s = i₀
    · subst hs; rw [toMutuallyOrthogonalFamily_self, toMutuallyOrthogonalFamily_of_ne C ht]
      exact ((orthogonal_inv_mul_self_iff_isLatin s t).mpr (hlat t ht)).symm
    · exact htrp.orthogonal_toMutuallyOrthogonalFamily_of_ne ht hs hts

/-- On a finite carrier `α`, for any mutual TRP family `C`, `toMutuallyOrthogonalFamily C i₀` is
mutually orthogonal iff `(C t).IsLatin` holds for every `t ≠ i₀`. -/
theorem AreMutualTRP.areMutuallyOrthogonal_toMutuallyOrthogonalFamily_iff [Finite α]
    {C : ι → ColLatinSquare α} (htrp : AreMutualTRP C) (i₀ : ι) :
    AreMutuallyOrthogonal (toMutuallyOrthogonalFamily C i₀) ↔ ∀ t, t ≠ i₀ → (C t).IsLatin := by
  refine ⟨fun horth t ht ↦ ?_, htrp.areMutuallyOrthogonal_toMutuallyOrthogonalFamily i₀⟩
  have hbase :
      (toMutuallyOrthogonalFamily C i₀ i₀).Orthogonal (toMutuallyOrthogonalFamily C i₀ t) :=
    horth ht.symm
  rw [toMutuallyOrthogonalFamily_self, toMutuallyOrthogonalFamily_of_ne C ht] at hbase
  exact (orthogonal_inv_mul_self_iff_isLatin i₀ t).mp hbase

/-- Concrete non-Latin column-Latin square `(i, j) ↦ 2 * i` on `Fin 3`. -/
def finThreeNonLatinColSquare : ColLatinSquare (Fin 3) where
  toFun i _ := 2 * i
  col_bijective _ := by decide

lemma finThreeNonLatinColSquare_def :
    finThreeNonLatinColSquare = ⟨fun i _ ↦ 2 * i, finThreeNonLatinColSquare.col_bijective⟩ := rfl

@[simp, grind =] lemma finThreeNonLatinColSquare_apply (i j : Fin 3) :
    finThreeNonLatinColSquare i j = 2 * i := rfl

/-- `Fin 2`-indexed pair on `Fin 3` sending `0` to `(LatinSquare.add (Fin 3)).toColLatinSquare` and
`1` to `finThreeNonLatinColSquare`. -/
def finThreeSharpnessPair : Fin 2 → ColLatinSquare (Fin 3)
  | 0 => (LatinSquare.add (Fin 3)).toColLatinSquare
  | 1 => finThreeNonLatinColSquare

@[simp, grind =] lemma finThreeSharpnessPair_zero :
    finThreeSharpnessPair 0 = (LatinSquare.add (Fin 3)).toColLatinSquare := rfl

@[simp, grind =] lemma finThreeSharpnessPair_one :
    finThreeSharpnessPair 1 = finThreeNonLatinColSquare := rfl

/-- Order-`3` sharpness counterexample: `finThreeSharpnessPair` has a Latin base square at `0`,
satisfies both `AreMutuallyOrthogonal` and `AreMutualTRP`, and maps under both `toMutualTRPFamily`
and `toMutuallyOrthogonalFamily` at `0` to pairs of distinct Latin squares that nevertheless fail
`AreMutualTRP` and `AreMutuallyOrthogonal` because `¬ (finThreeSharpnessPair 1).IsLatin`. -/
theorem finThreeSharpnessPair_counterexample :
    (finThreeSharpnessPair 0).IsLatin ∧
      ¬ (finThreeSharpnessPair 1).IsLatin ∧
      AreMutuallyOrthogonal finThreeSharpnessPair ∧
      AreMutualTRP finThreeSharpnessPair ∧
      (∀ t, (toMutualTRPFamily finThreeSharpnessPair 0 t).IsLatin) ∧
      toMutualTRPFamily finThreeSharpnessPair 0 0 ≠
        toMutualTRPFamily finThreeSharpnessPair 0 1 ∧
      ¬ AreMutualTRP (toMutualTRPFamily finThreeSharpnessPair 0) ∧
      (∀ t, (toMutuallyOrthogonalFamily finThreeSharpnessPair 0 t).IsLatin) ∧
      toMutuallyOrthogonalFamily finThreeSharpnessPair 0 0 ≠
        toMutuallyOrthogonalFamily finThreeSharpnessPair 0 1 ∧
      ¬ AreMutuallyOrthogonal (toMutuallyOrthogonalFamily finThreeSharpnessPair 0) := by
  have hnot_lat1 : ¬ (finThreeSharpnessPair 1).IsLatin := fun h ↦ by
    have h01 : (0 : Fin 3) = 1 := h.row_injective 0
      ((finThreeNonLatinColSquare_apply 0 0).trans (finThreeNonLatinColSquare_apply 0 1).symm)
    revert h01; decide
  have horth01 : (finThreeSharpnessPair 0).Orthogonal (finThreeSharpnessPair 1) := by
    rw [orthogonal_iff_col_eq]; decide
  have horth : AreMutuallyOrthogonal finThreeSharpnessPair := fun s t hst ↦ by
    match s, t with
    | 0, 0 | 1, 1 => exact (hst rfl).elim | 0, 1 => exact horth01 | 1, 0 => exact horth01.symm
  have htrp01 : (finThreeSharpnessPair 0).IsTRP (finThreeSharpnessPair 1) := by
    rw [isTRP_iff]; decide
  have htrp : AreMutualTRP finThreeSharpnessPair := fun s t hst ↦ by
    match s, t with
    | 0, 0 | 1, 1 => exact (hst rfl).elim | 0, 1 => exact htrp01 | 1, 0 => exact htrp01.symm
  have hZ_lat : ∀ t, (toMutualTRPFamily finThreeSharpnessPair 0 t).IsLatin
    | 0 => by simp | 1 => horth.isLatin_toMutualTRPFamily_of_ne (by decide)
  have hZ_ne : toMutualTRPFamily finThreeSharpnessPair 0 0 ≠
      toMutualTRPFamily finThreeSharpnessPair 0 1 := fun hEq ↦ by
    have h10 := congrFun (congrFun (congrArg ColLatinSquare.toFun hEq) 1) 0
    rw [toMutualTRPFamily_self, toMutualTRPFamily_of_ne _ (by decide), finThreeSharpnessPair_zero,
      finThreeSharpnessPair_one, mul_apply, LatinSquare.toColLatinSquare_apply,
      LatinSquare.toColLatinSquare_apply, LatinSquare.add_apply, LatinSquare.add_apply] at h10
    have hinv : finThreeNonLatinColSquare⁻¹ 1 0 = 2 := by
      rw [inv_apply_eq_iff, finThreeNonLatinColSquare_apply]; decide
    rw [hinv] at h10; revert h10; decide
  have hY_lat : ∀ t, (toMutuallyOrthogonalFamily finThreeSharpnessPair 0 t).IsLatin
    | 0 => by simp | 1 => htrp.isLatin_toMutuallyOrthogonalFamily_of_ne (by decide)
  have hY_ne : toMutuallyOrthogonalFamily finThreeSharpnessPair 0 0 ≠
      toMutuallyOrthogonalFamily finThreeSharpnessPair 0 1 := fun hEq ↦ by
    have h01 := congrFun (congrFun (congrArg ColLatinSquare.toFun hEq) 0) 1
    rw [toMutuallyOrthogonalFamily_self, toMutuallyOrthogonalFamily_of_ne _ (by decide),
      finThreeSharpnessPair_zero, finThreeSharpnessPair_one, mul_apply,
      LatinSquare.toColLatinSquare_apply, LatinSquare.add_apply] at h01
    have hinv : finThreeNonLatinColSquare⁻¹ (0 + 1) 1 = 2 := by
      rw [inv_apply_eq_iff, finThreeNonLatinColSquare_apply]; decide
    rw [hinv] at h01; revert h01; decide
  exact ⟨by simp, hnot_lat1, horth, htrp, hZ_lat, hZ_ne,
    fun h ↦ hnot_lat1 ((horth.areMutualTRP_toMutualTRPFamily_iff 0).mp h 1 (by decide)),
    hY_lat, hY_ne, fun h ↦ hnot_lat1
      ((htrp.areMutuallyOrthogonal_toMutuallyOrthogonalFamily_iff 0).mp h 1 (by decide))⟩

end MutualFamilyDuality

end ColLatinSquare

end LatinSquare
