module

public import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# Elementary Matrix Equivalences, Minor Ideals, Minor GCDs, and Kernel Invariance

Elementary matrix equivalences parameterized by a subgroup `U : Subgroup Rˣ` over a commutative
ring `R`, together with minor ideals, corank-indexed minor-ideal invariance, minor greatest common
divisors, and kernel linear equivalences.
-/

@[expose] public section

namespace Matrix

/-! ### Elementary operations and equivalence relations -/

section Operations
variable {R : Type*} {m n : ℕ}

section AddSMul
variable [Add R] [SMul R R] (A : Matrix (Fin m) (Fin n) R) (c : R)

/-- Add `c` times row `i` to row `j` of `A`. -/
def addRow (i j : Fin m) : Matrix (Fin m) (Fin n) R := A.updateRow j (A j + c • A i)

theorem addRow_def (i j : Fin m) : A.addRow c i j = A.updateRow j (A j + c • A i) := rfl

@[simp, grind =] theorem addRow_apply_same (i j : Fin m) (l : Fin n) :
    A.addRow c i j j l = A j l + c • A i l := by simp [addRow_def]

@[simp, grind =] theorem addRow_apply_ne {i j a : Fin m} (ha : a ≠ j) (l : Fin n) :
    A.addRow c i j a l = A a l := by simp [addRow_def, ha]

theorem addRow_apply (i j a : Fin m) (l : Fin n) :
    A.addRow c i j a l = if a = j then A j l + c • A i l else A a l := by
  simp [addRow_def, updateRow_apply]

/-- Add `c` times column `j` to column `k` of `A`. -/
def addCol (j k : Fin n) : Matrix (Fin m) (Fin n) R :=
  A.updateCol k fun a ↦ A a k + c • A a j

theorem addCol_def (j k : Fin n) :
    A.addCol c j k = A.updateCol k fun a ↦ A a k + c • A a j := rfl

@[simp, grind =] theorem addCol_apply_same (a : Fin m) (j k : Fin n) :
    A.addCol c j k a k = A a k + c • A a j := by simp [addCol_def]

@[simp, grind =] theorem addCol_apply_ne (a : Fin m) {j k b : Fin n} (hb : b ≠ k) :
    A.addCol c j k a b = A a b := by simp [addCol_def, hb]

theorem addCol_apply (j k : Fin n) (a : Fin m) (b : Fin n) :
    A.addCol c j k a b = if b = k then A a k + c • A a j else A a b := by
  simp [addCol_def, updateCol_apply]
end AddSMul

section Border
variable [Monoid R] [Zero R] (A : Matrix (Fin m) (Fin n) R) (w : Fin n → R) (u : Rˣ)

/-- Border `A : Matrix (Fin m) (Fin n) R` on the bottom-right with bottom row `(w, u)` and
right column `(0, u)` where `u : Rˣ`. -/
def borderUnit : Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) 0) (Fin.snoc w (u : R)))

theorem borderUnit_def :
    A.borderUnit w u = Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) 0) (Fin.snoc w (u : R))) := rfl

@[simp, grind =] theorem borderUnit_castSucc_castSucc (i : Fin m) (j : Fin n) :
    A.borderUnit w u i.castSucc j.castSucc = A i j := by simp [borderUnit_def]

@[simp, grind =] theorem borderUnit_castSucc_last (i : Fin m) :
    A.borderUnit w u i.castSucc (Fin.last n) = 0 := by simp [borderUnit_def]

@[simp, grind =] theorem borderUnit_last_castSucc (j : Fin n) :
    A.borderUnit w u (Fin.last m) j.castSucc = w j := by simp [borderUnit_def]

@[simp, grind =] theorem borderUnit_last_last :
    A.borderUnit w u (Fin.last m) (Fin.last n) = (u : R) := by simp [borderUnit_def]
end Border

section Scale
variable [Monoid R] [SMul R R] (A : Matrix (Fin m) (Fin n) R) (u : Rˣ)

/-- Multiply row `i` of `A` by a unit `u : Rˣ`. -/
def scaleRow (i : Fin m) : Matrix (Fin m) (Fin n) R := A.updateRow i ((u : R) • A i)

theorem scaleRow_def (i : Fin m) : A.scaleRow u i = A.updateRow i ((u : R) • A i) := rfl

@[simp, grind =] theorem scaleRow_apply_same (i : Fin m) (j : Fin n) :
    A.scaleRow u i i j = (u : R) • A i j := by simp [scaleRow_def]

@[simp, grind =] theorem scaleRow_apply_ne {i a : Fin m} (ha : a ≠ i) (j : Fin n) :
    A.scaleRow u i a j = A a j := by simp [scaleRow_def, ha]
end Scale

/-- Swap rows `i₁` and `i₂` of `A`. -/
def swapRows (A : Matrix (Fin m) (Fin n) R) (i₁ i₂ : Fin m) : Matrix (Fin m) (Fin n) R :=
  A.submatrix (Equiv.swap i₁ i₂) id

theorem swapRows_def (A : Matrix (Fin m) (Fin n) R) (i₁ i₂ : Fin m) :
    A.swapRows i₁ i₂ = A.submatrix (Equiv.swap i₁ i₂) id := rfl

@[simp, grind =] theorem swapRows_apply (A : Matrix (Fin m) (Fin n) R) (i₁ i₂ a : Fin m)
    (b : Fin n) : A.swapRows i₁ i₂ a b = A (Equiv.swap i₁ i₂ a) b := rfl

/-- Swap columns `j₁` and `j₂` of `A`. -/
def swapCols (A : Matrix (Fin m) (Fin n) R) (j₁ j₂ : Fin n) : Matrix (Fin m) (Fin n) R :=
  A.submatrix id (Equiv.swap j₁ j₂)

theorem swapCols_def (A : Matrix (Fin m) (Fin n) R) (j₁ j₂ : Fin n) :
    A.swapCols j₁ j₂ = A.submatrix id (Equiv.swap j₁ j₂) := rfl

@[simp, grind =] theorem swapCols_apply (A : Matrix (Fin m) (Fin n) R) (j₁ j₂ : Fin n)
    (a : Fin m) (b : Fin n) : A.swapCols j₁ j₂ a b = A a (Equiv.swap j₁ j₂ b) := rfl

/-- Append one all-zero row at the bottom of `A`. -/
def insertZeroRow [Zero R] (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + 1)) (Fin n) R :=
  Matrix.of (Fin.snoc (fun i ↦ A i) 0)

theorem insertZeroRow_def [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    A.insertZeroRow = Matrix.of (Fin.snoc (fun i ↦ A i) 0) := rfl

@[simp, grind =] theorem insertZeroRow_castSucc [Zero R] (A : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (j : Fin n) : A.insertZeroRow i.castSucc j = A i j := by simp [insertZeroRow_def]

@[simp, grind =] theorem insertZeroRow_last [Zero R] (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    A.insertZeroRow (Fin.last m) j = 0 := by simp [insertZeroRow_def]

end Operations

section Equivalence
variable {R : Type*} [CommRing R]

/-- One-step elementary matrix relation over a commutative ring `R`, with unit scalars in
bordering and row scaling restricted to a subgroup `U : Subgroup Rˣ`. -/
inductive ElemStep (U : Subgroup Rˣ) :
    (Σ m n, Matrix (Fin m) (Fin n) R) → (Σ m n, Matrix (Fin m) (Fin n) R) → Prop
  | addRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R) {i j : Fin m} (hij : i ≠ j) :
      ElemStep U ⟨m, n, A⟩ ⟨m, n, A.addRow c i j⟩
  | borderUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (w : Fin n → R) {u : Rˣ}
      (hu : u ∈ U) : ElemStep U ⟨m, n, A⟩ ⟨m + 1, n + 1, A.borderUnit w u⟩
  | addColPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (i : Fin m) {j k : Fin n} (hjk : j ≠ k)
      (f : R) (hrow : ∀ l : Fin n, A i l = if l = j then f else if l = k then -f else 0) :
      ElemStep U ⟨m, n, A⟩ ⟨m, n, A.addCol 1 j k⟩
  | scaleRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) {u : Rˣ} (hu : u ∈ U) (i : Fin m) :
      ElemStep U ⟨m, n, A⟩ ⟨m, n, A.scaleRow u i⟩
  | swapRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (i₁ i₂ : Fin m) :
      ElemStep U ⟨m, n, A⟩ ⟨m, n, A.swapRows i₁ i₂⟩
  | swapCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (j₁ j₂ : Fin n) :
      ElemStep U ⟨m, n, A⟩ ⟨m, n, A.swapCols j₁ j₂⟩

/-- Equivalence closure of `Matrix.ElemStep U` on rectangular matrices over `R`. -/
def ElemEquiv (U : Subgroup Rˣ) :
    (Σ m n, Matrix (Fin m) (Fin n) R) → (Σ m n, Matrix (Fin m) (Fin n) R) → Prop :=
  Relation.EqvGen (ElemStep U)

theorem elemEquiv_def (U : Subgroup Rˣ) (X Y : Σ m n, Matrix (Fin m) (Fin n) R) :
    ElemEquiv U X Y ↔ Relation.EqvGen (ElemStep U) X Y := Iff.rfl

theorem ElemEquiv.rel {U : Subgroup Rˣ} {X Y : Σ m n, Matrix (Fin m) (Fin n) R}
    (h : ElemStep U X Y) : ElemEquiv U X Y := Relation.EqvGen.rel _ _ h

theorem ElemEquiv.refl (U : Subgroup Rˣ) (X : Σ m n, Matrix (Fin m) (Fin n) R) :
    ElemEquiv U X X := Relation.EqvGen.refl X

theorem ElemEquiv.symm {U : Subgroup Rˣ} {X Y : Σ m n, Matrix (Fin m) (Fin n) R}
    (h : ElemEquiv U X Y) : ElemEquiv U Y X := Relation.EqvGen.symm _ _ h

theorem ElemEquiv.trans {U : Subgroup Rˣ} {X Y Z : Σ m n, Matrix (Fin m) (Fin n) R}
    (hXY : ElemEquiv U X Y) (hYZ : ElemEquiv U Y Z) : ElemEquiv U X Z :=
  Relation.EqvGen.trans _ _ _ hXY hYZ

/-- Extended one-step elementary matrix relation, adjoining zero-row insertion to
`Matrix.ElemStep U`. -/
inductive ExtElemStep (U : Subgroup Rˣ) :
    (Σ m n, Matrix (Fin m) (Fin n) R) → (Σ m n, Matrix (Fin m) (Fin n) R) → Prop
  | ofElem {X Y : Σ m n, Matrix (Fin m) (Fin n) R} (h : ElemStep U X Y) : ExtElemStep U X Y
  | insertZeroRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
      ExtElemStep U ⟨m, n, A⟩ ⟨m + 1, n, A.insertZeroRow⟩

/-- Equivalence closure of `Matrix.ExtElemStep U` on rectangular matrices over `R`. -/
def ExtElemEquiv (U : Subgroup Rˣ) :
    (Σ m n, Matrix (Fin m) (Fin n) R) → (Σ m n, Matrix (Fin m) (Fin n) R) → Prop :=
  Relation.EqvGen (ExtElemStep U)

theorem extElemEquiv_def (U : Subgroup Rˣ) (X Y : Σ m n, Matrix (Fin m) (Fin n) R) :
    ExtElemEquiv U X Y ↔ Relation.EqvGen (ExtElemStep U) X Y := Iff.rfl

theorem ExtElemEquiv.rel {U : Subgroup Rˣ} {X Y : Σ m n, Matrix (Fin m) (Fin n) R}
    (h : ExtElemStep U X Y) : ExtElemEquiv U X Y := Relation.EqvGen.rel _ _ h

theorem ExtElemEquiv.refl (U : Subgroup Rˣ) (X : Σ m n, Matrix (Fin m) (Fin n) R) :
    ExtElemEquiv U X X := Relation.EqvGen.refl X

theorem ExtElemEquiv.symm {U : Subgroup Rˣ} {X Y : Σ m n, Matrix (Fin m) (Fin n) R}
    (h : ExtElemEquiv U X Y) : ExtElemEquiv U Y X := Relation.EqvGen.symm _ _ h

theorem ExtElemEquiv.trans {U : Subgroup Rˣ} {X Y Z : Σ m n, Matrix (Fin m) (Fin n) R}
    (hXY : ExtElemEquiv U X Y) (hYZ : ExtElemEquiv U Y Z) : ExtElemEquiv U X Z :=
  Relation.EqvGen.trans _ _ _ hXY hYZ

/-- Every `ElemEquiv U` relation implies `ExtElemEquiv U`. -/
theorem elemEquiv_implies_extElemEquiv {U : Subgroup Rˣ}
    {X Y : Σ m n, Matrix (Fin m) (Fin n) R} (h : ElemEquiv U X Y) : ExtElemEquiv U X Y := by
  induction h with
  | rel _ _ hstep => exact ExtElemEquiv.rel (ExtElemStep.ofElem hstep)
  | refl _ => exact ExtElemEquiv.refl U _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every elementary step preserves the signed dimension defect `(m : ℤ) - (n : ℤ)`. -/
theorem ElemStep.row_sub_col_eq {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ElemStep U ⟨m, n, A⟩ ⟨m', n', B⟩) :
    (m : ℤ) - (n : ℤ) = (m' : ℤ) - (n' : ℤ) := by
  cases h <;> push_cast <;> ring

/-- Elementary equivalence `ElemEquiv U` preserves the signed dimension defect `m - n`. -/
theorem ElemEquiv.row_sub_col_eq {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) :
    (m : ℤ) - (n : ℤ) = (m' : ℤ) - (n' : ℤ) :=
  h.rec (motive := fun X Y _ ↦ (X.1 : ℤ) - (X.2.1 : ℤ) = (Y.1 : ℤ) - (Y.2.1 : ℤ))
    (fun _ _ hs ↦ hs.row_sub_col_eq) (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm)
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

end Equivalence

/-! ### Minor ideals, ordered minors, and corank invariance -/

section MinorIdeal
variable {R : Type*} [CommRing R]

/-- The ideal of `k × k` minors of `A : Matrix (Fin m) (Fin n) R`, generated by all submatrix
determinants `(A.submatrix rc.1 rc.2).det` for `rc : (Fin k → Fin m) × (Fin k → Fin n)`. -/
def minorIdeal {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : Ideal R :=
  Ideal.span (Set.range fun rc : (Fin k → Fin m) × (Fin k → Fin n) ↦
    (A.submatrix rc.1 rc.2).det)

theorem minorIdeal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    A.minorIdeal k = Ideal.span (Set.range fun rc : (Fin k → Fin m) × (Fin k → Fin n) ↦
      (A.submatrix rc.1 rc.2).det) := rfl

/-- Every `k × k` submatrix determinant belongs to `A.minorIdeal k`. -/
theorem det_submatrix_mem_minorIdeal {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) {k : ℕ}
    (r : Fin k → Fin m) (c : Fin k → Fin n) : (A.submatrix r c).det ∈ A.minorIdeal k :=
  Ideal.subset_span ⟨(r, c), rfl⟩

/-- `A.minorIdeal k` is contained in `I` iff every `k × k` submatrix determinant lies in `I`. -/
theorem minorIdeal_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} {k : ℕ} {I : Ideal R} :
    A.minorIdeal k ≤ I ↔
      ∀ (r : Fin k → Fin m) (c : Fin k → Fin n), (A.submatrix r c).det ∈ I := by
  refine ⟨fun h r c ↦ h (A.det_submatrix_mem_minorIdeal r c), fun h ↦ ?_⟩
  rw [minorIdeal_def, Ideal.span_le]; rintro _ ⟨⟨r, c⟩, rfl⟩; exact h r c

/-- `A.minorIdeal k` equals `(LinearMap.range A.mulVecLin).minorsIdeal k`. -/
theorem minorIdeal_eq_minorsIdeal_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    A.minorIdeal k = (LinearMap.range A.mulVecLin).minorsIdeal k :=
  (A.minorsIdeal_range_eq_span_det_submatrix k).symm

/-- The ideal of `0 × 0` minors is always the unit ideal `⊤`. -/
@[simp] theorem minorIdeal_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    A.minorIdeal 0 = ⊤ := by rw [minorIdeal_eq_minorsIdeal_range, Submodule.minorsIdeal_zero]

/-- Transposing a matrix leaves all minor ideals unchanged. -/
@[simp] theorem minorIdeal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    Aᵀ.minorIdeal k = A.minorIdeal k := by
  refine le_antisymm (minorIdeal_le_iff.2 fun r c ↦ ?_) (minorIdeal_le_iff.2 fun r c ↦ ?_)
  · rw [← det_transpose, transpose_submatrix, transpose_transpose]
    exact A.det_submatrix_mem_minorIdeal c r
  · rw [← det_transpose]; simpa [transpose_submatrix] using Aᵀ.det_submatrix_mem_minorIdeal c r

private lemma exists_perm_orderEmb_of_injective {k m : ℕ} (f : Fin k → Fin m)
    (hf : Function.Injective f) :
    ∃ (e : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)), f = e ∘ σ := by
  let s : Finset (Fin m) := Finset.univ.image f
  have hs : s.card = k := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hmem (i : Fin k) : f i ∈ s := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  let τ : Fin k ≃ s := Equiv.ofBijective (fun i ↦ ⟨f i, hmem i⟩)
    ⟨fun i j hij ↦ hf (congrArg Subtype.val hij), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact ⟨i, rfl⟩⟩
  refine ⟨s.orderEmbOfFin hs, τ.trans (s.orderIsoOfFin hs).symm.toEquiv, funext fun i ↦ ?_⟩
  change f i = (s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm (τ i)) : Fin m)
  rw [OrderIso.apply_symm_apply]; rfl

/-- `A.minorIdeal k` is generated by the determinants of strictly increasing `k × k` submatrices
indexed by order embeddings `(Fin k ↪o Fin m) × (Fin k ↪o Fin n)`. -/
theorem minorIdeal_eq_span_orderEmb {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    A.minorIdeal k = Ideal.span
      (Set.range fun rc : (Fin k ↪o Fin m) × (Fin k ↪o Fin n) ↦
        (A.submatrix rc.1 rc.2).det) := by
  refine le_antisymm (minorIdeal_le_iff.2 fun r c ↦ ?_) (Ideal.span_le.2 ?_)
  · by_cases hr : Function.Injective r
    · by_cases hc : Function.Injective c
      · obtain ⟨er, σr, rfl⟩ := exists_perm_orderEmb_of_injective r hr
        obtain ⟨ec, σc, rfl⟩ := exists_perm_orderEmb_of_injective c hc
        have hsub : A.submatrix (er ∘ σr) (ec ∘ σc) =
            ((A.submatrix er ec).submatrix σr id).submatrix id σc := by ext i j; rfl
        rw [hsub, det_permute', det_permute]
        exact Ideal.mul_mem_left _ _ <|
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(er, ec), rfl⟩)
      · obtain ⟨j₁, j₂, hj, hne⟩ := Function.not_injective_iff.1 hc
        rw [det_zero_of_column_eq hne fun i ↦ by simp [hj]]; exact Ideal.zero_mem _
    · obtain ⟨i₁, i₂, hi, hne⟩ := Function.not_injective_iff.1 hr
      rw [det_zero_of_row_eq hne (funext fun j ↦ by simp [hi])]; exact Ideal.zero_mem _
  · rintro _ ⟨⟨er, ec⟩, rfl⟩; exact A.det_submatrix_mem_minorIdeal er ec

/-- The number of `n`-element subsets of `Fin (n + 2)` is `(n + 1) * (n + 2) / 2`. -/
theorem card_powersetCard_fin_add_two (n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 2))).powersetCard n).card = (n + 1) * (n + 2) / 2 := by
  rw [Finset.card_powersetCard, Finset.card_fin, Nat.choose_symm_add, Nat.choose_two_right]
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub, mul_comm]

/-- Left multiplication by a matrix can only shrink minor ideals. -/
theorem minorIdeal_mul_le_right {l m n : ℕ} (P : Matrix (Fin l) (Fin m) R)
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : (P * A).minorIdeal k ≤ A.minorIdeal k := by
  rw [minorIdeal_eq_minorsIdeal_range, minorIdeal_eq_minorsIdeal_range, mulVecLin_mul,
    LinearMap.range_comp]
  exact Submodule.minorsIdeal_map_le P.mulVecLin _ k

/-- Right multiplication by a matrix can only shrink minor ideals. -/
theorem minorIdeal_mul_le_left {m n o : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (Q : Matrix (Fin n) (Fin o) R) (k : ℕ) : (A * Q).minorIdeal k ≤ A.minorIdeal k := by
  rw [← minorIdeal_transpose (A * Q), transpose_mul, ← minorIdeal_transpose A]
  exact minorIdeal_mul_le_right Qᵀ Aᵀ k

/-- Left multiplication by an invertible matrix preserves every minor ideal. -/
theorem minorIdeal_mul_left_of_isUnit {m n : ℕ} {P : Matrix (Fin m) (Fin m) R}
    (hP : IsUnit P) (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    (P * A).minorIdeal k = A.minorIdeal k := by
  obtain ⟨u, rfl⟩ := hP; refine le_antisymm (minorIdeal_mul_le_right u.val A k) ?_
  calc A.minorIdeal k = ((u⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).val * (u.val * A)).minorIdeal k := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ ≤ (u.val * A).minorIdeal k := minorIdeal_mul_le_right _ _ k

/-- Right multiplication by an invertible matrix preserves every minor ideal. -/
theorem minorIdeal_mul_right_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    {Q : Matrix (Fin n) (Fin n) R} (hQ : IsUnit Q) (k : ℕ) :
    (A * Q).minorIdeal k = A.minorIdeal k := by
  obtain ⟨u, rfl⟩ := hQ; refine le_antisymm (minorIdeal_mul_le_left A u.val k) ?_
  calc A.minorIdeal k = ((A * u.val) * (u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val).minorIdeal k := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ ≤ (A * u.val).minorIdeal k := minorIdeal_mul_le_left _ _ k

private lemma addRow_eq_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R) (i j : Fin m) :
    A.addRow c i j = (1 + Matrix.single j i c) * A := by
  ext a b; rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, addRow_apply]
  by_cases ha : a = j
  · subst ha; simp [Matrix.mul_apply, Matrix.single]
  · simp [Matrix.mul_apply, Matrix.single, ha, Ne.symm ha]

private lemma addCol_eq_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R) (j k : Fin n) :
    A.addCol c j k = A * (1 + Matrix.single j k c) := by
  ext a b; rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, addCol_apply]
  by_cases hb : b = k
  · subst hb; simp [Matrix.mul_apply, Matrix.single, mul_comm]
  · simp [Matrix.mul_apply, Matrix.single, hb, Ne.symm hb]

private lemma single_mul_single_self_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c d : R) :
    Matrix.single i j c * Matrix.single i j d = 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = j
  · subst hl; simp [Matrix.single, hij]
  · simp [Matrix.single, Ne.symm hl]

private lemma one_add_single_mul_neg {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c)) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_self_of_ne hij, add_zero, add_assoc, ← single_add,
    neg_add_cancel, single_zero, add_zero]

private lemma isUnit_one_add_single {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    IsUnit (1 + Matrix.single i j c) :=
  isUnit_iff_exists.2 ⟨1 + Matrix.single i j (-c), one_add_single_mul_neg hij c, by
    simpa only [neg_neg] using one_add_single_mul_neg hij (-c)⟩

private lemma scaleRow_eq_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) (i : Fin m) :
    A.scaleRow u i = Matrix.diagonal (Function.update 1 i (u : R)) * A := by
  ext a b; by_cases ha : a = i
  · subst ha; simp [Matrix.diagonal_mul]
  · simp [Matrix.diagonal_mul, ha]

private lemma isUnit_diagonal_update_unit {m : ℕ} (u : Rˣ) (i : Fin m) :
    IsUnit (Matrix.diagonal (Function.update (1 : Fin m → R) i (u : R))) := by
  refine isUnit_iff_exists.2
    ⟨Matrix.diagonal (Function.update 1 i ((u⁻¹ : Rˣ) : R)), ?_, ?_⟩ <;>
  · rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with a
    by_cases ha : a = i <;> simp [ha]

/-- Adding `c` times row `i` to row `j` (`i ≠ j`) preserves every minor ideal. -/
@[simp] theorem minorIdeal_addRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {i j : Fin m} (hij : i ≠ j) (k : ℕ) : (A.addRow c i j).minorIdeal k = A.minorIdeal k := by
  rw [addRow_eq_mul]; exact minorIdeal_mul_left_of_isUnit (isUnit_one_add_single hij.symm c) A k

/-- Adding `c` times column `j` to column `k` (`j ≠ k`) preserves every minor ideal. -/
@[simp] theorem minorIdeal_addCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {j k : Fin n} (hjk : j ≠ k) (p : ℕ) : (A.addCol c j k).minorIdeal p = A.minorIdeal p := by
  rw [addCol_eq_mul]; exact minorIdeal_mul_right_of_isUnit A (isUnit_one_add_single hjk c) p

/-- Scaling row `i` by a unit `u : Rˣ` preserves every minor ideal. -/
@[simp] theorem minorIdeal_scaleRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) (i : Fin m)
    (k : ℕ) : (A.scaleRow u i).minorIdeal k = A.minorIdeal k := by
  rw [scaleRow_eq_mul]; exact minorIdeal_mul_left_of_isUnit (isUnit_diagonal_update_unit u i) A k

/-- Swapping two rows preserves every minor ideal. -/
@[simp] theorem minorIdeal_swapRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (i₁ i₂ : Fin m) (k : ℕ) : (A.swapRows i₁ i₂).minorIdeal k = A.minorIdeal k := by
  refine le_antisymm (minorIdeal_le_iff.2 fun r c ↦ ?_) (minorIdeal_le_iff.2 fun r c ↦ ?_)
  · simpa [swapRows_def, submatrix_submatrix] using
      A.det_submatrix_mem_minorIdeal (Equiv.swap i₁ i₂ ∘ r) c
  · have hsub : (A.swapRows i₁ i₂).submatrix (Equiv.swap i₁ i₂ ∘ r) c =
        A.submatrix r c := by ext a b; simp
    rw [← hsub]
    exact (A.swapRows i₁ i₂).det_submatrix_mem_minorIdeal (Equiv.swap i₁ i₂ ∘ r) c

/-- Swapping two columns preserves every minor ideal. -/
@[simp] theorem minorIdeal_swapCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (j₁ j₂ : Fin n) (k : ℕ) : (A.swapCols j₁ j₂).minorIdeal k = A.minorIdeal k := by
  refine le_antisymm (minorIdeal_le_iff.2 fun r c ↦ ?_) (minorIdeal_le_iff.2 fun r c ↦ ?_)
  · simpa [swapCols_def, submatrix_submatrix] using
      A.det_submatrix_mem_minorIdeal r (Equiv.swap j₁ j₂ ∘ c)
  · have hsub : (A.swapCols j₁ j₂).submatrix r (Equiv.swap j₁ j₂ ∘ c) =
        A.submatrix r c := by ext a b; simp
    rw [← hsub]
    exact (A.swapCols j₁ j₂).det_submatrix_mem_minorIdeal r (Equiv.swap j₁ j₂ ∘ c)

/-- Appending an all-zero row preserves every minor ideal. -/
@[simp] theorem minorIdeal_insertZeroRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    A.insertZeroRow.minorIdeal k = A.minorIdeal k := by
  refine le_antisymm (minorIdeal_le_iff.2 fun r c ↦ ?_) (minorIdeal_le_iff.2 fun r c ↦ ?_)
  · by_cases hlast : ∃ a : Fin k, r a = Fin.last m
    · obtain ⟨a, ha⟩ := hlast
      rw [det_eq_zero_of_row_eq_zero a fun b ↦ by simp [ha]]; exact Ideal.zero_mem _
    · push Not at hlast
      choose r' hr' using fun a ↦ Fin.eq_castSucc_of_ne_last (hlast a)
      have hsub : A.insertZeroRow.submatrix r c = A.submatrix r' c := by
        ext a b; simp only [submatrix_apply, ← hr' a, insertZeroRow_castSucc]
      rw [hsub]; exact A.det_submatrix_mem_minorIdeal r' c
  · have hsub : A.insertZeroRow.submatrix (Fin.castSucc ∘ r) c = A.submatrix r c := by
      ext a b; simp
    rw [← hsub]; exact A.insertZeroRow.det_submatrix_mem_minorIdeal (Fin.castSucc ∘ r) c

/-- **Bordering shift identity**: `(A.borderUnit w u).minorIdeal (k + 1) = A.minorIdeal k`. -/
@[simp] theorem minorIdeal_borderUnit_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) (u : Rˣ) (k : ℕ) :
    (A.borderUnit w u).minorIdeal (k + 1) = A.minorIdeal k := by
  refine le_antisymm (minorIdeal_le_iff.2 fun r c ↦ ?_) (minorIdeal_le_iff.2 fun r c ↦ ?_)
  · by_cases hrep :
        ∃ a₁ a₂ : Fin (k + 1), a₁ ≠ a₂ ∧ r a₁ = Fin.last m ∧ r a₂ = Fin.last m
    · obtain ⟨a₁, a₂, hne, ha₁, ha₂⟩ := hrep
      rw [det_zero_of_row_eq hne (funext fun b ↦ by simp [ha₁, ha₂])]; exact Ideal.zero_mem _
    · push Not at hrep
      by_cases hc : ∃ b : Fin (k + 1), c b = Fin.last n
      · obtain ⟨b₀, hb₀⟩ := hc; rw [det_succ_column _ b₀]
        refine Submodule.sum_mem _ fun a _ ↦ ?_
        by_cases hra : r a = Fin.last m
        · have hrow : ∀ x : Fin k, r (a.succAbove x) ≠ Fin.last m := fun x hx ↦
            hrep a (a.succAbove x) (Fin.succAbove_ne a x).symm hra hx
          by_cases hcol : ∃ b' : Fin k, c (b₀.succAbove b') = Fin.last n
          · obtain ⟨b', hb'⟩ := hcol
            have hcol0 : ∀ x : Fin k, ((A.borderUnit w u).submatrix r c).submatrix
                a.succAbove b₀.succAbove x b' = 0 := fun x ↦ by
              obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last (hrow x)
              simp only [submatrix_apply, hb', ← hi, borderUnit_castSucc_last]
            rw [det_eq_zero_of_column_eq_zero b' hcol0, mul_zero]; exact Ideal.zero_mem _
          · push Not at hcol
            choose r' hr' using fun x ↦ Fin.eq_castSucc_of_ne_last (hrow x)
            choose c' hc' using fun y ↦ Fin.eq_castSucc_of_ne_last (hcol y)
            have hsub : ((A.borderUnit w u).submatrix r c).submatrix a.succAbove b₀.succAbove =
                A.submatrix r' c' := by
              ext x y
              simp only [submatrix_apply, ← hr' x, ← hc' y, borderUnit_castSucc_castSucc]
            rw [hsub]; exact Ideal.mul_mem_left _ _ (A.det_submatrix_mem_minorIdeal r' c')
        · obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hra
          simp only [submatrix_apply, ← hi, hb₀, borderUnit_castSucc_last, mul_zero, zero_mul]
          exact Ideal.zero_mem _
      · push Not at hc
        choose c' hc' using fun y ↦ Fin.eq_castSucc_of_ne_last (hc y)
        by_cases hr : ∃ a : Fin (k + 1), r a = Fin.last m
        · obtain ⟨a₀, ha₀⟩ := hr
          have hrow : ∀ x : Fin k, r (a₀.succAbove x) ≠ Fin.last m := fun x hx ↦
            hrep a₀ (a₀.succAbove x) (Fin.succAbove_ne a₀ x).symm ha₀ hx
          choose r' hr' using fun x ↦ Fin.eq_castSucc_of_ne_last (hrow x)
          rw [det_succ_row _ a₀]; refine Submodule.sum_mem _ fun b _ ↦ ?_
          have hsub : ((A.borderUnit w u).submatrix r c).submatrix a₀.succAbove b.succAbove =
              A.submatrix r' (c' ∘ b.succAbove) := by
            ext x y
            simp only [submatrix_apply, Function.comp_apply, ← hr' x, ← hc' (b.succAbove y),
              borderUnit_castSucc_castSucc]
          rw [hsub]
          exact Ideal.mul_mem_left _ _ (A.det_submatrix_mem_minorIdeal r' (c' ∘ b.succAbove))
        · push Not at hr
          choose r' hr' using fun x ↦ Fin.eq_castSucc_of_ne_last (hr x)
          have hsub : (A.borderUnit w u).submatrix r c = A.submatrix r' c' := by
            ext x y; simp only [submatrix_apply, ← hr' x, ← hc' y, borderUnit_castSucc_castSucc]
          rw [hsub]
          have hmem := A.det_submatrix_mem_minorIdeal r' c'
          rw [minorIdeal_eq_minorsIdeal_range] at hmem ⊢
          exact Submodule.minorsIdeal_succ_le _ k hmem
  · let r' : Fin (k + 1) → Fin (m + 1) := Fin.snoc (Fin.castSucc ∘ r) (Fin.last m)
    let c' : Fin (k + 1) → Fin (n + 1) := Fin.snoc (Fin.castSucc ∘ c) (Fin.last n)
    have hdet : ((A.borderUnit w u).submatrix r' c').det = (u : R) * (A.submatrix r c).det := by
      rw [det_succ_column _ (Fin.last k), Finset.sum_eq_single (Fin.last k)]
      · have hsub : ((A.borderUnit w u).submatrix r' c').submatrix
            (Fin.last k).succAbove (Fin.last k).succAbove = A.submatrix r c := by
          ext x y; simp [r', c']
        rw [hsub]; simp only [submatrix_apply, r', c', Fin.snoc_last, borderUnit_last_last,
          Fin.val_last, Even.neg_one_pow (⟨k, rfl⟩ : Even (k + k)), one_mul]
      · intro a _ ha; obtain ⟨x, rfl⟩ := Fin.eq_castSucc_of_ne_last ha; simp [r', c']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem : (u : R) * (A.submatrix r c).det ∈ (A.borderUnit w u).minorIdeal (k + 1) :=
      hdet ▸ (A.borderUnit w u).det_submatrix_mem_minorIdeal r' c'
    have hunit : ((u⁻¹ : Rˣ) : R) * ((u : R) * (A.submatrix r c).det) =
        (A.submatrix r c).det := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [← hunit]; exact Ideal.mul_mem_left _ _ hmem

/-- The `d`-th corank minor ideal of `A : Matrix (Fin m) (Fin n) R`: `A.minorIdeal (n - d)`. -/
def corankMinorIdeal {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (d : ℕ) : Ideal R :=
  A.minorIdeal (n - d)

theorem corankMinorIdeal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (d : ℕ) :
    A.corankMinorIdeal d = A.minorIdeal (n - d) := rfl

/-- Bordering by a unit preserves `corankMinorIdeal` unconditionally for every `d : ℕ`. -/
@[simp] theorem corankMinorIdeal_borderUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) (u : Rˣ) (d : ℕ) :
    (A.borderUnit w u).corankMinorIdeal d = A.corankMinorIdeal d := by
  rw [corankMinorIdeal_def, corankMinorIdeal_def]
  rcases le_or_gt d n with hdn | hnd
  · have hsub : n + 1 - d = (n - d) + 1 := by omega
    rw [hsub, minorIdeal_borderUnit_succ]
  · rw [Nat.sub_eq_zero_of_le (le_of_lt hnd), minorIdeal_zero]
    have hsub : n + 1 - d = 0 := by omega
    rw [hsub, minorIdeal_zero]

/-- Every extended elementary step preserves `corankMinorIdeal` for all `d`. -/
theorem corankMinorIdeal_eq_of_extElemStep {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ExtElemStep U ⟨m, n, A⟩ ⟨m', n', B⟩) (d : ℕ) :
    A.corankMinorIdeal d = B.corankMinorIdeal d := by
  cases h with
  | ofElem hstep =>
    cases hstep with
    | addRow A c hij => simp [corankMinorIdeal_def, hij]
    | borderUnit A w hu => simp
    | addColPair A i hjk f hrow => simp [corankMinorIdeal_def, hjk]
    | scaleRow A hu i => simp [corankMinorIdeal_def]
    | swapRows A i₁ i₂ => simp [corankMinorIdeal_def]
    | swapCols A j₁ j₂ => simp [corankMinorIdeal_def]
  | insertZeroRow A => simp [corankMinorIdeal_def]

/-- **Unconditional invariance of `corankMinorIdeal` under `ExtElemEquiv U`** for all `d`. -/
theorem corankMinorIdeal_eq_of_extElemEquiv {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ExtElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) (d : ℕ) :
    A.corankMinorIdeal d = B.corankMinorIdeal d :=
  Relation.EqvGen.rec
    (motive := fun (X Y : Σ a b, Matrix (Fin a) (Fin b) R) _ ↦
      X.2.2.corankMinorIdeal d = Y.2.2.corankMinorIdeal d)
    (fun _ _ hs ↦ corankMinorIdeal_eq_of_extElemStep hs d) (fun _ ↦ rfl)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) h

/-- **Unconditional invariance of `corankMinorIdeal` under `ElemEquiv U`** for all `d`. -/
theorem corankMinorIdeal_eq_of_elemEquiv {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) (d : ℕ) :
    A.corankMinorIdeal d = B.corankMinorIdeal d :=
  corankMinorIdeal_eq_of_extElemEquiv (elemEquiv_implies_extElemEquiv h) d

end MinorIdeal

/-! ### Greatest common divisors of minors -/

section MinorGCD
variable {R : Type*} [CommRing R]

/-- `g : R` is a greatest common divisor of the `k × k` minors of `A : Matrix (Fin m) (Fin n) R`
when `g` divides every `k × k` submatrix determinant and every common divisor divides `g`. -/
def IsMinorGCD {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) (g : R) : Prop :=
  (∀ rc : (Fin k → Fin m) × (Fin k → Fin n), g ∣ (A.submatrix rc.1 rc.2).det) ∧
    (∀ d : R,
      (∀ rc : (Fin k → Fin m) × (Fin k → Fin n), d ∣ (A.submatrix rc.1 rc.2).det) →
        d ∣ g)

theorem isMinorGCD_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) (g : R) :
    A.IsMinorGCD k g ↔
      (∀ rc : (Fin k → Fin m) × (Fin k → Fin n), g ∣ (A.submatrix rc.1 rc.2).det) ∧
      (∀ d : R,
        (∀ rc : (Fin k → Fin m) × (Fin k → Fin n), d ∣ (A.submatrix rc.1 rc.2).det) →
          d ∣ g) := Iff.rfl

/-- `IsMinorGCD` expressed in terms of divisibility of the minor ideal `A.minorIdeal k`. -/
theorem isMinorGCD_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) (g : R) :
    A.IsMinorGCD k g ↔
      A.minorIdeal k ≤ Ideal.span {g} ∧
        ∀ d : R, A.minorIdeal k ≤ Ideal.span {d} → d ∣ g := by
  have hle : ∀ x : R, A.minorIdeal k ≤ Ideal.span {x} ↔
      ∀ rc : (Fin k → Fin m) × (Fin k → Fin n), x ∣ (A.submatrix rc.1 rc.2).det := by
    intro x; rw [minorIdeal_le_iff]
    exact ⟨fun h rc ↦ Ideal.mem_span_singleton.1 (h rc.1 rc.2),
      fun h r c ↦ Ideal.mem_span_singleton.2 (h (r, c))⟩
  rw [isMinorGCD_def]; simp only [hle]

/-- `IsMinorGCD` is equivalent to the greatest common divisor condition over strictly increasing
order embeddings `(Fin k ↪o Fin m) × (Fin k ↪o Fin n)`. -/
theorem isMinorGCD_iff_orderEmb {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) (g : R) :
    A.IsMinorGCD k g ↔
      (∀ rc : (Fin k ↪o Fin m) × (Fin k ↪o Fin n), g ∣ (A.submatrix rc.1 rc.2).det) ∧
      (∀ d : R,
        (∀ rc : (Fin k ↪o Fin m) × (Fin k ↪o Fin n), d ∣ (A.submatrix rc.1 rc.2).det) →
          d ∣ g) := by
  have hle : ∀ x : R, A.minorIdeal k ≤ Ideal.span {x} ↔
      ∀ rc : (Fin k ↪o Fin m) × (Fin k ↪o Fin n), x ∣ (A.submatrix rc.1 rc.2).det := by
    intro x; rw [minorIdeal_eq_span_orderEmb, Ideal.span_le]
    exact ⟨fun h rc ↦ Ideal.mem_span_singleton.1 (h ⟨rc, rfl⟩),
      by rintro h _ ⟨rc, rfl⟩; exact Ideal.mem_span_singleton.2 (h rc)⟩
  rw [isMinorGCD_iff]; simp only [hle]

/-- Two matrices (even of different sizes) with the same minor ideal share the same minor GCDs. -/
theorem isMinorGCD_iff_of_minorIdeal_eq {m n m' n' k k' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : A.minorIdeal k = B.minorIdeal k') (g : R) :
    A.IsMinorGCD k g ↔ B.IsMinorGCD k' g := by rw [isMinorGCD_iff, isMinorGCD_iff, h]

/-- Over `[IsLeftCancelMulZero R]`, any two minor GCDs of `A` are associated. -/
theorem IsMinorGCD.associated_of_isMinorGCD [IsLeftCancelMulZero R] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {g g' : R}
    (hg : A.IsMinorGCD k g) (hg' : A.IsMinorGCD k g') : Associated g g' :=
  associated_of_dvd_dvd (hg'.2 g hg.1) (hg.2 g' hg'.1)

/-- Over an integral UFD, every matrix admits a greatest common divisor of its `k × k` minors. -/
theorem exists_isMinorGCD [IsDomain R] [UniqueFactorizationMonoid R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : ∃ g : R, A.IsMinorGCD k g := by
  classical
  have ⟨instNorm⟩ : Nonempty (NormalizationMonoid R) := inferInstance
  let instGCD : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  refine ⟨Finset.univ.gcd fun rc : (Fin k → Fin m) × (Fin k → Fin n) ↦
    (A.submatrix rc.1 rc.2).det, fun rc ↦ Finset.gcd_dvd (Finset.mem_univ rc),
    fun d hd ↦ Finset.dvd_gcd fun rc _ ↦ hd rc⟩

/-- Over `[IsLeftCancelMulZero R]`, corank minor GCDs are invariant up to associates under
`ExtElemEquiv U`. -/
theorem associated_of_extElemEquiv_of_isMinorGCD [IsLeftCancelMulZero R] {U : Subgroup Rˣ}
    {m n m' n' : ℕ} {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ExtElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) {d : ℕ} {g g' : R}
    (hg : A.IsMinorGCD (n - d) g) (hg' : B.IsMinorGCD (n' - d) g') : Associated g g' :=
  ((isMinorGCD_iff_of_minorIdeal_eq (corankMinorIdeal_eq_of_extElemEquiv h d) g).1
    hg).associated_of_isMinorGCD hg'

/-- Over `[IsLeftCancelMulZero R]`, corank minor GCDs are invariant up to associates under
`ElemEquiv U`. -/
theorem associated_of_elemEquiv_of_isMinorGCD [IsLeftCancelMulZero R] {U : Subgroup Rˣ}
    {m n m' n' : ℕ} {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) {d : ℕ} {g g' : R}
    (hg : A.IsMinorGCD (n - d) g) (hg' : B.IsMinorGCD (n' - d) g') : Associated g g' :=
  associated_of_extElemEquiv_of_isMinorGCD (elemEquiv_implies_extElemEquiv h) hg hg'

end MinorGCD

/-! ### Kernel linear equivalences -/

section KernelEquiv
variable {R : Type*} [CommRing R]

private lemma ker_mul_eq_of_isUnit_left {m n : ℕ} {A : Matrix (Fin m) (Fin n) R}
    {P : Matrix (Fin m) (Fin m) R} (hP : IsUnit P) :
    LinearMap.ker A.mulVecLin = LinearMap.ker (P * A).mulVecLin := by
  obtain ⟨u, rfl⟩ := hP
  ext v; simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  refine ⟨fun hv ↦ by rw [hv, mulVec_zero], fun hv ↦ ?_⟩
  simpa [mulVec_mulVec, ← Matrix.mul_assoc] using
    congrArg (fun x ↦ (u⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).val *ᵥ x) hv

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.addRow`. -/
def kerLinearEquivAddRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {i j : Fin m} (hij : i ≠ j) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.addRow c i j).mulVecLin :=
  LinearEquiv.ofEq _ _ <| by
    rw [addRow_eq_mul]; exact ker_mul_eq_of_isUnit_left (isUnit_one_add_single hij.symm c)

@[simp] theorem kerLinearEquivAddRow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {i j : Fin m} (hij : i ≠ j) (v : LinearMap.ker A.mulVecLin) :
    (kerLinearEquivAddRow A c hij v).val = v.val := rfl

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.addCol`. -/
def kerLinearEquivAddCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {j k : Fin n} (hjk : j ≠ k) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.addCol c j k).mulVecLin where
  toFun v := ⟨(1 + Matrix.single j k (-c)) *ᵥ v.val, by
    rw [LinearMap.mem_ker, mulVecLin_apply, addCol_eq_mul, mulVec_mulVec, Matrix.mul_assoc,
      one_add_single_mul_neg hjk c, Matrix.mul_one]
    exact LinearMap.mem_ker.1 v.property⟩
  invFun v := ⟨(1 + Matrix.single j k c) *ᵥ v.val, by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← addCol_eq_mul]
    exact LinearMap.mem_ker.1 v.property⟩
  left_inv v := Subtype.ext <| by
    dsimp only; rw [mulVec_mulVec, one_add_single_mul_neg hjk c, one_mulVec]
  right_inv v := Subtype.ext <| by
    dsimp only
    have hinv : (1 + Matrix.single j k (-c)) * (1 + Matrix.single j k c) = 1 := by
      simpa only [neg_neg] using one_add_single_mul_neg hjk (-c)
    rw [mulVec_mulVec, hinv, one_mulVec]
  map_add' u v := Subtype.ext <| by simpa using mulVec_add (1 + Matrix.single j k (-c)) u.val v.val
  map_smul' r v := Subtype.ext <| by simpa using mulVec_smul (1 + Matrix.single j k (-c)) r v.val

@[simp] theorem kerLinearEquivAddCol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {j k : Fin n} (hjk : j ≠ k) (v : LinearMap.ker A.mulVecLin) :
    (kerLinearEquivAddCol A c hjk v).val = (1 + Matrix.single j k (-c)) *ᵥ v.val := rfl

@[simp] theorem kerLinearEquivAddCol_symm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (c : R)
    {j k : Fin n} (hjk : j ≠ k) (v : LinearMap.ker (A.addCol c j k).mulVecLin) :
    ((kerLinearEquivAddCol A c hjk).symm v).val = (1 + Matrix.single j k c) *ᵥ v.val := rfl

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.scaleRow`. -/
def kerLinearEquivScaleRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) (i : Fin m) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.scaleRow u i).mulVecLin :=
  LinearEquiv.ofEq _ _ <| by
    rw [scaleRow_eq_mul]; exact ker_mul_eq_of_isUnit_left (isUnit_diagonal_update_unit u i)

@[simp] theorem kerLinearEquivScaleRow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (u : Rˣ)
    (i : Fin m) (v : LinearMap.ker A.mulVecLin) : (kerLinearEquivScaleRow A u i v).val = v.val :=
      rfl

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.swapRows`. -/
def kerLinearEquivSwapRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (i₁ i₂ : Fin m) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.swapRows i₁ i₂).mulVecLin :=
  LinearEquiv.ofEq _ _ <| by
    ext v; simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, mulVec, dotProduct,
      Pi.zero_apply, swapRows_apply]
    exact ⟨fun h a ↦ h (Equiv.swap i₁ i₂ a),
      fun h a ↦ by simpa using h (Equiv.swap i₁ i₂ a)⟩

@[simp] theorem kerLinearEquivSwapRows_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (i₁ i₂ : Fin m) (v : LinearMap.ker A.mulVecLin) :
    (kerLinearEquivSwapRows A i₁ i₂ v).val = v.val := rfl

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.swapCols`. -/
def kerLinearEquivSwapCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (j₁ j₂ : Fin n) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.swapCols j₁ j₂).mulVecLin where
  toFun v := ⟨v.val ∘ Equiv.swap j₁ j₂, by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext a
    have h := congrFun (LinearMap.mem_ker.1 v.property) a
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply] at h ⊢
    rw [← Equiv.sum_comp (Equiv.swap j₁ j₂) fun x ↦ A a x * v.val x] at h
    simpa [swapCols_apply] using h⟩
  invFun v := ⟨v.val ∘ Equiv.swap j₁ j₂, by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext a
    have h := congrFun (LinearMap.mem_ker.1 v.property) a
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply, swapCols_apply] at h ⊢
    rw [← Equiv.sum_comp (Equiv.swap j₁ j₂) fun x ↦
      A a (Equiv.swap j₁ j₂ x) * v.val x] at h
    simpa using h⟩
  left_inv v := Subtype.ext <| funext fun j ↦ by simp
  right_inv v := Subtype.ext <| funext fun j ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem kerLinearEquivSwapCols_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (j₁ j₂ : Fin n) (v : LinearMap.ker A.mulVecLin) :
    (kerLinearEquivSwapCols A j₁ j₂ v).val = v.val ∘ Equiv.swap j₁ j₂ := rfl

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.insertZeroRow`. -/
def kerLinearEquivInsertZeroRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker A.insertZeroRow.mulVecLin :=
  LinearEquiv.ofEq _ _ <| by
    ext v; simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, mulVec, dotProduct,
      Pi.zero_apply]
    exact ⟨fun h i ↦ Fin.lastCases (by simp) (fun a ↦ by simpa using h a) i,
      fun h a ↦ by simpa using h a.castSucc⟩

@[simp] theorem kerLinearEquivInsertZeroRow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (v : LinearMap.ker A.mulVecLin) : (kerLinearEquivInsertZeroRow A v).val = v.val := rfl

/-- Explicit `R`-linear equivalence on kernels induced by `Matrix.borderUnit`:
a vector `v ∈ ker A` extends uniquely to `Fin.snoc v (-((u⁻¹ : Rˣ) : R) * (w ⬝ᵥ v))`. -/
def kerLinearEquivBorderUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) (u : Rˣ) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.borderUnit w u).mulVecLin where
  toFun v := ⟨Fin.snoc v.val (-((u⁻¹ : Rˣ) : R) * (w ⬝ᵥ v.val)), by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext i
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply]
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp only [borderUnit_last_castSucc, Fin.snoc_castSucc, borderUnit_last_last, Fin.snoc_last]
      change w ⬝ᵥ v.val + (u : R) * (-((u⁻¹ : Rˣ) : R) * (w ⬝ᵥ v.val)) = 0
      rw [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
    · simp only [borderUnit_castSucc_castSucc, Fin.snoc_castSucc, borderUnit_castSucc_last,
        zero_mul, add_zero]
      exact congrFun (LinearMap.mem_ker.1 v.property) a⟩
  invFun v := ⟨Fin.init v.val, by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext a
    have h := congrFun (LinearMap.mem_ker.1 v.property) a.castSucc
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply,
      borderUnit_castSucc_castSucc, borderUnit_castSucc_last, zero_mul, add_zero] at h
    simpa [mulVec, dotProduct, Fin.init] using h⟩
  left_inv v := Subtype.ext <| funext fun j ↦ by simp [Fin.init]
  right_inv v := Subtype.ext <| by
    have hlast := congrFun (LinearMap.mem_ker.1 v.property) (Fin.last m)
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply,
      borderUnit_last_castSucc, borderUnit_last_last] at hlast
    have hvlast : v.val (Fin.last n) = -((u⁻¹ : Rˣ) : R) * (w ⬝ᵥ Fin.init v.val) := by
      have hmul : (u : R) * v.val (Fin.last n) = -(w ⬝ᵥ Fin.init v.val) := by
        have hdot : ∑ j : Fin n, w j * v.val j.castSucc = w ⬝ᵥ Fin.init v.val := rfl
        rw [hdot] at hlast; exact eq_neg_of_add_eq_zero_right hlast
      calc v.val (Fin.last n) = ((u⁻¹ : Rˣ) : R) * ((u : R) * v.val (Fin.last n)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : Rˣ) : R) * -(w ⬝ᵥ Fin.init v.val) := by rw [hmul]
        _ = -((u⁻¹ : Rˣ) : R) * (w ⬝ᵥ Fin.init v.val) := by ring
    funext j; refine Fin.lastCases (by simpa using hvlast.symm) (fun _ ↦ by simp [Fin.init]) j
  map_add' _ _ := Subtype.ext <| funext fun j ↦
    Fin.lastCases (by simp [dotProduct_add, mul_add]) (fun _ ↦ by simp) j
  map_smul' _ _ := Subtype.ext <| funext fun j ↦
    Fin.lastCases (by simp [dotProduct_smul, smul_eq_mul]; ring) (fun _ ↦ by simp) j

@[simp] theorem kerLinearEquivBorderUnit_apply_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) (u : Rˣ) (v : LinearMap.ker A.mulVecLin) (j : Fin n) :
    (kerLinearEquivBorderUnit A w u v).val j.castSucc = v.val j := by
      simp [kerLinearEquivBorderUnit]

@[simp] theorem kerLinearEquivBorderUnit_apply_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) (u : Rˣ) (v : LinearMap.ker A.mulVecLin) :
    (kerLinearEquivBorderUnit A w u v).val (Fin.last n) = -((u⁻¹ : Rˣ) : R) * (w ⬝ᵥ v.val) := by
  simp [kerLinearEquivBorderUnit]

@[simp] theorem kerLinearEquivBorderUnit_symm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (w : Fin n → R) (u : Rˣ) (v : LinearMap.ker (A.borderUnit w u).mulVecLin) (j : Fin n) :
    ((kerLinearEquivBorderUnit A w u).symm v).val j = v.val j.castSucc := rfl

/-- Every extended elementary step induces an `R`-linear equivalence on kernels. -/
theorem nonempty_kerLinearEquiv_of_extElemStep {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ExtElemStep U ⟨m, n, A⟩ ⟨m', n', B⟩) :
    Nonempty (LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker B.mulVecLin) := by
  cases h with
  | ofElem hstep =>
    cases hstep with
    | addRow A c hij => exact ⟨kerLinearEquivAddRow A c hij⟩
    | borderUnit A w _ => exact ⟨kerLinearEquivBorderUnit A w _⟩
    | addColPair A _ hjk _ _ => exact ⟨kerLinearEquivAddCol A 1 hjk⟩
    | scaleRow A _ i => exact ⟨kerLinearEquivScaleRow A _ i⟩
    | swapRows A i₁ i₂ => exact ⟨kerLinearEquivSwapRows A i₁ i₂⟩
    | swapCols A j₁ j₂ => exact ⟨kerLinearEquivSwapCols A j₁ j₂⟩
  | insertZeroRow A => exact ⟨kerLinearEquivInsertZeroRow A⟩

/-- Extended elementary equivalence `ExtElemEquiv U` preserves the `R`-module isomorphism class
of `LinearMap.ker A.mulVecLin`. -/
theorem nonempty_kerLinearEquiv_of_extElemEquiv {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ExtElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) :
    Nonempty (LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker B.mulVecLin) :=
  Relation.EqvGen.rec
    (motive := fun (X Y : Σ a b, Matrix (Fin a) (Fin b) R) _ ↦
      Nonempty (LinearMap.ker X.2.2.mulVecLin ≃ₗ[R] LinearMap.ker Y.2.2.mulVecLin))
    (fun _ _ hs ↦ nonempty_kerLinearEquiv_of_extElemStep hs)
    (fun _ ↦ ⟨LinearEquiv.refl R _⟩) (fun _ _ _ ⟨e⟩ ↦ ⟨e.symm⟩)
    (fun _ _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩) h

/-- Elementary equivalence `ElemEquiv U` preserves the `R`-module isomorphism class of
`LinearMap.ker A.mulVecLin`. -/
theorem nonempty_kerLinearEquiv_of_elemEquiv {U : Subgroup Rˣ} {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin m') (Fin n') R}
    (h : ElemEquiv U ⟨m, n, A⟩ ⟨m', n', B⟩) :
    Nonempty (LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker B.mulVecLin) :=
  nonempty_kerLinearEquiv_of_extElemEquiv (elemEquiv_implies_extElemEquiv h)

end KernelEquiv

end Matrix
