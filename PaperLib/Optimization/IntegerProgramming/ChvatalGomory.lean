module

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Chvátal–Gomory Closures, Schrijver Polyhedrality, and Gomory Vertex Separation

This module formalizes the elementary and iterated Chvátal–Gomory cutting-plane closures of subsets
and linear inequality systems in finite-dimensional coordinate spaces `n → ℝ`:

- Multiplier elementary Chvátal–Gomory closures `Matrix.cgClosure A b` of integer linear inequality
  systems, intrinsic geometric elementary closures `elemCGClosure P`, and $t$-fold iterated
  closures `iteratedCGClosure t P`.
- Representation independence `Matrix.cgClosure_eq_elemCGClosure` (for both real and integer
  half-space presentations, unconditionally whether empty or nonempty via `Matrix.farkas_affine`),
  the support-function supremum formula `mem_elemCGClosure_iff_sSup`, monotonicity, convexity,
  closedness, lattice-point invariance `iteratedCGClosure_inter_intPoints`, and containment of
  `integerHull P`.
- Schrijver's polyhedrality theorem (`Matrix.isRationalPolyhedron_cgClosure`,
  `isRationalPolyhedron_elemCGClosure`, `isRationalPolyhedron_iteratedCGClosure`) via $[0, 1)^m$
  fractional multiplier reduction and finite integer-normal bounding.
- Gomory fractional cutting-plane separation
  (`Matrix.exists_gomory_cut_of_mem_extremePoints_notMem_intPoints`,
  `notMem_elemCGClosure_of_mem_extremePoints_notMem_intPoints`) separating every non-integral
  extreme point of a rational polyhedron by a rational multiplier in $[0, 1)^m$.
- Nontrivial separation witnesses on `Fin 2 → ℝ` (`Set.Icc 0 (fun _ ↦ 1 / 2)`).

## Main declarations

- `Matrix.cgClosure`: multiplier elementary Chvátal–Gomory closure of an integer system
  `A *ᵥ x ≤ b`.
- `elemCGClosure`, `iteratedCGClosure`: intrinsic elementary and $t$-fold iterated Chvátal–Gomory
  closures of `P : Set (n → ℝ)`.
- `Matrix.cgClosure_eq_elemCGClosure`, `mem_elemCGClosure_iff_sSup`: representation independence and
  support-function characterization of `elemCGClosure`.
- `elemCGClosure_inter_intPoints`, `iteratedCGClosure_inter_intPoints`,
  `integerHull_subset_elemCGClosure`, `integerHull_subset_iteratedCGClosure`: exact preservation of
  `P ∩ intPoints n` and containment of `integerHull P`.
- `Matrix.isRationalPolyhedron_cgClosure`, `isRationalPolyhedron_elemCGClosure`,
  `isRationalPolyhedron_iteratedCGClosure`: Schrijver's theorem on rational polyhedrality of
  elementary and iterated Chvátal–Gomory closures.
- `Matrix.exists_gomory_cut_of_mem_extremePoints_notMem_intPoints`,
  `notMem_elemCGClosure_of_mem_extremePoints_notMem_intPoints`: Gomory fractional cutting-plane
  separation of non-integral extreme points.

## References

* Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik, *Improved Sample
  Complexity Bounds for Branch-and-Cut*, arXiv:2111.11207 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Private algebraic helpers -/

section Helpers

open scoped Matrix

private lemma transpose_mulVec_dotProduct {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (u : m → R) (x : n → R) :
    (Aᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma intCast_dotProduct_real {α : Type*} [Fintype α] (v w : α → ℤ) :
    ((v ⬝ᵥ w : ℤ) : ℝ) = (fun i ↦ (v i : ℝ)) ⬝ᵥ (fun i ↦ (w i : ℝ)) := by
  simp [dotProduct]

private lemma intCast_transpose_mulVec_real {m n : Type*} [Fintype m]
    (A : Matrix m n ℤ) (q : m → ℤ) :
    (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun i ↦ (q i : ℝ)) =
      fun j ↦ (((Aᵀ *ᵥ q) j : ℤ) : ℝ) := by
  ext j
  simp [Matrix.mulVec, dotProduct]

private lemma ratCast_transpose_mulVec_real {m n : Type*} [Fintype m]
    (A : Matrix m n ℤ) (u : m → ℚ) :
    (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun i ↦ (u i : ℝ)) =
      fun j ↦ ((((A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ u) j : ℚ) : ℝ) := by
  ext j
  simp [Matrix.mulVec, dotProduct]

private lemma isRationalPolyhedron_iInter {ι n : Type*} [Finite ι] [Finite n]
    {Q : ι → Set (n → ℝ)}
    (hQ : ∀ i, TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (Q i)) :
    TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (⋂ i, Q i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfin : (⋂ i, Q i) = ⋂ i ∈ (Finset.univ : Finset ι), Q i := by simp
  rw [hfin]
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun i s _ ih ↦ ?_
  rw [Finset.set_biInter_insert]
  exact (hQ i).inter ih

end Helpers

/-! ### Multiplier, elementary, and iterated Chvátal–Gomory closures -/

namespace Matrix

/-- The multiplier elementary Chvátal–Gomory closure $P'(A, b)$ of an integer linear inequality
system $A x \le b$ (`A : Matrix m n ℤ`, `b : m → ℤ`), intersecting `{x : n → ℝ | A_ℝ *ᵥ x ≤ b_ℝ}`
with all rounded inequalities $\langle c, x \rangle \le \lfloor \langle u, b \rangle \rfloor$ over
nonnegative real multipliers $u \in \mathbb{R}_{\ge 0}^m$ with $A^\top u = c \in \mathbb{Z}^n$. -/
def cgClosure {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    Set (n → ℝ) :=
  (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
    {x : n → ℝ | ∀ (u : m → ℝ) (c : n → ℤ), 0 ≤ u →
      (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = (fun j ↦ (c j : ℝ)) →
      (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊u ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ)}

/-- Definitional equality for `Matrix.cgClosure`. -/
lemma cgClosure_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) :
    A.cgClosure b =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
        {x : n → ℝ | ∀ (u : m → ℝ) (c : n → ℤ), 0 ≤ u →
          (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = (fun j ↦ (c j : ℝ)) →
          (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊u ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ)} :=
  rfl

/-- Membership in `A.cgClosure b` means satisfying `A_ℝ *ᵥ x ≤ b_ℝ` together with all rounded
nonnegative-multiplier Chvátal–Gomory cuts. -/
@[simp, grind =]
lemma mem_cgClosure_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} {b : m → ℤ} {x : n → ℝ} :
    x ∈ A.cgClosure b ↔
      x ∈ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
        ∀ (u : m → ℝ) (c : n → ℤ), 0 ≤ u →
          (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = (fun j ↦ (c j : ℝ)) →
          (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊u ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ) :=
  Iff.rfl

end Matrix

section Closures

/-- The intrinsic elementary Chvátal–Gomory closure $P'$ of a subset $P \subseteq \mathbb{R}^n$,
consisting of all points $x \in P$ satisfying $\langle c, x \rangle \le \lfloor \beta \rfloor$ for
every integer vector $c \in \mathbb{Z}^n$ and real bound $\beta \in \mathbb{R}$ valid on $P$. -/
def elemCGClosure {n : Type*} [Fintype n] (P : Set (n → ℝ)) : Set (n → ℝ) :=
  {x ∈ P | ∀ (c : n → ℤ) (β : ℝ),
    (∀ y ∈ P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) →
    (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊β⌋ : ℝ)}

/-- Definitional equality for `elemCGClosure`. -/
lemma elemCGClosure_def {n : Type*} [Fintype n] (P : Set (n → ℝ)) :
    elemCGClosure P =
      {x ∈ P | ∀ (c : n → ℤ) (β : ℝ),
        (∀ y ∈ P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊β⌋ : ℝ)} :=
  rfl

/-- Membership in `elemCGClosure P` means lying in `P` and satisfying every rounded valid
integer-normal inequality on `P`. -/
@[simp, grind =]
lemma mem_elemCGClosure_iff {n : Type*} [Fintype n] {P : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ elemCGClosure P ↔
      x ∈ P ∧ ∀ (c : n → ℤ) (β : ℝ),
        (∀ y ∈ P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β) →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊β⌋ : ℝ) :=
  Iff.rfl

/-- The $t$-th iterated Chvátal–Gomory closure $P^{(t)}$ of a subset $P \subseteq \mathbb{R}^n$,
defined by $t$-fold iteration of `elemCGClosure`. -/
def iteratedCGClosure {n : Type*} [Fintype n] (t : ℕ) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  elemCGClosure^[t] P

/-- Definitional equality for `iteratedCGClosure`. -/
lemma iteratedCGClosure_def {n : Type*} [Fintype n] (t : ℕ) (P : Set (n → ℝ)) :
    iteratedCGClosure t P = elemCGClosure^[t] P :=
  rfl

/-- The `0`-th iterated Chvátal–Gomory closure of `P` is `P` itself. -/
@[simp]
lemma iteratedCGClosure_zero {n : Type*} [Fintype n] (P : Set (n → ℝ)) :
    iteratedCGClosure 0 P = P :=
  rfl

/-- The `1`-st iterated Chvátal–Gomory closure of `P` is `elemCGClosure P`. -/
@[simp]
lemma iteratedCGClosure_one {n : Type*} [Fintype n] (P : Set (n → ℝ)) :
    iteratedCGClosure 1 P = elemCGClosure P :=
  rfl

/-- Applying `iteratedCGClosure` for `t + 1` steps applies `elemCGClosure` to the `t`-th iterated
closure: $P^{(t + 1)} = (P^{(t)})'$. -/
theorem iteratedCGClosure_succ' {n : Type*} [Fintype n] (t : ℕ) (P : Set (n → ℝ)) :
    iteratedCGClosure (t + 1) P = elemCGClosure (iteratedCGClosure t P) :=
  Function.iterate_succ_apply' elemCGClosure t P

/-- Addition law for iterated Chvátal–Gomory closures: $P^{(s + t)} = (P^{(t)})^{(s)}$. -/
theorem iteratedCGClosure_add {n : Type*} [Fintype n] (s t : ℕ) (P : Set (n → ℝ)) :
    iteratedCGClosure (s + t) P = iteratedCGClosure s (iteratedCGClosure t P) :=
  Function.iterate_add_apply elemCGClosure s t P

end Closures

/-! ### Representation independence, supremum formula, and lattice preservation -/

namespace Matrix

/-- For any real linear inequality system `A *ᵥ x ≤ b` (`A : Matrix m n ℝ`, `b : m → ℝ`), the
multiplier Chvátal–Gomory closure coincides unconditionally with the intrinsic elementary closure
`elemCGClosure (A.halfspacePolyhedron b)`, whether `A.halfspacePolyhedron b` is empty or
nonempty. -/
theorem halfspacePolyhedron_inter_cgCuts_eq_elemCGClosure {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    A.halfspacePolyhedron b ∩
      {x : n → ℝ | ∀ (u : m → ℝ) (c : n → ℤ), 0 ≤ u →
        Aᵀ *ᵥ u = (fun j ↦ (c j : ℝ)) →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊u ⬝ᵥ b⌋ : ℝ)} =
      elemCGClosure (A.halfspacePolyhedron b) := by
  by_cases hne : (A.halfspacePolyhedron b).Nonempty
  · have hfeas : ∃ x : n → ℝ, A *ᵥ x ≤ b := by
      rcases hne with ⟨x₀, hx₀⟩
      exact ⟨x₀, mem_halfspacePolyhedron_iff.mp hx₀⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_elemCGClosure_iff]
    refine and_congr_right fun _ ↦ ⟨fun hmult c β hvalid ↦ ?_, fun hcg u c hu hAu ↦ ?_⟩
    · have hvalid' : ∀ y : n → ℝ, A *ᵥ y ≤ b → (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β :=
        fun y hy ↦ hvalid y (mem_halfspacePolyhedron_iff.mpr hy)
      obtain ⟨u, hu, hAu, hub⟩ := (farkas_affine hfeas (fun j ↦ (c j : ℝ)) β).mp hvalid'
      exact (hmult u c hu hAu).trans (Int.cast_mono (Int.floor_mono hub))
    · refine hcg c (u ⬝ᵥ b) fun y hy ↦ ?_
      exact (farkas_affine hfeas (fun j ↦ (c j : ℝ)) (u ⬝ᵥ b)).mpr ⟨u, hu, hAu, le_rfl⟩
        y (mem_halfspacePolyhedron_iff.mp hy)
  · have hemp : A.halfspacePolyhedron b = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]
    ext x
    simp

/-- **Representation independence of Chvátal–Gomory closure.** For every integer linear inequality
system `A *ᵥ x ≤ b`, the multiplier closure `A.cgClosure b` equals the intrinsic elementary closure
`elemCGClosure` of its half-space polyhedron unconditionally. -/
theorem cgClosure_eq_elemCGClosure {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    A.cgClosure b =
      elemCGClosure ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) := by
  rw [cgClosure_def]
  exact halfspacePolyhedron_inter_cgCuts_eq_elemCGClosure _ _

end Matrix

section BasicProperties

variable {n : Type*} [Fintype n]

/-- On a nonempty set `P : Set (n → ℝ)`, membership in `elemCGClosure P` is characterized by
rounding the support function $\sup_{y \in P} \langle c, y \rangle$ for every integer normal
`c : n → ℤ` bounded above on `P`. -/
theorem mem_elemCGClosure_iff_sSup {P : Set (n → ℝ)} (hne : P.Nonempty) {x : n → ℝ} :
    x ∈ elemCGClosure P ↔
      x ∈ P ∧ ∀ c : n → ℤ,
        BddAbove ((fun y ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) '' P) →
        (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤
          (⌊sSup ((fun y ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) '' P)⌋ : ℝ) := by
  rw [mem_elemCGClosure_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hbdd ↦ ?_, fun h c β hβ ↦ ?_⟩
  · refine h c (sSup ((fun y ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) '' P)) fun y hy ↦ ?_
    exact le_csSup hbdd (Set.mem_image_of_mem _ hy)
  · have hub : β ∈ upperBounds ((fun y ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) '' P) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hβ y hy
    have hsup_le : sSup ((fun y ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ y) '' P) ≤ β :=
      csSup_le (hne.image _) hub
    exact (h c ⟨β, hub⟩).trans (Int.cast_mono (Int.floor_mono hsup_le))

/-- The elementary Chvátal–Gomory closure of the empty set is empty. -/
@[simp]
lemma elemCGClosure_empty :
    elemCGClosure (∅ : Set (n → ℝ)) = ∅ := by
  ext x
  simp

/-- Every iterated Chvátal–Gomory closure of the empty set is empty. -/
@[simp]
lemma iteratedCGClosure_empty (t : ℕ) :
    iteratedCGClosure t (∅ : Set (n → ℝ)) = ∅ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iteratedCGClosure_succ', ih, elemCGClosure_empty]

/-- The elementary Chvátal–Gomory closure of `P` is contained in `P`. -/
lemma elemCGClosure_subset {P : Set (n → ℝ)} :
    elemCGClosure P ⊆ P :=
  fun _ hx ↦ (mem_elemCGClosure_iff.mp hx).1

/-- Each step of the iterated Chvátal–Gomory hierarchy shrinks the set:
$P^{(t+1)} \subseteq P^{(t)}$. -/
lemma iteratedCGClosure_succ_subset (t : ℕ) (P : Set (n → ℝ)) :
    iteratedCGClosure (t + 1) P ⊆ iteratedCGClosure t P := by
  rw [iteratedCGClosure_succ']
  exact elemCGClosure_subset

/-- The iterated Chvátal–Gomory hierarchy `t ↦ iteratedCGClosure t P` is antitone in `t`. -/
theorem iteratedCGClosure_antitone (P : Set (n → ℝ)) :
    Antitone (fun t ↦ iteratedCGClosure t P) :=
  antitone_nat_of_succ_le fun t ↦ iteratedCGClosure_succ_subset t P

/-- Every iterated Chvátal–Gomory closure of `P` is contained in `P`. -/
lemma iteratedCGClosure_subset {t : ℕ} {P : Set (n → ℝ)} :
    iteratedCGClosure t P ⊆ P :=
  iteratedCGClosure_antitone P (Nat.zero_le t)

/-- `elemCGClosure` is monotone with respect to set inclusion. -/
theorem elemCGClosure_mono {P Q : Set (n → ℝ)} (h : P ⊆ Q) :
    elemCGClosure P ⊆ elemCGClosure Q := by
  intro x hx
  rcases mem_elemCGClosure_iff.mp hx with ⟨hxP, hcut⟩
  exact mem_elemCGClosure_iff.mpr ⟨h hxP, fun c β hvalid ↦ hcut c β fun y hy ↦ hvalid y (h hy)⟩

/-- `iteratedCGClosure t` is monotone with respect to set inclusion for every `t : ℕ`. -/
theorem iteratedCGClosure_mono {P Q : Set (n → ℝ)} (t : ℕ) (h : P ⊆ Q) :
    iteratedCGClosure t P ⊆ iteratedCGClosure t Q := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iteratedCGClosure_succ', iteratedCGClosure_succ']
    exact elemCGClosure_mono ih

/-- The elementary Chvátal–Gomory closure of a convex set is convex. -/
theorem convex_elemCGClosure {P : Set (n → ℝ)} (hP : Convex ℝ P) :
    Convex ℝ (elemCGClosure P) := by
  intro x hx z hz a b ha hb hab
  rcases mem_elemCGClosure_iff.mp hx with ⟨hxP, hx_cut⟩
  rcases mem_elemCGClosure_iff.mp hz with ⟨hzP, hz_cut⟩
  refine mem_elemCGClosure_iff.mpr ⟨hP hxP hzP ha hb hab, fun c β hvalid ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    a * ((fun j ↦ (c j : ℝ)) ⬝ᵥ x) + b * ((fun j ↦ (c j : ℝ)) ⬝ᵥ z)
      ≤ a * (⌊β⌋ : ℝ) + b * (⌊β⌋ : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx_cut c β hvalid) ha)
          (mul_le_mul_of_nonneg_left (hz_cut c β hvalid) hb)
    _ = (a + b) * (⌊β⌋ : ℝ) := by ring
    _ = (⌊β⌋ : ℝ) := by rw [hab, one_mul]

/-- Every iterated Chvátal–Gomory closure of a convex set is convex. -/
theorem convex_iteratedCGClosure {P : Set (n → ℝ)} (t : ℕ) (hP : Convex ℝ P) :
    Convex ℝ (iteratedCGClosure t P) := by
  induction t with
  | zero => exact hP
  | succ t ih =>
    rw [iteratedCGClosure_succ']
    exact convex_elemCGClosure ih

/-- The elementary Chvátal–Gomory closure of a closed set is closed. -/
theorem isClosed_elemCGClosure {P : Set (n → ℝ)} (hP : IsClosed P) :
    IsClosed (elemCGClosure P) := by
  have heq : elemCGClosure P =
      P ∩ ⋂ (c : n → ℤ) (β : ℝ) (_ : ∀ y ∈ P, (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ β),
        {x : n → ℝ | (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊β⌋ : ℝ)} := by
    ext x
    simp
  rw [heq]
  exact hP.inter (isClosed_iInter fun c ↦ isClosed_iInter fun β ↦ isClosed_iInter fun _ ↦
    (isRationalPolyhedron_setOf_int_dotProduct_le c ⌊β⌋).isRationalNormalPolyhedron.isClosed)

/-- Every iterated Chvátal–Gomory closure of a closed set is closed. -/
theorem isClosed_iteratedCGClosure {P : Set (n → ℝ)} (t : ℕ) (hP : IsClosed P) :
    IsClosed (iteratedCGClosure t P) := by
  induction t with
  | zero => exact hP
  | succ t ih =>
    rw [iteratedCGClosure_succ']
    exact isClosed_elemCGClosure ih

/-- Every integer point of `P` belongs to `elemCGClosure P`. -/
theorem inter_intPoints_subset_elemCGClosure {P : Set (n → ℝ)} :
    P ∩ intPoints n ⊆ elemCGClosure P := by
  rintro x ⟨hxP, hxZ⟩
  choose z hz using mem_intPoints_iff.mp hxZ
  refine mem_elemCGClosure_iff.mpr ⟨hxP, fun c β hvalid ↦ ?_⟩
  have hdot : (fun j ↦ (c j : ℝ)) ⬝ᵥ x = ((c ⬝ᵥ z : ℤ) : ℝ) := by
    have hx_eq : x = fun j ↦ (z j : ℝ) := funext fun j ↦ (hz j).symm
    rw [hx_eq, intCast_dotProduct_real]
  rw [hdot]
  exact Int.cast_le.mpr (Int.le_floor.mpr (hdot ▸ hvalid x hxP))

/-- `elemCGClosure` preserves the exact set of integer lattice points in `P`. -/
@[simp]
theorem elemCGClosure_inter_intPoints (P : Set (n → ℝ)) :
    elemCGClosure P ∩ intPoints n = P ∩ intPoints n :=
  Set.Subset.antisymm (Set.inter_subset_inter_left _ elemCGClosure_subset)
    (Set.subset_inter inter_intPoints_subset_elemCGClosure Set.inter_subset_right)

/-- Every iterated Chvátal–Gomory closure preserves the exact set of integer lattice points in
`P`. -/
@[simp]
theorem iteratedCGClosure_inter_intPoints (t : ℕ) (P : Set (n → ℝ)) :
    iteratedCGClosure t P ∩ intPoints n = P ∩ intPoints n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iteratedCGClosure_succ', elemCGClosure_inter_intPoints, ih]

/-- For a convex set `P`, its integer hull is contained in `elemCGClosure P`. -/
theorem integerHull_subset_elemCGClosure {P : Set (n → ℝ)} (hP : Convex ℝ P) :
    integerHull P ⊆ elemCGClosure P := by
  rw [integerHull_def]
  exact convexHull_min inter_intPoints_subset_elemCGClosure (convex_elemCGClosure hP)

/-- For a convex set `P`, its integer hull is contained in `iteratedCGClosure t P` for all
`t : ℕ`. -/
theorem integerHull_subset_iteratedCGClosure {P : Set (n → ℝ)} (t : ℕ) (hP : Convex ℝ P) :
    integerHull P ⊆ iteratedCGClosure t P := by
  rw [integerHull_def, ← iteratedCGClosure_inter_intPoints t P, ← integerHull_def]
  exact integerHull_subset_of_convex (convex_iteratedCGClosure t hP)

end BasicProperties

/-! ### Schrijver's polyhedrality theorem and Gomory fractional vertex separation -/

namespace Matrix

/-- For an integer system `A *ᵥ x ≤ b` (`A : Matrix m n ℤ`, `b : m → ℤ`), `A.cgClosure b` is cut
out inside `{x | A_ℝ *ᵥ x ≤ b_ℝ}` solely by fractional multipliers `u : m → ℝ` taking values in
`[0, 1)`. -/
theorem cgClosure_eq_halfspacePolyhedron_inter_Ico {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    A.cgClosure b =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
        {x : n → ℝ | ∀ (u : m → ℝ) (c : n → ℤ),
          (∀ i, 0 ≤ u i ∧ u i < 1) →
          (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = (fun j ↦ (c j : ℝ)) →
          (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (⌊u ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ)} := by
  ext x
  simp only [mem_cgClosure_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hxP ↦
    ⟨fun h u c hu ↦ h u c (fun i ↦ (hu i).1), fun h u c hu hAu ↦ ?_⟩
  let q : m → ℤ := fun i ↦ ⌊u i⌋
  let f : m → ℝ := fun i ↦ Int.fract (u i)
  have hu_decomp : u = (fun i ↦ (q i : ℝ)) + f :=
    funext fun i ↦ (Int.floor_add_fract (u i)).symm
  have hq_nonneg : ∀ i, 0 ≤ (q i : ℝ) := fun i ↦ by
    exact_mod_cast Int.floor_nonneg.mpr (hu i)
  have hf_Ico : ∀ i, 0 ≤ f i ∧ f i < 1 :=
    fun i ↦ ⟨Int.fract_nonneg (u i), Int.fract_lt_one (u i)⟩
  let cq : n → ℤ := Aᵀ *ᵥ q
  let d : n → ℤ := c - cq
  have hAq : (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun i ↦ (q i : ℝ)) = fun j ↦ (cq j : ℝ) :=
    intCast_transpose_mulVec_real A q
  have hAf : (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ f = fun j ↦ (d j : ℝ) := by
    ext j
    have hAu_j := congrFun hAu j
    rw [hu_decomp, mulVec_add, Pi.add_apply, hAq] at hAu_j
    simp only [d, Pi.sub_apply, Int.cast_sub]
    linarith
  have hd_le : (fun j ↦ (d j : ℝ)) ⬝ᵥ x ≤ (⌊f ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ) :=
    h f d hf_Ico hAf
  have hcq_le : (fun j ↦ (cq j : ℝ)) ⬝ᵥ x ≤ ((q ⬝ᵥ b : ℤ) : ℝ) := by
    rw [← congrFun (congrArg dotProduct hAq) x, transpose_mulVec_dotProduct,
      intCast_dotProduct_real]
    have hAx : (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ) :=
      mem_halfspacePolyhedron_iff.mp hxP
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hq_nonneg i)
  have hub_eq : u ⬝ᵥ (fun i ↦ (b i : ℝ)) = f ⬝ᵥ (fun i ↦ (b i : ℝ)) + ((q ⬝ᵥ b : ℤ) : ℝ) := by
    rw [hu_decomp, add_dotProduct, ← intCast_dotProduct_real, add_comm]
  have hfloor_eq : (⌊u ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ) =
      (⌊f ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ) + ((q ⬝ᵥ b : ℤ) : ℝ) := by
    rw [hub_eq, Int.floor_add_intCast, Int.cast_add]
  have hc_split : (fun j ↦ (c j : ℝ)) ⬝ᵥ x =
      (fun j ↦ (d j : ℝ)) ⬝ᵥ x + (fun j ↦ (cq j : ℝ)) ⬝ᵥ x := by
    have hc_eq : (fun j ↦ (c j : ℝ)) = (fun j ↦ (d j : ℝ)) + (fun j ↦ (cq j : ℝ)) := by
      ext j
      simp [d]
    rw [hc_eq, add_dotProduct]
  linarith

/-- **Schrijver's polyhedrality theorem (matrix form).** For every integer matrix `A : Matrix m n ℤ`
and integer vector `b : m → ℤ`, the elementary Chvátal–Gomory closure `A.cgClosure b` is a rational
polyhedron in `n → ℝ`. -/
theorem isRationalPolyhedron_cgClosure {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (A.cgClosure b) := by
  classical
  let A_R : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let b_R : m → ℝ := fun i ↦ (b i : ℝ)
  let validPair (d : n → ℤ) (f : m → ℝ) : Prop :=
    (∀ i, 0 ≤ f i ∧ f i < 1) ∧ A_Rᵀ *ᵥ f = fun j ↦ (d j : ℝ)
  let B : n → ℤ := fun j ↦ ∑ i : m, |A i j|
  have hd_mem_box {d : n → ℤ} {f : m → ℝ} (hv : validPair d f) :
      d ∈ Fintype.piFinset fun j : n ↦ Finset.Icc (-B j) (B j) := by
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc, ← abs_le]
    suffices hreal : ((|d j| : ℤ) : ℝ) ≤ (B j : ℝ) from Int.cast_le.mp hreal
    have hdj : (d j : ℝ) = ∑ i : m, (A i j : ℝ) * f i := by
      have := (congrFun hv.2 j).symm
      simpa only [A_R, mulVec, dotProduct, transpose_apply, map_apply] using this
    calc
      ((|d j| : ℤ) : ℝ) = |(d j : ℝ)| := by simp
      _ = |∑ i : m, (A i j : ℝ) * f i| := by rw [hdj]
      _ ≤ ∑ i : m, |(A i j : ℝ) * f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : m, ((|A i j| : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hv.1 i).1, Int.cast_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hv.1 i).2.le
      _ = (B j : ℝ) := by simp [B]
  let C_fin : Finset (n → ℤ) :=
    (Fintype.piFinset fun j : n ↦ Finset.Icc (-B j) (B j)).filter fun d ↦ ∃ f, validPair d f
  have hmem_C_fin {d : n → ℤ} : d ∈ C_fin ↔ ∃ f, validPair d f := by
    simp only [C_fin, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun ⟨f, hf⟩ ↦ ⟨hd_mem_box hf, f, hf⟩⟩
  let L : ℤ := -∑ i : m, |b i|
  have hL_le {f : m → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i < 1) : L ≤ ⌊f ⬝ᵥ b_R⌋ := by
    refine Int.le_floor.mpr ?_
    have hL_cast : (L : ℝ) = ∑ i : m, -|(b i : ℝ)| := by
      simp [L, Finset.sum_neg_distrib]
    rw [hL_cast]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : f i * -|(b i : ℝ)| ≤ f i * (b i : ℝ) :=
      mul_le_mul_of_nonneg_left (neg_abs_le (b i : ℝ)) (hf i).1
    have h2 : f i * |(b i : ℝ)| ≤ 1 * |(b i : ℝ)| :=
      mul_le_mul_of_nonneg_right (hf i).2.le (abs_nonneg _)
    linarith
  have hex_min (d : C_fin) :
      ∃ k : ℤ, (∃ f, validPair d.val f ∧ ⌊f ⬝ᵥ b_R⌋ = k) ∧
        ∀ z : ℤ, (∃ f, validPair d.val f ∧ ⌊f ⬝ᵥ b_R⌋ = z) → k ≤ z := by
    obtain ⟨f₀, hf₀⟩ := hmem_C_fin.mp d.property
    exact Int.exists_least_of_bdd
      ⟨L, fun z ⟨f, hf, hfz⟩ ↦ hfz ▸ hL_le hf.1⟩
      ⟨⌊f₀ ⬝ᵥ b_R⌋, f₀, hf₀, rfl⟩
  choose k_min hk_mem hk_le using hex_min
  have hcg_eq : A.cgClosure b =
      A_R.halfspacePolyhedron b_R ∩
        ⋂ d : C_fin, {x : n → ℝ | (fun j ↦ (d.val j : ℝ)) ⬝ᵥ x ≤ (k_min d : ℝ)} := by
    rw [A.cgClosure_eq_halfspacePolyhedron_inter_Ico b]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine and_congr_right fun _ ↦ ⟨fun h d ↦ ?_, fun h f d hf hAf ↦ ?_⟩
    · obtain ⟨f, hf, hfk⟩ := hk_mem d
      exact hfk ▸ h f d.val hf.1 hf.2
    · have hd : d ∈ C_fin := hmem_C_fin.mpr ⟨f, hf, hAf⟩
      have hmin : k_min ⟨d, hd⟩ ≤ ⌊f ⬝ᵥ b_R⌋ := hk_le ⟨d, hd⟩ _ ⟨f, ⟨hf, hAf⟩, rfl⟩
      exact (h ⟨d, hd⟩).trans (Int.cast_mono hmin)
  rw [hcg_eq]
  exact (isRationalPolyhedron_int_halfspacePolyhedron A b).inter
    (isRationalPolyhedron_iInter fun d ↦ isRationalPolyhedron_setOf_int_dotProduct_le d.val
        (k_min d))

/-- **Gomory fractional cutting-plane separation.** For every integer system `A *ᵥ x ≤ b`
(`A : Matrix m n ℤ`, `b : m → ℤ`) and every non-integral extreme point `x` of its half-space
polyhedron, there exists a rational fractional multiplier `u : m → ℚ` with `u i ∈ [0, 1)` for all
`i` and an integer normal `c : n → ℤ` such that `A_ℚᵀ *ᵥ u = c_ℚ` and the valid Chvátal–Gomory cut
`c_ℝ ⬝ᵥ y ≤ ⌊u_ℝ ⬝ᵥ b_ℝ⌋` strictly separates `x`. -/
theorem exists_gomory_cut_of_mem_extremePoints_notMem_intPoints {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) {x : n → ℝ}
    (hext : x ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hx : x ∉ intPoints n) :
    ∃ (u : m → ℚ) (c : n → ℤ),
      (∀ i, 0 ≤ u i ∧ u i < 1) ∧
      (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ u = (fun j ↦ (c j : ℚ)) ∧
      (⌊(fun i ↦ (u i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℝ) < (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
  classical
  let A_R : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let A_Q : Matrix m n ℚ := A.map (Int.cast : ℤ → ℚ)
  let b_R : m → ℝ := fun i ↦ (b i : ℝ)
  obtain ⟨_, hker_R⟩ := mem_extremePoints_halfspacePolyhedron_iff.mp hext
  rw [mem_intPoints_iff] at hx
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  let B : Matrix (m ⊕ m) n ℚ :=
    Matrix.of fun r j ↦
      match r with
      | Sum.inl i => if (A_R *ᵥ x) i = b_R i then A_Q i j else 0
      | Sum.inr i => if (A_R *ᵥ x) i = b_R i then -A_Q i j else 0
  have hB_farkas : ∀ w : n → ℚ, B *ᵥ w ≤ 0 → (Pi.single k 1 : n → ℚ) ⬝ᵥ w ≤ 0 := by
    intro w hw
    have hw_zero : (fun j ↦ (w j : ℝ)) = 0 := by
      refine hker_R (fun j ↦ (w j : ℝ)) fun i hi ↦ ?_
      have hB1 (j : n) : B (Sum.inl i) j = A_Q i j := by
        dsimp only [B, of_apply]
        split_ifs with h
        · rfl
        · exact False.elim (h hi)
      have hB2 (j : n) : B (Sum.inr i) j = -A_Q i j := by
        dsimp only [B, of_apply]
        split_ifs with h
        · rfl
        · exact False.elim (h hi)
      have h1 : (B *ᵥ w) (Sum.inl i) ≤ 0 := hw (Sum.inl i)
      have h2 : (B *ᵥ w) (Sum.inr i) ≤ 0 := hw (Sum.inr i)
      simp only [mulVec, dotProduct, hB1] at h1
      simp only [mulVec, dotProduct, hB2, neg_mul, Finset.sum_neg_distrib] at h2
      have hAQ_zero : ∑ j : n, A_Q i j * w j = 0 := le_antisymm h1 (neg_nonpos.mp h2)
      have hcast : (A_R *ᵥ fun j ↦ (w j : ℝ)) i = ((∑ j : n, A_Q i j * w j : ℚ) : ℝ) := by
        simp [A_R, A_Q, mulVec, dotProduct]
      rw [hcast, hAQ_zero, Rat.cast_zero]
    have hw_eq : w = 0 := funext fun j ↦ Rat.cast_eq_zero.mp (congrFun hw_zero j)
    simp [hw_eq]
  obtain ⟨u₀, _, hBu₀⟩ := (B.farkas_homogeneous (Pi.single k 1 : n → ℚ)).mpr hB_farkas
  let v : m → ℚ := fun i ↦
    if (A_R *ᵥ x) i = b_R i then u₀ (Sum.inl i) - u₀ (Sum.inr i) else 0
  have hv_inact (i : m) (hi : (A_R *ᵥ x) i ≠ b_R i) : v i = 0 := by
    dsimp only [v]
    split_ifs with h
    · exact False.elim (hi h)
    · rfl
  have hAv : A_Qᵀ *ᵥ v = (Pi.single k 1 : n → ℚ) := by
    rw [← hBu₀]
    ext j
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [B, v, of_apply]
    split_ifs <;> ring
  let q : m → ℤ := fun i ↦ ⌊v i⌋
  let u : m → ℚ := fun i ↦ Int.fract (v i)
  let c : n → ℤ := Pi.single k 1 - Aᵀ *ᵥ q
  have hAu : A_Qᵀ *ᵥ u = fun j ↦ (c j : ℚ) := by
    have hu_eq : u = v - fun i ↦ (q i : ℚ) := funext fun i ↦ (Int.self_sub_floor (v i)).symm
    rw [hu_eq, mulVec_sub, hAv]
    ext j
    have hsingle : (Pi.single k 1 : n → ℚ) j = (((Pi.single k 1 : n → ℤ) j : ℤ) : ℚ) := by
      by_cases hjk : j = k <;> simp [hjk]
    have hAq : (A_Qᵀ *ᵥ fun i ↦ (q i : ℚ)) j = (((Aᵀ *ᵥ q) j : ℤ) : ℚ) := by
      simp [A_Q, mulVec, dotProduct]
    simp only [c, Pi.sub_apply, hsingle, hAq, Int.cast_sub]
  refine ⟨u, c, fun i ↦ ⟨Int.fract_nonneg (v i), Int.fract_lt_one (v i)⟩, hAu, ?_⟩
  let u_R : m → ℝ := fun i ↦ (u i : ℝ)
  have hub_eq_cx : u_R ⬝ᵥ b_R = (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
    have hAu_R : A_Rᵀ *ᵥ u_R = fun j ↦ (c j : ℝ) := by
      rw [ratCast_transpose_mulVec_real, hAu]
      ext j
      simp
    rw [← congrFun (congrArg dotProduct hAu_R) x, transpose_mulVec_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (A_R *ᵥ x) i = b_R i
    · rw [hi]
    · have hu0 : u i = 0 := by simp [u, hv_inact i hi]
      simp [u_R, hu0]
  have hcx_eq : (fun j ↦ (c j : ℝ)) ⬝ᵥ x = x k - ((q ⬝ᵥ b : ℤ) : ℝ) := by
    have hc_cast : (fun j ↦ (c j : ℝ)) =
        (Pi.single k 1 : n → ℝ) - A_Rᵀ *ᵥ (fun i ↦ (q i : ℝ)) := by
      ext j
      have hsingle : (((Pi.single k 1 : n → ℤ) j : ℤ) : ℝ) = (Pi.single k 1 : n → ℝ) j := by
        by_cases hjk : j = k <;> simp [hjk]
      simp [c, A_R, intCast_transpose_mulVec_real, hsingle]
    have hqb : (fun i ↦ (q i : ℝ)) ⬝ᵥ (A_R *ᵥ x) = ((q ⬝ᵥ b : ℤ) : ℝ) := by
      rw [intCast_dotProduct_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (A_R *ᵥ x) i = b_R i
      · rw [hi]
      · have hq0 : q i = 0 := by simp [q, hv_inact i hi]
        simp [hq0]
    rw [hc_cast, sub_dotProduct, single_one_dotProduct, transpose_mulVec_dotProduct, hqb]
  refine lt_of_le_of_ne (hub_eq_cx ▸ Int.floor_le (u_R ⬝ᵥ b_R)) ?_
  intro heq
  refine hk (⌊u_R ⬝ᵥ b_R⌋ + q ⬝ᵥ b) ?_
  push_cast
  linarith [heq, hcx_eq]

/-- No non-integral extreme point of `{x | A_ℝ *ᵥ x ≤ b_ℝ}` belongs to `A.cgClosure b`. -/
theorem notMem_cgClosure_of_mem_extremePoints_notMem_intPoints {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℤ) (b : m → ℤ) {x : n → ℝ}
    (hext : x ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (hx : x ∉ intPoints n) :
    x ∉ A.cgClosure b := by
  obtain ⟨u, c, hu, hAu, hlt⟩ :=
    A.exists_gomory_cut_of_mem_extremePoints_notMem_intPoints b hext hx
  intro hmem
  have hAu_R : (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun i ↦ (u i : ℝ)) = fun j ↦ (c j : ℝ) := by
    rw [ratCast_transpose_mulVec_real, hAu]
    ext j
    simp
  have hle := (mem_cgClosure_iff.mp hmem).2 (fun i ↦ (u i : ℝ)) c
    (fun i ↦ Rat.cast_nonneg.mpr (hu i).1) hAu_R
  exact not_lt_of_ge hle hlt

end Matrix

section SchrijverAndGomory

variable {n : Type*} [Fintype n]

/-- **Schrijver's polyhedrality theorem.** The elementary Chvátal–Gomory closure `elemCGClosure P`
of any rational polyhedron `P : Set (n → ℝ)` is a rational polyhedron. -/
theorem isRationalPolyhedron_elemCGClosure {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (elemCGClosure P) := by
  obtain ⟨k, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_int_matrix.mp hP
  rw [← A.cgClosure_eq_elemCGClosure b]
  exact A.isRationalPolyhedron_cgClosure b

/-- Every iterated Chvátal–Gomory closure `iteratedCGClosure t P` of a rational polyhedron
`P : Set (n → ℝ)` is a rational polyhedron. -/
theorem isRationalPolyhedron_iteratedCGClosure (t : ℕ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (iteratedCGClosure t P) := by
  induction t with
  | zero => exact hP
  | succ t ih =>
    rw [iteratedCGClosure_succ']
    exact isRationalPolyhedron_elemCGClosure ih

/-- **Gomory vertex separation for rational polyhedra.** Every non-integral extreme point of a
rational polyhedron `P : Set (n → ℝ)` is strictly separated from `elemCGClosure P`. -/
theorem notMem_elemCGClosure_of_mem_extremePoints_notMem_intPoints {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {x : n → ℝ} (hext : x ∈ Set.extremePoints ℝ P) (hx : x ∉ intPoints n) :
    x ∉ elemCGClosure P := by
  obtain ⟨k, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_int_matrix.mp hP
  rw [← A.cgClosure_eq_elemCGClosure b]
  exact A.notMem_cgClosure_of_mem_extremePoints_notMem_intPoints b hext hx

end SchrijverAndGomory

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma isRationalPolyhedron_Icc_zero_half_fin_two :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2))
      (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) := by
  have h0 : (fun _ : Fin 2 ↦ ((0 : ℚ) : ℝ)) = 0 := by ext; simp
  have hhalf : (fun _ : Fin 2 ↦ ((1 / 2 : ℚ) : ℝ)) = fun _ ↦ 1 / 2 := by ext; simp
  rw [← h0, ← hhalf]
  exact isRationalPolyhedron_pi_Icc_rat (fun _ ↦ 0) (fun _ ↦ 1 / 2)

/-- Positive witness on `Fin 2 → ℝ`: the origin lies in the elementary Chvátal–Gomory closure of
the half-integer square `[0, 1/2]^2`. -/
theorem zero_mem_elemCGClosure_Icc_zero_half_fin_two :
    (0 : Fin 2 → ℝ) ∈ elemCGClosure (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) :=
  inter_intPoints_subset_elemCGClosure ⟨⟨le_rfl, fun _ ↦ by norm_num⟩, zero_mem_intPoints⟩

/-- Active extreme-point witness on `Fin 2 → ℝ`: `(1/2, 1/2)` is an extreme point of the
half-integer square `[0, 1/2]^2`. -/
theorem half_mem_extremePoints_Icc_zero_half_fin_two :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) := by
  rw [mem_extremePoints]
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩, fun y hy z hz hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  constructor <;> ext i
  · have hyi : y i ≤ 1 / 2 := hy.2 i
    have hzi : z i ≤ 1 / 2 := hz.2 i
    have hci : a * y i + b * z i = 1 / 2 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb i
    nlinarith
  · have hyi : y i ≤ 1 / 2 := hy.2 i
    have hzi : z i ≤ 1 / 2 := hz.2 i
    have hci : a * y i + b * z i = 1 / 2 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb i
    nlinarith

/-- Negative witness on `Fin 2 → ℝ`: the fractional vertex `(1/2, 1/2)` of `[0, 1/2]^2` is cut off
by `elemCGClosure`. -/
theorem half_notMem_elemCGClosure_Icc_zero_half_fin_two :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∉ elemCGClosure (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) :=
  notMem_elemCGClosure_of_mem_extremePoints_notMem_intPoints
    isRationalPolyhedron_Icc_zero_half_fin_two
    half_mem_extremePoints_Icc_zero_half_fin_two
    half_notMem_intPoints_fin_two

/-- Exact computation on `Fin 2 → ℝ`: the elementary Chvátal–Gomory closure of `[0, 1/2]^2`
collapses to the singleton `{0}`. -/
theorem elemCGClosure_Icc_zero_half_fin_two :
    elemCGClosure (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) = {0} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr zero_mem_elemCGClosure_Icc_zero_half_fin_two)
  rcases mem_elemCGClosure_iff.mp hx with ⟨hxIcc, hcut⟩
  rw [Set.mem_singleton_iff]
  ext i
  have hsingle_dot (y : Fin 2 → ℝ) :
      (fun j : Fin 2 ↦ (((Pi.single i 1 : Fin 2 → ℤ) j : ℤ) : ℝ)) ⬝ᵥ y = y i := by
    have hcast :
        (fun j : Fin 2 ↦ (((Pi.single i 1 : Fin 2 → ℤ) j : ℤ) : ℝ)) =
          (Pi.single i 1 : Fin 2 → ℝ) := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    rw [hcast, single_one_dotProduct]
  have hle : x i ≤ (⌊(1 / 2 : ℝ)⌋ : ℝ) := by
    rw [← hsingle_dot x]
    exact hcut (Pi.single i 1) (1 / 2) fun y hy ↦ (hsingle_dot y).trans_le (hy.2 i)
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfloor, Int.cast_zero] at hle
  exact le_antisymm hle (hxIcc.1 i)

/-- Strict shrinkage witness on `Fin 2 → ℝ`: `elemCGClosure` of `[0, 1/2]^2` is strictly smaller
than `[0, 1/2]^2`. -/
theorem elemCGClosure_Icc_zero_half_fin_two_ne_self :
    elemCGClosure (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) ≠
      Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2) := by
  intro heq
  refine half_notMem_elemCGClosure_Icc_zero_half_fin_two ?_
  rw [heq]
  exact ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩

/-- Combined nontrivial positive and negative separation witness for `elemCGClosure`. -/
theorem exists_nontrivial_elemCGClosure_separation :
    ∃ (n : Type) (_ : Fintype n) (P : Set (n → ℝ)) (x y : n → ℝ),
      Nontrivial (n → ℝ) ∧
        TauCeti.IsRationalPolyhedron
          (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P ∧
        x ∈ elemCGClosure P ∧ y ∈ P ∧ y ∉ elemCGClosure P ∧ elemCGClosure P ≠ P :=
  ⟨Fin 2, inferInstance, Set.Icc 0 (fun _ ↦ 1 / 2), 0, fun _ ↦ 1 / 2, inferInstance,
    isRationalPolyhedron_Icc_zero_half_fin_two,
    zero_mem_elemCGClosure_Icc_zero_half_fin_two,
    ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩,
    half_notMem_elemCGClosure_Icc_zero_half_fin_two,
    elemCGClosure_Icc_zero_half_fin_two_ne_self⟩

end Witnesses
