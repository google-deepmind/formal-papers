module

public import PaperLib.Combinatorics.Quiver.Coalgebra.Deconcat
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

/-!
# Completed Path Algebras of Quivers

For a quiver `Q` and a coefficient semiring `k`, the completed path algebra
`Quiver.CompletedPathAlgebra k Q` consists of arbitrary functions `TauCeti.Quiver.TotalPath Q → k`
on the total path space (formal possibly infinite linear combinations of directed paths in `Q`),
equipped with the later-factor-first convolution product over finite prefix--suffix splittings
`Quiver.Path.splitRight`. Unlike the finitely supported path algebra `TauCeti.pathAlgebra k Q`, the
multiplicative identity `1` exists unconditionally as the indicator of length-zero paths without
requiring vertex finiteness (`[Finite Q]`).

## Main declarations

* `Quiver.CompletedPathAlgebra`: the carrier `TauCeti.Quiver.TotalPath Q → k`, with
  pointwise additive,
  module, and `Nontrivial` instances, `coeff`, `mk`, `@[ext] ext`, `single`, `ofPath`, `ofArrow`,
  and `vertexIdempotent`.
* `Quiver.CompletedPathAlgebra.instSemiringCompletedPathAlgebra`,
  `Quiver.CompletedPathAlgebra.instRingCompletedPathAlgebra`,
  `Quiver.CompletedPathAlgebra.instAlgebraCompletedPathAlgebra`: unital semiring, ring, and
  `k`-algebra structures over arbitrary quivers via `coeff_one`, `coeff_algebraMap`, and
  `coeff_mul`, together with the finite-vertex decomposition `one_eq_sum_vertexIdempotent` and
  `completeOrthogonalIdempotents_vertexIdempotent`.
* `Quiver.CompletedPathAlgebra.single_mul_single`,
  `Quiver.CompletedPathAlgebra.ofPath_mul_ofPath_of_comp`,
  `Quiver.CompletedPathAlgebra.vertexIdempotent_mul_ofPath`,
  `Quiver.CompletedPathAlgebra.ofPath_mul_vertexIdempotent`,
  `Quiver.CompletedPathAlgebra.vertexIdempotent_mul_ofArrow`,
  `Quiver.CompletedPathAlgebra.ofArrow_mul_vertexIdempotent`,
  `Quiver.CompletedPathAlgebra.coeff_vertexIdempotent_mul`,
  `Quiver.CompletedPathAlgebra.coeff_mul_vertexIdempotent`, and
  `Quiver.CompletedPathAlgebra.eq_endpoints_of_corner_ne_zero`: basis path multiplication and
  idempotent corner identities.
* `Quiver.CompletedPathAlgebra.pathAlgebraToCompleted` and
  `Quiver.CompletedPathAlgebra.pathAlgebraToCompleted_injective`: canonical `k`-algebra
  embedding `pathAlgebra k Q →ₐ[k] CompletedPathAlgebra k Q` for finite-vertex quivers.
* `Quiver.CompletedPathAlgebra.geomSeriesOneLoop`,
  `Quiver.CompletedPathAlgebra.isUnit_one_sub_ofArrow_oneLoop`, and
  `Quiver.CompletedPathAlgebra.geomSeriesOneLoop_not_mem_range_pathAlgebraToCompleted`:
  concrete `[Nontrivial]` non-vacuity witness on `TauCeti.Quiver.OneLoop`.

## References

* Wen Chang, QuanYu Tang, *Obstructions to Jacobi-Finiteness of Quivers with Potentials*,
  arXiv:2609.11200 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Quiver

open _root_.TauCeti (pathAlgebra pathAlgebraBasis pathAlgebraBasis_repr_single)

universe u v w

/-- The completed path algebra of a quiver `Q` over `k`: arbitrary `k`-valued coefficient
functions on `TauCeti.Quiver.TotalPath Q`, equipped with convolution multiplication
over path splittings in the later-factor-first convention.

This is a semireducible type synonym so that instance search uses the path-convolution product
rather than pointwise multiplication on functions. -/
def CompletedPathAlgebra (k : Type w) (Q : Type u) [Quiver.{v} Q] : Type _ :=
  TauCeti.Quiver.TotalPath Q → k

namespace CompletedPathAlgebra

section Basic

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

/-- Zero series on `CompletedPathAlgebra k Q`, inherited pointwise from `k`. -/
instance [Zero k] : Zero (CompletedPathAlgebra k Q) :=
  inferInstanceAs (Zero (TauCeti.Quiver.TotalPath Q → k))

/-- Default inhabitant `0` of `CompletedPathAlgebra k Q`. -/
instance [Zero k] : Inhabited (CompletedPathAlgebra k Q) := ⟨0⟩

/-- A completed path algebra over a nontrivial coefficient type on a nonempty quiver is
nontrivial. -/
instance [Nontrivial k] [Nonempty Q] : Nontrivial (CompletedPathAlgebra k Q) := by
  obtain ⟨v⟩ := ‹Nonempty Q›; obtain ⟨a, b, hab⟩ := exists_pair_ne k
  exact ⟨⟨fun _ ↦ a, fun _ ↦ b, fun h ↦ hab (congrFun h ⟨v, v, _root_.Quiver.Path.nil⟩)⟩⟩

/-- The coefficient of a completed path-algebra series at an indexed path `x`. -/
def coeff (x : TauCeti.Quiver.TotalPath Q) (f : CompletedPathAlgebra k Q) : k := f x

/-- Construct a completed path-algebra series from its coefficient function on paths. -/
def mk (f : TauCeti.Quiver.TotalPath Q → k) : CompletedPathAlgebra k Q := f

@[simp] theorem coeff_mk (f : TauCeti.Quiver.TotalPath Q → k) (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (mk f) = f x := rfl

@[simp] theorem mk_coeff (f : CompletedPathAlgebra k Q) :
    mk (fun x ↦ coeff x f) = f := rfl

/-- Two completed path-algebra series are equal if all their path coefficients coincide. -/
@[ext] theorem ext {f g : CompletedPathAlgebra k Q}
    (h : ∀ x, coeff x f = coeff x g) : f = g := funext h

@[simp] theorem coeff_zero [Zero k] (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (0 : CompletedPathAlgebra k Q) = 0 := rfl

section AddCommMonoid

variable [AddCommMonoid k]

/-- Pointwise addition on `CompletedPathAlgebra k Q`. -/
instance : Add (CompletedPathAlgebra k Q) :=
  inferInstanceAs (Add (TauCeti.Quiver.TotalPath Q → k))

/-- Pointwise additive commutative monoid structure on `CompletedPathAlgebra k Q`. -/
instance : AddCommMonoid (CompletedPathAlgebra k Q) where
  __ := (inferInstance : AddCommMonoid (TauCeti.Quiver.TotalPath Q → k))
  toZero := inferInstance
  toAdd := inferInstance
  nsmul := fun n f ↦ (inferInstance : SMul ℕ (TauCeti.Quiver.TotalPath Q → k)).smul n f

@[simp] theorem coeff_add (x : TauCeti.Quiver.TotalPath Q) (f g : CompletedPathAlgebra k Q) :
    coeff x (f + g) = coeff x f + coeff x g := rfl

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (x : TauCeti.Quiver.TotalPath Q)
    (f : ι → CompletedPathAlgebra k Q) :
    coeff x (∑ i ∈ s, f i) = ∑ i ∈ s, coeff x (f i) := Finset.sum_apply x s f

/-- Pointwise module structure on `CompletedPathAlgebra k Q` over any scalar semiring acting
on `k`. -/
instance {S : Type*} [Semiring S] [Module S k] : Module S (CompletedPathAlgebra k Q) where
  __ := (inferInstance : Module S (TauCeti.Quiver.TotalPath Q → k))
  smul := fun r f ↦ (inferInstance : SMul S (TauCeti.Quiver.TotalPath Q → k)).smul r f

@[simp] theorem coeff_smul {S : Type*} [Semiring S] [Module S k]
    (x : TauCeti.Quiver.TotalPath Q) (r : S)
    (f : CompletedPathAlgebra k Q) : coeff x (r • f) = r • coeff x f := rfl

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup k]

/-- Pointwise additive commutative group structure on `CompletedPathAlgebra k Q`. -/
instance : AddCommGroup (CompletedPathAlgebra k Q) where
  __ := (inferInstance : AddCommGroup (TauCeti.Quiver.TotalPath Q → k))
  toAddCommMonoid := inferInstance
  zsmul := fun n f ↦ (inferInstance : SMul ℤ (TauCeti.Quiver.TotalPath Q → k)).smul n f

@[simp] theorem coeff_neg (x : TauCeti.Quiver.TotalPath Q) (f : CompletedPathAlgebra k Q) :
    coeff x (-f) = -coeff x f := rfl

@[simp] theorem coeff_sub (x : TauCeti.Quiver.TotalPath Q) (f g : CompletedPathAlgebra k Q) :
    coeff x (f - g) = coeff x f - coeff x g := rfl

end AddCommGroup

/-! ### Basis elements, arrows, and vertex idempotents -/

section Single

/-- The completed path-algebra series supported on a single path `x` with coefficient `c`. -/
noncomputable def single [Zero k] (x : TauCeti.Quiver.TotalPath Q) (c : k) :
    CompletedPathAlgebra k Q := by
  classical exact mk fun y ↦ if y = x then c else 0

@[simp] theorem coeff_single [Zero k] (x y : TauCeti.Quiver.TotalPath Q) (c : k)
    [Decidable (y = x)] :
    coeff y (single x c) = if y = x then c else 0 := by
  classical by_cases h : y = x <;> simp [coeff, single, mk, h]

@[simp] theorem coeff_single_same [Zero k] (x : TauCeti.Quiver.TotalPath Q) (c : k) :
    coeff x (single x c) = c := by classical simp

@[simp] theorem coeff_single_of_ne [Zero k] {x y : TauCeti.Quiver.TotalPath Q} (h : y ≠ x) (c : k) :
    coeff y (single x c) = 0 := by classical simp [h]

@[simp] theorem coeff_single_of_ne' [Zero k] {x y : TauCeti.Quiver.TotalPath Q} (h : x ≠ y)
    (c : k) :
    coeff y (single x c) = 0 := coeff_single_of_ne h.symm c

@[simp] theorem single_zero [Zero k] (x : TauCeti.Quiver.TotalPath Q) :
    (single x (0 : k) : CompletedPathAlgebra k Q) = 0 := by classical ext y; simp

/-- Single-path series are additive in their coefficient. -/
theorem single_add [AddCommMonoid k] (x : TauCeti.Quiver.TotalPath Q) (c d : k) :
    (single x (c + d) : CompletedPathAlgebra k Q) = single x c + single x d := by
  classical ext y; by_cases h : y = x <;> simp [h]

@[simp] theorem smul_single {S : Type*} [Semiring S] [AddCommMonoid k] [Module S k]
    (r : S) (x : TauCeti.Quiver.TotalPath Q) (c : k) :
    r • (single x c : CompletedPathAlgebra k Q) = single x (r • c) := by
  classical ext y; by_cases h : y = x <;> simp [h]

/-- The basis element of the completed path algebra attached to an indexed path `x`. -/
noncomputable def ofPath [Zero k] [One k] (x : TauCeti.Quiver.TotalPath Q) :
    CompletedPathAlgebra k Q := single x 1

/-- An indexed path element equals `single x 1`. -/
theorem ofPath_eq_single [Zero k] [One k] (x : TauCeti.Quiver.TotalPath Q) :
    (ofPath x : CompletedPathAlgebra k Q) = single x 1 := rfl

/-- A single-path series is its coefficient acting on `ofPath`. -/
theorem single_eq_smul_ofPath [Semiring k] (x : TauCeti.Quiver.TotalPath Q) (c : k) :
    (single x c : CompletedPathAlgebra k Q) = c • ofPath x := by
  rw [ofPath_eq_single, smul_single, smul_eq_mul, mul_one]

/-- The completed path-algebra element attached to an arrow `e : a ⟶ b`. -/
noncomputable def ofArrow [Zero k] [One k] {a b : Q} (e : a ⟶ b) :
    CompletedPathAlgebra k Q := ofPath ⟨a, b, e.toPath⟩

/-- An arrow element equals the basis element of its length-one path. -/
theorem ofArrow_eq_ofPath [Zero k] [One k] {a b : Q} (e : a ⟶ b) :
    (ofArrow e : CompletedPathAlgebra k Q) = ofPath ⟨a, b, e.toPath⟩ := rfl

variable (k) in
/-- The idempotent of the completed path algebra attached to a vertex `v`, given by the trivial
path at `v`. -/
noncomputable def vertexIdempotent [Zero k] [One k] (v : Q) : CompletedPathAlgebra k Q :=
  ofPath ⟨v, v, _root_.Quiver.Path.nil⟩

/-- A vertex idempotent equals `single` at the trivial path with coefficient `1`. -/
theorem vertexIdempotent_eq_single [Zero k] [One k] (v : Q) :
    vertexIdempotent k v =
      single (⟨v, v, _root_.Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath Q) (1 : k) := rfl

variable (k) in
/-- A vertex idempotent equals `ofPath` at the trivial path at `v`. -/
theorem vertexIdempotent_eq_ofPath [Zero k] [One k] (v : Q) :
    vertexIdempotent k v =
      ofPath (⟨v, v, _root_.Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath Q) := rfl

end Single

end Basic

/-! ### Multiplicative unit and convolution multiplication -/

section Semiring

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

/-- Multiplicative identity of `CompletedPathAlgebra k Q`, supported with coefficient `1` on all
length-zero paths (with no finiteness assumption on `Q`). -/
instance instOneCompletedPathAlgebra [Zero k] [One k] : One (CompletedPathAlgebra k Q) :=
  ⟨mk fun x ↦ if x.2.2.length = 0 then 1 else 0⟩

@[simp]
theorem coeff_one [Zero k] [One k] (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (1 : CompletedPathAlgebra k Q) = if x.2.2.length = 0 then 1 else 0 := rfl

/-- Convolution multiplication on `CompletedPathAlgebra k Q` in the later-factor-first convention,
summing over all right-indexed splittings `Quiver.Path.splitRight` of a path. -/
instance instMulCompletedPathAlgebra [AddCommMonoid k] [Mul k] :
    Mul (CompletedPathAlgebra k Q) :=
  ⟨fun f g ↦ mk fun x ↦
    ∑ j : Fin (x.2.2.length + 1),
      let s := x.2.2.splitRight j.val (Nat.lt_succ_iff.mp j.isLt)
      coeff ⟨s.1, x.2.1, s.2.2⟩ f * coeff ⟨x.1, s.1, s.2.1⟩ g⟩

/-- Coefficient formula for the convolution product in `CompletedPathAlgebra k Q`. -/
theorem coeff_mul [AddCommMonoid k] [Mul k] (x : TauCeti.Quiver.TotalPath Q)
    (f g : CompletedPathAlgebra k Q) :
    coeff x (f * g) =
      ∑ j : Fin (x.2.2.length + 1),
        let s := x.2.2.splitRight j.val (Nat.lt_succ_iff.mp j.isLt)
        coeff ⟨s.1, x.2.1, s.2.2⟩ f * coeff ⟨x.1, s.1, s.2.1⟩ g := rfl

section SemiringAxioms

variable [Semiring k]

private noncomputable def deconcatRightOr (x : TauCeti.Quiver.TotalPath Q) (i j : ℕ) :
    TauCeti.Quiver.TotalPath Q :=
  if hij : i + j = x.2.2.length then x.deconcatRight i j hij else x

private noncomputable def deconcatLeftOr (x : TauCeti.Quiver.TotalPath Q) (i j : ℕ) :
    TauCeti.Quiver.TotalPath Q :=
  if hij : i + j = x.2.2.length then x.deconcatLeft i j hij else x

private theorem deconcatRightOr_eq {x : TauCeti.Quiver.TotalPath Q} {i j : ℕ}
    (hij : i + j = x.2.2.length) : deconcatRightOr x i j = x.deconcatRight i j hij := by
  simp only [deconcatRightOr, hij, ↓reduceDIte]

private theorem deconcatLeftOr_eq {x : TauCeti.Quiver.TotalPath Q} {i j : ℕ}
    (hij : i + j = x.2.2.length) : deconcatLeftOr x i j = x.deconcatLeft i j hij := by
  simp only [deconcatLeftOr, hij, ↓reduceDIte]

private theorem deconcatRightOr_zero (x : TauCeti.Quiver.TotalPath Q) :
    deconcatRightOr x (x.2.2.length - 0) 0 = ⟨x.2.1, x.2.1, _root_.Quiver.Path.nil⟩ := by
  rw [deconcatRightOr_eq (by omega), TauCeti.Quiver.TotalPath.deconcatRight_zero_right]

private theorem deconcatLeftOr_zero (x : TauCeti.Quiver.TotalPath Q) :
    deconcatLeftOr x (x.2.2.length - 0) 0 = x := by
  rw [deconcatLeftOr_eq (by omega), TauCeti.Quiver.TotalPath.deconcatLeft_zero_right]

private theorem deconcatRightOr_self (x : TauCeti.Quiver.TotalPath Q) :
    deconcatRightOr x (x.2.2.length - x.2.2.length) x.2.2.length = x := by
  rw [deconcatRightOr_eq (by omega)]
  simpa only [Nat.sub_self] using TauCeti.Quiver.TotalPath.deconcatRight_zero_left x _ (zero_add _)

private theorem deconcatLeftOr_self (x : TauCeti.Quiver.TotalPath Q) :
    deconcatLeftOr x (x.2.2.length - x.2.2.length) x.2.2.length =
      ⟨x.1, x.1, _root_.Quiver.Path.nil⟩ := by
  rw [deconcatLeftOr_eq (by omega)]
  simpa only [Nat.sub_self] using TauCeti.Quiver.TotalPath.deconcatLeft_zero_left x _ (zero_add _)

private theorem deconcatLeftOr_deconcatLeftOr (x : TauCeti.Quiver.TotalPath Q) (i j m : ℕ)
    (h : i + j + m = x.2.2.length) :
    deconcatLeftOr (deconcatLeftOr x (i + j) m) i j = deconcatLeftOr x i (j + m) := by
  have h3 : i + (j + m) = x.2.2.length := by omega
  have h2 : i + j = (x.deconcatLeft (i + j) m h).2.2.length :=
    (TauCeti.Quiver.TotalPath.length_deconcatLeft x (i + j) m h).symm
  rw [deconcatLeftOr_eq h, deconcatLeftOr_eq h3, deconcatLeftOr_eq h2]
  exact TauCeti.Quiver.TotalPath.deconcatLeft_deconcatLeft x i j m h h2 h3

private theorem deconcatRightOr_deconcatLeftOr (x : TauCeti.Quiver.TotalPath Q) (i j m : ℕ)
    (h : i + j + m = x.2.2.length) :
    deconcatRightOr (deconcatLeftOr x (i + j) m) i j =
      deconcatLeftOr (deconcatRightOr x i (j + m)) j m := by
  have h3 : i + (j + m) = x.2.2.length := by omega
  have h2 : i + j = (x.deconcatLeft (i + j) m h).2.2.length :=
    (TauCeti.Quiver.TotalPath.length_deconcatLeft x (i + j) m h).symm
  have h4 : j + m = (x.deconcatRight i (j + m) h3).2.2.length :=
    (TauCeti.Quiver.TotalPath.length_deconcatRight x i (j + m) h3).symm
  rw [deconcatLeftOr_eq h, deconcatRightOr_eq h3, deconcatRightOr_eq h2, deconcatLeftOr_eq h4]
  exact TauCeti.Quiver.TotalPath.deconcatRight_deconcatLeft_eq_deconcatLeft_deconcatRight
    x i j m h h2 h3 h4

private theorem deconcatRightOr_deconcatRightOr (x : TauCeti.Quiver.TotalPath Q) (i j m : ℕ)
    (h : i + j + m = x.2.2.length) :
    deconcatRightOr (deconcatRightOr x i (j + m)) j m = deconcatRightOr x (i + j) m := by
  have h3 : i + (j + m) = x.2.2.length := by omega
  have h4 : j + m = (x.deconcatRight i (j + m) h3).2.2.length :=
    (TauCeti.Quiver.TotalPath.length_deconcatRight x i (j + m) h3).symm
  rw [deconcatRightOr_eq h3, deconcatRightOr_eq h, deconcatRightOr_eq h4]
  exact TauCeti.Quiver.TotalPath.deconcatRight_deconcatRight x i j m h h3 h4

private theorem coeff_mul_eq_sum_range (x : TauCeti.Quiver.TotalPath Q)
    (f g : CompletedPathAlgebra k Q) :
    coeff x (f * g) = ∑ j ∈ Finset.range (x.2.2.length + 1),
      coeff (deconcatRightOr x (x.2.2.length - j) j) f *
        coeff (deconcatLeftOr x (x.2.2.length - j) j) g := by
  rw [coeff_mul]
  let G : ℕ → k := fun j ↦ coeff (deconcatRightOr x (x.2.2.length - j) j) f *
    coeff (deconcatLeftOr x (x.2.2.length - j) j) g
  have h1 : (∑ j : Fin (x.2.2.length + 1),
      let s := x.2.2.splitRight j.val (Nat.lt_succ_iff.mp j.isLt)
      coeff ⟨s.1, x.2.1, s.2.2⟩ f * coeff ⟨x.1, s.1, s.2.1⟩ g) =
      ∑ j : Fin (x.2.2.length + 1), G j.val := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : x.2.2.length - j.val + j.val = x.2.2.length := by
      have := Nat.lt_succ_iff.mp j.isLt; omega
    simp only [G, deconcatRightOr_eq hsum, deconcatLeftOr_eq hsum,
      TauCeti.Quiver.TotalPath.deconcatRight_def, TauCeti.Quiver.TotalPath.deconcatLeft_def]
  rw [h1, Fin.sum_univ_eq_sum_range G]

private theorem zero_mul_aux (f : CompletedPathAlgebra k Q) : 0 * f = 0 := by
  ext x; simp [coeff_mul]

private theorem mul_zero_aux (f : CompletedPathAlgebra k Q) : f * 0 = 0 := by
  ext x; simp [coeff_mul]

private theorem mul_add_aux (f g h : CompletedPathAlgebra k Q) :
    f * (g + h) = f * g + f * h := by ext x; simp [coeff_mul, mul_add, Finset.sum_add_distrib]

private theorem add_mul_aux (f g h : CompletedPathAlgebra k Q) :
    (f + g) * h = f * h + g * h := by ext x; simp [coeff_mul, add_mul, Finset.sum_add_distrib]

private theorem one_mul_aux (f : CompletedPathAlgebra k Q) : 1 * f = f := by
  ext x; rw [coeff_mul_eq_sum_range, Finset.sum_eq_single 0]
  · rw [deconcatRightOr_zero, deconcatLeftOr_zero]; simp
  · intro j hj hj0; have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [deconcatRightOr_eq (by omega), coeff_one, TauCeti.Quiver.TotalPath.length_deconcatRight]
    simp [hj0]
  · simp

private theorem mul_one_aux (f : CompletedPathAlgebra k Q) : f * 1 = f := by
  ext x; rw [coeff_mul_eq_sum_range, Finset.sum_eq_single x.2.2.length]
  · rw [deconcatRightOr_self, deconcatLeftOr_self]; simp
  · intro j hj hjlen
    have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : x.2.2.length - j ≠ 0 := by omega
    rw [deconcatLeftOr_eq (by omega), coeff_one, TauCeti.Quiver.TotalPath.length_deconcatLeft]
    simp [hsub]
  · simp

private theorem mul_assoc_aux (f g h : CompletedPathAlgebra k Q) : f * g * h = f * (g * h) := by
  ext x
  let L : ℕ → ℕ → k := fun j m ↦
    coeff (deconcatRightOr (deconcatRightOr x (x.2.2.length - j) j) (j - m) m) f *
      coeff (deconcatLeftOr (deconcatRightOr x (x.2.2.length - j) j) (j - m) m) g *
      coeff (deconcatLeftOr x (x.2.2.length - j) j) h
  let R : ℕ → ℕ → k := fun i m ↦ coeff (deconcatRightOr x (x.2.2.length - i) i) f *
    (coeff (deconcatRightOr (deconcatLeftOr x (x.2.2.length - i) i) (x.2.2.length - i - m) m) g *
      coeff (deconcatLeftOr (deconcatLeftOr x (x.2.2.length - i) i) (x.2.2.length - i - m) m) h)
  have hLHS : coeff x (f * g * h) =
      ∑ p ∈ (Finset.range (x.2.2.length + 1)).sigma (fun j ↦ Finset.range (j + 1)), L p.1 p.2 := by
    rw [coeff_mul_eq_sum_range, ← Finset.sum_sigma' (f := L)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsum : x.2.2.length - j + j = x.2.2.length := by omega
    rw [coeff_mul_eq_sum_range, deconcatRightOr_eq hsum,
      TauCeti.Quiver.TotalPath.length_deconcatRight, ← deconcatRightOr_eq hsum, Finset.sum_mul]
  have hRHS : coeff x (f * (g * h)) = ∑ p ∈ (Finset.range (x.2.2.length + 1)).sigma
      (fun i ↦ Finset.range (x.2.2.length - i + 1)), R p.1 p.2 := by
    rw [coeff_mul_eq_sum_range, ← Finset.sum_sigma' (f := R)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum : x.2.2.length - i + i = x.2.2.length := by omega
    rw [coeff_mul_eq_sum_range, deconcatLeftOr_eq hsum,
      TauCeti.Quiver.TotalPath.length_deconcatLeft, ← deconcatLeftOr_eq hsum, Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun ⟨j, m⟩ hjm ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hjm ⊢; omega)
    (fun ⟨i, m⟩ him ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at him ⊢; omega)
    (fun ⟨j, m⟩ hjm ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hjm
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun ⟨i, m⟩ him ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at him
      exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left i m)))
    (fun ⟨j, m⟩ hjm ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hjm
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp hjm.2
      have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp hjm.1
      have hsum : (x.2.2.length - j) + (j - m) + m = x.2.2.length := by omega
      have hR := deconcatRightOr_deconcatRightOr x (x.2.2.length - j) (j - m) m hsum
      have hM := deconcatRightOr_deconcatLeftOr x (x.2.2.length - j) (j - m) m hsum
      have hL := deconcatLeftOr_deconcatLeftOr x (x.2.2.length - j) (j - m) m hsum
      have h1 : j - m + m = j := by omega
      have h2 : x.2.2.length - j + (j - m) = x.2.2.length - m := by omega
      have h3 : x.2.2.length - m - (j - m) = x.2.2.length - j := by omega
      rw [h1, h2] at hR hM hL; dsimp only [L, R]; rw [h3, hR, ← hM, hL, mul_assoc])

/-- Associative unital semiring structure on `CompletedPathAlgebra k Q` for an arbitrary quiver
`Q` and semiring `k`. -/
instance instSemiringCompletedPathAlgebra : Semiring (CompletedPathAlgebra k Q) where
  __ := (inferInstance : AddCommMonoid (CompletedPathAlgebra k Q))
  toAddCommMonoid := inferInstance
  toOne := inferInstance
  toMul := inferInstance
  natCast n := mk fun x ↦ if x.2.2.length = 0 then (n : k) else 0
  natCast_zero := by ext x; simp
  natCast_succ n := by ext x; by_cases h : x.2.2.length = 0 <;> simp [h]
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  left_distrib := by exact mul_add_aux
  right_distrib := by exact add_mul_aux
  one_mul := by exact one_mul_aux
  mul_one := by exact mul_one_aux
  mul_assoc := by exact mul_assoc_aux

@[simp] theorem coeff_natCast (n : ℕ) (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (n : CompletedPathAlgebra k Q) = if x.2.2.length = 0 then (n : k) else 0 := rfl

/-- Left scalar action from `k` associates with convolution multiplication on
`CompletedPathAlgebra k Q`. -/
instance : IsScalarTower k (CompletedPathAlgebra k Q) (CompletedPathAlgebra k Q) where
  smul_assoc r f g := by
    ext x; simp only [coeff_smul, coeff_mul, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Over a nontrivial semiring `k`, every vertex idempotent is nonzero. -/
@[simp] theorem vertexIdempotent_ne_zero [Nontrivial k] (v : Q) :
    (vertexIdempotent k v : CompletedPathAlgebra k Q) ≠ 0 := by
  intro h
  have h0 := congrArg (coeff ⟨v, v, _root_.Quiver.Path.nil⟩) h
  rw [vertexIdempotent_eq_single, coeff_single_same, coeff_zero] at h0
  exact one_ne_zero h0

/-- The constant-path coefficient at `v` is multiplicative on `CompletedPathAlgebra k Q`. -/
@[simp] theorem coeff_mul_nil (v : Q) (f g : CompletedPathAlgebra k Q) :
    coeff ⟨v, v, _root_.Quiver.Path.nil⟩ (f * g) =
      coeff ⟨v, v, _root_.Quiver.Path.nil⟩ f * coeff ⟨v, v, _root_.Quiver.Path.nil⟩ g := by
  rw [coeff_mul_eq_sum_range]
  have hlen : (⟨v, v, _root_.Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath Q).2.2.length = 0 := rfl
  simp only [hlen, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
  rw [deconcatRightOr_eq (by simp [hlen]), deconcatLeftOr_eq (by simp [hlen]),
    TauCeti.Quiver.TotalPath.deconcatRight_zero_right,
    TauCeti.Quiver.TotalPath.deconcatLeft_zero_right]

/-! ### Basis path multiplication and idempotent corner identities -/

/-- Multiplying two composable single-path series concatenates their paths in later-factor-first
order. -/
theorem single_mul_single_of_comp {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) (r s : k) :
    (single (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath Q) r * single ⟨c, a, q⟩ s :
        CompletedPathAlgebra k Q) = single ⟨c, b, q.comp p⟩ (r * s) := by
  classical
  ext z
  by_cases hz : z = ⟨c, b, q.comp p⟩
  · subst hz; rw [coeff_single_same, coeff_mul_eq_sum_range, Finset.sum_eq_single p.length]
    · have hsum : (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q).2.2.length - p.length + p.length =
          (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q).2.2.length := by simp
      have hdec : TauCeti.Quiver.TotalPath.deconcat (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q)
          ((⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q).2.2.length - p.length) p.length hsum =
          (⟨c, a, q⟩, ⟨a, b, p⟩) := by simp
      rw [deconcatRightOr_eq hsum, deconcatLeftOr_eq hsum,
        show TauCeti.Quiver.TotalPath.deconcatRight
            (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q) _ _ hsum =
          ⟨a, b, p⟩ from congrArg Prod.snd hdec,
        show TauCeti.Quiver.TotalPath.deconcatLeft
            (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q) _ _ hsum =
          ⟨c, a, q⟩ from congrArg Prod.fst hdec, coeff_single_same, coeff_single_same]
    · intro j hj hjp
      have hj_le : j ≤ (⟨c, b, q.comp p⟩ : TauCeti.Quiver.TotalPath Q).2.2.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [deconcatRightOr_eq (by omega), coeff_single_of_ne, zero_mul]
      exact fun he ↦ hjp (by
        have hlen := congrArg (fun w : TauCeti.Quiver.TotalPath Q ↦ w.2.2.length) he
        rwa [TauCeti.Quiver.TotalPath.length_deconcatRight] at hlen)
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by simp)) hmem
  · rw [coeff_single_of_ne hz, coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ z.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsum : z.2.2.length - j + j = z.2.2.length := by omega
    rw [deconcatRightOr_eq hsum, deconcatLeftOr_eq hsum]
    by_cases h₁ : z.deconcatRight (z.2.2.length - j) j hsum = ⟨a, b, p⟩
    · by_cases h₂ : z.deconcatLeft (z.2.2.length - j) j hsum = ⟨c, a, q⟩
      · exfalso; apply hz
        have hmul := TauCeti.Quiver.TotalPath.mul?_deconcatRight_deconcatLeft z
          (z.2.2.length - j) j hsum
        rw [h₁, h₂, TauCeti.Quiver.TotalPath.mul?_mk, Option.some.injEq] at hmul; exact hmul.symm
      · rw [coeff_single_of_ne h₂, mul_zero]
    · rw [coeff_single_of_ne h₁, zero_mul]

/-- The product of two single-path series that are not composable vanishes. -/
theorem single_mul_single_of_not_composable {x y : TauCeti.Quiver.TotalPath Q} (h : y.2.1 ≠ x.1)
    (r s : k) : (single x r * single y s : CompletedPathAlgebra k Q) = 0 := by
  classical
  ext z; rw [coeff_zero, coeff_mul_eq_sum_range]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ z.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum : z.2.2.length - j + j = z.2.2.length := by omega
  rw [deconcatRightOr_eq hsum, deconcatLeftOr_eq hsum]
  by_cases h₁ : z.deconcatRight (z.2.2.length - j) j hsum = x
  · have h₂ : z.deconcatLeft (z.2.2.length - j) j hsum ≠ y := fun he ↦ h <| by
      have hx1 : (z.deconcatRight (z.2.2.length - j) j hsum).1 = x.1 := congrArg Sigma.fst h₁
      have hy2 : (z.deconcatLeft (z.2.2.length - j) j hsum).2.1 = y.2.1 :=
        congrArg (fun w : TauCeti.Quiver.TotalPath Q ↦ w.2.1) he
      exact hy2.symm.trans ((TauCeti.Quiver.TotalPath.deconcatLeft_snd_fst_eq_deconcatRight_fst
        z (z.2.2.length - j) j hsum).trans hx1)
    rw [coeff_single_of_ne h₂, mul_zero]
  · rw [coeff_single_of_ne h₁, zero_mul]

/-- The product of two single-path series is their concatenation in later-factor-first order when
composable, and `0` otherwise. -/
@[simp] theorem single_mul_single (x y : TauCeti.Quiver.TotalPath Q) (a b : k) :
    (single x a * single y b : CompletedPathAlgebra k Q) =
      (x.mul? y).elim 0 fun z ↦ single z (a * b) := by
  obtain ⟨u, v, p⟩ := x; obtain ⟨c, d, q⟩ := y; classical
  by_cases h : d = u
  · subst h; rw [TauCeti.Quiver.TotalPath.mul?_mk, Option.elim_some]
    exact single_mul_single_of_comp p q a b
  · rw [TauCeti.Quiver.TotalPath.mul?_eq_none h, Option.elim_none]
    exact single_mul_single_of_not_composable h a b

/-- Product of two basis path elements in terms of `TauCeti.Quiver.TotalPath.mul?`. -/
theorem ofPath_mul_ofPath (x y : TauCeti.Quiver.TotalPath Q) :
    (ofPath x * ofPath y : CompletedPathAlgebra k Q) = (x.mul? y).elim 0 fun z ↦ ofPath z := by
  simp only [ofPath_eq_single, single_mul_single, mul_one]

/-- Two composable basis paths multiply to their concatenation, later factor first. -/
@[simp] theorem ofPath_mul_ofPath_of_comp {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path c a) :
    (ofPath (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath Q) * ofPath ⟨c, a, q⟩ :
        CompletedPathAlgebra k Q) =
      ofPath ⟨c, b, q.comp p⟩ := by
  rw [ofPath_eq_single, ofPath_eq_single, ofPath_eq_single, single_mul_single_of_comp, one_mul]

/-- Two basis paths that do not meet multiply to zero. -/
@[simp] theorem ofPath_mul_ofPath_of_not_composable {x y : TauCeti.Quiver.TotalPath Q}
    (h : y.2.1 ≠ x.1) : (ofPath x * ofPath y : CompletedPathAlgebra k Q) = 0 := by
  rw [ofPath_eq_single, ofPath_eq_single]; exact single_mul_single_of_not_composable h 1 1

/-- The vertex idempotent at the target of a path acts as a left unit on its single-path
series. -/
@[simp] theorem vertexIdempotent_mul_single (x : TauCeti.Quiver.TotalPath Q) (r : k) :
    (vertexIdempotent k x.2.1 * single x r : CompletedPathAlgebra k Q) = single x r := by
  rw [vertexIdempotent_eq_single, single_mul_single, TauCeti.Quiver.TotalPath.mul?_nil_left,
    Option.elim_some, one_mul]

/-- The vertex idempotent at the source of a path acts as a right unit on its single-path
series. -/
@[simp] theorem single_mul_vertexIdempotent (x : TauCeti.Quiver.TotalPath Q) (r : k) :
    (single x r * vertexIdempotent k x.1 : CompletedPathAlgebra k Q) = single x r := by
  rw [vertexIdempotent_eq_single, single_mul_single, TauCeti.Quiver.TotalPath.mul?_nil_right,
    Option.elim_some, mul_one]

/-- The vertex idempotent at the target of a path is a left unit for its basis element. -/
@[simp] theorem vertexIdempotent_mul_ofPath {a b : Q} (p : _root_.Quiver.Path a b) :
    (vertexIdempotent k b * ofPath ⟨a, b, p⟩ : CompletedPathAlgebra k Q) = ofPath ⟨a, b, p⟩ :=
  vertexIdempotent_mul_single ⟨a, b, p⟩ 1

/-- The vertex idempotent at the source of a path is a right unit for its basis element. -/
@[simp] theorem ofPath_mul_vertexIdempotent {a b : Q} (p : _root_.Quiver.Path a b) :
    (ofPath ⟨a, b, p⟩ * vertexIdempotent k a : CompletedPathAlgebra k Q) = ofPath ⟨a, b, p⟩ :=
  single_mul_vertexIdempotent ⟨a, b, p⟩ 1

/-- A vertex idempotent not at the target of a path annihilates its basis element on the left. -/
@[simp] theorem vertexIdempotent_mul_ofPath_of_ne {v : Q} (x : TauCeti.Quiver.TotalPath Q)
    (h : v ≠ x.2.1) : (vertexIdempotent k v * ofPath x : CompletedPathAlgebra k Q) = 0 := by
  rw [vertexIdempotent_eq_single, ofPath_eq_single]
  exact single_mul_single_of_not_composable h.symm 1 1

/-- A vertex idempotent not at the source of a path annihilates its basis element on the
right. -/
@[simp] theorem ofPath_mul_vertexIdempotent_of_ne {v : Q} (x : TauCeti.Quiver.TotalPath Q)
    (h : v ≠ x.1) : (ofPath x * vertexIdempotent k v : CompletedPathAlgebra k Q) = 0 := by
  rw [ofPath_eq_single, vertexIdempotent_eq_single]
  exact single_mul_single_of_not_composable h 1 1

/-- Distinct vertex idempotents are orthogonal. -/
@[simp] theorem vertexIdempotent_mul_vertexIdempotent_of_ne {u v : Q} (h : u ≠ v) :
    (vertexIdempotent k u * vertexIdempotent k v : CompletedPathAlgebra k Q) = 0 := by
  rw [vertexIdempotent_eq_single, vertexIdempotent_eq_single]
  exact single_mul_single_of_not_composable h.symm 1 1

/-- Vertex idempotents are idempotent. -/
@[simp] theorem vertexIdempotent_mul_self (v : Q) :
    (vertexIdempotent k v * vertexIdempotent k v : CompletedPathAlgebra k Q) =
      vertexIdempotent k v := by
  rw [vertexIdempotent_eq_single, single_mul_single_of_comp, one_mul, _root_.Quiver.Path.comp_nil]

/-- The vertex idempotent at the target of an arrow is a left unit for it. -/
@[simp] theorem vertexIdempotent_mul_ofArrow {a b : Q} (e : a ⟶ b) :
    (vertexIdempotent k b * ofArrow e : CompletedPathAlgebra k Q) = ofArrow e :=
  vertexIdempotent_mul_ofPath e.toPath

/-- The vertex idempotent at the source of an arrow is a right unit for it. -/
@[simp] theorem ofArrow_mul_vertexIdempotent {a b : Q} (e : a ⟶ b) :
    (ofArrow e * vertexIdempotent k a : CompletedPathAlgebra k Q) = ofArrow e :=
  ofPath_mul_vertexIdempotent e.toPath

/-- A vertex idempotent not at the target of an arrow annihilates it on the left. -/
@[simp] theorem vertexIdempotent_mul_ofArrow_of_ne {v a b : Q} (e : a ⟶ b) (h : v ≠ b) :
    (vertexIdempotent k v * ofArrow e : CompletedPathAlgebra k Q) = 0 :=
  vertexIdempotent_mul_ofPath_of_ne ⟨a, b, e.toPath⟩ h

/-- A vertex idempotent not at the source of an arrow annihilates it on the right. -/
@[simp] theorem ofArrow_mul_vertexIdempotent_of_ne {v a b : Q} (e : a ⟶ b) (h : v ≠ a) :
    (ofArrow e * vertexIdempotent k v : CompletedPathAlgebra k Q) = 0 :=
  ofPath_mul_vertexIdempotent_of_ne ⟨a, b, e.toPath⟩ h

/-- When the vertex set is finite, the unit of `CompletedPathAlgebra k Q` equals the sum of the
vertex idempotents. -/
theorem one_eq_sum_vertexIdempotent [Fintype Q] :
    (1 : CompletedPathAlgebra k Q) = ∑ v : Q, vertexIdempotent k v := by
  classical
  ext ⟨a, b, p⟩
  rw [coeff_one, coeff_sum]
  by_cases hp : p.length = 0
  · obtain rfl : a = b := p.eq_of_length_zero hp
    obtain rfl : p = _root_.Quiver.Path.nil := p.eq_nil_of_length_zero hp
    simp only [_root_.Quiver.Path.length_nil, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp [vertexIdempotent_eq_single]
    · intro v _ hv
      rw [vertexIdempotent_eq_single, coeff_single_of_ne]
      exact fun h ↦ hv (congrArg Sigma.fst h).symm
    · simp
  · simp only [hp, ↓reduceIte]
    refine (Finset.sum_eq_zero fun v _ ↦ ?_).symm
    rw [vertexIdempotent_eq_single, coeff_single_of_ne]
    exact fun h ↦ hp (congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) h)

variable (k Q) in
/-- For a finite-vertex quiver, the vertex idempotents form a complete orthogonal family of
idempotents in `CompletedPathAlgebra k Q`. -/
theorem completeOrthogonalIdempotents_vertexIdempotent [Fintype Q] :
    CompleteOrthogonalIdempotents fun v : Q ↦
      (vertexIdempotent k v : CompletedPathAlgebra k Q) where
  idem v := vertexIdempotent_mul_self v
  ortho _ _ h := vertexIdempotent_mul_vertexIdempotent_of_ne h
  complete := one_eq_sum_vertexIdempotent.symm

/-- Left multiplication by `vertexIdempotent k v` keeps paths ending at `v` and kills all
others. -/
@[simp] theorem coeff_vertexIdempotent_mul (v : Q) (f : CompletedPathAlgebra k Q)
    (x : TauCeti.Quiver.TotalPath Q) [Decidable (x.2.1 = v)] :
    coeff x (vertexIdempotent k v * f) = if x.2.1 = v then coeff x f else 0 := by
  rw [coeff_mul_eq_sum_range]
  by_cases hb : x.2.1 = v
  · simp only [hb, ↓reduceIte]; rw [Finset.sum_eq_single 0]
    · rw [deconcatRightOr_zero, deconcatLeftOr_zero, hb, vertexIdempotent_eq_single,
        coeff_single_same, one_mul]
    · intro j hj hj0; have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [deconcatRightOr_eq (by omega), vertexIdempotent_eq_single, coeff_single_of_ne, zero_mul]
      exact fun h ↦ hj0 (by
        have hlen := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) h
        rwa [TauCeti.Quiver.TotalPath.length_deconcatRight] at hlen)
    · simp
  · simp only [hb, ↓reduceIte]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [deconcatRightOr_eq (by omega), vertexIdempotent_eq_single, coeff_single_of_ne, zero_mul]
    exact fun h ↦ hb (by
      have ht := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.1) h
      rwa [TauCeti.Quiver.TotalPath.deconcatRight_snd_fst] at ht)

/-- Right multiplication by `vertexIdempotent k v` keeps paths starting at `v` and kills all
others. -/
@[simp] theorem coeff_mul_vertexIdempotent (v : Q) (f : CompletedPathAlgebra k Q)
    (x : TauCeti.Quiver.TotalPath Q) [Decidable (x.1 = v)] :
    coeff x (f * vertexIdempotent k v) = if x.1 = v then coeff x f else 0 := by
  rw [coeff_mul_eq_sum_range]
  by_cases ha : x.1 = v
  · simp only [ha, ↓reduceIte]; rw [Finset.sum_eq_single x.2.2.length]
    · rw [deconcatRightOr_self, deconcatLeftOr_self, ha, vertexIdempotent_eq_single,
        coeff_single_same, mul_one]
    · intro j hj hjlen
      have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : x.2.2.length - j ≠ 0 := by omega
      rw [deconcatLeftOr_eq (by omega), vertexIdempotent_eq_single, coeff_single_of_ne, mul_zero]
      exact fun h ↦ hsub (by
        have hlen := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) h
        rwa [TauCeti.Quiver.TotalPath.length_deconcatLeft] at hlen)
    · simp
  · simp only [ha, ↓reduceIte]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [deconcatLeftOr_eq (by omega), vertexIdempotent_eq_single, coeff_single_of_ne, mul_zero]
    exact fun h ↦ ha (by
      have hs := congrArg Sigma.fst h
      rwa [TauCeti.Quiver.TotalPath.deconcatLeft_fst] at hs)

/-- If a nonzero element `r` lies simultaneously in the `(i, j)`-corner and the
`(i', j')`-corner, then `i = i'` and `j = j'`. -/
theorem eq_endpoints_of_corner_ne_zero {i j i' j' : Q} {r : CompletedPathAlgebra k Q}
    (hr : r ≠ 0) (h₁ : vertexIdempotent k i * r * vertexIdempotent k j = r)
    (h₂ : vertexIdempotent k i' * r * vertexIdempotent k j' = r) : i = i' ∧ j = j' := by
  classical
  have hx : ∃ x : TauCeti.Quiver.TotalPath Q, coeff x r ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hr (ext fun x ↦ by rw [hnone x, coeff_zero])
  obtain ⟨x, hx0⟩ := hx
  have endpoints_of (u v : Q) (huv : vertexIdempotent k u * r * vertexIdempotent k v = r) :
      x.2.1 = u ∧ x.1 = v := by
    have hr1 := congrArg (coeff x) huv
    rw [coeff_mul_vertexIdempotent, coeff_vertexIdempotent_mul] at hr1
    by_cases hx1 : x.1 = v
    · by_cases hx2 : x.2.1 = u
      · exact ⟨hx2, hx1⟩
      · simp [hx1, hx2] at hr1; exact absurd hr1.symm hx0
    · simp [hx1] at hr1; exact absurd hr1.symm hx0
  obtain ⟨hi, hj⟩ := endpoints_of i j h₁; obtain ⟨hi', hj'⟩ := endpoints_of i' j' h₂
  exact ⟨hi.symm.trans hi', hj.symm.trans hj'⟩

end SemiringAxioms

end Semiring

/-! ### Ring and algebra instances -/

section Ring

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

/-- Ring structure on `CompletedPathAlgebra k Q` over any coefficient ring `k`. -/
instance instRingCompletedPathAlgebra [Ring k] : Ring (CompletedPathAlgebra k Q) where
  __ := (inferInstance : AddCommGroup (CompletedPathAlgebra k Q))
  __ := (inferInstance : Semiring (CompletedPathAlgebra k Q))
  toSemiring := inferInstance
  intCast z := mk fun x ↦ if x.2.2.length = 0 then (z : k) else 0
  intCast_ofNat n := by ext x; simp
  intCast_negSucc n := by ext x; by_cases h : x.2.2.length = 0 <;> simp [h]

@[simp] theorem coeff_intCast [Ring k] (z : ℤ) (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (z : CompletedPathAlgebra k Q) = if x.2.2.length = 0 then (z : k) else 0 := rfl

end Ring

section Algebra

variable {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]

/-- Over a commutative coefficient semiring `k`, scalar multiplication commutes on the right with
convolution multiplication in `CompletedPathAlgebra k Q`. -/
instance : SMulCommClass k (CompletedPathAlgebra k Q) (CompletedPathAlgebra k Q) where
  smul_comm r f g := by
    ext x; simp only [coeff_smul, coeff_mul, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- `k`-algebra structure on `CompletedPathAlgebra k Q` over any commutative semiring `k`,
with no finiteness hypothesis on `Q`. -/
instance instAlgebraCompletedPathAlgebra : Algebra k (CompletedPathAlgebra k Q) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

@[simp] theorem coeff_algebraMap (r : k) (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (algebraMap k (CompletedPathAlgebra k Q) r) =
      if x.2.2.length = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, smul_eq_mul]
  split_ifs <;> simp

end Algebra

/-! ### Canonical embedding of the path algebra -/

section Embedding

open _root_.TauCeti

variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q] [Finite Q]

/-- Canonical `k`-algebra embedding of the finitely supported path algebra `pathAlgebra k Q` into
the completed path algebra `CompletedPathAlgebra k Q`. -/
noncomputable def pathAlgebraToCompleted :
    pathAlgebra k Q →ₐ[k] CompletedPathAlgebra k Q :=
  PathAlgebra.liftAlgHom k ofPath
    (fun {_ _ _} p q ↦ ofPath_mul_ofPath_of_comp p q)
    (fun {_ _} h ↦ ofPath_mul_ofPath_of_not_composable h)
    (by
      let _ := Fintype.ofFinite Q
      simpa only [vertexIdempotent_eq_ofPath] using one_eq_sum_vertexIdempotent.symm)

variable {k Q}

@[simp] theorem pathAlgebraToCompleted_ofPath (x : TauCeti.Quiver.TotalPath Q) :
    pathAlgebraToCompleted k Q (PathAlgebra.ofPath x) = ofPath x := by
  dsimp only [pathAlgebraToCompleted]
  apply PathAlgebra.liftAlgHom_ofPath
  · intro _ _ _ p q; exact ofPath_mul_ofPath_of_comp p q
  · intro _ _ h; exact ofPath_mul_ofPath_of_not_composable h

@[simp] theorem pathAlgebraToCompleted_single (x : TauCeti.Quiver.TotalPath Q) (c : k) :
    pathAlgebraToCompleted k Q (PathAlgebra.single x c) = single x c := by
  dsimp only [pathAlgebraToCompleted]
  rw [PathAlgebra.liftAlgHom_single, single_eq_smul_ofPath]
  · intro _ _ _ p q; exact ofPath_mul_ofPath_of_comp p q
  · intro _ _ h; exact ofPath_mul_ofPath_of_not_composable h

/-- The canonical embedding sends each arrow of `pathAlgebra k Q` to the corresponding arrow in
`CompletedPathAlgebra k Q`. Deliberately not tagged `@[simp]`, since
`TauCeti.PathAlgebra.ofArrow_eq_ofPath` rewrites the left-hand side. -/
theorem pathAlgebraToCompleted_ofArrow {a b : Q} (e : a ⟶ b) :
    pathAlgebraToCompleted k Q (PathAlgebra.ofArrow e) = ofArrow e := by
  rw [PathAlgebra.ofArrow_eq_ofPath, pathAlgebraToCompleted_ofPath, ofArrow_eq_ofPath]

@[simp] theorem pathAlgebraToCompleted_vertexIdempotent (v : Q) :
    pathAlgebraToCompleted k Q (PathAlgebra.vertexIdempotent k v) = vertexIdempotent k v := by
  rw [PathAlgebra.vertexIdempotent_eq_ofPath, pathAlgebraToCompleted_ofPath,
    vertexIdempotent_eq_ofPath]

@[simp] theorem coeff_pathAlgebraToCompleted (f : pathAlgebra k Q)
    (x : TauCeti.Quiver.TotalPath Q) :
    coeff x (pathAlgebraToCompleted k Q f) = (pathAlgebraBasis k Q).repr f x := by
  classical
  induction f using PathAlgebra.induction_linear with
  | zero => rw [map_zero, coeff_zero, map_zero, zero_apply]
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single y c =>
    rw [pathAlgebraToCompleted_single, pathAlgebraBasis_repr_single]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Finsupp.single_eq_of_ne h]

variable (k Q) in
/-- The canonical `k`-algebra map `pathAlgebra k Q →ₐ[k] CompletedPathAlgebra k Q` is
injective. -/
theorem pathAlgebraToCompleted_injective :
    Function.Injective (pathAlgebraToCompleted k Q) := by
  intro f g h
  apply (pathAlgebraBasis k Q).repr.injective
  ext x
  simpa [coeff_pathAlgebraToCompleted] using congrArg (coeff x) h

end Embedding

/-! ### Non-vacuity witness on the one-loop quiver -/

section OneLoopWitness

/-- The geometric series `∑_{n ≥ 0} α^n` in `CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop`,
having coefficient `1` on every directed path. -/
def geomSeriesOneLoop : CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop := fun _ ↦ 1

@[simp]
theorem coeff_geomSeriesOneLoop (x : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop) :
    coeff x geomSeriesOneLoop = 1 := rfl

private theorem oneLoop_totalPath_eq_of_length_one
    (x : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop)
    (hx : x.2.2.length = 1) :
    x = ⟨TauCeti.Quiver.OneLoop.vertex, TauCeti.Quiver.OneLoop.vertex,
      TauCeti.Quiver.OneLoop.loop.toPath⟩ := by
  obtain ⟨a, b, q⟩ := x
  cases a; cases b
  cases q with
  | nil => simp at hx
  | @cons c _ q' e =>
    cases c
    simp only [_root_.Quiver.Path.length_cons, Nat.add_eq_right] at hx
    obtain rfl : q' = _root_.Quiver.Path.nil := q'.eq_nil_of_length_zero hx
    obtain rfl := Subsingleton.elim e TauCeti.Quiver.OneLoop.loop
    rfl

private theorem coeff_ofArrow_loop_mul_geomSeriesOneLoop
    (x : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop) :
    coeff x (ofArrow TauCeti.Quiver.OneLoop.loop * geomSeriesOneLoop) =
      if x.2.2.length = 0 then 0 else 1 := by
  rw [coeff_mul_eq_sum_range]
  by_cases h0 : x.2.2.length = 0
  · simp only [h0, ↓reduceIte, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    rw [deconcatRightOr_eq (by omega), TauCeti.Quiver.TotalPath.deconcatRight_zero_right,
      ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_of_ne, zero_mul]
    exact fun h ↦ absurd
      (congrArg (fun z : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop ↦ z.2.2.length) h)
      (by simp)
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_eq_single 1]
    · have hsum : x.2.2.length - 1 + 1 = x.2.2.length := by omega
      rw [deconcatRightOr_eq hsum, oneLoop_totalPath_eq_of_length_one _
          (TauCeti.Quiver.TotalPath.length_deconcatRight x (x.2.2.length - 1) 1 hsum),
        coeff_geomSeriesOneLoop, mul_one, ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_same]
    · intro j hj hj1
      have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [deconcatRightOr_eq (by omega), ofArrow_eq_ofPath, ofPath_eq_single,
        coeff_single_of_ne, zero_mul]
      exact fun h ↦ hj1 (by
        have hlen := congrArg
          (fun z : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop ↦ z.2.2.length) h
        rw [TauCeti.Quiver.TotalPath.length_deconcatRight] at hlen; simpa using hlen)
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem coeff_geomSeriesOneLoop_mul_ofArrow_loop
    (x : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop) :
    coeff x (geomSeriesOneLoop * ofArrow TauCeti.Quiver.OneLoop.loop) =
      if x.2.2.length = 0 then 0 else 1 := by
  rw [coeff_mul_eq_sum_range]
  by_cases h0 : x.2.2.length = 0
  · simp only [h0, ↓reduceIte, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    rw [deconcatLeftOr_eq (by omega), TauCeti.Quiver.TotalPath.deconcatLeft_zero_right,
      ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_of_ne, mul_zero]
    exact fun h ↦ absurd
      (congrArg (fun z : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop ↦ z.2.2.length) h)
      (by simp [h0])
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_eq_single (x.2.2.length - 1)]
    · have hsum : x.2.2.length - (x.2.2.length - 1) + (x.2.2.length - 1) = x.2.2.length := by
        omega
      rw [deconcatLeftOr_eq hsum,
        oneLoop_totalPath_eq_of_length_one
          (x.deconcatLeft (x.2.2.length - (x.2.2.length - 1)) (x.2.2.length - 1) hsum)
          (by rw [TauCeti.Quiver.TotalPath.length_deconcatLeft]; omega),
        coeff_geomSeriesOneLoop, one_mul, ofArrow_eq_ofPath, ofPath_eq_single, coeff_single_same]
    · intro j hj hjp
      have hj_le : j ≤ x.2.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [deconcatLeftOr_eq (by omega), ofArrow_eq_ofPath, ofPath_eq_single,
        coeff_single_of_ne, mul_zero]
      intro h
      have hlen := congrArg
        (fun z : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop ↦ z.2.2.length) h
      have hloop_len : (⟨TauCeti.Quiver.OneLoop.vertex, TauCeti.Quiver.OneLoop.vertex,
          TauCeti.Quiver.OneLoop.loop.toPath⟩ :
            TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop).2.2.length = 1 := by
        simp
      rw [TauCeti.Quiver.TotalPath.length_deconcatLeft, hloop_len] at hlen; omega
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Left inverse identity `(1 - ofArrow TauCeti.Quiver.OneLoop.loop) * geomSeriesOneLoop = 1` in
`CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop`. -/
theorem one_sub_ofArrow_mul_geomSeriesOneLoop :
    (1 - ofArrow TauCeti.Quiver.OneLoop.loop : CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) *
      geomSeriesOneLoop = 1 := by
  ext x
  rw [sub_mul, one_mul, coeff_sub, coeff_geomSeriesOneLoop,
    coeff_ofArrow_loop_mul_geomSeriesOneLoop, coeff_one]
  split_ifs <;> norm_num

/-- Right inverse identity `geomSeriesOneLoop * (1 - ofArrow TauCeti.Quiver.OneLoop.loop) = 1` in
`CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop`. -/
theorem geomSeriesOneLoop_mul_one_sub_ofArrow :
    geomSeriesOneLoop *
      (1 - ofArrow TauCeti.Quiver.OneLoop.loop :
        CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) = 1 := by
  ext x
  rw [mul_sub, mul_one, coeff_sub, coeff_geomSeriesOneLoop,
    coeff_geomSeriesOneLoop_mul_ofArrow_loop, coeff_one]
  split_ifs <;> norm_num

/-- `1 - ofArrow TauCeti.Quiver.OneLoop.loop` is a unit in
`CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop`
with inverse `geomSeriesOneLoop`. -/
theorem isUnit_one_sub_ofArrow_oneLoop :
    IsUnit (1 - ofArrow TauCeti.Quiver.OneLoop.loop :
      CompletedPathAlgebra ℚ TauCeti.Quiver.OneLoop) :=
  ⟨⟨1 - ofArrow TauCeti.Quiver.OneLoop.loop, geomSeriesOneLoop,
      one_sub_ofArrow_mul_geomSeriesOneLoop, geomSeriesOneLoop_mul_one_sub_ofArrow⟩, rfl⟩

/-- `geomSeriesOneLoop` has infinite support and therefore does not lie in the image of the
finitely supported path algebra under `pathAlgebraToCompleted`. -/
theorem geomSeriesOneLoop_not_mem_range_pathAlgebraToCompleted :
    geomSeriesOneLoop ∉ Set.range (pathAlgebraToCompleted ℚ TauCeti.Quiver.OneLoop) := by
  rintro ⟨f, hf⟩
  set supp := ((pathAlgebraBasis ℚ TauCeti.Quiver.OneLoop).repr f).support
  let N : ℕ := supp.sup (fun x ↦ x.2.2.length) + 1
  let x : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop :=
    TauCeti.Quiver.OneLoop.totalPathEquivNat.symm N
  have hx_not_mem : x ∉ supp := fun hx ↦ by
    have hle := Finset.le_sup
      (f := fun y : TauCeti.Quiver.TotalPath TauCeti.Quiver.OneLoop ↦ y.2.2.length) hx
    have hxlen : x.2.2.length = N := TauCeti.Quiver.OneLoop.length_totalPathEquivNat_symm N
    omega
  have hcoeff := congrArg (coeff x) hf
  rw [coeff_pathAlgebraToCompleted, Finsupp.notMem_support_iff.mp hx_not_mem,
    coeff_geomSeriesOneLoop] at hcoeff
  exact zero_ne_one hcoeff

end OneLoopWitness

end CompletedPathAlgebra

end Quiver
