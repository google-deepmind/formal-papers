module

public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Algebra.Semiring.TwoElementIdempotent

/-!
# Matrix Semirings Over Constant-Free Additively Idempotent Semirings

For any finite index type `ι` and constant-free additively idempotent semiring `S`
(`AddIdempSemiring S`), the `ι × ι` matrix carrier `AddIdempSemiring.MatrixSemiring ι S` carries a
canonical constant-free additively idempotent semiring structure without requiring an additive zero
element on `S`: for each entry `(i, j)`, the row index `i : ι` witnesses nonemptiness of
`Finset.univ`, defining `(A * B) i j` via the join-semilattice finite sum `finsetSum` while leaving
empty-index matrix algebras trivial.

This module develops:
- the carrier `AddIdempSemiring.MatrixSemiring ι S`, its `AddIdempSemiring` instance, entrywise
  characterization of the natural partial order `natLE`, and compatibility with standard `Matrix`
  multiplication whenever `S` is an additively idempotent `NonUnitalSemiring`;
- constant matrices `MatrixSemiring.const`, the constant homomorphism `constHom` and embedding
  `constEmbedding` (yielding `variety S ⊆ variety (MatrixSemiring ι S)` for nonempty `ι`),
  preservation of double-absorbing top elements `IsAbsorbingTop`, and the sandwich identity for
  `const ι e * A * const ι e`;
- functoriality in the coefficient ai-semiring (`mapHom`, `mapEmbedding`, `mapEquiv`) and the
  multiplicative-opposite transpose isomorphism `transposeMulOppositeEquiv`, deducing invariance of
  finite basability between `MatrixSemiring ι Sᵐᵒᵖ` and `MatrixSemiring ι S`;
- injective ai-semiring embeddings `pullbackEmbedding` induced by arbitrary surjective maps
  `σ : τ → ι` between finite index types (collapsing repeated summands by additive idempotence),
  deducing the ascending chain `variety (MatrixSemiring (Fin m) S) ⊆
  variety (MatrixSemiring (Fin n) S)` for `1 ≤ m ≤ n`;
- sharp benchmark theorems contrasting variety collapse
  `variety N2 = variety (MatrixSemiring (Fin 2) N2)` with strict variety growth
  `variety D2 < variety (MatrixSemiring (Fin 2) D2)`.

## Main declarations

- `AddIdempSemiring.ofNonUnitalSemiring`,
  `AddIdempSemiring.finsetSum_ofNonUnitalSemiring_eq_sum`, `AddIdempSemiring.mkEmbedding`,
  `AddIdempSemiring.variety_subset_of_embedding`.
- `AddIdempSemiring.MatrixSemiring`, `AddIdempSemiring.MatrixSemiring.of`,
  `AddIdempSemiring.MatrixSemiring.ofMatrix`, `AddIdempSemiring.MatrixSemiring.card_eq`,
  `AddIdempSemiring.MatrixSemiring.instAddIdempSemiring`,
  `AddIdempSemiring.MatrixSemiring.natLE_iff_forall`,
  `AddIdempSemiring.MatrixSemiring.ofMatrix_mul`,
  `AddIdempSemiring.MatrixSemiring.ofMatrixRingEquiv`.
- `AddIdempSemiring.MatrixSemiring.const`, `AddIdempSemiring.MatrixSemiring.constHom`,
  `AddIdempSemiring.MatrixSemiring.constEmbedding`, `AddIdempSemiring.MatrixSemiring.constEquiv`,
  `AddIdempSemiring.MatrixSemiring.isAbsorbingTop_const`,
  `AddIdempSemiring.MatrixSemiring.isAbsorbingTop_const_iff`,
  `AddIdempSemiring.MatrixSemiring.const_mul_mul_const`,
  `AddIdempSemiring.MatrixSemiring.const_mul_mul_const_of_mul_id`,
  `AddIdempSemiring.variety_subset_variety_matrixSemiring`,
  `AddIdempSemiring.variety_subset_variety_matrixSemiring_fin`.
- `AddIdempSemiring.MatrixSemiring.mapHom`, `AddIdempSemiring.MatrixSemiring.mapEmbedding`,
  `AddIdempSemiring.MatrixSemiring.mapEquiv`,
  `AddIdempSemiring.MatrixSemiring.transposeMulOppositeEquiv`,
  `AddIdempSemiring.isFinitelyBased_matrixSemiring_mulOpposite_iff`.
- `AddIdempSemiring.MatrixSemiring.pullback`, `AddIdempSemiring.MatrixSemiring.pullbackHom`,
  `AddIdempSemiring.MatrixSemiring.pullbackEmbedding`,
  `AddIdempSemiring.MatrixSemiring.reindexEquiv`, `AddIdempSemiring.MatrixSemiring.finEmbedding`,
  `AddIdempSemiring.MatrixSemiring.satisfiesEquation_of_fin_le`,
  `AddIdempSemiring.variety_matrixSemiring_fin_mono`.
- `AddIdempSemiring.variety_N2_eq_variety_matrixSemiring`,
  `AddIdempSemiring.variety_N2_eq_variety_matrixSemiring_two`,
  `AddIdempSemiring.variety_D2_ssubset_variety_matrixSemiring_two`.

## References

* Lili Wang, Jiewei Zhang, Aifa Wang, *A separating identity for matrix semirings over $S_7$*,
  arXiv:2610.13981 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace AddIdempSemiring

/-! ### Nonempty Join-Sum Calculus, Embeddings, and Non-Unital Semiring Bridge -/

section FinsetSumCalculus

variable {S : Type*} [AddIdempSemiring S] {ι τ : Type*}

/-- A nonempty finite join sum of a constant function in an ai-semiring equals the constant. -/
@[simp] theorem finsetSum_const {s : Finset ι} (hs : s.Nonempty) (c : S) :
    finsetSum s hs (fun _ ↦ c) = c :=
  natLE_antisymm ((finsetSum_natLE_iff hs _).mpr fun _ _ ↦ natLE_refl c)
    (let ⟨_, hk⟩ := hs; natLE_finsetSum hs (fun _ ↦ c) hk)

/-- Nonempty finite join sums distribute over pointwise addition. -/
theorem finsetSum_add {s : Finset ι} (hs : s.Nonempty) (f g : ι → S) :
    finsetSum s hs (fun k ↦ f k + g k) = finsetSum s hs f + finsetSum s hs g :=
  natLE_antisymm
    ((finsetSum_natLE_iff hs _).mpr fun _ hk ↦
      add_natLE_add (natLE_finsetSum hs f hk) (natLE_finsetSum hs g hk))
    (add_natLE_iff.mpr
      ⟨(finsetSum_natLE_iff hs f).mpr fun k hk ↦
        natLE_trans (natLE_add_left (f k) (g k)) (natLE_finsetSum hs (fun i ↦ f i + g i) hk),
       (finsetSum_natLE_iff hs g).mpr fun k hk ↦
        natLE_trans (natLE_add_right (f k) (g k)) (natLE_finsetSum hs (fun i ↦ f i + g i) hk)⟩)

/-- Fubini interchange for two nonempty finite join sums in an ai-semiring. -/
theorem finsetSum_comm {s : Finset ι} {t : Finset τ} (hs : s.Nonempty) (ht : t.Nonempty)
    (f : ι → τ → S) :
    finsetSum s hs (fun a ↦ finsetSum t ht (fun b ↦ f a b)) =
      finsetSum t ht (fun b ↦ finsetSum s hs (fun a ↦ f a b)) :=
  natLE_antisymm
    ((finsetSum_natLE_iff hs _).mpr fun _ ha ↦ (finsetSum_natLE_iff ht _).mpr fun b hb ↦
      natLE_trans (natLE_finsetSum hs (fun a' ↦ f a' b) ha)
        (natLE_finsetSum ht (fun b' ↦ finsetSum s hs (fun a' ↦ f a' b')) hb))
    ((finsetSum_natLE_iff ht _).mpr fun _ hb ↦ (finsetSum_natLE_iff hs _).mpr fun a ha ↦
      natLE_trans (natLE_finsetSum ht (fun b' ↦ f a b') hb)
        (natLE_finsetSum hs (fun a' ↦ finsetSum t ht (fun b' ↦ f a' b')) ha))

/-- A nonempty finite join sum over a Cartesian product `s ×ˢ t` equals the iterated sum. -/
theorem finsetSum_product {s : Finset ι} {t : Finset τ} (hs : s.Nonempty) (ht : t.Nonempty)
    (f : ι × τ → S) :
    finsetSum (s ×ˢ t) (hs.product ht) f =
      finsetSum s hs (fun a ↦ finsetSum t ht (fun b ↦ f (a, b))) :=
  natLE_antisymm
    ((finsetSum_natLE_iff _ f).mpr fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      exact natLE_trans (natLE_finsetSum ht (fun b ↦ f (p.1, b)) hb)
        (natLE_finsetSum hs (fun a ↦ finsetSum t ht (fun b ↦ f (a, b))) ha))
    ((finsetSum_natLE_iff hs _).mpr fun _ ha ↦ (finsetSum_natLE_iff ht _).mpr fun _ hb ↦
      natLE_finsetSum (hs.product ht) f (Finset.mem_product.mpr ⟨ha, hb⟩))

/-- Any map between ai-semirings preserving binary `+` preserves nonempty finite join sums. -/
theorem map_finsetSum {T : Type*} [AddIdempSemiring T] (g : S → T)
    (hg : ∀ a b, g (a + b) = g a + g b) {s : Finset ι} (hs : s.Nonempty) (f : ι → S) :
    g (finsetSum s hs f) = finsetSum s hs (fun k ↦ g (f k)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [finsetSum_congr hs (Finset.singleton_nonempty a) (Finset.cons_eq_insert a ∅ has)
        (fun _ _ ↦ rfl), finsetSum_singleton,
        finsetSum_congr hs (Finset.singleton_nonempty a) (Finset.cons_eq_insert a ∅ has)
        (fun _ _ ↦ rfl), finsetSum_singleton]
    · rw [finsetSum_congr hs (Finset.insert_nonempty a s) (Finset.cons_eq_insert a s has)
        (fun _ _ ↦ rfl), finsetSum_insert hne, hg, ih hne,
        finsetSum_congr hs (Finset.insert_nonempty a s) (Finset.cons_eq_insert a s has)
        (fun _ _ ↦ rfl), finsetSum_insert hne]

/-- Reindexing a full `Finset.univ` sum along a surjective map collapses repeated summands by
additive idempotence. -/
theorem finsetSum_comp_surjective [Fintype ι] [Fintype τ] {σ : τ → ι}
    (hσ : Function.Surjective σ) (ht : (Finset.univ : Finset τ).Nonempty)
    (hi : (Finset.univ : Finset ι).Nonempty) (f : ι → S) :
    finsetSum Finset.univ ht (fun k ↦ f (σ k)) = finsetSum Finset.univ hi f :=
  natLE_antisymm
    ((finsetSum_natLE_iff ht _).mpr fun k _ ↦ natLE_finsetSum hi f (Finset.mem_univ (σ k)))
    ((finsetSum_natLE_iff hi _).mpr fun r _ ↦
      let ⟨k, hk⟩ := hσ r
      hk ▸ natLE_finsetSum ht (fun k ↦ f (σ k)) (Finset.mem_univ k))

end FinsetSumCalculus

section EmbeddingAndSemiringBridge

/-- Every `addIdempSemiring`-homomorphism preserves binary addition. -/
theorem hom_map_add {S : Type u} {T : Type v} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S →[addIdempSemiring] T) (a b : S) : f (a + b) = f a + f b := by
  simpa using f.map_fun' addIdempAddFunc ![a, b]

/-- Every `addIdempSemiring`-homomorphism preserves binary multiplication. -/
theorem hom_map_mul {S : Type u} {T : Type v} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S →[addIdempSemiring] T) (a b : S) : f (a * b) = f a * f b := by
  simpa using f.map_fun' addIdempMulFunc ![a, b]

/-- Every `addIdempSemiring`-homomorphism preserves nonempty finite join sums. -/
theorem hom_map_finsetSum {S : Type u} {T : Type v} {ι : Type*} [AddIdempSemiring S]
    [AddIdempSemiring T] (f : S →[addIdempSemiring] T) {s : Finset ι} (hs : s.Nonempty)
    (g : ι → S) : f (finsetSum s hs g) = finsetSum s hs (fun k ↦ f (g k)) :=
  map_finsetSum f (hom_map_add f) hs g

/-- Build an `addIdempSemiring`-embedding from an injective map preserving `+` and `*`. -/
def mkEmbedding {S : Type u} {T : Type v} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S ↪ T) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) : S ↪[addIdempSemiring] T where
  toEmbedding := f
  map_fun' := fun {_} g xs ↦ by
    cases g with
    | add => exact hadd (xs 0) (xs 1)
    | mul => exact hmul (xs 0) (xs 1)
  map_rel' := fun {_} r _ ↦ Empty.elim r

/-- Underlying function embedding of `mkEmbedding`. -/
theorem mkEmbedding_def {S : Type u} {T : Type v} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S ↪ T) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) : (mkEmbedding f hadd hmul).toEmbedding = f := rfl

@[simp] theorem mkEmbedding_apply {S : Type u} {T : Type v} [AddIdempSemiring S]
    [AddIdempSemiring T] (f : S ↪ T) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) (a : S) : mkEmbedding f hadd hmul a = f a := rfl

/-- Any `addIdempSemiring`-embedding `S ↪ T` in the same universe gives `variety S ⊆ variety T`. -/
theorem variety_subset_of_embedding {S T : Type u} [AddIdempSemiring S] [AddIdempSemiring T]
    (e : S ↪[addIdempSemiring] T) : variety S ⊆ variety T := fun _ hA ↦
  mem_variety_iff.mpr fun eq hT ↦ mem_variety_iff.mp hA eq (e.satisfiesEquation hT)

/-- Canonical constant-free `AddIdempSemiring` structure on a `NonUnitalSemiring` whose addition is
idempotent. -/
@[instance_reducible]
def ofNonUnitalSemiring {S : Type*} [NonUnitalSemiring S] (hidemp : ∀ a : S, a + a = a) :
    AddIdempSemiring S where
  add_self := hidemp

/-- Over a `NonUnitalSemiring` with idempotent addition, every nonempty join-semilattice sum
`finsetSum s hs f` coincides with the standard monoid sum `∑ k ∈ s, f k`. -/
theorem finsetSum_ofNonUnitalSemiring_eq_sum {ι S : Type*} [NonUnitalSemiring S]
    (hidemp : ∀ a : S, a + a = a) {s : Finset ι} (hs : s.Nonempty) (f : ι → S) :
    @finsetSum S (ofNonUnitalSemiring hidemp) ι s hs f = ∑ k ∈ s, f k := by
  classical
  let _ : AddIdempSemiring S := ofNonUnitalSemiring hidemp
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [finsetSum_congr hs (Finset.singleton_nonempty a) (Finset.cons_eq_insert a ∅ has)
        (fun _ _ ↦ rfl), finsetSum_singleton, Finset.sum_cons, Finset.sum_empty, add_zero]
    · rw [finsetSum_congr hs (Finset.insert_nonempty a s) (Finset.cons_eq_insert a s has)
        (fun _ _ ↦ rfl), finsetSum_insert hne, Finset.sum_cons, ih hne]

end EmbeddingAndSemiringBridge

/-! ### Matrix AI-Semiring Carrier and Operations -/

/-- The `ι × ι` matrix algebra over a constant-free additively idempotent semiring `S`. -/
def MatrixSemiring (ι : Type u) (S : Type v) : Type (max u v) := Matrix ι ι S

/-- Definitional equality between `MatrixSemiring ι S` and `Matrix ι ι S`. -/
theorem matrixSemiring_def (ι : Type u) (S : Type v) : MatrixSemiring ι S = Matrix ι ι S := rfl

namespace MatrixSemiring

section CarrierAPI
variable {ι : Type u} {S : Type v}

/-- Coercion of a matrix in `MatrixSemiring ι S` to its entry function `ι → ι → S`. -/
instance instCoeFun : CoeFun (MatrixSemiring ι S) (fun _ ↦ ι → ι → S) := ⟨fun A ↦ A⟩

/-- Two matrices in `MatrixSemiring ι S` are equal iff all entries agree. -/
theorem ext_iff {A B : MatrixSemiring ι S} : (∀ i j, A i j = B i j) ↔ A = B :=
  ⟨fun h ↦ funext fun i ↦ funext (h i), fun h _ _ ↦ congrArg (fun M : MatrixSemiring ι S ↦ M _ _) h⟩

/-- Entrywise extensionality for `MatrixSemiring ι S`. -/
@[ext] theorem ext {A B : MatrixSemiring ι S} (h : ∀ i j, A i j = B i j) : A = B := ext_iff.mp h

/-- Equivalence constructing a `MatrixSemiring ι S` from an entry function `ι → ι → S`. -/
def of : (ι → ι → S) ≃ MatrixSemiring ι S := Equiv.refl _

theorem of_def : (of : (ι → ι → S) ≃ MatrixSemiring ι S) = Equiv.refl _ := rfl

@[simp, grind =] theorem of_apply (f : ι → ι → S) (i j : ι) : of f i j = f i j := rfl

@[simp] theorem of_symm_apply (A : MatrixSemiring ι S) (i j : ι) : of.symm A i j = A i j := rfl

/-- Equivalence identifying `Matrix ι ι S` with `MatrixSemiring ι S`. -/
def ofMatrix : Matrix ι ι S ≃ MatrixSemiring ι S := Equiv.refl _

theorem ofMatrix_def : (ofMatrix : Matrix ι ι S ≃ MatrixSemiring ι S) = Equiv.refl _ := rfl

@[simp, grind =] theorem ofMatrix_apply (M : Matrix ι ι S) (i j : ι) :
    ofMatrix M i j = M i j := rfl

@[simp] theorem ofMatrix_symm_apply (A : MatrixSemiring ι S) (i j : ι) :
    ofMatrix.symm A i j = A i j := rfl

/-- `Fintype` instance on `MatrixSemiring ι S` for finite `ι` and `S`. -/
noncomputable instance instFintype [Fintype ι] [Fintype S] : Fintype (MatrixSemiring ι S) := by
  classical exact inferInstanceAs (Fintype (Matrix ι ι S))

/-- Decidable equality on `MatrixSemiring ι S` when `ι` is finite and `S` has decidable equality. -/
instance instDecidableEq [Fintype ι] [DecidableEq S] : DecidableEq (MatrixSemiring ι S) :=
  inferInstanceAs (DecidableEq (Matrix ι ι S))

/-- `MatrixSemiring ι S` is nonempty whenever `S` is nonempty. -/
instance instNonempty [Nonempty S] : Nonempty (MatrixSemiring ι S) :=
  let ⟨c⟩ := ‹Nonempty S›; ⟨of fun _ _ ↦ c⟩

/-- Over an empty index type `ι`, `MatrixSemiring ι S` is a subsingleton. -/
instance instSubsingletonOfIsEmpty [IsEmpty ι] : Subsingleton (MatrixSemiring ι S) :=
  ⟨fun _ _ ↦ ext fun i _ ↦ isEmptyElim i⟩

/-- Over a subsingleton coefficient type `S`, `MatrixSemiring ι S` is a subsingleton. -/
instance instSubsingleton [Subsingleton S] : Subsingleton (MatrixSemiring ι S) :=
  ⟨fun _ _ ↦ ext fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Over a nonempty index type `ι` and nontrivial `S`, `MatrixSemiring ι S` is nontrivial. -/
instance instNontrivial [Nonempty ι] [Nontrivial S] : Nontrivial (MatrixSemiring ι S) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  let ⟨a, b, hab⟩ := ‹Nontrivial S›
  ⟨of fun _ _ ↦ a, of fun _ _ ↦ b, fun h ↦ hab (congrArg (fun M : MatrixSemiring ι S ↦ M i₀ i₀) h)⟩

/-- Exact cardinality formula `|MatrixSemiring ι S| = |S| ^ (|ι| * |ι|)`. -/
@[simp] theorem card_eq [Fintype ι] [Fintype S] :
    Fintype.card (MatrixSemiring ι S) = Fintype.card S ^ (Fintype.card ι * Fintype.card ι) := by
  classical rw [Fintype.card_congr of.symm, Fintype.card_fun, Fintype.card_fun, ← pow_mul]
end CarrierAPI

section AlgebraInstances
variable {ι : Type u} {S : Type v}

/-- Entrywise addition on `MatrixSemiring ι S`. -/
instance instAdd [Add S] : Add (MatrixSemiring ι S) := ⟨fun A B ↦ of fun i j ↦ A i j + B i j⟩

theorem add_def [Add S] (A B : MatrixSemiring ι S) : A + B = of fun i j ↦ A i j + B i j := rfl

@[simp, grind =] theorem add_apply [Add S] (A B : MatrixSemiring ι S) (i j : ι) :
    (A + B) i j = A i j + B i j := rfl

/-- `AddCommSemigroup` structure on `MatrixSemiring ι S` from entrywise addition. -/
instance instAddCommSemigroup [AddCommSemigroup S] : AddCommSemigroup (MatrixSemiring ι S) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _

/-- Constant-free matrix multiplication on `MatrixSemiring ι S`, using `i : ι` to witness
nonemptiness of `Finset.univ` at each `(i, j)` entry. -/
instance instMul [Fintype ι] [AddIdempSemiring S] : Mul (MatrixSemiring ι S) :=
  ⟨fun A B ↦ of fun i j ↦
    finsetSum Finset.univ (@Finset.univ_nonempty ι _ ⟨i⟩) (fun k ↦ A i k * B k j)⟩

theorem mul_def [Fintype ι] [AddIdempSemiring S] (A B : MatrixSemiring ι S) :
    A * B = of fun i j ↦
      finsetSum Finset.univ (@Finset.univ_nonempty ι _ ⟨i⟩) (fun k ↦ A i k * B k j) := rfl

@[simp, grind =] theorem mul_apply [Fintype ι] [AddIdempSemiring S] (A B : MatrixSemiring ι S)
    (i j : ι) :
    (A * B) i j =
      finsetSum Finset.univ (@Finset.univ_nonempty ι _ ⟨i⟩) (fun k ↦ A i k * B k j) := rfl

/-- Entry formula for `(A * B) i j` with any nonemptiness witness `hs` of `Finset.univ`. -/
theorem mul_apply_finsetSum [Fintype ι] [AddIdempSemiring S]
    (hs : (Finset.univ : Finset ι).Nonempty) (A B : MatrixSemiring ι S) (i j : ι) :
    (A * B) i j = finsetSum Finset.univ hs (fun k ↦ A i k * B k j) :=
  finsetSum_congr (@Finset.univ_nonempty ι _ ⟨i⟩) hs rfl fun _ _ ↦ rfl

/-- `MatrixSemiring ι S` is a constant-free additively idempotent semiring for any finite `ι` and
`AddIdempSemiring S`. -/
instance instAddIdempSemiring [Fintype ι] [AddIdempSemiring S] :
    AddIdempSemiring (MatrixSemiring ι S) where
  add_self _ := ext fun _ _ ↦ add_self _
  mul_assoc A B C := ext fun i j ↦ by
    let hi : (Finset.univ : Finset ι).Nonempty := @Finset.univ_nonempty ι _ ⟨i⟩
    calc
      (A * B * C) i j
        = finsetSum Finset.univ hi (fun l ↦
            finsetSum Finset.univ hi (fun k ↦ A i k * B k l) * C l j) := rfl
      _ = finsetSum Finset.univ hi (fun l ↦
            finsetSum Finset.univ hi (fun k ↦ A i k * B k l * C l j)) :=
          finsetSum_congr hi hi rfl fun l _ ↦ finsetSum_mul hi _ (C l j)
      _ = finsetSum Finset.univ hi (fun k ↦
            finsetSum Finset.univ hi (fun l ↦ A i k * (B k l * C l j))) := by
          rw [finsetSum_comm]
          exact finsetSum_congr hi hi rfl fun k _ ↦
            finsetSum_congr hi hi rfl fun l _ ↦ mul_assoc _ _ _
      _ = finsetSum Finset.univ hi (fun k ↦
            A i k * finsetSum Finset.univ (@Finset.univ_nonempty ι _ ⟨k⟩)
              (fun l ↦ B k l * C l j)) :=
          finsetSum_congr hi hi rfl fun k _ ↦ (mul_finsetSum (A i k) hi _).symm
      _ = (A * (B * C)) i j := rfl
  left_distrib A B C := ext fun i j ↦ by
    let hi : (Finset.univ : Finset ι).Nonempty := @Finset.univ_nonempty ι _ ⟨i⟩
    calc
      (A * (B + C)) i j
        = finsetSum Finset.univ hi (fun k ↦ A i k * B k j + A i k * C k j) :=
          finsetSum_congr hi hi rfl fun k _ ↦ left_distrib _ _ _
      _ = (A * B + A * C) i j := finsetSum_add hi _ _
  right_distrib A B C := ext fun i j ↦ by
    let hi : (Finset.univ : Finset ι).Nonempty := @Finset.univ_nonempty ι _ ⟨i⟩
    calc
      ((A + B) * C) i j
        = finsetSum Finset.univ hi (fun k ↦ A i k * C k j + B i k * C k j) :=
          finsetSum_congr hi hi rfl fun k _ ↦ right_distrib (A i k) (B i k) (C k j)
      _ = (A * C + B * C) i j := finsetSum_add hi _ _

/-- The natural partial order `natLE` on `MatrixSemiring ι S` holds iff it holds entrywise. -/
@[grind =] theorem natLE_iff_forall [Fintype ι] [AddIdempSemiring S]
    {A B : MatrixSemiring ι S} : natLE A B ↔ ∀ i j, natLE (A i j) (B i j) := by
  simp only [natLE_iff, ← ext_iff, add_apply]

/-- `ofMatrix` preserves matrix addition. -/
@[simp] theorem ofMatrix_add [Add S] (M N : Matrix ι ι S) :
    ofMatrix (M + N) = ofMatrix M + ofMatrix N := rfl

/-- Over an additively idempotent `NonUnitalSemiring`, `ofMatrix` intertwines standard `Matrix`
multiplication with `MatrixSemiring` multiplication. -/
theorem ofMatrix_mul [Fintype ι] [NonUnitalSemiring S] (hidemp : ∀ a : S, a + a = a)
    (M N : Matrix ι ι S) :
    let _ := ofNonUnitalSemiring hidemp
    ofMatrix (M * N) = ofMatrix M * ofMatrix N := by
  let _ := ofNonUnitalSemiring hidemp
  ext i j
  change ∑ k : ι, M i k * N k j =
    @finsetSum S (ofNonUnitalSemiring hidemp) ι Finset.univ (@Finset.univ_nonempty ι _ ⟨i⟩)
      (fun k ↦ M i k * N k j)
  exact (finsetSum_ofNonUnitalSemiring_eq_sum hidemp (@Finset.univ_nonempty ι _ ⟨i⟩) _).symm

/-- `RingEquiv` identifying the standard `Matrix ι ι S` semiring with `MatrixSemiring ι S` when
`S` is an additively idempotent `NonUnitalSemiring`. -/
def ofMatrixRingEquiv [Fintype ι] [NonUnitalSemiring S] (hidemp : ∀ a : S, a + a = a) :
    let _ := ofNonUnitalSemiring hidemp
    Matrix ι ι S ≃+* MatrixSemiring ι S :=
  let _ := ofNonUnitalSemiring hidemp
  { ofMatrix with
    map_mul' := ofMatrix_mul hidemp
    map_add' := ofMatrix_add }

@[simp] theorem ofMatrixRingEquiv_apply [Fintype ι] [NonUnitalSemiring S]
    (hidemp : ∀ a : S, a + a = a) (M : Matrix ι ι S) (i j : ι) :
    let _ := ofNonUnitalSemiring hidemp
    ofMatrixRingEquiv hidemp M i j = M i j := rfl

/-- Inverse evaluation of `ofMatrixRingEquiv` on an entry `(i, j)`. -/
theorem ofMatrixRingEquiv_symm_apply [Fintype ι] [NonUnitalSemiring S]
    (hidemp : ∀ a : S, a + a = a) (A : MatrixSemiring ι S) (i j : ι) :
    let _ := ofNonUnitalSemiring hidemp
    (ofMatrixRingEquiv hidemp).symm A i j = A i j := rfl

end AlgebraInstances

/-! ### Constant Matrices, Absorbing Top, and the Sandwich Formula -/

section ConstantMatrices

/-- Constant `ι × ι` matrix `[c]_ι` with all entries equal to `c`. -/
def const (ι : Type u) {S : Type v} (c : S) : MatrixSemiring ι S := of fun _ _ ↦ c

theorem const_def (ι : Type u) {S : Type v} (c : S) : const ι c = of fun _ _ ↦ c := rfl

@[simp, grind =] theorem const_apply {ι : Type u} {S : Type v} (c : S) (i j : ι) :
    const ι c i j = c := rfl

@[simp] theorem const_add {ι : Type u} {S : Type v} [Add S] (a b : S) :
    const ι a + const ι b = const ι (a + b) := rfl

@[simp] theorem const_mul {ι : Type u} [Fintype ι] {S : Type v} [AddIdempSemiring S] (a b : S) :
    const ι a * const ι b = const ι (a * b) :=
  ext fun i _ ↦ finsetSum_const (@Finset.univ_nonempty ι _ ⟨i⟩) (a * b)

/-- Over a nonempty index type `ι`, `MatrixSemiring.const ι` is injective. -/
theorem const_injective (ι : Type u) [Nonempty ι] {S : Type v} :
    Function.Injective (const ι : S → MatrixSemiring ι S) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  fun _ _ h ↦ congrArg (fun M : MatrixSemiring ι S ↦ M i₀ i₀) h

/-- Constant-matrix `addIdempSemiring`-homomorphism `S → MatrixSemiring ι S`. -/
def constHom (ι : Type u) [Fintype ι] (S : Type v) [AddIdempSemiring S] :
    S →[addIdempSemiring] MatrixSemiring ι S :=
  mkHom (const ι) (fun a b ↦ (const_add a b).symm) (fun a b ↦ (const_mul a b).symm)

theorem constHom_def (ι : Type u) [Fintype ι] (S : Type v) [AddIdempSemiring S] :
    (constHom ι S).toFun = const ι := rfl

@[simp, grind =] theorem constHom_apply {ι : Type u} [Fintype ι] {S : Type v}
    [AddIdempSemiring S] (c : S) : constHom ι S c = const ι c := rfl

/-- Constant-matrix `addIdempSemiring`-embedding `S ↪ MatrixSemiring ι S` (`ι` nonempty). -/
def constEmbedding (ι : Type u) [Fintype ι] [Nonempty ι] (S : Type v) [AddIdempSemiring S] :
    S ↪[addIdempSemiring] MatrixSemiring ι S :=
  mkEmbedding ⟨const ι, const_injective ι⟩ (fun a b ↦ (const_add a b).symm)
    (fun a b ↦ (const_mul a b).symm)

theorem constEmbedding_def (ι : Type u) [Fintype ι] [Nonempty ι] (S : Type v)
    [AddIdempSemiring S] : (constEmbedding ι S).toFun = const ι := rfl

@[simp, grind =] theorem constEmbedding_apply {ι : Type u} [Fintype ι] [Nonempty ι] {S : Type v}
    [AddIdempSemiring S] (c : S) : constEmbedding ι S c = const ι c := rfl

/-- Over a one-element index type `ι`, `const ι` is an `addIdempSemiring`-isomorphism. -/
def constEquiv (ι : Type u) [Fintype ι] [Unique ι] (S : Type v) [AddIdempSemiring S] :
    S ≃[addIdempSemiring] MatrixSemiring ι S :=
  mkEquiv
    { toFun := const ι, invFun := fun A ↦ A default default, left_inv := fun _ ↦ rfl
      right_inv := fun A ↦ ext fun i j ↦ by rw [Unique.eq_default i, Unique.eq_default j]; rfl }
    (fun a b ↦ (const_add a b).symm) (fun a b ↦ (const_mul a b).symm)

theorem constEquiv_def (ι : Type u) [Fintype ι] [Unique ι] (S : Type v) [AddIdempSemiring S] :
    (constEquiv ι S).toFun = const ι := rfl

@[simp, grind =] theorem constEquiv_apply {ι : Type u} [Fintype ι] [Unique ι] {S : Type v}
    [AddIdempSemiring S] (c : S) : constEquiv ι S c = const ι c := rfl

@[simp, grind =] theorem constEquiv_symm_apply {ι : Type u} [Fintype ι] [Unique ι] {S : Type v}
    [AddIdempSemiring S] (A : MatrixSemiring ι S) :
    (constEquiv ι S).symm A = A default default := rfl

/-- A double-absorbing top element `top : S` maps to a double-absorbing top matrix `const ι top`. -/
theorem isAbsorbingTop_const (ι : Type u) [Fintype ι] {S : Type v} [AddIdempSemiring S]
    {top : S} (htop : IsAbsorbingTop top) : IsAbsorbingTop (const ι top) :=
  isAbsorbingTop_iff.mpr
    ⟨fun A ↦ ext fun i j ↦ htop.add_top (A i j),
     fun A ↦ ext fun i j ↦ by simp only [mul_apply, const_apply, htop.mul_top, finsetSum_const],
     fun A ↦ ext fun i j ↦ by simp only [mul_apply, const_apply, htop.top_mul, finsetSum_const]⟩

/-- For nonempty finite `ι`, `const ι top` is a double-absorbing top element iff `top` is. -/
@[grind =] theorem isAbsorbingTop_const_iff (ι : Type u) [Fintype ι] [Nonempty ι] {S : Type v}
    [AddIdempSemiring S] {top : S} :
    IsAbsorbingTop (const ι top) ↔ IsAbsorbingTop top := by
  refine ⟨fun h ↦ ?_, isAbsorbingTop_const ι⟩
  let ⟨i₀⟩ := ‹Nonempty ι›
  refine isAbsorbingTop_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using congrArg (fun M : MatrixSemiring ι S ↦ M i₀ i₀) (h.add_top (const ι x))
  · simpa using congrArg (fun M : MatrixSemiring ι S ↦ M i₀ i₀) (h.mul_top (const ι x))
  · simpa using congrArg (fun M : MatrixSemiring ι S ↦ M i₀ i₀) (h.top_mul (const ι x))

private lemma finsetSum_univ_prod {ι τ : Type*} [Fintype ι] [Fintype τ] {S : Type*}
    [AddIdempSemiring S] (hi : (Finset.univ : Finset ι).Nonempty)
    (ht : (Finset.univ : Finset τ).Nonempty) (hp : (Finset.univ : Finset (ι × τ)).Nonempty)
    (f : ι × τ → S) :
    finsetSum Finset.univ hi (fun a ↦ finsetSum Finset.univ ht (fun b ↦ f (a, b))) =
      finsetSum Finset.univ hp f :=
  natLE_antisymm
    ((finsetSum_natLE_iff hi _).mpr fun a _ ↦ (finsetSum_natLE_iff ht _).mpr fun b _ ↦
      natLE_finsetSum hp f (Finset.mem_univ (a, b)))
    ((finsetSum_natLE_iff hp _).mpr fun p _ ↦
      natLE_trans (natLE_finsetSum ht (fun b ↦ f (p.1, b)) (Finset.mem_univ p.2))
        (natLE_finsetSum hi (fun a ↦ finsetSum Finset.univ ht (fun b ↦ f (a, b)))
          (Finset.mem_univ p.1)))

/-- **Constant-matrix sandwich identity**: for nonempty finite `ι`, `const ι e * A * const ι e` is
the constant matrix whose entry is the sum of `e * A r s * e` over all `(r, s) : ι × ι`. -/
theorem const_mul_mul_const {ι : Type u} [Fintype ι] [Nonempty ι] {S : Type v}
    [AddIdempSemiring S] (e : S) (A : MatrixSemiring ι S) :
    const ι e * A * const ι e =
      const ι (finsetSum Finset.univ Finset.univ_nonempty fun p : ι × ι ↦ e * A p.1 p.2 * e) := by
  ext i j
  let hu : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have h1 : (const ι e * A * const ι e) i j =
      finsetSum Finset.univ hu (fun s ↦ finsetSum Finset.univ hu (fun r ↦ e * A r s) * e) := by
    rw [mul_apply_finsetSum hu]
    exact finsetSum_congr hu hu rfl fun s _ ↦ by
      rw [mul_apply_finsetSum hu, const_apply]
      exact congrArg (· * e) (finsetSum_congr hu hu rfl fun _ _ ↦ rfl)
  have h2 : finsetSum Finset.univ hu (fun s ↦ finsetSum Finset.univ hu (fun r ↦ e * A r s) * e) =
      finsetSum Finset.univ hu (fun s ↦ finsetSum Finset.univ hu (fun r ↦ e * A r s * e)) :=
    finsetSum_congr hu hu rfl fun s _ ↦ finsetSum_mul hu (fun r ↦ e * A r s) e
  have h3 : finsetSum Finset.univ hu (fun s ↦ finsetSum Finset.univ hu (fun r ↦ e * A r s * e)) =
      finsetSum Finset.univ hu (fun r ↦ finsetSum Finset.univ hu (fun s ↦ e * A r s * e)) :=
    finsetSum_comm hu hu (fun s r ↦ e * A r s * e)
  have h4 : finsetSum Finset.univ hu (fun r ↦ finsetSum Finset.univ hu (fun s ↦ e * A r s * e)) =
      finsetSum Finset.univ Finset.univ_nonempty (fun p : ι × ι ↦ e * A p.1 p.2 * e) :=
    finsetSum_univ_prod hu hu Finset.univ_nonempty (fun p : ι × ι ↦ e * A p.1 p.2 * e)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Specialization of `const_mul_mul_const` when `e` is a two-sided multiplicative identity of
`S`. -/
theorem const_mul_mul_const_of_mul_id {ι : Type u} [Fintype ι] [Nonempty ι] {S : Type v}
    [AddIdempSemiring S] {e : S} (hl : ∀ x : S, e * x = x) (hr : ∀ x : S, x * e = x)
    (A : MatrixSemiring ι S) :
    const ι e * A * const ι e =
      const ι (finsetSum Finset.univ Finset.univ_nonempty fun p : ι × ι ↦ A p.1 p.2) := by
  rw [const_mul_mul_const]
  exact congrArg (const ι) (finsetSum_congr _ _ rfl fun p _ ↦ by rw [hl, hr])

end ConstantMatrices

/-! ### Functoriality in Coefficients and Opposite Transpose Isomorphism -/

section FunctorialityAndTranspose

/-- Entrywise application of a function `f : S → T` on `MatrixSemiring ι S`. -/
def map {ι : Type u} {S : Type v} {T : Type w} (f : S → T) (A : MatrixSemiring ι S) :
    MatrixSemiring ι T := of fun i j ↦ f (A i j)

theorem map_def {ι : Type u} {S : Type v} {T : Type w} (f : S → T) (A : MatrixSemiring ι S) :
    map f A = of fun i j ↦ f (A i j) := rfl

@[simp, grind =] theorem map_apply {ι : Type u} {S : Type v} {T : Type w} (f : S → T)
    (A : MatrixSemiring ι S) (i j : ι) : map f A i j = f (A i j) := rfl

/-- Entrywise mapping by an `addIdempSemiring`-homomorphism preserves matrix multiplication. -/
theorem map_mul {ι : Type u} [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (f : S →[addIdempSemiring] T) (A B : MatrixSemiring ι S) :
    map f (A * B) = map f A * map f B :=
  ext fun i j ↦ by
    let hi : (Finset.univ : Finset ι).Nonempty := @Finset.univ_nonempty ι _ ⟨i⟩
    change f (finsetSum Finset.univ hi (fun k ↦ A i k * B k j)) =
      finsetSum Finset.univ hi (fun k ↦ f (A i k) * f (B k j))
    rw [hom_map_finsetSum f hi]
    exact finsetSum_congr hi hi rfl fun k _ ↦ hom_map_mul f (A i k) (B k j)

/-- Entrywise `addIdempSemiring`-homomorphism induced by `f : S →[addIdempSemiring] T`. -/
def mapHom (ι : Type u) [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (f : S →[addIdempSemiring] T) :
    MatrixSemiring ι S →[addIdempSemiring] MatrixSemiring ι T :=
  mkHom (map f) (fun _ _ ↦ ext fun _ _ ↦ hom_map_add f _ _) (map_mul f)

theorem mapHom_def (ι : Type u) [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (f : S →[addIdempSemiring] T) : (mapHom ι f).toFun = map f := rfl

@[simp, grind =] theorem mapHom_apply {ι : Type u} [Fintype ι] {S : Type v} {T : Type w}
    [AddIdempSemiring S] [AddIdempSemiring T] (f : S →[addIdempSemiring] T)
    (A : MatrixSemiring ι S) (i j : ι) : mapHom ι f A i j = f (A i j) := rfl

/-- Entrywise `addIdempSemiring`-embedding induced by `e : S ↪[addIdempSemiring] T`. -/
def mapEmbedding (ι : Type u) [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (e : S ↪[addIdempSemiring] T) :
    MatrixSemiring ι S ↪[addIdempSemiring] MatrixSemiring ι T :=
  mkEmbedding
    ⟨map e, fun _ _ h ↦ ext fun i j ↦ e.injective (congrArg (fun M : MatrixSemiring ι T ↦ M i j) h)⟩
    (fun _ _ ↦ ext fun _ _ ↦ hom_map_add e.toHom _ _) (map_mul e.toHom)

theorem mapEmbedding_def (ι : Type u) [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (e : S ↪[addIdempSemiring] T) : (mapEmbedding ι e).toFun = map e := rfl

@[simp, grind =] theorem mapEmbedding_apply {ι : Type u} [Fintype ι] {S : Type v} {T : Type w}
    [AddIdempSemiring S] [AddIdempSemiring T] (e : S ↪[addIdempSemiring] T)
    (A : MatrixSemiring ι S) (i j : ι) : mapEmbedding ι e A i j = e (A i j) := rfl

/-- Entrywise `addIdempSemiring`-isomorphism induced by `e : S ≃[addIdempSemiring] T`. -/
def mapEquiv (ι : Type u) [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (e : S ≃[addIdempSemiring] T) :
    MatrixSemiring ι S ≃[addIdempSemiring] MatrixSemiring ι T :=
  mkEquiv
    { toFun := map e, invFun := map e.symm
      left_inv := fun _ ↦ ext fun _ _ ↦ e.symm_apply_apply _
      right_inv := fun _ ↦ ext fun _ _ ↦ e.apply_symm_apply _ }
    (fun _ _ ↦ ext fun _ _ ↦ hom_map_add e.toHom _ _) (map_mul e.toHom)

theorem mapEquiv_def (ι : Type u) [Fintype ι] {S : Type v} {T : Type w} [AddIdempSemiring S]
    [AddIdempSemiring T] (e : S ≃[addIdempSemiring] T) : (mapEquiv ι e).toFun = map e := rfl

@[simp, grind =] theorem mapEquiv_apply {ι : Type u} [Fintype ι] {S : Type v} {T : Type w}
    [AddIdempSemiring S] [AddIdempSemiring T] (e : S ≃[addIdempSemiring] T)
    (A : MatrixSemiring ι S) (i j : ι) : mapEquiv ι e A i j = e (A i j) := rfl

@[simp, grind =] theorem mapEquiv_symm_apply {ι : Type u} [Fintype ι] {S : Type v} {T : Type w}
    [AddIdempSemiring S] [AddIdempSemiring T] (e : S ≃[addIdempSemiring] T)
    (B : MatrixSemiring ι T) (i j : ι) : (mapEquiv ι e).symm B i j = e.symm (B i j) := rfl

/-- Matrix transposition isomorphism `(MatrixSemiring ι S)ᵐᵒᵖ ≃ MatrixSemiring ι Sᵐᵒᵖ` sending
`MulOpposite.op A` to `fun i j ↦ MulOpposite.op (A j i)`. -/
def transposeMulOppositeEquiv (ι : Type u) [Fintype ι] (S : Type v) [AddIdempSemiring S] :
    (MatrixSemiring ι S)ᵐᵒᵖ ≃[addIdempSemiring] MatrixSemiring ι Sᵐᵒᵖ :=
  mkEquiv
    { toFun := fun x ↦ of fun i j ↦ MulOpposite.op (x.unop j i)
      invFun := fun B ↦ MulOpposite.op (of fun i j ↦ (B j i).unop)
      left_inv := fun _ ↦ MulOpposite.unop_injective (ext fun _ _ ↦ rfl)
      right_inv := fun _ ↦ ext fun _ _ ↦ rfl }
    (fun _ _ ↦ ext fun _ _ ↦ rfl)
    fun x y ↦ ext fun i j ↦ by
      let hj : (Finset.univ : Finset ι).Nonempty := @Finset.univ_nonempty ι _ ⟨j⟩
      let hi : (Finset.univ : Finset ι).Nonempty := @Finset.univ_nonempty ι _ ⟨i⟩
      change MulOpposite.op (finsetSum Finset.univ hj (fun k ↦ y.unop j k * x.unop k i)) =
        finsetSum Finset.univ hi
          (fun k ↦ MulOpposite.op (x.unop k i) * MulOpposite.op (y.unop j k))
      rw [map_finsetSum MulOpposite.op (fun _ _ ↦ rfl) hj]
      exact finsetSum_congr hj hi rfl fun _ _ ↦ rfl

theorem transposeMulOppositeEquiv_def (ι : Type u) [Fintype ι] (S : Type v) [AddIdempSemiring S] :
    (transposeMulOppositeEquiv ι S).toFun = fun x ↦ of fun i j ↦ MulOpposite.op (x.unop j i) :=
  rfl

@[simp, grind =] theorem transposeMulOppositeEquiv_apply {ι : Type u} [Fintype ι] {S : Type v}
    [AddIdempSemiring S] (x : (MatrixSemiring ι S)ᵐᵒᵖ) (i j : ι) :
    transposeMulOppositeEquiv ι S x i j = MulOpposite.op (x.unop j i) := rfl

@[simp, grind =] theorem transposeMulOppositeEquiv_symm_apply {ι : Type u} [Fintype ι]
    {S : Type v} [AddIdempSemiring S] (B : MatrixSemiring ι Sᵐᵒᵖ) :
    (transposeMulOppositeEquiv ι S).symm B = MulOpposite.op (of fun i j ↦ (B j i).unop) := rfl

end FunctorialityAndTranspose

/-! ### Surjective Pullback Embeddings and Finite-Dimension Chains -/

section PullbackEmbeddings

/-- Pullback of a matrix `A : MatrixSemiring ι S` along a map `σ : τ → ι`, with `(i, j)`-entry
`A (σ i) (σ j)`. -/
def pullback {ι : Type u} {τ : Type w} {S : Type v} (σ : τ → ι) (A : MatrixSemiring ι S) :
    MatrixSemiring τ S := of fun i j ↦ A (σ i) (σ j)

theorem pullback_def {ι : Type u} {τ : Type w} {S : Type v} (σ : τ → ι)
    (A : MatrixSemiring ι S) : pullback σ A = of fun i j ↦ A (σ i) (σ j) := rfl

@[simp, grind =] theorem pullback_apply {ι : Type u} {τ : Type w} {S : Type v} (σ : τ → ι)
    (A : MatrixSemiring ι S) (i j : τ) : pullback σ A i j = A (σ i) (σ j) := rfl

@[simp] theorem pullback_add {ι : Type u} {τ : Type w} {S : Type v} [Add S] (σ : τ → ι)
    (A B : MatrixSemiring ι S) : pullback σ (A + B) = pullback σ A + pullback σ B := rfl

/-- Along a surjective map `σ : τ → ι` between finite types, `pullback σ` preserves matrix
multiplication because additive idempotence collapses repeated fiber summands. -/
theorem pullback_mul {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] {σ : τ → ι} (hσ : Function.Surjective σ) (A B : MatrixSemiring ι S) :
    pullback σ (A * B) = pullback σ A * pullback σ B :=
  ext fun i j ↦ (finsetSum_comp_surjective hσ (@Finset.univ_nonempty τ _ ⟨i⟩)
    (@Finset.univ_nonempty ι _ ⟨σ i⟩) fun r ↦ A (σ i) r * B r (σ j)).symm

/-- Along a surjective map `σ : τ → ι`, `pullback σ` is injective. -/
theorem pullback_injective {ι : Type u} {τ : Type w} {S : Type v} {σ : τ → ι}
    (hσ : Function.Surjective σ) : Function.Injective (pullback (S := S) σ) :=
  fun _ _ h ↦ ext fun r s ↦ by
    obtain ⟨i, rfl⟩ := hσ r; obtain ⟨j, rfl⟩ := hσ s
    exact congrArg (fun M : MatrixSemiring τ S ↦ M i j) h

/-- `addIdempSemiring`-homomorphism `MatrixSemiring ι S → MatrixSemiring τ S` induced by a
surjective map `σ : τ → ι` between finite index types. -/
def pullbackHom {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] (σ : τ → ι) (hσ : Function.Surjective σ) :
    MatrixSemiring ι S →[addIdempSemiring] MatrixSemiring τ S :=
  mkHom (pullback σ) (pullback_add σ) (pullback_mul hσ)

theorem pullbackHom_def {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] (σ : τ → ι) (hσ : Function.Surjective σ) :
    (pullbackHom (S := S) σ hσ).toFun = pullback σ := rfl

@[simp, grind =] theorem pullbackHom_apply {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι]
    [Fintype τ] [AddIdempSemiring S] (σ : τ → ι) (hσ : Function.Surjective σ)
    (A : MatrixSemiring ι S) (i j : τ) : pullbackHom σ hσ A i j = A (σ i) (σ j) := rfl

/-- **Surjective pullback embedding**: every surjective map `σ : τ → ι` between finite index types
induces an injective `addIdempSemiring`-embedding `MatrixSemiring ι S ↪ MatrixSemiring τ S`. -/
def pullbackEmbedding {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] (σ : τ → ι) (hσ : Function.Surjective σ) :
    MatrixSemiring ι S ↪[addIdempSemiring] MatrixSemiring τ S :=
  mkEmbedding ⟨pullback σ, pullback_injective hσ⟩ (pullback_add σ) (pullback_mul hσ)

theorem pullbackEmbedding_def {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] (σ : τ → ι) (hσ : Function.Surjective σ) :
    (pullbackEmbedding (S := S) σ hσ).toFun = pullback σ := rfl

@[simp, grind =] theorem pullbackEmbedding_apply {ι : Type u} {τ : Type w} {S : Type v}
    [Fintype ι] [Fintype τ] [AddIdempSemiring S] (σ : τ → ι) (hσ : Function.Surjective σ)
    (A : MatrixSemiring ι S) (i j : τ) : pullbackEmbedding σ hσ A i j = A (σ i) (σ j) := rfl

/-- Reindexing isomorphism `MatrixSemiring ι S ≃ MatrixSemiring τ S` along `e : ι ≃ τ`. -/
def reindexEquiv {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] (e : ι ≃ τ) :
    MatrixSemiring ι S ≃[addIdempSemiring] MatrixSemiring τ S :=
  mkEquiv
    { toFun := pullback e.symm, invFun := pullback e
      left_inv := fun _ ↦ ext fun _ _ ↦ by simp, right_inv := fun _ ↦ ext fun _ _ ↦ by simp }
    (pullback_add e.symm) (pullback_mul e.symm.surjective)

theorem reindexEquiv_def {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι] [Fintype τ]
    [AddIdempSemiring S] (e : ι ≃ τ) :
    (reindexEquiv (S := S) e).toFun = pullback e.symm := rfl

@[simp, grind =] theorem reindexEquiv_apply {ι : Type u} {τ : Type w} {S : Type v} [Fintype ι]
    [Fintype τ] [AddIdempSemiring S] (e : ι ≃ τ) (A : MatrixSemiring ι S) (i j : τ) :
    reindexEquiv e A i j = A (e.symm i) (e.symm j) := rfl

@[simp, grind =] theorem reindexEquiv_symm_apply {ι : Type u} {τ : Type w} {S : Type v}
    [Fintype ι] [Fintype τ] [AddIdempSemiring S] (e : ι ≃ τ) (B : MatrixSemiring τ S) (i j : ι) :
    (reindexEquiv e).symm B i j = B (e i) (e j) := rfl

/-- Canonical retraction `Fin n → Fin m` (`0 < m`) sending `k < m` to `k` and `k ≥ m` to `0`. -/
def finRetract {m n : ℕ} (hm : 0 < m) (k : Fin n) : Fin m :=
  if hk : k.val < m then ⟨k.val, hk⟩ else ⟨0, hm⟩

theorem finRetract_def {m n : ℕ} (hm : 0 < m) (k : Fin n) :
    finRetract hm k = if hk : k.val < m then ⟨k.val, hk⟩ else ⟨0, hm⟩ := rfl

/-- Whenever `0 < m` and `m ≤ n`, `finRetract hm : Fin n → Fin m` is surjective. -/
theorem finRetract_surjective {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Function.Surjective (finRetract (n := n) hm) :=
  fun r ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hmn⟩, by simp [finRetract, r.isLt]⟩

/-- Canonical `addIdempSemiring`-embedding `MatrixSemiring (Fin m) S ↪ MatrixSemiring (Fin n) S`
for `1 ≤ m ≤ n`. -/
def finEmbedding (S : Type u) [AddIdempSemiring S] {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    MatrixSemiring (Fin m) S ↪[addIdempSemiring] MatrixSemiring (Fin n) S :=
  pullbackEmbedding (finRetract hm) (finRetract_surjective hm hmn)

theorem finEmbedding_def (S : Type u) [AddIdempSemiring S] {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (finEmbedding S hm hmn).toFun = pullback (finRetract hm) := rfl

@[simp, grind =] theorem finEmbedding_apply {S : Type u} [AddIdempSemiring S] {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (A : MatrixSemiring (Fin m) S) (i j : Fin n) :
    finEmbedding S hm hmn A i j = A (finRetract hm i) (finRetract hm j) := rfl

/-- Every equation satisfied by `MatrixSemiring (Fin n) S` is satisfied by
`MatrixSemiring (Fin m) S` whenever `1 ≤ m ≤ n`. -/
theorem satisfiesEquation_of_fin_le {S : Type u} [AddIdempSemiring S] {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) {α : Type*} {t₁ t₂ : addIdempSemiring.Term α}
    (h : SatisfiesEquation (MatrixSemiring (Fin n) S) t₁ t₂) :
    SatisfiesEquation (MatrixSemiring (Fin m) S) t₁ t₂ :=
  (finEmbedding S hm hmn).satisfiesEquation h

end PullbackEmbeddings

end MatrixSemiring

/-! ### Variety Inclusions, Opposite Basability, and Two-Element Benchmarks -/

section VarietiesAndBenchmarks

/-- Every equation satisfied by `MatrixSemiring ι S` over a nonempty finite `ι` holds in `S`. -/
theorem satisfiesEquation_of_matrixSemiring {ι : Type u} [Fintype ι] [Nonempty ι] {S : Type v}
    [AddIdempSemiring S] {α : Type*} {t₁ t₂ : addIdempSemiring.Term α}
    (h : SatisfiesEquation (MatrixSemiring ι S) t₁ t₂) : SatisfiesEquation S t₁ t₂ :=
  (MatrixSemiring.constEmbedding ι S).satisfiesEquation h

/-- Over a nonempty finite index type `ι`, `Id(MatrixSemiring ι S) ⊆ Id(S)`. -/
theorem finEqTheory_matrixSemiring_subset (ι : Type u) [Fintype ι] [Nonempty ι] (S : Type v)
    [AddIdempSemiring S] :
    finEqTheory addIdempSemiring (MatrixSemiring ι S) ⊆ finEqTheory addIdempSemiring S :=
  finEqTheory_subset_of_embedding (MatrixSemiring.constEmbedding ι S)

/-- Over a nonempty finite index type `ι : Type u`, `variety S ⊆ variety (MatrixSemiring ι S)`. -/
theorem variety_subset_variety_matrixSemiring (ι : Type u) [Fintype ι] [Nonempty ι] (S : Type u)
    [AddIdempSemiring S] : variety S ⊆ variety (MatrixSemiring ι S) :=
  variety_subset_of_embedding (MatrixSemiring.constEmbedding ι S)

/-- For `n > 0` and any `S : Type u`, `variety S ⊆ variety (MatrixSemiring (Fin n) S)`. -/
theorem variety_subset_variety_matrixSemiring_fin (S : Type u) [AddIdempSemiring S] {n : ℕ}
    (hn : 0 < n) : variety S ⊆ variety (MatrixSemiring (Fin n) S) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  variety_subset_of_embedding (MatrixSemiring.constEmbedding (Fin n) S)

/-- Universe-lifted index equivalence `variety (MatrixSemiring (ULift (Fin n)) S) =
variety (MatrixSemiring (Fin n) S)`. -/
theorem variety_matrixSemiring_ulift_fin_eq (S : Type u) [AddIdempSemiring S] (n : ℕ) :
    variety (MatrixSemiring (ULift.{u} (Fin n)) S) = variety (MatrixSemiring (Fin n) S) :=
  variety_eq_of_equiv (MatrixSemiring.reindexEquiv Equiv.ulift)

/-- For `n > 0` and `S : Type u`, `variety S ⊆ variety (MatrixSemiring (ULift (Fin n)) S)`. -/
theorem variety_subset_variety_matrixSemiring_ulift_fin (S : Type u) [AddIdempSemiring S] {n : ℕ}
    (hn : 0 < n) : variety S ⊆ variety (MatrixSemiring (ULift.{u} (Fin n)) S) := by
  rw [variety_matrixSemiring_ulift_fin_eq]
  exact variety_subset_variety_matrixSemiring_fin S hn

/-- Finite basability of `MatrixSemiring ι S` is invariant under passing from `S` to `Sᵐᵒᵖ`. -/
@[simp] theorem isFinitelyBased_matrixSemiring_mulOpposite_iff (ι : Type u) [Fintype ι]
    (S : Type v) [AddIdempSemiring S] :
    IsFinitelyBased addIdempSemiring (MatrixSemiring ι Sᵐᵒᵖ) ↔
      IsFinitelyBased addIdempSemiring (MatrixSemiring ι S) := by
  rw [← (MatrixSemiring.transposeMulOppositeEquiv ι S).isFinitelyBased_iff,
    isFinitelyBased_mulOpposite_iff]

/-- Finite basability of `variety (MatrixSemiring ι S)` is invariant under passing to `Sᵐᵒᵖ`. -/
theorem isFinitelyBasedClass_variety_matrixSemiring_mulOpposite_iff (ι : Type u) [Fintype ι]
    (S : Type u) [AddIdempSemiring S] :
    IsFinitelyBasedClass (variety (MatrixSemiring ι Sᵐᵒᵖ)) ↔
      IsFinitelyBasedClass (variety (MatrixSemiring ι S)) := by
  rw [← isFinitelyBased_iff_isFinitelyBasedClass_variety,
    ← isFinitelyBased_iff_isFinitelyBasedClass_variety,
    isFinitelyBased_matrixSemiring_mulOpposite_iff]

/-- Antitonicity of equational theories `Id(MatrixSemiring (Fin n) S) ⊆
Id(MatrixSemiring (Fin m) S)` for `1 ≤ m ≤ n`. -/
theorem finEqTheory_matrixSemiring_fin_anti (S : Type u) [AddIdempSemiring S] {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    finEqTheory addIdempSemiring (MatrixSemiring (Fin n) S) ⊆
      finEqTheory addIdempSemiring (MatrixSemiring (Fin m) S) :=
  finEqTheory_subset_of_embedding (MatrixSemiring.finEmbedding S hm hmn)

/-- **Ascending chain of matrix varieties**: for `1 ≤ m ≤ n`, `variety (MatrixSemiring (Fin m) S)
⊆ variety (MatrixSemiring (Fin n) S)`. -/
theorem variety_matrixSemiring_fin_mono (S : Type u) [AddIdempSemiring S] {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    variety (MatrixSemiring (Fin m) S) ⊆ variety (MatrixSemiring (Fin n) S) :=
  variety_subset_of_embedding (MatrixSemiring.finEmbedding S hm hmn)

/-- Universe-lifted index form of `variety_matrixSemiring_fin_mono`. -/
theorem variety_matrixSemiring_ulift_fin_mono (S : Type u) [AddIdempSemiring S] {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    variety (MatrixSemiring (ULift.{u} (Fin m)) S) ⊆
      variety (MatrixSemiring (ULift.{u} (Fin n)) S) := by
  rw [variety_matrixSemiring_ulift_fin_eq, variety_matrixSemiring_ulift_fin_eq]
  exact variety_matrixSemiring_fin_mono S hm hmn

private lemma matrixSemiring_N2_mul_eq_const_zero {ι : Type u} [Fintype ι]
    (A B : MatrixSemiring ι N2) : A * B = MatrixSemiring.const ι N2.zero :=
  MatrixSemiring.ext fun i _ ↦ by
    simp only [MatrixSemiring.mul_apply, N2.mul_apply, finsetSum_const, MatrixSemiring.const_apply]

/-- **Variety collapse for `N2`**: for every nonempty finite `ι : Type`, `MatrixSemiring ι N2`
generates the exact same variety as `N2`. -/
theorem variety_N2_eq_variety_matrixSemiring (ι : Type) [Fintype ι] [Nonempty ι] :
    variety N2 = variety (MatrixSemiring ι N2) := by
  refine Set.Subset.antisymm (variety_subset_variety_matrixSemiring ι N2) ?_
  have hmod : ∀ d ∈ ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ n2RelAxioms),
      SatisfiesEquation (MatrixSemiring ι N2) d.2.1 d.2.2 := by
    intro d hd
    rcases hd with hai | hn2
    · exact satisfies_aiAxioms d (Finset.mem_coe.mp hai)
    · simp only [n2RelAxioms_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn2
      rcases hn2 with rfl | rfl
      · intro v
        simp only [realize_mulTerm, Term.realize_var, matrixSemiring_N2_mul_eq_const_zero]
      · intro v
        simp only [realize_addTerm, realize_mulTerm, Term.realize_var,
          matrixSemiring_N2_mul_eq_const_zero]
        exact MatrixSemiring.ext fun i j ↦ (N2.zero_add _).symm
  intro A hA
  rw [mem_variety_iff] at hA ⊢
  intro e he
  exact hA e ((isBasisFor_N2.2 e (mem_finEqTheory_iff.mpr he)).sound hmod)

/-- **Variety collapse benchmark (`2 × 2` over `N2`)**: `V(N2) = V(M_2(N2))`. -/
theorem variety_N2_eq_variety_matrixSemiring_two :
    variety N2 = variety (MatrixSemiring (Fin 2) N2) :=
  variety_N2_eq_variety_matrixSemiring (Fin 2)

/-- `MatrixSemiring (Fin 2) D2` fails multiplicative commutativity `x₀ * x₁ ≈ x₁ * x₀`. -/
theorem not_satisfiesEquation_matrixSemiring_two_D2_mul_comm :
    ¬ SatisfiesEquation (MatrixSemiring (Fin 2) D2)
        (mulTerm (.var 0) (.var 1) : addIdempSemiring.Term (Fin 2))
        (mulTerm (.var 1) (.var 0)) := by
  intro hcomm
  let e01 : MatrixSemiring (Fin 2) D2 :=
    MatrixSemiring.of fun i j ↦ if i = 0 ∧ j = 1 then .one else .zero
  let e10 : MatrixSemiring (Fin 2) D2 :=
    MatrixSemiring.of fun i j ↦ if i = 1 ∧ j = 0 then .one else .zero
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  have heq := congrArg (fun M : MatrixSemiring (Fin 2) D2 ↦ M 0 0) (hcomm ![e01, e10])
  simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, MatrixSemiring.mul_apply] at heq
  have h0 : (Finset.univ : Finset (Fin 2)).Nonempty := @Finset.univ_nonempty (Fin 2) _ ⟨0⟩
  rw [finsetSum_congr h0 (Finset.insert_nonempty 0 {1}) huniv (fun _ _ ↦ rfl),
    finsetSum_insert (Finset.singleton_nonempty 1), finsetSum_singleton,
    finsetSum_congr h0 (Finset.insert_nonempty 0 {1}) huniv (fun _ _ ↦ rfl),
    finsetSum_insert (Finset.singleton_nonempty 1), finsetSum_singleton] at heq
  dsimp [e01, e10] at heq
  cases heq

/-- **Strict variety growth benchmark (`2 × 2` over `D2`)**: `V(D2) < V(M_2(D2))`. -/
theorem variety_D2_ssubset_variety_matrixSemiring_two :
    variety D2 < variety (MatrixSemiring (Fin 2) D2) := by
  refine lt_of_le_not_ge (variety_subset_variety_matrixSemiring_fin D2 (by decide)) fun hle ↦ ?_
  have hmem : bundled (MatrixSemiring (Fin 2) D2) ∈ variety D2 :=
    hle (subset_classHSP _ (Set.mem_singleton _))
  have hd2 : SatisfiesEquation D2
      (mulTerm (.var 0) (.var 1) : addIdempSemiring.Term (Fin 2)) (mulTerm (.var 1) (.var 0)) := by
    rw [satisfiesEquation_D2_iff_forall_vars]; decide
  exact not_satisfiesEquation_matrixSemiring_two_D2_mul_comm
    (mem_variety_iff.mp hmem ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩ hd2)

end VarietiesAndBenchmarks

end AddIdempSemiring
