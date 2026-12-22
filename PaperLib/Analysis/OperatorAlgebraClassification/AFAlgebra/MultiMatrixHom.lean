module

public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0

/-!
# Multi-Matrix $C^*$-Algebra $*$-Homomorphisms: $K_0$-Lifting and Unitary Conjugacy

Proves the finite-dimensional Bratteli–Elliott classification theorems for $*$-homomorphisms
between multi-matrix $C^*$-algebras $A_d = \prod_i \mathrm{M}_{d_i}(\mathbb{C})$
(`CStarMatrix.MultiMatrixCStar d`):

1. **Simplicial $K_0$-matrices**: canonical bijection `orderAddMonoidHomPiEquivNatMatrix` between
   $(\mathbb{Z}^{r_1}, \mathbb{N}^{r_1}) \to_{+o} (\mathbb{Z}^{r_2}, \mathbb{N}^{r_2})$ and
   $\mathrm{M}_{r_2 \times r_1}(\mathbb{N})$.
2. **$K_0$-lifting (unital and non-unital)**: $\alpha : K_0(A_{d_1}) \to_{+o} K_0(A_{d_2})$ lifts
   to a unital (resp. non-unital) $*$-homomorphism iff $\alpha([1_{A_{d_1}}]_0) = [1_{A_{d_2}}]_0$
   (resp. $\le [1_{A_{d_2}}]_0$).
3. **Unitary-conjugation invariance and isometry**: inner unitary conjugation acts trivially on
   $K_0$ and defines an isometric $*$-automorphism on any unital $C^*$-ring.
4. **Uniqueness up to unitary conjugacy (Bratteli–Elliott lemma)**: two non-unital or unital
   $*$-homomorphisms between complex matrix or multi-matrix $C^*$-algebras induce the same map on
   $K_0$ iff they are unitarily conjugate, hence every $*$-homomorphism is unitarily conjugate to
   its canonical Bratteli block-diagonal model.
5. **Concrete nontrivial witnesses**: explicit embeddings $\mathrm{M}_2(\mathbb{C}) \to
   \mathrm{M}_4(\mathbb{C})$ comparing $x \mapsto \mathrm{diag}(x, x)$, its basis-swapped
   interleaved conjugate, and the upper-left corner embedding $x \mapsto \mathrm{diag}(x, 0)$.

## Main declarations

- **Simplicial $K_0$-matrices**: `orderAddMonoidHomPiEquivNatMatrix`,
  `natMatrixOfOrderHom`, `orderHomOfNatMatrix`.
- **Multi-matrix $K_0$-lifting**: `bratteliMultiMatrixNonUnitalHom`,
  `exists_starAlgHom_of_pi_orderHom_eq`, `exists_starAlgHom_iff_k0Unit_eq`,
  `exists_nonUnitalStarAlgHom_of_pi_orderHom_le`, `exists_nonUnitalStarAlgHom_iff_k0Unit_le`.
- **Unitary conjugacy (Bratteli–Elliott lemma)**: `isometry_and_orderedK0_map_conjStarAlgAut`,
  `exists_unitary_conj_multiMatrix_iff_orderedK0_map_eq`,
  `exists_unitary_conj_multiMatrix_unital_iff_orderedK0_map_eq`,
  `exists_unitary_conj_bratteliMultiMatrixNonUnitalHom`,
  `exists_unitary_conj_bratteliMultiMatrixHom`.
-/

@[expose] public section

open scoped Matrix

namespace CStarMatrix
open StarProjection

/-! ### Nonnegative Integer Matrices and Ordered Homomorphisms on $\mathbb{Z}^r$ -/

section SimplicialMatrices
variable {r₁ r₂ : ℕ}

/-- Nonnegative integer matrix associated to $\alpha : \mathbb{Z}^{r_1} \to_{+o} \mathbb{Z}^{r_2}$,
with $(i, j)$-entry $\alpha(e_j)_i$. -/
def natMatrixOfOrderHom (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) : Matrix (Fin r₂) (Fin r₁) ℕ :=
  Matrix.of fun i j ↦ (α (Pi.single j (1 : ℤ)) i).toNat

@[simp, grind =] lemma natMatrixOfOrderHom_apply (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ))
    (i : Fin r₂) (j : Fin r₁) :
    natMatrixOfOrderHom α i j = (α (Pi.single j (1 : ℤ)) i).toNat := rfl

@[grind =] lemma natCast_natMatrixOfOrderHom_apply (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ))
    (i : Fin r₂) (j : Fin r₁) :
    ((natMatrixOfOrderHom α i j : ℕ) : ℤ) = α (Pi.single j (1 : ℤ)) i :=
  Int.toNat_of_nonneg <| by
    have h0 : (0 : Fin r₁ → ℤ) ≤ Pi.single j (1 : ℤ) := fun k ↦ by
      by_cases hk : k = j <;> [subst hk; simp [Pi.single_eq_of_ne hk]]; simp
    simpa only [map_zero, Pi.zero_apply] using OrderHomClass.mono α h0 i

/-- Matrix multiplication by `natMatrixOfOrderHom α` reproduces $\alpha$ on $\mathbb{Z}^{r_1}$. -/
theorem mulVec_natMatrixOfOrderHom (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) (v : Fin r₁ → ℤ) :
    ((natMatrixOfOrderHom α).map (Nat.cast : ℕ → ℤ)).mulVec v = α v := by
  have hv : v = ∑ j : Fin r₁, v j • Pi.single j (1 : ℤ) := by
    ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
  conv_rhs => rw [hv, map_sum]
  ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, natCast_natMatrixOfOrderHom_apply, map_zsmul, Pi.smul_apply,
    zsmul_eq_mul, Int.cast_id, mul_comm]

/-- Ordered homomorphism $\mathbb{Z}^{r_1} \to_{+o} \mathbb{Z}^{r_2}$ given by left multiplication
by $M \in \mathrm{M}_{r_2 \times r_1}(\mathbb{N})$. -/
def orderHomOfNatMatrix (M : Matrix (Fin r₂) (Fin r₁) ℕ) : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ) where
  toFun v := (M.map (Nat.cast : ℕ → ℤ)).mulVec v
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _
  monotone' _ _ huv i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (Int.natCast_nonneg _)

@[simp, grind =] lemma orderHomOfNatMatrix_apply (M : Matrix (Fin r₂) (Fin r₁) ℕ)
    (v : Fin r₁ → ℤ) : orderHomOfNatMatrix M v = (M.map (Nat.cast : ℕ → ℤ)).mulVec v := rfl

/-- Canonical bijection between $(\mathbb{Z}^{r_1}, \mathbb{N}^{r_1}) \to_{+o}
(\mathbb{Z}^{r_2}, \mathbb{N}^{r_2})$ and $\mathrm{M}_{r_2 \times r_1}(\mathbb{N})$. -/
def orderAddMonoidHomPiEquivNatMatrix (r₁ r₂ : ℕ) :
    ((Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) ≃ Matrix (Fin r₂) (Fin r₁) ℕ where
  toFun := natMatrixOfOrderHom
  invFun := orderHomOfNatMatrix
  left_inv α := by ext v i; exact congrFun (mulVec_natMatrixOfOrderHom α v) i
  right_inv M := by
    ext i j; simp only [natMatrixOfOrderHom_apply, orderHomOfNatMatrix_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp

@[simp] lemma orderAddMonoidHomPiEquivNatMatrix_apply (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) :
    orderAddMonoidHomPiEquivNatMatrix r₁ r₂ α = natMatrixOfOrderHom α := rfl

@[simp] lemma orderAddMonoidHomPiEquivNatMatrix_symm_apply (M : Matrix (Fin r₂) (Fin r₁) ℕ) :
    (orderAddMonoidHomPiEquivNatMatrix r₁ r₂).symm M = orderHomOfNatMatrix M := rfl

private lemma mulVec_natMatrixOfOrderHom_natCast (d₁ : Fin r₁ → ℕ)
    (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) (i : Fin r₂) :
    ((natMatrixOfOrderHom α).map (Nat.cast : ℕ → ℤ)).mulVec (fun j ↦ (d₁ j : ℤ)) i =
      ((∑ j : Fin r₁, natMatrixOfOrderHom α i j * d₁ j : ℕ) : ℤ) := by
  simp [Matrix.mulVec, dotProduct]

/-- Row-sum equality for `natMatrixOfOrderHom α` is equivalent to $\alpha(d_1) = d_2$. -/
lemma rowSum_natMatrixOfOrderHom_eq_iff (d₁ : Fin r₁ → ℕ) (d₂ : Fin r₂ → ℕ)
    (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) :
    (∀ i : Fin r₂, ∑ j : Fin r₁, natMatrixOfOrderHom α i j * d₁ j = d₂ i) ↔
      α (fun j ↦ (d₁ j : ℤ)) = fun i ↦ (d₂ i : ℤ) := by
  rw [← mulVec_natMatrixOfOrderHom α, funext_iff]
  exact forall_congr' fun i ↦ by rw [mulVec_natMatrixOfOrderHom_natCast, Int.ofNat_inj]

/-- Row-sum inequality for `natMatrixOfOrderHom α` is equivalent to $\alpha(d_1) \le d_2$. -/
lemma rowSum_natMatrixOfOrderHom_le_iff (d₁ : Fin r₁ → ℕ) (d₂ : Fin r₂ → ℕ)
    (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ)) :
    (∀ i : Fin r₂, ∑ j : Fin r₁, natMatrixOfOrderHom α i j * d₁ j ≤ d₂ i) ↔
      α (fun j ↦ (d₁ j : ℤ)) ≤ fun i ↦ (d₂ i : ℤ) := by
  rw [← mulVec_natMatrixOfOrderHom α]
  exact forall_congr' fun i ↦ by rw [mulVec_natMatrixOfOrderHom_natCast, Int.ofNat_le]

end SimplicialMatrices

/-! ### Non-Unital Bratteli Homomorphisms and $K_0$-Lifting -/

section BratteliLifting

section OrderedK0Hom
variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
  [Fact (positiveCone A).IsPointed] [Fact (positiveCone B).IsPointed]
  {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
/-- Ordered additive homomorphism on pointed-cone $K_0$ induced by a $*$-ring homomorphism. -/
noncomputable def orderedK0OrderHom (φ : F) :
    Order.WithCone (positiveCone A) →+o Order.WithCone (positiveCone B) :=
  Order.WithCone.orderAddMonoidHomMk (OrderedK0.map φ)
    (fun _ hg ↦ OrderedK0.map_mem_positiveCone φ hg)

@[simp, grind =] lemma orderedK0OrderHom_toCone (φ : F) (g : OrderedK0 A) :
    orderedK0OrderHom φ (Order.WithCone.toCone _ g) =
      Order.WithCone.toCone _ (OrderedK0.map φ g) := rfl
end OrderedK0Hom

/-- Any non-unital $*$-ring homomorphism $\varphi : A \to B$ between unital $*$-rings satisfies
$K_0(\varphi)([1_A]_0) \le [1_B]_0$ in `positiveCone B`. -/
theorem k0Unit_sub_orderedK0_map_mem_positiveCone {A B : Type*} [Semiring A] [StarRing A]
    [Ring B] [StarRing B] {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) :
    k0Unit B - OrderedK0.map φ (k0Unit A) ∈ positiveCone B := by
  have hp : IsStarProjection (φ 1) := (IsStarProjection.one A).map φ
  have hsum : k0OfLevelOne (φ 1) hp + k0OfLevelOne (1 - φ 1) hp.one_sub = k0Unit B := by
    rw [← k0OfLevelOne_add_of_mul_eq_zero hp hp.one_sub hp.mul_one_sub_self,
      k0Unit_eq_k0OfLevelOne_one]
    exact k0OfLevelOne_eq_of_murrayVonNeumannEquiv
      ((add_sub_cancel (φ 1) 1).symm ▸ murrayVonNeumannEquiv_refl (.one B))
  rw [k0Unit_eq_k0OfLevelOne_one (A := A), OrderedK0.map_k0OfLevelOne, ← hsum, add_sub_cancel_left]
  exact k0OfLevelOne_mem_positiveCone _ hp.one_sub

private noncomputable def k0PiHom {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    (α : Order.WithCone (positiveCone (MultiMatrixCStar d₁)) →+o
      Order.WithCone (positiveCone (MultiMatrixCStar d₂))) : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ) where
  toFun v := orderedK0MultiMatrixIsoPi d₂ (α ((orderedK0MultiMatrixIsoPi d₁).symm v))
  map_zero' := by simp
  map_add' _ _ := by simp
  monotone' _ _ huv := (map_le_map_iff (orderedK0MultiMatrixIsoPi d₂)).mpr
    (OrderHomClass.mono α ((map_le_map_iff (orderedK0MultiMatrixIsoPi d₁).symm).mpr huv))

private lemma orderedK0OrderHom_eq_of_pi_eq {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    {F : Type*} [FunLike F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)]
    [NonUnitalRingHomClass F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)]
    [StarHomClass F (MultiMatrixCStar d₁) (MultiMatrixCStar d₂)] (φ : F)
    (α : Order.WithCone (positiveCone (MultiMatrixCStar d₁)) →+o
      Order.WithCone (positiveCone (MultiMatrixCStar d₂)))
    (h : ∀ g : OrderedK0 (MultiMatrixCStar d₁),
      orderedK0MultiMatrixIsoPi d₂ (Order.WithCone.toCone _ (OrderedK0.map φ g)) =
        k0PiHom α (orderedK0MultiMatrixIsoPi d₁ (Order.WithCone.toCone _ g))) :
    orderedK0OrderHom φ = α := by
  ext x
  obtain ⟨g, rfl⟩ := (Order.WithCone.toCone (positiveCone (MultiMatrixCStar d₁))).surjective x
  refine (orderedK0MultiMatrixIsoPi d₂).injective ?_
  change orderedK0MultiMatrixIsoPi d₂ (Order.WithCone.toCone _ (OrderedK0.map φ g)) =
    orderedK0MultiMatrixIsoPi d₂ (α (Order.WithCone.toCone _ g))
  rw [h g]; exact congrArg (orderedK0MultiMatrixIsoPi d₂ ∘ α)
    (OrderAddMonoidIso.symm_apply_apply _ _)

private lemma sum_fin_padZero {S B : ℕ} (h : S ≤ B) (f : Fin B → ℂ) (g : Fin S → ℂ)
    (hlo : ∀ k : Fin S, f (Fin.castLE h k) = g k) (hhi : ∀ k : Fin B, ¬ k.val < S → f k = 0) :
    ∑ k : Fin B, f k = ∑ k : Fin S, g k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin B ↦ k.val < S),
    Finset.sum_eq_zero (fun k hk ↦ hhi k (Finset.mem_filter.mp hk).2), add_zero]; symm
  exact Finset.sum_nbij (fun k : Fin S ↦ Fin.castLE h k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ (hlo k).symm)

/-- Upper-left corner embedding $\mathrm{M}_S(\mathbb{C}) \hookrightarrow \mathrm{M}_B(\mathbb{C})$
for $S \le B$. -/
def cornerEmbedHom {S B : ℕ} (h : S ≤ B) :
    CStarMatrix (Fin S) (Fin S) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin B) (Fin B) ℂ where
  toFun x := ofMatrix <| Matrix.of fun i j ↦
    if hi : i.val < S then if hj : j.val < S then x ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  map_smul' _ _ := by
    ext i j; simp only [ofMatrix_apply, Matrix.of_apply, smul_apply]; split_ifs <;> simp
  map_zero' := by ext i j; simp
  map_add' _ _ := by
    ext i j; simp only [ofMatrix_apply, Matrix.of_apply, add_apply]; split_ifs <;> simp
  map_mul' _ _ := by
    ext i j; rw [CStarMatrix.mul_apply]; simp only [ofMatrix_apply, Matrix.of_apply]
    by_cases hi : i.val < S <;> by_cases hj : j.val < S
    · simp only [hi, hj, ↓reduceDIte, CStarMatrix.mul_apply]
      exact (sum_fin_padZero h _ _ (fun k ↦ by simp [k.isLt]) (fun k hk ↦ by simp [hk])).symm
    · simp only [hi, hj, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp).symm
    · simp only [hi, ↓reduceDIte]; exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
    · simp only [hi, ↓reduceDIte]; exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  map_star' _ := by
    ext i j; simp only [star_apply, ofMatrix_apply, Matrix.of_apply]
    by_cases hi : i.val < S <;> by_cases hj : j.val < S <;> simp [hi, hj]

@[simp] lemma cornerEmbedHom_apply {S B : ℕ} (h : S ≤ B)
    (x : CStarMatrix (Fin S) (Fin S) ℂ) (i j : Fin B) :
    cornerEmbedHom h x i j =
      if hi : i.val < S then if hj : j.val < S then x ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := rfl

/-- Single-row non-unital Bratteli $*$-homomorphism $A_c \to \mathrm{M}_B(\mathbb{C})$ when
$\sum_j \mathrm{row}_j c_j \le B$, embedding `bratteliRowHom` in the upper-left corner. -/
def bratteliRowNonUnitalHom {m : ℕ} (row c : Fin m → ℕ) {B : ℕ} (hrow : ∑ j, row j * c j ≤ B) :
    MultiMatrixCStar c →⋆ₙₐ[ℂ] CStarMatrix (Fin B) (Fin B) ℂ :=
  (cornerEmbedHom hrow).comp (bratteliRowHom row c rfl).toNonUnitalStarAlgHom

/-- Standard non-unital Bratteli block-diagonal $*$-homomorphism $\Phi_M : A_c \to A_b$ when
$\sum_j M_{ij} c_j \le b_i$ for every $i$. -/
def bratteliMultiMatrixNonUnitalHom {n m : ℕ} {c : Fin m → ℕ} {b : Fin n → ℕ}
    (M : Matrix (Fin n) (Fin m) ℕ) (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j ≤ b i) :
    MultiMatrixCStar c →⋆ₙₐ[ℂ] MultiMatrixCStar b where
  toFun x i := bratteliRowNonUnitalHom (M i) c (hM i) x
  map_smul' r x := funext fun i ↦ map_smul (bratteliRowNonUnitalHom (M i) c (hM i)) r x
  map_mul' x y := funext fun i ↦ map_mul (bratteliRowNonUnitalHom (M i) c (hM i)) x y
  map_zero' := funext fun i ↦ map_zero (bratteliRowNonUnitalHom (M i) c (hM i))
  map_add' x y := funext fun i ↦ map_add (bratteliRowNonUnitalHom (M i) c (hM i)) x y
  map_star' x := funext fun i ↦ map_star (bratteliRowNonUnitalHom (M i) c (hM i)) x

@[simp, grind =] lemma bratteliMultiMatrixNonUnitalHom_apply {n m : ℕ}
    {c : Fin m → ℕ} {b : Fin n → ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j ≤ b i) (x : MultiMatrixCStar c) (i : Fin n) :
    bratteliMultiMatrixNonUnitalHom M hM x i = bratteliRowNonUnitalHom (M i) c (hM i) x := rfl

private lemma trace_flattenRect_eq {r k : ℕ}
    (X : Matrix (Fin r) (Fin r) (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (flattenRect X).trace = ∑ i : Fin r, ∑ a : Fin k, X i i a a :=
  (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin r × Fin k ↦ X p.1 p.1 p.2 p.2)
    fun _ ↦ rfl).trans (Fintype.sum_prod_type _)

private lemma trace_flattenRect_bratteliRowNonUnitalHom {r m : ℕ} (row c : Fin m → ℕ) {B : ℕ}
    (hrow : ∑ j, row j * c j ≤ B) (P : Matrix (Fin r) (Fin r) (MultiMatrixCStar c)) :
    (flattenRect (P.map (bratteliRowNonUnitalHom row c hrow))).trace =
      ∑ j : Fin m, (row j : ℂ) *
        (flattenRect (P.map (fun x : MultiMatrixCStar c ↦ x j))).trace := by
  let e := bratteliBlockIndexEquiv row c rfl
  rw [trace_flattenRect_eq]
  calc ∑ i : Fin r, ∑ a : Fin B, bratteliRowNonUnitalHom row c hrow (P i i) a a
      = ∑ i : Fin r, ∑ b : Fin (∑ j, row j * c j), bratteliRowHom row c rfl (P i i) b b :=
        Finset.sum_congr rfl fun i _ ↦ sum_fin_padZero hrow _ _
          (fun a ↦ by simp [bratteliRowNonUnitalHom, a.isLt])
          (fun a ha ↦ by simp [bratteliRowNonUnitalHom, ha])
    _ = ∑ i : Fin r, ∑ s : (Σ p : (Σ j : Fin m, Fin (row j)), Fin (c p.1)),
          Matrix.blockDiagonal' (fun p : (Σ j : Fin m, Fin (row j)) ↦
            ofMatrix.symm (P i i p.1)) s s :=
        Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = ∑ i : Fin r, ∑ j : Fin m, ∑ _ : Fin (row j), ∑ l : Fin (c j), P i i j l l :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply_eq,
            ofMatrix_symm_apply]
    _ = ∑ j : Fin m, ∑ _ : Fin (row j), ∑ i : Fin r, ∑ l : Fin (c j), P i i j l l := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin m, (row j : ℂ) *
          (flattenRect (P.map (fun x : MultiMatrixCStar c ↦ x j))).trace :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            trace_flattenRect_eq]; rfl

/-- Under `orderedK0MultiMatrixIsoPi`, `bratteliMultiMatrixNonUnitalHom M hM` induces
matrix multiplication $v \mapsto M v$. -/
theorem orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixNonUnitalHom {n m : ℕ}
    {c : Fin m → ℕ} {b : Fin n → ℕ} [∀ j, NeZero (c j)] [∀ i, NeZero (b i)]
    (M : Matrix (Fin n) (Fin m) ℕ) (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j ≤ b i)
    (g : OrderedK0 (MultiMatrixCStar c)) :
    orderedK0MultiMatrixIsoPi b
        (Order.WithCone.toCone _ (OrderedK0.map (bratteliMultiMatrixNonUnitalHom M hM) g)) =
      (M.map (Nat.cast : ℕ → ℤ)).mulVec
        (orderedK0MultiMatrixIsoPi c (Order.WithCone.toCone _ g)) := by
  have hon : ∀ z : ProjectionMonoid (MultiMatrixCStar c),
      orderedK0MultiMatrixIsoPi b (Order.WithCone.toCone _
          (OrderedK0.map (bratteliMultiMatrixNonUnitalHom M hM) (toOrderedK0 z))) =
        (M.map (Nat.cast : ℕ → ℤ)).mulVec
          (orderedK0MultiMatrixIsoPi c (Order.WithCone.toCone _ (toOrderedK0 z))) := fun z ↦
    ProjectionMonoid.ind (fun P ↦ funext fun i ↦ by
      rw [OrderedK0.map_toOrderedK0, orderedK0MultiMatrixIsoPi_toCone_apply,
        OrderedK0.map_toOrderedK0, ProjectionMonoid.map_mk, ProjectionMonoid.map_mk,
        orderedK0AddEquivInt_toOrderedK0, Matrix.mulVec, dotProduct,
        show (P.map (bratteliMultiMatrixNonUnitalHom M hM)).map
          (ProjectionMonoid.piEvalStarRingHom _ i) =
          P.map (bratteliRowNonUnitalHom (M i) c (hM i)) from
          MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ rfl]
      have hnat : projectionMonoidEquivNat (b i)
          (ProjectionMonoid.mk (P.map (bratteliRowNonUnitalHom (M i) c (hM i)))) =
          ∑ j : Fin m, M i j * projectionMonoidEquivNat (c j)
            (ProjectionMonoid.mk (P.map (ProjectionMonoid.piEvalStarRingHom _ j))) := by
        apply Nat.cast_injective (R := ℂ)
        rw [natCast_projectionMonoidEquivNat_mk, Nat.cast_sum]
        simp only [Nat.cast_mul, natCast_projectionMonoidEquivNat_mk]
        exact trace_flattenRect_bratteliRowNonUnitalHom (M i) c (hM i) P.proj
      rw [hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, orderedK0MultiMatrixIsoPi_toCone_apply, OrderedK0.map_toOrderedK0,
        ProjectionMonoid.map_mk, orderedK0AddEquivInt_toOrderedK0, Nat.cast_mul]) z
  obtain ⟨z₁, z₂, rfl⟩ := exists_toOrderedK0_sub g
  simp only [map_sub, hon, ← Matrix.mulVec_sub]

section LiftingTheorems
variable {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
  [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]

/-- Unital $K_0$-lifting in simplicial coordinates: $\alpha : \mathbb{Z}^{r_1} \to_{+o}
\mathbb{Z}^{r_2}$ mapping $d_1 \mapsto d_2$ lifts to a unital $*$-homomorphism. -/
theorem exists_starAlgHom_of_pi_orderHom_eq (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ))
    (hα : α (fun i ↦ (d₁ i : ℤ)) = fun j ↦ (d₂ j : ℤ)) :
    ∃ φ : MultiMatrixCStar d₁ →⋆ₐ[ℂ] MultiMatrixCStar d₂,
      ∀ g : OrderedK0 (MultiMatrixCStar d₁),
        orderedK0MultiMatrixIsoPi d₂ (Order.WithCone.toCone _ (OrderedK0.map φ g)) =
          α (orderedK0MultiMatrixIsoPi d₁ (Order.WithCone.toCone _ g)) :=
  ⟨bratteliMultiMatrixHom (natMatrixOfOrderHom α)
      ((rowSum_natMatrixOfOrderHom_eq_iff d₁ d₂ α).mpr hα),
    fun g ↦ by rw [orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom,
      mulVec_natMatrixOfOrderHom]⟩

/-- Necessary and sufficient condition for lifting $\alpha : K_0(A_{d_1}) \to_{+o} K_0(A_{d_2})$ to
a unital $*$-algebra homomorphism $A_{d_1} \to A_{d_2}$. -/
theorem exists_starAlgHom_iff_k0Unit_eq
    (α : Order.WithCone (positiveCone (MultiMatrixCStar d₁)) →+o
      Order.WithCone (positiveCone (MultiMatrixCStar d₂))) :
    (∃ φ : MultiMatrixCStar d₁ →⋆ₐ[ℂ] MultiMatrixCStar d₂, orderedK0OrderHom φ = α) ↔
      α (Order.WithCone.toCone _ (k0Unit (MultiMatrixCStar d₁))) =
        Order.WithCone.toCone _ (k0Unit (MultiMatrixCStar d₂)) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ by rw [← hφ, orderedK0OrderHom_toCone, OrderedK0.map_k0Unit], fun hα ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_starAlgHom_of_pi_orderHom_eq (k0PiHom α) <| by
    change orderedK0MultiMatrixIsoPi d₂ (α ((orderedK0MultiMatrixIsoPi d₁).symm _)) = _
    rw [← orderedK0MultiMatrixIsoPi_k0Unit d₁, OrderAddMonoidIso.symm_apply_apply,
      hα, orderedK0MultiMatrixIsoPi_k0Unit d₂]
  exact ⟨φ, orderedK0OrderHom_eq_of_pi_eq φ α hφ⟩

/-- Non-unital $K_0$-lifting in simplicial coordinates: $\alpha : \mathbb{Z}^{r_1} \to_{+o}
\mathbb{Z}^{r_2}$ with $\alpha(d_1) \le d_2$ lifts to a non-unital $*$-homomorphism. -/
theorem exists_nonUnitalStarAlgHom_of_pi_orderHom_le (α : (Fin r₁ → ℤ) →+o (Fin r₂ → ℤ))
    (hα : α (fun i ↦ (d₁ i : ℤ)) ≤ fun j ↦ (d₂ j : ℤ)) :
    ∃ φ : MultiMatrixCStar d₁ →⋆ₙₐ[ℂ] MultiMatrixCStar d₂,
      ∀ g : OrderedK0 (MultiMatrixCStar d₁),
        orderedK0MultiMatrixIsoPi d₂ (Order.WithCone.toCone _ (OrderedK0.map φ g)) =
          α (orderedK0MultiMatrixIsoPi d₁ (Order.WithCone.toCone _ g)) :=
  ⟨bratteliMultiMatrixNonUnitalHom (natMatrixOfOrderHom α)
      ((rowSum_natMatrixOfOrderHom_le_iff d₁ d₂ α).mpr hα),
    fun g ↦ by rw [orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixNonUnitalHom,
      mulVec_natMatrixOfOrderHom]⟩

/-- Necessary and sufficient condition for lifting $\alpha : K_0(A_{d_1}) \to_{+o} K_0(A_{d_2})$ to
a non-unital $*$-algebra homomorphism $A_{d_1} \to A_{d_2}$. -/
theorem exists_nonUnitalStarAlgHom_iff_k0Unit_le
    (α : Order.WithCone (positiveCone (MultiMatrixCStar d₁)) →+o
      Order.WithCone (positiveCone (MultiMatrixCStar d₂))) :
    (∃ φ : MultiMatrixCStar d₁ →⋆ₙₐ[ℂ] MultiMatrixCStar d₂, orderedK0OrderHom φ = α) ↔
      α (Order.WithCone.toCone _ (k0Unit (MultiMatrixCStar d₁))) ≤
        Order.WithCone.toCone _ (k0Unit (MultiMatrixCStar d₂)) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun hα ↦ ?_⟩
  · rw [← hφ, orderedK0OrderHom_toCone, Order.WithCone.le_iff_sub_mem,
      Order.WithCone.ofCone_toCone, Order.WithCone.ofCone_toCone]
    exact k0Unit_sub_orderedK0_map_mem_positiveCone φ
  · obtain ⟨φ, hφ⟩ := exists_nonUnitalStarAlgHom_of_pi_orderHom_le (k0PiHom α) <| by
      change orderedK0MultiMatrixIsoPi d₂ (α ((orderedK0MultiMatrixIsoPi d₁).symm _)) ≤ _
      rw [← orderedK0MultiMatrixIsoPi_k0Unit d₁, OrderAddMonoidIso.symm_apply_apply,
        ← orderedK0MultiMatrixIsoPi_k0Unit d₂]
      exact (map_le_map_iff (orderedK0MultiMatrixIsoPi d₂)).mpr hα
    exact ⟨φ, orderedK0OrderHom_eq_of_pi_eq φ α hφ⟩

end LiftingTheorems
end BratteliLifting

/-! ### Unitary-Conjugation Invariance on $K_0$ and Isometry -/

section UnitaryConjugationInvariance

/-- Two $*$-homomorphisms conjugate by $u \in \mathcal{U}(B)$ induce the same map on $K_0$. -/
theorem orderedK0_map_eq_of_unitary_conj {A B : Type*} [NonUnitalSemiring A] [StarRing A]
    [Semiring B] [StarRing B] {F G : Type*}
    [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    [FunLike G A B] [NonUnitalRingHomClass G A B] [StarHomClass G A B]
    {φ : F} {ψ : G} (u : unitary B)
    (hconj : ∀ x : A, ψ x = (u : B) * φ x * star (u : B)) :
    OrderedK0.map φ = OrderedK0.map ψ := by
  let c : B →⋆ₙ+* B :=
    { toFun := fun b ↦ (u : B) * b * star (u : B), map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_mul' := fun a b ↦ by
        calc (u : B) * (a * b) * star (u : B)
            = (u : B) * a * (star (u : B) * (u : B)) * b * star (u : B) := by
              rw [(Unitary.mem_iff.mp u.property).1]; simp only [mul_one, mul_assoc]
          _ = (u : B) * a * star (u : B) * ((u : B) * b * star (u : B)) := by simp only [mul_assoc]
      map_star' := fun _ ↦ by simp [mul_assoc] }
  let φ' : A →⋆ₙ+* B :=
    { toFun := φ, map_zero' := map_zero φ, map_add' := map_add φ, map_mul' := map_mul φ,
      map_star' := map_star φ }
  rw [OrderedK0.map_congr (φ := ψ) (ψ := c.comp φ') hconj, OrderedK0.map_comp,
    OrderedK0.map_innerUnitary_eq_id u c (fun _ ↦ rfl), AddMonoidHom.id_comp,
    ← OrderedK0.map_congr (φ := φ) (ψ := φ') fun _ ↦ rfl]

/-- Inner unitary conjugation `Unitary.conjStarAlgAut S A u` is an isometric $*$-automorphism
acting trivially on $K_0(A)$. -/
theorem isometry_and_orderedK0_map_conjStarAlgAut {S A : Type*} [NormedRing A] [StarRing A]
    [CStarRing A] [SMul S A] [IsScalarTower S A A] [SMulCommClass S A A] (u : unitary A) :
    Isometry (Unitary.conjStarAlgAut S A u) ∧
      OrderedK0.map (Unitary.conjStarAlgAut S A u) = AddMonoidHom.id (OrderedK0 A) :=
  ⟨AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul],
    OrderedK0.map_innerUnitary_eq_id u _ fun _ ↦ rfl⟩

end UnitaryConjugationInvariance

/-! ### Partial Isometries and Unitary Extension in Complex Matrix Algebras -/

section PartialIsometryExtension

/-- Orthogonal projections in $\mathrm{M}_n(\mathbb{C})$ with equal trace are Murray–von Neumann
equivalent via a partial isometry $v \in \mathrm{M}_n(\mathbb{C})$. -/
theorem exists_partialIsometry_of_trace_eq {n : ℕ} {p q : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (htr : p.trace = q.trace) :
    ∃ v : Matrix (Fin n) (Fin n) ℂ, vᴴ * v = p ∧ v * vᴴ = q := by
  obtain ⟨r₁, W₁, _, hW₁_l, hW₁_r, htr₁⟩ := exists_isometry_decomp_of_isStarProjection_complex p hp
  obtain ⟨r₂, W₂, _, hW₂_l, hW₂_r, htr₂⟩ := exists_isometry_decomp_of_isStarProjection_complex q hq
  obtain rfl : r₁ = r₂ := Nat.cast_injective (R := ℂ) (htr₁.symm.trans (htr.trans htr₂))
  exact ⟨W₂ * W₁ᴴ,
    by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W₂ᴴ, hW₂_l, Matrix.one_mul, hW₁_r],
    by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W₁ᴴ, hW₁_l, Matrix.one_mul, hW₂_r]⟩

private lemma eq_zero_of_star_mul_self_eq_zero {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) ℂ)
    (h : star X * X = 0) : X = 0 := by
  ext i j
  have hre : ∑ k : Fin n, ‖X k j‖ ^ 2 = 0 := by
    have hjj : (∑ k : Fin n, star (X k j) * X k j) = 0 := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using congrFun (congrFun h j) j
    simpa [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re hjj
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre i (Finset.mem_univ _)))

private lemma mul_initialProj_of_partialIsometry {n : ℕ}
    {p v : CStarMatrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection p) (hv : star v * v = p) :
    v * p = v := by
  have hvp := eq_zero_of_star_mul_self_eq_zero (v * (1 - p)) <| by
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star v), hv,
      hp.mul_one_sub_self, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at hvp; exact hvp.symm

private lemma finalProj_mul_of_partialIsometry {n : ℕ}
    {q v : CStarMatrix (Fin n) (Fin n) ℂ} (hq : IsStarProjection q) (hv : v * star v = q) :
    q * v = v := by
  have h1 := mul_initialProj_of_partialIsometry (v := star v) hq
    (by simpa only [star_star] using hv)
  simpa only [star_mul, star_star, hq.isSelfAdjoint.star_eq] using congrArg star h1

/-- Any partial isometry $v \in \mathrm{M}_n(\mathbb{C})$ between $p = v^* v$ and $q = v v^*$
extends to a unitary $u \in \mathcal{U}(\mathrm{M}_n(\mathbb{C}))$ agreeing with $v \cdot v^*$ on
the corner $p \mathrm{M}_n(\mathbb{C}) p$. -/
theorem exists_unitary_extend_partialIsometry {n : ℕ}
    {p q v : CStarMatrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv₁ : star v * v = p) (hv₂ : v * star v = q) :
    ∃ u : unitary (CStarMatrix (Fin n) (Fin n) ℂ),
      (u : CStarMatrix (Fin n) (Fin n) ℂ) * p = v ∧
      q * (u : CStarMatrix (Fin n) (Fin n) ℂ) = v ∧
      ∀ a : CStarMatrix (Fin n) (Fin n) ℂ, p * a = a → a * p = a →
        (u : CStarMatrix (Fin n) (Fin n) ℂ) * a * star (u : CStarMatrix (Fin n) (Fin n) ℂ) =
          v * a * star v := by
  have htr_sub : (ofMatrix.symm (1 - p)).trace = (ofMatrix.symm (1 - q)).trace := by
    have htr_pq : (ofMatrix.symm p).trace = (ofMatrix.symm q).trace := by
      rw [congrArg ofMatrix.symm hv₁.symm, congrArg ofMatrix.symm hv₂.symm]
      exact Matrix.trace_mul_comm (ofMatrix.symm v)ᴴ (ofMatrix.symm v)
    change ((1 : Matrix (Fin n) (Fin n) ℂ) - ofMatrix.symm p).trace =
      ((1 : Matrix (Fin n) (Fin n) ℂ) - ofMatrix.symm q).trace
    rw [Matrix.trace_sub, Matrix.trace_sub, htr_pq]
  obtain ⟨wM, hwM₁, hwM₂⟩ := exists_partialIsometry_of_trace_eq
    (hp.one_sub.map ofMatrixStarAlgEquiv.symm) (hq.one_sub.map ofMatrixStarAlgEquiv.symm) htr_sub
  let w : CStarMatrix (Fin n) (Fin n) ℂ := ofMatrix wM
  have hw₁ : star w * w = 1 - p := congrArg ofMatrix hwM₁
  have hw₂ : w * star w = 1 - q := congrArg ofMatrix hwM₂
  have hvp := mul_initialProj_of_partialIsometry hp hv₁
  have hqv := finalProj_mul_of_partialIsometry hq hv₂
  have hwp0 : w * p = 0 := by
    rw [← mul_initialProj_of_partialIsometry hp.one_sub hw₁, mul_assoc, hp.one_sub_mul_self,
      mul_zero]
  have hqw0 : q * w = 0 := by
    rw [← finalProj_mul_of_partialIsometry hq.one_sub hw₂, ← mul_assoc, hq.mul_one_sub_self,
      zero_mul]
  have hpws : p * star w = 0 := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star hwp0
  have hvw_l : star v * w = 0 := by
    rw [← hqv, star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, hqw0, mul_zero]
  have hvw_r : v * star w = 0 := by rw [← hvp, mul_assoc, hpws, mul_zero]
  refine ⟨⟨v + w, Unitary.mem_iff.mpr
    ⟨by rw [star_add, add_mul, mul_add, mul_add, hv₁, hw₁, hvw_l,
          show star w * v = 0 by simpa [star_mul] using congrArg star hvw_l]; simp,
     by rw [star_add, add_mul, mul_add, mul_add, hv₂, hw₂, hvw_r,
          show w * star v = 0 by simpa [star_mul] using congrArg star hvw_r]; simp⟩⟩,
    by change (v + w) * p = v; rw [add_mul, hvp, hwp0, add_zero],
    by change q * (v + w) = v; rw [mul_add, hqv, hqw0, add_zero], fun a hpa hap ↦ ?_⟩
  change (v + w) * a * star (v + w) = v * a * star v
  rw [add_mul, show w * a = 0 by rw [← hpa, ← mul_assoc, hwp0, zero_mul], add_zero, star_add,
    mul_add, mul_assoc v a (star w), show a * star w = 0 by rw [← hap, mul_assoc, hpws, mul_zero],
    mul_zero, add_zero]

private lemma isStarProjection_stdBasis_diag {m : ℕ} (i : Fin m) :
    IsStarProjection (stdBasis i i) :=
  ⟨by rw [IsIdempotentElem, stdBasis_mul]; simp, by rw [IsSelfAdjoint, star_stdBasis]⟩

private lemma singleBlock_intertwine {m n : ℕ}
    (φ ψ : CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (i₀ : Fin m) {v₀ : CStarMatrix (Fin n) (Fin n) ℂ}
    (hv₀p : v₀ * φ (stdBasis i₀ i₀) = v₀) (hv₀₂ : v₀ * star v₀ = ψ (stdBasis i₀ i₀)) :
    let v := ∑ i : Fin m, ψ (stdBasis i i₀) * v₀ * φ (stdBasis i₀ i)
    v * star v = ψ 1 ∧ ∀ x, v * φ x * star v = ψ x := by
  intro v
  have hstar_v : star v = ∑ i : Fin m, φ (stdBasis i i₀) * star v₀ * ψ (stdBasis i₀ i) := by
    simp only [v, star_sum, star_mul, ← map_star, star_stdBasis, mul_assoc]
  have hconj_basis : ∀ a b : Fin m, v * φ (stdBasis a b) * star v = ψ (stdBasis a b) := by
    intro a b; rw [hstar_v]; dsimp only [v]
    rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hterm : ∀ i j : Fin m, ψ (stdBasis i i₀) * v₀ * φ (stdBasis i₀ i) * φ (stdBasis a b) *
        (φ (stdBasis j i₀) * star v₀ * ψ (stdBasis i₀ j)) =
          if i = a ∧ j = b then ψ (stdBasis a b) else 0 := fun i j ↦ by
      rw [show ψ (stdBasis i i₀) * v₀ * φ (stdBasis i₀ i) * φ (stdBasis a b) *
          (φ (stdBasis j i₀) * star v₀ * ψ (stdBasis i₀ j)) =
          ψ (stdBasis i i₀) * v₀ * (φ (stdBasis i₀ i) * φ (stdBasis a b) * φ (stdBasis j i₀)) *
            star v₀ * ψ (stdBasis i₀ j) by simp only [mul_assoc],
        ← map_mul φ, ← map_mul φ, stdBasis_mul]
      by_cases hia : i = a
      · subst hia; simp only [↓reduceIte, true_and, stdBasis_mul]
        by_cases hjb : j = b
        · subst hjb; simp only [↓reduceIte]
          calc ψ (stdBasis i i₀) * v₀ * φ (stdBasis i₀ i₀) * star v₀ * ψ (stdBasis i₀ j)
              = ψ (stdBasis i i₀) * ((v₀ * φ (stdBasis i₀ i₀)) * star v₀) *
                  ψ (stdBasis i₀ j) := by simp only [mul_assoc]
            _ = ψ (stdBasis i j) := by rw [hv₀p, hv₀₂, ← map_mul, ← map_mul]; simp
        · simp [hjb, Ne.symm hjb]
      · simp [hia]
    simp_rw [hterm]
    rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ b) h)]; simp
  have hconj : ∀ x, v * φ x * star v = ψ x := fun x ↦ by
    conv_lhs => rw [matrix_eq_sum_stdBasis x]
    conv_rhs => rw [matrix_eq_sum_stdBasis x]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hconj_basis]
  have hv_one : v * φ 1 = v := by simp only [v, Finset.sum_mul, mul_assoc, ← map_mul, mul_one]
  exact ⟨by rw [← hconj 1, hv_one], hconj⟩

/-- Partial-isometry intertwining of $\varphi, \psi : \mathrm{M}_m(\mathbb{C}) \to
\mathrm{M}_n(\mathbb{C})$ with equal trace on $E_{00}$. -/
theorem exists_partialIsometry_singleBlock {m n : ℕ}
    (φ ψ : CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (htr : ∀ h : 0 < m,
      (ofMatrix.symm (φ (stdBasis ⟨0, h⟩ ⟨0, h⟩))).trace =
        (ofMatrix.symm (ψ (stdBasis ⟨0, h⟩ ⟨0, h⟩))).trace) :
    ∃ v : CStarMatrix (Fin n) (Fin n) ℂ,
      star v * v = φ 1 ∧ v * star v = ψ 1 ∧ ∀ x, v * φ x * star v = ψ x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ x : CStarMatrix (Fin 0) (Fin 0) ℂ, x = 0 :=
      fun _ ↦ by ext i _; exact Fin.elim0 i
    exact ⟨0, by simp [h0 1], by simp [h0 1], fun x ↦ by simp [h0 x]⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    have hp₀ := (isStarProjection_stdBasis_diag i₀).map φ
    have hq₀ := (isStarProjection_stdBasis_diag i₀).map ψ
    obtain ⟨v₀M, hv₀M₁, hv₀M₂⟩ := exists_partialIsometry_of_trace_eq
      (hp₀.map ofMatrixStarAlgEquiv.symm) (hq₀.map ofMatrixStarAlgEquiv.symm) (htr hm)
    let v₀ : CStarMatrix (Fin n) (Fin n) ℂ := ofMatrix v₀M
    have hv₀₁ : star v₀ * v₀ = φ (stdBasis i₀ i₀) := congrArg ofMatrix hv₀M₁
    have hv₀₂ : v₀ * star v₀ = ψ (stdBasis i₀ i₀) := congrArg ofMatrix hv₀M₂
    obtain ⟨hright, hconj⟩ :=
      singleBlock_intertwine φ ψ i₀ (mul_initialProj_of_partialIsometry hp₀ hv₀₁) hv₀₂
    obtain ⟨hleft, _⟩ := singleBlock_intertwine ψ φ i₀
      (mul_initialProj_of_partialIsometry (v := star v₀) hq₀
        (by simpa only [star_star] using hv₀₂)) (by simpa only [star_star] using hv₀₁)
    let v : CStarMatrix (Fin n) (Fin n) ℂ :=
      ∑ i : Fin m, ψ (stdBasis i i₀) * v₀ * φ (stdBasis i₀ i)
    exact ⟨v, by
      have hs : ∑ i : Fin m, φ (stdBasis i i₀) * star v₀ * ψ (stdBasis i₀ i) = star v := by
        simp only [v, star_sum, star_mul, ← map_star, star_stdBasis, mul_assoc]
      simpa only [hs, star_star] using hleft, hright, hconj⟩

end PartialIsometryExtension

/-! ### Uniqueness up to Unitary Conjugacy: Single-Block and Multi-Matrix Cases -/

section UnitaryConjugacy

private lemma trace_eq_of_orderedK0_levelOne_eq {n : ℕ}
    {p q : CStarMatrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hK0 : k0OfLevelOne p hp = k0OfLevelOne q hq) :
    (ofMatrix.symm p).trace = (ofMatrix.symm q).trace := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Matrix.trace]
  · have : NeZero n := ⟨hn⟩
    have hnat : projectionMonoidEquivNat n
        (ProjectionMonoid.ofProj (Matrix.of fun _ _ : Fin 1 ↦ p)
          (MatrixProjection.isStarProjection_finOne hp)) =
      projectionMonoidEquivNat n
        (ProjectionMonoid.ofProj (Matrix.of fun _ _ : Fin 1 ↦ q)
          (MatrixProjection.isStarProjection_finOne hq)) := by
      have hint := congrArg (orderedK0AddEquivInt n) hK0
      simp only [k0OfLevelOne_def, k0OfProj_def, orderedK0AddEquivInt_toOrderedK0] at hint
      exact Int.ofNat.inj hint
    have hC := congrArg (Nat.cast : ℕ → ℂ) hnat
    rw [ProjectionMonoid.ofProj_def, ProjectionMonoid.ofProj_def,
      natCast_projectionMonoidEquivNat_mk, natCast_projectionMonoidEquivNat_mk,
      trace_flattenRect_eq, trace_flattenRect_eq] at hC
    change ∑ _ : Fin 1, ∑ a : Fin n, p a a = ∑ _ : Fin 1, ∑ a : Fin n, q a a at hC
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at hC
    simpa only [Matrix.trace, Matrix.diag_apply, ofMatrix_symm_apply] using hC

/-- Single-block unitary conjugacy from equal minimal-projection traces. -/
theorem exists_unitary_conj_singleBlock_of_trace_eq {m n : ℕ}
    (φ ψ : CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (htr : ∀ h : 0 < m,
      (ofMatrix.symm (φ (stdBasis ⟨0, h⟩ ⟨0, h⟩))).trace =
        (ofMatrix.symm (ψ (stdBasis ⟨0, h⟩ ⟨0, h⟩))).trace) :
    ∃ u : unitary (CStarMatrix (Fin n) (Fin n) ℂ),
      ∀ x, ψ x = (u : CStarMatrix (Fin n) (Fin n) ℂ) * φ x *
        star (u : CStarMatrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨v, hv₁, hv₂, hvx⟩ := exists_partialIsometry_singleBlock φ ψ htr
  obtain ⟨u, _, _, hu⟩ := exists_unitary_extend_partialIsometry
    ((IsStarProjection.one _).map φ) ((IsStarProjection.one _).map ψ) hv₁ hv₂
  exact ⟨u, fun x ↦ by
    rw [hu (φ x) (by rw [← map_mul, one_mul]) (by rw [← map_mul, mul_one]), hvx]⟩

/-- Single-block Bratteli–Elliott classification on `CStarMatrix`: $\varphi, \psi :
\mathrm{M}_m(\mathbb{C}) \to \mathrm{M}_n(\mathbb{C})$ are unitarily conjugate iff they agree
on $K_0$. -/
theorem exists_unitary_conj_singleBlock_iff_orderedK0_map_eq {m n : ℕ}
    (φ ψ : CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    (∃ u : unitary (CStarMatrix (Fin n) (Fin n) ℂ),
      ∀ x, ψ x = (u : CStarMatrix (Fin n) (Fin n) ℂ) * φ x *
        star (u : CStarMatrix (Fin n) (Fin n) ℂ)) ↔ OrderedK0.map φ = OrderedK0.map ψ := by
  refine ⟨fun ⟨u, hu⟩ ↦ orderedK0_map_eq_of_unitary_conj u hu, fun hK0 ↦
    exists_unitary_conj_singleBlock_of_trace_eq φ ψ fun hm ↦ ?_⟩
  have he := isStarProjection_stdBasis_diag (⟨0, hm⟩ : Fin m)
  have h1 := DFunLike.congr_fun hK0 (k0OfLevelOne (stdBasis ⟨0, hm⟩ ⟨0, hm⟩) he)
  rw [OrderedK0.map_k0OfLevelOne, OrderedK0.map_k0OfLevelOne] at h1
  exact trace_eq_of_orderedK0_levelOne_eq (he.map φ) (he.map ψ) h1

/-- Single-block Bratteli–Elliott classification on `Matrix`: $\varphi, \psi :
\mathrm{M}_m(\mathbb{C}) \to \mathrm{M}_n(\mathbb{C})$ are conjugate in
`Matrix.unitaryGroup (Fin n) ℂ` iff they induce the same homomorphism on $K_0$. -/
theorem exists_unitaryGroup_conj_matrix_iff_orderedK0_map_eq {m n : ℕ}
    (φ ψ : Matrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (∃ u : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ x, ψ x = (u : Matrix (Fin n) (Fin n) ℂ) * φ x *
        star (u : Matrix (Fin n) (Fin n) ℂ)) ↔ OrderedK0.map φ = OrderedK0.map ψ := by
  refine ⟨fun ⟨u, hu⟩ ↦ orderedK0_map_eq_of_unitary_conj u hu, fun hK0 ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_unitary_conj_singleBlock_of_trace_eq
    (ofMatrixStarAlgEquiv.toNonUnitalStarAlgHom.comp
      (φ.comp ofMatrixStarAlgEquiv.symm.toNonUnitalStarAlgHom))
    (ofMatrixStarAlgEquiv.toNonUnitalStarAlgHom.comp
      (ψ.comp ofMatrixStarAlgEquiv.symm.toNonUnitalStarAlgHom)) fun hm ↦ by
    let e₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (1 : ℂ)
    have he₀ : IsStarProjection e₀ :=
      (isStarProjection_stdBasis_diag (⟨0, hm⟩ : Fin m)).map ofMatrixStarAlgEquiv.symm
    have h1 := congrArg (OrderedK0.map (ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)))
      (DFunLike.congr_fun hK0 (k0OfLevelOne e₀ he₀))
    simp only [OrderedK0.map_k0OfLevelOne] at h1
    exact trace_eq_of_orderedK0_levelOne_eq
      ((he₀.map φ).map ofMatrixStarAlgEquiv) ((he₀.map ψ).map ofMatrixStarAlgEquiv) h1
  exact ⟨⟨ofMatrix.symm (u : CStarMatrix (Fin n) (Fin n) ℂ),
      Matrix.mem_unitaryGroup_iff'.mpr (congrArg ofMatrix.symm (Unitary.coe_star_mul_self u))⟩,
    fun x ↦ congrArg ofMatrix.symm (hu (ofMatrix x))⟩

/-- The $i$-th summand inclusion $\mathrm{M}_{d_i}(\mathbb{C}) \hookrightarrow A_d$ as a non-unital
$\mathbb{C}$-$*$-algebra homomorphism. -/
def piSingleNonUnitalStarAlgHom {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    CStarMatrix (Fin (d i)) (Fin (d i)) ℂ →⋆ₙₐ[ℂ] MultiMatrixCStar d where
  toFun a := Pi.single (M := fun j ↦ CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) i a
  map_smul' _ _ := funext fun j ↦ by
    by_cases h : j = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp
  map_zero' := funext fun j ↦ by
    by_cases h : j = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp
  map_add' _ _ := funext fun j ↦ by
    by_cases h : j = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp
  map_mul' _ _ := funext fun j ↦ by
    by_cases h : j = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp
  map_star' _ := funext fun j ↦ by
    by_cases h : j = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp

@[simp, grind =] lemma piSingleNonUnitalStarAlgHom_apply_same {r : ℕ} (d : Fin r → ℕ) (i : Fin r)
    (a : CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) : piSingleNonUnitalStarAlgHom d i a i = a :=
  Pi.single_eq_same (M := fun j ↦ CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) i a

@[simp] lemma piSingleNonUnitalStarAlgHom_apply_of_ne {r : ℕ} (d : Fin r → ℕ) {i j : Fin r}
    (h : j ≠ i) (a : CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    piSingleNonUnitalStarAlgHom d i a j = 0 :=
  Pi.single_eq_of_ne (M := fun k ↦ CStarMatrix (Fin (d k)) (Fin (d k)) ℂ) h a

private lemma piSingleNonUnitalStarAlgHom_mul_of_ne {r : ℕ} (d : Fin r → ℕ) {i₁ i₂ : Fin r}
    (h : i₁ ≠ i₂) (a : CStarMatrix (Fin (d i₁)) (Fin (d i₁)) ℂ)
    (b : CStarMatrix (Fin (d i₂)) (Fin (d i₂)) ℂ) :
    piSingleNonUnitalStarAlgHom d i₁ a * piSingleNonUnitalStarAlgHom d i₂ b = 0 := by
  ext j; by_cases hj : j = i₁
  · subst hj; simp [Pi.mul_apply, piSingleNonUnitalStarAlgHom_apply_of_ne d h]
  · simp [Pi.mul_apply, piSingleNonUnitalStarAlgHom_apply_of_ne d hj]

private lemma multiMatrix_eq_sum_piSingle {r : ℕ} {d : Fin r → ℕ} (x : MultiMatrixCStar d) :
    x = ∑ i : Fin r, piSingleNonUnitalStarAlgHom d i (x i) := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
    (fun _ _ h ↦ by simp [piSingleNonUnitalStarAlgHom_apply_of_ne d (Ne.symm h)])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

private lemma sum_star_mul_of_orth_range {r n : ℕ}
    (w p q : Fin r → CStarMatrix (Fin n) (Fin n) ℂ)
    (hq : ∀ i, IsStarProjection (q i)) (hw : ∀ i, star (w i) * w i = p i)
    (hqw : ∀ i, q i * w i = w i) (hq_orth : ∀ {i j}, i ≠ j → q i * q j = 0) :
    star (∑ i : Fin r, w i) * (∑ i : Fin r, w i) = ∑ i : Fin r, p i := by
  rw [star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have ht : ∀ i j : Fin r, star (w i) * w j = if i = j then p i else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hw i
    · simp only [hij, ↓reduceIte]; rw [← hqw i, ← hqw j, star_mul, (hq i).isSelfAdjoint.star_eq,
        mul_assoc, ← mul_assoc (q i), hq_orth hij, zero_mul, mul_zero]
  simp_rw [ht]; simp

private lemma exists_unitary_conj_multiMatrix_row {r₁ n : ℕ} {d₁ : Fin r₁ → ℕ}
    (φ ψ : MultiMatrixCStar d₁ →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (htr : ∀ (i : Fin r₁) (hi : 0 < d₁ i),
      (ofMatrix.symm (φ (piSingleNonUnitalStarAlgHom d₁ i (stdBasis ⟨0, hi⟩ ⟨0, hi⟩)))).trace =
      (ofMatrix.symm (ψ (piSingleNonUnitalStarAlgHom d₁ i (stdBasis ⟨0, hi⟩ ⟨0, hi⟩)))).trace) :
    ∃ u : unitary (CStarMatrix (Fin n) (Fin n) ℂ),
      ∀ x, ψ x = (u : CStarMatrix (Fin n) (Fin n) ℂ) * φ x *
        star (u : CStarMatrix (Fin n) (Fin n) ℂ) := by
  choose v hv₁ hv₂ hvx using fun i : Fin r₁ ↦ exists_partialIsometry_singleBlock
    (φ.comp (piSingleNonUnitalStarAlgHom d₁ i))
    (ψ.comp (piSingleNonUnitalStarAlgHom d₁ i)) (htr i)
  let p := fun i ↦ φ (piSingleNonUnitalStarAlgHom d₁ i 1)
  let q := fun i ↦ ψ (piSingleNonUnitalStarAlgHom d₁ i 1)
  have hp : ∀ i, IsStarProjection (p i) := fun i ↦
    ((IsStarProjection.one _).map (piSingleNonUnitalStarAlgHom d₁ i)).map φ
  have hq : ∀ i, IsStarProjection (q i) := fun i ↦
    ((IsStarProjection.one _).map (piSingleNonUnitalStarAlgHom d₁ i)).map ψ
  have hvp : ∀ i, v i * p i = v i := fun i ↦ mul_initialProj_of_partialIsometry (hp i) (hv₁ i)
  have hqv : ∀ i, q i * v i = v i := fun i ↦ finalProj_mul_of_partialIsometry (hq i) (hv₂ i)
  let V : CStarMatrix (Fin n) (Fin n) ℂ := ∑ i : Fin r₁, v i
  have hV₁ : star V * V = φ 1 := by
    rw [sum_star_mul_of_orth_range v p q hq hv₁ hqv fun h ↦ by
      rw [← map_mul ψ, piSingleNonUnitalStarAlgHom_mul_of_ne d₁ h, map_zero], ← map_sum]
    exact congrArg φ (multiMatrix_eq_sum_piSingle (1 : MultiMatrixCStar d₁)).symm
  have hV₂ : V * star V = ψ 1 := by
    have h := sum_star_mul_of_orth_range (fun i ↦ star (v i)) q p hp
      (fun i ↦ by rw [star_star]; exact hv₂ i)
      (fun i ↦ by simpa only [star_mul, (hp i).isSelfAdjoint.star_eq] using congrArg star (hvp i))
      fun h ↦ by rw [← map_mul φ, piSingleNonUnitalStarAlgHom_mul_of_ne d₁ h, map_zero]
    rw [star_sum] at h; simp only [star_star] at h
    rw [show V * star V = (∑ i, v i) * ∑ i, star (v i) by rw [star_sum], h, ← map_sum]
    exact congrArg ψ (multiMatrix_eq_sum_piSingle (1 : MultiMatrixCStar d₁)).symm
  have hVx : ∀ (i : Fin r₁) (a : CStarMatrix (Fin (d₁ i)) (Fin (d₁ i)) ℂ),
      V * φ (piSingleNonUnitalStarAlgHom d₁ i a) * star V =
        ψ (piSingleNonUnitalStarAlgHom d₁ i a) := fun i a ↦ by
    have hl : V * φ (piSingleNonUnitalStarAlgHom d₁ i a) =
        v i * φ (piSingleNonUnitalStarAlgHom d₁ i a) := by
      dsimp only [V]; rw [Finset.sum_mul, Finset.sum_eq_single i (fun k _ hki ↦ by
        rw [← hvp k, mul_assoc, ← map_mul φ, piSingleNonUnitalStarAlgHom_mul_of_ne d₁ hki,
          map_zero, mul_zero]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    have hr : φ (piSingleNonUnitalStarAlgHom d₁ i a) * star V =
        φ (piSingleNonUnitalStarAlgHom d₁ i a) * star (v i) := by
      dsimp only [V]; rw [star_sum, Finset.mul_sum, Finset.sum_eq_single i (fun l _ hli ↦ by
        rw [← hvp l, star_mul, (hp l).isSelfAdjoint.star_eq, ← mul_assoc, ← map_mul φ,
          piSingleNonUnitalStarAlgHom_mul_of_ne d₁ (Ne.symm hli), map_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [hl, mul_assoc, hr, ← mul_assoc]; exact hvx i a
  obtain ⟨u, _, _, hu⟩ := exists_unitary_extend_partialIsometry
    ((IsStarProjection.one _).map φ) ((IsStarProjection.one _).map ψ) hV₁ hV₂
  refine ⟨u, fun x ↦ ?_⟩
  rw [hu (φ x) (by rw [← map_mul, one_mul]) (by rw [← map_mul, mul_one])]
  conv_lhs => rw [multiMatrix_eq_sum_piSingle x]
  conv_rhs => rw [multiMatrix_eq_sum_piSingle x]
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul, hVx]

section MultiMatrixUniqueness
variable {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}

/-- Multi-matrix unitary conjugacy from equal minimal-projection traces in each output block. -/
theorem exists_unitary_conj_multiMatrix_of_trace_eq
    (φ ψ : MultiMatrixCStar d₁ →⋆ₙₐ[ℂ] MultiMatrixCStar d₂)
    (htr : ∀ (j : Fin r₂) (i : Fin r₁) (hi : 0 < d₁ i),
      (ofMatrix.symm (φ (piSingleNonUnitalStarAlgHom d₁ i (stdBasis ⟨0, hi⟩ ⟨0, hi⟩)) j)).trace =
      (ofMatrix.symm (ψ (piSingleNonUnitalStarAlgHom d₁ i (stdBasis ⟨0, hi⟩ ⟨0, hi⟩)) j)).trace) :
    ∃ u : unitary (MultiMatrixCStar d₂),
      ∀ x, ψ x = (u : MultiMatrixCStar d₂) * φ x * star (u : MultiMatrixCStar d₂) := by
  let eval : ∀ j : Fin r₂, MultiMatrixCStar d₂ →⋆ₙₐ[ℂ]
      CStarMatrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ := fun j ↦
    { toFun := fun y ↦ y j, map_smul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  choose u hu using fun j ↦
    exists_unitary_conj_multiMatrix_row ((eval j).comp φ) ((eval j).comp ψ) (htr j)
  exact ⟨⟨fun j ↦ (u j : CStarMatrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ), Unitary.mem_iff.mpr
    ⟨funext fun j ↦ Unitary.coe_star_mul_self (u j),
     funext fun j ↦ Unitary.coe_mul_star_self (u j)⟩⟩, fun x ↦ funext fun j ↦ hu j x⟩

/-- Multi-matrix Bratteli–Elliott classification (non-unital): $\varphi, \psi : A_{d_1} \to A_{d_2}$
are unitarily conjugate iff they induce the same homomorphism on $K_0$. -/
theorem exists_unitary_conj_multiMatrix_iff_orderedK0_map_eq
    (φ ψ : MultiMatrixCStar d₁ →⋆ₙₐ[ℂ] MultiMatrixCStar d₂) :
    (∃ u : unitary (MultiMatrixCStar d₂),
      ∀ x, ψ x = (u : MultiMatrixCStar d₂) * φ x * star (u : MultiMatrixCStar d₂)) ↔
      OrderedK0.map φ = OrderedK0.map ψ := by
  refine ⟨fun ⟨u, hu⟩ ↦ orderedK0_map_eq_of_unitary_conj u hu, fun hK0 ↦
    exists_unitary_conj_multiMatrix_of_trace_eq φ ψ fun j i hi ↦ ?_⟩
  let e := piSingleNonUnitalStarAlgHom d₁ i (stdBasis ⟨0, hi⟩ ⟨0, hi⟩)
  have he : IsStarProjection e :=
    (isStarProjection_stdBasis_diag (⟨0, hi⟩ : Fin (d₁ i))).map (piSingleNonUnitalStarAlgHom d₁ i)
  let π := ProjectionMonoid.piEvalStarRingHom
    (fun t ↦ CStarMatrix (Fin (d₂ t)) (Fin (d₂ t)) ℂ) j
  have h2 := congrArg (OrderedK0.map π) (DFunLike.congr_fun hK0 (k0OfLevelOne e he))
  simp only [OrderedK0.map_k0OfLevelOne] at h2
  exact trace_eq_of_orderedK0_levelOne_eq ((he.map φ).map π) ((he.map ψ).map π) h2

/-- Multi-matrix Bratteli–Elliott classification (unital): unital $\varphi, \psi :
A_{d_1} \to A_{d_2}$ are unitarily conjugate iff they induce the same homomorphism on $K_0$. -/
theorem exists_unitary_conj_multiMatrix_unital_iff_orderedK0_map_eq
    (φ ψ : MultiMatrixCStar d₁ →⋆ₐ[ℂ] MultiMatrixCStar d₂) :
    (∃ u : unitary (MultiMatrixCStar d₂),
      ∀ x, ψ x = (u : MultiMatrixCStar d₂) * φ x * star (u : MultiMatrixCStar d₂)) ↔
      OrderedK0.map φ = OrderedK0.map ψ :=
  exists_unitary_conj_multiMatrix_iff_orderedK0_map_eq
    φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom

/-- Every non-unital $*$-homomorphism $\varphi : A_{d_1} \to A_{d_2}$ is unitarily conjugate to a
canonical non-unital Bratteli homomorphism `bratteliMultiMatrixNonUnitalHom M hM`. -/
theorem exists_unitary_conj_bratteliMultiMatrixNonUnitalHom
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    (φ : MultiMatrixCStar d₁ →⋆ₙₐ[ℂ] MultiMatrixCStar d₂) :
    ∃ (M : Matrix (Fin r₂) (Fin r₁) ℕ) (hM : ∀ j : Fin r₂, ∑ i : Fin r₁, M j i * d₁ i ≤ d₂ j)
      (u : unitary (MultiMatrixCStar d₂)), ∀ x, φ x = (u : MultiMatrixCStar d₂) *
        bratteliMultiMatrixNonUnitalHom M hM x * star (u : MultiMatrixCStar d₂) := by
  let β := k0PiHom (orderedK0OrderHom φ)
  have hM := (rowSum_natMatrixOfOrderHom_le_iff d₁ d₂ β).mpr <| by
    change orderedK0MultiMatrixIsoPi d₂
      (orderedK0OrderHom φ ((orderedK0MultiMatrixIsoPi d₁).symm _)) ≤ _
    rw [← orderedK0MultiMatrixIsoPi_k0Unit d₁, OrderAddMonoidIso.symm_apply_apply,
      ← orderedK0MultiMatrixIsoPi_k0Unit d₂]
    exact (map_le_map_iff (orderedK0MultiMatrixIsoPi d₂)).mpr
      ((exists_nonUnitalStarAlgHom_iff_k0Unit_le (orderedK0OrderHom φ)).mp ⟨φ, rfl⟩)
  have hOrd := orderedK0OrderHom_eq_of_pi_eq
    (bratteliMultiMatrixNonUnitalHom (natMatrixOfOrderHom β) hM) (orderedK0OrderHom φ) fun g ↦ by
      rw [orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixNonUnitalHom, mulVec_natMatrixOfOrderHom]
  obtain ⟨u, hu⟩ := (exists_unitary_conj_multiMatrix_iff_orderedK0_map_eq _ φ).mpr <| by
    ext g; exact (Order.WithCone.toCone _).injective
      (DFunLike.congr_fun hOrd (Order.WithCone.toCone _ g))
  exact ⟨natMatrixOfOrderHom β, hM, u, hu⟩

/-- Every unital $*$-homomorphism $\varphi : A_{d_1} \to A_{d_2}$ is unitarily conjugate to a
canonical unital Bratteli block-diagonal homomorphism `bratteliMultiMatrixHom M hM`. -/
theorem exists_unitary_conj_bratteliMultiMatrixHom
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    (φ : MultiMatrixCStar d₁ →⋆ₐ[ℂ] MultiMatrixCStar d₂) :
    ∃ (M : Matrix (Fin r₂) (Fin r₁) ℕ) (hM : ∀ j : Fin r₂, ∑ i : Fin r₁, M j i * d₁ i = d₂ j)
      (u : unitary (MultiMatrixCStar d₂)), ∀ x, φ x = (u : MultiMatrixCStar d₂) *
        bratteliMultiMatrixHom M hM x * star (u : MultiMatrixCStar d₂) := by
  let β := k0PiHom (orderedK0OrderHom φ)
  have hM := (rowSum_natMatrixOfOrderHom_eq_iff d₁ d₂ β).mpr <| by
    change orderedK0MultiMatrixIsoPi d₂
      (orderedK0OrderHom φ ((orderedK0MultiMatrixIsoPi d₁).symm _)) = _
    rw [← orderedK0MultiMatrixIsoPi_k0Unit d₁, OrderAddMonoidIso.symm_apply_apply,
      orderedK0OrderHom_toCone, OrderedK0.map_k0Unit, orderedK0MultiMatrixIsoPi_k0Unit d₂]
  have hOrd := orderedK0OrderHom_eq_of_pi_eq
    (bratteliMultiMatrixHom (natMatrixOfOrderHom β) hM) (orderedK0OrderHom φ) fun g ↦ by
      rw [orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom, mulVec_natMatrixOfOrderHom]
  obtain ⟨u, hu⟩ := (exists_unitary_conj_multiMatrix_unital_iff_orderedK0_map_eq _ φ).mpr <| by
    ext g; exact (Order.WithCone.toCone _).injective
      (DFunLike.congr_fun hOrd (Order.WithCone.toCone _ g))
  exact ⟨natMatrixOfOrderHom β, hM, u, hu⟩

end MultiMatrixUniqueness
end UnitaryConjugacy

/-! ### Concrete Nontrivial Witnesses on $\mathrm{M}_2(\mathbb{C}) \to \mathrm{M}_4(\mathbb{C})$ -/

section ConcreteWitnesses

/-- Block-diagonal multiplicity-$2$ embedding $x \mapsto \mathrm{diag}(x, x)$ from
$\mathrm{M}_2(\mathbb{C})$ into $\mathrm{M}_4(\mathbb{C})$. -/
def diagTwoToFourHom :
    CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 4) (Fin 4) ℂ where
  toFun x := ofMatrix <| Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then x ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
      ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ else 0
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.one_apply]
  map_mul' _ _ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; by_cases h : i.val / 2 = j.val / 2 <;> simp [h]
  commutes' _ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one, CStarMatrix.one_apply]
  map_star' _ := by
    ext i j; by_cases h : i.val / 2 = j.val / 2 <;> simp [CStarMatrix.star_apply, h, Ne.symm]

@[simp] lemma diagTwoToFourHom_apply (x : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    diagTwoToFourHom x i j = if i.val / 2 = j.val / 2 then
      x ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := rfl

/-- Involutive permutation unitary in $\mathcal{U}(\mathrm{M}_4(\mathbb{C}))$ swapping $1, 2$. -/
def swapFourUnitary : unitary (CStarMatrix (Fin 4) (Fin 4) ℂ) :=
  let σ : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  let U : CStarMatrix (Fin 4) (Fin 4) ℂ :=
    ofMatrix <| Matrix.of fun i j ↦ if σ i = j then (1 : ℂ) else 0
  ⟨U, Unitary.mem_iff.mpr <| by constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, σ, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_four])⟩

/-- Interleaved embedding $x \mapsto x \otimes I_2$, conjugate to `diagTwoToFourHom` via
`swapFourUnitary`. -/
def interleavedTwoToFourHom :
    CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 4) (Fin 4) ℂ :=
  (Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin 4) (Fin 4) ℂ) swapFourUnitary).toStarAlgHom.comp
    diagTwoToFourHom

/-- `interleavedTwoToFourHom` is the `swapFourUnitary`-conjugate of `diagTwoToFourHom`. -/
theorem interleavedTwoToFourHom_eq_swapFourUnitary_conj (x : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    interleavedTwoToFourHom x = (swapFourUnitary : CStarMatrix (Fin 4) (Fin 4) ℂ) *
      diagTwoToFourHom x * star (swapFourUnitary : CStarMatrix (Fin 4) (Fin 4) ℂ) := rfl

/-- Nontriviality witness: `diagTwoToFourHom` and `interleavedTwoToFourHom` are distinct unital
$*$-homomorphisms $\mathrm{M}_2(\mathbb{C}) \to \mathrm{M}_4(\mathbb{C})$ with equal $K_0$-map. -/
theorem diagTwoToFourHom_ne_interleavedTwoToFourHom :
    diagTwoToFourHom ≠ interleavedTwoToFourHom ∧
      OrderedK0.map diagTwoToFourHom = OrderedK0.map interleavedTwoToFourHom := by
  refine ⟨fun h ↦ ?_, orderedK0_map_eq_of_unitary_conj swapFourUnitary
    interleavedTwoToFourHom_eq_swapFourUnitary_conj⟩
  have h01 := congrFun (congrFun (DFunLike.congr_fun h (stdBasis 0 1)) 0) 1
  rw [show diagTwoToFourHom (stdBasis 0 1) 0 1 = 1 by simp,
    show interleavedTwoToFourHom (stdBasis 0 1) 0 1 = 0 by
      rw [interleavedTwoToFourHom_eq_swapFourUnitary_conj]
      simp [swapFourUnitary, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        Fin.sum_univ_four]] at h01
  exact one_ne_zero h01

/-- Upper-left corner embedding $x \mapsto \mathrm{diag}(x, 0)$ into $\mathrm{M}_4(\mathbb{C})$. -/
def cornerTwoToFourHom :
    CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin 4) (Fin 4) ℂ :=
  cornerEmbedHom (by decide : 2 ≤ 4)

/-- Negative witness: `cornerTwoToFourHom` and `diagTwoToFourHom` are not unitarily conjugate, as
their $K_0$-traces on $E_{00}$ are $1 \ne 2$. -/
theorem not_exists_unitary_conj_corner_diagTwoToFour :
    ¬ ∃ u : unitary (CStarMatrix (Fin 4) (Fin 4) ℂ), ∀ x : CStarMatrix (Fin 2) (Fin 2) ℂ,
      diagTwoToFourHom x = (u : CStarMatrix (Fin 4) (Fin 4) ℂ) * cornerTwoToFourHom x *
        star (u : CStarMatrix (Fin 4) (Fin 4) ℂ) := by
  rintro ⟨u, hu⟩
  have he := isStarProjection_stdBasis_diag (0 : Fin 2)
  have h1 := DFunLike.congr_fun
    (orderedK0_map_eq_of_unitary_conj (φ := cornerTwoToFourHom) (ψ := diagTwoToFourHom) u hu)
    (k0OfLevelOne (stdBasis 0 0) he)
  simp only [OrderedK0.map_k0OfLevelOne] at h1
  have htr := (trace_eq_of_orderedK0_levelOne_eq (he.map _) (he.map _) h1).symm
  rw [show (ofMatrix.symm (diagTwoToFourHom (stdBasis 0 0))).trace = (2 : ℂ) by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, ofMatrix_symm_apply,
        diagTwoToFourHom_apply, stdBasis_apply]; norm_num,
    show (ofMatrix.symm (cornerTwoToFourHom (stdBasis 0 0))).trace = (1 : ℂ) by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, ofMatrix_symm_apply,
        cornerTwoToFourHom, cornerEmbedHom_apply, stdBasis_apply]; norm_num] at htr
  norm_num at htr

end ConcreteWitnesses
end CStarMatrix
