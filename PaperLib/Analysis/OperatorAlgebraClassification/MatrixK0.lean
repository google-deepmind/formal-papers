module

public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0
public import PaperLib.Analysis.OperatorSpace.Choi
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# Ordered $K_0$ of Matrix and Multi-Matrix $C^*$-Algebras

Computes the stabilized projection monoid and unitally ordered $K_0$-group of $\mathbb{C}$,
complex matrix $C^*$-algebras $\mathrm{M}_k(\mathbb{C})$ (`CStarMatrix (Fin k) (Fin k) ℂ`), and
finite-dimensional multi-matrix $C^*$-algebras $A_c = \prod_{j=1}^m \mathrm{M}_{c_j}(\mathbb{C})$
(`CStarMatrix.MultiMatrixCStar c`), classifies complex matrix algebras via unit-preserving ordered
$K_0$-isomorphisms, and identifies the $K_0$-functorial action of Bratteli block-diagonal
$*$-homomorphisms with integer matrix multiplication.

## Main declarations

- `StarProjection.exists_isometry_decomp_of_isStarProjection_complex`,
  `StarProjection.exists_nat_trace_and_ofProj_eq_nsmul_complex`,
  `StarProjection.projectionMonoidComplexEquivNat`, `StarProjection.isStablyFinite_complex`,
  `StarProjection.orderedK0EquivIntOfEquivNat`, `StarProjection.orderedK0ComplexIsoInt`: spectral
  rank decomposition on $\mathbb{C}$ and $(K_0(\mathbb{C}), K_0(\mathbb{C})_+, u_{\mathbb{C}})
  \simeq_{+o} (\mathbb{Z}, \mathbb{N}, 1)$.
- `StarProjection.ProjectionMonoid.piEvalStarRingHom`,
  `StarProjection.ProjectionMonoid.piSingleStarRingHom`, `StarProjection.OrderedK0.piAddEquiv`:
  finite product decomposition $K_0(\prod_i A_i) \simeq_+ \prod_i K_0(A_i)$.
- `CStarMatrix.flattenRect`, `CStarMatrix.flattenMatrixProjection`,
  `CStarMatrix.projectionMonoidEquivNat`, `CStarMatrix.isStablyFinite`,
  `CStarMatrix.orderedK0AddEquivInt`, `CStarMatrix.orderedK0IsoInt`,
  `CStarMatrix.image_orderedK0IsoInt_k0Scale`,
  `CStarMatrix.nonempty_starAlgEquiv_iff_orderedK0_iso`,
  `CStarMatrix.nonempty_starAlgEquiv_iff_eq`, `CStarMatrix.nonempty_starAlgEquiv_tfae`: block
  flattening, $(K_0(\mathrm{M}_k(\mathbb{C})), K_0(\mathrm{M}_k(\mathbb{C}))_+, [I_k]_0)
  \simeq_{+o} (\mathbb{Z}, \mathbb{N}, k)$, scale image $\{0, \dots, k\}$, and three-way
  classification of $\mathrm{M}_k(\mathbb{C})$.
- `CStarMatrix.MultiMatrixCStar`, `CStarMatrix.isStablyFinite_multiMatrixCStar`,
  `CStarMatrix.orderedK0MultiMatrixIsoPi`, `CStarMatrix.orderedK0MultiMatrixIsoPi_k0Unit`,
  `CStarMatrix.bratteliBlockIndexEquiv`, `CStarMatrix.bratteliRowHom`,
  `CStarMatrix.bratteliMultiMatrixHom`,
  `CStarMatrix.orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom`,
  `CStarMatrix.bratteliMatrix_k0Unit`: simplicial $K_0$ of multi-matrix $C^*$-algebras and
  Bratteli block-diagonal functoriality.
-/

@[expose] public section

open scoped Matrix

/-! ### Exact Calculation on $\mathbb{C}$ and Finite Product Decomposition -/

namespace StarProjection
/-- Spectral isometry decomposition of $M \in \mathcal{P}(\mathrm{M}_m(\mathbb{C}))$:
there exist $r \le |m|$ and an isometry $W \in \mathrm{M}_{m \times r}(\mathbb{C})$ with
$W^* W = I_r$, $W W^* = M$, and $\mathrm{Tr}(M) = r$. -/
theorem exists_isometry_decomp_of_isStarProjection_complex {m : Type*} [Fintype m]
    (M : Matrix m m ℂ) (hM : IsStarProjection M) :
    ∃ (r : ℕ) (W : Matrix m (Fin r) ℂ),
      r ≤ Fintype.card m ∧ Wᴴ * W = 1 ∧ W * Wᴴ = M ∧ M.trace = (r : ℂ) := by
  classical
  have hH : M.IsHermitian := hM.isSelfAdjoint
  let U : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ)
  let S : Finset m := Finset.univ.filter (fun i ↦ hH.eigenvalues i = 1)
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have heig (i : m) : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    have hv_ne : (hH.eigenvectorBasis i).ofLp ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).not.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i)
    have hmul := hH.mulVec_eigenvectorBasis i
    have hmul2 : M *ᵥ (M *ᵥ (hH.eigenvectorBasis i).ofLp) =
        (hH.eigenvalues i * hH.eigenvalues i) • (hH.eigenvectorBasis i).ofLp := by
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul]
    rw [Matrix.mulVec_mulVec, hM.isIdempotentElem.eq, hmul] at hmul2
    have hreal := (smul_eq_zero.mp (show ((hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) •
      (hH.eigenvectorBasis i).ofLp) = 0 by rw [sub_smul, ← hmul2, sub_self])).resolve_right hv_ne
    exact (mul_eq_zero.mp (by linear_combination hreal :
      hH.eigenvalues i * (hH.eigenvalues i - 1) = 0)).imp id sub_eq_zero.mp
  have hdiag : M = U * Matrix.diagonal (fun i : m ↦ if i ∈ S then (1 : ℂ) else 0) * Uᴴ := by
    refine (by simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem : M = _).trans ?_
    congr 2; ext i j; by_cases hij : i = j <;> [subst hij; simp [Matrix.diagonal_apply_ne _ hij]]
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases heig i with h0 | h1 <;> simp [*]
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let W : Matrix m (Fin S.card) ℂ := Matrix.of fun i k ↦ U i (eS k).val
  have hW_left : Wᴴ * W = 1 := Matrix.ext fun k l ↦ by
    simpa [W, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
      congrFun (congrFun hU_left (eS k).val) (eS l).val
  have hW_right : W * Wᴴ = M := by
    rw [hdiag]; ext i j
    have h1 :
        (U * Matrix.diagonal (fun t : m ↦ if t ∈ S then (1 : ℂ) else 0) * Uᴴ) i j =
          ∑ x : m, if x ∈ S then U i x * star (U j x) else 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; by_cases hx : x ∈ S <;> simp [hx]
    rw [h1, Matrix.mul_apply, ← Finset.sum_filter,
      show Finset.univ.filter (· ∈ S) = S by ext; simp, ← Finset.sum_attach S]
    exact Fintype.sum_equiv eS (fun k ↦ W i k * Wᴴ k j) (fun x ↦ U i x.val * star (U j x.val))
      fun k ↦ by simp [W]
  exact ⟨S.card, W, S.card_le_univ, hW_left, hW_right, by
    rw [← hW_right, Matrix.trace_mul_comm, hW_left, Matrix.trace_one, Fintype.card_fin]⟩

/-- Spectral rank decomposition of $p \in \mathcal{P}(\mathrm{M}_n(\mathbb{C}))$:
$\mathrm{Tr}(p) = r$ and $[n, p] = r \cdot u_{\mathcal{V}}(\mathbb{C})$ for some $r \le n$. -/
theorem exists_nat_trace_and_ofProj_eq_nsmul_complex {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ) (hp : IsStarProjection p) :
    ∃ r : ℕ, r ≤ n ∧ p.trace = (r : ℂ) ∧
      ProjectionMonoid.ofProj p hp = r • ProjectionMonoid.unitClass ℂ := by
  obtain ⟨r, W, hr_le, hW_left, hW_right, htr⟩ :=
    exists_isometry_decomp_of_isStarProjection_complex p hp
  have heqv : ProjectionMonoid.ofProj p hp =
      ProjectionMonoid.ofProj (1 : Matrix (Fin r) (Fin r) ℂ) (.one _) :=
    (ProjectionMonoid.ofProj_eq_ofProj_iff.mpr ⟨W, hW_left, hW_right⟩).symm
  exact ⟨r, by simpa using hr_le, htr, heqv.trans (ProjectionMonoid.ofProj_one r)⟩

/-- Canonical additive monoid isomorphism $\mathcal{V}(\mathbb{C}) \simeq_+ \mathbb{N}$. -/
noncomputable def projectionMonoidComplexEquivNat : ProjectionMonoid ℂ ≃+ ℕ :=
  let nsmulHom : ℕ →+ ProjectionMonoid ℂ :=
    { toFun := (· • ProjectionMonoid.unitClass ℂ), map_zero' := zero_nsmul _,
      map_add' := fun a b ↦ add_nsmul _ a b }
  (AddEquiv.ofBijective nsmulHom
    ⟨fun _ _ hab ↦ by simpa [nsmulHom] using congrArg (ProjectionMonoid.traceHom ℂ) hab,
     fun x ↦ ProjectionMonoid.ind (fun P ↦ by
      obtain ⟨r, _, _, hr⟩ :=
        exists_nat_trace_and_ofProj_eq_nsmul_complex P.proj P.isStarProjection
      exact ⟨r, hr.symm⟩) x⟩).symm

/-- Evaluation of the inverse equivalence `projectionMonoidComplexEquivNat.symm`. -/
@[simp] lemma projectionMonoidComplexEquivNat_symm_apply (r : ℕ) :
    projectionMonoidComplexEquivNat.symm r = r • ProjectionMonoid.unitClass ℂ := rfl

/-- The unit class of $\mathbb{C}$ has rank `1` under `projectionMonoidComplexEquivNat`. -/
@[simp] lemma projectionMonoidComplexEquivNat_unitClass :
    projectionMonoidComplexEquivNat (ProjectionMonoid.unitClass ℂ) = 1 :=
  projectionMonoidComplexEquivNat.symm.injective (by simp)

/-- $(\mathrm{rk}([n, p]) : \mathbb{C}) = \mathrm{Tr}(p)$ for every complex matrix projection. -/
@[simp] theorem natCast_projectionMonoidComplexEquivNat (x : ProjectionMonoid ℂ) :
    (projectionMonoidComplexEquivNat x : ℂ) = ProjectionMonoid.traceHom ℂ x := by
  obtain ⟨r, rfl⟩ := projectionMonoidComplexEquivNat.symm.surjective x; simp

/-- $\mathbb{C}$ is stably finite. -/
theorem isStablyFinite_complex : IsStablyFinite ℂ := fun n ↦
  ⟨.one _, fun q hq _ heq ↦ by
    obtain ⟨r, _, htr_sub, hcls⟩ :=
      exists_nat_trace_and_ofProj_eq_nsmul_complex (1 - q) hq.one_sub
    have htr0 : (1 - q).trace = ((0 : ℕ) : ℂ) := by
      have heq_tr : (1 : Matrix (Fin n) (Fin n) ℂ).trace = q.trace :=
        StablyEquiv.trace_eq (P := .mk 1 (.one _)) (Q := .mk q hq) heq
      rw [Matrix.trace_sub, heq_tr, sub_self, Nat.cast_zero]
    rw [Nat.cast_injective (R := ℂ) (htr_sub.symm.trans htr0), zero_nsmul,
      ProjectionMonoid.ofProj_eq_zero_iff] at hcls
    exact (sub_eq_zero.mp hcls).symm⟩

/-- Pointedness `Fact` instance for `positiveCone ℂ`. -/
instance instFactIsPointedPositiveConeComplex : Fact (positiveCone ℂ).IsPointed :=
  ⟨isPointed_positiveCone_of_isStablyFinite isStablyFinite_complex⟩

/-- Lift $\mathcal{V}(A) \simeq_+ \mathbb{N}$ to $K_0(A) \simeq_+ \mathbb{Z}$. -/
noncomputable def orderedK0EquivIntOfEquivNat {A : Type*} [NonUnitalSemiring A] [StarRing A]
    (e : ProjectionMonoid A ≃+ ℕ) : OrderedK0 A ≃+ ℤ where
  toFun := OrderedK0.lift ((Nat.castAddMonoidHom ℤ).comp e.toAddMonoidHom)
  invFun z := z • toOrderedK0 (e.symm 1)
  left_inv g := DFunLike.congr_fun
    (OrderedK0.hom_ext
      (f₁ := ({ toFun := (· • toOrderedK0 (e.symm 1)), map_zero' := zero_zsmul _,
                map_add' := fun a b ↦ add_zsmul _ a b } : ℤ →+ OrderedK0 A).comp
        (OrderedK0.lift ((Nat.castAddMonoidHom ℤ).comp e.toAddMonoidHom)))
      (f₂ := .id _) fun x ↦ by
      obtain ⟨r, rfl⟩ := e.symm.surjective x
      have hr : e.symm r = r • e.symm 1 := by rw [← map_nsmul, smul_eq_mul, mul_one]
      simp [natCast_zsmul, ← map_nsmul, ← hr]) g
  right_inv z := by
    let fwd := OrderedK0.lift ((Nat.castAddMonoidHom ℤ).comp e.toAddMonoidHom)
    change fwd (z • toOrderedK0 (e.symm 1)) = z
    have h1 : fwd (toOrderedK0 (e.symm 1)) = 1 := by simp [fwd]
    rw [map_zsmul, h1, zsmul_eq_mul, mul_one, Int.cast_id]
  map_add' := map_add _

/-- Evaluation of `orderedK0EquivIntOfEquivNat e` on `toOrderedK0 x`. -/
@[simp] lemma orderedK0EquivIntOfEquivNat_toOrderedK0 {A : Type*} [NonUnitalSemiring A]
    [StarRing A] (e : ProjectionMonoid A ≃+ ℕ) (x : ProjectionMonoid A) :
    orderedK0EquivIntOfEquivNat e (toOrderedK0 x) = (e x : ℤ) := OrderedK0.lift_toOrderedK0 _ x

/-- Evaluation of `(orderedK0EquivIntOfEquivNat e).symm` on `z : ℤ`. -/
@[simp] lemma orderedK0EquivIntOfEquivNat_symm_apply {A : Type*} [NonUnitalSemiring A]
    [StarRing A] (e : ProjectionMonoid A ≃+ ℕ) (z : ℤ) :
    (orderedK0EquivIntOfEquivNat e).symm z = z • toOrderedK0 (e.symm 1) := rfl

/-- Nonnegativity under `orderedK0EquivIntOfEquivNat e` characterizes membership in
`positiveCone A`. -/
lemma orderedK0EquivIntOfEquivNat_nonneg_iff {A : Type*} [NonUnitalSemiring A] [StarRing A]
    (e : ProjectionMonoid A ≃+ ℕ) (g : OrderedK0 A) :
    0 ≤ orderedK0EquivIntOfEquivNat e g ↔ g ∈ positiveCone A := by
  refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ by simp⟩
  lift orderedK0EquivIntOfEquivNat e g to ℕ using hz with r hr
  have hg : g = toOrderedK0 (e.symm r) := (orderedK0EquivIntOfEquivNat e).injective (by
    rw [← hr, orderedK0EquivIntOfEquivNat_toOrderedK0, AddEquiv.apply_symm_apply])
  rw [hg]; exact toOrderedK0_mem_positiveCone _

/-- Unitally ordered group isomorphism $(K_0(\mathbb{C}), K_0(\mathbb{C})_+) \simeq_{+o}
(\mathbb{Z}, \mathbb{N})$ sending $u_{\mathbb{C}} \mapsto 1$. -/
noncomputable def orderedK0ComplexIsoInt : Order.WithCone (positiveCone ℂ) ≃+o ℤ where
  toAddEquiv := (Order.WithCone.ofCone (positiveCone ℂ)).trans
    (orderedK0EquivIntOfEquivNat projectionMonoidComplexEquivNat)
  map_le_map_iff' {x y} := by
    change orderedK0EquivIntOfEquivNat projectionMonoidComplexEquivNat
        (Order.WithCone.ofCone (positiveCone ℂ) x) ≤
      orderedK0EquivIntOfEquivNat projectionMonoidComplexEquivNat
        (Order.WithCone.ofCone (positiveCone ℂ) y) ↔ x ≤ y
    rw [← sub_nonneg, ← map_sub, orderedK0EquivIntOfEquivNat_nonneg_iff,
      Order.WithCone.le_iff_sub_mem]

/-- Evaluation of `orderedK0ComplexIsoInt` on a positive cone element `toOrderedK0 x`. -/
@[simp] lemma orderedK0ComplexIsoInt_toCone_toOrderedK0 (x : ProjectionMonoid ℂ) :
    orderedK0ComplexIsoInt (Order.WithCone.toCone (positiveCone ℂ) (toOrderedK0 x)) =
      (projectionMonoidComplexEquivNat x : ℤ) := OrderedK0.lift_toOrderedK0 _ x

/-- `orderedK0ComplexIsoInt` maps the unit class `k0Unit ℂ` to `1`. -/
@[simp] lemma orderedK0ComplexIsoInt_k0Unit :
    orderedK0ComplexIsoInt (Order.WithCone.toCone (positiveCone ℂ) (k0Unit ℂ)) = 1 := by
  rw [k0Unit_def, orderedK0ComplexIsoInt_toCone_toOrderedK0,
    projectionMonoidComplexEquivNat_unitClass, Nat.cast_one]

section FiniteProduct
/-- $i$-th coordinate projection $(\prod_j A_j) \to A_i$ as a `NonUnitalStarRingHom`. -/
def ProjectionMonoid.piEvalStarRingHom {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, StarRing (A i)] (i : ι) :
    (∀ j, A j) →⋆ₙ+* A i :=
  ⟨⟨⟨fun x ↦ x i, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Pointwise evaluation of `ProjectionMonoid.piEvalStarRingHom`. -/
@[simp] lemma ProjectionMonoid.piEvalStarRingHom_apply {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, StarRing (A i)] (i : ι) (x : ∀ j, A j) :
    ProjectionMonoid.piEvalStarRingHom A i x = x i := rfl

/-- $i$-th coordinate single-summand inclusion $A_i \to \prod_j A_j$. -/
noncomputable def ProjectionMonoid.piSingleStarRingHom {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, StarRing (A i)] (i : ι) :
    A i →⋆ₙ+* ∀ j, A j where
  toFun a := by classical exact Pi.single i a
  map_mul' a b := funext fun j ↦ by
    classical
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_zero' := by classical exact Pi.single_zero i
  map_add' a b := by classical exact Pi.single_add i a b
  map_star' a := funext fun j ↦ by
    classical
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

/-- Evaluating `ProjectionMonoid.piSingleStarRingHom A i a` at coordinate `i` recovers `a`. -/
lemma ProjectionMonoid.piSingleStarRingHom_apply_same {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, StarRing (A i)] (i : ι) (a : A i) :
    ProjectionMonoid.piSingleStarRingHom A i a i = a := by
  classical exact Pi.single_eq_same i a

/-- Evaluating `ProjectionMonoid.piSingleStarRingHom A i a` at `j ≠ i` yields `0`. -/
lemma ProjectionMonoid.piSingleStarRingHom_apply_of_ne {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, StarRing (A i)] {i j : ι} (h : j ≠ i)
    (a : A i) : ProjectionMonoid.piSingleStarRingHom A i a j = 0 := by
  classical exact Pi.single_eq_of_ne h a
variable {ι : Type*} [Fintype ι]
private noncomputable def piProjMonoidAddEquiv (A : ι → Type*) [∀ i, NonUnitalSemiring (A i)]
    [∀ i, StarRing (A i)] :
    ProjectionMonoid (∀ i, A i) ≃+ (∀ i, ProjectionMonoid (A i)) where
  toFun z i := ProjectionMonoid.map (ProjectionMonoid.piEvalStarRingHom A i) z
  invFun f := ∑ i : ι, ProjectionMonoid.map (ProjectionMonoid.piSingleStarRingHom A i) (f i)
  left_inv z := ProjectionMonoid.ind (fun P ↦ by
    let q : ι → Matrix (Fin P.size) (Fin P.size) (∀ j, A j) := fun i ↦
      (P.proj.map (ProjectionMonoid.piEvalStarRingHom A i)).map
        (ProjectionMonoid.piSingleStarRingHom A i)
    have hq_apply : ∀ (i : ι) (r c : Fin P.size) (k : ι),
        q i r c k = ProjectionMonoid.piSingleStarRingHom A i (P.proj r c i) k :=
      fun _ _ _ _ ↦ rfl
    have hq : ∀ i, IsStarProjection (q i) := fun i ↦
      MatrixProjection.isStarProjection_map_matrix _
        (MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)
    have hmul : ∀ {i j : ι}, i ≠ j → q i * q j = 0 := fun {i j} hij ↦ Matrix.ext fun r c ↦
      funext fun k ↦ by
        rw [Matrix.mul_apply, Matrix.zero_apply, Pi.zero_apply, Finset.sum_apply]
        refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [Pi.mul_apply, hq_apply, hq_apply]
        by_cases hki : k = i
        · subst hki
          rw [ProjectionMonoid.piSingleStarRingHom_apply_of_ne A hij, mul_zero]
        · rw [ProjectionMonoid.piSingleStarRingHom_apply_of_ne A hki, zero_mul]
    classical
    have hfinset : ∀ s : Finset ι, ∃ hs : IsStarProjection (∑ i ∈ s, q i),
        ∑ i ∈ s, ProjectionMonoid.ofProj (q i) (hq i) =
          ProjectionMonoid.ofProj (∑ i ∈ s, q i) hs := fun s ↦
      Finset.induction_on s ⟨.zero _, by simp⟩ fun a t hat ⟨ht_proj, ht_eq⟩ ↦ by
        have horth : q a * ∑ i ∈ t, q i = 0 := by
          rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun i hi ↦ hmul (fun h ↦ hat (h ▸ hi))
        have hsum_ins : ∑ i ∈ insert a t, q i = q a + ∑ i ∈ t, q i := Finset.sum_insert hat
        refine ⟨hsum_ins ▸ (hq a).add ht_proj horth, ?_⟩
        rw [Finset.sum_insert hat, ht_eq,
          ← ProjectionMonoid.ofProj_add_of_mul_eq_zero (hq a) ht_proj horth]
        exact ProjectionMonoid.ofProj_eq_ofProj_iff.mpr
          ((MatrixProjection.mk_eq_mk_iff.mpr hsum_ins.symm) ▸ StablyEquiv.refl _)
    obtain ⟨hU, hsumU⟩ := hfinset Finset.univ
    have htot : ∑ i : ι, q i = P.proj := Matrix.ext fun r c ↦ funext fun k ↦ by
      rw [Matrix.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [hq_apply, ProjectionMonoid.piSingleStarRingHom_apply_same]
      · intro b _ hbk
        rw [hq_apply, ProjectionMonoid.piSingleStarRingHom_apply_of_ne A hbk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    exact hsumU.trans (by
      rw [ProjectionMonoid.ofProj_def]
      exact congrArg ProjectionMonoid.mk
        ((MatrixProjection.mk_eq_mk_iff.mpr htot).trans (MatrixProjection.mk_proj P)))) z
  right_inv f := funext fun j ↦ by
    dsimp only; rw [map_sum, Finset.sum_eq_single j]
    · rw [← AddMonoidHom.comp_apply, ← ProjectionMonoid.map_comp,
        show (ProjectionMonoid.piEvalStarRingHom A j).comp
          (ProjectionMonoid.piSingleStarRingHom A j) = .id (A j) by
          ext x; exact ProjectionMonoid.piSingleStarRingHom_apply_same A j x,
        ProjectionMonoid.map_id, AddMonoidHom.id_apply]
    · intro i _ hij
      rw [← AddMonoidHom.comp_apply, ← ProjectionMonoid.map_comp,
        show (ProjectionMonoid.piEvalStarRingHom A j).comp
          (ProjectionMonoid.piSingleStarRingHom A i) = 0 by
          ext a; exact ProjectionMonoid.piSingleStarRingHom_apply_of_ne A hij.symm a]
      exact ProjectionMonoid.ind (fun _ ↦
        ProjectionMonoid.mk_eq_zero_iff.mpr (Matrix.ext fun _ _ ↦ rfl)) (f i)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' x y := funext fun _ ↦ map_add _ x y

/-- Finite product decomposition $K_0(\prod_i A_i) \simeq_+ \prod_i K_0(A_i)$. -/
noncomputable def OrderedK0.piAddEquiv (A : ι → Type*) [∀ i, NonUnitalSemiring (A i)]
    [∀ i, StarRing (A i)] :
    OrderedK0 (∀ i, A i) ≃+ (∀ i, OrderedK0 (A i)) where
  toFun g i := OrderedK0.map (ProjectionMonoid.piEvalStarRingHom A i) g
  invFun f := ∑ i : ι, OrderedK0.map (ProjectionMonoid.piSingleStarRingHom A i) (f i)
  left_inv g := DFunLike.congr_fun
    (OrderedK0.hom_ext
      (f₁ := ({ toFun := fun f : ∀ i, OrderedK0 (A i) ↦
                  ∑ i : ι, OrderedK0.map (ProjectionMonoid.piSingleStarRingHom A i) (f i),
                map_zero' := by simp,
                map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] } :
              (∀ i, OrderedK0 (A i)) →+ OrderedK0 (∀ i, A i)).comp
        (AddMonoidHom.pi fun i ↦ OrderedK0.map (ProjectionMonoid.piEvalStarRingHom A i)))
      (f₂ := .id _) fun z ↦ by
      have hz := (piProjMonoidAddEquiv A).left_inv z
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddMonoidHom.pi_apply, AddMonoidHom.id_apply, OrderedK0.map_toOrderedK0, ← map_sum]
      exact congrArg toOrderedK0 hz) g
  right_inv f := funext fun j ↦ by
    dsimp only; rw [map_sum, Finset.sum_eq_single j]
    · obtain ⟨a, b, hab⟩ := exists_toOrderedK0_sub (f j)
      rw [hab, map_sub, map_sub, OrderedK0.map_toOrderedK0, OrderedK0.map_toOrderedK0,
        OrderedK0.map_toOrderedK0, OrderedK0.map_toOrderedK0]
      simp [← AddMonoidHom.comp_apply, ← ProjectionMonoid.map_comp,
        show (ProjectionMonoid.piEvalStarRingHom A j).comp
          (ProjectionMonoid.piSingleStarRingHom A j) = .id (A j) by
          ext x; exact ProjectionMonoid.piSingleStarRingHom_apply_same A j x]
    · intro i _ hij
      obtain ⟨a, b, hab⟩ := exists_toOrderedK0_sub (f i)
      rw [hab, map_sub, map_sub, OrderedK0.map_toOrderedK0, OrderedK0.map_toOrderedK0,
        OrderedK0.map_toOrderedK0, OrderedK0.map_toOrderedK0]
      have hmap0 : ∀ x : ProjectionMonoid (A i),
          ProjectionMonoid.map (ProjectionMonoid.piEvalStarRingHom A j)
            (ProjectionMonoid.map (ProjectionMonoid.piSingleStarRingHom A i) x) = 0 := fun x ↦ by
        rw [← AddMonoidHom.comp_apply, ← ProjectionMonoid.map_comp,
          show (ProjectionMonoid.piEvalStarRingHom A j).comp
          (ProjectionMonoid.piSingleStarRingHom A i) = 0 by
            ext y; exact ProjectionMonoid.piSingleStarRingHom_apply_of_ne A hij.symm y]
        exact ProjectionMonoid.ind (fun _ ↦
          ProjectionMonoid.mk_eq_zero_iff.mpr (Matrix.ext fun _ _ ↦ rfl)) x
      rw [hmap0 a, hmap0 b, sub_self]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' g₁ g₂ := funext fun _ ↦ map_add _ g₁ g₂

/-- Coordinatewise evaluation of `StarProjection.OrderedK0.piAddEquiv`. -/
@[simp, grind =] lemma OrderedK0.piAddEquiv_apply (A : ι → Type*) [∀ i, NonUnitalSemiring (A i)]
    [∀ i, StarRing (A i)] (g : OrderedK0 (∀ i, A i)) (i : ι) :
    OrderedK0.piAddEquiv A g i = OrderedK0.map (ProjectionMonoid.piEvalStarRingHom A i) g := rfl

/-- Evaluation of `(StarProjection.OrderedK0.piAddEquiv A).symm`. -/
@[simp, grind =] lemma OrderedK0.piAddEquiv_symm_apply (A : ι → Type*)
    [∀ i, NonUnitalSemiring (A i)] [∀ i, StarRing (A i)] (f : ∀ i, OrderedK0 (A i)) :
    (OrderedK0.piAddEquiv A).symm f =
      ∑ i : ι, OrderedK0.map (ProjectionMonoid.piSingleStarRingHom A i) (f i) := rfl

/-- Positive cone membership in a finite product is equivalent to coordinatewise positive cone
membership under `OrderedK0.piAddEquiv`. -/
lemma OrderedK0.piAddEquiv_mem_positiveCone_iff (A : ι → Type*) [∀ i, NonUnitalSemiring (A i)]
    [∀ i, StarRing (A i)] {g : OrderedK0 (∀ i, A i)} :
    (∀ i : ι, OrderedK0.piAddEquiv A g i ∈ positiveCone (A i)) ↔ g ∈ positiveCone (∀ i, A i) := by
  refine ⟨fun h ↦ ?_, fun hg i ↦ OrderedK0.map_mem_positiveCone _ hg⟩
  choose f hf using (h : ∀ i, ∃ x, toOrderedK0 x = OrderedK0.piAddEquiv A g i)
  refine ⟨(piProjMonoidAddEquiv A).symm f,
    (OrderedK0.piAddEquiv A).injective (funext fun i ↦ ?_)⟩
  rw [OrderedK0.piAddEquiv_apply, OrderedK0.map_toOrderedK0, ← hf i]
  exact congrArg toOrderedK0 (congrFun ((piProjMonoidAddEquiv A).apply_symm_apply f) i)
end FiniteProduct
end StarProjection

/-! ### Block Flattening on $\mathrm{M}_k(\mathbb{C})$, Classification, and Bratteli $K_0$ -/

namespace CStarMatrix
open StarProjection
section BlockFlattening
/-- Flatten an $m \times n$ block matrix over $\mathrm{M}_k(A)$ to $(m k) \times (n k)$ over $A$. -/
def flattenRect {m n k : ℕ} {A : Type*}
    (X : Matrix (Fin m) (Fin n) (CStarMatrix (Fin k) (Fin k) A)) :
    Matrix (Fin (m * k)) (Fin (n * k)) A :=
  Matrix.of fun a b ↦
    X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2

/-- Entrywise evaluation of `CStarMatrix.flattenRect`. -/
@[simp] lemma flattenRect_apply {m n k : ℕ} {A : Type*}
    (X : Matrix (Fin m) (Fin n) (CStarMatrix (Fin k) (Fin k) A))
    (a : Fin (m * k)) (b : Fin (n * k)) :
    flattenRect X a b =
      X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := rfl

private lemma flattenRect_conjTranspose {m n k : ℕ} {A : Type*} [Star A]
    (X : Matrix (Fin m) (Fin n) (CStarMatrix (Fin k) (Fin k) A)) :
    (flattenRect X)ᴴ = flattenRect Xᴴ := Matrix.ext fun a b ↦ by
  rw [Matrix.conjTranspose_apply, flattenRect_apply, flattenRect_apply,
    Matrix.conjTranspose_apply, CStarMatrix.star_apply]

private lemma flattenRect_mul {l m n k : ℕ} {A : Type*} [NonUnitalNonAssocSemiring A]
    (X : Matrix (Fin l) (Fin m) (CStarMatrix (Fin k) (Fin k) A))
    (Y : Matrix (Fin m) (Fin n) (CStarMatrix (Fin k) (Fin k) A)) :
    flattenRect (X * Y) = flattenRect X * flattenRect Y := Matrix.ext fun a b ↦ by
  let f : Fin m × Fin k → A := fun p ↦
    X (finProdFinEquiv.symm a).1 p.1 (finProdFinEquiv.symm a).2 p.2 *
      Y p.1 (finProdFinEquiv.symm b).1 p.2 (finProdFinEquiv.symm b).2
  have h1 : flattenRect (X * Y) a b = ∑ r : Fin m, ∑ s : Fin k, f (r, s) := by
    rw [flattenRect_apply, Matrix.mul_apply, CStarMatrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ CStarMatrix.mul_apply
  exact h1.trans ((Fintype.sum_prod_type f).symm.trans
    (Fintype.sum_equiv finProdFinEquiv f (fun c ↦ flattenRect X a c * flattenRect Y c b) fun p ↦ by
      dsimp only [f]; rw [flattenRect_apply, flattenRect_apply, Equiv.symm_apply_apply]))

/-- Block flattening preserves $*$-projections. -/
lemma isStarProjection_flattenRect {n k : ℕ} {A : Type*}
    [NonUnitalNonAssocSemiring A] [StarRing A]
    {p : Matrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) A)} (hp : IsStarProjection p) :
    IsStarProjection (flattenRect p) :=
  ⟨by rw [IsIdempotentElem, ← flattenRect_mul, hp.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, flattenRect_conjTranspose,
        ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]⟩

private lemma trace_flattenRect {n k : ℕ}
    (X : Matrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (flattenRect X).trace = ∑ i : Fin n, ∑ a : Fin k, X i i a a :=
  (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin n × Fin k ↦ X p.1 p.1 p.2 p.2)
    fun _ ↦ rfl).trans (Fintype.sum_prod_type _)

/-- Flatten a matrix projection over $\mathrm{M}_k(A)$ to one over $A$. -/
def flattenMatrixProjection (k : ℕ) {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A]
    (P : MatrixProjection (CStarMatrix (Fin k) (Fin k) A)) : MatrixProjection A :=
  MatrixProjection.mk (flattenRect P.proj) (isStarProjection_flattenRect P.isStarProjection)

/-- Underlying projection matrix of `CStarMatrix.flattenMatrixProjection`. -/
@[simp] lemma proj_flattenMatrixProjection (k : ℕ) {A : Type*} [NonUnitalNonAssocSemiring A]
    [StarRing A] (P : MatrixProjection (CStarMatrix (Fin k) (Fin k) A)) :
    (flattenMatrixProjection k P).proj = flattenRect P.proj := rfl

/-- Flattening respects and reflects stable Murray–von Neumann equivalence of matrix projections. -/
lemma stablyEquiv_flattenMatrixProjection_iff {k : ℕ} {A : Type*}
    [NonUnitalNonAssocSemiring A] [StarRing A]
    {P Q : MatrixProjection (CStarMatrix (Fin k) (Fin k) A)} :
    StablyEquiv (flattenMatrixProjection k P) (flattenMatrixProjection k Q) ↔ StablyEquiv P Q := by
  let unflat : ∀ {m n : ℕ}, Matrix (Fin (m * k)) (Fin (n * k)) A →
      Matrix (Fin m) (Fin n) (CStarMatrix (Fin k) (Fin k) A) := fun Y ↦
    Matrix.of fun i j ↦ CStarMatrix.ofMatrix fun a b ↦
      Y (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))
  have hunflat_flat : ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) (CStarMatrix (Fin k) (Fin k) A)),
      unflat (flattenRect X) = X := fun X ↦ by
    ext i j a b; change flattenRect X _ _ = _; rw [flattenRect_apply]
    simp only [Equiv.symm_apply_apply]
  have hflat_unflat : ∀ {m n : ℕ} (Y : Matrix (Fin (m * k)) (Fin (n * k)) A),
      flattenRect (unflat Y) = Y := fun Y ↦ by
    ext a b; rw [flattenRect_apply]; change Y _ _ = _
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  refine ⟨fun ⟨W, hWP, hWQ⟩ ↦ ?_, fun ⟨V, hVP, hVQ⟩ ↦ ⟨flattenRect V, ?_, ?_⟩⟩
  · change Matrix (Fin (Q.size * k)) (Fin (P.size * k)) A at W
    change Wᴴ * W = flattenRect P.proj at hWP; change W * Wᴴ = flattenRect Q.proj at hWQ
    have hct : (unflat W)ᴴ = unflat Wᴴ := by
      rw [← hunflat_flat (unflat W)ᴴ, ← flattenRect_conjTranspose, hflat_unflat]
    refine ⟨unflat W, ?_, ?_⟩
    · rw [hct, ← hunflat_flat (unflat Wᴴ * unflat W), flattenRect_mul, hflat_unflat, hflat_unflat,
        hWP, hunflat_flat]
    · rw [hct, ← hunflat_flat (unflat W * unflat Wᴴ), flattenRect_mul, hflat_unflat, hflat_unflat,
        hWQ, hunflat_flat]
  · change (flattenRect V)ᴴ * flattenRect V = flattenRect P.proj
    rw [flattenRect_conjTranspose, ← flattenRect_mul, hVP]
  · change flattenRect V * (flattenRect V)ᴴ = flattenRect Q.proj
    rw [flattenRect_conjTranspose, ← flattenRect_mul, hVQ]

/-- Exact additive monoid isomorphism $\mathcal{V}(\mathrm{M}_k(\mathbb{C})) \simeq_+ \mathbb{N}$
sending $[1, \mathrm{diag}(I_k)] \mapsto k$ for $k \ge 1$. -/
noncomputable def projectionMonoidEquivNat (k : ℕ) [NeZero k] :
    ProjectionMonoid (CStarMatrix (Fin k) (Fin k) ℂ) ≃+ ℕ :=
  let fwd : ProjectionMonoid (CStarMatrix (Fin k) (Fin k) ℂ) →+ ℕ :=
    { toFun := Quotient.lift
        (fun P ↦ projectionMonoidComplexEquivNat
          (ProjectionMonoid.mk (flattenMatrixProjection k P)))
        fun _ _ h ↦ congrArg projectionMonoidComplexEquivNat
          (ProjectionMonoid.mk_eq_mk_iff.mpr (stablyEquiv_flattenMatrixProjection_iff.mpr h))
      map_zero' := by
        change projectionMonoidComplexEquivNat
          (ProjectionMonoid.mk (flattenMatrixProjection k .zero)) = 0
        have hz : (flattenMatrixProjection k
            (MatrixProjection.zero : MatrixProjection (CStarMatrix (Fin k) (Fin k) ℂ))).proj = 0 :=
          Matrix.ext fun i _ ↦ (finCongr (Nat.zero_mul k) i).elim0
        rw [ProjectionMonoid.mk_eq_zero_iff.mpr hz, map_zero]
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun P Q ↦ by
        apply Nat.cast_injective (R := ℂ)
        change (projectionMonoidComplexEquivNat
            (ProjectionMonoid.mk (flattenMatrixProjection k (P.blockSum Q))) : ℂ) =
          (projectionMonoidComplexEquivNat (ProjectionMonoid.mk (flattenMatrixProjection k P)) +
            projectionMonoidComplexEquivNat (ProjectionMonoid.mk (flattenMatrixProjection k Q)) : ℕ)
        rw [Nat.cast_add, natCast_projectionMonoidComplexEquivNat,
          natCast_projectionMonoidComplexEquivNat, natCast_projectionMonoidComplexEquivNat]
        simp only [ProjectionMonoid.traceHom_mk, proj_flattenMatrixProjection]
        change (flattenRect (Matrix.finBlockDiag P.proj Q.proj)).trace =
          (flattenRect P.proj).trace + (flattenRect Q.proj).trace
        rw [trace_flattenRect, trace_flattenRect, trace_flattenRect, Fin.sum_univ_add]
        simp only [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd] }
  AddEquiv.ofBijective fwd
    ⟨fun x y hxy ↦ ProjectionMonoid.ind (fun P ↦ ProjectionMonoid.ind (fun Q hPQ ↦ by
      have hmk := projectionMonoidComplexEquivNat.injective hPQ
      exact ProjectionMonoid.mk_eq_mk_iff.mpr (stablyEquiv_flattenMatrixProjection_iff.mp
        (ProjectionMonoid.mk_eq_mk_iff.mp hmk))) y) x hxy,
     fun r ↦ by
      let e₀ := CStarMatrix.stdBasis (0 : Fin k) 0
      have he₀ : IsStarProjection e₀ :=
        ⟨by dsimp [e₀]; rw [IsIdempotentElem, CStarMatrix.stdBasis_mul]; simp,
         by rw [IsSelfAdjoint, CStarMatrix.star_stdBasis]⟩
      let gen : ProjectionMonoid (CStarMatrix (Fin k) (Fin k) ℂ) :=
        ProjectionMonoid.ofLevelOne e₀ he₀
      have hgen : fwd gen = 1 := by
        apply Nat.cast_injective (R := ℂ)
        change (projectionMonoidComplexEquivNat (ProjectionMonoid.mk _) : ℂ) = (1 : ℕ)
        rw [natCast_projectionMonoidComplexEquivNat, ProjectionMonoid.traceHom_mk, Nat.cast_one]
        change (flattenRect (Matrix.of fun _ _ : Fin 1 ↦ e₀)).trace = 1
        rw [trace_flattenRect, Fin.sum_univ_one, Finset.sum_eq_single 0]
        · simp [e₀]
        · intro b _ hb; simp [e₀, hb.symm]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      exact ⟨r • gen, by rw [map_nsmul, hgen, smul_eq_mul, mul_one]⟩⟩

/-- The complex cast of `projectionMonoidEquivNat k` recovers the trace of the flattened
projection. -/
@[simp] lemma natCast_projectionMonoidEquivNat_mk (k : ℕ) [NeZero k]
    (P : MatrixProjection (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (projectionMonoidEquivNat k (ProjectionMonoid.mk P) : ℂ) = (flattenRect P.proj).trace :=
  natCast_projectionMonoidComplexEquivNat (ProjectionMonoid.mk (flattenMatrixProjection k P))

/-- `projectionMonoidEquivNat k` maps the unit class of $\mathrm{M}_k(\mathbb{C})$ to `k`. -/
@[simp] lemma projectionMonoidEquivNat_unitClass (k : ℕ) [NeZero k] :
    projectionMonoidEquivNat k
        (ProjectionMonoid.unitClass (CStarMatrix (Fin k) (Fin k) ℂ)) = k := by
  apply Nat.cast_injective (R := ℂ)
  rw [ProjectionMonoid.unitClass_def, ProjectionMonoid.ofProj_def,
    natCast_projectionMonoidEquivNat_mk]
  change (flattenRect (1 : Matrix (Fin 1) (Fin 1) (CStarMatrix (Fin k) (Fin k) ℂ))).trace = k
  rw [trace_flattenRect, Fin.sum_univ_one]; simp

/-- $\mathrm{M}_k(\mathbb{C})$ is stably finite for every $k \in \mathbb{N}$. -/
theorem isStablyFinite (k : ℕ) : IsStablyFinite (CStarMatrix (Fin k) (Fin k) ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · intro n; refine ⟨.one _, fun q _ _ _ ↦ ?_⟩; ext _ _ a _; exact Fin.elim0 a
  · have hk0 : NeZero k := ⟨hk⟩
    intro n; refine ⟨.one _, fun q hq _ heq ↦ ?_⟩
    have hcls : ProjectionMonoid.ofProj
        (1 : Matrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ)) (.one _) =
        ProjectionMonoid.ofProj q hq :=
      ProjectionMonoid.ofProj_eq_of_murrayVonNeumannEquiv heq
    have hadd := ProjectionMonoid.ofProj_add_one_sub q hq
    rw [← ProjectionMonoid.ofProj_one, hcls] at hadd
    have hmap := congrArg (projectionMonoidEquivNat k) hadd; rw [map_add] at hmap
    have hzero : ProjectionMonoid.ofProj (1 - q) hq.one_sub = 0 :=
      (projectionMonoidEquivNat k).injective ((by omega : projectionMonoidEquivNat k _ = 0).trans
        (map_zero _).symm)
    exact (sub_eq_zero.mp (ProjectionMonoid.ofProj_eq_zero_iff.mp hzero)).symm

/-- Pointedness `Fact` instance for `positiveCone (CStarMatrix (Fin k) (Fin k) ℂ)`. -/
instance instFactIsPointedPositiveCone (k : ℕ) :
    Fact (positiveCone (CStarMatrix (Fin k) (Fin k) ℂ)).IsPointed :=
  ⟨isPointed_positiveCone_of_isStablyFinite (isStablyFinite k)⟩

/-- Additive group isomorphism $K_0(\mathrm{M}_k(\mathbb{C})) \simeq_+ \mathbb{Z}$ sending
$[I_k]_0 \mapsto k$ for $k \ge 1$. -/
noncomputable def orderedK0AddEquivInt (k : ℕ) [NeZero k] :
    OrderedK0 (CStarMatrix (Fin k) (Fin k) ℂ) ≃+ ℤ :=
  orderedK0EquivIntOfEquivNat (projectionMonoidEquivNat k)

/-- Evaluation of `orderedK0AddEquivInt k` on `toOrderedK0 x`. -/
@[simp] lemma orderedK0AddEquivInt_toOrderedK0 (k : ℕ) [NeZero k]
    (x : ProjectionMonoid (CStarMatrix (Fin k) (Fin k) ℂ)) :
    orderedK0AddEquivInt k (toOrderedK0 x) = (projectionMonoidEquivNat k x : ℤ) :=
  OrderedK0.lift_toOrderedK0 _ x

/-- `orderedK0AddEquivInt k` maps the $K_0$-unit class of $\mathrm{M}_k(\mathbb{C})$ to `k`. -/
@[simp] lemma orderedK0AddEquivInt_k0Unit (k : ℕ) [NeZero k] :
    orderedK0AddEquivInt k (k0Unit (CStarMatrix (Fin k) (Fin k) ℂ)) = (k : ℤ) := by
  rw [k0Unit_def, orderedK0AddEquivInt_toOrderedK0, projectionMonoidEquivNat_unitClass]

/-- Nonnegativity under `orderedK0AddEquivInt k` characterizes `positiveCone` membership. -/
lemma orderedK0AddEquivInt_nonneg_iff (k : ℕ) [NeZero k]
    (g : OrderedK0 (CStarMatrix (Fin k) (Fin k) ℂ)) :
    0 ≤ orderedK0AddEquivInt k g ↔ g ∈ positiveCone (CStarMatrix (Fin k) (Fin k) ℂ) :=
  orderedK0EquivIntOfEquivNat_nonneg_iff (projectionMonoidEquivNat k) g

/-- Ordered abelian group isomorphism
$(K_0(\mathrm{M}_k(\mathbb{C})), K_0(\mathrm{M}_k(\mathbb{C}))_+) \simeq_{+o}
(\mathbb{Z}, \mathbb{N})$ sending $[I_k]_0 \mapsto k$ for $k \ge 1$. -/
noncomputable def orderedK0IsoInt (k : ℕ) [NeZero k] :
    Order.WithCone (positiveCone (CStarMatrix (Fin k) (Fin k) ℂ)) ≃+o ℤ where
  toAddEquiv := (Order.WithCone.ofCone _).trans (orderedK0AddEquivInt k)
  map_le_map_iff' {x y} := by
    change orderedK0AddEquivInt k (Order.WithCone.ofCone _ x) ≤
        orderedK0AddEquivInt k (Order.WithCone.ofCone _ y) ↔ x ≤ y
    rw [← sub_nonneg, ← map_sub, orderedK0AddEquivInt_nonneg_iff, Order.WithCone.le_iff_sub_mem]

/-- Evaluation of `orderedK0IsoInt k` on `Order.WithCone.toCone _ g`. -/
@[simp] lemma orderedK0IsoInt_toCone (k : ℕ) [NeZero k]
    (g : OrderedK0 (CStarMatrix (Fin k) (Fin k) ℂ)) :
    orderedK0IsoInt k (Order.WithCone.toCone _ g) = orderedK0AddEquivInt k g := rfl

/-- `orderedK0IsoInt k` maps the $K_0$-unit class of $\mathrm{M}_k(\mathbb{C})$ to `k`. -/
lemma orderedK0IsoInt_k0Unit (k : ℕ) [NeZero k] :
    orderedK0IsoInt k (Order.WithCone.toCone _ (k0Unit (CStarMatrix (Fin k) (Fin k) ℂ))) =
      (k : ℤ) := orderedK0AddEquivInt_k0Unit k

/-- Under `orderedK0AddEquivInt k`, the scale $\Sigma(\mathrm{M}_k(\mathbb{C}))$ maps onto
$\{z \in \mathbb{Z} : 0 \le z \le k\}$. -/
theorem image_orderedK0IsoInt_k0Scale (k : ℕ) [NeZero k] :
    orderedK0AddEquivInt k '' k0Scale (CStarMatrix (Fin k) (Fin k) ℂ) =
      {z : ℤ | 0 ≤ z ∧ z ≤ k} := by
  ext z; simp only [Set.mem_image, mem_k0Scale_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hsum1 : p + (1 - p) = 1 := add_sub_cancel p 1
    have hsum : k0OfLevelOne p hp + k0OfLevelOne (1 - p) hp.one_sub =
        k0Unit (CStarMatrix (Fin k) (Fin k) ℂ) := by
      rw [← k0OfLevelOne_add_of_mul_eq_zero hp hp.one_sub hp.mul_one_sub_self,
        k0Unit_eq_k0OfLevelOne_one]
      exact k0OfLevelOne_eq_of_murrayVonNeumannEquiv
        (hsum1.symm ▸ murrayVonNeumannEquiv_refl (.one _))
    have hn₁ := (orderedK0AddEquivInt_nonneg_iff k _).mpr (k0OfLevelOne_mem_positiveCone p hp)
    have hn₂ :=
      (orderedK0AddEquivInt_nonneg_iff k _).mpr (k0OfLevelOne_mem_positiveCone _ hp.one_sub)
    have htot : orderedK0AddEquivInt k (k0OfLevelOne p hp) +
        orderedK0AddEquivInt k (k0OfLevelOne (1 - p) hp.one_sub) = k := by
      rw [← map_add, hsum, orderedK0AddEquivInt_k0Unit]
    exact ⟨hn₁, by omega⟩
  · rintro ⟨hz0, hzk⟩
    lift z to ℕ using hz0 with r hr; have hrk : r ≤ k := Int.ofNat_le.mp hzk
    let d : Fin k → ℂ := fun i ↦ if (i : ℕ) < r then 1 else 0
    let q : CStarMatrix (Fin k) (Fin k) ℂ := CStarMatrix.ofMatrix (Matrix.diagonal d)
    have hq : IsStarProjection q :=
      ⟨by
        change CStarMatrix.ofMatrix (Matrix.diagonal d * Matrix.diagonal d) = _
        refine congrArg CStarMatrix.ofMatrix ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, d]; split_ifs <;> simp
        · simp [Matrix.diagonal_apply_ne _ hij],
       CStarMatrix.ext fun i j ↦ by
        change star (Matrix.diagonal d j i) = Matrix.diagonal d i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, d]; split_ifs <;> simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]⟩
    refine ⟨k0OfLevelOne q hq, ⟨q, hq, rfl⟩, ?_⟩
    rw [k0OfLevelOne_def, k0OfProj_def, orderedK0AddEquivInt_toOrderedK0,
      ProjectionMonoid.ofProj_def]
    congr 1; apply Nat.cast_injective (R := ℂ); rw [natCast_projectionMonoidEquivNat_mk]
    change (flattenRect (Matrix.of fun _ _ : Fin 1 ↦ q)).trace = (r : ℂ)
    rw [trace_flattenRect, Fin.sum_univ_one]
    have hdiag : (∑ a : Fin k, (Matrix.of fun _ _ : Fin 1 ↦ q) 0 0 a a) = ∑ i : Fin k, d i :=
      Finset.sum_congr rfl fun i _ ↦ Matrix.diagonal_apply_eq d i
    rw [hdiag]; dsimp [d]; rw [Finset.sum_boole]; congr 1
    let S := Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r)
    let f : Fin r ↪ S :=
      ⟨fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hrk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          j.isLt⟩⟩,
       fun _ _ h ↦ Fin.ext (congrArg (fun s : S ↦ s.val.val) h)⟩
    exact (Fintype.card_coe S).symm.trans ((Fintype.card_of_bijective
      ⟨f.injective, fun ⟨⟨m, _⟩, hm⟩ ↦ ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, rfl⟩⟩).symm.trans
      (Fintype.card_fin r))

private lemma int_orderAddMonoidIso_eq_refl (α : ℤ ≃+o ℤ) : α = OrderAddMonoidIso.refl ℤ := by
  have hpos1 : 0 ≤ α 1 := by simpa using (map_le_map_iff α).mpr (zero_le_one : (0 : ℤ) ≤ 1)
  have hprod : α 1 * α.symm 1 = 1 := by
    have h := α.apply_symm_apply 1
    have hmul : α (α.symm 1) = α.symm 1 • α 1 := by simpa using map_zsmul α (α.symm 1) 1
    rw [hmul, zsmul_eq_mul, mul_comm] at h; exact h
  have ha1 : α 1 = 1 := Int.eq_one_of_mul_eq_one_right hpos1 hprod
  ext z
  calc α z = α (z • 1) := congrArg α (zsmul_one z).symm
    _ = z := by rw [map_zsmul, ha1, zsmul_eq_mul, mul_one, Int.cast_id]

/-- Equivalence between unital $*$-isomorphism $\mathrm{M}_k(\mathbb{C}) \simeq_{\star a}
\mathrm{M}_m(\mathbb{C})$ and unit-preserving ordered $K_0$-isomorphism ($k, m \ge 1$). -/
theorem nonempty_starAlgEquiv_iff_orderedK0_iso (k m : ℕ) [NeZero k] [NeZero m] :
    Nonempty (CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) ↔
      ∃ e : Order.WithCone (positiveCone (CStarMatrix (Fin k) (Fin k) ℂ)) ≃+o
          Order.WithCone (positiveCone (CStarMatrix (Fin m) (Fin m) ℂ)),
        e (Order.WithCone.toCone _ (k0Unit (CStarMatrix (Fin k) (Fin k) ℂ))) =
          Order.WithCone.toCone _ (k0Unit (CStarMatrix (Fin m) (Fin m) ℂ)) := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨Order.WithCone.orderAddMonoidIsoMk (OrderedK0.congrStarAlgEquiv φ)
    (fun _ ↦ OrderedK0.congrStarAlgEquiv_mem_positiveCone_iff φ), ?_⟩, fun ⟨e, hu⟩ ↦ ?_⟩
  · simp [OrderedK0.congrStarAlgEquiv_apply, OrderedK0.map_k0Unit]
  · let α : ℤ ≃+o ℤ := (orderedK0IsoInt k).symm.trans (e.trans (orderedK0IsoInt m))
    have hα : α (k : ℤ) = (m : ℤ) := by
      dsimp [α]; rw [← orderedK0IsoInt_k0Unit k, OrderAddMonoidIso.symm_apply_apply, hu,
        orderedK0IsoInt_k0Unit m]
    rw [int_orderAddMonoidIso_eq_refl α] at hα
    have hkm : k = m := Int.ofNat.inj hα; subst hkm; exact ⟨StarAlgEquiv.refl ℂ _⟩

/-- Equivalence $\mathrm{M}_k(\mathbb{C}) \simeq_{\star a} \mathrm{M}_m(\mathbb{C}) \iff k = m$
for $k, m \ge 1$. -/
theorem nonempty_starAlgEquiv_iff_eq (k m : ℕ) [NeZero k] [NeZero m] :
    Nonempty (CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) ↔ k = m := by
  refine ⟨fun h ↦ ?_, fun hkm ↦ by subst hkm; exact ⟨StarAlgEquiv.refl ℂ _⟩⟩
  obtain ⟨e, hu⟩ := (nonempty_starAlgEquiv_iff_orderedK0_iso k m).mp h
  let α : ℤ ≃+o ℤ := (orderedK0IsoInt k).symm.trans (e.trans (orderedK0IsoInt m))
  have hα : α (k : ℤ) = (m : ℤ) := by
    dsimp [α]; rw [← orderedK0IsoInt_k0Unit k, OrderAddMonoidIso.symm_apply_apply, hu,
      orderedK0IsoInt_k0Unit m]
  rw [int_orderAddMonoidIso_eq_refl α] at hα; exact Int.ofNat.inj hα

/-- Three-way classification of finite-dimensional complex matrix $C^*$-algebras
$\mathrm{M}_k(\mathbb{C})$ and $\mathrm{M}_m(\mathbb{C})$ ($k, m \ge 1$) by ordered $K_0$. -/
theorem nonempty_starAlgEquiv_tfae (k m : ℕ) [NeZero k] [NeZero m] :
    List.TFAE
      [Nonempty (CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
       ∃ e : Order.WithCone (positiveCone (CStarMatrix (Fin k) (Fin k) ℂ)) ≃+o
           Order.WithCone (positiveCone (CStarMatrix (Fin m) (Fin m) ℂ)),
         e (Order.WithCone.toCone _ (k0Unit (CStarMatrix (Fin k) (Fin k) ℂ))) =
           Order.WithCone.toCone _ (k0Unit (CStarMatrix (Fin m) (Fin m) ℂ)),
       k = m] := by
  tfae_have 1 ↔ 2 := nonempty_starAlgEquiv_iff_orderedK0_iso k m
  tfae_have 1 ↔ 3 := nonempty_starAlgEquiv_iff_eq k m
  tfae_finish
end BlockFlattening

/-! ### Multi-Matrix $C^*$-Algebras and Bratteli Block $*$-Homomorphisms -/

section BratteliMultiMatrix
/-- Finite-dimensional multi-matrix $C^*$-algebra
$A_c = \prod_{j=1}^m \mathrm{M}_{c_j}(\mathbb{C})$. -/
abbrev MultiMatrixCStar {m : ℕ} (c : Fin m → ℕ) : Type :=
  ∀ j : Fin m, CStarMatrix (Fin (c j)) (Fin (c j)) ℂ

/-- Every finite-dimensional multi-matrix $C^*$-algebra $A_c$ is stably finite. -/
theorem isStablyFinite_multiMatrixCStar {m : ℕ} (c : Fin m → ℕ) :
    IsStablyFinite (MultiMatrixCStar c) := by
  intro n; refine ⟨.one _, fun q hq _ ⟨V, hV1, hVq⟩ ↦ ?_⟩
  rw [Matrix.star_eq_conjTranspose] at hV1 hVq
  have coord : ∀ j : Fin m,
      q.map (ProjectionMonoid.piEvalStarRingHom
        (fun i ↦ CStarMatrix (Fin (c i)) (Fin (c i)) ℂ) j) = 1 := fun j ↦ by
    let π := ProjectionMonoid.piEvalStarRingHom
      (fun i ↦ CStarMatrix (Fin (c i)) (Fin (c i)) ℂ) j
    have hqj := MatrixProjection.isStarProjection_map_matrix π hq
    have hv1 : (V.map π)ᴴ * V.map π = 1 := by
      rw [← Matrix.conjTranspose_map π (map_star π), ← Matrix.map_mul, hV1]
      refine Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b
      · subst hab; simp [π]
      · simp [Matrix.one_apply_ne hab, π]
    have hvq : V.map π * (V.map π)ᴴ = q.map π := by
      rw [← Matrix.conjTranspose_map π (map_star π), ← Matrix.map_mul, hVq]
    exact (isStablyFinite (c j) n).eq_of_projLe_of_equiv hqj (projLe_one_right _) ⟨_, hv1, hvq⟩
  refine Matrix.ext fun a b ↦ funext fun j ↦ ?_
  have hj := congrFun (congrFun (coord j) a) b
  by_cases hab : a = b
  · subst hab; simpa using hj
  · simpa [Matrix.one_apply_ne hab] using hj

/-- Pointedness `Fact` instance for `positiveCone (MultiMatrixCStar c)`. -/
instance instFactIsPointedPositiveConeMultiMatrix {m : ℕ} (c : Fin m → ℕ) :
    Fact (positiveCone (MultiMatrixCStar c)).IsPointed :=
  ⟨isPointed_positiveCone_of_isStablyFinite (isStablyFinite_multiMatrixCStar c)⟩

/-- Ordered abelian group isomorphism
$(K_0(A_c), K_0(A_c)_+) \simeq_{+o} (\mathbb{Z}^m, \mathbb{N}^m)$ sending
$[1_{A_c}]_0 \mapsto c$. -/
noncomputable def orderedK0MultiMatrixIsoPi {m : ℕ} (c : Fin m → ℕ) [∀ j, NeZero (c j)] :
    Order.WithCone (positiveCone (MultiMatrixCStar c)) ≃+o (Fin m → ℤ) :=
  let totalEquiv : OrderedK0 (MultiMatrixCStar c) ≃+ (Fin m → ℤ) :=
    (OrderedK0.piAddEquiv (fun j ↦ CStarMatrix (Fin (c j)) (Fin (c j)) ℂ)).trans
      (AddEquiv.piCongrRight fun j ↦ orderedK0AddEquivInt (c j))
  { toAddEquiv := (Order.WithCone.ofCone (positiveCone (MultiMatrixCStar c))).trans totalEquiv
    map_le_map_iff' := fun {x y} ↦ by
      change (∀ j : Fin m, totalEquiv (Order.WithCone.ofCone _ x) j ≤
          totalEquiv (Order.WithCone.ofCone _ y) j) ↔ x ≤ y
      rw [Order.WithCone.le_iff_sub_mem, ← OrderedK0.piAddEquiv_mem_positiveCone_iff]
      exact forall_congr' fun j ↦ by
        rw [← sub_nonneg, ← Pi.sub_apply, ← map_sub totalEquiv,
          ← orderedK0AddEquivInt_nonneg_iff (c j)]; rfl }

/-- Coordinatewise evaluation of `orderedK0MultiMatrixIsoPi c` on positive cone elements. -/
@[simp] lemma orderedK0MultiMatrixIsoPi_toCone_apply {m : ℕ} (c : Fin m → ℕ) [∀ j, NeZero (c j)]
    (g : OrderedK0 (MultiMatrixCStar c)) (j : Fin m) :
    orderedK0MultiMatrixIsoPi c (Order.WithCone.toCone _ g) j =
      orderedK0AddEquivInt (c j)
        (OrderedK0.map (ProjectionMonoid.piEvalStarRingHom
          (fun i ↦ CStarMatrix (Fin (c i)) (Fin (c i)) ℂ) j) g) := rfl

/-- Under `orderedK0MultiMatrixIsoPi c`, $[1_{A_c}]_0$ maps to `fun j ↦ (c j : ℤ)`. -/
@[simp] theorem orderedK0MultiMatrixIsoPi_k0Unit {m : ℕ} (c : Fin m → ℕ) [∀ j, NeZero (c j)] :
    orderedK0MultiMatrixIsoPi c
        (Order.WithCone.toCone _ (k0Unit (MultiMatrixCStar c))) = fun j ↦ (c j : ℤ) := by
  ext j; rw [orderedK0MultiMatrixIsoPi_toCone_apply]
  let π : MultiMatrixCStar c →⋆ₐ[ℂ] CStarMatrix (Fin (c j)) (Fin (c j)) ℂ :=
    { toFun := fun x ↦ x j, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl,
      map_star' := fun _ ↦ rfl }
  have hπ : OrderedK0.map (ProjectionMonoid.piEvalStarRingHom
      (fun i ↦ CStarMatrix (Fin (c i)) (Fin (c i)) ℂ) j) = OrderedK0.map π :=
    OrderedK0.map_congr fun _ ↦ rfl
  rw [hπ, OrderedK0.map_k0Unit, orderedK0AddEquivInt_k0Unit]

/-- Canonical index equivalence for a Bratteli multiplicity row $\sum_j M_{ij} c_j = B$. -/
def bratteliBlockIndexEquiv {m : ℕ} (row c : Fin m → ℕ) {B : ℕ} (hrow : ∑ j, row j * c j = B) :
    (Σ p : (Σ j : Fin m, Fin (row j)), Fin (c p.1)) ≃ Fin B :=
  (Equiv.sigmaAssoc (fun (j : Fin m) (_ : Fin (row j)) ↦ Fin (c j))).trans
    ((Equiv.sigmaCongrRight (fun j ↦
      (Equiv.sigmaEquivProd (Fin (row j)) (Fin (c j))).trans finProdFinEquiv)).trans
      (finSigmaFinEquiv.trans (finCongr hrow)))

/-- Single-row block-diagonal unital $*$-homomorphism $A_c \to \mathrm{M}_B(\mathbb{C})$. -/
def bratteliRowHom {m : ℕ} (row c : Fin m → ℕ) {B : ℕ} (hrow : ∑ j, row j * c j = B) :
    MultiMatrixCStar c →⋆ₐ[ℂ] CStarMatrix (Fin B) (Fin B) ℂ :=
  let diagHom : MultiMatrixCStar c →⋆ₐ[ℂ]
      CStarMatrix (Σ p : (Σ j : Fin m, Fin (row j)), Fin (c p.1))
        (Σ p : (Σ j : Fin m, Fin (row j)), Fin (c p.1)) ℂ :=
    { toFun := fun x ↦ CStarMatrix.ofMatrix
        (Matrix.blockDiagonal' (fun p : (Σ j : Fin m, Fin (row j)) ↦
          CStarMatrix.ofMatrix.symm (x p.1)))
      map_one' := congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_one
      map_mul' := fun x y ↦ by
        change CStarMatrix.ofMatrix (Matrix.blockDiagonal' (fun p : (Σ j : Fin m, Fin (row j)) ↦
          CStarMatrix.ofMatrix.symm (x p.1) * CStarMatrix.ofMatrix.symm (y p.1))) = _
        rw [Matrix.blockDiagonal'_mul]; rfl
      map_zero' := congrArg CStarMatrix.ofMatrix Matrix.blockDiagonal'_zero
      map_add' := fun _ _ ↦ congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_add _ _)
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one]
        change CStarMatrix.ofMatrix (Matrix.blockDiagonal'
          (r • (1 : ∀ p : (Σ j : Fin m, Fin (row j)), Matrix (Fin (c p.1)) (Fin (c p.1)) ℂ))) = _
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]; rfl
      map_star' := fun _ ↦
        congrArg CStarMatrix.ofMatrix (Matrix.blockDiagonal'_conjTranspose _).symm }
  (CStarMatrix.reindexₐ ℂ ℂ (bratteliBlockIndexEquiv row c hrow)).toStarAlgHom.comp diagHom

/-- Standard Bratteli block-diagonal unital $*$-homomorphism $\Phi_M : A_c \to A_b$. -/
def bratteliMultiMatrixHom {n m : ℕ} {c : Fin m → ℕ} {b : Fin n → ℕ}
    (M : Matrix (Fin n) (Fin m) ℕ) (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j = b i) :
    MultiMatrixCStar c →⋆ₐ[ℂ] MultiMatrixCStar b where
  toFun x i := bratteliRowHom (M i) c (hM i) x
  map_one' := funext fun i ↦ map_one (bratteliRowHom (M i) c (hM i))
  map_mul' x y := funext fun i ↦ map_mul (bratteliRowHom (M i) c (hM i)) x y
  map_zero' := funext fun i ↦ map_zero (bratteliRowHom (M i) c (hM i))
  map_add' x y := funext fun i ↦ map_add (bratteliRowHom (M i) c (hM i)) x y
  commutes' r := funext fun i ↦ (bratteliRowHom (M i) c (hM i)).commutes r
  map_star' x := funext fun i ↦ map_star (bratteliRowHom (M i) c (hM i)) x

/-- Coordinatewise evaluation of `CStarMatrix.bratteliMultiMatrixHom`. -/
@[simp] lemma bratteliMultiMatrixHom_apply {n m : ℕ} {c : Fin m → ℕ} {b : Fin n → ℕ}
    (M : Matrix (Fin n) (Fin m) ℕ) (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j = b i)
    (x : MultiMatrixCStar c) (i : Fin n) :
    bratteliMultiMatrixHom M hM x i = bratteliRowHom (M i) c (hM i) x := rfl

private lemma flattenRect_trace_bratteliRowHom {r m : ℕ} (row c : Fin m → ℕ) {B : ℕ}
    (hrow : ∑ j, row j * c j = B) (P : Matrix (Fin r) (Fin r) (MultiMatrixCStar c)) :
    (flattenRect (P.map (bratteliRowHom row c hrow))).trace =
      ∑ j : Fin m, (row j : ℂ) *
        (flattenRect (P.map (fun x : MultiMatrixCStar c ↦ x j))).trace := by
  let e := bratteliBlockIndexEquiv row c hrow
  rw [trace_flattenRect]
  calc ∑ i : Fin r, ∑ b : Fin B, bratteliRowHom row c hrow (P i i) b b
      = ∑ i : Fin r, ∑ s : (Σ p : (Σ j : Fin m, Fin (row j)), Fin (c p.1)),
          Matrix.blockDiagonal' (fun p : (Σ j : Fin m, Fin (row j)) ↦
            CStarMatrix.ofMatrix.symm (P i i p.1)) s s :=
        Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = ∑ i : Fin r, ∑ j : Fin m, ∑ _ : Fin (row j), ∑ l : Fin (c j), P i i j l l := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply_eq,
          CStarMatrix.ofMatrix_symm_apply]
    _ = ∑ j : Fin m, ∑ _ : Fin (row j), ∑ i : Fin r, ∑ l : Fin (c j), P i i j l l := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin m, (row j : ℂ) *
          (flattenRect (P.map (fun x : MultiMatrixCStar c ↦ x j))).trace := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, trace_flattenRect]
        rfl

/-- Under the simplicial identifications $K_0(A_c) \simeq_{+o} \mathbb{Z}^m$ and
$K_0(A_b) \simeq_{+o} \mathbb{Z}^n$, $\Phi_M$ induces $v \mapsto M v$. -/
theorem orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom {n m : ℕ}
    {c : Fin m → ℕ} {b : Fin n → ℕ} [∀ j, NeZero (c j)] [∀ i, NeZero (b i)]
    (M : Matrix (Fin n) (Fin m) ℕ) (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j = b i)
    (g : OrderedK0 (MultiMatrixCStar c)) :
    orderedK0MultiMatrixIsoPi b
        (Order.WithCone.toCone _ (OrderedK0.map (bratteliMultiMatrixHom M hM) g)) =
      (M.map (Nat.cast : ℕ → ℤ)).mulVec
        (orderedK0MultiMatrixIsoPi c (Order.WithCone.toCone _ g)) := by
  have hon_proj : ∀ z : ProjectionMonoid (MultiMatrixCStar c),
      orderedK0MultiMatrixIsoPi b
          (Order.WithCone.toCone _
            (OrderedK0.map (bratteliMultiMatrixHom M hM) (toOrderedK0 z))) =
        (M.map (Nat.cast : ℕ → ℤ)).mulVec
          (orderedK0MultiMatrixIsoPi c (Order.WithCone.toCone _ (toOrderedK0 z))) := fun z ↦
    ProjectionMonoid.ind (fun P ↦ funext fun i ↦ by
      rw [OrderedK0.map_toOrderedK0, orderedK0MultiMatrixIsoPi_toCone_apply,
        OrderedK0.map_toOrderedK0, ProjectionMonoid.map_mk, ProjectionMonoid.map_mk,
        orderedK0AddEquivInt_toOrderedK0, Matrix.mulVec, dotProduct,
        show (P.map (bratteliMultiMatrixHom M hM)).map
          (ProjectionMonoid.piEvalStarRingHom
            (fun t ↦ CStarMatrix (Fin (b t)) (Fin (b t)) ℂ) i) =
          P.map (bratteliRowHom (M i) c (hM i)) from
          MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ rfl]
      have hnat : projectionMonoidEquivNat (b i)
          (ProjectionMonoid.mk (P.map (bratteliRowHom (M i) c (hM i)))) =
          ∑ j : Fin m, M i j * projectionMonoidEquivNat (c j)
            (ProjectionMonoid.mk (P.map (ProjectionMonoid.piEvalStarRingHom
              (fun t ↦ CStarMatrix (Fin (c t)) (Fin (c t)) ℂ) j))) := by
        apply Nat.cast_injective (R := ℂ)
        rw [natCast_projectionMonoidEquivNat_mk, Nat.cast_sum]
        simp only [Nat.cast_mul, natCast_projectionMonoidEquivNat_mk]
        exact flattenRect_trace_bratteliRowHom (M i) c (hM i) P.proj
      rw [hnat, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, orderedK0MultiMatrixIsoPi_toCone_apply, OrderedK0.map_toOrderedK0,
        ProjectionMonoid.map_mk, orderedK0AddEquivInt_toOrderedK0, Nat.cast_mul]) z
  obtain ⟨z₁, z₂, rfl⟩ := exists_toOrderedK0_sub g
  let φ := OrderedK0.map (bratteliMultiMatrixHom M hM)
  calc orderedK0MultiMatrixIsoPi b (Order.WithCone.toCone _ (φ (toOrderedK0 z₁ - toOrderedK0 z₂)))
      = orderedK0MultiMatrixIsoPi b (Order.WithCone.toCone _ (φ (toOrderedK0 z₁))) -
          orderedK0MultiMatrixIsoPi b (Order.WithCone.toCone _ (φ (toOrderedK0 z₂))) := by
        simp only [map_sub]
    _ = (M.map (Nat.cast : ℕ → ℤ)).mulVec
          (orderedK0MultiMatrixIsoPi c
            (Order.WithCone.toCone _ (toOrderedK0 z₁ - toOrderedK0 z₂))) := by
        rw [hon_proj z₁, hon_proj z₂, ← Matrix.mulVec_sub]; simp only [map_sub]

/-- Compatibility of the Bratteli matrix action $v \mapsto M v$ with $c \mapsto b$. -/
theorem bratteliMatrix_k0Unit {n m : ℕ}
    {c : Fin m → ℕ} {b : Fin n → ℕ} [∀ j, NeZero (c j)] [∀ i, NeZero (b i)]
    (M : Matrix (Fin n) (Fin m) ℕ) (hM : ∀ i : Fin n, ∑ j : Fin m, M i j * c j = b i) :
    (M.map (Nat.cast : ℕ → ℤ)).mulVec (fun j ↦ (c j : ℤ)) = fun i ↦ (b i : ℤ) := by
  rw [← orderedK0MultiMatrixIsoPi_k0Unit c,
    ← orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom M hM, OrderedK0.map_k0Unit,
    orderedK0MultiMatrixIsoPi_k0Unit b]
end BratteliMultiMatrix
end CStarMatrix
